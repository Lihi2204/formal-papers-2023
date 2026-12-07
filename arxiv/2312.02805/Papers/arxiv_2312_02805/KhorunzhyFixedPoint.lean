module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2312_02805.ResolventFoundations
public import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Bessel–Khorunzhy Transform, Contraction Operator, and Dense Stieltjes Equation

Deterministic analytic fixed-point theory for the sparse and dense spectral equations of
inhomogeneous Erdős–Rényi random graphs: Bessel–Khorunzhy integral transform and right derivative
at `0`, expected degree slice `degreeFn`, Khorunzhy contraction operator `khorunzhyOp` on
`WeightedContSpace` with global upper-half-plane holomorphic uniqueness, and dense Stieltjes
contraction, global uniqueness, and sign counterexample.

## Main declarations

* `Papers.«arxiv-2312.02805».besselTransform`, `besselTransform_eq_tsum`,
  `exp_I_mul_eq_sub_besselJ_integral`, `norm_besselTransform_le`,
  `hasDerivWithinAt_besselTransform_zero`.
* `Papers.«arxiv-2312.02805».degreeFn`, `degreeFn_nonneg`, `degreeFn_le`, `continuousOn_degreeFn`,
  `abs_degreeFn_sub_le`.
* `Papers.«arxiv-2312.02805».khorunzhyOp`, `khorunzhyOp_apply`, `khorunzhyImThreshold`,
  `khorunzhyOp_mapsTo_closedBall_two_mul`, `khorunzhyOp_mapsTo_closedBall`,
  `khorunzhyOp_lipschitzOnWith_half`, `khorunzhyOp_contractingWith`,
  `existsUnique_khorunzhyOp_fixedPoint_closedBall`, `khorunzhyOp_fixedPoint_eq_of_mem_closedBall`,
  `khorunzhyOp_fixedPoint_unique_of_differentiableOn`.
* `Papers.«arxiv-2312.02805».DenseStieltjesSpace`, `denseStieltjesOp`,
  `denseStieltjesOp_contractingWith`, `existsUnique_denseStieltjes_highIm`,
  `denseStieltjes_unique`, `dense_stieltjes_literal_sign_counterexample`.

## Source correspondence

From `main.tex` (`arXiv:2312.02805v1`): Eqs. (2.5), (2.12),
(2.14)–(2.15), (4.2), and (4.32), plus the sign counterexample
`dense_stieltjes_literal_sign_counterexample` under `resolventTransform μ z = ∫ (x - z)⁻¹ dμ(x)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Real

namespace Papers.arxiv_2312_02805

/-! ### Section 1: Bessel–Khorunzhy transform, exponential identity, and right derivative at `0` -/

private lemma integrableOn_pow_mul_exp_neg {η : ℝ} (hη : 0 < η) (k : ℕ) :
    IntegrableOn (fun v : ℝ ↦ v ^ k * Real.exp (-η * v)) (Set.Ioi 0) := by
  refine integrable_of_isBigO_exp_neg (half_pos hη) (by fun_prop)
    (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
  filter_upwards [Ici_mem_atTop (0 : ℝ), (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ)
    (η / 2) (half_pos hη)).eventually (gt_mem_nhds zero_lt_one)] with v hv hlt
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hv k) (Real.exp_pos _).le),
    Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
    show v ^ k * Real.exp (-η * v) =
      (v ^ (k : ℝ) * Real.exp (-(η / 2) * v)) * Real.exp (-(η / 2) * v) by
      rw [Real.rpow_natCast, mul_assoc, ← Real.exp_add]; congr 2; ring]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hlt.le

private lemma integral_pow_mul_exp_neg_mul {α : ℂ} (hα : 0 < α.re) (k : ℕ) :
    ∫ v in Set.Ioi (0 : ℝ), (v : ℂ) ^ k * Complex.exp (-α * (v : ℂ)) =
      (k.factorial : ℂ) / α ^ (k + 1) := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  have hint (n : ℕ) : IntegrableOn
      (fun v : ℝ ↦ (v : ℂ) ^ n * Complex.exp (-α * (v : ℂ))) (Set.Ioi (0 : ℝ)) := by
    refine Integrable.mono' (integrableOn_pow_mul_exp_neg hα n) ((by fun_prop : Continuous fun v : ℝ
      ↦ (v : ℂ) ^ n * Complex.exp (-α * (v : ℂ))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv.le, Complex.norm_exp]
    simp [Complex.mul_re]
  have htend (n : ℕ) : Tendsto
      (fun v : ℝ ↦ (v : ℂ) ^ n * Complex.exp (-α * (v : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_congr' ?_).mpr (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n _ hα)
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with v hv
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv.le, Complex.norm_exp,
      Real.rpow_natCast]; simp [Complex.mul_re]
  induction k with
  | zero =>
    simpa [div_eq_inv_mul] using integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
      (f := fun v : ℝ ↦ -α⁻¹ * Complex.exp (-α * (v : ℂ)))
      (f' := fun v : ℝ ↦ Complex.exp (-α * (v : ℂ))) (m := 0)
      (fun v _ ↦ (((hasDerivAt_id v).ofReal_comp.const_mul (-α)).cexp.const_mul (-α⁻¹)).congr_deriv
        (by simp only [id_eq, Complex.ofReal_one, mul_one]; field_simp [hα0]))
      (by simpa using hint 0) (by simpa using (htend 0).const_mul (-α⁻¹))
  | succ k ih =>
    have hsub : (fun v : ℝ ↦ ((k + 1 : ℂ) * (v : ℂ) ^ k - α * (v : ℂ) ^ (k + 1)) *
        Complex.exp (-α * (v : ℂ))) =
        fun v : ℝ ↦ (k + 1 : ℂ) * ((v : ℂ) ^ k * Complex.exp (-α * (v : ℂ))) -
          α * ((v : ℂ) ^ (k + 1) * Complex.exp (-α * (v : ℂ))) := by ext v; ring
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
      (f := fun v : ℝ ↦ (v : ℂ) ^ (k + 1) * Complex.exp (-α * (v : ℂ)))
      (f' := fun v : ℝ ↦ ((k + 1 : ℂ) * (v : ℂ) ^ k - α * (v : ℂ) ^ (k + 1)) *
        Complex.exp (-α * (v : ℂ))) (m := 0)
      (fun v _ ↦ (((by simpa using (hasDerivAt_pow (k + 1) (v : ℂ)).comp_ofReal :
        HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (k + 1)) ((k + 1 : ℂ) * (v : ℂ) ^ k) v).mul
        (by simpa using ((hasDerivAt_id v).ofReal_comp.const_mul (-α)).cexp :
          HasDerivAt (fun t : ℝ ↦ Complex.exp (-α * (t : ℂ)))
            (Complex.exp (-α * (v : ℂ)) * (-α)) v)).congr_deriv (by ring)))
      (by rw [hsub]; exact ((hint k).const_mul _).sub ((hint (k + 1)).const_mul _)) (htend (k + 1))
    simp only [Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero k), zero_mul, sub_zero] at hftc
    rw [hsub, integral_sub ((hint k).const_mul _) ((hint (k + 1)).const_mul _),
      integral_const_mul, integral_const_mul, ih] at hftc
    have hres := congrArg (fun x ↦ α⁻¹ * x)
      (show α * (∫ v in Set.Ioi (0 : ℝ), (v : ℂ) ^ (k + 1) * Complex.exp (-α * (v : ℂ))) =
        (k + 1 : ℂ) * ((k.factorial : ℂ) / α ^ (k + 1)) by linear_combination -hftc)
    rw [inv_mul_cancel_left₀ hα0] at hres; rw [hres, Nat.factorial_succ]
    push_cast; field_simp [hα0]; ring

private lemma integral_pow_mul_exp_neg_real {η : ℝ} (hη : 0 < η) (k : ℕ) :
    ∫ v in Set.Ioi (0 : ℝ), v ^ k * Real.exp (-η * v) = (k.factorial : ℝ) / η ^ (k + 1) := by
  have hc := integral_pow_mul_exp_neg_mul (α := (η : ℂ)) (by simpa using hη) k
  have hreal : (∫ v in Set.Ioi (0 : ℝ), (v : ℂ) ^ k * Complex.exp (-(η : ℂ) * (v : ℂ))) =
      ((∫ v in Set.Ioi (0 : ℝ), v ^ k * Real.exp (-η * v) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by simp [Complex.ofReal_exp]
  simpa only [Complex.ofReal_re, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_div] using congrArg Complex.re (hreal.symm.trans hc)

/-- Bessel–Khorunzhy integral transform of a function `H : ℝ → ℂ`. -/
def besselTransform (z : ℂ) (H : ℝ → ℂ) (u : ℝ) : ℂ :=
  (Real.sqrt u : ℂ) * ∫ v in Set.Ioi (0 : ℝ),
    ((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
      Complex.exp (Complex.I * (v : ℂ) * z) * H v

theorem besselTransform_def (z : ℂ) (H : ℝ → ℂ) (u : ℝ) :
    besselTransform z H u = (Real.sqrt u : ℂ) * ∫ v in Set.Ioi (0 : ℝ),
      ((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * z) * H v := by rfl

private lemma besselJ_one_div_sqrt_hasSum {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * u ^ (k + 1) * v ^ k / (k.factorial * (k + 1).factorial))
      (Real.sqrt u * (Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v)) := by
  have h1 : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (2 * Real.sqrt (u * v) / 2) ^ (2 * j + 1) /
      (j.factorial * (j + 1).factorial)) (Real.besselJ 1 (2 * Real.sqrt (u * v))) := by
    simpa using Real.hasSum_besselJ_natCast 1 (2 * Real.sqrt (u * v))
  refine ((h1.div_const (Real.sqrt v)).mul_left (Real.sqrt u)).congr_fun fun k ↦ ?_
  have hvs : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  rw [show 2 * Real.sqrt (u * v) / 2 = Real.sqrt (u * v) by ring, Real.sqrt_mul hu, mul_pow,
    pow_add (Real.sqrt u), pow_add (Real.sqrt v), pow_one, pow_one, pow_mul, pow_mul,
    Real.sq_sqrt hu, Real.sq_sqrt hv.le,
    show Real.sqrt u * ((-1 : ℝ) ^ k * (u ^ k * Real.sqrt u * (v ^ k * Real.sqrt v)) /
        (k.factorial * (k + 1).factorial) / Real.sqrt v) =
      (-1) ^ k * (u ^ k * (Real.sqrt u * Real.sqrt u)) * v ^ k /
        (k.factorial * (k + 1).factorial) * (Real.sqrt v / Real.sqrt v) by ring,
    Real.mul_self_sqrt hu, div_self hvs, mul_one, ← pow_succ]

/-- Power-series expansion of `besselTransform z H u` for `0 < z.im` and bounded measurable `H`. -/
theorem besselTransform_eq_tsum {z : ℂ} (hz : 0 < z.im) {H : ℝ → ℂ} {M : ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ioi (0 : ℝ))))
    (hH_bnd : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖H v‖ ≤ M) {u : ℝ} (hu : 0 ≤ u) :
    besselTransform z H u =
      ∑' k : ℕ, ((-1 : ℂ) ^ k * (u : ℂ) ^ (k + 1) / ((k.factorial : ℂ) * (k + 1).factorial)) *
        ∫ v in Set.Ioi (0 : ℝ), (v : ℂ) ^ k * Complex.exp (Complex.I * (v : ℂ) * z) * H v := by
  set M₀ : ℝ := max 0 M
  have hH_bnd' : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖H v‖ ≤ M₀ :=
    hH_bnd.mono fun _ hv ↦ hv.trans (le_max_right 0 M)
  let F : ℕ → ℝ → ℂ := fun k v ↦
    ((-1 : ℂ) ^ k * (u : ℂ) ^ (k + 1) / ((k.factorial : ℂ) * (k + 1).factorial)) *
      ((v : ℂ) ^ k * Complex.exp (Complex.I * (v : ℂ) * z) * H v)
  have hint_real (k : ℕ) := integrableOn_pow_mul_exp_neg hz k
  have hF_le (k : ℕ) : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖F k v‖ ≤ (u ^ (k + 1) * M₀ / ((k.factorial : ℝ) * (k + 1).factorial)) *
        (v ^ k * Real.exp (-z.im * v)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hH_bnd'] with v hv hHv
    have hre : (Complex.I * (v : ℂ) * z).re = -z.im * v := by simp [Complex.mul_re]; ring
    simp only [F, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv.le,
      Complex.norm_natCast, Complex.norm_exp, hre]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHv
      (mul_nonneg (pow_nonneg hv.le k) (Real.exp_pos _).le)) (by positivity)).trans_eq (by ring)
  have hF_int (k : ℕ) : IntegrableOn (F k) (Set.Ioi (0 : ℝ)) :=
    Integrable.mono' ((hint_real k).const_mul _)
      ((((by fun_prop : Continuous fun v : ℝ ↦
        ((-1 : ℂ) ^ k * (u : ℂ) ^ (k + 1) / ((k.factorial : ℂ) * (k + 1).factorial)) *
          ((v : ℂ) ^ k * Complex.exp (Complex.I * (v : ℂ) * z))).aestronglyMeasurable).mul
        hH_meas).congr (ae_of_all _ fun v ↦ by simp [F, mul_assoc])) (hF_le k)
  have hF_sum : Summable fun k : ℕ ↦ ∫ v in Set.Ioi (0 : ℝ), ‖F k v‖ := by
    have hbound (k : ℕ) : ∫ v in Set.Ioi (0 : ℝ), ‖F k v‖ ≤
        (M₀ * u / z.im) * ((u / z.im) ^ k / ((k + 1).factorial : ℝ)) := by
      have h1 := integral_mono_ae (hF_int k).norm ((hint_real k).const_mul _) (hF_le k)
      rw [integral_const_mul, integral_pow_mul_exp_neg_real hz k] at h1; refine h1.trans_eq ?_
      have hk : (k.factorial : ℝ) ≠ 0 := by positivity
      have hk1 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
      rw [div_pow, pow_succ, pow_succ]; field_simp [hk, hk1, hz.ne']
    refine (((Real.summable_pow_div_factorial (u / z.im)).of_nonneg_of_le (fun _ ↦ by positivity)
      fun k ↦ ?_).mul_left _).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbound
    have : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k))
    gcongr
  have hpoint : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), (∑' k : ℕ, F k v) =
      (Real.sqrt u : ℂ) * (((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * z) * H v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hs := (Complex.ofRealCLM.hasSum (besselJ_one_div_sqrt_hasSum hu hv)).mul_right
      (Complex.exp (Complex.I * (v : ℂ) * z) * H v)
    simp only [Complex.ofRealCLM_apply] at hs
    rw [show (fun k : ℕ ↦ F k v) = fun k ↦
      (((-1 : ℝ) ^ k * u ^ (k + 1) * v ^ k / (k.factorial * (k + 1).factorial) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (v : ℂ) * z) * H v) by ext k; simp only [F]; push_cast; ring,
      hs.tsum_eq]; simp only [Complex.ofReal_mul, mul_assoc]
  rw [besselTransform_def, ← integral_const_mul, ← integral_congr_ae hpoint,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  exact tsum_congr fun k ↦ by simpa [F] using integral_const_mul _ _

/-- Bessel–Khorunzhy identity: for `0 < w.im` and `0 ≤ u`,
`exp(i u w) = 1 - √u ∫_0^∞ (J₁(2√(uv)) / √v) exp(-i v w⁻¹) dv`. -/
theorem exp_I_mul_eq_sub_besselJ_integral {w : ℂ} (hw : 0 < w.im) {u : ℝ} (hu : 0 ≤ u) :
    Complex.exp (Complex.I * (u : ℂ) * w) =
      1 - (Real.sqrt u : ℂ) * ∫ v in Set.Ioi (0 : ℝ),
        ((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (v : ℂ) * w⁻¹) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hneg_im : 0 < (-w⁻¹).im := by
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hw (Complex.normSq_pos.mpr hw0)
  have hlhs : besselTransform (-w⁻¹) (fun _ ↦ (1 : ℂ)) u =
      (Real.sqrt u : ℂ) * ∫ v in Set.Ioi (0 : ℝ),
        ((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (v : ℂ) * w⁻¹) := by
    simp only [besselTransform_def, mul_one]; congr 2; ext v; congr 2; ring
  rw [← hlhs, besselTransform_eq_tsum hneg_im aestronglyMeasurable_const
    (ae_of_all _ fun _ ↦ by simp : ∀ᵐ _ ∂_, ‖(1 : ℂ)‖ ≤ (1 : ℝ)) hu]
  have hα_re : 0 < (Complex.I * w⁻¹).re := by simpa [Complex.mul_re] using hneg_im
  have hterm (k : ℕ) :
      ((-1 : ℂ) ^ k * (u : ℂ) ^ (k + 1) / ((k.factorial : ℂ) * (k + 1).factorial)) *
        (∫ v in Set.Ioi (0 : ℝ), (v : ℂ) ^ k * Complex.exp (Complex.I * (v : ℂ) * (-w⁻¹)) * 1) =
        -((Complex.I * (u : ℂ) * w) ^ (k + 1) / ((k + 1).factorial : ℂ)) := by
    rw [show (fun v : ℝ ↦ (v : ℂ) ^ k * Complex.exp (Complex.I * (v : ℂ) * (-w⁻¹)) * 1) =
      fun v : ℝ ↦ (v : ℂ) ^ k * Complex.exp (-(Complex.I * w⁻¹) * (v : ℂ)) by
        ext v; rw [mul_one]; congr 2; ring, integral_pow_mul_exp_neg_mul hα_re k]
    have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : ((k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hIw : (Complex.I * w) ^ (k + 1) ≠ 0 := pow_ne_zero _ (mul_ne_zero Complex.I_ne_zero hw0)
    rw [show (Complex.I * w⁻¹) ^ (k + 1) = (-1 : ℂ) ^ (k + 1) / (Complex.I * w) ^ (k + 1) by
        rw [eq_div_iff hIw, ← mul_pow,
          show Complex.I * w⁻¹ * (Complex.I * w) = (Complex.I * Complex.I) * (w⁻¹ * w) by ring,
          Complex.I_mul_I, inv_mul_cancel₀ hw0, mul_one],
      show Complex.I * (u : ℂ) * w = (u : ℂ) * (Complex.I * w) by ring, mul_pow]
    field_simp [hk_ne, hk1_ne, hIw]; rw [pow_succ (-1 : ℂ) k]; ring
  simp_rw [hterm]
  have hexp := NormedSpace.expSeries_div_hasSum_exp (Complex.I * (u : ℂ) * w)
  rw [← Complex.exp_eq_exp_ℂ] at hexp
  have hshift := ((hasSum_nat_add_iff' 1).mpr hexp).neg
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hshift
  rw [hshift.tsum_eq]; ring

/-- Linear-in-`u` bound `‖besselTransform z H u‖ ≤ u * M / z.im`. -/
theorem norm_besselTransform_le {z : ℂ} (hz : 0 < z.im) {H : ℝ → ℂ} {M : ℝ}
    (hH_bnd : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖H v‖ ≤ M) {u : ℝ} (hu : 0 ≤ u) :
    ‖besselTransform z H u‖ ≤ u * M / z.im := by
  rw [besselTransform_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg u)]
  have hdom : IntegrableOn (fun v : ℝ ↦ Real.sqrt u * Real.exp (-z.im * v) * M) (Set.Ioi 0) :=
    ((exp_neg_integrableOn_Ioi (0 : ℝ) hz).const_mul (Real.sqrt u)).mul_const M
  have hle : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * z) * H v‖ ≤
        Real.sqrt u * Real.exp (-z.im * v) * M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hH_bnd] with v hvpos hHv
    have hv0 : 0 < v := hvpos
    have hj : |Real.besselJ 1 (2 * Real.sqrt (u * v))| ≤ Real.sqrt (u * v) := by
      rcases hu.eq_or_lt with rfl | hupos
      · simp
      · have h := Real.abs_besselJ_le_div_Gamma (ν := 1) (x := 2 * Real.sqrt (u * v))
          (by norm_num) (by positivity)
        rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one] at h; simpa using h
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.sqrt_pos.mpr hv0), Complex.norm_exp,
      show (Complex.I * (v : ℂ) * z).re = -z.im * v by simp [Complex.mul_re]; ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (Real.sqrt_pos.mpr hv0)).mpr ((Real.sqrt_mul hu v) ▸ hj))
      (Real.exp_pos _).le) hHv (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg u) (Real.exp_pos _).le)
  calc Real.sqrt u * ‖∫ v in Set.Ioi (0 : ℝ), _‖
      ≤ Real.sqrt u * ∫ v in Set.Ioi (0 : ℝ), Real.sqrt u * Real.exp (-z.im * v) * M :=
        mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hdom hle) (Real.sqrt_nonneg u)
    _ = (Real.sqrt u * Real.sqrt u) * (∫ v in Set.Ioi (0 : ℝ), Real.exp (-z.im * v)) * M := by
        rw [integral_mul_const, integral_const_mul]; ring
    _ = u * M / z.im := by
        rw [Real.mul_self_sqrt hu, show ∫ v in Set.Ioi (0 : ℝ), Real.exp (-z.im * v) = z.im⁻¹ by
          simpa [div_eq_inv_mul] using integral_pow_mul_exp_neg_real hz 0]; ring

/-- Right derivative of `besselTransform z H` at `u = 0` equals `∫_0^∞ exp(i v z) H(v) dv`. -/
theorem hasDerivWithinAt_besselTransform_zero {z : ℂ} (hz : 0 < z.im) {H : ℝ → ℂ} {M : ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ioi (0 : ℝ))))
    (hH_bnd : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖H v‖ ≤ M) :
    HasDerivWithinAt (besselTransform z H)
      (∫ v in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (v : ℂ) * z) * H v) (Set.Ici 0) 0 := by
  set M₀ : ℝ := max 0 M; have hM₀ : 0 ≤ M₀ := le_max_left 0 M
  have hH_bnd' : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖H v‖ ≤ M₀ :=
    hH_bnd.mono fun _ hv ↦ hv.trans (le_max_right 0 M)
  have h0 : besselTransform z H 0 = 0 := by simp [besselTransform_def]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  set I0 : ℂ := ∫ v in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (v : ℂ) * z) * H v
  rw [Metric.tendsto_nhds]; intro ε hε
  set C : ℝ := M₀ / z.im ^ 2 * Real.exp (1 / z.im); have hC : 0 ≤ C := by positivity
  have hmem : Set.Ioo (0 : ℝ) (min 1 (ε / (C + 1))) ∈ 𝓝[Set.Ici 0 \ {0}] (0 : ℝ) := by
    rw [show Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) by ext x; simp [lt_iff_le_and_ne, ne_comm]]
    exact Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos hε (by positivity)))
  filter_upwards [hmem] with u hu
  have hupos : 0 < u := hu.1; have hu1 : u ≤ 1 := hu.2.le.trans (min_le_left _ _)
  have huC : u * C < ε :=
    (mul_le_mul_of_nonneg_left (by linarith : C ≤ C + 1) hupos.le).trans_lt
      ((mul_lt_mul_of_pos_right (hu.2.trans_le (min_le_right _ _)) (by positivity)).trans_eq
        (div_mul_cancel₀ ε (by positivity)))
  rw [dist_eq_norm, slope_def_module, sub_zero, h0, sub_zero, Complex.real_smul,
    Complex.ofReal_inv, inv_mul_eq_div, besselTransform_eq_tsum hz hH_meas hH_bnd hupos.le]
  let a : ℕ → ℂ := fun k ↦
    ((-1 : ℂ) ^ k * (u : ℂ) ^ (k + 1) / ((k.factorial : ℂ) * (k + 1).factorial)) *
      ∫ v in Set.Ioi (0 : ℝ), (v : ℂ) ^ k * Complex.exp (Complex.I * (v : ℂ) * z) * H v
  have hint_norm (k : ℕ) :
      ‖∫ v in Set.Ioi (0 : ℝ), (v : ℂ) ^ k * Complex.exp (Complex.I * (v : ℂ) * z) * H v‖ ≤
        M₀ * (k.factorial : ℝ) / z.im ^ (k + 1) := by
    have hle := norm_integral_le_of_norm_le
      (f := fun v : ℝ ↦ (v : ℂ) ^ k * Complex.exp (Complex.I * (v : ℂ) * z) * H v)
      ((integrableOn_pow_mul_exp_neg hz k).const_mul M₀) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hH_bnd'] with v hv hHv
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv.le,
          Complex.norm_exp,
          show (Complex.I * (v : ℂ) * z).re = -z.im * v by simp [Complex.mul_re]; ring]
        nlinarith [mul_nonneg (pow_nonneg hv.le k) (Real.exp_pos (-z.im * v)).le])
    rw [integral_const_mul, integral_pow_mul_exp_neg_real hz k] at hle
    simpa [mul_div_assoc] using hle
  have hsum_a : Summable fun k ↦ ‖a k‖ := by
    refine ((Real.summable_pow_div_factorial (u / z.im)).mul_left (u * M₀ / z.im)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    simp only [a, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hupos.le, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (hint_norm k) (by positivity)).trans ?_
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k))
    rw [div_pow, pow_succ, pow_succ]
    refine (by field_simp [hk, hk1, hz.ne'] : _ = (u * M₀ / z.im) *
      (u ^ k / z.im ^ k / ((k + 1).factorial : ℝ))).le.trans ?_
    gcongr
  rw [hsum_a.of_norm.tsum_eq_zero_add, show a 0 = (u : ℂ) * I0 by simp [a, I0], add_div,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hupos.ne'), add_sub_cancel_left,
    ← tsum_div_const]
  have htail_le (k : ℕ) : ‖a (k + 1) / (u : ℂ)‖ ≤
      u * (M₀ / z.im ^ 2) * ((1 / z.im) ^ k / (k.factorial : ℝ)) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hupos.le]
    simp only [a, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hupos.le, Complex.norm_natCast]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hint_norm (k + 1)) (by positivity)) hupos.le).trans ?_
    have hk : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have hk2 : ((k + 2).factorial : ℝ) ≠ 0 := by positivity
    have hup : u ^ k ≤ 1 := pow_le_one₀ hupos.le hu1
    have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    calc u ^ (k + 1 + 1) / (((k + 1).factorial : ℝ) * (k + 2).factorial) *
            (M₀ * ((k + 1).factorial : ℝ) / z.im ^ (k + 1 + 1)) / u
        = (u * u ^ k) * (M₀ / z.im ^ 2) * ((1 / z.im) ^ k / ((k + 2).factorial : ℝ)) := by
          rw [show z.im ^ (k + 1 + 1) = z.im ^ 2 * z.im ^ k by rw [pow_add]; ring, one_div_pow,
            pow_succ u (k + 1), pow_succ u k]; field_simp [hk, hk2, hz.ne', hupos.ne']
      _ ≤ (u * 1) * (M₀ / z.im ^ 2) * ((1 / z.im) ^ k / (k.factorial : ℝ)) := by gcongr
      _ = u * (M₀ / z.im ^ 2) * ((1 / z.im) ^ k / (k.factorial : ℝ)) := by ring
  have hsum_dom : HasSum (fun k : ℕ ↦ u * (M₀ / z.im ^ 2) * ((1 / z.im) ^ k / (k.factorial : ℝ)))
      (u * C) := by
    have hexp : HasSum (fun k : ℕ ↦ (1 / z.im) ^ k / (k.factorial : ℝ)) (Real.exp (1 / z.im)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1 / z.im)
    rw [show u * C = u * (M₀ / z.im ^ 2) * Real.exp (1 / z.im) by dsimp [C]; ring]
    exact hexp.mul_left (u * (M₀ / z.im ^ 2))
  have hsum_tail := hsum_dom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_le
  exact ((norm_tsum_le_tsum_norm hsum_tail).trans
    ((Summable.tsum_le_tsum htail_le hsum_tail hsum_dom.summable).trans hsum_dom.tsum_eq.le))
    |>.trans_lt huC

/-! ### Section 2: Expected degree slice `degreeFn` and Khorunzhy contraction operator -/

private lemma ae_nonneg_of_measure_Iio_zero {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) : ∀ᵐ x ∂(μ_w : Measure ℝ), 0 ≤ x :=
  ae_iff.mpr (by convert hμ using 2; ext x; simp)

private lemma aestronglyMeasurable_kernel_left {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    {y : ℝ} (hy : 0 ≤ y) : AEStronglyMeasurable (fun x ↦ f x y) (μ_w : Measure ℝ) :=
  (hf_cont.comp_continuous ((continuous_const.max continuous_id).prodMk continuous_const)
    fun x ↦ ⟨le_max_left 0 x, hy⟩).aestronglyMeasurable.congr
    (by filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with x hx; dsimp; rw [max_eq_right hx])

private lemma aestronglyMeasurable_kernel_right {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    {x : ℝ} (hx : 0 ≤ x) : AEStronglyMeasurable (fun y ↦ f x y) (μ_w : Measure ℝ) :=
  (hf_cont.comp_continuous (continuous_const.prodMk (continuous_const.max continuous_id))
    fun y ↦ ⟨hx, le_max_left 0 y⟩).aestronglyMeasurable.congr
    (by filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with y hy; dsimp; rw [max_eq_right hy])

private lemma integrable_kernel_left {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ} {C_f : ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f) {y : ℝ} (hy : 0 ≤ y) :
    Integrable (fun x ↦ f x y) (μ_w : Measure ℝ) :=
  Integrable.mono' (integrable_const C_f) (aestronglyMeasurable_kernel_left hμ hf_cont hy)
    (by filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with x hx
        rw [Real.norm_of_nonneg (hf_bdd hx hy).1]; exact (hf_bdd hx hy).2)

/-- Expected degree kernel slice `d_f(y) = ∫ x, f(x, y) dμ_w(x)`. -/
def degreeFn (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (y : ℝ) : ℝ :=
  ∫ x, f x y ∂(μ_w : Measure ℝ)

theorem degreeFn_def (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (y : ℝ) :
    degreeFn f μ_w y = ∫ x, f x y ∂(μ_w : Measure ℝ) := by rfl

/-- Nonnegativity of `degreeFn` for `y ≥ 0` when `f ≥ 0` on `[0, ∞)²` and `μ_w((-∞, 0)) = 0`. -/
theorem degreeFn_nonneg {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_nn : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ degreeFn f μ_w y :=
  integral_nonneg_of_ae (by
    filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with x hx using hf_nn hx hy)

/-- Uniform upper bound `degreeFn f μ_w y ≤ C_f` for `y ≥ 0`. -/
theorem degreeFn_le {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ} {C_f : ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f) {y : ℝ} (hy : 0 ≤ y) :
    degreeFn f μ_w y ≤ C_f :=
  (integral_mono_ae (integrable_kernel_left hμ hf_cont hf_bdd hy) (integrable_const C_f)
    (by filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with x hx using (hf_bdd hx hy).2))
    |>.trans_eq (by simp)

/-- Continuity of `degreeFn f μ_w` on `[0, ∞)` for a continuous bounded nonnegative kernel `f`. -/
theorem continuousOn_degreeFn {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ} {C_f : ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f) :
    ContinuousOn (degreeFn f μ_w) (Set.Ici 0) := by
  have hnn : Continuous (fun y : ℝ≥0 ↦ degreeFn f μ_w (y : ℝ)) :=
    MeasureTheory.continuous_of_dominated
      (fun y ↦ aestronglyMeasurable_kernel_left hμ hf_cont y.coe_nonneg)
      (fun y ↦ by
        filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with x hx
        rw [Real.norm_of_nonneg (hf_bdd hx y.coe_nonneg).1]; exact (hf_bdd hx y.coe_nonneg).2)
      (integrable_const C_f) (by
        filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with x hx
        exact hf_cont.comp_continuous (continuous_const.prodMk NNReal.continuous_coe)
          fun y ↦ ⟨hx, y.coe_nonneg⟩)
  exact (hnn.comp continuous_real_toNNReal).continuousOn.congr fun y hy ↦ by
    simp [Real.coe_toNNReal y hy]

/-- Coordinate Lipschitz continuity of `degreeFn f μ_w` on `[0, ∞)` when `f` is symmetric and
first-coordinate Lipschitz on `[0, ∞)²`. -/
theorem abs_degreeFn_sub_le {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ} {C_f C_L : ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (hf_symm : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y = f y x)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f)
    (hf_lip : ∀ ⦃x₁ x₂ y : ℝ⦄, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y → |f x₁ y - f x₂ y| ≤ C_L * |x₁ - x₂|)
    {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    |degreeFn f μ_w y₁ - degreeFn f μ_w y₂| ≤ C_L * |y₁ - y₂| := by
  rw [degreeFn_def, degreeFn_def, ← integral_sub (integrable_kernel_left hμ hf_cont hf_bdd hy₁)
    (integrable_kernel_left hμ hf_cont hf_bdd hy₂), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (C_L * |y₁ - y₂|)) ?_).trans_eq (by simp)
  filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with x hx
  rw [Real.norm_eq_abs, hf_symm hx hy₁, hf_symm hx hy₂]; exact hf_lip hy₁ hy₂ hx

private lemma exp_linear_sqrt_integrable {η : ℝ} (hη : 0 < η) (a : ℝ) :
    IntegrableOn (fun v : ℝ ↦ Real.exp (-η * v + a * Real.sqrt v)) (Set.Ioi 0) := by
  refine integrable_of_isBigO_exp_neg (half_pos hη) (by fun_prop)
    (Asymptotics.isBigO_iff.mpr ⟨Real.exp (a ^ 2 / (2 * η)), ?_⟩)
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with v hv
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ (Real.sqrt (η / 2) * Real.sqrt v - a / (2 * Real.sqrt (η / 2))) ^ 2 := sq_nonneg _
  have hrt : Real.sqrt (η / 2) ^ 2 = η / 2 := Real.sq_sqrt (by positivity)
  have hne : Real.sqrt (η / 2) ≠ 0 := (Real.sqrt_pos.mpr (half_pos hη)).ne'
  have hmul : 2 * (Real.sqrt (η / 2) * Real.sqrt v) * (a / (2 * Real.sqrt (η / 2))) =
      a * Real.sqrt v := by field_simp [hne]
  have hsq2 : (a / (2 * Real.sqrt (η / 2))) ^ 2 = a ^ 2 / (2 * η) := by
    rw [div_pow, mul_pow, hrt]; ring
  nlinarith [show (Real.sqrt (η / 2) * Real.sqrt v) ^ 2 = (η / 2) * v by
    rw [mul_pow, hrt, Real.sq_sqrt hv]]

private lemma inv_sqrt_mul_exp_linear_sqrt_integrable {η a : ℝ} (hη : 0 < η) (ha : 0 ≤ a)
    (b : ℝ) : IntegrableOn
      (fun v : ℝ ↦ (Real.sqrt v)⁻¹ * Real.exp (-η * v + a * Real.sqrt v + b)) (Set.Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  have hmeas : ContinuousOn
      (fun v : ℝ ↦ (Real.sqrt v)⁻¹ * Real.exp (-η * v + a * Real.sqrt v + b)) (Set.Ioi 0) :=
    (ContinuousOn.inv₀ (by fun_prop) fun v hv ↦ (Real.sqrt_pos.mpr hv).ne').mul (by fun_prop)
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono'
      (((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).1).const_mul
        (Real.exp (a + b)))
      (hmeas.mono Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [Real.norm_of_nonneg (by positivity),
      show (Real.sqrt v)⁻¹ = v ^ (-(1 / 2 : ℝ)) by rw [Real.sqrt_eq_rpow, Real.rpow_neg hv.1.le],
      mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [hv.1, Real.sqrt_le_one.mpr hv.2]))
      (Real.rpow_nonneg hv.1.le _)
  · refine Integrable.mono'
      (((exp_linear_sqrt_integrable hη a).mono_set (Ioi_subset_Ioi zero_le_one)).const_mul
        (Real.exp b))
      (hmeas.mono (Ioi_subset_Ioi zero_le_one) |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : (1 : ℝ) < v)
    rw [Real.norm_of_nonneg (by positivity), add_comm (-η * v + a * Real.sqrt v) b, Real.exp_add]
    exact mul_le_of_le_one_left (by positivity)
      (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hv.le))

private lemma integral_inv_sqrt_mul_exp_neg_le {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun v : ℝ ↦ (Real.sqrt v)⁻¹ * Real.exp (-α * v)) (Set.Ioi 0) ∧
      ∫ v in Set.Ioi (0 : ℝ), (Real.sqrt v)⁻¹ * Real.exp (-α * v) ≤ 3 / Real.sqrt α := by
  have hint : IntegrableOn (fun v : ℝ ↦ (Real.sqrt v)⁻¹ * Real.exp (-α * v)) (Set.Ioi 0) := by
    simpa using inv_sqrt_mul_exp_linear_sqrt_integrable hα le_rfl 0
  refine ⟨hint, ?_⟩
  set c : ℝ := α⁻¹; have hc : 0 < c := inv_pos.mpr hα
  rw [← Ioc_union_Ioi_eq_Ioi hc.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hc.le))]
  have h1 : ∫ v in Set.Ioc 0 c, (Real.sqrt v)⁻¹ * Real.exp (-α * v) ≤ 2 / Real.sqrt α := by
    refine (setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self)
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).1
      measurableSet_Ioc fun v hv ↦ ?_).trans_eq ?_
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hv.1.le]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hv.1.le _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hv.1]))
    · rw [← intervalIntegral.integral_of_le hc.le,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
        show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
        ← Real.sqrt_eq_rpow, show c = α⁻¹ from rfl, Real.sqrt_inv]; ring
  have h2 : ∫ v in Set.Ioi c, (Real.sqrt v)⁻¹ * Real.exp (-α * v) ≤ 1 / Real.sqrt α := by
    have hmono : ∫ v in Set.Ioi c, (Real.sqrt v)⁻¹ * Real.exp (-α * v) ≤
        ∫ v in Set.Ioi c, Real.sqrt α * Real.exp (-α * v) :=
      setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi hc.le))
        (((exp_neg_integrableOn_Ioi 0 hα).mono_set (Ioi_subset_Ioi hc.le)).const_mul (Real.sqrt α))
        measurableSet_Ioi fun v hv ↦ mul_le_mul_of_nonneg_right
          (inv_le_of_inv_le₀ (Real.sqrt_pos.mpr hα)
            ((Real.sqrt_inv α).symm.trans_le (Real.sqrt_le_sqrt (show c < v from hv).le)))
          (Real.exp_pos _).le
    have hle0 : ∫ v in Set.Ioi c, Real.exp (-α * v) ≤ α⁻¹ :=
      (setIntegral_mono_set (exp_neg_integrableOn_Ioi 0 hα)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        (ae_of_all _ fun _ hx ↦ Ioi_subset_Ioi hc.le hx)).trans_eq
        (by simpa [div_eq_inv_mul] using integral_pow_mul_exp_neg_real hα 0)
    rw [integral_const_mul] at hmono
    refine hmono.trans ((mul_le_mul_of_nonneg_left hle0 (Real.sqrt_nonneg α)).trans_eq ?_)
    have hne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    field_simp [hα.ne', hne]; exact Real.sq_sqrt hα.le
  exact (add_le_add h1 h2).trans_eq (by ring)

private lemma continuous_besselJ_one : Continuous (Real.besselJ 1) := by
  simpa using Real.continuous_besselJ_int 1

private lemma sqrt_one_add_div_le {lam v : ℝ} (hlam : 0 < lam) (hv : 0 ≤ v) :
    Real.sqrt (1 + v / lam) ≤ 1 + v / (2 * lam) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : v / lam = 2 * (v / (2 * lam)) := by field_simp [hlam.ne']
  nlinarith [sq_nonneg (v / (2 * lam))]

private lemma kernel_mul_exp_le {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ} {lam C_f : ℝ}
    (hlam : 0 < lam) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖((f x y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ)‖ ≤ C_f := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_bdd hx hy).1,
    abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (hf_bdd hx hy).1 (Real.exp_le_one_iff.mpr (by
    nlinarith [degreeFn_nonneg hμ (fun _ _ hx' hy' ↦ (hf_bdd hx' hy').1) hy]))).trans
    (hf_bdd hx hy).2

private abbrev phiBessel (lam : ℝ) (z : ℂ) (φ : WeightedContSpace) (y u : ℝ) : ℂ :=
  besselTransform z
    (fun v ↦ Complex.exp ((lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam)))) u

private abbrev phiBesselIntegrand (lam : ℝ) (z : ℂ) (φ : WeightedContSpace) (y u v : ℝ) : ℂ :=
  ((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
    Complex.exp (Complex.I * (v : ℂ) * z) *
    Complex.exp ((lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam)))

private def IsKhorunzhyValid (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (lam : ℝ) (z : ℂ) :
    Prop :=
  0 < lam ∧ 0 < z.im ∧ (μ_w : Measure ℝ) (Set.Iio 0) = 0 ∧
    ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0) ∧
    ∃ C_f : ℝ, 0 ≤ C_f ∧ ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f

private def khorunzhyRaw (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (lam : ℝ) (z : ℂ)
    (φ : WeightedContSpace) (x u : ℝ) : ℂ :=
  (degreeFn f μ_w x : ℂ) -
    ∫ y, ((f x y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) * phiBessel lam z φ y u
      ∂(μ_w : Measure ℝ)

private lemma khorunzhy_integrand_le {lam : ℝ} (hlam : 0 < lam) (z : ℂ) (φ : WeightedContSpace)
    (y u : ℝ) {v : ℝ} (hv : 0 < v) :
    ‖phiBesselIntegrand lam z φ y u v‖ ≤
      (Real.sqrt v)⁻¹ * Real.exp (-z.im * v + Real.sqrt lam * ‖φ‖ * Real.sqrt v + lam * ‖φ‖) := by
  have hj : |Real.besselJ 1 (2 * Real.sqrt (u * v))| ≤ 1 := by
    simpa using Real.abs_besselJ_int_le_one 1 (2 * Real.sqrt (u * v))
  have hphi : ‖(lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam))‖ ≤
      Real.sqrt lam * ‖φ‖ * Real.sqrt v + lam * ‖φ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    have h1 := φ.norm_apply_le (Real.toNNReal y) (Real.toNNReal (v / lam))
    rw [Real.coe_toNNReal (v / lam) (div_nonneg hv.le hlam.le)] at h1
    have hrt : Real.sqrt (1 + v / lam) ≤ 1 + Real.sqrt (v / lam) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        rw [add_sq, Real.sq_sqrt (by positivity)]; nlinarith [Real.sqrt_nonneg (v / lam)]⟩
    have hlam_rt : lam * Real.sqrt (v / lam) = Real.sqrt lam * Real.sqrt v := by
      rw [Real.sqrt_div hv.le]; have hne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
      field_simp [hne]; rw [Real.sq_sqrt hlam.le]
    calc lam * ‖φ (Real.toNNReal y, Real.toNNReal (v / lam))‖
        ≤ lam * (‖φ‖ * (1 + Real.sqrt (v / lam))) :=
          mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) hlam.le
      _ = Real.sqrt lam * ‖φ‖ * Real.sqrt v + lam * ‖φ‖ := by
          rw [show lam * (‖φ‖ * (1 + Real.sqrt (v / lam))) =
            ‖φ‖ * (lam * Real.sqrt (v / lam)) + lam * ‖φ‖ by ring, hlam_rt]; ring
  have hre2 := ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hphi
  rw [phiBesselIntegrand, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (Real.sqrt_pos.mpr hv), Complex.norm_exp, Complex.norm_exp,
    show (Complex.I * (v : ℂ) * z).re = -z.im * v by simp [Complex.mul_re]; ring, mul_assoc,
    ← Real.exp_add]
  exact mul_le_mul
    (by simpa [div_eq_mul_inv] using div_le_div_of_nonneg_right hj (Real.sqrt_nonneg v))
    (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)

private lemma khorunzhy_inner_props {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam C_f : ℝ} {z : ℂ} (hlam : 0 < lam) (hz : 0 < z.im)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0)) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f) (φ : WeightedContSpace) :
    let D := fun v : ℝ ↦
      (Real.sqrt v)⁻¹ * Real.exp (-z.im * v + Real.sqrt lam * ‖φ‖ * Real.sqrt v + lam * ‖φ‖)
    (∀ y u : ℝ, IntegrableOn (phiBesselIntegrand lam z φ y u) (Set.Ioi 0)) ∧
    Continuous (fun q : ℝ≥0 × ℝ≥0 ↦ besselTransform z
      (fun v ↦ Complex.exp ((lam : ℂ) * φ (q.1, Real.toNNReal (v / lam)))) (q.2 : ℝ)) ∧
    (∀ y : ℝ, ∀ u : ℝ≥0,
      ‖phiBessel lam z φ y (u : ℝ)‖ ≤ Real.sqrt (u : ℝ) * ∫ v in Set.Ioi 0, D v) ∧
    (∀ x u : ℝ≥0, Integrable (fun y : ℝ ↦
      ((f (x : ℝ) y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) * phiBessel lam z φ y (u : ℝ))
      (μ_w : Measure ℝ)) := by
  intro D
  have hD_int : IntegrableOn D (Set.Ioi 0) :=
    inv_sqrt_mul_exp_linear_sqrt_integrable hz (by positivity) (lam * ‖φ‖)
  have hFv_meas (y u : ℝ) :
      AEStronglyMeasurable (phiBesselIntegrand lam z φ y u) (volume.restrict (Set.Ioi 0)) :=
    (ContinuousOn.mul (ContinuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div
        ((continuous_besselJ_one.comp (continuous_const.mul
          (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)))).continuousOn)
        (by fun_prop) fun v hv ↦ (Real.sqrt_pos.mpr hv).ne')) (by fun_prop))
      (Complex.continuous_exp.comp (continuous_const.mul (φ.continuous_toFun.comp
        (continuous_const.prodMk (continuous_real_toNNReal.comp
          (continuous_id.div_const lam)))))).continuousOn).aestronglyMeasurable measurableSet_Ioi
  have hFv_int (y u : ℝ) := Integrable.mono' hD_int (hFv_meas y u) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hvpos
    exact khorunzhy_integrand_le hlam z φ y u hvpos)
  have hB_cont : Continuous (fun q : ℝ≥0 × ℝ≥0 ↦ besselTransform z
      (fun v ↦ Complex.exp ((lam : ℂ) * φ (q.1, Real.toNNReal (v / lam)))) (q.2 : ℝ)) := by
    refine (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (NNReal.continuous_coe.comp continuous_snd))).mul
      (MeasureTheory.continuous_of_dominated
        (fun q ↦ (hFv_meas (q.1 : ℝ) (q.2 : ℝ)).congr
          (ae_of_all _ fun v ↦ by simp [phiBesselIntegrand, Real.toNNReal_coe]))
        (fun q ↦ by filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hvpos
                    simpa [D, phiBesselIntegrand, Real.toNNReal_coe] using
                      khorunzhy_integrand_le hlam z φ (q.1 : ℝ) (q.2 : ℝ) hvpos)
        hD_int ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    exact ((Complex.continuous_ofReal.comp ((continuous_besselJ_one.comp (continuous_const.mul
      (Real.continuous_sqrt.comp ((NNReal.continuous_coe.comp continuous_snd).mul
        continuous_const)))).div_const _)).mul continuous_const).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (φ.continuous_toFun.comp (continuous_fst.prodMk continuous_const))))
  have hB_le (y : ℝ) (u : ℝ≥0) :
      ‖phiBessel lam z φ y (u : ℝ)‖ ≤ Real.sqrt (u : ℝ) * ∫ v in Set.Ioi 0, D v := by
    rw [phiBessel, besselTransform_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hD_int (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hvpos
      exact khorunzhy_integrand_le hlam z φ y (u : ℝ) hvpos)) (Real.sqrt_nonneg _)
  refine ⟨hFv_int, hB_cont, hB_le, fun x u ↦ ?_⟩
  have hcont_y : Continuous (fun y : ℝ ↦
      ((f (x : ℝ) (max 0 y) * Real.exp (-lam * degreeFn f μ_w (max 0 y)) : ℝ) : ℂ) *
        phiBessel lam z φ y (u : ℝ)) :=
    (Complex.continuous_ofReal.comp
      ((hf_cont.comp_continuous (continuous_const.prodMk (continuous_const.max continuous_id))
          fun y ↦ ⟨x.coe_nonneg, le_max_left 0 y⟩).mul
        (Real.continuous_exp.comp (continuous_const.mul
          ((continuousOn_degreeFn hμ hf_cont hf_bdd).comp_continuous
            (continuous_const.max continuous_id) fun y ↦ le_max_left 0 y))))).mul
      (hB_cont.comp (continuous_real_toNNReal.prodMk continuous_const))
  refine Integrable.mono' (integrable_const (C_f * (Real.sqrt (u : ℝ) * ∫ v in Set.Ioi 0, D v)))
    (hcont_y.aestronglyMeasurable.congr
      (by filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with y hy
          rw [max_eq_right hy])) ?_
  filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with y hy
  rw [norm_mul]
  exact mul_le_mul (kernel_mul_exp_le hlam hμ hf_bdd x.coe_nonneg hy) (hB_le y u)
    (norm_nonneg _) hCf

private lemma khorunzhyRaw_mem_weighted {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam : ℝ} {z : ℂ} (hv : IsKhorunzhyValid f μ_w lam z) (φ : WeightedContSpace) :
    Continuous (fun p : ℝ≥0 × ℝ≥0 ↦ khorunzhyRaw f μ_w lam z φ (p.1 : ℝ) (p.2 : ℝ)) ∧
      ∃ C : ℝ, ∀ p : ℝ≥0 × ℝ≥0,
        ‖khorunzhyRaw f μ_w lam z φ (p.1 : ℝ) (p.2 : ℝ)‖ ≤ C * Real.sqrt (1 + (p.2 : ℝ)) := by
  obtain ⟨hlam, hz, hμ, hf_cont, C_f, hCf, hf_bdd⟩ := hv
  obtain ⟨_, hB_cont, hB_le, hout_int⟩ := khorunzhy_inner_props hlam hz hμ hf_cont hCf hf_bdd φ
  set ID : ℝ := ∫ v in Set.Ioi (0 : ℝ),
    (Real.sqrt v)⁻¹ * Real.exp (-z.im * v + Real.sqrt lam * ‖φ‖ * Real.sqrt v + lam * ‖φ‖)
  have hID_nn : 0 ≤ ID := integral_nonneg fun _ ↦ by positivity
  refine ⟨?_, ⟨C_f + C_f * ID, fun p ↦ ?_⟩⟩
  · refine (Complex.continuous_ofReal.comp
      (((continuousOn_degreeFn hμ hf_cont hf_bdd).comp_continuous NNReal.continuous_coe
        fun x : ℝ≥0 ↦ x.coe_nonneg).comp continuous_fst)).sub
      (continuous_iff_continuousAt.mpr fun p₀ ↦ ?_)
    have hU : {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) < (p₀.2 : ℝ) + 1} ∈ 𝓝 p₀ :=
      (isOpen_lt (NNReal.continuous_coe.comp continuous_snd) continuous_const).mem_nhds
        (by dsimp; linarith)
    refine MeasureTheory.continuousAt_of_dominated
      (Eventually.of_forall fun p ↦ (hout_int p.1 p.2).aestronglyMeasurable) ?_
      (integrable_const (C_f * (Real.sqrt ((p₀.2 : ℝ) + 1) * ID))) ?_
    · filter_upwards [hU] with p hp
      filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with y hy
      rw [norm_mul]
      exact mul_le_mul (kernel_mul_exp_le hlam hμ hf_bdd p.1.coe_nonneg hy)
        ((hB_le y p.2).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp.le) hID_nn))
        (norm_nonneg _) hCf
    · filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with y hy
      exact ((Complex.continuous_ofReal.comp ((hf_cont.comp_continuous
        ((NNReal.continuous_coe.comp continuous_fst).prodMk continuous_const)
        fun p ↦ ⟨p.1.coe_nonneg, hy⟩).mul continuous_const)).mul
        (hB_cont.comp (continuous_const.prodMk continuous_snd))).continuousAt
  · rw [khorunzhyRaw]
    have hd_le : ‖(degreeFn f μ_w (p.1 : ℝ) : ℂ)‖ ≤ C_f * Real.sqrt (1 + (p.2 : ℝ)) := by
      rw [Complex.norm_real, Real.norm_of_nonneg
        (degreeFn_nonneg hμ (fun _ _ hx hy ↦ (hf_bdd hx hy).1) p.1.coe_nonneg)]
      exact (degreeFn_le hμ hf_cont hf_bdd p.1.coe_nonneg).trans
        (le_mul_of_one_le_right hCf (Real.one_le_sqrt.mpr (by linarith [p.2.coe_nonneg])))
    have hint_le : ‖∫ y, ((f (p.1 : ℝ) y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
        phiBessel lam z φ y (p.2 : ℝ) ∂(μ_w : Measure ℝ)‖ ≤
        (C_f * ID) * Real.sqrt (1 + (p.2 : ℝ)) := by
      refine (norm_integral_le_of_norm_le
        (integrable_const ((C_f * ID) * Real.sqrt (1 + (p.2 : ℝ)))) ?_).trans_eq (by simp)
      filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with y hy
      rw [norm_mul]
      exact (mul_le_mul (kernel_mul_exp_le hlam hμ hf_bdd p.1.coe_nonneg hy)
        ((hB_le y p.2).trans (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (by linarith : (p.2 : ℝ) ≤ 1 + (p.2 : ℝ))) hID_nn))
        (norm_nonneg _) hCf).trans_eq (by ring)
    exact (norm_sub_le _ _).trans ((add_le_add hd_le hint_le).trans_eq (by ring))

/-- Khorunzhy fixed-point operator on `WeightedContSpace` associated to connectivity kernel `f`,
weight law `μ_w`, sparsity parameter `lam > 0`, and spectral parameter `z` (`0 < z.im`). -/
def khorunzhyOp (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (lam : ℝ) (z : ℂ)
    (φ : WeightedContSpace) : WeightedContSpace := by
  classical
  exact if hv : IsKhorunzhyValid f μ_w lam z then
    ⟨fun p ↦ khorunzhyRaw f μ_w lam z φ (p.1 : ℝ) (p.2 : ℝ),
      (khorunzhyRaw_mem_weighted hv φ).1, (khorunzhyRaw_mem_weighted hv φ).2⟩
  else 0

/-- Pointwise integral formula for `khorunzhyOp` on `ℝ≥0 × ℝ≥0` when `0 < lam`, `0 < z.im`,
`μ_w((-∞, 0)) = 0`, and `f` is continuous, nonnegative, and bounded on `[0, ∞)²`. -/
theorem khorunzhyOp_apply {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ} {lam C_f : ℝ} {z : ℂ}
    (hlam : 0 < lam) (hz : 0 < z.im) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0)) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f)
    (φ : WeightedContSpace) (x u : ℝ≥0) :
    khorunzhyOp f μ_w lam z φ (x, u) =
      (degreeFn f μ_w (x : ℝ) : ℂ) -
        ∫ y, ((f (x : ℝ) y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
          besselTransform z
            (fun v ↦ Complex.exp ((lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam))))
            (u : ℝ) ∂(μ_w : Measure ℝ) := by
  have hv : IsKhorunzhyValid f μ_w lam z := ⟨hlam, hz, hμ, hf_cont, C_f, hCf, hf_bdd⟩
  rw [khorunzhyOp]; split_ifs; rfl

/-- Explicit imaginary-part threshold above which `khorunzhyOp f μ_w lam z` maps
`Metric.closedBall 0 R` into `Metric.closedBall 0 (2 * C_f)` and is `(1 / 2)`-contractive. -/
def khorunzhyImThreshold (lam C_f R : ℝ) : ℝ :=
  R + 1 / (2 * lam) + (3 * Real.exp (2 * lam * R)) ^ 2 +
    (6 * C_f * lam * Real.exp (2 * lam * R)) ^ 2 + 1

theorem khorunzhyImThreshold_def (lam C_f R : ℝ) :
    khorunzhyImThreshold lam C_f R = R + 1 / (2 * lam) + (3 * Real.exp (2 * lam * R)) ^ 2 +
      (6 * C_f * lam * Real.exp (2 * lam * R)) ^ 2 + 1 := by rfl

/-- Monotonicity of `khorunzhyImThreshold lam C_f` in the ball radius `R`. -/
theorem khorunzhyImThreshold_mono {lam C_f R₁ R₂ : ℝ} (hlam : 0 < lam) (hCf : 0 ≤ C_f)
    (hR : R₁ ≤ R₂) : khorunzhyImThreshold lam C_f R₁ ≤ khorunzhyImThreshold lam C_f R₂ := by
  rw [khorunzhyImThreshold_def, khorunzhyImThreshold_def]
  have hexp : Real.exp (2 * lam * R₁) ≤ Real.exp (2 * lam * R₂) :=
    Real.exp_le_exp.mpr (by nlinarith)
  gcongr

private lemma norm_lam_mul_apply_le {lam R v : ℝ} (hlam : 0 < lam) (hR : 0 ≤ R) (hv : 0 ≤ v)
    {φ : WeightedContSpace} (hφ : ‖φ‖ ≤ R) (y : ℝ) :
    ‖(lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam))‖ ≤ lam * R + (R / 2) * v := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  have h1 := φ.norm_apply_le (Real.toNNReal y) (Real.toNNReal (v / lam))
  rw [Real.coe_toNNReal (v / lam) (div_nonneg hv hlam.le)] at h1
  exact (mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul hφ (sqrt_one_add_div_le hlam hv) (Real.sqrt_nonneg _) hR))
    hlam.le).trans_eq (by field_simp [hlam.ne'])

/-- Above `khorunzhyImThreshold lam C_f R`, `khorunzhyOp` maps `Metric.closedBall 0 R` into
`Metric.closedBall 0 (2 * C_f)`. -/
theorem khorunzhyOp_mapsTo_closedBall_two_mul {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam C_f R : ℝ} {z : ℂ} (hlam : 0 < lam) (hCf : 0 ≤ C_f) (hR : 0 ≤ R)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f)
    (hz : khorunzhyImThreshold lam C_f R ≤ z.im) :
    MapsTo (khorunzhyOp f μ_w lam z) (Metric.closedBall (0 : WeightedContSpace) R)
      (Metric.closedBall (0 : WeightedContSpace) (2 * C_f)) := by
  intro φ hφ; rw [Metric.mem_closedBall, dist_zero_right] at hφ ⊢
  set α : ℝ := z.im - R - 1 / (2 * lam)
  have hα_ge : (3 * Real.exp (2 * lam * R)) ^ 2 + 1 ≤ α := by
    rw [khorunzhyImThreshold_def] at hz
    linarith [sq_nonneg (6 * C_f * lam * Real.exp (2 * lam * R))]
  have hα : 0 < α := by linarith [sq_nonneg (3 * Real.exp (2 * lam * R))]
  have hz_pos : 0 < z.im := by linarith [show 0 < 1 / (2 * lam) by positivity]
  obtain ⟨hI_int, hI_le⟩ := integral_inv_sqrt_mul_exp_neg_le hα
  have hratio : Real.exp (2 * lam * R) * (3 / Real.sqrt α) ≤ 1 := by
    rw [mul_div_assoc', mul_comm _ 3, div_le_one (Real.sqrt_pos.mpr hα)]
    exact Real.le_sqrt_of_sq_le (by linarith)
  rw [WeightedContSpace.norm_le_iff (by positivity)]; intro ⟨x, u⟩
  rw [khorunzhyOp_apply hlam hz_pos hμ hf_cont hCf hf_bdd φ x u]
  have hd_le : ‖(degreeFn f μ_w (x : ℝ) : ℂ)‖ ≤ C_f * Real.sqrt (1 + (u : ℝ)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg
      (degreeFn_nonneg hμ (fun _ _ hx' hy' ↦ (hf_bdd hx' hy').1) x.coe_nonneg)]
    exact (degreeFn_le hμ hf_cont hf_bdd x.coe_nonneg).trans
      (le_mul_of_one_le_right hCf (Real.one_le_sqrt.mpr (by linarith [u.coe_nonneg])))
  have hbessel_le (y : ℝ) : ‖phiBessel lam z φ y (u : ℝ)‖ ≤ Real.sqrt (1 + (u : ℝ)) := by
    rw [phiBessel, besselTransform_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hpt : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ‖phiBesselIntegrand lam z φ y (u : ℝ) v‖ ≤
          Real.exp (2 * lam * R) * ((Real.sqrt v)⁻¹ * Real.exp (-α * v)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hvpos
      have hj : |Real.besselJ 1 (2 * Real.sqrt ((u : ℝ) * v))| ≤ 1 := by
        simpa using Real.abs_besselJ_int_le_one 1 (2 * Real.sqrt ((u : ℝ) * v))
      have hphi_norm : ‖(lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam))‖ ≤
          2 * lam * R + (R + 1 / (2 * lam)) * v := by
        linarith [norm_lam_mul_apply_le hlam hR hvpos.le hφ y, mul_nonneg hlam.le hR,
          mul_nonneg (show 0 ≤ R / 2 + 1 / (2 * lam) by positivity) hvpos.le]
      have hre2 := ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hphi_norm
      rw [phiBesselIntegrand, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.sqrt_pos.mpr hvpos), Complex.norm_exp, Complex.norm_exp,
        show (Complex.I * (v : ℂ) * z).re = -z.im * v by simp [Complex.mul_re]; ring, mul_assoc,
        ← Real.exp_add, show Real.exp (2 * lam * R) * ((Real.sqrt v)⁻¹ * Real.exp (-α * v)) =
          (Real.sqrt v)⁻¹ * Real.exp (2 * lam * R + -α * v) by rw [Real.exp_add]; ring]
      exact mul_le_mul
        (by simpa [div_eq_mul_inv] using div_le_div_of_nonneg_right hj (Real.sqrt_nonneg v))
        (Real.exp_le_exp.mpr (by dsimp [α]; linarith)) (by positivity) (by positivity)
    have hint_v := norm_integral_le_of_norm_le (hI_int.const_mul _) hpt
    rw [integral_const_mul] at hint_v
    exact (mul_le_mul_of_nonneg_left hint_v (Real.sqrt_nonneg _)).trans
      ((mul_le_of_le_one_right (Real.sqrt_nonneg _)
        ((mul_le_mul_of_nonneg_left hI_le (Real.exp_pos _).le).trans hratio)).trans
        (Real.sqrt_le_sqrt (by linarith)))
  have hout_le : ‖∫ y, ((f (x : ℝ) y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
      phiBessel lam z φ y (u : ℝ) ∂(μ_w : Measure ℝ)‖ ≤ C_f * Real.sqrt (1 + (u : ℝ)) := by
    refine (norm_integral_le_of_norm_le (integrable_const (C_f * Real.sqrt (1 + (u : ℝ)))) ?_)
      |>.trans_eq (by simp)
    filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with y hy
    rw [norm_mul]; exact mul_le_mul (kernel_mul_exp_le hlam hμ hf_bdd x.coe_nonneg hy)
      (hbessel_le y) (norm_nonneg _) hCf
  exact (norm_sub_le _ _).trans ((add_le_add hd_le hout_le).trans_eq (by ring))

/-- Self-mapping property of `khorunzhyOp` on `Metric.closedBall 0 R` for `2 * C_f ≤ R` and
`khorunzhyImThreshold lam C_f R ≤ z.im`. -/
theorem khorunzhyOp_mapsTo_closedBall {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam C_f R : ℝ} {z : ℂ} (hlam : 0 < lam) (hCf : 0 ≤ C_f) (hR : 2 * C_f ≤ R)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f)
    (hz : khorunzhyImThreshold lam C_f R ≤ z.im) :
    MapsTo (khorunzhyOp f μ_w lam z) (Metric.closedBall 0 R) (Metric.closedBall 0 R) :=
  (khorunzhyOp_mapsTo_closedBall_two_mul hlam hCf (by linarith) hμ hf_cont hf_bdd hz).mono_right
    (Metric.closedBall_subset_closedBall hR)

/-- Above `khorunzhyImThreshold lam C_f R`, `khorunzhyOp` is `(1 / 2)`-Lipschitz on
`Metric.closedBall 0 R`. -/
theorem khorunzhyOp_lipschitzOnWith_half {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam C_f R : ℝ} {z : ℂ} (hlam : 0 < lam) (hCf : 0 ≤ C_f) (hR : 0 ≤ R)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f)
    (hz : khorunzhyImThreshold lam C_f R ≤ z.im) :
    LipschitzOnWith (1 / 2 : ℝ≥0) (khorunzhyOp f μ_w lam z)
      (Metric.closedBall (0 : WeightedContSpace) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun φ₁ hφ₁ φ₂ hφ₂ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hφ₁ hφ₂
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  set α : ℝ := z.im - R - 1 / (2 * lam)
  have hα_ge : (6 * C_f * lam * Real.exp (2 * lam * R)) ^ 2 + 1 ≤ α := by
    rw [khorunzhyImThreshold_def] at hz; linarith [sq_nonneg (3 * Real.exp (2 * lam * R))]
  have hα : 0 < α := by linarith [sq_nonneg (6 * C_f * lam * Real.exp (2 * lam * R))]
  have hz_pos : 0 < z.im := by linarith [show 0 < 1 / (2 * lam) by positivity]
  obtain ⟨hI_int, hI_le⟩ := integral_inv_sqrt_mul_exp_neg_le hα
  have hratio : C_f * (lam * Real.exp (2 * lam * R) * (3 / Real.sqrt α)) ≤ 1 / 2 := by
    rw [show C_f * (lam * Real.exp (2 * lam * R) * (3 / Real.sqrt α)) =
      (3 * C_f * lam * Real.exp (2 * lam * R)) / Real.sqrt α by ring,
      div_le_iff₀ (Real.sqrt_pos.mpr hα)]
    linarith [Real.le_sqrt_of_sq_le (show (6 * C_f * lam * Real.exp (2 * lam * R)) ^ 2 ≤ α by
      linarith)]
  rw [WeightedContSpace.norm_le_iff (by positivity)]; intro ⟨x, u⟩
  rw [WeightedContSpace.sub_apply, khorunzhyOp_apply hlam hz_pos hμ hf_cont hCf hf_bdd φ₁ x u,
    khorunzhyOp_apply hlam hz_pos hμ hf_cont hCf hf_bdd φ₂ x u, sub_sub_sub_cancel_left]
  obtain ⟨hFv₁, _, _, hout₁⟩ := khorunzhy_inner_props hlam hz_pos hμ hf_cont hCf hf_bdd φ₁
  obtain ⟨hFv₂, _, _, hout₂⟩ := khorunzhy_inner_props hlam hz_pos hμ hf_cont hCf hf_bdd φ₂
  rw [← integral_sub (hout₂ x u) (hout₁ x u)]
  have hbessel_diff (y : ℝ) : ‖phiBessel lam z φ₂ y (u : ℝ) - phiBessel lam z φ₁ y (u : ℝ)‖ ≤
      (lam * Real.exp (2 * lam * R) * (3 / Real.sqrt α) * ‖φ₁ - φ₂‖) *
        Real.sqrt (1 + (u : ℝ)) := by
    rw [phiBessel, phiBessel, besselTransform_def, besselTransform_def, ← mul_sub,
      ← integral_sub (hFv₂ y (u : ℝ)) (hFv₁ y (u : ℝ)), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    set c₀ : ℝ := lam * Real.exp (2 * lam * R) * ‖φ₁ - φ₂‖; have hc₀ : 0 ≤ c₀ := by positivity
    have hpt : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ‖phiBesselIntegrand lam z φ₂ y (u : ℝ) v - phiBesselIntegrand lam z φ₁ y (u : ℝ) v‖ ≤
          c₀ * ((Real.sqrt v)⁻¹ * Real.exp (-α * v)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hvpos
      have hj : |Real.besselJ 1 (2 * Real.sqrt ((u : ℝ) * v))| ≤ 1 := by
        simpa using Real.abs_besselJ_int_le_one 1 (2 * Real.sqrt ((u : ℝ) * v))
      have hrt_exp : Real.sqrt (1 + v / lam) ≤ Real.exp ((1 / (2 * lam)) * v) :=
        (sqrt_one_add_div_le hlam hvpos.le).trans
          ((by ring : 1 + v / (2 * lam) = 1 / (2 * lam) * v + 1).le.trans (Real.add_one_le_exp _))
      set w₁ : ℂ := (lam : ℂ) * φ₁ (Real.toNNReal y, Real.toNNReal (v / lam))
      set w₂ : ℂ := (lam : ℂ) * φ₂ (Real.toNNReal y, Real.toNNReal (v / lam))
      have hw_diff : ‖w₂ - w₁‖ ≤ lam * ‖φ₁ - φ₂‖ * Real.exp ((1 / (2 * lam)) * v) := by
        rw [show w₂ - w₁ = (lam : ℂ) * (φ₂ - φ₁) (Real.toNNReal y, Real.toNNReal (v / lam)) by
          simp [w₁, w₂, mul_sub], norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le,
          norm_sub_rev φ₁ φ₂]
        have h1 := (φ₂ - φ₁).norm_apply_le (Real.toNNReal y) (Real.toNNReal (v / lam))
        rw [Real.coe_toNNReal (v / lam) (div_nonneg hvpos.le hlam.le)] at h1
        exact (mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_left hrt_exp (norm_nonneg _))) hlam.le).trans_eq (by ring)
      have hw_sum : ‖w₂‖ + ‖w₁‖ ≤ 2 * lam * R + R * v := by
        linarith [norm_lam_mul_apply_le hlam hR hvpos.le hφ₂ y,
          norm_lam_mul_apply_le hlam hR hvpos.le hφ₁ y]
      have hexp_diff : ‖Complex.exp w₂ - Complex.exp w₁‖ ≤
          lam * ‖φ₁ - φ₂‖ * Real.exp (2 * lam * R + (R + 1 / (2 * lam)) * v) :=
        ((norm_exp_sub_exp_le w₂ w₁).trans (mul_le_mul hw_diff (Real.exp_le_exp.mpr hw_sum)
          (Real.exp_pos _).le (by positivity))).trans_eq
          (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
      rw [phiBesselIntegrand, phiBesselIntegrand, ← mul_sub, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr hvpos), Complex.norm_exp,
        show (Complex.I * (v : ℂ) * z).re = -z.im * v by simp [Complex.mul_re]; ring]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right
        (by simpa [div_eq_mul_inv] using div_le_div_of_nonneg_right hj (Real.sqrt_nonneg v))
        (Real.exp_pos _).le) hexp_diff (norm_nonneg _) (by positivity)).trans_eq ?_
      dsimp [c₀, α]; rw [Real.exp_add]
      have hexp_eq : Real.exp (-z.im * v) * Real.exp ((R + 1 / (2 * lam)) * v) =
          Real.exp (-(z.im - R - 1 / (2 * lam)) * v) := by rw [← Real.exp_add]; congr 1; ring
      rw [show (Real.sqrt v)⁻¹ * Real.exp (-z.im * v) *
          (lam * ‖φ₁ - φ₂‖ * (Real.exp (2 * lam * R) * Real.exp ((R + 1 / (2 * lam)) * v))) =
        lam * Real.exp (2 * lam * R) * ‖φ₁ - φ₂‖ *
          ((Real.sqrt v)⁻¹ * (Real.exp (-z.im * v) * Real.exp ((R + 1 / (2 * lam)) * v))) by ring,
        hexp_eq]
    have hint_v := norm_integral_le_of_norm_le (hI_int.const_mul c₀) hpt
    rw [integral_const_mul] at hint_v
    exact ((mul_le_mul_of_nonneg_left (hint_v.trans (mul_le_mul_of_nonneg_left hI_le hc₀))
      (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by linarith : (u : ℝ) ≤ 1 + (u : ℝ))) (by positivity))).trans_eq
      (by dsimp [c₀]; ring)
  refine (norm_integral_le_of_norm_le
    (integrable_const ((1 / 2 * ‖φ₁ - φ₂‖) * Real.sqrt (1 + (u : ℝ)))) ?_).trans_eq (by simp)
  filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with y hy
  rw [← mul_sub, norm_mul]
  refine (mul_le_mul (kernel_mul_exp_le hlam hμ hf_bdd x.coe_nonneg hy) (hbessel_diff y)
    (norm_nonneg _) hCf).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hratio
    (show 0 ≤ ‖φ₁ - φ₂‖ * Real.sqrt (1 + (u : ℝ)) by positivity)]

/-- Restriction of `khorunzhyOp f μ_w lam z` to `Metric.closedBall 0 R` (`2 * C_f ≤ R`) is a
`(1 / 2)`-contraction above `khorunzhyImThreshold lam C_f R`. -/
theorem khorunzhyOp_contractingWith {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam C_f R : ℝ} {z : ℂ} (hlam : 0 < lam) (hCf : 0 ≤ C_f) (hR : 2 * C_f ≤ R)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f)
    (hz : khorunzhyImThreshold lam C_f R ≤ z.im) :
    ContractingWith (1 / 2 : ℝ≥0)
      ((khorunzhyOp_mapsTo_closedBall hlam hCf hR hμ hf_cont hf_bdd hz).restrict
        (khorunzhyOp f μ_w lam z) _ _) :=
  ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b ↦
    (khorunzhyOp_lipschitzOnWith_half hlam hCf (by linarith) hμ hf_cont hf_bdd hz).dist_le_mul
      a.1 a.2 b.1 b.2⟩

/-- Banach fixed-point existence and uniqueness for `khorunzhyOp f μ_w lam z` in
`Metric.closedBall 0 R` (`2 * C_f ≤ R`) when `khorunzhyImThreshold lam C_f R ≤ z.im`. -/
theorem existsUnique_khorunzhyOp_fixedPoint_closedBall {f : ℝ → ℝ → ℝ}
    {μ_w : ProbabilityMeasure ℝ} {lam C_f R : ℝ} {z : ℂ}
    (hlam : 0 < lam) (hCf : 0 ≤ C_f) (hR : 2 * C_f ≤ R) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f)
    (hz : khorunzhyImThreshold lam C_f R ≤ z.im) :
    ∃! φ : WeightedContSpace,
      φ ∈ Metric.closedBall (0 : WeightedContSpace) R ∧ khorunzhyOp f μ_w lam z φ = φ := by
  let S : Set WeightedContSpace := Metric.closedBall (0 : WeightedContSpace) R
  have : Nonempty S := ⟨⟨0, Metric.mem_closedBall_self (by linarith)⟩⟩
  have : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  have hcontr := khorunzhyOp_contractingWith hlam hCf hR hμ hf_cont hf_bdd hz
  set φstar := ContractingWith.fixedPoint _ hcontr
  refine ⟨φstar.1, ⟨φstar.2, congrArg Subtype.val hcontr.fixedPoint_isFixedPt⟩, ?_⟩
  rintro ψ ⟨hψS, hψfix⟩
  exact congrArg Subtype.val (hcontr.fixedPoint_unique (x := ⟨ψ, hψS⟩) (Subtype.ext hψfix))

/-- Above `khorunzhyImThreshold lam C_f R` (`2 * C_f ≤ R`), every fixed point of `khorunzhyOp` in
`Metric.closedBall 0 R` lies in `Metric.closedBall 0 (2 * C_f)` and equals the unique fixed point
in `Metric.closedBall 0 (2 * C_f)`. -/
theorem khorunzhyOp_fixedPoint_eq_of_mem_closedBall {f : ℝ → ℝ → ℝ}
    {μ_w : ProbabilityMeasure ℝ} {lam C_f R : ℝ} {z : ℂ}
    (hlam : 0 < lam) (hCf : 0 ≤ C_f) (hR : 2 * C_f ≤ R) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f)
    (hz : khorunzhyImThreshold lam C_f R ≤ z.im) {φ ψ : WeightedContSpace}
    (hφ_ball : φ ∈ Metric.closedBall (0 : WeightedContSpace) R)
    (hφ_fix : khorunzhyOp f μ_w lam z φ = φ)
    (hψ_ball : ψ ∈ Metric.closedBall (0 : WeightedContSpace) (2 * C_f))
    (hψ_fix : khorunzhyOp f μ_w lam z ψ = ψ) :
    φ ∈ Metric.closedBall (0 : WeightedContSpace) (2 * C_f) ∧ φ = ψ := by
  obtain ⟨_, _, huniq⟩ := existsUnique_khorunzhyOp_fixedPoint_closedBall hlam hCf hR hμ hf_cont
    hf_bdd hz
  exact ⟨hφ_fix ▸ khorunzhyOp_mapsTo_closedBall_two_mul hlam hCf (by linarith) hμ hf_cont hf_bdd hz
    hφ_ball, (huniq φ ⟨hφ_ball, hφ_fix⟩).trans
      (huniq ψ ⟨Metric.closedBall_subset_closedBall hR hψ_ball, hψ_fix⟩).symm⟩

/-- Global upper-half-plane uniqueness for holomorphic fixed-point families of `khorunzhyOp`
bounded at large imaginary part. -/
theorem khorunzhyOp_fixedPoint_unique_of_differentiableOn {f : ℝ → ℝ → ℝ}
    {μ_w : ProbabilityMeasure ℝ} {lam C_f : ℝ} (hlam : 0 < lam) (hCf : 0 ≤ C_f)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f)
    {φ₁ φ₂ : ℂ → WeightedContSpace}
    (hfix₁ : ∀ z : ℂ, 0 < z.im → khorunzhyOp f μ_w lam z (φ₁ z) = φ₁ z)
    (hfix₂ : ∀ z : ℂ, 0 < z.im → khorunzhyOp f μ_w lam z (φ₂ z) = φ₂ z)
    (hhol₁ : ∀ p : ℝ≥0 × ℝ≥0, DifferentiableOn ℂ (fun z ↦ φ₁ z p) {z : ℂ | 0 < z.im})
    (hhol₂ : ∀ p : ℝ≥0 × ℝ≥0, DifferentiableOn ℂ (fun z ↦ φ₂ z p) {z : ℂ | 0 < z.im})
    (hbdd₁ : ∃ η₁ > 0, ∃ R₁ ≥ 0, ∀ z : ℂ, η₁ ≤ z.im → ‖φ₁ z‖ ≤ R₁)
    (hbdd₂ : ∃ η₂ > 0, ∃ R₂ ≥ 0, ∀ z : ℂ, η₂ ≤ z.im → ‖φ₂ z‖ ≤ R₂) :
    ∀ z : ℂ, 0 < z.im → φ₁ z = φ₂ z := by
  obtain ⟨η₁, hη₁, R₁, _, hR₁⟩ := hbdd₁; obtain ⟨η₂, hη₂, R₂, _, hR₂⟩ := hbdd₂
  set R : ℝ := max (2 * C_f) (max R₁ R₂)
  set η₀ : ℝ := max (max η₁ η₂) (khorunzhyImThreshold lam C_f R)
  have hη₀_pos : 0 < η₀ := lt_of_lt_of_le hη₁ ((le_max_left η₁ η₂).trans (le_max_left _ _))
  let z₀ : ℂ := ((η₀ + 1 : ℝ) : ℂ) * Complex.I
  have hhigh : ∀ w : ℂ, η₀ < w.im → φ₁ w = φ₂ w := fun w hw ↦ by
    obtain ⟨_, _, huniq⟩ := existsUnique_khorunzhyOp_fixedPoint_closedBall hlam hCf
      (le_max_left _ _) hμ hf_cont hf_bdd ((le_max_right _ _).trans hw.le)
    have hw₁ : φ₁ w ∈ Metric.closedBall (0 : WeightedContSpace) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR₁ w (((le_max_left η₁ η₂).trans (le_max_left _ _)).trans hw.le)).trans
        ((le_max_left R₁ R₂).trans (le_max_right _ _))
    have hw₂ : φ₂ w ∈ Metric.closedBall (0 : WeightedContSpace) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR₂ w (((le_max_right η₁ η₂).trans (le_max_left _ _)).trans hw.le)).trans
        ((le_max_right R₁ R₂).trans (le_max_right _ _))
    exact (huniq (φ₁ w) ⟨hw₁, hfix₁ w (hη₀_pos.trans hw)⟩).trans
      (huniq (φ₂ w) ⟨hw₂, hfix₂ w (hη₀_pos.trans hw)⟩).symm
  have hU_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  intro z hz; ext p
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((hhol₁ p).analyticOnNhd hU_open) ((hhol₂ p).analyticOnNhd hU_open)
    (convex_halfSpace_im_gt 0).isPreconnected
    (show z₀ ∈ {w : ℂ | 0 < w.im} by simp [z₀]; linarith) ?_ hz
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
    (show η₀ < z₀.im by simp [z₀])] with w hw
  exact congrArg (fun g : WeightedContSpace ↦ g p) (hhigh w hw)

/-! ### Section 3: Dense Stieltjes contraction, global uniqueness, and sign counterexample -/

/-- Closed subset of bounded continuous functions `h : ℝ≥0 →ᵇ ℂ` with nonnegative imaginary part. -/
abbrev DenseStieltjesSpace := {h : ℝ≥0 →ᵇ ℂ // ∀ x : ℝ≥0, 0 ≤ (h x).im}

private lemma denseStieltjesSpace_isClosed :
    IsClosed {h : ℝ≥0 →ᵇ ℂ | ∀ x : ℝ≥0, 0 ≤ (h x).im} := by
  rw [show {h : ℝ≥0 →ᵇ ℂ | ∀ x : ℝ≥0, 0 ≤ (h x).im} =
    ⋂ x : ℝ≥0, {h : ℝ≥0 →ᵇ ℂ | 0 ≤ (h x).im} by ext h; simp]
  exact isClosed_iInter fun x ↦ isClosed_le continuous_const
    (Complex.continuous_im.comp (BoundedContinuousFunction.evalCLM ℂ x).continuous)

private lemma dense_denom_im_ge {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (hf_nn : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y)
    {H : ℝ → ℂ} (hH_im : ∀ y : ℝ, 0 ≤ y → 0 ≤ (H y).im) (z : ℂ) {x : ℝ} (hx : 0 ≤ x)
    (hint : Integrable (fun y ↦ (f x y : ℂ) * H y) (μ_w : Measure ℝ)) :
    z.im ≤ (z + ∫ y, (f x y : ℂ) * H y ∂(μ_w : Measure ℝ)).im := by
  rw [Complex.add_im, le_add_iff_nonneg_right, ← Complex.imCLM_apply,
    ← Complex.imCLM.integral_comp_comm hint]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with y hy
  simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero]
  exact mul_nonneg (hf_nn hx hy) (hH_im y hy)

private lemma dense_inv_sub_le {η : ℝ} (hη : 0 < η) {d₁ d₂ : ℂ}
    (hd₁ : η ≤ d₁.im) (hd₂ : η ≤ d₂.im) : ‖-d₁⁻¹ - (-d₂⁻¹)‖ ≤ ‖d₁ - d₂‖ / η ^ 2 := by
  have hn₁ : η ≤ ‖d₁‖ := hd₁.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hn₂ : η ≤ ‖d₂‖ := hd₂.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hne₁ : d₁ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hn₁; linarith
  have hne₂ : d₂ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hn₂; linarith
  rw [show -d₁⁻¹ - (-d₂⁻¹) = (d₁ - d₂) / (d₁ * d₂) by field_simp [hne₁, hne₂]; ring,
    norm_div, norm_mul, sq]
  exact div_le_div₀ (norm_nonneg _) le_rfl (mul_pos hη hη)
    (mul_le_mul hn₁ hn₂ hη.le (hη.le.trans hn₁))

private lemma integrable_dense_kernel_mul {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ} {C_f : ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f)
    (h : ℝ≥0 →ᵇ ℂ) (x : ℝ≥0) :
    Integrable (fun y : ℝ ↦ (f (x : ℝ) y : ℂ) * h (Real.toNNReal y)) (μ_w : Measure ℝ) :=
  Integrable.mono' (integrable_const (C_f * ‖h‖))
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_kernel_right hμ hf_cont x.coe_nonneg)).mul
      (h.continuous.comp continuous_real_toNNReal).aestronglyMeasurable)
    (by filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with y hy
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf_bdd x.coe_nonneg hy).1]
        exact mul_le_mul (hf_bdd x.coe_nonneg hy).2 (h.norm_coe_le_norm _) (norm_nonneg _)
          (le_trans (hf_bdd x.coe_nonneg hy).1 (hf_bdd x.coe_nonneg hy).2))

/-- Fixed-point operator `h ↦ (x ↦ -(z + ∫ y, f(x, y) h(y) dμ_w(y))⁻¹)` on `DenseStieltjesSpace`
for `0 < z.im`. -/
def denseStieltjesOp (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (z : ℂ)
    (h : DenseStieltjesSpace) : DenseStieltjesSpace := by
  classical
  exact if hv : 0 < z.im ∧ (μ_w : Measure ℝ) (Set.Iio 0) = 0 ∧
      ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0) ∧
      ∃ C_f : ℝ, 0 ≤ C_f ∧ ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f then
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : ℝ≥0 ↦ -(z + ∫ y, (f (x : ℝ) y : ℂ) * h.1 (Real.toNNReal y) ∂(μ_w : Measure ℝ))⁻¹)
      (by
        obtain ⟨hz, hμ, hf_cont, C_f, _, hf_bdd⟩ := hv
        have hd_cont : Continuous (fun x : ℝ≥0 ↦
            z + ∫ y, (f (x : ℝ) y : ℂ) * h.1 (Real.toNNReal y) ∂(μ_w : Measure ℝ)) :=
          continuous_const.add (MeasureTheory.continuous_of_dominated
            (fun x ↦ (integrable_dense_kernel_mul hμ hf_cont hf_bdd h.1 x).aestronglyMeasurable)
            (fun x ↦ by
              filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with y hy
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf_bdd x.coe_nonneg hy).1]
              exact mul_le_mul (hf_bdd x.coe_nonneg hy).2 (h.1.norm_coe_le_norm _) (norm_nonneg _)
                (le_trans (hf_bdd x.coe_nonneg hy).1 (hf_bdd x.coe_nonneg hy).2))
            (integrable_const (C_f * ‖h.1‖)) (by
              filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with y hy
              exact (Complex.continuous_ofReal.comp
                (hf_cont.comp_continuous (NNReal.continuous_coe.prodMk continuous_const)
                  fun x ↦ ⟨x.coe_nonneg, hy⟩)).mul continuous_const))
        exact (hd_cont.inv₀ fun x h0 ↦ by
          have him := dense_denom_im_ge hμ (fun _ _ hx hy ↦ (hf_bdd hx hy).1)
            (fun y _ ↦ h.2 (Real.toNNReal y)) z x.coe_nonneg
            (integrable_dense_kernel_mul hμ hf_cont hf_bdd h.1 x)
          rw [h0, Complex.zero_im] at him; linarith).neg)
      z.im⁻¹ (fun x ↦ by
        obtain ⟨hz, hμ, hf_cont, _, _, hf_bdd⟩ := hv; rw [norm_neg, norm_inv]
        exact inv_anti₀ hz ((dense_denom_im_ge hμ (fun _ _ hx hy ↦ (hf_bdd hx hy).1)
          (fun y _ ↦ h.2 (Real.toNNReal y)) z x.coe_nonneg
          (integrable_dense_kernel_mul hμ hf_cont hf_bdd h.1 x)).trans
          ((le_abs_self _).trans (Complex.abs_im_le_norm _)))),
      fun x ↦ by
        obtain ⟨hz, hμ, hf_cont, _, _, hf_bdd⟩ := hv
        change 0 ≤ (-(z + ∫ y, (f (x : ℝ) y : ℂ) * h.1 (Real.toNNReal y) ∂(μ_w : Measure ℝ))⁻¹).im
        rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
        exact div_nonneg (hz.le.trans (dense_denom_im_ge hμ (fun _ _ hx hy ↦ (hf_bdd hx hy).1)
          (fun y _ ↦ h.2 (Real.toNNReal y)) z x.coe_nonneg
          (integrable_dense_kernel_mul hμ hf_cont hf_bdd h.1 x))) (Complex.normSq_nonneg _)⟩
  else ⟨0, fun _ ↦ by simp⟩

/-- Pointwise evaluation formula for `denseStieltjesOp`. -/
theorem denseStieltjesOp_apply {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ} {C_f : ℝ} {z : ℂ}
    (hz : 0 < z.im) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0)) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f)
    (h : DenseStieltjesSpace) (x : ℝ≥0) :
    (denseStieltjesOp f μ_w z h).1 x =
      -(z + ∫ y, (f (x : ℝ) y : ℂ) * h.1 (Real.toNNReal y) ∂(μ_w : Measure ℝ))⁻¹ := by
  have hv : 0 < z.im ∧ (μ_w : Measure ℝ) (Set.Iio 0) = 0 ∧
      ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0) ∧
      ∃ C_f : ℝ, 0 ≤ C_f ∧ ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f :=
    ⟨hz, hμ, hf_cont, C_f, hCf, hf_bdd⟩
  rw [denseStieltjesOp]; split_ifs; rfl

/-- For `Real.sqrt (2 * C_f) < z.im`, `denseStieltjesOp f μ_w z` is a `(1 / 2)`-contraction on
`DenseStieltjesSpace`. -/
theorem denseStieltjesOp_contractingWith {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {C_f : ℝ} {z : ℂ} (hCf : 0 ≤ C_f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f)
    (hz : Real.sqrt (2 * C_f) < z.im) :
    ContractingWith (1 / 2 : ℝ≥0) (denseStieltjesOp f μ_w z) := by
  have hz_pos : 0 < z.im := (Real.sqrt_nonneg (2 * C_f)).trans_lt hz
  have hratio : C_f / z.im ^ 2 ≤ 1 / 2 := by
    have hsq := pow_lt_pow_left₀ hz (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (by positivity)] at hsq; rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Subtype.dist_eq, Subtype.dist_eq,
    dist_eq_norm, dist_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]; intro x
  rw [FunLike.coe_sub, Pi.sub_apply,
    denseStieltjesOp_apply hz_pos hμ hf_cont hCf hf_bdd h₁ x,
    denseStieltjesOp_apply hz_pos hμ hf_cont hCf hf_bdd h₂ x]
  refine (dense_inv_sub_le hz_pos
    (dense_denom_im_ge hμ (fun _ _ hx hy ↦ (hf_bdd hx hy).1) (fun y _ ↦ h₁.2 (Real.toNNReal y))
      z x.coe_nonneg (integrable_dense_kernel_mul hμ hf_cont hf_bdd h₁.1 x))
    (dense_denom_im_ge hμ (fun _ _ hx hy ↦ (hf_bdd hx hy).1) (fun y _ ↦ h₂.2 (Real.toNNReal y))
      z x.coe_nonneg (integrable_dense_kernel_mul hμ hf_cont hf_bdd h₂.1 x))).trans ?_
  have hdiff_d : ‖(z + ∫ y, (f (x : ℝ) y : ℂ) * h₁.1 (Real.toNNReal y) ∂(μ_w : Measure ℝ)) -
      (z + ∫ y, (f (x : ℝ) y : ℂ) * h₂.1 (Real.toNNReal y) ∂(μ_w : Measure ℝ))‖ ≤
      C_f * ‖h₁.1 - h₂.1‖ := by
    rw [add_sub_add_left_eq_sub, ← integral_sub
      (integrable_dense_kernel_mul hμ hf_cont hf_bdd h₁.1 x)
      (integrable_dense_kernel_mul hμ hf_cont hf_bdd h₂.1 x),
      integral_congr_ae (ae_of_all _ fun y ↦ (mul_sub _ _ _).symm)]
    refine (norm_integral_le_of_norm_le (integrable_const (C_f * ‖h₁.1 - h₂.1‖)) ?_).trans_eq
      (by simp)
    filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with y hy
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf_bdd x.coe_nonneg hy).1]
    exact mul_le_mul (hf_bdd x.coe_nonneg hy).2
      ((h₁.1 - h₂.1).norm_coe_le_norm (Real.toNNReal y)) (norm_nonneg _) hCf
  exact ((div_le_div_of_nonneg_right hdiff_d (by positivity)).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))

/-- High-imaginary-part Banach fixed-point existence and uniqueness for the repaired dense Stieltjes
equation on `ℝ≥0 →ᵇ ℂ` when `Real.sqrt (2 * C_f) < z.im`. -/
theorem existsUnique_denseStieltjes_highIm {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {C_f : ℝ} {z : ℂ} (hCf : 0 ≤ C_f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f)
    (hz : Real.sqrt (2 * C_f) < z.im) :
    ∃! h : ℝ≥0 →ᵇ ℂ, (∀ x : ℝ≥0, 0 < (h x).im) ∧
      ∀ x : ℝ≥0, z * h x =
        -1 - h x * ∫ y, (f (x : ℝ) y : ℂ) * h (Real.toNNReal y) ∂(μ_w : Measure ℝ) := by
  have hz_pos : 0 < z.im := (Real.sqrt_nonneg (2 * C_f)).trans_lt hz
  have : Nonempty DenseStieltjesSpace := ⟨⟨0, fun _ ↦ by simp⟩⟩
  have : CompleteSpace DenseStieltjesSpace := denseStieltjesSpace_isClosed.completeSpace_coe
  have hcontr := denseStieltjesOp_contractingWith hCf hμ hf_cont hf_bdd hz
  set hstar := ContractingWith.fixedPoint _ hcontr
  have hfix : denseStieltjesOp f μ_w z hstar = hstar := hcontr.fixedPoint_isFixedPt
  have hstar_eq (x : ℝ≥0) : hstar.1 x =
      -(z + ∫ y, (f (x : ℝ) y : ℂ) * hstar.1 (Real.toNNReal y) ∂(μ_w : Measure ℝ))⁻¹ := by
    conv_lhs => rw [← hfix, denseStieltjesOp_apply hz_pos hμ hf_cont hCf hf_bdd hstar x]
  refine ⟨hstar.1, ⟨fun x ↦ ?_, fun x ↦ ?_⟩, ?_⟩
  · rw [hstar_eq x, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    have hpos :
        0 < (z + ∫ y, (f (x : ℝ) y : ℂ) * hstar.1 (Real.toNNReal y) ∂(μ_w : Measure ℝ)).im :=
      hz_pos.trans_le (dense_denom_im_ge hμ (fun _ _ hx hy ↦ (hf_bdd hx hy).1)
        (fun y _ ↦ hstar.2 (Real.toNNReal y)) z x.coe_nonneg
        (integrable_dense_kernel_mul hμ hf_cont hf_bdd hstar.1 x))
    exact div_pos hpos
      (Complex.normSq_pos.mpr fun h0 ↦ by rw [h0, Complex.zero_im] at hpos; linarith)
  · set d : ℂ := z + ∫ y, (f (x : ℝ) y : ℂ) * hstar.1 (Real.toNNReal y) ∂(μ_w : Measure ℝ)
    have hd_im : 0 < d.im := hz_pos.trans_le (dense_denom_im_ge hμ
      (fun _ _ hx hy ↦ (hf_bdd hx hy).1) (fun y _ ↦ hstar.2 (Real.toNNReal y)) z x.coe_nonneg
      (integrable_dense_kernel_mul hμ hf_cont hf_bdd hstar.1 x))
    have hd_ne : d ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hd_im; linarith
    have hmul : d * hstar.1 x = -1 := by rw [hstar_eq x, mul_neg, mul_inv_cancel₀ hd_ne]
    dsimp [d] at hmul; linear_combination hmul
  · rintro g ⟨hg_im, hg_eq⟩
    let gs : DenseStieltjesSpace := ⟨g, fun x ↦ (hg_im x).le⟩
    have hgs_fix : denseStieltjesOp f μ_w z gs = gs := by
      ext x; rw [denseStieltjesOp_apply hz_pos hμ hf_cont hCf hf_bdd gs x]
      set d : ℂ := z + ∫ y, (f (x : ℝ) y : ℂ) * g (Real.toNNReal y) ∂(μ_w : Measure ℝ)
      have hd_im : 0 < d.im := hz_pos.trans_le (dense_denom_im_ge hμ
        (fun _ _ hx hy ↦ (hf_bdd hx hy).1) (fun y _ ↦ (hg_im (Real.toNNReal y)).le) z x.coe_nonneg
        (integrable_dense_kernel_mul hμ hf_cont hf_bdd g x))
      have hd_ne : d ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hd_im; linarith
      have hmul : d * g x = -1 := by linear_combination hg_eq x
      rw [← inv_mul_cancel_left₀ hd_ne (g x), hmul, mul_neg_one]
    exact congrArg Subtype.val (hcontr.fixedPoint_unique hgs_fix)

/-- Global upper-half-plane uniqueness for measurable upper-half-plane holomorphic solutions of the
repaired dense Stieltjes equation `z * H z x = -1 - H z x * ∫ y, f(x, y) H z y dμ_w(y)`. -/
theorem denseStieltjes_unique {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ} {C_f : ℝ}
    (hCf : 0 ≤ C_f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f) {H₁ H₂ : ℂ → ℝ → ℂ}
    (hH₁_im : ∀ z : ℂ, 0 < z.im → ∀ x : ℝ, 0 ≤ x → 0 < (H₁ z x).im)
    (hH₂_im : ∀ z : ℂ, 0 < z.im → ∀ x : ℝ, 0 ≤ x → 0 < (H₂ z x).im)
    (hH₁_hol : ∀ x : ℝ, 0 ≤ x → DifferentiableOn ℂ (fun z ↦ H₁ z x) {z : ℂ | 0 < z.im})
    (hH₂_hol : ∀ x : ℝ, 0 ≤ x → DifferentiableOn ℂ (fun z ↦ H₂ z x) {z : ℂ | 0 < z.im})
    (hH₁_meas : ∀ z : ℂ, 0 < z.im → AEStronglyMeasurable (H₁ z) (μ_w : Measure ℝ))
    (hH₂_meas : ∀ z : ℂ, 0 < z.im → AEStronglyMeasurable (H₂ z) (μ_w : Measure ℝ))
    (hH₁_int : ∀ z : ℂ, 0 < z.im → ∀ x : ℝ, 0 ≤ x →
      Integrable (fun y ↦ (f x y : ℂ) * H₁ z y) (μ_w : Measure ℝ))
    (hH₂_int : ∀ z : ℂ, 0 < z.im → ∀ x : ℝ, 0 ≤ x →
      Integrable (fun y ↦ (f x y : ℂ) * H₂ z y) (μ_w : Measure ℝ))
    (hH₁_eq : ∀ z : ℂ, 0 < z.im → ∀ x : ℝ, 0 ≤ x →
      z * H₁ z x = -1 - H₁ z x * ∫ y, (f x y : ℂ) * H₁ z y ∂(μ_w : Measure ℝ))
    (hH₂_eq : ∀ z : ℂ, 0 < z.im → ∀ x : ℝ, 0 ≤ x →
      z * H₂ z x = -1 - H₂ z x * ∫ y, (f x y : ℂ) * H₂ z y ∂(μ_w : Measure ℝ)) :
    ∀ z : ℂ, 0 < z.im → ∀ x : ℝ, 0 ≤ x → H₁ z x = H₂ z x := by
  have hsol_inv (H : ℂ → ℝ → ℂ) (hHim : ∀ z : ℂ, 0 < z.im → ∀ x : ℝ, 0 ≤ x → 0 < (H z x).im)
      (hHint : ∀ z : ℂ, 0 < z.im → ∀ x : ℝ, 0 ≤ x →
        Integrable (fun y ↦ (f x y : ℂ) * H z y) (μ_w : Measure ℝ))
      (hHeq : ∀ z : ℂ, 0 < z.im → ∀ x : ℝ, 0 ≤ x →
        z * H z x = -1 - H z x * ∫ y, (f x y : ℂ) * H z y ∂(μ_w : Measure ℝ))
      (z : ℂ) (hz : 0 < z.im) (x : ℝ) (hx : 0 ≤ x) :
      H z x = -(z + ∫ y, (f x y : ℂ) * H z y ∂(μ_w : Measure ℝ))⁻¹ ∧ ‖H z x‖ ≤ z.im⁻¹ := by
    set d : ℂ := z + ∫ y, (f x y : ℂ) * H z y ∂(μ_w : Measure ℝ)
    have hd_norm : z.im ≤ ‖d‖ := (dense_denom_im_ge hμ (fun _ _ hx' hy' ↦ (hf_bdd hx' hy').1)
      (fun y hy ↦ (hHim z hz y hy).le) z hx (hHint z hz x hx)).trans
      ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have hd_ne : d ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hd_norm; linarith
    have hmul : d * H z x = -1 := by linear_combination hHeq z hz x hx
    have hinv : H z x = -d⁻¹ :=
      (inv_mul_cancel_left₀ hd_ne (H z x)).symm.trans (by rw [hmul, mul_neg_one])
    exact ⟨hinv, by rw [hinv, norm_neg, norm_inv]; exact inv_anti₀ hz hd_norm⟩
  have hhigh (w : ℂ) (hw : Real.sqrt (2 * C_f) < w.im) : ∀ x : ℝ, 0 ≤ x → H₁ w x = H₂ w x := by
    have hw_pos : 0 < w.im := (Real.sqrt_nonneg (2 * C_f)).trans_lt hw
    have hratio : C_f / w.im ^ 2 ≤ 1 / 2 := by
      have hsq := pow_lt_pow_left₀ hw (Real.sqrt_nonneg _) two_ne_zero
      rw [Real.sq_sqrt (by positivity)] at hsq; rw [div_le_iff₀ (by positivity)]; linarith
    set M : ℝ := ⨆ u : ℝ≥0, ‖H₁ w (u : ℝ) - H₂ w (u : ℝ)‖
    have hbdd_M : BddAbove (Set.range fun u : ℝ≥0 ↦ ‖H₁ w (u : ℝ) - H₂ w (u : ℝ)‖) :=
      ⟨2 * w.im⁻¹, by rintro _ ⟨u, rfl⟩; exact ((norm_sub_le _ _).trans (add_le_add
        (hsol_inv H₁ hH₁_im hH₁_int hH₁_eq w hw_pos u u.coe_nonneg).2
        (hsol_inv H₂ hH₂_im hH₂_int hH₂_eq w hw_pos u u.coe_nonneg).2)).trans_eq (by ring)⟩
    have hM_nn : 0 ≤ M := le_ciSup_of_le hbdd_M (0 : ℝ≥0) (norm_nonneg _)
    have hint_H (H : ℂ → ℝ → ℂ) (hHm : AEStronglyMeasurable (H w) (μ_w : Measure ℝ))
        (hHb : ∀ y : ℝ, 0 ≤ y → ‖H w y‖ ≤ w.im⁻¹) (x : ℝ) (hx : 0 ≤ x) :
        Integrable (fun y ↦ (f x y : ℂ) * H w y) (μ_w : Measure ℝ) :=
      Integrable.mono' (integrable_const (C_f * w.im⁻¹))
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (aestronglyMeasurable_kernel_right hμ hf_cont hx)).mul hHm)
        (by filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with y hy
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf_bdd hx hy).1]
            exact mul_le_mul (hf_bdd hx hy).2 (hHb y hy) (norm_nonneg _) hCf)
    have hM_le : M ≤ (1 / 2) * M := ciSup_le fun u ↦ by
      have hx : 0 ≤ (u : ℝ) := u.coe_nonneg
      rw [(hsol_inv H₁ hH₁_im hH₁_int hH₁_eq w hw_pos (u : ℝ) hx).1,
        (hsol_inv H₂ hH₂_im hH₂_int hH₂_eq w hw_pos (u : ℝ) hx).1]
      refine (dense_inv_sub_le hw_pos
        (dense_denom_im_ge hμ (fun _ _ hx' hy' ↦ (hf_bdd hx' hy').1)
          (fun y hy ↦ (hH₁_im w hw_pos y hy).le) w hx (hH₁_int w hw_pos (u : ℝ) hx))
        (dense_denom_im_ge hμ (fun _ _ hx' hy' ↦ (hf_bdd hx' hy').1)
          (fun y hy ↦ (hH₂_im w hw_pos y hy).le) w hx (hH₂_int w hw_pos (u : ℝ) hx))).trans ?_
      have hdiff_d : ‖(w + ∫ y, (f (u : ℝ) y : ℂ) * H₁ w y ∂(μ_w : Measure ℝ)) -
          (w + ∫ y, (f (u : ℝ) y : ℂ) * H₂ w y ∂(μ_w : Measure ℝ))‖ ≤ C_f * M := by
        rw [add_sub_add_left_eq_sub, ← integral_sub
          (hint_H H₁ (hH₁_meas w hw_pos)
            (fun y hy ↦ (hsol_inv H₁ hH₁_im hH₁_int hH₁_eq w hw_pos y hy).2) (u : ℝ) hx)
          (hint_H H₂ (hH₂_meas w hw_pos)
            (fun y hy ↦ (hsol_inv H₂ hH₂_im hH₂_int hH₂_eq w hw_pos y hy).2) (u : ℝ) hx),
          integral_congr_ae (ae_of_all _ fun y ↦ (mul_sub _ _ _).symm)]
        refine (norm_integral_le_of_norm_le (integrable_const (C_f * M)) ?_).trans_eq (by simp)
        filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with y hy
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf_bdd hx hy).1]
        exact mul_le_mul (hf_bdd hx hy).2
          (by simpa [Real.coe_toNNReal y hy] using le_ciSup hbdd_M (Real.toNNReal y))
          (norm_nonneg _) hCf
      exact ((div_le_div_of_nonneg_right hdiff_d (by positivity)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hratio hM_nn)
    have hM0 : M = 0 := by linarith
    exact fun x hx ↦ sub_eq_zero.mp (norm_le_zero_iff.mp
      (hM0 ▸ by simpa [Real.coe_toNNReal x hx] using le_ciSup hbdd_M (Real.toNNReal x)))
  have hU_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  let z₀ : ℂ := ((Real.sqrt (2 * C_f) + 1 : ℝ) : ℂ) * Complex.I
  intro z hz x hx
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((hH₁_hol x hx).analyticOnNhd hU_open) ((hH₂_hol x hx).analyticOnNhd hU_open)
    (convex_halfSpace_im_gt 0).isPreconnected
    (show z₀ ∈ {w : ℂ | 0 < w.im} by
      change 0 < z₀.im; simp only [z₀, Complex.mul_I_im, Complex.ofReal_re]; positivity) ?_ hz
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
    (show Real.sqrt (2 * C_f) < z₀.im by simp [z₀])] with w hw
  exact hhigh w hw x hx

/-- Sign counterexample for the literal `+1 + ...` dense Stieltjes equation in the homogeneous
`f ≡ 1` case: at `z = i`, no function `H : ℂ → ℝ → ℂ` can simultaneously recover the standard
semicircle Stieltjes transform `∫ x, H i x dμ_w(x) = resolventTransform (semicircleReal 0 1) i`
and satisfy `i * H i x = 1 + H i x * ∫ y, H i y dμ_w(y)` on `[0, ∞)`. -/
theorem dense_stieltjes_literal_sign_counterexample (μ_w : ProbabilityMeasure ℝ)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) :
    ¬ ∃ H : ℂ → ℝ → ℂ,
      ∫ x, H Complex.I x ∂(μ_w : Measure ℝ) =
        resolventTransform (TauCeti.Probability.semicircleReal 0 1) Complex.I ∧
      ∀ x : ℝ, 0 ≤ x →
        Complex.I * H Complex.I x = 1 + H Complex.I x * ∫ y, H Complex.I y ∂(μ_w : Measure ℝ) := by
  rintro ⟨H, hs_eq, hfp⟩
  set s : ℂ := ∫ y, H Complex.I y ∂(μ_w : Measure ℝ)
  have hs_val : s = (((Real.sqrt 5 - 1) / 2 : ℝ) : ℂ) * Complex.I :=
    hs_eq.trans TauCeti.Probability.resolventTransform_semicircleReal_zero_one_I
  have hs_ne : s ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im (h0.symm.trans hs_val)
    simp only [Complex.zero_im, Complex.mul_I_im, Complex.ofReal_re] at him
    linarith [(Real.lt_sqrt zero_le_one).mpr (show (1 : ℝ) ^ 2 < 5 by norm_num)]
  have hint : Integrable (H Complex.I) (μ_w : Measure ℝ) := by
    by_contra hni; exact hs_ne (by simp [s, integral_undef hni])
  have hint_eq := integral_congr_ae (μ := (μ_w : Measure ℝ))
    (by filter_upwards [ae_nonneg_of_measure_Iio_zero hμ] with x hx using hfp x hx :
      (fun x ↦ Complex.I * H Complex.I x) =ᵐ[(μ_w : Measure ℝ)] fun x ↦ (1 : ℂ) + H Complex.I x * s)
  rw [integral_const_mul, integral_add (integrable_const (1 : ℂ)) (hint.mul_const s),
    integral_mul_const] at hint_eq
  have hre := congrArg Complex.re (show Complex.I * s = 1 + s * s by simpa [s] using hint_eq)
  rw [hs_val] at hre
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.one_re, Complex.mul_I_im, mul_zero, one_mul, mul_one, zero_sub,
    sub_zero] at hre
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

end Papers.arxiv_2312_02805
