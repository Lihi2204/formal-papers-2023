module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Liu, Xinhua Xiong, "Values and
   recurrence relations for integrals of powers of arctan and logarithm and associated
   Euler-like sums", arXiv:2308.01583, https://arxiv.org/abs/2308.01583. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_01583/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LogRationalIntegral
public import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog
public import Papers.arxiv_2308_01583.Defs

import PaperLib.NumberTheory.Harmonic.EulerSum
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Papers.arxiv_2308_01583.PolylogBase

/-!
# Unit-Interval Logarithmic Polylogarithm Integrals and Quarter-Sector FTC

Unit-interval logarithmic polylog evaluations and generic 1D quarter-sector FTC theorems
supporting Xiaoyu Liu and Xinhua Xiong, *Values and recurrence relations for integrals of powers
of arctan and logarithm and associated Euler-like sums*
(`1-6.05.tex`, `arXiv:2308.01583v1`; `CC0 1.0`).

## Main declarations

- `Papers.arxiv_2308_01583.integral_log_mul_log_one_sub_sq_div`,
  `Papers.arxiv_2308_01583.integral_log_mul_log_one_add_sq_div`,
  `Papers.arxiv_2308_01583.integral_log_one_add_sq_mul_arctan_div`.
- `Papers.arxiv_2308_01583.sector_annulus_radial_sub_eq_arc`,
  `Papers.arxiv_2308_01583.sector_radial_integral_sub_eq_arc`.

## Source correspondence

- `1-6.05.tex` (`arXiv:2308.01583v1`), Section 2–3:
  - Unit-interval integrals (lines 340–341, 376, 481–485).
  - Generic 1D quarter-sector FTC (`sector_annulus_radial_sub_eq_arc`,
    `sector_radial_integral_sub_eq_arc`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_01583

open Filter MeasureTheory Set
open Complex (I)
open Real (arctan)
open PaperLib.DirichletBeta (catalanConstant dirichletBeta)
open MultipleZeta (multiplePolylog)
open scoped Topology

/-! ### Shared Analytic Helpers -/

private lemma complex_add_mul_I_mul (a b c d : ℝ) :
    ((a : ℂ) + (b : ℂ) * I) * ((c : ℂ) + (d : ℂ) * I) =
      ((a * c - b * d : ℝ) : ℂ) + ((a * d + b * c : ℝ) : ℂ) * I := by
  apply Complex.ext <;> [rw [Complex.mul_re]; rw [Complex.mul_im]] <;> simp

private lemma complex_add_mul_I_re (a b : ℝ) : (((a : ℂ) + (b : ℂ) * I)).re = a := by
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]; ring

private lemma complex_add_mul_I_im (a b : ℝ) : (((a : ℂ) + (b : ℂ) * I)).im = b := by
  rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re]; ring

private lemma complex_log_of_re_im {z : ℂ} {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-Real.pi) Real.pi)
    (hre : z.re = r * Real.cos θ) (him : z.im = r * Real.sin θ) :
    Complex.log z = (Real.log r : ℂ) + (θ : ℂ) * I := by
  have hz : z = (r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * I) := by
    rw [Complex.ext_iff, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; constructor <;>
      (simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, hre, him]; ring)
  have hnorm : ‖z‖ = r := by
    rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact Complex.ext (by rw [Complex.log_re, hnorm, complex_add_mul_I_re])
    (by rw [Complex.log_im, hz, Complex.arg_mul_cos_add_sin_mul_I hr hθ, complex_add_mul_I_im])

private lemma norm_one_add_I_div_two_le_one : ‖(1 + I) / 2‖ ≤ 1 := by
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by simp, Complex.norm_eq_sqrt_sq_add_sq]; norm_num
  have hlt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma complex_exp_I_mul_pi_div_two : Complex.exp (I * ((Real.pi / 2 : ℝ) : ℂ)) = I := by
  rw [mul_comm I, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

private lemma tendsto_mul_log_nhdsGT_zero : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) :=
  ((Continuous.continuousAt Real.continuous_mul_log (x := 0)).mono_left nhdsWithin_le_nhds).trans_eq
    (congrArg 𝓝 (zero_mul _))

private lemma tendsto_log_one_sub_div_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ Real.log (1 - t) / t) (𝓝[>] 0) (𝓝 (-1)) :=
  ((hasDerivAt_iff_tendsto_slope_zero.mp ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    (hasDerivAt_id 0)).log (by norm_num)).congr_deriv (by norm_num))).mono_left
    (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))).congr fun _ ↦ by simp [div_eq_inv_mul]

private lemma log_one_add_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x :=
  ⟨Real.log_nonneg (by linarith),
    by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]⟩

private lemma uIcc_sub_zero_one {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    uIcc a b ⊆ uIcc 0 1 := by
  rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb

private lemma nhdsLT_one_mem_Icc {a : ℝ} (ha : a < 1) : ∀ᶠ x in 𝓝[<] 1, x ∈ Icc a 1 := by
  filter_upwards [Ioo_mem_nhdsLT ha] with x hx; exact ⟨hx.1.le, hx.2.le⟩

private lemma hasDerivAt_real_polylog {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : |x| < 1) (hx0 : x ≠ 0) :
    HasDerivAt (MultipleZeta.polylog (k + 1)) (MultipleZeta.polylog k x / x) x :=
  ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (MultipleZeta.hasDerivAt_multiplePolylog_ofReal_cons_replicate_one hk 0 hx hx0)
    ).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      rw [List.replicate_zero, MultipleZeta.multiplePolylog_singleton_ofReal, Complex.ofReal_re])
    ).congr_deriv (by simp only [List.replicate_zero, MultipleZeta.multiplePolylog_singleton_ofReal,
      ← Complex.ofReal_div, Complex.reCLM_apply, Complex.ofReal_re])

/-! ### Unit-Interval Logarithmic Polylogarithm Integrals -/

section UnitIntervalIntegrals

private lemma intervalIntegrable_pow_mul_log (n : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ n * Real.log x) volume 0 1 := by
  refine (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).abs.mono_fun'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [uIoc_of_le zero_le_one] at hx; rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx.1]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hx.1.le hx.2)

private lemma integral_Ioo_pow_mul_log (n : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ n * Real.log x = -1 / ((n : ℝ) + 1) ^ 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℝ := fun x ↦
    x ^ (n + 1) * Real.log x / ((n : ℝ) + 1) - x ^ (n + 1) / ((n : ℝ) + 1) ^ 2
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (x ^ n * Real.log x) x := fun x hx ↦ by
    refine ((((hasDerivAt_pow (n + 1) x).mul (Real.hasDerivAt_log hx.1.ne')).div_const
      ((n : ℝ) + 1)).sub ((hasDerivAt_pow (n + 1) x).div_const (((n : ℝ) + 1) ^ 2))).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ x n]
    field_simp [hx.1.ne', hn1]; ring
  have h0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hxpow : Tendsto (fun x : ℝ ↦ x ^ n / ((n : ℝ) + 1)) (𝓝[>] 0)
        (𝓝 (0 ^ n / ((n : ℝ) + 1))) :=
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ n / ((n : ℝ) + 1)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hpow2 : Tendsto (fun x : ℝ ↦ x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) (𝓝[>] 0) (𝓝 0) :=
      ((show ContinuousAt (fun x : ℝ ↦ x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) 0 by
        fun_prop).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
        (by simp [zero_pow (Nat.succ_ne_zero n)])
    have hprod := (hxpow.mul tendsto_mul_log_nhdsGT_zero).sub hpow2
    rw [mul_zero, sub_zero] at hprod
    exact hprod.congr fun x ↦ by dsimp only [F]; rw [pow_succ']; ring
  have h1 : Tendsto F (𝓝[<] 1) (𝓝 (-1 / ((n : ℝ) + 1) ^ 2)) :=
    ((show ContinuousAt F 1 by dsimp only [F]; fun_prop (disch := norm_num)).tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq (by dsimp only [F]; simp [neg_div, one_div])
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    (intervalIntegrable_pow_mul_log n) h0 h1).trans (by ring)

private lemma integrableOn_log_mul_log_one_sub_sq_div :
    IntegrableOn (fun x : ℝ ↦ Real.log x * (Real.log (1 - x)) ^ 2 / x) (Ioo 0 1) ∧
      ∫ x in Ioo (0 : ℝ) 1, Real.log x * (Real.log (1 - x)) ^ 2 / x =
        -1 / 2 * (riemannZeta 4).re := by
  let G : ℕ → ℝ → ℝ := fun n x ↦
    2 * Harmonic.genHarmonic n 1 / ((n : ℝ) + 1) * (x ^ n * Real.log x)
  have hG_int : ∀ n : ℕ, IntegrableOn (G n) (Ioo 0 1) := fun n ↦
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_pow_mul_log n)).const_mul _
  have hG_norm : ∀ n : ℕ, ∫ x in Ioo (0 : ℝ) 1, ‖G n x‖ =
      2 * Harmonic.genHarmonic n 1 / ((n : ℝ) + 1) ^ 3 := fun n ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ Real.norm_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (mul_nonneg zero_le_two
        (Harmonic.genHarmonic_nonneg n 1)) (by positivity))
        (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx.1.le n) (Real.log_nonpos hx.1.le hx.2.le)))),
      integral_neg, integral_const_mul, integral_Ioo_pow_mul_log]
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
  have hG_sum : Summable fun n : ℕ ↦ ∫ x in Ioo (0 : ℝ) 1, ‖G n x‖ := by
    simp_rw [hG_norm]
    exact ((Harmonic.summable_genHarmonic_sub_one_div_pow (n := 1) (m := 3) le_rfl (by decide)
      ).mul_left 2).congr fun n ↦ by simp only [Nat.cast_one, mul_div_assoc]
  have hcongr : EqOn (fun x : ℝ ↦ ∑' n : ℕ, G n x)
      (fun x : ℝ ↦ Real.log x * (Real.log (1 - x)) ^ 2 / x) (Ioo 0 1) := fun x hx ↦ by
    have hxn : ‖(x : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]; exact hx.2
    have hrep := MultipleZeta.multiplePolylog_replicate_one 2 hxn
    have hcons := MultipleZeta.multiplePolylog_cons_replicate_one (k := 1) (Or.inr ⟨le_rfl, hxn⟩) 1
    rw [List.replicate_succ, List.replicate_one] at hrep; rw [List.replicate_one] at hcons
    have heq : (Real.log (1 - x)) ^ 2 / 2 =
        ∑' n : ℕ, Harmonic.genHarmonic n 1 * x ^ (n + 1) / ((n : ℝ) + 1) := by
      have h1 : ((-Complex.log (1 - (x : ℂ))) ^ 2 / ((2 : ℕ).factorial : ℂ)).re =
          (∑' n : ℕ, (MultipleZeta.multipleHarmonicUnit n 1 : ℂ) * (x : ℂ) ^ (n + 1) /
            ((n + 1 : ℂ) ^ 1)).re := by rw [← hrep, hcons]
      rw [show ((-Complex.log (1 - (x : ℂ))) ^ 2 / ((2 : ℕ).factorial : ℂ)).re =
          (Real.log (1 - x)) ^ 2 / 2 by
          rw [show 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_log (sub_pos.mpr hx.2).le, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
            show ((2 : ℕ).factorial : ℂ) = ((2 : ℝ) : ℂ) by norm_num [Nat.factorial],
            ← Complex.ofReal_div, Complex.ofReal_re, neg_sq],
        Complex.re_tsum (MultipleZeta.summable_multipleHarmonicUnit_mul_pow_div_pow
          (Or.inr ⟨le_rfl, hxn⟩) 1)] at h1
      simpa only [MultipleZeta.multipleHarmonicUnit_one_right, pow_one,
        show ∀ n : ℕ, ((Harmonic.genHarmonic n 1 : ℂ) * (x : ℂ) ^ (n + 1) / (n + 1 : ℂ)) =
          ((Harmonic.genHarmonic n 1 * x ^ (n + 1) / ((n : ℝ) + 1) : ℝ) : ℂ) from fun n ↦ by
            push_cast; rfl, Complex.ofReal_re] using h1
    have hmul := congrArg (fun s ↦ 2 * Real.log x / x * s) heq; rw [← tsum_mul_left] at hmul
    calc ∑' n : ℕ, G n x = ∑' n : ℕ, 2 * Real.log x / x *
            (Harmonic.genHarmonic n 1 * x ^ (n + 1) / ((n : ℝ) + 1)) := tsum_congr fun n ↦ by
          dsimp only [G]; rw [pow_succ']; field_simp [hx.1.ne']
      _ = Real.log x * (Real.log (1 - x)) ^ 2 / x := by rw [← hmul]; ring
  have heval : ∫ x in Ioo (0 : ℝ) 1, Real.log x * (Real.log (1 - x)) ^ 2 / x =
      -1 / 2 * (riemannZeta 4).re := by
    rw [← setIntegral_congr_fun measurableSet_Ioo hcongr,
      ← MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum]
    simp_rw [show ∀ n : ℕ, ∫ x in Ioo (0 : ℝ) 1, G n x =
        -2 * (Harmonic.genHarmonic n 1 / ((n : ℝ) + 1) ^ 3) from fun n ↦ by
      dsimp only [G]; rw [integral_const_mul, integral_Ioo_pow_mul_log]
      field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)], tsum_mul_left]
    have hsum := Harmonic.tsum_genHarmonic_sub_one_div_pow (n := 1) (m := 3) le_rfl (by decide)
    rw [Harmonic.linearEulerSum_one_three, show ((1 + 3 : ℕ) : ℂ) = (4 : ℂ) by norm_num,
      Nat.cast_one] at hsum; rw [hsum]; ring
  exact ⟨not_imp_comm.mp MeasureTheory.integral_undef (by
    rw [heval, Harmonic.riemannZeta_four_re]
    exact ne_of_lt (by have := pow_pos Real.pi_pos 4; linarith)), heval⟩

/-- Unit-interval logarithmic polylog integral $\int_0^1 \frac{\log x \log^2(1 - x)}{x}\,dx =
-\frac{1}{2}\,\mathrm{Re}\,\zeta(4)$. -/
theorem integral_log_mul_log_one_sub_sq_div :
    ∫ x in (0 : ℝ)..1, Real.log x * (Real.log (1 - x)) ^ 2 / x = -1 / 2 * (riemannZeta 4).re := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact integrableOn_log_mul_log_one_sub_sq_div.2

private lemma integral_Ioo_log_mul_log_one_sub_sq_div_half :
    ∫ u in (1 / 2 : ℝ)..1, Real.log u * (Real.log (1 - u)) ^ 2 / u =
      -1 / 4 * (riemannZeta 4).re - 1 / 4 * (Real.log 2) ^ 4 := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.log x * (Real.log (1 - x)) ^ 2 / x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      integrableOn_log_mul_log_one_sub_sq_div.1
  have hQ := hint.mono_set (uIcc_sub_zero_one le_rfl (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hP := hint.mono_set (uIcc_sub_zero_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) le_rfl)
  have hsum := intervalIntegral.integral_add_adjacent_intervals hQ hP
  rw [integral_log_mul_log_one_sub_sq_div] at hsum
  have hP_sub : ∫ u in (1 / 2 : ℝ)..1, Real.log u * (Real.log (1 - u)) ^ 2 / u =
      ∫ v in (0 : ℝ)..1 / 2, Real.log (1 - v) * (Real.log v) ^ 2 / (1 - v) := by
    have hc := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ Real.log u * (Real.log (1 - u)) ^ 2 / u) 1 (a := (0 : ℝ)) (b := 1 / 2)
    rw [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hc
    rw [← hc]; exact intervalIntegral.integral_congr fun v _ ↦ by rw [sub_sub_cancel]
  have hint_P_v : IntervalIntegrable (fun v : ℝ ↦ Real.log (1 - v) * (Real.log v) ^ 2 / (1 - v))
      volume 0 (1 / 2) := by
    have hc := hP.comp_sub_left 1; rw [sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hc
    convert hc.symm using 1; ext v; rw [sub_sub_cancel]
  let G : ℝ → ℝ := fun v ↦ (Real.log v) ^ 2 * (Real.log (1 - v)) ^ 2
  have hG0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have hprod := (tendsto_mul_log_nhdsGT_zero.mul tendsto_log_one_sub_div_nhdsGT_zero).pow 2
    rw [zero_mul, zero_pow two_ne_zero] at hprod; refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with v hv
    dsimp only [G]; field_simp [hv.1.ne']
  have hG_half : Tendsto G (𝓝[<] (1 / 2 : ℝ)) (𝓝 ((Real.log 2) ^ 4)) := by
    have hc : ContinuousAt G (1 / 2) := by dsimp only [G]; fun_prop (disch := norm_num)
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 ?_)
    dsimp only [G]; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by norm_num : (0 : ℝ) < 1 / 2) (fun v hv ↦ by
      have h1v : 1 - v ≠ 0 := by linarith [hv.2]
      refine (((Real.hasDerivAt_log hv.1.ne').pow 2).mul
        ((((hasDerivAt_id v).const_sub 1).log h1v).pow 2)).congr_deriv ?_
      dsimp only [Pi.pow_apply, id_eq]; simp only [show 2 - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]
      field_simp [hv.1.ne', h1v]; ring) ((hQ.sub hint_P_v).const_mul 2) hG0 hG_half
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hQ hint_P_v,
    ← hP_sub] at hftc; linarith

private lemma integral_log_sq_mul_log_one_sub_div_half :
    IntervalIntegrable (fun u : ℝ ↦ (Real.log u) ^ 2 * Real.log (1 - u) / u) volume (1 / 2) 1 ∧
      ∫ u in (1 / 2 : ℝ)..1, (Real.log u) ^ 2 * Real.log (1 - u) / u =
        -2 * (riemannZeta 4).re + 7 / 4 * (riemannZeta 3).re * Real.log 2 -
          1 / 2 * (riemannZeta 2).re * (Real.log 2) ^ 2 - 1 / 6 * (Real.log 2) ^ 4 +
          2 * MultipleZeta.polylog 4 (1 / 2) := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ (Real.log u) ^ 2 * Real.log (1 - u) / u)
      volume (1 / 2) 1 := by
    have hlog : IntervalIntegrable (fun u : ℝ ↦ Real.log (1 - u)) volume (1 / 2) 1 := by
      have h := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1 / 2)).comp_sub_left 1
      norm_num at h; exact h.symm
    have hcont : ContinuousOn (fun u : ℝ ↦ (Real.log u) ^ 2 / u) (uIcc (1 / 2 : ℝ) 1) := by
      rw [uIcc_of_le (by norm_num)]; exact ((Real.continuousOn_log.mono fun u
        (hu : u ∈ Icc (1 / 2 : ℝ) 1) ↦ (by linarith [hu.1] : u ≠ 0)).pow 2).div continuousOn_id
        fun u (hu : u ∈ Icc (1 / 2 : ℝ) 1) ↦ (by linarith [hu.1] : u ≠ 0)
    convert hlog.continuousOn_mul hcont using 1; ext u; ring
  let H : ℝ → ℝ := fun u ↦ -(Real.log u) ^ 2 * MultipleZeta.polylog 2 u +
    2 * Real.log u * MultipleZeta.polylog 3 u - 2 * MultipleZeta.polylog 4 u
  have hH_cont : ContinuousOn H (Icc (1 / 2 : ℝ) 1) := by
    have hc := fun (k : ℕ) (hk : 2 ≤ k) ↦ (MultipleZeta.continuousOn_polylog_of_two_le hk).mono
      fun u (hu : u ∈ Icc (1 / 2 : ℝ) 1) ↦ ⟨by linarith [hu.1], hu.2⟩
    have hlog : ContinuousOn Real.log (Icc (1 / 2 : ℝ) 1) := Real.continuousOn_log.mono
      fun u (hu : u ∈ Icc (1 / 2 : ℝ) 1) ↦ (by linarith [hu.1] : u ≠ 0)
    exact ((hlog.pow 2 |>.neg).mul (hc 2 le_rfl) |>.add ((continuousOn_const.mul hlog).mul
      (hc 3 (by decide)))).sub (continuousOn_const.mul (hc 4 (by decide)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hH_cont
    (fun u hu ↦ by
      have hu0 : u ≠ 0 := by linarith [hu.1]
      have hua : |u| < 1 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
      have hlog := Real.hasDerivAt_log hu0
      have hlog2 : HasDerivAt (fun t : ℝ ↦ -(Real.log t) ^ 2) (-2 * Real.log u * u⁻¹) u :=
        ((hlog.pow 2).neg).congr_deriv (by simp only [show 2 - 1 = 1 by rfl, pow_one]; ring)
      refine (((hlog2.mul (MultipleZeta.hasDerivAt_polylog_two hu0 hua)).add ((hlog.const_mul 2).mul
        (hasDerivAt_real_polylog (k := 2) (by decide) hua hu0))).sub ((hasDerivAt_real_polylog
        (k := 3) (by decide) hua hu0).const_mul 2)).congr_deriv ?_; field_simp [hu0]; ring) hint
  have hH1 : H 1 = -2 * (riemannZeta 4).re := by
    dsimp only [H]; have h4 := Harmonic.tsum_one_div_nat_add_one_pow (n := 4) (by decide)
    rw [Real.log_one, zero_pow two_ne_zero, neg_zero, zero_mul, mul_zero, zero_mul, zero_add,
      zero_sub, MultipleZeta.polylog_def]; simp only [one_pow]
    rw [show ((4 : ℕ) : ℂ) = (4 : ℂ) by norm_num] at h4; linarith [h4]
  have hH_half : H (1 / 2) = -7 / 4 * (riemannZeta 3).re * Real.log 2 + 1 / 2 *
      (riemannZeta 2).re * (Real.log 2) ^ 2 + 1 / 6 * (Real.log 2) ^ 4 -
      2 * MultipleZeta.polylog 4 (1 / 2) := by
    dsimp only [H]; rw [show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv],
      MultipleZeta.polylog_two_one_half, polylog_three_one_half]
    have hpi2 : Real.pi ^ 2 = 6 * (riemannZeta 2).re := by linarith [Harmonic.riemannZeta_two_re]
    rw [show (Real.pi ^ 2 - 6 * (Real.log 2) ^ 2) / 12 = 1 / 2 * (riemannZeta 2).re - 1 / 2 *
        (Real.log 2) ^ 2 by rw [hpi2]; ring, show Real.pi ^ 2 / 12 = 1 / 2 * (riemannZeta 2).re by
      rw [hpi2]; ring]; ring
  exact ⟨hint, by rw [hH1, hH_half] at hftc; linarith⟩

/-- $\int_0^1 \frac{\log x \log^2(1 + x)}{x}\,dx = \frac{15}{4}\,\mathrm{Re}\,\zeta(4) -
\frac{7}{2}\,\mathrm{Re}\,\zeta(3)\log 2 + \mathrm{Re}\,\zeta(2)(\log 2)^2 -
\frac{1}{6}(\log 2)^4 - 4\,\mathrm{Li}_4(1/2)$. -/
theorem integral_log_mul_log_one_add_sq_div :
    ∫ x in (0 : ℝ)..1, Real.log x * (Real.log (1 + x)) ^ 2 / x =
      15 / 4 * (riemannZeta 4).re - 7 / 2 * (riemannZeta 3).re * Real.log 2 +
        (riemannZeta 2).re * (Real.log 2) ^ 2 - 1 / 6 * (Real.log 2) ^ 4 -
        4 * MultipleZeta.polylog 4 (1 / 2) := by
  have hI1_int : IntervalIntegrable (fun x : ℝ ↦ Real.log x * (Real.log (1 + x)) ^ 2 / x)
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine ((Real.continuous_mul_log.abs.continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self).mono' ((((Real.continuousOn_log.mono fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦
        hx.1.ne').mul ((Real.continuousOn_log.comp (by fun_prop) fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦
          (by linarith [hx.1] : 0 < 1 + x).ne').pow 2)).div continuousOn_id
        fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ hx.1.ne').aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ by
        obtain ⟨hn, hle⟩ := log_one_add_bounds hx.1.le
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hx.1, abs_of_nonneg hn]
        calc |Real.log x| * (Real.log (1 + x)) ^ 2 / x ≤ |Real.log x| * x ^ 2 / x :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hle 2)
                (abs_nonneg _)) hx.1.le
          _ = |x * Real.log x| := by rw [abs_mul, abs_of_pos hx.1]; field_simp [hx.1.ne']))
  have hI2_int : IntervalIntegrable (fun x : ℝ ↦ (Real.log x) ^ 2 * Real.log (1 + x) / (1 + x))
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      (((((Real.continuousOn_log.mono fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ hx.1.ne').pow 2).mul
        (Real.continuousOn_log.comp (by fun_prop) fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦
          (by linarith [hx.1] : 0 < 1 + x).ne')).div (by fun_prop)
        fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ (by linarith [hx.1] : 0 < 1 + x).ne').aestronglyMeasurable
        measurableSet_Ioo) 4
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ by
        obtain ⟨hn, hle⟩ := log_one_add_bounds hx.1.le
        have hexp : (-Real.log x / 2) ^ 2 ≤ x⁻¹ := by
          have h2 := pow_le_pow_left₀ (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le))
            zero_le_two) (by linarith [Real.add_one_le_exp (-Real.log x / 2)] :
              -Real.log x / 2 ≤ Real.exp (-Real.log x / 2)) 2
          rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-Real.log x / 2) = -Real.log x by
            push_cast; ring, Real.exp_neg, Real.exp_log hx.1] at h2
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [hx.1] : 0 < 1 + x), abs_mul,
          abs_pow, abs_of_nonneg hn, sq_abs]
        calc (Real.log x) ^ 2 * Real.log (1 + x) / (1 + x) ≤ (Real.log x) ^ 2 * Real.log (1 + x) :=
              div_le_self (by positivity) (by linarith [hx.1])
          _ ≤ (Real.log x) ^ 2 * x := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
          _ ≤ x * (4 * x⁻¹) := by nlinarith [hx.1]
          _ = 4 := by field_simp [hx.1.ne']))
  have hIBP : ∫ x in (0 : ℝ)..1, Real.log x * (Real.log (1 + x)) ^ 2 / x =
      -∫ x in (0 : ℝ)..1, (Real.log x) ^ 2 * Real.log (1 + x) / (1 + x) := by
    let F0 : ℝ → ℝ := fun x ↦ 1 / 2 * (Real.log x) ^ 2 * (Real.log (1 + x)) ^ 2
    have hF0_0 : Tendsto F0 (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ 1 / 2 * (x * Real.log x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (tendsto_mul_log_nhdsGT_zero.pow 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (by filter_upwards with x; dsimp only [F0]; positivity) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      obtain ⟨hn, hle⟩ := log_one_add_bounds hx.1.le; dsimp only [F0]
      rw [show 1 / 2 * (x * Real.log x) ^ 2 = 1 / 2 * (Real.log x) ^ 2 * x ^ 2 by ring]; gcongr
    have hF0_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F0 (Real.log x * (Real.log (1 + x)) ^ 2 / x +
        (Real.log x) ^ 2 * Real.log (1 + x) / (1 + x)) x := fun x hx ↦ by
      have h1x : 1 + x ≠ 0 := by linarith [hx.1]
      refine ((((Real.hasDerivAt_log hx.1.ne').pow 2).const_mul (1 / 2)).mul
        ((((hasDerivAt_id x).const_add 1).log h1x).pow 2)).congr_deriv ?_
      dsimp only [Pi.pow_apply, id_eq]; simp only [show 2 - 1 = 1 by rfl, pow_one]
      field_simp [hx.1.ne', h1x]; ring
    have hF0_1 : Tendsto F0 (𝓝[<] 1) (𝓝 0) :=
      ((show ContinuousAt F0 1 by dsimp only [F0]; fun_prop (disch := norm_num)).tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (by dsimp only [F0]; simp)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hF0_deriv
      (hI1_int.add hI2_int) hF0_0 hF0_1
    rw [intervalIntegral.integral_add hI1_int hI2_int, sub_zero] at hftc; linarith
  have hsub_eq : -∫ x in (0 : ℝ)..1, (Real.log x) ^ 2 * Real.log (1 + x) / (1 + x) =
      ∫ u in (1 / 2 : ℝ)..1, (Real.log u * (Real.log (1 - u)) ^ 2 / u -
        2 * ((Real.log u) ^ 2 * Real.log (1 - u) / u) + (Real.log u) ^ 3 / u) := by
    let φ : ℝ → ℝ := fun u ↦ (1 - u) / u; have hφ_img : φ '' Ioo (1 / 2 : ℝ) 1 = Ioo 0 1 := by
      ext x; simp only [mem_image, Set.mem_Ioo]; refine ⟨?_, ?_⟩
      · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
        exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      · rintro ⟨hx0, hx1⟩; refine ⟨(1 + x)⁻¹, ⟨(lt_inv_comm₀ (by norm_num) (by linarith)).mpr
          (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩, ?_⟩
        dsimp only [φ]; field_simp [(by linarith : 1 + x ≠ 0)]; ring
    have hφ_deriv : ∀ u ∈ Ioo (1 / 2 : ℝ) 1,
        HasDerivWithinAt φ (-(u ^ 2)⁻¹) (Ioo (1 / 2) 1) u := fun u hu ↦ by
      refine (((hasDerivAt_inv (by linarith [hu.1])).sub_const 1).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
        dsimp only [φ]; field_simp [(by linarith [ht.1] : t ≠ 0)])).hasDerivWithinAt
    have hφ_inj : InjOn φ (Ioo (1 / 2) 1) := fun u₁ hu₁ u₂ hu₂ h ↦ by
      dsimp only [φ] at h
      field_simp [(by linarith [hu₁.1] : u₁ ≠ 0), (by linarith [hu₂.1] : u₂ ≠ 0)] at h; linarith
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj
      (fun x : ℝ ↦ (Real.log x) ^ 2 * Real.log (1 + x) / (1 + x))
    rw [hφ_img] at hcov
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
      hcov, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 < u := by linarith [hu.1]
    have h1u : 0 < 1 - u := by linarith [hu.2]
    dsimp only [φ, smul_eq_mul]; rw [abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hu0 2)),
      Real.log_div h1u.ne' hu0.ne', show 1 + (1 - u) / u = u⁻¹ by field_simp [hu0.ne']; ring,
      Real.log_inv]; field_simp [hu0.ne']; ring
  have h3_int : IntervalIntegrable (fun u : ℝ ↦ (Real.log u) ^ 3 / u) volume (1 / 2) 1 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (((Real.continuousOn_log.mono fun u
      (hu : u ∈ Icc (1 / 2 : ℝ) 1) ↦ (by linarith [hu.1] : u ≠ 0)).pow 3).div continuousOn_id
      fun u (hu : u ∈ Icc (1 / 2 : ℝ) 1) ↦ (by linarith [hu.1] : u ≠ 0))
  have h3_val : ∫ u in (1 / 2 : ℝ)..1, (Real.log u) ^ 3 / u = -1 / 4 * (Real.log 2) ^ 4 := by
    have hderiv : ∀ u ∈ uIcc (1 / 2 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ 1 / 4 * (Real.log t) ^ 4)
        ((Real.log u) ^ 3 / u) u := fun u hu ↦ by
      rw [uIcc_of_le (by norm_num)] at hu; have hu0 : u ≠ 0 := by linarith [hu.1]
      refine (((Real.hasDerivAt_log hu0).pow 4).const_mul (1 / 4)).congr_deriv ?_
      simp only [show 4 - 1 = 3 by rfl, Nat.cast_ofNat]; field_simp [hu0]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv h3_int
    rw [Real.log_one, zero_pow (by decide), mul_zero, zero_sub, one_div, Real.log_inv] at hftc
    linarith
  have h1_int := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    integrableOn_log_mul_log_one_sub_sq_div.1).mono_set
    (uIcc_sub_zero_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) le_rfl)
  rw [hIBP, hsub_eq, intervalIntegral.integral_add (h1_int.sub
    (integral_log_sq_mul_log_one_sub_div_half.1.const_mul 2)) h3_int, intervalIntegral.integral_sub
    h1_int (integral_log_sq_mul_log_one_sub_div_half.1.const_mul 2),
    intervalIntegral.integral_const_mul, integral_Ioo_log_mul_log_one_sub_sq_div_half,
    integral_log_sq_mul_log_one_sub_div_half.2, h3_val]; ring

private lemma complex_log_one_add_I_mul {x : ℝ} (hx : 0 < x) : Complex.log (1 + I * (x : ℂ)) =
    ((Real.log (1 + x ^ 2) / 2 : ℝ) : ℂ) + ((arctan x : ℝ) : ℂ) * I := by
  have hr : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [complex_log_of_re_im (θ := arctan x) hr ⟨by linarith [Real.neg_pi_div_two_lt_arctan x,
      Real.pi_pos], by linarith [Real.arctan_lt_pi_div_two x, Real.pi_pos]⟩
    (by rw [Real.cos_arctan, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_re, Complex.I_im, Complex.ofReal_im]; ring_nf; field_simp [hr.ne'])
    (by rw [Real.sin_arctan, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, Complex.ofReal_re]; ring_nf; field_simp [hr.ne']),
    Real.log_sqrt (by positivity)]

private lemma norm_inv_one_add_I_mul_lt_one {x : ℝ} (hx : 0 < x) : ‖(1 + I * (x : ℂ))⁻¹‖ < 1 := by
  have hsq : 1 < ‖1 + I * (x : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have h1 : 1 < ‖1 + I * (x : ℂ)‖ := by nlinarith [norm_nonneg (1 + I * (x : ℂ))]
  rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h1

private lemma tendsto_arctan_antideriv_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ (-multiplePolylog [3] (1 + I * (x : ℂ))⁻¹ -
      Complex.log (1 + I * (x : ℂ)) * multiplePolylog [2] (1 + I * (x : ℂ))⁻¹ -
      1 / 3 * Complex.log (1 + I * (x : ℂ)) ^ 3 +
      1 / 2 * Complex.log (1 + I * (x : ℂ)) ^ 2 * Complex.log (I * (x : ℂ))).im)
      (𝓝[>] 0) (𝓝 0) := by
  let w : ℝ → ℂ := fun x ↦ (1 + I * (x : ℂ))⁻¹
  let u : ℝ → ℂ := fun x ↦ Complex.log (1 + I * (x : ℂ))
  let v : ℝ → ℂ := fun x ↦ Complex.log (I * (x : ℂ))
  have hw_within : Tendsto w (𝓝[>] 0) (𝓝[Metric.closedBall 0 1] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((show ContinuousAt w 0 by dsimp only [w]; fun_prop (disch := norm_num)).tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (by dsimp only [w]; simp)) (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Metric.mem_closedBall, dist_zero_right]; exact (norm_inv_one_add_I_mul_lt_one hx).le)
  have hu_lim : Tendsto u (𝓝[>] 0) (𝓝 0) := (((Complex.differentiableAt_log (by simp)
    ).continuousAt.comp (by fun_prop : Continuous fun x : ℝ ↦ 1 + I * (x : ℂ)
    ).continuousAt).tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by simp only
    [Function.comp_apply, Complex.ofReal_zero, mul_zero, add_zero, Complex.log_one])
  have hli3_lim : Tendsto (fun x : ℝ ↦ (multiplePolylog [3] (w x)).im) (𝓝[>] 0) (𝓝 0) := by
    have hc := ((MultipleZeta.continuousOn_multiplePolylog_cons_replicate_one (k := 3) (by decide)
      0) 1 (by simp)).tendsto.comp hw_within
    rw [show (fun x : ℝ ↦ (multiplePolylog [3] (w x)).im) = Complex.im ∘ multiplePolylog [3] ∘ w
      from rfl]
    exact ((Complex.continuous_im.tendsto _).comp hc).trans_eq (by
      simp [MultipleZeta.multiplePolylog_one])
  have hli2_lim := ((MultipleZeta.continuousOn_multiplePolylog_cons_replicate_one (k := 2) le_rfl
    0) 1 (by simp)).tendsto.comp hw_within
  have h2_lim : Tendsto (fun x : ℝ ↦ (u x * multiplePolylog [2] (w x)).im) (𝓝[>] 0) (𝓝 0) :=
    ((Complex.continuous_im.tendsto _).comp (hu_lim.mul hli2_lim)).trans_eq (by simp)
  have h3_lim : Tendsto (fun x : ℝ ↦ (1 / 3 * (u x) ^ 3).im) (𝓝[>] 0) (𝓝 0) :=
    ((Complex.continuous_im.tendsto _).comp ((tendsto_const_nhds (x := (1 / 3 : ℂ))).mul
      (hu_lim.pow 3))).trans_eq (by simp)
  have h4_lim : Tendsto (fun x : ℝ ↦ (1 / 2 * (u x) ^ 2 * v x).im) (𝓝[>] 0) (𝓝 0) := by
    have hu_div : Tendsto (fun x : ℝ ↦ u x / (x : ℂ)) (𝓝[>] 0) (𝓝 I) := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 + I * (x : ℂ)) I 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt.const_mul I).const_add (1 : ℂ)
      have hd : HasDerivAt u I 0 :=
        (((Complex.hasDerivAt_log (by simp)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0
          hlin).congr_deriv (by simp)
      exact ((hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsWithin_mono 0 fun _ hx ↦
        ne_of_gt (mem_Ioi.mp hx))).congr fun x ↦ by simp [u, div_eq_inv_mul, Complex.real_smul]
    have hv_lim : Tendsto (fun x : ℝ ↦ ((x : ℂ) ^ 2) * v x) (𝓝[>] 0) (𝓝 0) := by
      have hx0 : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 0) (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).comp nhdsWithin_le_nhds
      have h1 : Tendsto (fun x : ℝ ↦ (x : ℂ) * ((x : ℂ) * (Real.log x : ℂ))) (𝓝[>] 0) (𝓝 0) := by
        simpa using hx0.mul (by simpa [Function.comp_def] using
          (Complex.continuous_ofReal.tendsto 0).comp tendsto_mul_log_nhdsGT_zero)
      have h2 : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ 2 * (((Real.pi / 2 : ℝ) : ℂ) * I))
          (𝓝[>] 0) (𝓝 0) := by simpa using (hx0.pow 2).mul tendsto_const_nhds
      refine (by simpa using h1.add h2 : Tendsto (fun x : ℝ ↦ (x : ℂ) * ((x : ℂ) *
          (Real.log x : ℂ)) + (x : ℂ) ^ 2 * (((Real.pi / 2 : ℝ) : ℂ) * I))
        (𝓝[>] 0) (𝓝 0)).congr' (by
          filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
          have hvx := complex_log_of_re_im (z := I * (x : ℂ)) (θ := Real.pi / 2) hx
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            (by simp [Real.cos_pi_div_two]) (by simp [Real.sin_pi_div_two])
          dsimp only [v]; rw [hvx]; ring)
    have hmain : Tendsto (fun x : ℝ ↦ 1 / 2 * (u x / (x : ℂ)) ^ 2 * ((x : ℂ) ^ 2 * v x))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 / 2 : ℂ))).mul (hu_div.pow 2)).mul hv_lim
    refine ((Complex.continuous_im.tendsto 0).comp hmain).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x); dsimp only [Function.comp_apply]
    rw [show 1 / 2 * (u x / (x : ℂ)) ^ 2 * ((x : ℂ) ^ 2 * v x) = 1 / 2 * (u x) ^ 2 * v x by
      field_simp [Complex.ofReal_ne_zero.mpr hx.ne']]
  simpa [w, u, v] using (((hli3_lim.neg.sub h2_lim).sub h3_lim).add h4_lim)

/-- $\int_0^1 \frac{\log(1 + x^2)\arctan x}{x}\,dx = 2\,W(3) + G\log 2 -
\frac{3}{64}\pi^3 - \frac{1}{16}\pi(\log 2)^2$. -/
theorem integral_log_one_add_sq_mul_arctan_div :
    ∫ x in (0 : ℝ)..1, Real.log (1 + x ^ 2) * arctan x / x =
      2 * paperW3 + catalanConstant * Real.log 2 - 3 / 64 * Real.pi ^ 3 -
        1 / 16 * Real.pi * (Real.log 2) ^ 2 := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.log (1 + x ^ 2) * arctan x / x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      ((((Real.continuousOn_log.comp (by fun_prop : Continuous fun x : ℝ ↦ 1 + x ^ 2).continuousOn
        fun x _ ↦ (by positivity : 0 < 1 + x ^ 2).ne').mul
        Real.continuous_arctan.continuousOn).div continuousOn_id
        fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ hx.1.ne').aestronglyMeasurable measurableSet_Ioo)
      (Real.pi / 2) ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ by
        obtain ⟨hn, hle⟩ := log_one_add_bounds (sq_nonneg x)
        have ha : |arctan x| ≤ Real.pi / 2 := (abs_lt.mpr (Real.arctan_mem_Ioo x)).le
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hn, abs_of_pos hx.1]
        calc Real.log (1 + x ^ 2) * |arctan x| / x ≤ x ^ 2 * (Real.pi / 2) / x :=
              div_le_div_of_nonneg_right (mul_le_mul hle ha (abs_nonneg _) (by positivity)) hx.1.le
          _ = x * (Real.pi / 2) := by field_simp [hx.1.ne']
          _ ≤ 1 * (Real.pi / 2) := mul_le_mul_of_nonneg_right hx.2.le (by positivity)
          _ = Real.pi / 2 := one_mul _))
  let w : ℝ → ℂ := fun x ↦ (1 + I * (x : ℂ))⁻¹
  let u : ℝ → ℂ := fun x ↦ Complex.log (1 + I * (x : ℂ))
  let v : ℝ → ℂ := fun x ↦ Complex.log (I * (x : ℂ))
  let GA : ℝ → ℂ := fun x ↦ -multiplePolylog [3] (w x) - u x * multiplePolylog [2] (w x) -
    1 / 3 * (u x) ^ 3 + 1 / 2 * (u x) ^ 2 * v x
  have h1x_ne : ∀ x : ℝ, 1 + I * (x : ℂ) ≠ 0 := fun x h ↦ by
    have := congrArg Complex.re h; simp at this
  have hGA_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ (GA t).im)
      (1 / 2 * (Real.log (1 + x ^ 2) * arctan x / x)) x := fun x hx ↦ by
    have hwn := norm_inv_one_add_I_mul_lt_one hx.1; have hw0 : w x ≠ 0 := inv_ne_zero (h1x_ne x)
    have h1x_slit : 1 + I * (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
    have hix_slit : I * (x : ℂ) ∈ Complex.slitPlane := Or.inr (by simp [hx.1.ne'])
    have hd_lin : HasDerivAt (fun t : ℝ ↦ 1 + I * (t : ℂ)) I x := by
      simpa using (Complex.ofRealCLM.hasDerivAt.const_mul I).const_add (1 : ℂ)
    have hd_w : HasDerivAt w (-I * (w x) ^ 2) x := by
      refine (hd_lin.inv (h1x_ne x)).congr_deriv ?_; dsimp only [w]; field_simp [h1x_ne x]
    have hd_u : HasDerivAt u (I * w x) x :=
      (hd_lin.clog_real h1x_slit).congr_deriv (by dsimp only [w]; ring)
    have hd_v : HasDerivAt v ((x : ℂ)⁻¹) x := by
      have hd_ix : HasDerivAt (fun t : ℝ ↦ I * (t : ℂ)) I x := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_mul I
      exact (hd_ix.clog_real hix_slit).congr_deriv (by field_simp [hx.1.ne'])
    have h1w_log : Complex.log (1 - w x) = v x - u x := by
      have ha1 : Complex.arg (I * (x : ℂ)) = Real.pi / 2 := by
        rw [Complex.arg_eq_pi_div_two_iff]; simp [hx.1]
      have ha2 : Complex.arg (w x) = -arctan x := by
        dsimp only [w]; rw [Complex.arg_inv, ite_eq_right (Complex.slitPlane_arg_ne_pi h1x_slit),
          ← Complex.log_im, complex_log_one_add_I_mul hx.1, complex_add_mul_I_im]
      rw [show 1 - w x = (I * (x : ℂ)) * w x by dsimp only [w]; field_simp [h1x_ne x]; ring,
        Complex.log_mul (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx.1.ne')) hw0
          (by rw [ha1, ha2]; exact ⟨by linarith [Real.arctan_lt_pi_div_two x, Real.pi_pos],
            by linarith [Real.neg_pi_div_two_lt_arctan x, Real.pi_pos]⟩),
        Complex.log_inv _ (Complex.slitPlane_arg_ne_pi h1x_slit)]; dsimp only [u, v]; ring
    have hd_GA : HasDerivAt GA (1 / 2 * (u x) ^ 2 * (x : ℂ)⁻¹) x := by
      have hd_li3 := (MultipleZeta.hasDerivAt_multiplePolylog_cons_replicate_one (k := 2)
        (by decide) 0 hwn hw0).scomp x hd_w
      have hd_li2 := (MultipleZeta.hasDerivAt_multiplePolylog_cons_replicate_one (k := 1) le_rfl
        0 hwn hw0).scomp x hd_w
      refine ((((hd_li3.neg).sub (hd_u.mul hd_li2)).sub ((hd_u.pow 3).const_mul (1 / 3))).add
        (((hd_u.pow 2).const_mul (1 / 2)).mul hd_v)).congr_deriv ?_
      dsimp only [Function.comp_apply, List.replicate_zero, smul_eq_mul, Pi.pow_apply, w]
      rw [show (1 + 1 : ℕ) = 2 by rfl, show multiplePolylog [1] (1 + I * (x : ℂ))⁻¹ =
          multiplePolylog (List.replicate 1 1) (1 + I * (x : ℂ))⁻¹ by simp,
        MultipleZeta.multiplePolylog_replicate_one 1 hwn]
      have h1w' : Complex.log (1 - (1 + I * (x : ℂ))⁻¹) = v x - u x := h1w_log; rw [h1w']
      simp only [Nat.factorial_one, Nat.cast_one, pow_one, div_one, show (3 - 1 : ℕ) = 2 by rfl,
        show (2 - 1 : ℕ) = 1 by rfl]; field_simp [h1x_ne x, hw0]; ring
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd_GA).congr_deriv ?_
    dsimp only [Complex.imCLM_apply, u]
    rw [complex_log_one_add_I_mul hx.1, sq, complex_add_mul_I_mul,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I by push_cast; ring,
      show ((x : ℝ) : ℂ)⁻¹ = ((x⁻¹ : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I by push_cast; ring,
      mul_assoc, complex_add_mul_I_mul, complex_add_mul_I_mul, complex_add_mul_I_im]; ring
  have hGA1 : Tendsto (fun x : ℝ ↦ (GA x).im) (𝓝[<] 1) (𝓝 (GA 1).im) := by
    have hc_w : ContinuousAt w 1 := by dsimp only [w]; fun_prop (disch := exact h1x_ne 1)
    have hnhds1 : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 (w 1) := Metric.closedBall_mem_nhds_of_mem
      (by rw [Metric.mem_ball, dist_zero_right]; exact norm_inv_one_add_I_mul_lt_one one_pos)
    have hli3 := ((MultipleZeta.continuousOn_multiplePolylog_cons_replicate_one (k := 3) (by decide)
      0).continuousAt hnhds1).comp hc_w
    have hli2 := ((MultipleZeta.continuousOn_multiplePolylog_cons_replicate_one (k := 2) le_rfl
      0).continuousAt hnhds1).comp hc_w
    have hu1 : ContinuousAt u 1 :=
      (Complex.differentiableAt_log (Or.inl (by simp))).continuousAt.comp (by fun_prop)
    have hv1 : ContinuousAt v 1 :=
      (Complex.differentiableAt_log (Or.inr (by simp))).continuousAt.comp (by fun_prop)
    exact (Complex.continuous_im.continuousAt.comp (((hli3.neg.sub (hu1.mul hli2)).sub
      (tendsto_const_nhds.mul (hu1.pow 3))).add ((tendsto_const_nhds.mul (hu1.pow 2)).mul hv1))
      ).tendsto.mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hGA_deriv
    (hint.const_mul (1 / 2)) tendsto_arctan_antideriv_nhdsGT_zero hGA1
  rw [intervalIntegral.integral_const_mul, sub_zero] at hftc
  have hw1 : w 1 = starRingEnd ℂ ((1 + I) / 2) := by
    dsimp only [w]; rw [Complex.ofReal_one, mul_one, map_div₀, map_add, map_one, Complex.conj_I,
      map_ofNat]; apply Complex.ext <;> simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
      <;> norm_num
  have hli3_val : (multiplePolylog [3] (w 1)).im = -paperW3 := by
    rw [hw1, MultipleZeta.multiplePolylog_conj, Complex.conj_im,
      MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 1 norm_one_add_I_div_two_le_one,
      show ((1 + 2 : ℕ) : ℤ) = 3 by rfl, paperW3_def]
  have hli2 : multiplePolylog [2] (w 1) = ((Real.pi ^ 2 / 12 - 1 / 8 * (Real.log 2) ^ 2 -
      Real.pi ^ 2 / 32 : ℝ) : ℂ) +
        ((-(catalanConstant - Real.pi / 8 * Real.log 2) : ℝ) : ℂ) * I := by
    rw [hw1, MultipleZeta.multiplePolylog_conj,
      MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 0 norm_one_add_I_div_two_le_one,
      show ((0 + 2 : ℕ) : ℤ) = 2 by rfl]; exact Complex.ext
      (by rw [Complex.conj_re, re_polylog_two_one_add_I_div_two, complex_add_mul_I_re])
      (by rw [Complex.conj_im, im_polylog_two_one_add_I_div_two, complex_add_mul_I_im])
  have hu1 : u 1 = ((Real.log 2 / 2 : ℝ) : ℂ) + ((Real.pi / 4 : ℝ) : ℂ) * I := by
    dsimp only [u]; have h := complex_log_one_add_I_mul one_pos
    rwa [Real.arctan_one, show (1 : ℝ) + 1 ^ 2 = 2 by norm_num] at h
  have hv1 : v 1 = ((0 : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I := by
    dsimp only [v]; rw [Complex.ofReal_one, mul_one, Complex.log, Complex.norm_I, Real.log_one,
      Complex.arg_I]
  have hGA1_val : (GA 1).im = paperW3 + catalanConstant * Real.log 2 / 2 -
      3 / 128 * Real.pi ^ 3 - 1 / 32 * Real.pi * (Real.log 2) ^ 2 := by
    have hp1 : (u 1 * multiplePolylog [2] (w 1)).im = (Real.log 2 / 2) *
        (-(catalanConstant - Real.pi / 8 * Real.log 2)) + (Real.pi / 4) *
        (Real.pi ^ 2 / 12 - 1 / 8 * (Real.log 2) ^ 2 - Real.pi ^ 2 / 32) := by
      rw [hu1, hli2, complex_add_mul_I_mul, complex_add_mul_I_im]
    have hp2 : (1 / 3 * (u 1) ^ 3).im =
        1 / 3 * (3 * (Real.log 2 / 2) ^ 2 * (Real.pi / 4) - (Real.pi / 4) ^ 3) := by
      rw [hu1, pow_three, complex_add_mul_I_mul, complex_add_mul_I_mul,
        show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I by push_cast; ring,
        complex_add_mul_I_mul, complex_add_mul_I_im]; ring
    have hp3 : (1 / 2 * (u 1) ^ 2 * v 1).im =
        1 / 2 * ((Real.log 2 / 2) ^ 2 - (Real.pi / 4) ^ 2) * (Real.pi / 2) := by
      rw [hu1, hv1, sq, complex_add_mul_I_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) +
        ((0 : ℝ) : ℂ) * I by push_cast; ring, complex_add_mul_I_mul, complex_add_mul_I_mul,
        complex_add_mul_I_im]; ring
    dsimp only [GA]; rw [Complex.add_im, Complex.sub_im, Complex.sub_im, Complex.neg_im, hli3_val,
      hp1, hp2, hp3]; ring
  rw [hGA1_val] at hftc; linarith

end UnitIntervalIntegrals

/-! ### Generic 1D Sector-FTC Theorems -/

section SectorFTC

private lemma continuousOn_radial_arc_deriv {F : ℂ → ℂ} {U : Set ℂ} (hF_ana : AnalyticOnNhd ℂ F U)
    {S : Set (ℝ × ℝ)} (hS : ∀ p ∈ S, (p.1 : ℂ) * Complex.exp (I * p.2) ∈ U) :
    ContinuousOn (fun p : ℝ × ℝ ↦ I * Complex.exp (I * p.2) *
        F ((p.1 : ℂ) * Complex.exp (I * p.2)) + I * (p.1 : ℂ) * Complex.exp (I * p.2) *
        (deriv F ((p.1 : ℂ) * Complex.exp (I * p.2)) * Complex.exp (I * p.2))) S :=
  ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ I * Complex.exp (I * p.2)).continuousOn.mul
    (hF_ana.continuousOn.comp (by fun_prop) hS)).add ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
    I * (p.1 : ℂ) * Complex.exp (I * p.2)).continuousOn.mul ((hF_ana.deriv.continuousOn.comp
    (by fun_prop) hS).mul (by fun_prop : Continuous fun p : ℝ × ℝ ↦
    Complex.exp (I * p.2)).continuousOn))

private lemma hasDerivAt_radial_arc {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) {r₀ : ℝ}
    (hr₀ : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), (r₀ : ℂ) * Complex.exp (I * θ) ∈ U) :
    HasDerivAt (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi / 2, I * (r : ℂ) * Complex.exp (I * θ) *
        F ((r : ℂ) * Complex.exp (I * θ))) (∫ θ in (0 : ℝ)..Real.pi / 2, I * Complex.exp (I * θ) *
        F ((r₀ : ℂ) * Complex.exp (I * θ)) + I * (r₀ : ℂ) * Complex.exp (I * θ) *
        (deriv F ((r₀ : ℂ) * Complex.exp (I * θ)) * Complex.exp (I * θ))) r₀ := by
  let W : Set (ℝ × ℝ) := {p : ℝ × ℝ | (p.1 : ℂ) * Complex.exp (I * p.2) ∈ U}
  have hsub : {r₀} ×ˢ Icc (0 : ℝ) (Real.pi / 2) ⊆ W := fun p ⟨hr, hθ⟩ ↦ by
    rw [mem_singleton_iff] at hr; dsimp only [W, mem_ofPred_eq]; rw [hr]; exact hr₀ p.2 hθ
  obtain ⟨u, v, hu_open, _, hru, hIccv, huv⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc (hU.preimage (by fun_prop)) hsub
  obtain ⟨ε₀, hε₀_pos, hball₀⟩ := Metric.isOpen_iff.mp hu_open r₀ (hru rfl)
  let ε : ℝ := ε₀ / 2 ; have hε_pos : 0 < ε := half_pos hε₀_pos
  have hcb : ∀ p ∈ Metric.closedBall r₀ ε ×ˢ Icc (0 : ℝ) (Real.pi / 2), (p.1 : ℂ) *
      Complex.exp (I * p.2) ∈ U := fun p ⟨hr, hθ⟩ ↦ huv ⟨hball₀ (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hr).trans_lt (half_lt_self hε₀_pos))), hIccv hθ⟩
  have hF_ana := hF.analyticOnNhd hU ; let H : ℝ → ℝ → ℂ := fun r θ ↦ I * (r : ℂ) *
    Complex.exp (I * θ) * F ((r : ℂ) * Complex.exp (I * θ))
  let H' : ℝ → ℝ → ℂ := fun r θ ↦ I * Complex.exp (I * θ) * F ((r : ℂ) * Complex.exp (I * θ)) +
    I * (r : ℂ) * Complex.exp (I * θ) * (deriv F ((r : ℂ) * Complex.exp (I * θ)) *
      Complex.exp (I * θ))
  have hH'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ H' p.1 p.2)
      (Metric.closedBall r₀ ε ×ˢ Icc 0 (Real.pi / 2)) := continuousOn_radial_arc_deriv hF_ana hcb
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r₀ ε).prod isCompact_Icc).exists_bound_of_continuousOn
    hH'_cont.norm
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hH_int : ∀ r ∈ Metric.ball r₀ ε, IntervalIntegrable (H r) volume 0 (Real.pi / 2) :=
    fun r hr ↦ ((by fun_prop : Continuous fun θ : ℝ ↦ I * (r : ℂ) * Complex.exp (I * θ)
      ).continuousOn.mul (hF_ana.continuousOn.comp (by fun_prop) fun θ hθ ↦
      hcb (r, θ) ⟨Metric.ball_subset_closedBall hr, hθ⟩)).intervalIntegrable_of_Icc hpi2
  have hH'_int : IntervalIntegrable (H' r₀) volume 0 (Real.pi / 2) := (hH'_cont.comp
    (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦
    ⟨Metric.mem_closedBall_self hε_pos.le, hθ⟩).intervalIntegrable_of_Icc hpi2
  have hmeas_F : ∀ᶠ r in 𝓝 r₀,
      AEStronglyMeasurable (H r) (volume.restrict (uIoc 0 (Real.pi / 2))) := by
    filter_upwards [Metric.ball_mem_nhds r₀ hε_pos] with r hr
    exact (hH_int r hr).aestronglyMeasurable_restrict_uIoc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds r₀ hε_pos) hmeas_F (hH_int r₀ (Metric.mem_ball_self hε_pos))
    hH'_int.aestronglyMeasurable_restrict_uIoc (by
      filter_upwards with θ hθ r hr; rw [uIoc_of_le hpi2] at hθ; simpa only [Real.norm_of_nonneg
        (norm_nonneg _)] using hC (r, θ) ⟨Metric.ball_subset_closedBall hr, ⟨hθ.1.le, hθ.2⟩⟩)
    (intervalIntegrable_const (c := C)) (by
      filter_upwards with θ hθ r hr; rw [uIoc_of_le hpi2] at hθ
      have hd_arg : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.exp (I * θ))
          (Complex.exp (I * θ)) r := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const (Complex.exp (I * θ))
      have hd_F := ((hF_ana _ (hcb (r, θ) ⟨Metric.ball_subset_closedBall hr,
        ⟨hθ.1.le, hθ.2⟩⟩)).differentiableAt.hasDerivAt.scomp r hd_arg).congr_deriv (mul_comm _ _)
      exact (by simpa [mul_assoc] using (Complex.ofRealCLM.hasDerivAt.const_mul
        I).mul_const (Complex.exp (I * θ)) : HasDerivAt (fun s : ℝ ↦ I * (s : ℂ) *
        Complex.exp (I * θ)) (I * Complex.exp (I * θ)) r).mul hd_F)).2

/-- 1D Green/FTC identity on the quarter-annulus `[δ, R] × [0, π / 2]`: for `F` holomorphic on an
open set `U` containing `{r e^{iθ} | r ∈ [δ, R], θ ∈ [0, π / 2]}`, the radial integral difference
equals the outer minus inner quarter-circle arc integral. -/
theorem sector_annulus_radial_sub_eq_arc {F : ℂ → ℂ} {U : Set ℂ} {δ R : ℝ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hδR : δ ≤ R)
    (hU_sub : ∀ r ∈ Icc δ R, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), (r : ℂ) * Complex.exp (I * θ) ∈ U) :
    (∫ r in δ..R, I * F (I * (r : ℂ))) - (∫ r in δ..R, F (r : ℂ)) =
      (∫ θ in (0 : ℝ)..Real.pi / 2,
        I * (R : ℂ) * Complex.exp (I * θ) * F ((R : ℂ) * Complex.exp (I * θ))) -
      (∫ θ in (0 : ℝ)..Real.pi / 2,
        I * (δ : ℂ) * Complex.exp (I * θ) * F ((δ : ℂ) * Complex.exp (I * θ))) := by
  have hF_ana := hF.analyticOnNhd hU ; let J : ℝ → ℂ := fun r ↦ ∫ θ in (0 : ℝ)..Real.pi / 2,
    I * (r : ℂ) * Complex.exp (I * θ) * F ((r : ℂ) * Complex.exp (I * θ))
  have hJ_deriv : ∀ r ∈ Icc δ R, HasDerivAt J (I * F (I * (r : ℂ)) - F (r : ℂ)) r := fun r hr ↦ by
    let G : ℝ → ℂ := fun θ ↦ Complex.exp (I * θ) * F ((r : ℂ) * Complex.exp (I * θ))
    let G' : ℝ → ℂ := fun θ ↦ I * Complex.exp (I * θ) * F ((r : ℂ) * Complex.exp (I * θ)) +
      I * (r : ℂ) * Complex.exp (I * θ) * (deriv F ((r : ℂ) * Complex.exp (I * θ)) *
        Complex.exp (I * θ))
    have hG_deriv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt G (G' θ) θ := fun θ hθ ↦ by
      rw [uIcc_of_le (by positivity)] at hθ
      have hd_exp : HasDerivAt (fun t : ℝ ↦ Complex.exp (I * t)) (I * Complex.exp (I * θ)) θ := by
        simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul I).cexp
      refine (hd_exp.mul ((hF_ana _ (hU_sub r hr θ hθ)).differentiableAt.hasDerivAt.scomp θ
        (hd_exp.const_mul (r : ℂ)))).congr_deriv ?_; dsimp only [Function.comp_apply, G']; ring
    have hG'_cont : ContinuousOn G' (Icc 0 (Real.pi / 2)) :=
      (continuousOn_radial_arc_deriv hF_ana (S := {r} ×ˢ Icc (0 : ℝ) (Real.pi / 2))
        fun p ⟨hpr, hpθ⟩ ↦ (mem_singleton_iff.mp hpr) ▸ hU_sub r hr p.2 hpθ).comp
        (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦ ⟨rfl, hθ⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      (hG'_cont.intervalIntegrable_of_Icc (by positivity))
    have hG_pi2 : G (Real.pi / 2) = I * F (I * (r : ℂ)) := by
      dsimp only [G]; rw [complex_exp_I_mul_pi_div_two, mul_comm (r : ℂ) I]
    rw [hG_pi2, show G 0 = F (r : ℂ) by simp [G]] at hftc
    exact hftc ▸ hasDerivAt_radial_arc hU hF (hU_sub r hr)
  have hint_im : IntervalIntegrable (fun r : ℝ ↦ I * F (I * (r : ℂ))) volume δ R :=
    (continuous_const.continuousOn.mul (hF_ana.continuousOn.comp (by fun_prop) fun r hr ↦ by
      have h := hU_sub r hr (Real.pi / 2) ⟨by positivity, le_rfl⟩
      rwa [complex_exp_I_mul_pi_div_two, mul_comm (r : ℂ) I] at h)).intervalIntegrable_of_Icc hδR
  have hint_re : IntervalIntegrable (fun r : ℝ ↦ F (r : ℂ)) volume δ R :=
    (hF_ana.continuousOn.comp (by fun_prop) fun r hr ↦ by
      simpa using hU_sub r hr 0 ⟨le_rfl, by positivity⟩).intervalIntegrable_of_Icc hδR
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr ↦ hJ_deriv r (uIcc_of_le hδR ▸ hr)) (hint_im.sub hint_re)
  rwa [intervalIntegral.integral_sub hint_im hint_re] at hftc

private lemma continuousOn_primitive_unit {g : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 1) :
    ContinuousOn (fun x : ℝ ↦ ∫ r in (0 : ℝ)..x, g r) (Icc 0 1) := by
  simpa [uIcc_of_le zero_le_one] using
    intervalIntegral.continuousOn_primitive_interval' (a := (0 : ℝ)) hg left_mem_uIcc

/-- 1D quarter-sector FTC on the unit quarter-disk: for `F` holomorphic on an open `U` containing
`{r e^{iθ} | r ∈ (0, 1), θ ∈ [0, π / 2]}` with radial integrability on `[0, 1]`, vanishing inner
`δ`-arc as `δ → 0⁺`, and convergent outer `R`-arc as `R → 1⁻`, the imaginary minus real radial
integral equals the outer quarter-circle arc integral. -/
theorem sector_radial_integral_sub_eq_arc {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hU_sub : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), (r : ℂ) * Complex.exp (I * θ) ∈ U)
    (hF_re : IntervalIntegrable (fun r : ℝ ↦ F (r : ℂ)) volume 0 1)
    (hF_im : IntervalIntegrable (fun r : ℝ ↦ F (I * (r : ℂ))) volume 0 1)
    (hδ : Tendsto (fun δ : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi / 2,
      (δ : ℂ) * Complex.exp (I * θ) * F ((δ : ℂ) * Complex.exp (I * θ))) (𝓝[>] 0) (𝓝 0))
    (hR : Tendsto (fun R : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi / 2,
      I * (R : ℂ) * Complex.exp (I * θ) * F ((R : ℂ) * Complex.exp (I * θ))) (𝓝[<] 1)
      (𝓝 (∫ θ in (0 : ℝ)..Real.pi / 2, I * Complex.exp (I * θ) * F (Complex.exp (I * θ))))) :
    (∫ r in (0 : ℝ)..1, I * F (I * (r : ℂ))) - (∫ r in (0 : ℝ)..1, F (r : ℂ)) =
      ∫ θ in (0 : ℝ)..Real.pi / 2, I * Complex.exp (I * θ) * F (Complex.exp (I * θ)) := by
  have tendsto_left : ∀ {g : ℝ → ℂ} {R : ℝ}, IntervalIntegrable g volume 0 1 → R ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun δ : ℝ ↦ ∫ r in δ..R, g r) (𝓝[>] 0) (𝓝 (∫ r in (0 : ℝ)..R, g r)) := by
    intro g R hg hRmem
    have h0 : Tendsto (fun δ : ℝ ↦ (∫ r in (0 : ℝ)..R, g r) - ∫ r in (0 : ℝ)..δ, g r) (𝓝[>] 0)
        (𝓝 ((∫ r in (0 : ℝ)..R, g r) - ∫ r in (0 : ℝ)..0, g r)) := tendsto_const_nhds.sub
      (((continuousOn_primitive_unit hg) 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (by
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
          exact ⟨hδ.1.le, hδ.2.le⟩)))
    rw [intervalIntegral.integral_same, sub_zero] at h0
    refine h0.congr' ?_; filter_upwards [Ioo_mem_nhdsGT hRmem.1] with δ hδ
    linear_combination -(intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := δ)
      (c := R) (hg.mono_set (uIcc_sub_zero_one le_rfl hδ.1.le (hδ.2.le.trans hRmem.2.le)))
      (hg.mono_set (uIcc_sub_zero_one hδ.1.le hδ.2.le hRmem.2.le)))
  have hR_eq : ∀ R ∈ Ioo (0 : ℝ) 1, (∫ r in (0 : ℝ)..R, I * F (I * (r : ℂ))) -
      (∫ r in (0 : ℝ)..R, F (r : ℂ)) = ∫ θ in (0 : ℝ)..Real.pi / 2, I * (R : ℂ) *
        Complex.exp (I * θ) * F ((R : ℂ) * Complex.exp (I * θ)) := fun R hRmem ↦ by
    have hlim_δ : Tendsto (fun δ : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi / 2, I * (δ : ℂ) *
        Complex.exp (I * θ) * F ((δ : ℂ) * Complex.exp (I * θ))) (𝓝[>] 0) (𝓝 0) := by
      have hmul := hδ.const_mul I; rw [mul_zero] at hmul
      refine hmul.congr fun δ ↦ ?_; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    exact tendsto_nhds_unique (((tendsto_left (hF_im.const_mul I) hRmem).sub
      (tendsto_left hF_re hRmem)).congr' (by
        filter_upwards [Ioo_mem_nhdsGT hRmem.1] with δ hδmem
        exact sector_annulus_radial_sub_eq_arc hU hF hδmem.2.le fun r hr θ hθ ↦
          hU_sub r ⟨hδmem.1.trans_le hr.1, hr.2.trans_lt hRmem.2⟩ θ hθ))
      (by simpa only [sub_zero] using tendsto_const_nhds.sub hlim_δ)
  have tendsto_right : ∀ {g : ℝ → ℂ}, IntervalIntegrable g volume 0 1 →
      Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, g r) (𝓝[<] 1) (𝓝 (∫ r in (0 : ℝ)..1, g r)) :=
    fun hg ↦ ((continuousOn_primitive_unit hg) 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (nhdsLT_one_mem_Icc zero_lt_one))
  exact tendsto_nhds_unique (((tendsto_right (hF_im.const_mul I)).sub
    (tendsto_right hF_re)).congr' (by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R hRmem; exact hR_eq R hRmem)) hR

end SectorFTC

end Papers.arxiv_2308_01583
