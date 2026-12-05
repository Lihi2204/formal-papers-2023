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
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Papers.arxiv_2308_01583.Defs

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import PaperLib.Analysis.SpecialFunctions.LogSine
import PaperLib.Analysis.SpecialFunctions.LogSineGenerating
import PaperLib.NumberTheory.Harmonic.EulerSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Special Polylogarithm, Hurwitz Zeta, and Angular Log-Trigonometric Evaluations

Reusable polylogarithm evaluations, Hurwitz zeta quarter-point differences, and quarter-circle
log-trigonometric integrals supporting Xiaoyu Liu and Xinhua Xiong, *Values and recurrence relations
for integrals of powers of arctan and logarithm and associated Euler-like sums*
(`1-6.05.tex`, `arXiv:2308.01583v1`; `CC0 1.0`).

## Main declarations

- `Papers.arxiv_2308_01583.im_polylog_two_one_add_I_div_two`,
  `Papers.arxiv_2308_01583.re_polylog_two_one_add_I_div_two`,
  `Papers.arxiv_2308_01583.re_tauCeti_polylog_three_neg_one`,
  `Papers.arxiv_2308_01583.re_tauCeti_polylog_three_I`,
  `Papers.arxiv_2308_01583.im_tauCeti_polylog_four_I`,
  `Papers.arxiv_2308_01583.polylog_three_one_half`,
  `Papers.arxiv_2308_01583.polylog_four_neg_one`,
  `Papers.arxiv_2308_01583.hurwitzZeta_one_fourth_sub_three_fourth_four`.
- `Papers.arxiv_2308_01583.integral_log_cos_zero_pi_div_four`,
  `Papers.arxiv_2308_01583.integral_mul_log_tan_zero_pi_div_four`,
  `Papers.arxiv_2308_01583.integral_sq_mul_log_tan_zero_pi_div_four`,
  `Papers.arxiv_2308_01583.integral_mul_log_two_mul_sin_zero_pi_div_two`.

## Source correspondence

- `1-6.05.tex` (`arXiv:2308.01583v1`), Section 2–3:
  - Polylog and Hurwitz zeta constants (lines 340–341, 376, 481–485, 1235, 1343).
  - Angular log-trig integrals (lines 248–249, 284–285, 340–341, 376, 481–485).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_01583

open Filter MeasureTheory Set
open Complex (I)
open Real (arctan)
open PaperLib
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

/-! ### Special Polylogarithm and Hurwitz Zeta Evaluations -/

section SpecialEvaluations

private lemma sqrt_two_mul_half : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
  nlinarith [Real.mul_self_sqrt zero_le_two]

private lemma complex_log_one_sub_I : Complex.log (1 - I) =
    ((Real.log 2 / 2 : ℝ) : ℂ) + ((-Real.pi / 4 : ℝ) : ℂ) * I := by
  rw [complex_log_of_re_im (θ := -Real.pi / 4) (Real.sqrt_pos.mpr zero_lt_two)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (by rw [show (-Real.pi / 4 : ℝ) = -(Real.pi / 4) by ring, Real.cos_neg, Real.cos_pi_div_four]
        simp; linarith [sqrt_two_mul_half])
    (by rw [show (-Real.pi / 4 : ℝ) = -(Real.pi / 4) by ring, Real.sin_neg, Real.sin_pi_div_four]
        simp; linarith [sqrt_two_mul_half]), Real.log_sqrt zero_le_two]

private lemma complex_log_neg_one_add_I : Complex.log (-1 + I) =
    ((Real.log 2 / 2 : ℝ) : ℂ) + ((3 * Real.pi / 4 : ℝ) : ℂ) * I := by
  rw [complex_log_of_re_im (θ := 3 * Real.pi / 4) (Real.sqrt_pos.mpr zero_lt_two)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (by rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_four]; simp; linarith [sqrt_two_mul_half])
    (by rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
          Real.sin_pi_div_four]; simp; linarith [sqrt_two_mul_half]), Real.log_sqrt zero_le_two]

private lemma complex_log_one_add_I_div_two : Complex.log ((1 + I) / 2) =
    ((-Real.log 2 / 2 : ℝ) : ℂ) + ((Real.pi / 4 : ℝ) : ℂ) * I := by
  have hval : (Real.sqrt 2)⁻¹ * (Real.sqrt 2 / 2) = 1 / 2 := by
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  rw [complex_log_of_re_im (θ := Real.pi / 4) (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (by rw [Real.cos_pi_div_four]; simp; linarith [hval])
    (by rw [Real.sin_pi_div_four]; simp; linarith [hval]), Real.log_inv, Real.log_sqrt zero_le_two]
  push_cast; ring

/-- $\mathrm{Im}\,\mathrm{Li}_2((1 + i)/2) = G - \frac{\pi}{8} \log 2$. -/
theorem im_polylog_two_one_add_I_div_two : (TauCeti.Polylog.polylog 2 ((1 + I) / 2)).im =
    catalanConstant - Real.pi / 8 * Real.log 2 := by
  have href := congrArg Complex.im (TauCeti.Polylog.polylog_two_add_polylog_two_one_sub (z := I)
    (Or.inr (by simp)) (Or.inr (by simp)))
  have hinv := congrArg Complex.im (TauCeti.Polylog.polylog_two_add_polylog_two_inv (z := 1 - I)
    (Or.inr (by simp)))
  have hpi : ((Real.pi ^ 2 / 6 : ℂ)).im = 0 := by
    rw [show (Real.pi ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_im]
  rw [Complex.add_im, Complex.sub_im, hpi, zero_sub,
    show Complex.log I = ((0 : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I by
      rw [Complex.log, Complex.norm_I, Real.log_one, Complex.arg_I],
    complex_log_one_sub_I, complex_add_mul_I_mul, complex_add_mul_I_im,
    ← DirichletBeta.catalanConstant_eq_polylog_two_I_im] at href
  rw [show (1 - I)⁻¹ = (1 + I) / 2 by
      rw [Complex.ext_iff]; simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply]; norm_num,
    Complex.add_im, Complex.sub_im, Complex.neg_im, hpi, neg_zero, zero_sub,
    show -(1 - I) = -1 + I by ring, complex_log_neg_one_add_I, sq, complex_add_mul_I_mul,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I by push_cast; ring,
    complex_add_mul_I_mul, complex_add_mul_I_im] at hinv; linarith

/-- $\mathrm{Re}\,\mathrm{Li}_2((1 + i)/2) = \frac{\pi^2}{12} - \frac{1}{8}(\log 2)^2 -
\frac{\pi^2}{32}$. -/
theorem re_polylog_two_one_add_I_div_two : (TauCeti.Polylog.polylog 2 ((1 + I) / 2)).re =
    Real.pi ^ 2 / 12 - 1 / 8 * (Real.log 2) ^ 2 - Real.pi ^ 2 / 32 := by
  let z : ℂ := (1 + I) / 2 ; have hz : z ∈ Complex.slitPlane := Or.inl (by simp [z])
  have h1z : 1 - z ∈ Complex.slitPlane := Or.inl (by simp [z]; norm_num)
  have href := congrArg Complex.re (TauCeti.Polylog.polylog_two_add_polylog_two_one_sub hz h1z)
  rw [show 1 - z = starRingEnd ℂ z by
      dsimp [z]; rw [map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]; ring,
    TauCeti.Polylog.polylog_two_conj (Or.inl h1z), Complex.add_re, Complex.conj_re, ← two_mul,
    Complex.sub_re, show (Real.pi ^ 2 / 6 : ℂ).re = Real.pi ^ 2 / 6 by
      rw [show (Real.pi ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re], Complex.log_conj z (Complex.slitPlane_arg_ne_pi hz),
    complex_log_one_add_I_div_two, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I, show ((Real.pi / 4 : ℝ) : ℂ) * -I = ((-Real.pi / 4 : ℝ) : ℂ) * I by
      push_cast; ring, complex_add_mul_I_mul, complex_add_mul_I_re] at href; linarith

private lemma hasSum_tauCeti_polylog_unit_circle (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℂ) ^ (k + 2)))
      (TauCeti.Polylog.polylog ((k + 2 : ℕ) : ℤ) z) := by
  have hbridge := MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti k hz
  rw [MultipleZeta.multiplePolylog_singleton] at hbridge
  exact hbridge ▸ ((MultipleZeta.summable_multipleHarmonicUnit_mul_pow_div_pow (k := k + 2)
    (z := z) (Or.inl ⟨by omega, hz⟩) 0).congr fun n ↦ by simp).hasSum

private lemma polylog_nat_add_two_neg_one (k : ℕ) : MultipleZeta.polylog (k + 2) (-1) =
    -(1 - 1 / (2 : ℝ) ^ (k + 1)) * (riemannZeta (((k + 2 : ℕ) : ℂ))).re := by
  have hk2 : 2 ≤ k + 2 := by omega
  have hadd := (MultipleZeta.summable_polylog_of_abs_le_one hk2 (z := -1) (by norm_num)).hasSum.add
    (Harmonic.summable_one_div_nat_add_one_pow hk2).hasSum
  have heq := hadd.unique ((hasSum_zero.congr_fun fun m : ℕ ↦ by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using show (-1 : ℝ) ^ (2 * m + 1) /
        ((2 * m + 1 : ℝ) ^ (k + 2)) + 1 / ((2 * m + 1 : ℝ) ^ (k + 2)) = 0 by
          rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring).even_add_odd ((funext fun m : ℕ ↦ by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, show 2 * (m : ℝ) + 1 + 1 = 2 * ((m : ℝ) + 1) by
          ring, mul_pow, pow_succ' 2 (k + 1)]
      field_simp [(by positivity : (2 : ℝ) ^ (k + 1) ≠ 0), (by positivity : (m : ℝ) + 1 ≠ 0)]
      norm_num : (fun m : ℕ ↦ (-1 : ℝ) ^ (2 * m + 1 + 1) / (((2 * m + 1 : ℕ) + 1 : ℝ) ^ (k + 2)) +
        1 / (((2 * m + 1 : ℕ) + 1 : ℝ) ^ (k + 2))) =
        fun m : ℕ ↦ (1 / (2 : ℝ) ^ (k + 1)) * (1 / ((m + 1 : ℝ) ^ (k + 2)))) ▸
      (Harmonic.hasSum_one_div_nat_add_one_pow hk2).mul_left _))
  rw [← MultipleZeta.polylog_def, Harmonic.tsum_one_div_nat_add_one_pow hk2] at heq; linarith

/-- $\mathrm{Re}\,\mathrm{Li}_3(-1) = -\frac{3}{4}\,\mathrm{Re}\,\zeta(3)$. -/
theorem re_tauCeti_polylog_three_neg_one :
    (TauCeti.Polylog.polylog 3 (-1 : ℂ)).re = -3 / 4 * (riemannZeta 3).re := by
  have hreal : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ 3))
      (TauCeti.Polylog.polylog 3 (-1 : ℂ)).re := (Complex.hasSum_re
    (hasSum_tauCeti_polylog_unit_circle 1 (z := (-1 : ℂ)) (by simp))).congr_fun fun n : ℕ ↦ by
      rw [show (-1 : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ (1 + 2)) =
        (((-1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ 3) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [← hreal.tsum_eq, ← MultipleZeta.polylog_def]
  have hval := polylog_nat_add_two_neg_one 1; norm_num at hval; linarith

/-- $\mathrm{Re}\,\mathrm{Li}_3(i) = -\frac{3}{32}\,\mathrm{Re}\,\zeta(3)$. -/
theorem re_tauCeti_polylog_three_I :
    (TauCeti.Polylog.polylog 3 I).re = -3 / 32 * (riemannZeta 3).re := by
  have heq := (Complex.hasSum_re (hasSum_tauCeti_polylog_unit_circle 1 (z := I) (by simp))).unique
    ((hasSum_zero.congr_fun fun k : ℕ ↦ by
      rw [pow_succ, pow_mul, Complex.I_sq, show (((-1 : ℂ) ^ k * I) / (((2 * k : ℕ) : ℂ) + 1) ^
        (1 + 2)) = ((((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 3 : ℝ) : ℂ)) * I by push_cast; ring,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero]).even_add_odd ((funext fun k : ℕ ↦ by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, Complex.I_sq, show (-1 : ℂ) ^
          (k + 1) / (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (1 + 2) = (((-1 : ℝ) ^ (k + 1) /
          (8 * ((k : ℝ) + 1) ^ 3) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
        field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)] :
        (fun k : ℕ ↦ (I ^ ((2 * k + 1) + 1) / (((2 * k + 1 : ℕ) + 1 : ℂ) ^ 3)).re) =
          fun k : ℕ ↦ (1 / 8 : ℝ) * ((-1 : ℝ) ^ (k + 1) / ((k + 1 : ℝ) ^ 3))) ▸
        (MultipleZeta.hasSum_polylog_of_abs_le_one (k := 3) (by decide)
          (by norm_num)).mul_left (1 / 8 : ℝ)))
  have hval := polylog_nat_add_two_neg_one 1; norm_num at hval; linarith

/-- $\mathrm{Im}\,\mathrm{Li}_4(i) = \mathrm{Re}\,\beta(4)$. -/
theorem im_tauCeti_polylog_four_I :
    (TauCeti.Polylog.polylog 4 I).im = (dirichletBeta 4).re := by
  simpa using (Complex.hasSum_im (hasSum_tauCeti_polylog_unit_circle 2 (z := I) (by simp))).unique
    (((DirichletBeta.hasSum_dirichletBeta_real (by norm_num : (1 : ℝ) < 4)).congr_fun fun k : ℕ ↦
      by
      rw [pow_succ, pow_mul, Complex.I_sq, show ((-1 : ℂ) ^ k * I) / (((2 * k : ℕ) : ℂ) + 1) ^
        (2 + 2) = ((((-1 : ℝ) ^ k / (2 * k + 1 : ℝ) ^ 4 : ℝ) : ℂ)) * I by push_cast; ring,
        Complex.mul_I_im, Complex.ofReal_re, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]).even_add_odd (hasSum_zero.congr_fun fun k : ℕ ↦ by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, Complex.I_sq, show (-1 : ℂ) ^
        (k + 1) / (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (2 + 2) = (((-1 : ℝ) ^ (k + 1) /
        (2 * (k : ℝ) + 2) ^ 4 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]))

private lemma hasDerivAt_real_polylog {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : |x| < 1) (hx0 : x ≠ 0) :
    HasDerivAt (MultipleZeta.polylog (k + 1)) (MultipleZeta.polylog k x / x) x :=
  ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (MultipleZeta.hasDerivAt_multiplePolylog_ofReal_cons_replicate_one hk 0 hx hx0)
    ).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      rw [List.replicate_zero, MultipleZeta.multiplePolylog_singleton_ofReal, Complex.ofReal_re])
    ).congr_deriv (by simp only [List.replicate_zero, MultipleZeta.multiplePolylog_singleton_ofReal,
      ← Complex.ofReal_div, Complex.reCLM_apply, Complex.ofReal_re])

private lemma one_sub_inv_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (1 / 2 : ℝ) 1) :
    1 - t⁻¹ ≠ 0 ∧ |1 - t⁻¹| < 1 := by
  have h1 : 1 < t⁻¹ := (one_lt_inv₀ (by linarith [ht.1])).mpr ht.2
  have h2 : t⁻¹ < 2 := (inv_lt_iff_one_lt_mul₀ (by linarith [ht.1])).mpr (by linarith [ht.1])
  exact ⟨fun h ↦ by have : t = 1 := inv_eq_one.mp (sub_eq_zero.mp h).symm; linarith [ht.2],
    abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private lemma landens_polylog_two {x : ℝ} (hx : x ∈ Ioo (1 / 2 : ℝ) 1) :
    MultipleZeta.polylog 2 (1 - x⁻¹) + MultipleZeta.polylog 2 (1 - x) +
      1 / 2 * (Real.log x) ^ 2 = 0 := by
  let L : ℝ → ℝ := fun t ↦ MultipleZeta.polylog 2 (1 - t⁻¹) +
    MultipleZeta.polylog 2 (1 - t) + 1 / 2 * (Real.log t) ^ 2
  have hL_deriv : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, HasDerivAt L 0 t := fun t ht ↦ by
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1t0 : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 := (MultipleZeta.hasDerivAt_polylog_two (one_sub_inv_mem_Ioo ht).1
      (one_sub_inv_mem_Ioo ht).2).comp t ((hasDerivAt_inv ht0).const_sub 1)
    have hd2 := (MultipleZeta.hasDerivAt_polylog_two h1t0 (abs_lt.mpr
      ⟨by linarith [ht.2], by linarith [ht.1]⟩)).comp t ((hasDerivAt_id t).const_sub 1)
    refine ((hd1.add hd2).add (((Real.hasDerivAt_log ht0).pow 2).const_mul (1 / 2))).congr_deriv ?_
    rw [show 1 - (1 - t⁻¹) = t⁻¹ by ring, show 1 - (1 - t) = t by ring, Real.log_inv,
      show 1 - t⁻¹ = -(1 - t) / t by field_simp [ht0]; ring]; field_simp [ht0, h1t0]; ring
  have h0 : Tendsto (MultipleZeta.polylog 2) (𝓝 0) (𝓝 0) := by
    have hc := (MultipleZeta.continuousOn_polylog_of_two_le le_rfl).continuousAt
      (x := (0 : ℝ)) (Icc_mem_nhds (by norm_num) (by norm_num))
    simpa only [ContinuousAt, MultipleZeta.polylog_two_zero] using hc
  have h1 := h0.comp (((show ContinuousAt (fun t : ℝ ↦ 1 - t⁻¹) 1 by fun_prop (disch := norm_num)
    ).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)).trans_eq (by simp))
  have h2 := h0.comp (((show ContinuousAt (fun t : ℝ ↦ 1 - t) 1 by fun_prop).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)).trans_eq (by simp))
  have h3 : Tendsto (fun t : ℝ ↦ 1 / 2 * (Real.log t) ^ 2) (𝓝[<] 1) (𝓝 0) := ((show ContinuousAt
    (fun t : ℝ ↦ 1 / 2 * (Real.log t) ^ 2) 1 by fun_prop (disch := norm_num)).tendsto.mono_left
    nhdsWithin_le_nhds).trans_eq (by simp)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    exact (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (fun u hu ↦
      (hL_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hL_deriv u hu).deriv) ht hx).symm)) (by simpa [L] using (h1.add h2).add h3)

/-- $\mathrm{Li}_3(1/2) = \frac{7}{8}\,\mathrm{Re}\,\zeta(3) - \frac{\pi^2}{12}\log 2 +
\frac{1}{6}(\log 2)^3$. -/
theorem polylog_three_one_half : MultipleZeta.polylog 3 (1 / 2) =
    7 / 8 * (riemannZeta 3).re - Real.pi ^ 2 / 12 * Real.log 2 + 1 / 6 * (Real.log 2) ^ 3 := by
  let K : ℝ → ℝ := fun x ↦
    MultipleZeta.polylog 3 x + MultipleZeta.polylog 3 (1 - x) + MultipleZeta.polylog 3 (1 - x⁻¹)
  let F : ℝ → ℝ := fun x ↦ Real.pi ^ 2 / 6 * Real.log x -
    1 / 2 * (Real.log x) ^ 2 * Real.log (1 - x) + 1 / 6 * (Real.log x) ^ 3
  let H : ℝ → ℝ := fun x ↦ K x - F x
  have hH_deriv : ∀ x ∈ Ioo (1 / 2 : ℝ) 1, HasDerivAt H 0 x := fun x hx ↦ by
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h1x0 : 1 - x ≠ 0 := by linarith [hx.2]
    have hk1 := hasDerivAt_real_polylog (k := 2) (by decide)
      (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩) hx0
    have hk2 := (hasDerivAt_real_polylog (k := 2) (by decide)
      (abs_lt.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩) h1x0).comp x
      ((hasDerivAt_id x).const_sub 1)
    have hk3 := (hasDerivAt_real_polylog (k := 2) (by decide) (one_sub_inv_mem_Ioo hx).2
      (one_sub_inv_mem_Ioo hx).1).comp x ((hasDerivAt_inv hx0).const_sub 1)
    have hlogx := Real.hasDerivAt_log hx0
    have hf2 : HasDerivAt (fun t : ℝ ↦ 1 / 2 * (Real.log t) ^ 2 * Real.log (1 - t))
        (Real.log x * x⁻¹ * Real.log (1 - x) + 1 / 2 * (Real.log x) ^ 2 * (-1 / (1 - x))) x := by
      refine (((hlogx.pow 2).const_mul (1 / 2)).mul (((hasDerivAt_id x).const_sub 1).log
        h1x0)).congr_deriv ?_; dsimp only [Pi.pow_apply, id_eq]; ring
    have hf3 : HasDerivAt (fun t : ℝ ↦ 1 / 6 * (Real.log t) ^ 3)
        (1 / 2 * (Real.log x) ^ 2 * x⁻¹) x :=
      ((hlogx.pow 3).const_mul (1 / 6)).congr_deriv (by ring)
    refine (((hk1.add hk2).add hk3).sub (((hlogx.const_mul (Real.pi ^ 2 / 6)).sub hf2).add
      hf3)).congr_deriv ?_
    have hlan : MultipleZeta.polylog 2 (1 - x⁻¹) =
        -MultipleZeta.polylog 2 (1 - x) - 1 / 2 * (Real.log x) ^ 2 := by
      linarith [landens_polylog_two hx]
    have href : MultipleZeta.polylog 2 x =
        Real.pi ^ 2 / 6 - Real.log x * Real.log (1 - x) - MultipleZeta.polylog 2 (1 - x) := by
      linarith [MultipleZeta.polylog_two_add_polylog_two_one_sub (by linarith [hx.1]) hx.2]
    rw [hlan, href, show 1 - x⁻¹ = -(1 - x) / x by field_simp [hx0]; ring]
    field_simp [hx0, h1x0]; ring
  have hK_cont : ContinuousOn K (Icc (1 / 2 : ℝ) 1) := by
    have hc3 := MultipleZeta.continuousOn_polylog_of_two_le (k := 3) (by decide)
    refine ((hc3.mono fun x (hx : x ∈ Icc (1 / 2 : ℝ) 1) ↦ ⟨by linarith [hx.1], hx.2⟩).add
      (hc3.comp (by fun_prop : Continuous fun x : ℝ ↦ 1 - x).continuousOn
        fun x (hx : x ∈ Icc (1 / 2 : ℝ) 1) ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)).add
      (hc3.comp (continuousOn_const.sub (continuousOn_inv₀.mono fun x hx ↦
        (by linarith [hx.1] : (0 : ℝ) < x).ne')) fun x (hx : x ∈ Icc (1 / 2 : ℝ) 1) ↦ ?_)
    have h1 : 1 ≤ x⁻¹ := (one_le_inv₀ (by linarith [hx.1])).mpr hx.2
    have h2 : x⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ (by linarith [hx.1])).mpr (by linarith [hx.1])
    exact ⟨by linarith, by linarith⟩
  have hK_one : K 1 = (riemannZeta 3).re := by
    dsimp only [K]; rw [sub_self, inv_one, sub_self, MultipleZeta.polylog_zero_right, add_zero,
      add_zero, MultipleZeta.polylog_def]
    simpa only [one_pow, show ((3 : ℕ) : ℂ) = (3 : ℂ) by norm_num] using
      Harmonic.tsum_one_div_nat_add_one_pow (n := 3) (by decide)
  have hlim_F_one : Tendsto F (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.pi ^ 2 / 6 * Real.log x + 1 / 6 * (Real.log x) ^ 3)
        (𝓝[<] 1) (𝓝 0) := ((show ContinuousAt (fun x : ℝ ↦
        Real.pi ^ 2 / 6 * Real.log x + 1 / 6 * (Real.log x) ^ 3) 1 by
      fun_prop (disch := norm_num)).tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by simp)
    have hlog0 : Tendsto (fun t : ℝ ↦ Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := ((show ContinuousAt
      (fun t : ℝ ↦ Real.log (1 - t)) 0 by fun_prop (disch := norm_num)).tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq (by simp)
    have h2 : Tendsto (fun x : ℝ ↦ 1 / 2 * (Real.log x) ^ 2 * Real.log (1 - x)) (𝓝[<] 1) (𝓝 0) :=
      ((by simpa using (((tendsto_const_nhds.mul hlog0).mul
          tendsto_log_one_sub_div_nhdsGT_zero).mul tendsto_mul_log_nhdsGT_zero) :
        Tendsto (fun t : ℝ ↦ 1 / 2 * Real.log (1 - t) * (Real.log (1 - t) / t) * (t * Real.log t))
          (𝓝[>] 0) (𝓝 0)).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((show ContinuousAt (fun x : ℝ ↦ 1 - x) 1 by fun_prop).tendsto.mono_left
          nhdsWithin_le_nhds).trans_eq (by simp))
        (by filter_upwards [self_mem_nhdsWithin] with x hx; exact sub_pos.mpr hx))).congr' (by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
      dsimp only [Function.comp_apply]; rw [sub_sub_cancel]; field_simp [sub_ne_zero.mpr hx.2.ne'])
    simpa only [sub_zero] using (h1.sub h2).congr fun x ↦ by dsimp only [F]; ring
  have hH_val : ∀ x ∈ Ioo (1 / 2 : ℝ) 1, H x = (riemannZeta 3).re := fun x hx ↦ by
    have hlim_K := hK_one ▸ (hK_cont 1 ⟨by norm_num, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (nhdsLT_one_mem_Icc (by norm_num : (1 / 2 : ℝ) < 1)))
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
      exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun u hu ↦ (hH_deriv u hu).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ (hH_deriv u hu).deriv) hx ht)) (by simpa [H] using hlim_K.sub hlim_F_one)
  have hEq := tendsto_nhds_unique (((hK_cont (1 / 2) ⟨le_rfl, by norm_num⟩).tendsto.mono_left
    (nhdsWithin_le_iff.mpr (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
      exact ⟨hx.1.le, hx.2.le⟩))).sub ((show ContinuousAt F (1 / 2) by
    dsimp only [F]; fun_prop (disch := norm_num)).tendsto.mono_left nhdsWithin_le_nhds))
    (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
      exact (hH_val x hx).symm))
  have hK_half : K (1 / 2) = 2 * MultipleZeta.polylog 3 (1 / 2) - 3 / 4 * (riemannZeta 3).re := by
    dsimp only [K]; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (1 : ℝ) - (1 / 2 : ℝ)⁻¹ = -1 by norm_num]
    have hm1 := polylog_nat_add_two_neg_one 1; norm_num at hm1; linarith
  have hF_half : F (1 / 2) = -Real.pi ^ 2 / 6 * Real.log 2 + 1 / 3 * (Real.log 2) ^ 3 := by
    dsimp only [F]; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]; ring
  rw [hK_half, hF_half] at hEq; linarith

/-- $\mathrm{Li}_4(-1) = -\frac{7}{8}\,\mathrm{Re}\,\zeta(4)$. -/
theorem polylog_four_neg_one : MultipleZeta.polylog 4 (-1) = -7 / 8 * (riemannZeta 4).re := by
  have h := polylog_nat_add_two_neg_one 2; norm_num at h; linarith

/-- $\mathrm{Re}\,\zeta(4, 1/4) - \mathrm{Re}\,\zeta(4, 3/4) = 256\,\mathrm{Re}\,\beta(4)$. -/
theorem hurwitzZeta_one_fourth_sub_three_fourth_four :
    (HurwitzZeta.hurwitzZeta (1 / 4 : ℝ) 4).re - (HurwitzZeta.hurwitzZeta (3 / 4 : ℝ) 4).re =
      256 * (dirichletBeta 4).re := by
  have h1 := Complex.hasSum_re (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := (1 / 4 : ℝ))
    (by constructor <;> norm_num) (s := 4) (by norm_num))
  have h3 := Complex.hasSum_re (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := (3 / 4 : ℝ))
    (by constructor <;> norm_num) (s := 4) (by norm_num))
  have hterm : ∀ (c : ℝ) (n : ℕ), (1 / ((n : ℂ) + (c : ℂ)) ^ (4 : ℂ)).re = 1 / ((n : ℝ) + c) ^ 4 :=
    fun c n ↦ by
      have hc4 : ((n : ℂ) + (c : ℂ)) ^ (4 : ℂ) = (((n : ℝ) + c) ^ 4 : ℝ) := by
        rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
      rw [hc4, show (1 : ℂ) = ((1 : ℝ) : ℂ) by rfl, ← Complex.ofReal_div, Complex.ofReal_re]
  have hsub : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1 / 4) ^ 4 - 1 / ((k : ℝ) + 3 / 4) ^ 4)
      ((HurwitzZeta.hurwitzZeta (1 / 4 : ℝ) 4).re - (HurwitzZeta.hurwitzZeta (3 / 4 : ℝ) 4).re) :=
    (h1.sub h3).congr_fun fun k ↦ by rw [hterm (1 / 4) k, hterm (3 / 4) k]
  let f : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n / (2 * n + 1 : ℝ) ^ (4 : ℝ)
  have hbeta : HasSum f (dirichletBeta 4).re := by
    have hb := DirichletBeta.hasSum_dirichletBeta_real (by norm_num : (1 : ℝ) < 4)
    norm_num at hb
    simpa [f] using hb
  have he : Summable fun k : ℕ ↦ f (2 * k) :=
    hbeta.summable.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho : Summable fun k : ℕ ↦ f (2 * k + 1) :=
    hbeta.summable.comp_injective fun (j₁ j₂ : ℕ) h ↦ by omega
  have hpair_base : HasSum (fun k : ℕ ↦ f (2 * k) + f (2 * k + 1)) (dirichletBeta 4).re := by
    have hs := he.hasSum.even_add_odd ho.hasSum
    have hsum : (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) = (dirichletBeta 4).re := by
      rw [← hs.tsum_eq, hbeta.tsum_eq]
    rw [← hsum]; exact he.hasSum.add ho.hasSum
  refine hsub.unique ((hpair_base.mul_left 256).congr_fun fun k ↦ ?_)
  dsimp only [f]; have hp4 : ∀ x : ℝ, x ^ (4 : ℝ) = x ^ (4 : ℕ) := fun x ↦ by norm_cast
  rw [hp4, hp4, show 2 * ((2 * k : ℕ) : ℝ) + 1 = 4 * (k : ℝ) + 1 by push_cast; ring,
    show 2 * ((2 * k + 1 : ℕ) : ℝ) + 1 = 4 * (k : ℝ) + 3 by push_cast; ring, pow_mul (-1 : ℝ) 2 k,
    neg_one_sq, one_pow, pow_succ (-1 : ℝ) (2 * k), pow_mul, neg_one_sq, one_pow, one_mul,
    show (k : ℝ) + (1 / 4 : ℝ) = (4 * (k : ℝ) + 1) / 4 by ring, show (k : ℝ) + (3 / 4 : ℝ) =
      (4 * (k : ℝ) + 3) / 4 by ring, div_pow, div_pow, one_div_div, one_div_div]; norm_num; ring

end SpecialEvaluations

/-! ### Quarter-Circle Angular Log-Trigonometric Integrals -/

section LogTrigIntegrals

private lemma norm_one_sub_exp_I_mul_eq_two_mul_sin {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi)) :
    ‖1 - Complex.exp (I * t)‖ = 2 * Real.sin (t / 2) := by
  have hsin : 0 ≤ Real.sin (t / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hsq : ‖1 - Complex.exp (I * t)‖ ^ 2 = (2 * Real.sin (t / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, mul_comm I (t : ℂ), Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      zero_sub, show Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 by
        have h := Real.cos_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at h
        linarith [Real.sin_sq_add_cos_sq (t / 2)],
      show Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) by
        simpa only [show 2 * (t / 2) = t by ring] using Real.sin_two_mul (t / 2)]
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  nlinarith [norm_nonneg (1 - Complex.exp (I * t))]

private lemma intervalIntegrable_log_two_mul_sin (m k : ℕ) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ Real.pi) (hb0 : 0 ≤ b) (hb1 : b ≤ Real.pi) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ k * (Real.log (2 * Real.sin u)) ^ m) volume a b := by
  have hint_abs : IntervalIntegrable (fun u : ℝ ↦ u ^ k * (Real.log |2 * Real.sin u|) ^ m)
      volume a b := by
    convert ((Real.intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow m k (2 * a) (2 * b)
      ).comp_mul_left (c := (2 : ℝ))).const_mul ((2 : ℝ) ^ k)⁻¹ using 1
    · ext u; rw [mul_div_cancel_left₀ _ two_ne_zero, mul_pow]
      field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
    · rw [mul_div_cancel_left₀ _ two_ne_zero]
    · rw [mul_div_cancel_left₀ _ two_ne_zero]
  refine hint_abs.congr_ae (ae_restrict_iff' measurableSet_uIoc |>.mpr <| Eventually.of_forall
    fun u hu ↦ ?_)
  dsimp only; have hm := uIcc_subset_Icc ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ (uIoc_subset_uIcc hu)
  rw [abs_of_nonneg (mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi hm.1 hm.2))]

private lemma continuousOn_multiplePolylog_exp_I (k : ℕ) (hk : 2 ≤ k) (c d a b : ℝ) :
    ContinuousOn (fun t : ℝ ↦ multiplePolylog [k] (Complex.exp (I * (c * t + d)))) (Icc a b) :=
  (MultipleZeta.continuousOn_multiplePolylog_cons_replicate_one hk 0).comp
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (I * (c * t + d))).continuousOn fun t _ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, show I * ((c : ℂ) * (t : ℂ) + (d : ℂ)) =
        (((c * t + d : ℝ) : ℂ) * I) by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma hasDerivAt_polylog_two_exp_I_mul_im_linear (c d : ℝ) {t : ℝ}
    (ht : c * t + d ∈ Ioo (0 : ℝ) (2 * Real.pi)) : HasDerivAt
      (fun s : ℝ ↦ (multiplePolylog [2] (Complex.exp (I * (c * s + d)))).im)
      (-c * Real.log (2 * Real.sin ((c * t + d) / 2))) t := by
  have him : HasDerivAt (fun s : ℝ ↦ (multiplePolylog [2] (Complex.exp (I * s))).im)
      (-Real.log (2 * Real.sin ((c * t + d) / 2))) (c * t + d) := by
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (c * t + d)
      (MultipleZeta.hasDerivAt_multiplePolylog_two_exp_I_mul 0 ht)).congr_deriv ?_
    simp only [Complex.imCLM_apply, Nat.zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [Complex.I_mul_im, Complex.neg_re, Complex.log_re,
      norm_one_sub_exp_I_mul_eq_two_mul_sin ⟨ht.1.le, ht.2.le⟩]
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s + d) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).add_const d
  refine (him.comp t hlin).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    dsimp only [Function.comp_apply]; rw [Complex.ofReal_add, Complex.ofReal_mul])
    |>.congr_deriv (by ring)

private lemma hasDerivAt_polylog_succ_exp_I_mul_linear {k : ℕ} (hk : 2 ≤ k) (c d t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ multiplePolylog [k + 1] (Complex.exp (I * (c * s + d))))
      (c * I * multiplePolylog [k] (Complex.exp (I * (c * t + d)))) t := by
  have hd := MultipleZeta.hasDerivAt_multiplePolylog_exp_I_mul hk 0 (c * t + d)
  rw [List.replicate_zero] at hd; have hlin : HasDerivAt (fun s : ℝ ↦ c * s + d) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).add_const d
  refine (hd.scomp t hlin).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    dsimp only [Function.comp_apply]; rw [Complex.ofReal_add, Complex.ofReal_mul])
    |>.congr_deriv (by rw [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]; ring)

/-- $\int_0^{\pi / 4} \log(\cos \theta)\,d\theta = \frac{G}{2} - \frac{\pi}{4} \log 2$. -/
theorem integral_log_cos_zero_pi_div_four :
    ∫ θ in (0 : ℝ)..Real.pi / 4, Real.log (Real.cos θ) =
      catalanConstant / 2 - Real.pi / 4 * Real.log 2 := by
  have hint_half : IntervalIntegrable (fun t : ℝ ↦ Real.log (2 * Real.sin (t / 2)))
      volume 0 Real.pi := by
    simpa [div_eq_mul_inv, mul_inv_cancel₀ (two_ne_zero' ℝ)] using
      ((intervalIntegrable_log_two_mul_sin 1 0 le_rfl (by linarith [Real.pi_pos]) (by positivity)
        (by linarith [Real.pi_pos]) : IntervalIntegrable _ volume 0 (Real.pi / 2)
        ).comp_mul_right (c := (2 : ℝ)⁻¹))
  have h0_pi2 : IntervalIntegrable (fun t : ℝ ↦ Real.log (2 * Real.sin (t / 2)))
      volume 0 (Real.pi / 2) := hint_half.mono_set (by
    rw [uIcc_of_le (by positivity), uIcc_of_le Real.pi_pos.le]
    exact Icc_subset_Icc_right (by linarith [Real.pi_pos]))
  have hpi2_pi_int : IntervalIntegrable (fun t : ℝ ↦ Real.log (2 * Real.sin (t / 2)))
      volume (Real.pi / 2) Real.pi := hint_half.mono_set (by
    rw [uIcc_of_le (by linarith [Real.pi_pos]), uIcc_of_le Real.pi_pos.le]
    exact Icc_subset_Icc (by positivity) le_rfl)
  have hF_cont : ContinuousOn (fun t : ℝ ↦ (multiplePolylog [2] (Complex.exp (I * t))).im)
      (Icc 0 (Real.pi / 2)) := Complex.continuous_im.continuousOn.comp
    (by simpa using continuousOn_multiplePolylog_exp_I 2 le_rfl 1 0 0 (Real.pi / 2))
    fun _ _ ↦ mem_univ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by positivity : (0 : ℝ) ≤ Real.pi / 2) hF_cont (fun (t : ℝ) (ht : t ∈ Ioo 0 (Real.pi / 2)) ↦ by
      have hd := hasDerivAt_polylog_two_exp_I_mul_im_linear 1 0 (t := t)
        ⟨by linarith [ht.1], by linarith [ht.2, Real.pi_pos]⟩; simpa using hd) h0_pi2.neg
  have hpi2_val : (multiplePolylog [2] (Complex.exp (I * ((Real.pi / 2 : ℝ) : ℂ)))).im =
      catalanConstant := by
    rw [complex_exp_I_mul_pi_div_two, MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 0
      (by simp), show ((0 + 2 : ℕ) : ℤ) = 2 by rfl,
      DirichletBeta.catalanConstant_eq_polylog_two_I_im]
  simp_rw [Pi.neg_apply, intervalIntegral.integral_neg] at hftc
  rw [hpi2_val, show Complex.exp (I * (0 : ℝ)) = 1 by simp, MultipleZeta.multiplePolylog_one,
    Complex.ofReal_im, sub_zero] at hftc
  have hpi_zero : ∫ t in (0 : ℝ)..Real.pi, Real.log (2 * Real.sin (t / 2)) = 0 := by
    have hls := Real.logSine_two_pi
    rw [Real.logSine_eq_of_mem_Icc 2 0 ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩] at hls
    simpa only [pow_zero, one_mul, show 2 - 1 - 0 = 1 by rfl, pow_one, neg_eq_zero] using hls
  have hpi2_pi : ∫ t in (Real.pi / 2)..Real.pi, Real.log (2 * Real.sin (t / 2)) =
      catalanConstant := by
    linarith [hftc, hpi_zero, intervalIntegral.integral_add_adjacent_intervals h0_pi2 hpi2_pi_int]
  have hint_sub : IntervalIntegrable (fun θ : ℝ ↦ Real.log (2 * Real.sin ((Real.pi - 2 * θ) / 2)))
      volume 0 (Real.pi / 4) := by
    have h1 := hpi2_pi_int.comp_sub_left Real.pi
    rw [sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h1
    have h1' : IntervalIntegrable (fun x ↦ Real.log (2 * Real.sin ((Real.pi - x) / 2)))
        volume (2 * 0) (2 * (Real.pi / 4)) := by convert h1.symm using 1 <;> norm_num; ring
    simpa [mul_zero, mul_div_cancel_left₀ _ two_ne_zero] using h1'.comp_mul_left (c := (2 : ℝ))
  rw [show ∫ θ in (0 : ℝ)..Real.pi / 4, Real.log (Real.cos θ) = ∫ θ in (0 : ℝ)..Real.pi / 4,
      (Real.log (2 * Real.sin ((Real.pi - 2 * θ) / 2)) - Real.log 2) from
      intervalIntegral.integral_congr fun θ hθ ↦ by
        rw [uIcc_of_le (by positivity)] at hθ
        have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
          ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
        rw [show (Real.pi - 2 * θ) / 2 = Real.pi / 2 - θ by ring, Real.sin_pi_div_two_sub,
          Real.log_mul two_ne_zero hcos.ne']; ring,
    intervalIntegral.integral_sub hint_sub intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hcomp := intervalIntegral.integral_comp_sub_mul
    (fun u : ℝ ↦ Real.log (2 * Real.sin (u / 2))) two_ne_zero Real.pi (a := 0) (b := Real.pi / 4)
  simp only [mul_zero, sub_zero, show Real.pi - 2 * (Real.pi / 4) = Real.pi / 2 by ring,
    smul_eq_mul] at hcomp; rw [hcomp, hpi2_pi]; ring

private noncomputable def tanPolylog (k : ℕ) (θ : ℝ) : ℂ :=
  multiplePolylog [k] (Complex.exp (I * (2 * θ))) -
    multiplePolylog [k] (Complex.exp (I * (2 * θ + Real.pi)))

private lemma continuousOn_tanPolylog {k : ℕ} (hk : 2 ≤ k) :
    ContinuousOn (tanPolylog k) (Icc 0 (Real.pi / 4)) :=
  (continuousOn_multiplePolylog_exp_I k hk 2 0 0 (Real.pi / 4) |>.congr fun _ _ ↦ by simp).sub
    (continuousOn_multiplePolylog_exp_I k hk 2 Real.pi 0 (Real.pi / 4))

private lemma hasDerivAt_tanPolylog_two_im {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 4)) :
    HasDerivAt (fun t : ℝ ↦ (tanPolylog 2 t).im) (-2 * Real.log (Real.tan θ)) θ := by
  have hd1 := hasDerivAt_polylog_two_exp_I_mul_im_linear 2 0 (t := θ)
    ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
  have hd2 := hasDerivAt_polylog_two_exp_I_mul_im_linear 2 Real.pi (t := θ)
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  refine ((hd1.sub hd2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    dsimp only [tanPolylog, Pi.sub_apply]
    rw [Complex.sub_im, Complex.ofReal_zero, add_zero, Complex.ofReal_ofNat])).congr_deriv ?_
  rw [add_zero, show (2 * θ + Real.pi) / 2 = θ + Real.pi / 2 by ring, Real.sin_add_pi_div_two,
    show 2 * θ / 2 = θ by ring, Real.tan_eq_sin_div_cos, Real.log_div hsin.ne' hcos.ne',
    Real.log_mul two_ne_zero hcos.ne', Real.log_mul two_ne_zero hsin.ne']; ring

private lemma hasDerivAt_tanPolylog_succ {k : ℕ} (hk : 2 ≤ k) (θ : ℝ) :
    HasDerivAt (tanPolylog (k + 1)) (2 * I * tanPolylog k θ) θ := by
  refine (((hasDerivAt_polylog_succ_exp_I_mul_linear hk 2 0 θ).sub
    (hasDerivAt_polylog_succ_exp_I_mul_linear hk 2 Real.pi θ)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by
      dsimp only [tanPolylog, Pi.sub_apply]
      rw [Complex.ofReal_zero, add_zero, Complex.ofReal_ofNat])).congr_deriv ?_
  dsimp only [tanPolylog]; rw [Complex.ofReal_zero, add_zero]; push_cast; ring

private lemma hasDerivAt_tanPolylog_three_re (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (tanPolylog 3 t).re) (-2 * (tanPolylog 2 θ).im) θ :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_tanPolylog_succ le_rfl θ)).congr_deriv
    (by simp [Complex.reCLM_apply, Complex.mul_re])

private lemma tanPolylog_zero (k : ℕ) :
    tanPolylog k 0 = multiplePolylog [k] 1 - multiplePolylog [k] (-1) := by
  dsimp only [tanPolylog]; rw [Complex.ofReal_zero, mul_zero, mul_zero, Complex.exp_zero, zero_add,
    mul_comm I, Complex.exp_pi_mul_I]

private lemma tanPolylog_pi_div_four (k : ℕ) :
    tanPolylog k (Real.pi / 4) = multiplePolylog [k] I - starRingEnd ℂ (multiplePolylog [k] I) := by
  dsimp only [tanPolylog]; have h1 : Complex.exp (I * (2 * ((Real.pi / 4 : ℝ) : ℂ))) = I := by
    rw [show 2 * ((Real.pi / 4 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
      complex_exp_I_mul_pi_div_two]
  have h2 : Complex.exp (I * (2 * ((Real.pi / 4 : ℝ) : ℂ) + (Real.pi : ℂ))) = starRingEnd ℂ I := by
    rw [show 2 * ((Real.pi / 4 : ℝ) : ℂ) + (Real.pi : ℂ) = ((Real.pi / 2 + Real.pi : ℝ) : ℂ) by
        push_cast; ring, mul_comm I, Complex.exp_ofReal_mul_I, Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  push_cast at h1 h2 ⊢; rw [h1, h2, MultipleZeta.multiplePolylog_conj]

private lemma intervalIntegrable_pow_mul_log_tan (m : ℕ) :
    IntervalIntegrable (fun θ : ℝ ↦ θ ^ m * Real.log (Real.tan θ)) volume 0 (Real.pi / 4) := by
  have hsin := intervalIntegrable_log_two_mul_sin 1 m le_rfl (by linarith [Real.pi_pos])
    (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 4)
  have hcos : IntervalIntegrable (fun θ : ℝ ↦ θ ^ m * Real.log (2 * Real.cos θ))
      volume 0 (Real.pi / 4) := ContinuousOn.intervalIntegrable_of_Icc (by positivity)
    ((continuous_pow m).continuousOn.mul (ContinuousOn.log (by fun_prop) fun θ hθ ↦ by
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩; positivity))
  refine (hsin.sub hcos).congr_ae (ae_restrict_iff' measurableSet_uIoc |>.mpr <|
    Eventually.of_forall fun θ hθ ↦ ?_); rw [uIoc_of_le (by positivity)] at hθ
  dsimp only [Pi.sub_apply]; simp only [pow_one]
  have hsin_p : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos_p : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  rw [Real.log_mul two_ne_zero hsin_p.ne', Real.log_mul two_ne_zero hcos_p.ne',
    Real.tan_eq_sin_div_cos, Real.log_div hsin_p.ne' hcos_p.ne']; ring

/-- $\int_0^{\pi / 4} \theta \log(\tan \theta)\,d\theta =
\frac{-4 G \pi + 7\,\mathrm{Re}\,\zeta(3)}{16}$. -/
theorem integral_mul_log_tan_zero_pi_div_four :
    ∫ θ in (0 : ℝ)..Real.pi / 4, θ * Real.log (Real.tan θ) =
      (-4 * catalanConstant * Real.pi + 7 * (riemannZeta 3).re) / 16 := by
  let F : ℝ → ℝ := fun θ ↦ θ * (tanPolylog 2 θ).im + 1 / 2 * (tanPolylog 3 θ).re
  have hF_cont : ContinuousOn F (Icc 0 (Real.pi / 4)) :=
    (continuousOn_id.mul (Complex.continuous_im.continuousOn.comp
      (continuousOn_tanPolylog le_rfl) fun _ _ ↦ mem_univ _)).add (continuousOn_const.mul
      (Complex.continuous_re.continuousOn.comp (continuousOn_tanPolylog (by decide))
        fun _ _ ↦ mem_univ _))
  have hF_deriv : ∀ θ ∈ Ioo 0 (Real.pi / 4), HasDerivAt F (-2 * (θ * Real.log (Real.tan θ))) θ :=
    fun θ hθ ↦ (((hasDerivAt_id θ).mul (hasDerivAt_tanPolylog_two_im hθ)).add
      ((hasDerivAt_tanPolylog_three_re θ).const_mul (1 / 2))).congr_deriv
      (by simp only [id_eq, one_mul]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hF_cont hF_deriv
    (by simpa using (intervalIntegrable_pow_mul_log_tan 1).const_mul (-2))
  rw [intervalIntegral.integral_const_mul] at hftc
  have hF0 : F 0 = 7 / 8 * (riemannZeta 3).re := by
    dsimp only [F]; rw [zero_mul, zero_add, tanPolylog_zero, MultipleZeta.multiplePolylog_one,
      Complex.sub_re, Complex.ofReal_re, MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti
        1 (by simp), show ((1 + 2 : ℕ) : ℤ) = 3 by rfl, re_tauCeti_polylog_three_neg_one,
      ← Complex.ofReal_re (MultipleZeta.multipleZeta [3]),
      MultipleZeta.multipleZeta_singleton_eq_riemannZeta (by decide),
      show ((3 : ℕ) : ℂ) = (3 : ℂ) by norm_num]; ring
  have hFpi4 : F (Real.pi / 4) = Real.pi / 2 * catalanConstant := by
    dsimp only [F]; rw [tanPolylog_pi_div_four, tanPolylog_pi_div_four, Complex.sub_im,
      Complex.conj_im, Complex.sub_re, Complex.conj_re, sub_self, mul_zero, add_zero,
      MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 0 (by simp),
      show ((0 + 2 : ℕ) : ℤ) = 2 by rfl,
      ← DirichletBeta.catalanConstant_eq_polylog_two_I_im]; ring
  rw [hFpi4, hF0] at hftc; linarith

/-- $\int_0^{\pi / 4} \theta^2 \log(\tan \theta)\,d\theta =
-\frac{G \pi^2}{16} + \frac{\mathrm{Re}\,\beta(4)}{2}$. -/
theorem integral_sq_mul_log_tan_zero_pi_div_four :
    ∫ θ in (0 : ℝ)..Real.pi / 4, θ ^ 2 * Real.log (Real.tan θ) =
      -catalanConstant * Real.pi ^ 2 / 16 + (dirichletBeta 4).re / 2 := by
  let F : ℝ → ℝ := fun θ ↦
    θ ^ 2 * (tanPolylog 2 θ).im + θ * (tanPolylog 3 θ).re - 1 / 2 * (tanPolylog 4 θ).im
  have hF_cont : ContinuousOn F (Icc 0 (Real.pi / 4)) :=
    (((continuousOn_id.pow 2).mul (Complex.continuous_im.continuousOn.comp
      (continuousOn_tanPolylog le_rfl) fun _ _ ↦ mem_univ _)).add (continuousOn_id.mul
      (Complex.continuous_re.continuousOn.comp (continuousOn_tanPolylog (by decide))
        fun _ _ ↦ mem_univ _))).sub (continuousOn_const.mul
      (Complex.continuous_im.continuousOn.comp (continuousOn_tanPolylog (by decide))
        fun _ _ ↦ mem_univ _))
  have hF_deriv : ∀ θ ∈ Ioo 0 (Real.pi / 4),
      HasDerivAt F (-2 * (θ ^ 2 * Real.log (Real.tan θ))) θ := fun θ hθ ↦ by
    have h4 : HasDerivAt (fun t : ℝ ↦ (tanPolylog 4 t).im) (2 * (tanPolylog 3 θ).re) θ :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_tanPolylog_succ (by decide) θ)
        ).congr_deriv (by simp [Complex.imCLM_apply, Complex.mul_im])
    refine ((((hasDerivAt_pow 2 θ).mul (hasDerivAt_tanPolylog_two_im hθ)).add ((hasDerivAt_id
      θ).mul (hasDerivAt_tanPolylog_three_re θ))).sub (h4.const_mul (1 / 2))).congr_deriv
      (by simp only [id_eq, one_mul]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hF_cont hF_deriv
    ((intervalIntegrable_pow_mul_log_tan 2).const_mul (-2))
  rw [intervalIntegral.integral_const_mul] at hftc; have hF0 : F 0 = 0 := by
    dsimp only [F]; rw [tanPolylog_zero 4, MultipleZeta.multiplePolylog_one, Complex.sub_im,
      Complex.ofReal_im, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by push_cast; rfl,
      MultipleZeta.multiplePolylog_singleton_ofReal, Complex.ofReal_im]; ring
  have hFpi4 : F (Real.pi / 4) = catalanConstant * Real.pi ^ 2 / 8 - (dirichletBeta 4).re := by
    dsimp only [F]; rw [tanPolylog_pi_div_four, tanPolylog_pi_div_four, tanPolylog_pi_div_four]
    simp only [Complex.sub_im, Complex.conj_im, Complex.sub_re, Complex.conj_re]
    rw [MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 0 (by simp),
      MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 2 (by simp), show ((0 + 2 : ℕ) : ℤ)
        = 2 by rfl, show ((2 + 2 : ℕ) : ℤ) = 4 by rfl,
      ← DirichletBeta.catalanConstant_eq_polylog_two_I_im,
      im_tauCeti_polylog_four_I]; ring
  rw [hFpi4, hF0] at hftc; linarith

/-- $\int_0^{\pi / 2} u \log(2 \sin u)\,du = \frac{7}{16}\,\mathrm{Re}\,\zeta(3)$. -/
theorem integral_mul_log_two_mul_sin_zero_pi_div_two :
    ∫ u in (0 : ℝ)..Real.pi / 2, u * Real.log (2 * Real.sin u) = 7 / 16 * (riemannZeta 3).re := by
  let M : ℕ → ℝ → ℂ := fun k u ↦ multiplePolylog [k] (Complex.exp (I * (2 * u)))
  let G : ℝ → ℝ := fun u ↦ u * (M 2 u).im + 1 / 2 * (M 3 u).re
  have hG_cont : ContinuousOn G (Icc 0 (Real.pi / 2)) :=
    (continuousOn_id.mul (Complex.continuous_im.continuousOn.comp
      ((continuousOn_multiplePolylog_exp_I 2 le_rfl 2 0 0 (Real.pi / 2)).congr fun _ _ ↦ by
        simp [M]) fun _ _ ↦ mem_univ _)).add (continuousOn_const.mul
      (Complex.continuous_re.continuousOn.comp ((continuousOn_multiplePolylog_exp_I 3 (by decide) 2
        0 0 (Real.pi / 2)).congr fun _ _ ↦ by simp [M]) fun _ _ ↦ mem_univ _))
  have hG_deriv : ∀ u ∈ Ioo 0 (Real.pi / 2),
      HasDerivAt G (-2 * (u * Real.log (2 * Real.sin u))) u := fun u hu ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ (M 2 t).im) (-2 * Real.log (2 * Real.sin u)) u :=
      (hasDerivAt_polylog_two_exp_I_mul_im_linear 2 0 (t := u) ⟨by linarith [hu.1],
        by linarith [hu.2, Real.pi_pos]⟩).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        dsimp only [M]; rw [Complex.ofReal_zero, add_zero, Complex.ofReal_ofNat])
        |>.congr_deriv (by rw [add_zero, mul_div_cancel_left₀ _ two_ne_zero])
    have h3 : HasDerivAt (fun t : ℝ ↦ (M 3 t).re) (-2 * (M 2 u).im) u := by
      have hd := hasDerivAt_polylog_succ_exp_I_mul_linear (k := 2) le_rfl 2 0 u
      refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hd).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by
          dsimp only [M, Function.comp_apply, Complex.reCLM_apply]
          rw [Complex.ofReal_zero, add_zero, Complex.ofReal_ofNat,
            show (2 + 1 : ℕ) = 3 by rfl])).congr_deriv ?_
      simp [M, Complex.reCLM_apply, Complex.mul_re]
    refine (((hasDerivAt_id u).mul h2).add (h3.const_mul (1 / 2))).congr_deriv ?_
    simp only [id_eq, one_mul]; ring
  have hint := intervalIntegrable_log_two_mul_sin 1 1 le_rfl (by linarith [Real.pi_pos])
    (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hG_cont hG_deriv
    (by simpa using hint.const_mul (-2))
  rw [intervalIntegral.integral_const_mul] at hftc
  have hG0 : G 0 = 1 / 2 * (riemannZeta 3).re := by
    dsimp only [G, M]; rw [zero_mul, zero_add, Complex.ofReal_zero, mul_zero, mul_zero,
      Complex.exp_zero, MultipleZeta.multiplePolylog_one, ← Complex.ofReal_re
        (MultipleZeta.multipleZeta [3]), MultipleZeta.multipleZeta_singleton_eq_riemannZeta
        (by decide), show ((3 : ℕ) : ℂ) = (3 : ℂ) by norm_num, Complex.ofReal_re]
  have hGpi2 : G (Real.pi / 2) = -3 / 8 * (riemannZeta 3).re := by
    dsimp only [G, M]; rw [show Complex.exp (I * (2 * ((Real.pi / 2 : ℝ) : ℂ))) = ((-1 : ℝ) : ℂ) by
        rw [show 2 * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) by push_cast; ring, mul_comm I,
          Complex.exp_pi_mul_I, Complex.ofReal_neg, Complex.ofReal_one],
      MultipleZeta.multiplePolylog_singleton_ofReal, Complex.ofReal_im, mul_zero, zero_add,
      show ((-1 : ℝ) : ℂ) = (-1 : ℂ) by push_cast; rfl,
      MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 1 (by simp),
      show ((1 + 2 : ℕ) : ℤ) = 3 by rfl, re_tauCeti_polylog_three_neg_one]; ring
  rw [hGpi2, hG0] at hftc; linarith

end LogTrigIntegrals

end Papers.arxiv_2308_01583
