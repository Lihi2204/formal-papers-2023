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
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2308_01583.Defs

import PaperLib.Analysis.SpecialFunctions.LogSine
import PaperLib.Analysis.SpecialFunctions.LogSineGenerating
import PaperLib.NumberTheory.Harmonic.EulerSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2308_01583.ArctanLogIntegrals
import Papers.arxiv_2308_01583.LogIntegrals
import Papers.arxiv_2308_01583.PolylogBase

/-!
# Quarter-Sector Contour Identity and Complex-Logarithmic Helpers for $(\log x)^2$ Integrals

Complex branch-cut evaluations, polar inequalities, and the quarter-sector Cauchy contour
identity `sector_quarter_log_sq_mul_log_one_sub_I_mul` supporting the closed-form evaluations in
`Papers.arxiv_2308_01583.ArctanLogSqIntegrals` (`1-6.05.tex`,
`arXiv:2308.01583v1`, lines 481–485; public-domain dedication `CC0 1.0`).
-/

@[expose] public section

namespace Papers.arxiv_2308_01583

open Filter MeasureTheory Set
open Complex (I)
open Real (arctan)
open PaperLib.DirichletBeta (dirichletBeta catalanConstant)
open MultipleZeta (multiplePolylog)
open scoped Topology

/-! ### Shared Complex, Logarithmic, and Integral Helpers -/

section Helpers

private lemma complex_add_mul_I_mul (a b c d : ℝ) :
    ((a : ℂ) + (b : ℂ) * I) * ((c : ℂ) + (d : ℂ) * I) =
      ((a * c - b * d : ℝ) : ℂ) + ((a * d + b * c : ℝ) : ℂ) * I := by
  apply Complex.ext <;> [rw [Complex.mul_re]; rw [Complex.mul_im]] <;> simp

theorem complex_log_of_re_im {z : ℂ} {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi)
    (hre : z.re = r * Real.cos θ) (him : z.im = r * Real.sin θ) :
    Complex.log z = (Real.log r : ℂ) + (θ : ℂ) * I := by
  have hz : z = (r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * I) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im, mul_zero, zero_mul, mul_one, add_zero, sub_zero, hre]
    · simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
        mul_zero, zero_mul, mul_one, add_zero, zero_add, him]
  have hnorm : ‖z‖ = r := by
    rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact Complex.ext (by rw [Complex.log_re, hnorm]; simp)
    (by rw [Complex.log_im, hz, Complex.arg_mul_cos_add_sin_mul_I hr hθ]; simp)

theorem complex_log_I_mul_of_pos {r : ℝ} (hr : 0 < r) :
    Complex.log (I * (r : ℂ)) = (Real.log r : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I :=
  complex_log_of_re_im (θ := Real.pi / 2) hr
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (by simp [Real.cos_pi_div_two]) (by simp [Real.sin_pi_div_two])

private lemma polar_re {r θ : ℝ} : ((r : ℂ) * Complex.exp (I * θ)).re = r * Real.cos θ := by
  rw [mul_comm I, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, sub_zero]

private lemma polar_im {r θ : ℝ} : ((r : ℂ) * Complex.exp (I * θ)).im = r * Real.sin θ := by
  rw [mul_comm I, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add]

private lemma mem_slitPlane_of_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    (r : ℂ) * Complex.exp (I * θ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, polar_re, polar_im]
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · right; rw [Real.sin_pi_div_two, mul_one]; exact hr.ne'
  · left; exact mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith⟩)

private lemma one_sub_I_mul_mem_slitPlane_of_polar {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    1 - I * ((r : ℂ) * Complex.exp (I * θ)) ∈ Complex.slitPlane := by
  refine Or.inl ?_
  rw [Complex.sub_re, Complex.one_re, Complex.I_mul_re, polar_im]
  have habs : |r * Real.sin θ| ≤ r := by
    rw [abs_mul, abs_of_pos hr]; exact mul_le_of_le_one_right hr.le (Real.abs_sin_le_one θ)
  linarith [abs_le.mp habs]

private lemma complex_log_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    Complex.log ((r : ℂ) * Complex.exp (I * θ)) = (Real.log r : ℂ) + (θ : ℂ) * I :=
  complex_log_of_re_im hr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    polar_re polar_im

private lemma complex_log_polar_unit {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    Complex.log (Complex.exp (I * θ)) = (θ : ℂ) * I := by
  simpa using complex_log_polar zero_lt_one hθ

private lemma norm_complex_log_polar_le {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    ‖Complex.log ((r : ℂ) * Complex.exp (I * θ))‖ ≤ -Real.log r + Real.pi / 2 := by
  rw [complex_log_polar hr0 hθ]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonpos (Real.log_nonpos hr0.le hr1), norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hθ.1, Complex.norm_I, mul_one]
  linarith [hθ.2]

private lemma norm_log_one_add_le_two_mul_norm {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z)‖ ≤ 2 * ‖z‖ := by
  have hden_ge : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ ‖1 + (t : ℂ) * z‖ := fun t ht ↦ by
    have h1 := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * z))
    rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1] at h1
    linarith [mul_le_mul_of_nonneg_left hz ht.1, ht.2]
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1, ‖(1 + (t : ℂ) * z)⁻¹ * z‖ ≤ 2 * ‖z‖ := fun t ht ↦ by
    rw [norm_mul, norm_inv]
    exact mul_le_mul_of_nonneg_right (((inv_le_inv₀ (by linarith [hden_ge t ht])
      (by norm_num)).mpr (hden_ge t ht)).trans_eq (by norm_num)) (norm_nonneg z)
  have hftc : Complex.log (1 + z) = ∫ t in (0 : ℝ)..1, (1 + (t : ℂ) * z)⁻¹ * z := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Complex.log (1 + (s : ℂ) * z)) ((1 + (t : ℂ) * z)⁻¹ * z) t := by
      intro t ht; rw [uIcc_of_le zero_le_one] at ht
      have hsl : 1 + (t : ℂ) * z ∈ Complex.slitPlane := Or.inl (by
        have htz : ‖(t : ℂ) * z‖ ≤ 1 / 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact (mul_le_mul_of_nonneg_left hz ht.1).trans (by linarith [ht.2])
        have hre := (abs_le.mp ((Complex.abs_re_le_norm ((t : ℂ) * z)).trans htz)).1
        rw [Complex.add_re, Complex.one_re]; linarith)
      exact (((Complex.ofRealCLM.hasDerivAt.mul_const z).const_add (1 : ℂ)).clog_real
        hsl).congr_deriv (by simp; ring)
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 + (t : ℂ) * z)⁻¹ * z) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      refine (ContinuousOn.inv₀ (continuousOn_const.add
        (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) fun t ht heq ↦ ?_).mul
        continuousOn_const
      have h0 := hden_ge t ht; simp only [Pi.add_apply, Pi.mul_apply] at heq
      rw [heq, norm_zero] at h0; linarith
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.log_one, sub_zero] at h
    exact h.symm
  rw [hftc]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const hpath).trans_eq
      (by simp))
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  refine ((ContinuousOn.inv₀ (continuousOn_const.add
    (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) fun t ht heq ↦ ?_).mul
    continuousOn_const).norm
  have h0 := hden_ge t ht; simp only [Pi.add_apply, Pi.mul_apply] at heq
  rw [heq, norm_zero] at h0; linarith

private lemma complex_log_one_add_I_mul {x : ℝ} (hx : 0 < x) :
    Complex.log (1 + I * (x : ℂ)) =
      ((Real.log (1 + x ^ 2) / 2 : ℝ) : ℂ) + ((arctan x : ℝ) : ℂ) * I := by
  have hr : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [complex_log_of_re_im (θ := arctan x) hr
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan x, Real.pi_pos],
      by linarith [Real.arctan_lt_pi_div_two x, Real.pi_pos]⟩
    (by rw [Real.cos_arctan]; simp; field_simp [hr.ne'])
    (by rw [Real.sin_arctan]; simp; field_simp [hr.ne']), Real.log_sqrt (by positivity)]

theorem complex_log_one_sub_I_mul {x : ℝ} (hx : 0 < x) :
    Complex.log (1 - I * (x : ℂ)) =
      ((Real.log (1 + x ^ 2) / 2 : ℝ) : ℂ) + ((-arctan x : ℝ) : ℂ) * I := by
  have h1 : 1 - I * (x : ℂ) = starRingEnd ℂ (1 + I * (x : ℂ)) := by apply Complex.ext <;> simp
  rw [h1, Complex.log_conj _ (Complex.slitPlane_arg_ne_pi (Or.inl (by simp))),
    complex_log_one_add_I_mul hx, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I]
  apply Complex.ext <;> simp

theorem complex_log_one_sub_I_mul_exp_I_mul {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    Complex.log (1 - I * Complex.exp (I * θ)) =
      (Real.log (2 * Real.cos (Real.pi / 4 - θ / 2)) : ℂ) +
        ((-(Real.pi / 4 - θ / 2) : ℝ) : ℂ) * I := by
  have hu1 : 0 < Real.pi / 4 - θ / 2 := by linarith [hθ.2]
  have hu2 : Real.pi / 4 - θ / 2 < Real.pi / 4 := by linarith [hθ.1]
  have hcos : 0 < Real.cos (Real.pi / 4 - θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hu1, Real.pi_pos], by linarith [hu2, Real.pi_pos]⟩
  refine complex_log_of_re_im (by positivity)
    ⟨by linarith [hu2, Real.pi_pos], by linarith [hu1, Real.pi_pos]⟩ ?_ ?_
  · rw [Complex.sub_re, Complex.one_re, Complex.I_mul_re, mul_comm I,
      Complex.exp_ofReal_mul_I_im, Real.cos_neg]
    have h1 := Real.cos_two_mul (Real.pi / 4 - θ / 2)
    rw [show 2 * (Real.pi / 4 - θ / 2) = Real.pi / 2 - θ by ring, Real.cos_pi_div_two_sub] at h1
    linarith
  · rw [Complex.sub_im, Complex.one_im, Complex.I_mul_im, mul_comm I,
      Complex.exp_ofReal_mul_I_re, Real.sin_neg]
    have h1 := Real.sin_two_mul (Real.pi / 4 - θ / 2)
    rw [show 2 * (Real.pi / 4 - θ / 2) = Real.pi / 2 - θ by ring, Real.sin_pi_div_two_sub] at h1
    linarith

theorem I_mul_exp_div_one_sub_I_mul_exp {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    I * Complex.exp (I * θ) / (1 - I * Complex.exp (I * θ)) =
      ((-1 / 2 : ℝ) : ℂ) + ((1 / 2 * Real.tan (Real.pi / 4 - θ / 2) : ℝ) : ℂ) * I := by
  have hu1 : 0 < Real.pi / 4 - θ / 2 := by linarith [hθ.2]
  have hu2 : Real.pi / 4 - θ / 2 < Real.pi / 4 := by linarith [hθ.1]
  have hcos : Real.cos (Real.pi / 4 - θ / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hu1, Real.pi_pos], by linarith [hu2, Real.pi_pos]⟩).ne'
  have hsin_eq : Real.sin θ = 1 - 2 * Real.sin (Real.pi / 4 - θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (Real.pi / 4 - θ / 2)
    rw [show 2 * (Real.pi / 4 - θ / 2) = Real.pi / 2 - θ by ring, Real.cos_pi_div_two_sub] at h1
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 4 - θ / 2)]
  have hcos_eq : Real.cos θ =
      2 * Real.sin (Real.pi / 4 - θ / 2) * Real.cos (Real.pi / 4 - θ / 2) := by
    have h1 := Real.sin_two_mul (Real.pi / 4 - θ / 2)
    rw [show 2 * (Real.pi / 4 - θ / 2) = Real.pi / 2 - θ by ring, Real.sin_pi_div_two_sub] at h1
    exact h1
  have hden : 1 - I * Complex.exp (I * θ) ≠ 0 := by
    intro h; have := congrArg Complex.re h
    rw [Complex.sub_re, Complex.one_re, Complex.I_mul_re, mul_comm I,
      Complex.exp_ofReal_mul_I_im, Complex.zero_re, hsin_eq] at this
    have hc2 : 0 < Real.cos (Real.pi / 4 - θ / 2) ^ 2 := sq_pos_of_ne_zero hcos
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 4 - θ / 2)]
  rw [div_eq_iff hden, mul_comm I (θ : ℂ), Complex.exp_ofReal_mul_I, hsin_eq, hcos_eq,
    Real.tan_eq_sin_div_cos]
  set s := Real.sin (Real.pi / 4 - θ / 2); set c := Real.cos (Real.pi / 4 - θ / 2)
  rw [show I * (((2 * s * c : ℝ) : ℂ) + ((1 - 2 * s ^ 2 : ℝ) : ℂ) * I) =
      ((-(1 - 2 * s ^ 2) : ℝ) : ℂ) + ((2 * s * c : ℝ) : ℂ) * I by
      apply Complex.ext <;> simp; ring,
    show 1 - (((-(1 - 2 * s ^ 2) : ℝ) : ℂ) + ((2 * s * c : ℝ) : ℂ) * I) =
      ((2 - 2 * s ^ 2 : ℝ) : ℂ) + ((-(2 * s * c) : ℝ) : ℂ) * I by
      apply Complex.ext <;> simp <;> ring, complex_add_mul_I_mul]
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linear_combination Real.sin_sq_add_cos_sq (Real.pi / 4 - θ / 2)
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re,
      Complex.I_re, Complex.I_im]; field_simp [hcos]; ring
  · simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
      Complex.I_re, Complex.I_im]; field_simp [hcos]
    dsimp only [s, c] at hc2 ⊢
    rw [← hc2]; ring

private lemma sin_pos_pi_div_four {u : ℝ} (hu1 : 0 < u) (hu2 : u ≤ Real.pi / 4) :
    0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu1 (by linarith [Real.pi_pos])

private lemma cos_pos_pi_div_four {u : ℝ} (hu1 : 0 ≤ u) (hu2 : u ≤ Real.pi / 4) :
    0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem log_tan_eq_sub {u : ℝ} (hu1 : 0 < u) (hu2 : u ≤ Real.pi / 4) :
    Real.log (Real.tan u) = Real.log (2 * Real.sin u) - Real.log (2 * Real.cos u) := by
  have hsp := sin_pos_pi_div_four hu1 hu2; have hcp := cos_pos_pi_div_four hu1.le hu2
  rw [Real.tan_eq_sin_div_cos, Real.log_div hsp.ne' hcp.ne',
    Real.log_mul two_ne_zero hsp.ne', Real.log_mul two_ne_zero hcp.ne']; ring

theorem log_two_mul_sin_two_mul {u : ℝ} (hu1 : 0 < u) (hu2 : u < Real.pi / 2) :
    Real.log (2 * Real.sin (2 * u)) = Real.log (2 * Real.sin u) + Real.log (2 * Real.cos u) := by
  have hsp : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu1 (by linarith [Real.pi_pos])
  have hcp : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [Real.sin_two_mul, show 2 * (2 * Real.sin u * Real.cos u) =
    (2 * Real.sin u) * (2 * Real.cos u) by ring, Real.log_mul (by positivity) (by positivity)]

theorem intervalIntegrable_mono_right {f : ℝ → ℝ} {a b c : ℝ}
    (h : IntervalIntegrable f volume a c) (hab : a ≤ b) (hbc : b ≤ c) :
    IntervalIntegrable f volume a b :=
  h.mono_set (by rw [uIcc_of_le hab, uIcc_of_le (hab.trans hbc)]; exact Icc_subset_Icc_right hbc)

theorem intervalIntegrable_mono_left {f : ℝ → ℝ} {a b c : ℝ}
    (h : IntervalIntegrable f volume a c) (hab : a ≤ b) (hbc : b ≤ c) :
    IntervalIntegrable f volume b c :=
  h.mono_set (by rw [uIcc_of_le hbc, uIcc_of_le (hab.trans hbc)]; exact Icc_subset_Icc_left hab)

theorem integrableOn_Ioo_of_integral_ne_zero {f : ℝ → ℝ}
    (h : ∫ x in (0 : ℝ)..1, f x ≠ 0) : IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine not_imp_comm.mp MeasureTheory.integral_undef ?_
  rwa [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]

theorem integral_zero_pi_subst_half (f : ℝ → ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, f (θ / 2) = 2 * ∫ u in (0 : ℝ)..Real.pi / 2, f u := by
  have hc := intervalIntegral.integral_comp_mul_right f (by norm_num : (2 : ℝ)⁻¹ ≠ 0)
    (a := (0 : ℝ)) (b := Real.pi)
  simp only [zero_mul, mul_comm Real.pi (2 : ℝ)⁻¹, ← div_eq_inv_mul, smul_eq_mul] at hc
  rw [show ∫ θ in (0 : ℝ)..Real.pi, f (θ / 2) = ∫ x in (0 : ℝ)..Real.pi, f (x * 2⁻¹) from
    intervalIntegral.integral_congr fun _ _ ↦ by ring_nf, hc]
  ring

theorem integral_zero_pi_div_two_subst_quarter (f : ℝ → ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi / 2, f (Real.pi / 4 - θ / 2) =
      2 * ∫ u in (0 : ℝ)..Real.pi / 4, f u := by
  have h1 := intervalIntegral.integral_comp_mul_right (fun v : ℝ ↦ f (Real.pi / 4 - v))
    (by norm_num : (2 : ℝ)⁻¹ ≠ 0) (a := (0 : ℝ)) (b := Real.pi / 2)
  simp only [zero_mul, mul_comm (Real.pi / 2) (2 : ℝ)⁻¹, ← div_eq_inv_mul, smul_eq_mul,
    div_inv_eq_mul] at h1
  have h2 := intervalIntegral.integral_comp_sub_left f (Real.pi / 4)
    (a := (0 : ℝ)) (b := Real.pi / 4)
  rw [sub_self, sub_zero] at h2
  rw [show ∫ θ in (0 : ℝ)..Real.pi / 2, f (Real.pi / 4 - θ / 2) =
    ∫ x in (0 : ℝ)..Real.pi / 2, f (Real.pi / 4 - x * 2⁻¹) from
      intervalIntegral.integral_congr fun _ _ ↦ by ring_nf, h1,
    show Real.pi / 2 / 2 = Real.pi / 4 by ring, ← h2]
  ring

theorem integral_zero_pi_div_two_symm_add {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 (Real.pi / 2))
    (hg : IntervalIntegrable g volume 0 (Real.pi / 4))
    (hfg : ∀ u : ℝ, g u = f (Real.pi / 2 - u)) :
    ∫ u in (0 : ℝ)..Real.pi / 4, (f u + g u) =
      ∫ u in (0 : ℝ)..Real.pi / 2, f u := by
  have hc := intervalIntegral.integral_comp_sub_left f (Real.pi / 2)
    (a := (0 : ℝ)) (b := Real.pi / 4)
  rw [sub_zero, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring] at hc
  have hsym : ∫ u in (0 : ℝ)..Real.pi / 4, g u =
      ∫ u in (Real.pi / 4)..Real.pi / 2, f u := by
    rw [← hc]; exact intervalIntegral.integral_congr fun u _ ↦ hfg u
  rw [intervalIntegral.integral_add
    (intervalIntegrable_mono_right hf (by positivity) (by linarith [Real.pi_pos])) hg, hsym,
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mono_right hf (by positivity) (by linarith [Real.pi_pos]))
      (intervalIntegrable_mono_left hf (by positivity) (by linarith [Real.pi_pos]))]

theorem integral_zero_pi_div_two_log_two_mul_sin_sq :
    ∫ u in (0 : ℝ)..Real.pi / 2, (Real.log (2 * Real.sin u)) ^ 2 = Real.pi ^ 3 / 24 := by
  have hrec := Real.logSine_pi_recurrence (n := 1) le_rfl
  simp only [Nat.factorial_one, Nat.cast_one, div_one, pow_one, show (1 : ℕ) + 2 = 3 by rfl,
    show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) - 2 = 0 by rfl, Finset.Icc_eq_empty_of_lt
    (by decide : (0 : ℕ) < 1), Finset.sum_empty, add_zero] at hrec
  rw [Real.logSine_eq_of_mem_Icc 3 0 ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩,
    show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num, Harmonic.riemannZeta_two_re,
    show (2 : ℝ) ^ (-(1 : ℤ)) = 1 / 2 by norm_num, show 3 - 1 - 0 = 2 by rfl] at hrec
  simp only [pow_zero, one_mul] at hrec
  rw [integral_zero_pi_subst_half (fun u : ℝ ↦ (Real.log (2 * Real.sin u)) ^ 2)] at hrec
  linarith

theorem integral_zero_pi_div_two_log_two_mul_sin_cube :
    ∫ u in (0 : ℝ)..Real.pi / 2, (Real.log (2 * Real.sin u)) ^ 3 =
      -3 * Real.pi / 4 * (riemannZeta 3).re := by
  have hrec := Real.logSine_pi_recurrence (n := 2) (by decide)
  simp only [Nat.factorial_two, Nat.cast_ofNat, show (-1 : ℝ) ^ 2 = 1 by norm_num,
    show (2 : ℕ) + 2 = 4 by rfl, show (2 : ℕ) + 1 = 3 by rfl, show (2 : ℕ) - 2 = 0 by rfl,
    Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1), Finset.sum_empty, add_zero] at hrec
  rw [Real.logSine_eq_of_mem_Icc 4 0 ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩,
    show (2 : ℝ) ^ (-(2 : ℤ)) = 1 / 4 by norm_num, show 4 - 1 - 0 = 3 by rfl] at hrec
  simp only [pow_zero, one_mul] at hrec
  rw [integral_zero_pi_subst_half (fun u : ℝ ↦ (Real.log (2 * Real.sin u)) ^ 3)] at hrec
  linarith

private lemma tendsto_pow_mul_log_pow_nhdsGT_zero {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ k * (Real.log x) ^ r) (𝓝[>] 0) (𝓝 0) := by
  cases r with
  | zero =>
    have ht := (continuous_pow k (M := ℝ)).continuousAt (x := 0) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rw [zero_pow (by omega : k ≠ 0)] at ht; simpa only [pow_zero, mul_one] using ht
  | succ r =>
    have hlog := (_root_.tendsto_log_mul_rpow_nhdsGT_zero
      (by positivity : (0 : ℝ) < (k : ℝ) / ((r + 1 : ℕ) : ℝ))).pow (r + 1)
    rw [zero_pow (Nat.succ_ne_zero r)] at hlog
    refine hlog.congr' (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
    rw [mul_pow, mul_comm,
      ← Real.rpow_natCast (x ^ ((k : ℝ) / ((r + 1 : ℕ) : ℝ))) (r + 1),
      ← Real.rpow_mul hx.le, div_mul_cancel₀ _ (by positivity : ((r + 1 : ℕ) : ℝ) ≠ 0),
      Real.rpow_natCast]

private lemma intervalIntegrable_pow_mul_log_pow (n r : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ n * (Real.log x) ^ r) volume 0 1 := by
  refine (intervalIntegrable_abs_log_pow r).mono_fun'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [uIoc_of_le zero_le_one] at hx
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_pos hx.1]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) r) (pow_le_one₀ hx.1.le hx.2)

private lemma integral_Ioo_pow_mul_log_pow (n r : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ n * (Real.log x) ^ r =
      (-1 : ℝ) ^ r * (r.factorial : ℝ) / ((n : ℝ) + 1) ^ (r + 1) := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  induction r with
  | zero =>
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simp only [pow_zero, mul_one]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f' := fun x : ℝ ↦ x ^ n)
      (fun x _ ↦ ((hasDerivAt_pow (n + 1) x).div_const ((n : ℝ) + 1)).congr_deriv (by
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp [hn1]))
      ((continuous_pow n).continuousOn.intervalIntegrable_of_Icc zero_le_one)
    simp [zero_pow (Nat.succ_ne_zero n)]
  | succ r ih =>
    let F : ℝ → ℝ := fun x ↦ x ^ (n + 1) * (Real.log x) ^ (r + 1) / ((n : ℝ) + 1)
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F
        (x ^ n * (Real.log x) ^ (r + 1) +
          ((r : ℝ) + 1) / ((n : ℝ) + 1) * (x ^ n * (Real.log x) ^ r)) x := fun x hx ↦ by
      refine (((hasDerivAt_pow (n + 1) x).mul ((Real.hasDerivAt_log hx.1.ne').pow (r + 1))
        ).div_const ((n : ℝ) + 1)).congr_deriv ?_
      simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ x n]
      field_simp [hx.1.ne', hn1]
    have hcont1 : ContinuousAt F 1 :=
      ((continuousAt_id.pow (n + 1)).mul
        ((Real.continuousAt_log one_ne_zero).pow (r + 1))).div_const ((n : ℝ) + 1)
    have htend1 : Tendsto F (𝓝[<] 1) (𝓝 0) :=
      (hcont1.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by simp [F])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
      ((intervalIntegrable_pow_mul_log_pow n (r + 1)).add
        ((intervalIntegrable_pow_mul_log_pow n r).const_mul (((r : ℝ) + 1) / ((n : ℝ) + 1))))
      (by simpa [F] using
        ((tendsto_pow_mul_log_pow_nhdsGT_zero (Nat.succ_pos n) (r + 1)).div_const ((n : ℝ) + 1)))
      htend1
    have h2 : ∫ x in (0 : ℝ)..1, x ^ n * (Real.log x) ^ r =
        (-1 : ℝ) ^ r * (r.factorial : ℝ) / ((n : ℝ) + 1) ^ (r + 1) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ih]
    rw [intervalIntegral.integral_add (intervalIntegrable_pow_mul_log_pow n (r + 1))
        ((intervalIntegrable_pow_mul_log_pow n r).const_mul _),
      intervalIntegral.integral_const_mul, h2, sub_zero] at hftc
    have hmul : ((r : ℝ) + 1) / ((n : ℝ) + 1) *
        ((-1 : ℝ) ^ r * (r.factorial : ℝ) / ((n : ℝ) + 1) ^ (r + 1)) =
        -((-1 : ℝ) ^ (r + 1) * ((r + 1).factorial : ℝ) / ((n : ℝ) + 1) ^ (r + 2)) := by
      rw [Nat.factorial_succ, pow_succ (-1 : ℝ) r, pow_succ ((n : ℝ) + 1) (r + 1)]
      push_cast; field_simp [hn1]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]; linarith

theorem integral_zero_one_tsum_pow_mul_log_pow {c : ℕ → ℝ} {p : ℕ → ℕ} (r : ℕ)
    (hsum : Summable fun n ↦ |c n| * ((r.factorial : ℝ) / ((p n : ℝ) + 1) ^ (r + 1))) :
    ∫ x in (0 : ℝ)..1, (∑' n : ℕ, c n * (x ^ p n * (Real.log x) ^ r)) =
      ∑' n : ℕ, c n * ((-1 : ℝ) ^ r * (r.factorial : ℝ) / ((p n : ℝ) + 1) ^ (r + 1)) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  let G : ℕ → ℝ → ℝ := fun n x ↦ c n * (x ^ p n * (Real.log x) ^ r)
  have hG_int : ∀ n : ℕ, IntegrableOn (G n) (Ioo 0 1) := fun n ↦
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_pow_mul_log_pow (p n) r)).const_mul _
  have hG_norm : ∀ n : ℕ, ∫ x in Ioo (0 : ℝ) 1, ‖G n x‖ =
      |c n| * ((r.factorial : ℝ) / ((p n : ℝ) + 1) ^ (r + 1)) := fun n ↦ by
    have habs_int : ∫ x in Ioo (0 : ℝ) 1, |x ^ p n * (Real.log x) ^ r| =
        (r.factorial : ℝ) / ((p n : ℝ) + 1) ^ (r + 1) := by
      have heq : (∫ x in Ioo (0 : ℝ) 1, |x ^ p n * (Real.log x) ^ r|) =
          (-1 : ℝ) ^ r * ∫ x in Ioo (0 : ℝ) 1, x ^ p n * (Real.log x) ^ r := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1.le _), abs_pow,
          abs_of_nonpos (Real.log_nonpos hx.1.le hx.2.le), neg_pow]; ring
      rw [heq, integral_Ioo_pow_mul_log_pow, ← mul_div_assoc, ← mul_assoc, ← pow_add,
        ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    dsimp only [G]
    rw [setIntegral_congr_fun measurableSet_Ioo (fun _ _ ↦ by rw [Real.norm_eq_abs, abs_mul]),
      integral_const_mul, habs_int]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hG_int
    (by simp_rw [hG_norm]; exact hsum)]
  refine tsum_congr fun n ↦ ?_
  dsimp only [G]; rw [integral_const_mul, integral_Ioo_pow_mul_log_pow]

theorem one_sub_I_mul_inv_eq (r : ℝ) :
    (1 - I * (r : ℂ))⁻¹ =
      ((1 / (1 + r ^ 2) : ℝ) : ℂ) + ((r / (1 + r ^ 2) : ℝ) : ℂ) * I := by
  refine inv_eq_of_mul_eq_one_right ?_
  have hne : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
  have h1 : (1 - I * (r : ℂ)) = ((1 : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [h1, complex_add_mul_I_mul]
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.one_re]
    field_simp [hne]; ring
  · simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.one_im]
    field_simp [hne]; ring

end Helpers

/-! ### Quarter-Sector Cauchy Identity and Radial/Angular Base Evaluations -/

section RadialAndAngularBase

theorem sector_quarter_log_sq_mul_log_one_sub_I_mul :
    ((∫ r in (0 : ℝ)..1, (I * ((Complex.log (I * (r : ℂ))) ^ 2 *
        Complex.log (1 - I * (I * (r : ℂ))) / (1 - I * (I * (r : ℂ))))).re) -
      (∫ r in (0 : ℝ)..1,
        ((Complex.log (r : ℂ)) ^ 2 * Complex.log (1 - I * (r : ℂ)) / (1 - I * (r : ℂ))).re) =
      ∫ θ in (0 : ℝ)..Real.pi / 2, (I * Complex.exp (I * θ) *
        ((Complex.log (Complex.exp (I * θ))) ^ 2 *
          Complex.log (1 - I * Complex.exp (I * θ)) / (1 - I * Complex.exp (I * θ)))).re) ∧
    ((∫ r in (0 : ℝ)..1, (I * ((Complex.log (I * (r : ℂ))) ^ 2 *
        Complex.log (1 - I * (I * (r : ℂ))) / (1 - I * (I * (r : ℂ))))).im) -
      (∫ r in (0 : ℝ)..1,
        ((Complex.log (r : ℂ)) ^ 2 * Complex.log (1 - I * (r : ℂ)) / (1 - I * (r : ℂ))).im) =
      ∫ θ in (0 : ℝ)..Real.pi / 2, (I * Complex.exp (I * θ) *
        ((Complex.log (Complex.exp (I * θ))) ^ 2 *
          Complex.log (1 - I * Complex.exp (I * θ)) / (1 - I * Complex.exp (I * θ)))).im) := by
  have hlog_diff : DifferentiableOn ℂ Complex.log Complex.slitPlane := fun z hz ↦
    ((hasDerivAt_id z).clog hz).differentiableAt.differentiableWithinAt
  have hlog_cont : ContinuousOn Complex.log Complex.slitPlane := hlog_diff.continuousOn
  let G : ℂ → ℂ := fun z ↦ (Complex.log z) ^ 2 * Complex.log (1 - I * z) / (1 - I * z)
  let U : Set ℂ := Complex.slitPlane ∩ {z : ℂ | 1 - I * z ∈ Complex.slitPlane}
  have hU : IsOpen U :=
    Complex.isOpen_slitPlane.inter (Complex.isOpen_slitPlane.preimage (by fun_prop))
  have hG_diff : DifferentiableOn ℂ G U :=
    (((hlog_diff.mono fun _ (hz : _ ∈ U) ↦ hz.1).pow 2).mul
      (hlog_diff.comp (by fun_prop) fun _ (hz : _ ∈ U) ↦ hz.2)).div
      (by fun_prop) fun _ (hz : _ ∈ U) ↦ Complex.slitPlane_ne_zero hz.2
  have hU_sub : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      (r : ℂ) * Complex.exp (I * θ) ∈ U := fun r hr θ hθ ↦
    ⟨mem_slitPlane_of_polar hr.1 hθ, one_sub_I_mul_mem_slitPlane_of_polar hr.1 hr.2⟩
  have hU_arc : ∀ r ∈ Icc (1 / 2 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      (r : ℂ) * Complex.exp (I * θ) ∈ U := fun r hr θ hθ ↦ by
    refine ⟨mem_slitPlane_of_polar (by linarith [hr.1]) hθ, Or.inl ?_⟩
    rw [Complex.sub_re, Complex.one_re, Complex.I_mul_re, polar_im]
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
    nlinarith [hr.1]
  have hG_re_int : IntervalIntegrable (fun r : ℝ ↦ G (r : ℂ)) volume 0 1 := by
    have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ G (r : ℂ)) (volume.restrict (uIoc 0 1)) := by
      rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ((((hlog_cont.comp (by fun_prop : Continuous fun r : ℝ ↦ (r : ℂ)).continuousOn
        fun r (hr : r ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (by simp [hr.1])).pow 2).mul
        (hlog_cont.comp (by fun_prop : Continuous fun r : ℝ ↦ 1 - I * (r : ℂ)).continuousOn
          fun r _ ↦ Or.inl (by simp))).div
        (by fun_prop : Continuous fun r : ℝ ↦ 1 - I * (r : ℂ)).continuousOn
        fun r _ h ↦ by have := congrArg Complex.re h; simp at this
      ).aestronglyMeasurable measurableSet_Ioo
    refine ((intervalIntegrable_abs_log_pow 2).const_mul (Real.log 2 / 2 + Real.pi / 2)).mono_fun'
      hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    rw [uIoc_of_le zero_le_one] at hr
    have h1r : 1 ≤ ‖1 - I * (r : ℂ)‖ := by
      have hsq : 1 ≤ ‖1 - I * (r : ℂ)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
      nlinarith [norm_nonneg (1 - I * (r : ℂ))]
    have hlog_b : ‖Complex.log (1 - I * (r : ℂ))‖ ≤ Real.log 2 / 2 + Real.pi / 2 := by
      rw [complex_log_one_sub_I_mul hr.1]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg
          (Real.log_nonneg (by nlinarith [hr.1])) zero_le_two), norm_mul, Complex.norm_real,
        Real.norm_of_nonpos (neg_nonpos.mpr (Real.arctan_pos.mpr hr.1).le), neg_neg,
        Complex.norm_I, mul_one]
      have hl : Real.log (1 + r ^ 2) ≤ Real.log 2 :=
        Real.log_le_log (by positivity) (by nlinarith [hr.1, hr.2])
      linarith [Real.arctan_lt_pi_div_two r]
    dsimp only [G]
    rw [norm_div, norm_mul, norm_pow, ← Complex.ofReal_log hr.1.le, Complex.norm_real,
      Real.norm_eq_abs]
    exact (div_le_self (by positivity) h1r).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hlog_b (by positivity))
  have hG_im_int : IntervalIntegrable (fun r : ℝ ↦ G (I * (r : ℂ))) volume 0 1 := by
    have hmeas :
        AEStronglyMeasurable (fun r : ℝ ↦ G (I * (r : ℂ))) (volume.restrict (uIoc 0 1)) := by
      rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ((((hlog_cont.comp (by fun_prop : Continuous fun r : ℝ ↦ I * (r : ℂ)).continuousOn
        fun r (hr : r ∈ Ioo (0 : ℝ) 1) ↦ Or.inr (by simp [hr.1.ne'])).pow 2).mul
        (hlog_cont.comp (by fun_prop : Continuous fun r : ℝ ↦ 1 - I * (I * (r : ℂ))).continuousOn
          fun r (hr : r ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (by simp; linarith [hr.1]))).div
        (by fun_prop : Continuous fun r : ℝ ↦ 1 - I * (I * (r : ℂ))).continuousOn
        fun r (hr : r ∈ Ioo (0 : ℝ) 1) h ↦ by
          have := congrArg Complex.re h; simp at this; linarith [hr.1]
      ).aestronglyMeasurable measurableSet_Ioo
    refine (((intervalIntegrable_abs_log_pow 2).add
      (intervalIntegrable_const (c := (Real.pi / 2) ^ 2))).const_mul (4 * Real.log 2)).mono_fun'
      hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    rw [uIoc_of_le zero_le_one] at hr
    have hir := complex_log_I_mul_of_pos hr.1
    have h1r : 1 - I * (I * (r : ℂ)) = ((1 + r : ℝ) : ℂ) := by
      rw [← mul_assoc, Complex.I_mul_I]; push_cast; ring
    have hlog1r : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith [hr.1])
    have hn_ir : ‖Complex.log (I * (r : ℂ))‖ ≤ |Real.log r| + Real.pi / 2 := by
      rw [hir]; refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [Real.pi_pos]), Complex.norm_I, mul_one]
    have hpow_le :
        (|Real.log r| + Real.pi / 2) ^ 2 ≤ 4 * (|Real.log r| ^ 2 + (Real.pi / 2) ^ 2) := by
      nlinarith [sq_nonneg (|Real.log r| - Real.pi / 2)]
    dsimp only [G]
    rw [h1r, ← Complex.ofReal_log (by linarith [hr.1] : 0 ≤ 1 + r), norm_div, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hlog1r,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1] : 0 ≤ 1 + r)]
    refine (div_le_self (by positivity) (by linarith [hr.1])).trans ?_
    have hmul := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn_ir 2 |>.trans hpow_le)
      (Real.log_le_log (by linarith [hr.1] : (0 : ℝ) < 1 + r) (by linarith [hr.2] : 1 + r ≤ 2))
      hlog1r (by positivity)
    linarith [show 4 * (|Real.log r| ^ 2 + (Real.pi / 2) ^ 2) * Real.log 2 =
      4 * Real.log 2 * (|Real.log r| ^ 2 + (Real.pi / 2) ^ 2) by ring]
  have hδ : Tendsto (fun δ : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi / 2,
      (δ : ℂ) * Complex.exp (I * θ) * G ((δ : ℂ) * Complex.exp (I * θ))) (𝓝[>] 0) (𝓝 0) := by
    have hb0 : Tendsto (fun δ : ℝ ↦ 4 * (-(δ * Real.log δ) + δ * (Real.pi / 2)) ^ 2 *
        (Real.pi / 2)) (𝓝[>] 0) (𝓝 0) := by
      have hlin : Tendsto (fun δ : ℝ ↦ δ * (Real.pi / 2)) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((by fun_prop : Continuous fun δ : ℝ ↦ δ * (Real.pi / 2)).continuousAt
          (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds)
      have hp : Tendsto (fun δ : ℝ ↦ (-(δ * Real.log δ) + δ * (Real.pi / 2)) ^ 2)
          (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_mul_log_nhdsGT_zero.neg.add hlin).pow 2
      simpa using (tendsto_const_nhds.mul hp).mul tendsto_const_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hb0 (by filter_upwards with _; exact norm_nonneg _) ?_)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
    have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
    refine (intervalIntegral.norm_integral_le_integral_norm hpi2).trans
      ((intervalIntegral.integral_mono_on hpi2 ?_
        (intervalIntegrable_const (c := 4 * (-(δ * Real.log δ) + δ * (Real.pi / 2)) ^ 2))
        ?_).trans_eq ?_)
    · refine ContinuousOn.intervalIntegrable (ContinuousOn.norm ?_)
      refine (by fun_prop : Continuous fun θ : ℝ ↦ (δ : ℂ) * Complex.exp (I * θ)
        ).continuousOn.mul (hG_diff.continuousOn.comp (by fun_prop) fun θ hθ ↦
        hU_sub δ ⟨hδ.1, by linarith [hδ.2]⟩ θ (by rw [uIcc_of_le hpi2] at hθ; exact hθ))
    · intro θ hθ
      have hzn : ‖(δ : ℂ) * Complex.exp (I * θ)‖ = δ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.1.le, mul_comm I,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hiz : ‖-I * ((δ : ℂ) * Complex.exp (I * θ))‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, hzn]; exact hδ.2.le
      have hden : 1 / 2 ≤ ‖1 - I * ((δ : ℂ) * Complex.exp (I * θ))‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) (I * ((δ : ℂ) * Complex.exp (I * θ)))
        rw [norm_one, norm_mul, Complex.norm_I, one_mul, hzn] at h1; linarith [hδ.2]
      have hlog1 := norm_complex_log_polar_le hδ.1 (by linarith [hδ.2]) hθ
      have hlog2 := (norm_log_one_add_le_two_mul_norm hiz).trans_eq (by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, hzn])
      dsimp only [G]
      rw [norm_mul, norm_div, hzn, norm_mul, norm_pow,
        show 1 - I * ((δ : ℂ) * Complex.exp (I * θ)) =
          1 + (-I * ((δ : ℂ) * Complex.exp (I * θ))) by ring]
      rw [show 1 - I * ((δ : ℂ) * Complex.exp (I * θ)) =
        1 + (-I * ((δ : ℂ) * Complex.exp (I * θ))) by ring] at hden
      have hquot : ‖Complex.log (1 + -I * ((δ : ℂ) * Complex.exp (I * θ)))‖ /
          ‖1 + -I * ((δ : ℂ) * Complex.exp (I * θ))‖ ≤ 4 * δ :=
        (div_le_div₀ (mul_nonneg zero_le_two hδ.1.le) hlog2 (by linarith : (0 : ℝ) < 1 / 2)
          hden).trans_eq (by ring)
      calc δ * (‖Complex.log ((δ : ℂ) * Complex.exp (I * θ))‖ ^ 2 *
            ‖Complex.log (1 + -I * ((δ : ℂ) * Complex.exp (I * θ)))‖ /
            ‖1 + -I * ((δ : ℂ) * Complex.exp (I * θ))‖)
          = (δ * (‖Complex.log (1 + -I * ((δ : ℂ) * Complex.exp (I * θ)))‖ /
              ‖1 + -I * ((δ : ℂ) * Complex.exp (I * θ))‖)) *
              ‖Complex.log ((δ : ℂ) * Complex.exp (I * θ))‖ ^ 2 := by ring
        _ ≤ (δ * (4 * δ)) * (-Real.log δ + Real.pi / 2) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hquot hδ.1.le)
              (pow_le_pow_left₀ (norm_nonneg _) hlog1 2) (sq_nonneg _)
              (mul_nonneg hδ.1.le (mul_nonneg zero_le_four hδ.1.le))
        _ = 4 * (-(δ * Real.log δ) + δ * (Real.pi / 2)) ^ 2 := by ring
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm (Real.pi / 2)]
  let S : Set (ℝ × ℝ) := Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) (Real.pi / 2)
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      I * (p.1 : ℂ) * Complex.exp (I * p.2) * G ((p.1 : ℂ) * Complex.exp (I * p.2))) S :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ I * (p.1 : ℂ) * Complex.exp (I * p.2)
      ).continuousOn.mul (hG_diff.continuousOn.comp (by fun_prop) fun p hp ↦
      hU_arc p.1 hp.1 p.2 hp.2)
  have hR : Tendsto (fun R : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi / 2,
      I * (R : ℂ) * Complex.exp (I * θ) * G ((R : ℂ) * Complex.exp (I * θ))) (𝓝[<] 1)
      (𝓝 (∫ θ in (0 : ℝ)..Real.pi / 2,
        I * Complex.exp (I * θ) * G (Complex.exp (I * θ)))) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hH_cont
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with R hRmem
      have hc : ContinuousOn (fun θ : ℝ ↦
          I * (R : ℂ) * Complex.exp (I * θ) * G ((R : ℂ) * Complex.exp (I * θ)))
          (Icc (0 : ℝ) (Real.pi / 2)) :=
        ((by fun_prop : Continuous fun θ : ℝ ↦
          I * (R : ℂ) * Complex.exp (I * θ)).continuousOn.mul
          (hG_diff.continuousOn.comp (by fun_prop) fun θ hθ ↦
            hU_sub R ⟨by linarith [hRmem.1], hRmem.2⟩ θ hθ))
      rw [uIoc_of_le (by positivity)]
      exact (hc.intervalIntegrable_of_Icc (by positivity)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with R hRmem
      filter_upwards with θ hθ; rw [uIoc_of_le (by positivity)] at hθ
      exact hC (R, θ) ⟨⟨hRmem.1.le, hRmem.2.le⟩, ⟨hθ.1.le, hθ.2⟩⟩
    · filter_upwards with θ hθ; rw [uIoc_of_le (by positivity)] at hθ
      have hc := (hH_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun R (hR : R ∈ Icc (1 / 2 : ℝ) 1) ↦ ⟨hR, ⟨hθ.1.le, hθ.2⟩⟩) 1 ⟨by norm_num, le_rfl⟩
      simpa [Function.comp_def] using hc.tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset
          (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)) Ioo_subset_Icc_self))
  have harc_int : IntervalIntegrable
      (fun θ : ℝ ↦ I * Complex.exp (I * θ) * G (Complex.exp (I * θ))) volume 0 (Real.pi / 2) :=
    (((by fun_prop : Continuous fun θ : ℝ ↦ I * Complex.exp (I * θ)).continuousOn.mul
      (hG_diff.continuousOn.comp (by fun_prop) fun θ hθ ↦ by
        simpa using hU_arc 1 ⟨by norm_num, le_rfl⟩ θ hθ)).intervalIntegrable_of_Icc (by positivity))
  have hsec := sector_radial_integral_sub_eq_arc hU hG_diff hU_sub hG_re_int hG_im_int hδ hR
  refine ⟨?_, ?_⟩
  · have hre := congrArg Complex.re hsec
    rw [Complex.sub_re, ← Complex.reCLM_apply, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm hG_re_int,
      ← Complex.reCLM.intervalIntegral_comp_comm (hG_im_int.const_mul I),
      ← Complex.reCLM.intervalIntegral_comp_comm harc_int] at hre
    simpa only [Complex.reCLM_apply] using hre
  · have him := congrArg Complex.im hsec
    rw [Complex.sub_im, ← Complex.imCLM_apply, ← Complex.imCLM_apply, ← Complex.imCLM_apply,
      ← Complex.imCLM.intervalIntegral_comp_comm hG_re_int,
      ← Complex.imCLM.intervalIntegral_comp_comm (hG_im_int.const_mul I),
      ← Complex.imCLM.intervalIntegral_comp_comm harc_int] at him
    simpa only [Complex.imCLM_apply] using him

end RadialAndAngularBase

end Papers.arxiv_2308_01583
