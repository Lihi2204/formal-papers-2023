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
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Papers.arxiv_2308_01583.LogIntegrals
import Papers.arxiv_2308_01583.PolylogBase

/-!
# Unit-Interval $x \log x \arctan x / (1 + x^2)$ Integral and Quarter-Sector Helpers

Closed-form evaluation of the unit-interval integral
$\int_0^1 \frac{x \log x \arctan x}{1 + x^2}\,dx$ from Section 2 of Xiaoyu Liu and Xinhua Xiong,
*Values and recurrence relations for integrals of powers of arctan and logarithm and associated
Euler-like sums* (`1-6.05.tex`, `arXiv:2308.01583v1`, line 340;
public-domain dedication `CC0 1.0`), together with reusable quarter-sector and trigonometric
integration helpers:

* `integral_mul_log_mul_arctan_div_one_add_sq` (line 340):
  $\int_0^1 \frac{x \log x \arctan x}{1 + x^2}\,dx =
  \frac{1}{96}\bigl(3\pi^3 + 6\pi (\log 2)^2 - 192\,W(3)\bigr)$.

## Main declarations

- `Papers.arxiv_2308_01583.integral_mul_log_mul_arctan_div_one_add_sq`.
- Exposed helper theorems:
  `Papers.arxiv_2308_01583.tendsto_mul_log_nhdsGT_zero`,
  `Papers.arxiv_2308_01583.log_one_add_bounds`,
  `Papers.arxiv_2308_01583.intervalIntegrable_log_two_mul_sin`,
  `Papers.arxiv_2308_01583.intervalIntegrable_log_two_mul_cos`,
  `Papers.arxiv_2308_01583.integral_zero_pi_div_two_cos_eq_sin`,
  `Papers.arxiv_2308_01583.intervalIntegrable_abs_log_pow`,
  `Papers.arxiv_2308_01583.sector_quarter_log_pow_mul_log_one_sub_I_mul`,
  `Papers.arxiv_2308_01583.integral_zero_one_div_one_add_sq_eq_tan`,
  `Papers.arxiv_2308_01583.integral_log_sin_mul_log_cos_zero_pi_div_four`,
  `Papers.arxiv_2308_01583.integral_log_two_mul_cos_sq_zero_pi_div_four`.

## Source correspondence

- `1-6.05.tex` (`arXiv:2308.01583v1`), Section 2:
  - Line 340: `integral_mul_log_mul_arctan_div_one_add_sq`.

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

/-! ### Shared Complex and Quarter-Sector Analytic Helpers -/

section Helpers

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

private lemma complex_log_one_sub_I_mul {x : ℝ} (hx : 0 < x) : Complex.log (1 - I * (x : ℂ)) =
    ((Real.log (1 + x ^ 2) / 2 : ℝ) : ℂ) + ((-arctan x : ℝ) : ℂ) * I := by
  have h1 : 1 - I * (x : ℂ) = starRingEnd ℂ (1 + I * (x : ℂ)) := by apply Complex.ext <;> simp
  have hslit : 1 + I * (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
  rw [h1, Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hslit), complex_log_one_add_I_mul hx,
    map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

private lemma polar_re {r θ : ℝ} : ((r : ℂ) * Complex.exp (I * θ)).re = r * Real.cos θ := by
  rw [mul_comm I, Complex.exp_ofReal_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]; ring

private lemma polar_im {r θ : ℝ} : ((r : ℂ) * Complex.exp (I * θ)).im = r * Real.sin θ := by
  rw [mul_comm I, Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]; ring

private lemma mem_slitPlane_of_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    (r : ℂ) * Complex.exp (I * θ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, polar_re, polar_im]
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · right; rw [Real.sin_pi_div_two, mul_one]; exact hr.ne'
  · left; exact mul_pos hr (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith⟩)

private lemma one_add_mem_slitPlane_of_polar {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    1 + (r : ℂ) * Complex.exp (I * θ) ∈ Complex.slitPlane := by
  refine Or.inl ?_
  rw [Complex.add_re, Complex.one_re, polar_re]
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  nlinarith

private lemma one_add_I_mul_mem_slitPlane_of_polar {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    1 + I * ((r : ℂ) * Complex.exp (I * θ)) ∈ Complex.slitPlane := by
  refine Or.inl ?_
  rw [Complex.add_re, Complex.one_re, Complex.I_mul_re, polar_im]
  have habs : |r * Real.sin θ| ≤ r := by
    rw [abs_mul, abs_of_pos hr]; exact mul_le_of_le_one_right hr.le (Real.abs_sin_le_one θ)
  linarith [abs_le.mp habs]

private lemma one_sub_I_mul_mem_slitPlane_of_polar {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    1 - I * ((r : ℂ) * Complex.exp (I * θ)) ∈ Complex.slitPlane := by
  refine Or.inl ?_
  rw [Complex.sub_re, Complex.one_re, Complex.I_mul_re, polar_im]
  have habs : |r * Real.sin θ| ≤ r := by
    rw [abs_mul, abs_of_pos hr]; exact mul_le_of_le_one_right hr.le (Real.abs_sin_le_one θ)
  linarith [abs_le.mp habs]

private lemma one_add_sq_mem_slitPlane_of_polar {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    1 + ((r : ℂ) * Complex.exp (I * θ)) ^ 2 ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have hnorm : ‖((r : ℂ) * Complex.exp (I * θ)) ^ 2‖ < 1 := by
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    nlinarith
  have hre := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hnorm)).1
  rw [Complex.add_re, Complex.one_re]; linarith

private lemma complex_log_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    Complex.log ((r : ℂ) * Complex.exp (I * θ)) = (Real.log r : ℂ) + (θ : ℂ) * I :=
  complex_log_of_re_im hr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    polar_re polar_im

private lemma complex_log_one_add_exp_I_mul {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    Complex.log (1 + Complex.exp (I * θ)) =
      (Real.log (2 * Real.cos (θ / 2)) : ℂ) + ((θ / 2 : ℝ) : ℂ) * I := by
  have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  refine complex_log_of_re_im (by positivity)
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩ ?_ ?_
  · rw [Complex.add_re, Complex.one_re, mul_comm I, Complex.exp_ofReal_mul_I_re]
    have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; linarith
  · rw [Complex.add_im, Complex.one_im, mul_comm I, Complex.exp_ofReal_mul_I_im]
    have h := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; linarith

private lemma complex_log_one_sub_I_mul_exp_I_mul {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    Complex.log (1 - I * Complex.exp (I * θ)) =
      (Real.log (2 * Real.cos (Real.pi / 4 - θ / 2)) : ℂ) +
        ((-(Real.pi / 4 - θ / 2) : ℝ) : ℂ) * I := by
  have hu1 : 0 < Real.pi / 4 - θ / 2 := by linarith [hθ.2]
  have hu2 : Real.pi / 4 - θ / 2 < Real.pi / 4 := by linarith [hθ.1]
  have hcos : 0 < Real.cos (Real.pi / 4 - θ / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hu1, Real.pi_pos], by linarith [hu2, Real.pi_pos]⟩
  refine complex_log_of_re_im (by positivity)
    ⟨by linarith [hu2, Real.pi_pos], by linarith [hu1, Real.pi_pos]⟩ ?_ ?_
  · rw [Complex.sub_re, Complex.one_re, Complex.I_mul_re, mul_comm I, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg]
    have h1 := Real.cos_two_mul (Real.pi / 4 - θ / 2)
    have h2 : Real.cos (2 * (Real.pi / 4 - θ / 2)) = Real.sin θ := by
      rw [show 2 * (Real.pi / 4 - θ / 2) = Real.pi / 2 - θ by ring, Real.cos_pi_div_two_sub]
    linarith
  · rw [Complex.sub_im, Complex.one_im, Complex.I_mul_im, mul_comm I, Complex.exp_ofReal_mul_I_re,
      Real.sin_neg]
    have h1 := Real.sin_two_mul (Real.pi / 4 - θ / 2)
    have h2 : Real.sin (2 * (Real.pi / 4 - θ / 2)) = Real.cos θ := by
      rw [show 2 * (Real.pi / 4 - θ / 2) = Real.pi / 2 - θ by ring, Real.sin_pi_div_two_sub]
    linarith

private lemma I_mul_exp_div_one_sub_I_mul_exp {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    I * Complex.exp (I * θ) / (1 - I * Complex.exp (I * θ)) =
      ((-1 / 2 : ℝ) : ℂ) + ((1 / 2 * Real.tan (Real.pi / 4 - θ / 2) : ℝ) : ℂ) * I := by
  have hu1 : 0 < Real.pi / 4 - θ / 2 := by linarith [hθ.2]
  have hu2 : Real.pi / 4 - θ / 2 < Real.pi / 4 := by linarith [hθ.1]
  have hcos : Real.cos (Real.pi / 4 - θ / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hu1, Real.pi_pos], by linarith [hu2, Real.pi_pos]⟩).ne'
  have hsin_eq : Real.sin θ = 1 - 2 * Real.sin (Real.pi / 4 - θ / 2) ^ 2 := by
    rw [show Real.sin θ = Real.cos (2 * (Real.pi / 4 - θ / 2)) by
      rw [show 2 * (Real.pi / 4 - θ / 2) = Real.pi / 2 - θ by ring, Real.cos_pi_div_two_sub],
      Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 4 - θ / 2)]
  have hcos_eq : Real.cos θ = 2 * Real.sin (Real.pi / 4 - θ / 2) *
      Real.cos (Real.pi / 4 - θ / 2) := by
    rw [show Real.cos θ = Real.sin (2 * (Real.pi / 4 - θ / 2)) by
      rw [show 2 * (Real.pi / 4 - θ / 2) = Real.pi / 2 - θ by ring, Real.sin_pi_div_two_sub],
      Real.sin_two_mul]
  have hden : 1 - I * Complex.exp (I * θ) ≠ 0 := by
    intro h; have := congrArg Complex.re h
    rw [Complex.sub_re, Complex.one_re, Complex.I_mul_re, mul_comm I, Complex.exp_ofReal_mul_I_im,
      Complex.zero_re, hsin_eq] at this
    have hcos2 : 0 < Real.cos (Real.pi / 4 - θ / 2) ^ 2 := sq_pos_of_ne_zero hcos
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 4 - θ / 2)]
  rw [div_eq_iff hden, mul_comm I (θ : ℂ), Complex.exp_ofReal_mul_I, hsin_eq, hcos_eq,
    Real.tan_eq_sin_div_cos]
  set s := Real.sin (Real.pi / 4 - θ / 2)
  set c := Real.cos (Real.pi / 4 - θ / 2)
  have h1 : I * (((2 * s * c : ℝ) : ℂ) + ((1 - 2 * s ^ 2 : ℝ) : ℂ) * I) =
      ((-(1 - 2 * s ^ 2) : ℝ) : ℂ) + ((2 * s * c : ℝ) : ℂ) * I := by
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
  rw [h1,
    show 1 - (((-(1 - 2 * s ^ 2) : ℝ) : ℂ) + ((2 * s * c : ℝ) : ℂ) * I) =
      ((2 - 2 * s ^ 2 : ℝ) : ℂ) + ((-(2 * s * c) : ℝ) : ℂ) * I by
      apply Complex.ext <;>
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring,
    complex_add_mul_I_mul]
  have hpy : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (Real.pi / 4 - θ / 2)
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linear_combination hpy
  apply Complex.ext
  · rw [complex_add_mul_I_re, complex_add_mul_I_re]; field_simp [hcos]; ring
  · rw [complex_add_mul_I_im, complex_add_mul_I_im]; field_simp [hcos]; rw [hc2]; ring

/-- Limit $\lim_{t \to 0^+} t \log t = 0$. -/
theorem tendsto_mul_log_nhdsGT_zero : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) :=
  ((Continuous.continuousAt Real.continuous_mul_log (x := 0)).mono_left nhdsWithin_le_nhds).trans_eq
    (congrArg 𝓝 (zero_mul _))

/-- Elementary bounds $0 \le \log(1 + x) \le x$ for $x \ge 0$. -/
theorem log_one_add_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x :=
  ⟨Real.log_nonneg (by linarith),
    by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]⟩

private lemma norm_log_one_add_le_two_mul_norm {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z)‖ ≤ 2 * ‖z‖ := by
  have htz_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * z‖ ≤ 1 / 2 := fun t ht ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left hz ht.1).trans (by linarith [ht.2])
  have hden_ge : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ ‖1 + (t : ℂ) * z‖ := fun t ht ↦ by
    have h1 := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * z))
    rw [sub_neg_eq_add, norm_one, norm_neg] at h1
    linarith [htz_le t ht]
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1, ‖(1 + (t : ℂ) * z)⁻¹ * z‖ ≤ 2 * ‖z‖ := fun t ht ↦ by
    rw [norm_mul, norm_inv]
    exact mul_le_mul_of_nonneg_right
      (((inv_le_inv₀ (by linarith [hden_ge t ht]) (by norm_num)).mpr (hden_ge t ht)).trans_eq
        (by norm_num))
      (norm_nonneg z)
  have hftc : Complex.log (1 + z) = ∫ t in (0 : ℝ)..1, (1 + (t : ℂ) * z)⁻¹ * z := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Complex.log (1 + (s : ℂ) * z)) ((1 + (t : ℂ) * z)⁻¹ * z) t := by
      intro t ht; rw [uIcc_of_le zero_le_one] at ht
      have hsl : 1 + (t : ℂ) * z ∈ Complex.slitPlane := Or.inl (by
        have hre := (abs_le.mp ((Complex.abs_re_le_norm ((t : ℂ) * z)).trans (htz_le t ht))).1
        rw [Complex.add_re, Complex.one_re]; linarith)
      have hl : HasDerivAt (fun s : ℝ ↦ 1 + (s : ℂ) * z) z t := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const z).const_add (1 : ℂ)
      exact (hl.clog_real hsl).congr_deriv (by ring)
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 + (t : ℂ) * z)⁻¹ * z) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      refine (ContinuousOn.inv₀ (continuousOn_const.add
        (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) fun t ht heq ↦ ?_).mul
        continuousOn_const
      simp only [Pi.add_apply, Pi.mul_apply] at heq
      have h0 := hden_ge t ht; rw [heq, norm_zero] at h0; linarith
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.log_one, sub_zero] at h
    exact h.symm
  rw [hftc]
  calc
    ‖∫ t in (0 : ℝ)..1, (1 + (t : ℂ) * z)⁻¹ * z‖
      ≤ ∫ t in (0 : ℝ)..1, ‖(1 + (t : ℂ) * z)⁻¹ * z‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, 2 * ‖z‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const hpath
        have hcont_norm : ContinuousOn (fun t : ℝ ↦ ‖(1 + (t : ℂ) * z)⁻¹ * z‖) (uIcc 0 1) := by
          rw [uIcc_of_le zero_le_one]
          refine ((ContinuousOn.inv₀ (continuousOn_const.add
            (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) fun t ht heq ↦ ?_).mul
            continuousOn_const).norm
          simp only [Pi.add_apply, Pi.mul_apply] at heq
          have h0 := hden_ge t ht; rw [heq, norm_zero] at h0; linarith
        exact hcont_norm.intervalIntegrable
    _ = 2 * ‖z‖ := by simp

private lemma norm_complex_log_polar_le {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    ‖Complex.log ((r : ℂ) * Complex.exp (I * θ))‖ ≤ -Real.log r + Real.pi / 2 := by
  rw [complex_log_polar hr0 hθ]
  calc
    ‖(Real.log r : ℂ) + (θ : ℂ) * I‖ ≤ ‖(Real.log r : ℂ)‖ + ‖(θ : ℂ) * I‖ := norm_add_le _ _
    _ = -Real.log r + θ := by
      rw [Complex.norm_real, Real.norm_of_nonpos (Real.log_nonpos hr0.le hr1), norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hθ.1, Complex.norm_I, mul_one]
    _ ≤ -Real.log r + Real.pi / 2 := by linarith [hθ.2]

/-- Interval integrability of $u^k (\log(2 \sin u))^m$ on $[a, b] \subseteq [0, \pi]$. -/
theorem intervalIntegrable_log_two_mul_sin (m k : ℕ) {a b : ℝ}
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

private lemma sector_radial_integral_sub_eq_arc_of_compact {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF_diff : DifferentiableOn ℂ F U)
    (hU_sub : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      (r : ℂ) * Complex.exp (I * θ) ∈ U)
    (hU_arc : ∀ r ∈ Icc (1 / 2 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      (r : ℂ) * Complex.exp (I * θ) ∈ U)
    (hF_re_int : IntervalIntegrable (fun r : ℝ ↦ F (r : ℂ)) volume 0 1)
    (hF_im_int : IntervalIntegrable (fun r : ℝ ↦ F (I * (r : ℂ))) volume 0 1)
    (hδ : Tendsto (fun δ : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi / 2,
      (δ : ℂ) * Complex.exp (I * θ) * F ((δ : ℂ) * Complex.exp (I * θ))) (𝓝[>] 0) (𝓝 0)) :
    (∫ r in (0 : ℝ)..1, I * F (I * (r : ℂ))) - (∫ r in (0 : ℝ)..1, F (r : ℂ)) =
      ∫ θ in (0 : ℝ)..Real.pi / 2, I * Complex.exp (I * θ) * F (Complex.exp (I * θ)) := by
  let S : Set (ℝ × ℝ) := Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) (Real.pi / 2)
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      I * (p.1 : ℂ) * Complex.exp (I * p.2) * F ((p.1 : ℂ) * Complex.exp (I * p.2))) S :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ I * (p.1 : ℂ) * Complex.exp (I * p.2)
      ).continuousOn.mul (hF_diff.continuousOn.comp (by fun_prop) fun p hp ↦
      hU_arc p.1 hp.1 p.2 hp.2)
  have hR : Tendsto (fun R : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi / 2,
      I * (R : ℂ) * Complex.exp (I * θ) * F ((R : ℂ) * Complex.exp (I * θ))) (𝓝[<] 1)
      (𝓝 (∫ θ in (0 : ℝ)..Real.pi / 2,
        I * Complex.exp (I * θ) * F (Complex.exp (I * θ)))) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hH_cont
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with R hRmem
      have hc : ContinuousOn (fun θ : ℝ ↦
          I * (R : ℂ) * Complex.exp (I * θ) * F ((R : ℂ) * Complex.exp (I * θ)))
          (Icc (0 : ℝ) (Real.pi / 2)) :=
        ((by fun_prop : Continuous fun θ : ℝ ↦
          I * (R : ℂ) * Complex.exp (I * θ)).continuousOn.mul
          (hF_diff.continuousOn.comp (by fun_prop) fun θ hθ ↦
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
  exact sector_radial_integral_sub_eq_arc hU hF_diff hU_sub hF_re_int hF_im_int hδ hR

private lemma sector_quarter_re {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF_diff : DifferentiableOn ℂ F U)
    (hU_sub : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      (r : ℂ) * Complex.exp (I * θ) ∈ U)
    (hU_arc : ∀ r ∈ Icc (1 / 2 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      (r : ℂ) * Complex.exp (I * θ) ∈ U)
    (hF_re_int : IntervalIntegrable (fun r : ℝ ↦ F (r : ℂ)) volume 0 1)
    (hF_im_int : IntervalIntegrable (fun r : ℝ ↦ F (I * (r : ℂ))) volume 0 1)
    (hδ : Tendsto (fun δ : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi / 2,
      (δ : ℂ) * Complex.exp (I * θ) * F ((δ : ℂ) * Complex.exp (I * θ))) (𝓝[>] 0) (𝓝 0)) :
    (∫ r in (0 : ℝ)..1, (I * F (I * (r : ℂ))).re) - (∫ r in (0 : ℝ)..1, (F (r : ℂ)).re) =
      ∫ θ in (0 : ℝ)..Real.pi / 2, (I * Complex.exp (I * θ) * F (Complex.exp (I * θ))).re := by
  have harc_int : IntervalIntegrable
      (fun θ : ℝ ↦ I * Complex.exp (I * θ) * F (Complex.exp (I * θ))) volume 0 (Real.pi / 2) := by
    have hc : ContinuousOn (fun θ : ℝ ↦
        I * Complex.exp (I * θ) * F (Complex.exp (I * θ))) (Icc (0 : ℝ) (Real.pi / 2)) :=
      ((by fun_prop : Continuous fun θ : ℝ ↦ I * Complex.exp (I * θ)).continuousOn.mul
        (hF_diff.continuousOn.comp (by fun_prop) fun θ hθ ↦ by
          simpa using hU_arc 1 ⟨by norm_num, le_rfl⟩ θ hθ))
    exact hc.intervalIntegrable_of_Icc (by positivity)
  have hsec := congrArg Complex.re (sector_radial_integral_sub_eq_arc_of_compact
    hU hF_diff hU_sub hU_arc hF_re_int hF_im_int hδ)
  rw [Complex.sub_re, ← Complex.reCLM_apply, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
    ← Complex.reCLM.intervalIntegral_comp_comm hF_re_int,
    ← Complex.reCLM.intervalIntegral_comp_comm (hF_im_int.const_mul I),
    ← Complex.reCLM.intervalIntegral_comp_comm harc_int] at hsec
  simpa only [Complex.reCLM_apply] using hsec

private lemma sector_quarter_im {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF_diff : DifferentiableOn ℂ F U)
    (hU_sub : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      (r : ℂ) * Complex.exp (I * θ) ∈ U)
    (hU_arc : ∀ r ∈ Icc (1 / 2 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      (r : ℂ) * Complex.exp (I * θ) ∈ U)
    (hF_re_int : IntervalIntegrable (fun r : ℝ ↦ F (r : ℂ)) volume 0 1)
    (hF_im_int : IntervalIntegrable (fun r : ℝ ↦ F (I * (r : ℂ))) volume 0 1)
    (hδ : Tendsto (fun δ : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi / 2,
      (δ : ℂ) * Complex.exp (I * θ) * F ((δ : ℂ) * Complex.exp (I * θ))) (𝓝[>] 0) (𝓝 0)) :
    (∫ r in (0 : ℝ)..1, (I * F (I * (r : ℂ))).im) - (∫ r in (0 : ℝ)..1, (F (r : ℂ)).im) =
      ∫ θ in (0 : ℝ)..Real.pi / 2, (I * Complex.exp (I * θ) * F (Complex.exp (I * θ))).im := by
  have harc_int : IntervalIntegrable
      (fun θ : ℝ ↦ I * Complex.exp (I * θ) * F (Complex.exp (I * θ))) volume 0 (Real.pi / 2) := by
    have hc : ContinuousOn (fun θ : ℝ ↦
        I * Complex.exp (I * θ) * F (Complex.exp (I * θ))) (Icc (0 : ℝ) (Real.pi / 2)) :=
      ((by fun_prop : Continuous fun θ : ℝ ↦ I * Complex.exp (I * θ)).continuousOn.mul
        (hF_diff.continuousOn.comp (by fun_prop) fun θ hθ ↦ by
          simpa using hU_arc 1 ⟨by norm_num, le_rfl⟩ θ hθ))
    exact hc.intervalIntegrable_of_Icc (by positivity)
  have hsec := congrArg Complex.im (sector_radial_integral_sub_eq_arc_of_compact
    hU hF_diff hU_sub hU_arc hF_re_int hF_im_int hδ)
  rw [Complex.sub_im, ← Complex.imCLM_apply, ← Complex.imCLM_apply, ← Complex.imCLM_apply,
    ← Complex.imCLM.intervalIntegral_comp_comm hF_re_int,
    ← Complex.imCLM.intervalIntegral_comp_comm (hF_im_int.const_mul I),
    ← Complex.imCLM.intervalIntegral_comp_comm harc_int] at hsec
  simpa only [Complex.imCLM_apply] using hsec

/-- Interval integrability of $u^k (\log(2 \cos u))^m$ on $[a, b] \subseteq [0, \pi / 2]$. -/
theorem intervalIntegrable_log_two_mul_cos (m k : ℕ) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ Real.pi / 2) (hb0 : 0 ≤ b) (hb1 : b ≤ Real.pi / 2) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ k * (Real.log (2 * Real.cos u)) ^ m) volume a b := by
  have hsin := (intervalIntegrable_log_two_mul_sin m 0 (a := Real.pi / 2 - b) (b := Real.pi / 2 - a)
    (by linarith) (by linarith [Real.pi_pos]) (by linarith) (by linarith [Real.pi_pos])
    ).comp_sub_left (Real.pi / 2)
  simp only [sub_sub_cancel, pow_zero, one_mul] at hsin
  have hcos : IntervalIntegrable (fun u : ℝ ↦ (Real.log (2 * Real.cos u)) ^ m) volume a b :=
    hsin.symm.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun u _ ↦ by
      dsimp only; rw [Real.sin_pi_div_two_sub]))
  convert hcos.continuousOn_mul (continuousOn_id.pow k) using 1
  ext u; simp only [Pi.pow_apply, id_eq]

/-- Reflection symmetry $\int_0^{\pi / 2} f(\cos u)\,du = \int_0^{\pi / 2} f(\sin u)\,du$. -/
theorem integral_zero_pi_div_two_cos_eq_sin (f : ℝ → ℝ) :
    ∫ u in (0 : ℝ)..Real.pi / 2, f (Real.cos u) =
      ∫ u in (0 : ℝ)..Real.pi / 2, f (Real.sin u) := by
  have hc := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ f (Real.sin u))
    (Real.pi / 2) (a := (0 : ℝ)) (b := Real.pi / 2)
  rw [sub_self, sub_zero] at hc
  exact (intervalIntegral.integral_congr fun u _ ↦ by rw [Real.sin_pi_div_two_sub]).trans hc

/-- Interval integrability of $|\log r|^k$ on $[0, 1]$. -/
theorem intervalIntegrable_abs_log_pow (k : ℕ) :
    IntervalIntegrable (fun r : ℝ ↦ |Real.log r| ^ k) volume 0 1 := by
  have hbase : IntervalIntegrable (fun r : ℝ ↦ (Real.log r) ^ k / (1 + r ^ 2)) volume 0 1 := by
    simpa using Real.intervalIntegrable_pow_mul_log_pow_div_one_add_sq 0 k
  refine (hbase.abs.const_mul 2).mono_fun' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [uIoc_of_le zero_le_one] at hr
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) k),
    abs_div, abs_pow, abs_of_pos (by positivity : 0 < 1 + r ^ 2),
    ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 1 + r ^ 2)]
  nlinarith [pow_nonneg (abs_nonneg (Real.log r)) k]

/-- Quarter-sector FTC for $G(z) = (\log z)^k \log(1 - i z) / (1 - i z)$ ($1 \le k \le 2$),
yielding both the real and imaginary radial-minus-arc integral identities. -/
theorem sector_quarter_log_pow_mul_log_one_sub_I_mul {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    ((∫ r in (0 : ℝ)..1, (I * ((Complex.log (I * (r : ℂ))) ^ k *
        Complex.log (1 - I * (I * (r : ℂ))) / (1 - I * (I * (r : ℂ))))).re) -
      (∫ r in (0 : ℝ)..1,
        ((Complex.log (r : ℂ)) ^ k * Complex.log (1 - I * (r : ℂ)) / (1 - I * (r : ℂ))).re) =
      ∫ θ in (0 : ℝ)..Real.pi / 2, (I * Complex.exp (I * θ) *
        ((Complex.log (Complex.exp (I * θ))) ^ k *
          Complex.log (1 - I * Complex.exp (I * θ)) / (1 - I * Complex.exp (I * θ)))).re) ∧
    ((∫ r in (0 : ℝ)..1, (I * ((Complex.log (I * (r : ℂ))) ^ k *
        Complex.log (1 - I * (I * (r : ℂ))) / (1 - I * (I * (r : ℂ))))).im) -
      (∫ r in (0 : ℝ)..1,
        ((Complex.log (r : ℂ)) ^ k * Complex.log (1 - I * (r : ℂ)) / (1 - I * (r : ℂ))).im) =
      ∫ θ in (0 : ℝ)..Real.pi / 2, (I * Complex.exp (I * θ) *
        ((Complex.log (Complex.exp (I * θ))) ^ k *
          Complex.log (1 - I * Complex.exp (I * θ)) / (1 - I * Complex.exp (I * θ)))).im) := by
  have hlog_diff : DifferentiableOn ℂ Complex.log Complex.slitPlane := fun z hz ↦
    ((hasDerivAt_id z).clog hz).differentiableAt.differentiableWithinAt
  have hlog_cont : ContinuousOn Complex.log Complex.slitPlane := hlog_diff.continuousOn
  let G : ℂ → ℂ := fun z ↦ (Complex.log z) ^ k * Complex.log (1 - I * z) / (1 - I * z)
  let U : Set ℂ := Complex.slitPlane ∩ {z : ℂ | 1 - I * z ∈ Complex.slitPlane}
  have hU : IsOpen U :=
    Complex.isOpen_slitPlane.inter (Complex.isOpen_slitPlane.preimage (by fun_prop))
  have hG_diff : DifferentiableOn ℂ G U :=
    (((hlog_diff.mono fun _ (hz : _ ∈ U) ↦ hz.1).pow k).mul
      (hlog_diff.comp (by fun_prop) fun _ (hz : _ ∈ U) ↦ hz.2)).div
      (by fun_prop) fun _ (hz : _ ∈ U) ↦ Complex.slitPlane_ne_zero hz.2
  have hU_sub : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      (r : ℂ) * Complex.exp (I * θ) ∈ U := fun r hr θ hθ ↦
    ⟨mem_slitPlane_of_polar hr.1 hθ, one_sub_I_mul_mem_slitPlane_of_polar hr.1 hr.2⟩
  have hG_re_int : IntervalIntegrable (fun r : ℝ ↦ G (r : ℂ)) volume 0 1 := by
    have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ G (r : ℂ)) (volume.restrict (uIoc 0 1)) := by
      rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ((((hlog_cont.comp (by fun_prop : Continuous fun r : ℝ ↦ (r : ℂ)).continuousOn
        fun r (hr : r ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (by simp [hr.1])).pow k).mul
        (hlog_cont.comp (by fun_prop : Continuous fun r : ℝ ↦ 1 - I * (r : ℂ)).continuousOn
          fun r _ ↦ Or.inl (by simp))).div
        (by fun_prop : Continuous fun r : ℝ ↦ 1 - I * (r : ℂ)).continuousOn
        fun r _ h ↦ by have := congrArg Complex.re h; simp at this
      ).aestronglyMeasurable measurableSet_Ioo
    refine ((intervalIntegrable_abs_log_pow k).const_mul (Real.log 2 / 2 + Real.pi / 2)).mono_fun'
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
        fun r (hr : r ∈ Ioo (0 : ℝ) 1) ↦ Or.inr (by simp [hr.1.ne'])).pow k).mul
        (hlog_cont.comp (by fun_prop : Continuous fun r : ℝ ↦ 1 - I * (I * (r : ℂ))).continuousOn
          fun r (hr : r ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (by simp; linarith [hr.1]))).div
        (by fun_prop : Continuous fun r : ℝ ↦ 1 - I * (I * (r : ℂ))).continuousOn
        fun r (hr : r ∈ Ioo (0 : ℝ) 1) h ↦ by
          have := congrArg Complex.re h; simp at this; linarith [hr.1]
      ).aestronglyMeasurable measurableSet_Ioo
    refine (((intervalIntegrable_abs_log_pow k).add
      (intervalIntegrable_const (c := (Real.pi / 2) ^ k))).const_mul
      ((2 : ℝ) ^ k * Real.log 2)).mono_fun' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    rw [uIoc_of_le zero_le_one] at hr
    have hir : Complex.log (I * (r : ℂ)) = (Real.log r : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I :=
      complex_log_of_re_im (θ := Real.pi / 2) hr.1
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by simp [Real.cos_pi_div_two]) (by simp [Real.sin_pi_div_two])
    have h1r : 1 - I * (I * (r : ℂ)) = ((1 + r : ℝ) : ℂ) := by
      rw [← mul_assoc, Complex.I_mul_I]; push_cast; ring
    have hlog1r : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith [hr.1])
    have hn_ir : ‖Complex.log (I * (r : ℂ))‖ ≤ |Real.log r| + Real.pi / 2 := by
      rw [hir]; refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [Real.pi_pos]), Complex.norm_I, mul_one]
    have hpow_le : (|Real.log r| + Real.pi / 2) ^ k ≤
        (2 : ℝ) ^ k * (|Real.log r| ^ k + (Real.pi / 2) ^ k) :=
      (add_pow_le (abs_nonneg _) (by positivity) k).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1))
          (by positivity))
    dsimp only [G]
    rw [h1r, ← Complex.ofReal_log (by linarith [hr.1] : 0 ≤ 1 + r), norm_div, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hlog1r,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1] : 0 ≤ 1 + r)]
    refine (div_le_self (by positivity) (by linarith [hr.1])).trans ?_
    have hmul := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn_ir k |>.trans hpow_le)
      (Real.log_le_log (by linarith [hr.1] : (0 : ℝ) < 1 + r) (by linarith [hr.2] : 1 + r ≤ 2))
      hlog1r (by positivity)
    linarith [show (2 : ℝ) ^ k * (|Real.log r| ^ k + (Real.pi / 2) ^ k) * Real.log 2 =
      (2 : ℝ) ^ k * Real.log 2 * (|Real.log r| ^ k + (Real.pi / 2) ^ k) by ring]
  have hδ : Tendsto (fun δ : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi / 2,
      (δ : ℂ) * Complex.exp (I * θ) * G ((δ : ℂ) * Complex.exp (I * θ))) (𝓝[>] 0) (𝓝 0) := by
    have hb0 : Tendsto (fun δ : ℝ ↦ 4 * (-(δ * Real.log δ) + δ * (Real.pi / 2)) ^ k *
        (Real.pi / 2)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun δ : ℝ ↦ -(δ * Real.log δ) + δ * (Real.pi / 2)) (𝓝[>] 0) (𝓝 0) := by
        have hlin : Tendsto (fun δ : ℝ ↦ δ * (Real.pi / 2)) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((by fun_prop : Continuous fun δ : ℝ ↦ δ * (Real.pi / 2)).continuousAt
            (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds)
        simpa using tendsto_mul_log_nhdsGT_zero.neg.add hlin
      have hp :
          Tendsto (fun δ : ℝ ↦ (-(δ * Real.log δ) + δ * (Real.pi / 2)) ^ k) (𝓝[>] 0) (𝓝 0) := by
        simpa [zero_pow (by omega : k ≠ 0)] using h2.pow k
      simpa using (tendsto_const_nhds.mul hp).mul tendsto_const_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hb0 (by filter_upwards with _; exact norm_nonneg _) ?_)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
    have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
    calc
      ‖∫ θ in (0 : ℝ)..Real.pi / 2,
          (δ : ℂ) * Complex.exp (I * θ) * G ((δ : ℂ) * Complex.exp (I * θ))‖
        ≤ ∫ θ in (0 : ℝ)..Real.pi / 2,
            ‖(δ : ℂ) * Complex.exp (I * θ) * G ((δ : ℂ) * Complex.exp (I * θ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hpi2
      _ ≤ ∫ _ in (0 : ℝ)..Real.pi / 2,
            4 * (-(δ * Real.log δ) + δ * (Real.pi / 2)) ^ k := by
          refine intervalIntegral.integral_mono_on hpi2 ?_ intervalIntegrable_const fun θ hθ ↦ ?_
          · refine ContinuousOn.intervalIntegrable (ContinuousOn.norm ?_)
            refine (by fun_prop : Continuous fun θ : ℝ ↦ (δ : ℂ) * Complex.exp (I * θ)
              ).continuousOn.mul (hG_diff.continuousOn.comp (by fun_prop) fun θ hθ ↦
              hU_sub δ ⟨hδ.1, by linarith [hδ.2]⟩ θ (by rw [uIcc_of_le hpi2] at hθ; exact hθ))
          · have hzn : ‖(δ : ℂ) * Complex.exp (I * θ)‖ = δ := by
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
            have hlog1_nn : 0 ≤ -Real.log δ + Real.pi / 2 := by
              have := Real.log_nonpos hδ.1.le (by linarith [hδ.2] : δ ≤ 1); linarith [Real.pi_pos]
            have hδ_pow : δ ^ 2 ≤ δ ^ k :=
              pow_le_pow_of_le_one hδ.1.le (by linarith [hδ.2]) hk2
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
            calc
              δ * (‖Complex.log ((δ : ℂ) * Complex.exp (I * θ))‖ ^ k *
                  ‖Complex.log (1 + -I * ((δ : ℂ) * Complex.exp (I * θ)))‖ /
                  ‖1 + -I * ((δ : ℂ) * Complex.exp (I * θ))‖)
                = (δ * (‖Complex.log (1 + -I * ((δ : ℂ) * Complex.exp (I * θ)))‖ /
                    ‖1 + -I * ((δ : ℂ) * Complex.exp (I * θ))‖)) *
                    ‖Complex.log ((δ : ℂ) * Complex.exp (I * θ))‖ ^ k := by ring
              _ ≤ (δ * (4 * δ)) * (-Real.log δ + Real.pi / 2) ^ k :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hquot hδ.1.le)
                    (pow_le_pow_left₀ (norm_nonneg _) hlog1 k)
                    (pow_nonneg (norm_nonneg _) k)
                    (mul_nonneg hδ.1.le (mul_nonneg zero_le_four hδ.1.le))
              _ = 4 * (δ ^ 2 * (-Real.log δ + Real.pi / 2) ^ k) := by ring
              _ ≤ 4 * (δ ^ k * (-Real.log δ + Real.pi / 2) ^ k) := by gcongr
              _ = 4 * (-(δ * Real.log δ) + δ * (Real.pi / 2)) ^ k := by rw [← mul_pow]; ring_nf
      _ = 4 * (-(δ * Real.log δ) + δ * (Real.pi / 2)) ^ k * (Real.pi / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm (Real.pi / 2)]
  have hU_arc : ∀ r ∈ Icc (1 / 2 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      (r : ℂ) * Complex.exp (I * θ) ∈ U := fun r hr θ hθ ↦ by
    refine ⟨mem_slitPlane_of_polar (by linarith [hr.1]) hθ, Or.inl ?_⟩
    rw [Complex.sub_re, Complex.one_re, Complex.I_mul_re, polar_im]
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
    nlinarith [hr.1]
  exact ⟨sector_quarter_re hU hG_diff hU_sub hU_arc hG_re_int hG_im_int hδ,
    sector_quarter_im hU hG_diff hU_sub hU_arc hG_re_int hG_im_int hδ⟩

/-- Tangent substitution
$\int_0^1 \frac{f(x)}{1 + x^2}\,dx = \int_0^{\pi / 4} f(\tan \theta)\,d\theta$. -/
theorem integral_zero_one_div_one_add_sq_eq_tan (f : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, f x / (1 + x ^ 2) = ∫ θ in (0 : ℝ)..Real.pi / 4, f (Real.tan θ) := by
  have htan_img : Real.tan '' Ioo (0 : ℝ) (Real.pi / 4) = Ioo 0 1 := by
    ext x; simp only [mem_image, mem_Ioo]; refine ⟨?_, ?_⟩
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 (by linarith [hθ.2, Real.pi_pos]), ?_⟩
      rw [← Real.tan_pi_div_four]
      exact Real.strictMonoOn_tan
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ.2
    · rintro ⟨hx0, hx1⟩
      refine ⟨Real.arctan x, ⟨Real.arctan_pos.mpr hx0, ?_⟩, Real.tan_arctan x⟩
      rw [← Real.arctan_one]; exact Real.arctan_strictMono hx1
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 4)) ↦
      (Real.hasDerivAt_tan_of_mem_Ioo
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).hasDerivWithinAt)
    (fun θ₁ (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) (Real.pi / 4)) θ₂ (hθ₂ : θ₂ ∈ Ioo (0 : ℝ) (Real.pi / 4)) h ↦
      Real.strictMonoOn_tan.injOn
        ⟨by linarith [hθ₁.1, Real.pi_pos], by linarith [hθ₁.2, Real.pi_pos]⟩
        ⟨by linarith [hθ₂.1, Real.pi_pos], by linarith [hθ₂.2, Real.pi_pos]⟩ h)
    (fun x : ℝ ↦ f x / (1 + x ^ 2))
  rw [htan_img] at hcov
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 4),
    integral_Ioc_eq_integral_Ioo, hcov]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hcos_p : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
  dsimp only [smul_eq_mul]
  rw [abs_of_pos (by positivity),
    show 1 + Real.tan u ^ 2 = (Real.cos u ^ 2)⁻¹ by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_p.ne']; nlinarith [Real.sin_sq_add_cos_sq u]]
  field_simp [hcos_p.ne']

end Helpers

/-! ### Theorem 1: $\int_0^1 \frac{x \log x \arctan x}{1 + x^2}\,dx$ (Line 340) -/

section Theorem1

/-- Quarter-circle integral $\int_0^{\pi / 4} \log(\sin u) \log(\cos u)\,du =
\frac{\pi}{4}(\log 2)^2 - \frac{\pi^3}{96}$. -/
theorem integral_log_sin_mul_log_cos_zero_pi_div_four :
    ∫ u in (0 : ℝ)..Real.pi / 4, Real.log (Real.sin u) * Real.log (Real.cos u) =
      Real.pi / 4 * (Real.log 2) ^ 2 - Real.pi ^ 3 / 96 := by
  have hne_pi2 : ∀ᵐ u ∂volume, u ≠ Real.pi / 2 := ae_iff.mpr (by simp)
  have hls3 : ∫ θ in (0 : ℝ)..Real.pi, (Real.log (2 * Real.sin (θ / 2))) ^ 2 =
      Real.pi ^ 3 / 12 := by
    have hrec := Real.logSine_pi_recurrence (n := 1) le_rfl
    simp only [Nat.factorial_one, Nat.cast_one, div_one, pow_one, show (1 : ℕ) + 2 = 3 by rfl,
      show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) - 2 = 0 by rfl, Finset.Icc_eq_empty_of_lt
      (by decide : (0 : ℕ) < 1), Finset.sum_empty, add_zero] at hrec
    rw [Real.logSine_eq_of_mem_Icc 3 0 ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩,
      show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num, Harmonic.riemannZeta_two_re,
      show (2 : ℝ) ^ (-(1 : ℤ)) = 1 / 2 by norm_num, show 3 - 1 - 0 = 2 by rfl] at hrec
    simp only [pow_zero, one_mul] at hrec; linear_combination hrec
  have h2sin_pi2 : ∫ u in (0 : ℝ)..Real.pi / 2, (Real.log (2 * Real.sin u)) ^ 2 =
      Real.pi ^ 3 / 24 := by
    have hc := intervalIntegral.integral_comp_mul_right
      (fun u : ℝ ↦ (Real.log (2 * Real.sin u)) ^ 2) (by norm_num : (2 : ℝ)⁻¹ ≠ 0)
      (a := (0 : ℝ)) (b := Real.pi)
    simp only [zero_mul, mul_comm Real.pi (2 : ℝ)⁻¹, ← div_eq_inv_mul, smul_eq_mul] at hc
    rw [show ∫ x in (0 : ℝ)..Real.pi, (Real.log (2 * Real.sin (x * 2⁻¹))) ^ 2 =
      ∫ θ in (0 : ℝ)..Real.pi, (Real.log (2 * Real.sin (θ / 2))) ^ 2 from
        intervalIntegral.integral_congr fun _ _ ↦ by ring_nf, hls3] at hc
    linear_combination -1 / 2 * hc
  have h2cos_pi2 : ∫ u in (0 : ℝ)..Real.pi / 2, (Real.log (2 * Real.cos u)) ^ 2 =
      Real.pi ^ 3 / 24 := by
    rw [integral_zero_pi_div_two_cos_eq_sin (fun t ↦ (Real.log (2 * t)) ^ 2), h2sin_pi2]
  have hint_2sin_pi : IntervalIntegrable (fun u : ℝ ↦ (Real.log (2 * Real.sin u)) ^ 2)
      volume 0 Real.pi := by
    simpa using intervalIntegrable_log_two_mul_sin 2 0 le_rfl Real.pi_pos.le
      (by positivity) le_rfl (b := Real.pi)
  have hint_2sin_sq : IntervalIntegrable (fun u : ℝ ↦ (Real.log (2 * Real.sin u)) ^ 2)
      volume 0 (Real.pi / 2) :=
    hint_2sin_pi.mono_set (by
      rw [uIcc_of_le (by positivity), uIcc_of_le Real.pi_pos.le]
      exact Icc_subset_Icc_right (by linarith [Real.pi_pos]))
  have hint_2cos_sq : IntervalIntegrable (fun u : ℝ ↦ (Real.log (2 * Real.cos u)) ^ 2)
      volume 0 (Real.pi / 2) := by
    simpa using intervalIntegrable_log_two_mul_cos 2 0 le_rfl (by positivity) (by positivity) le_rfl
      (b := Real.pi / 2)
  have hint_2sin2_sq : IntervalIntegrable (fun u : ℝ ↦ (Real.log (2 * Real.sin (2 * u))) ^ 2)
      volume 0 (Real.pi / 2) := by
    have h := hint_2sin_pi.comp_mul_left (c := (2 : ℝ)); simp only [zero_div] at h; exact h
  have h2sin2u : ∫ u in (0 : ℝ)..Real.pi / 2, (Real.log (2 * Real.sin (2 * u))) ^ 2 =
      Real.pi ^ 3 / 24 := by
    have hc := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ (Real.log (2 * Real.sin t)) ^ 2) two_ne_zero (a := (0 : ℝ)) (b := Real.pi / 2)
    simp only [mul_zero, smul_eq_mul, show 2 * (Real.pi / 2) = Real.pi by ring] at hc
    have hsp := intervalIntegral.integral_add_adjacent_intervals hint_2sin_sq
      (hint_2sin_pi.mono_set (by
        rw [uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi),
          uIcc_of_le Real.pi_pos.le]
        exact Icc_subset_Icc (by linarith [Real.pi_pos]) le_rfl))
    have hsym : ∫ u in (Real.pi / 2)..Real.pi, (Real.log (2 * Real.sin u)) ^ 2 =
        ∫ u in (0 : ℝ)..Real.pi / 2, (Real.log (2 * Real.sin u)) ^ 2 := by
      have hcs := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ (Real.log (2 * Real.sin u)) ^ 2) Real.pi (a := (0 : ℝ)) (b := Real.pi / 2)
      rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hcs
      rw [← hcs, intervalIntegral.integral_congr fun u _ ↦ by rw [Real.sin_pi_sub]]
    rw [hsym, h2sin_pi2] at hsp; linear_combination hc - 1 / 2 * hsp
  have h1sin : ∫ u in (0 : ℝ)..Real.pi / 2, Real.log (2 * Real.sin u) = 0 := by
    have hls2 := Real.logSine_two_pi
    rw [Real.logSine_eq_of_mem_Icc 2 0 ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩] at hls2
    simp only [pow_zero, one_mul, show 2 - 1 - 0 = 1 by rfl, pow_one, neg_eq_zero] at hls2
    have hc := intervalIntegral.integral_comp_mul_right
      (fun u : ℝ ↦ Real.log (2 * Real.sin u)) (by norm_num : (2 : ℝ)⁻¹ ≠ 0)
      (a := (0 : ℝ)) (b := Real.pi)
    simp only [zero_mul, mul_comm Real.pi (2 : ℝ)⁻¹, ← div_eq_inv_mul, smul_eq_mul] at hc
    rw [show ∫ x in (0 : ℝ)..Real.pi, Real.log (2 * Real.sin (x * 2⁻¹)) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.log (2 * Real.sin (θ / 2)) from
        intervalIntegral.integral_congr fun _ _ ↦ by ring_nf, hls2] at hc
    linear_combination -1 / 2 * hc
  have h1cos : ∫ u in (0 : ℝ)..Real.pi / 2, Real.log (2 * Real.cos u) = 0 := by
    rw [integral_zero_pi_div_two_cos_eq_sin (fun t ↦ Real.log (2 * t)), h1sin]
  have hint_1sin : IntervalIntegrable (fun u : ℝ ↦ Real.log (2 * Real.sin u))
      volume 0 (Real.pi / 2) := by
    simpa using intervalIntegrable_log_two_mul_sin 1 0 le_rfl (by linarith [Real.pi_pos])
      (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 2)
  have hint_1cos : IntervalIntegrable (fun u : ℝ ↦ Real.log (2 * Real.cos u))
      volume 0 (Real.pi / 2) := by
    simpa using intervalIntegrable_log_two_mul_cos 1 0 le_rfl (by positivity) (by positivity) le_rfl
      (b := Real.pi / 2)
  have h_id : ∀ u ∈ uIoc (0 : ℝ) (Real.pi / 2), u ≠ Real.pi / 2 →
      Real.log (Real.sin u) * Real.log (Real.cos u) =
        1 / 2 * ((Real.log (2 * Real.sin (2 * u))) ^ 2 - (Real.log (2 * Real.sin u)) ^ 2 -
          (Real.log (2 * Real.cos u)) ^ 2) - Real.log 2 * Real.log (2 * Real.sin u) -
          Real.log 2 * Real.log (2 * Real.cos u) + (Real.log 2) ^ 2 := by
    intro u hu hne; rw [uIoc_of_le (by positivity)] at hu
    have hsp : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
    have hcp : 0 < Real.cos u :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], lt_of_le_of_ne hu.2 hne⟩
    have hlog4 : Real.log (2 * Real.sin (2 * u)) =
        2 * Real.log 2 + Real.log (Real.sin u) + Real.log (Real.cos u) := by
      rw [Real.sin_two_mul, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      ring
    rw [hlog4, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]; ring
  have hint_sc : IntervalIntegrable (fun u : ℝ ↦ Real.log (Real.sin u) * Real.log (Real.cos u))
      volume 0 (Real.pi / 2) :=
    (((((hint_2sin2_sq.sub hint_2sin_sq).sub hint_2cos_sq).const_mul (1 / 2)).sub
      (hint_1sin.const_mul (Real.log 2))).sub (hint_1cos.const_mul (Real.log 2))).add
      (intervalIntegrable_const (c := (Real.log 2) ^ 2)) |>.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hne_pi2.mono fun u hne hu ↦ (h_id u hu hne).symm))
  have hpi2 : ∫ u in (0 : ℝ)..Real.pi / 2, Real.log (Real.sin u) * Real.log (Real.cos u) =
      Real.pi / 2 * (Real.log 2) ^ 2 - Real.pi ^ 3 / 48 := by
    rw [intervalIntegral.integral_congr_ae (Eventually.mono hne_pi2 fun u hne hu ↦ h_id u hu hne),
      intervalIntegral.integral_add
        (((((hint_2sin2_sq.sub hint_2sin_sq).sub hint_2cos_sq).const_mul (1 / 2)).sub
          (hint_1sin.const_mul _)).sub (hint_1cos.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub
        ((((hint_2sin2_sq.sub hint_2sin_sq).sub hint_2cos_sq).const_mul (1 / 2)).sub
          (hint_1sin.const_mul _)) (hint_1cos.const_mul _),
      intervalIntegral.integral_sub
        (((hint_2sin2_sq.sub hint_2sin_sq).sub hint_2cos_sq).const_mul (1 / 2))
        (hint_1sin.const_mul _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hint_2sin2_sq.sub hint_2sin_sq) hint_2cos_sq,
      intervalIntegral.integral_sub hint_2sin2_sq hint_2sin_sq,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      h2sin2u, h2sin_pi2, h2cos_pi2, h1sin, h1cos]; ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := Real.pi / 4) (c := Real.pi / 2)
    (hint_sc.mono_set (by
      rw [uIcc_of_le (by positivity), uIcc_of_le (by positivity)]
      exact Icc_subset_Icc_right (by linarith [Real.pi_pos])))
    (hint_sc.mono_set (by
      rw [uIcc_of_le (by linarith [Real.pi_pos]), uIcc_of_le (by positivity)]
      exact Icc_subset_Icc (by linarith [Real.pi_pos]) le_rfl))
  have hsym : ∫ u in (Real.pi / 4)..Real.pi / 2, Real.log (Real.sin u) * Real.log (Real.cos u) =
      ∫ u in (0 : ℝ)..Real.pi / 4, Real.log (Real.sin u) * Real.log (Real.cos u) := by
    have hc := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ Real.log (Real.sin u) * Real.log (Real.cos u)) (Real.pi / 2)
      (a := (0 : ℝ)) (b := Real.pi / 4)
    rw [sub_zero, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring] at hc
    rw [← hc, intervalIntegral.integral_congr fun u _ ↦ by
      rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, mul_comm]]
  rw [hsym, hpi2] at hsplit; linarith

private lemma integral_mul_log_mul_arctan_ibp :
    ∫ x in (0 : ℝ)..1, x * Real.log x * Real.arctan x / (1 + x ^ 2) =
      -1 / 2 * (2 * paperW3 + catalanConstant * Real.log 2 - 3 / 64 * Real.pi ^ 3 -
        1 / 16 * Real.pi * (Real.log 2) ^ 2) -
      1 / 2 * ∫ x in (0 : ℝ)..1, Real.log x * Real.log (1 + x ^ 2) / (1 + x ^ 2) := by
  have hint_main : IntervalIntegrable
      (fun x : ℝ ↦ x * Real.log x * Real.arctan x / (1 + x ^ 2)) volume 0 1 := by
    simpa [Nat.add_sub_cancel] using intervalIntegrable_paperI_integrand 2 1 1 1
  have hint_a : IntervalIntegrable (fun x : ℝ ↦ Real.log (1 + x ^ 2) * arctan x / x)
      volume 0 1 := by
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
  have hint_b : IntervalIntegrable (fun x : ℝ ↦ Real.log x * Real.log (1 + x ^ 2) / (1 + x ^ 2))
      volume 0 1 := by
    refine (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).abs.mono_fun'
      (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [uIoc_of_le zero_le_one] at hx
    obtain ⟨hn, hle⟩ := log_one_add_bounds (sq_nonneg x)
    have hxsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hn,
      abs_of_pos (by positivity : 0 < 1 + x ^ 2)]
    calc |Real.log x| * Real.log (1 + x ^ 2) / (1 + x ^ 2)
        ≤ |Real.log x| * x ^ 2 / 1 := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hle (abs_nonneg _)) zero_lt_one (by linarith [sq_nonneg x])
      _ ≤ |Real.log x| := by rw [div_one]; nlinarith [abs_nonneg (Real.log x), hxsq]
  let F : ℝ → ℝ := fun x ↦ 1 / 2 * Real.log (1 + x ^ 2) * Real.log x * arctan x
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ (1 / 2 * x * arctan x) * (x * Real.log x)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ 1 / 2 * x * arctan x) 0 := by fun_prop
      simpa using (hc.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_mul_log_nhdsGT_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
        have h1 : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg (by nlinarith [hx.1])
        have h2 : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2.le
        have h3 : 0 ≤ arctan x := (Real.arctan_pos.mpr hx.1).le
        have h4 : 0 ≤ (1 / 2 * Real.log (1 + x ^ 2) * arctan x) * (-Real.log x) :=
          mul_nonneg (by positivity) (neg_nonneg.mpr h2)
        dsimp only [F]; linarith)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    obtain ⟨hn, hle⟩ := log_one_add_bounds (sq_nonneg x)
    have h2 : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2.le
    have h3 : 0 ≤ arctan x := (Real.arctan_pos.mpr hx.1).le
    dsimp only [F]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 * arctan x) (neg_nonneg.mpr h2)]
  have hF1 : Tendsto F (𝓝[<] 1) (𝓝 0) :=
    ((show ContinuousAt F 1 by dsimp only [F]; fun_prop (disch := norm_num)).tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq (by dsimp only [F]; simp)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun x hx ↦ by
      have h1x : 1 + x ^ 2 ≠ 0 := by positivity
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / 2 * Real.log (1 + t ^ 2)) (x / (1 + x ^ 2)) x := by
        refine ((((hasDerivAt_pow 2 x).const_add 1).log h1x).const_mul (1 / 2)).congr_deriv ?_
        simp only [show 2 - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]; field_simp [h1x]
      refine (((hd1.mul (Real.hasDerivAt_log hx.1.ne')).mul (Real.hasDerivAt_arctan x))
        ).congr_deriv ?_
      dsimp only [Pi.mul_apply]; field_simp [hx.1.ne', h1x])
    (((hint_main.add (hint_a.const_mul (1 / 2))).add (hint_b.const_mul (1 / 2)))) hF0 hF1
  rw [intervalIntegral.integral_add (hint_main.add (hint_a.const_mul (1 / 2)))
    (hint_b.const_mul (1 / 2)), intervalIntegral.integral_add hint_main (hint_a.const_mul (1 / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_log_one_add_sq_mul_arctan_div, sub_zero] at hftc
  linarith

/-- Quarter-circle integral $\int_0^{\pi / 4} (\log(2 \cos u))^2\,du =
W(3) + \frac{1}{2} G \log 2 - \frac{7}{384}\pi^3 - \frac{1}{32}\pi(\log 2)^2$. -/
theorem integral_log_two_mul_cos_sq_zero_pi_div_four :
    ∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (2 * Real.cos u)) ^ 2 =
      paperW3 + 1 / 2 * catalanConstant * Real.log 2 - 7 / 384 * Real.pi ^ 3 -
        1 / 32 * Real.pi * (Real.log 2) ^ 2 := by
  let G : ℂ → ℂ := fun z ↦ Complex.log z * Complex.log (1 - I * z) / (1 - I * z)
  have hsec : (∫ r in (0 : ℝ)..1, (I * G (I * (r : ℂ))).re) -
      (∫ r in (0 : ℝ)..1, (G (r : ℂ)).re) =
      ∫ θ in (0 : ℝ)..Real.pi / 2, (I * Complex.exp (I * θ) * G (Complex.exp (I * θ))).re := by
    simpa [G, pow_one] using (sector_quarter_log_pow_mul_log_one_sub_I_mul le_rfl (by decide)).1
  have hre_piece : ∫ r in (0 : ℝ)..1, (G (r : ℂ)).re =
      -1 / 2 * (2 * paperW3 + catalanConstant * Real.log 2 - 3 / 64 * Real.pi ^ 3 -
        1 / 16 * Real.pi * (Real.log 2) ^ 2) := by
    have hcongr : ∫ r in (0 : ℝ)..1, (G (r : ℂ)).re =
        ∫ r in (0 : ℝ)..1, (1 / 2 * (Real.log r * Real.log (1 + r ^ 2) / (1 + r ^ 2)) +
          r * Real.log r * arctan r / (1 + r ^ 2)) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
      rw [uIoc_of_le zero_le_one] at hr
      have hinv : (1 - I * (r : ℂ))⁻¹ =
          ((1 / (1 + r ^ 2) : ℝ) : ℂ) + ((r / (1 + r ^ 2) : ℝ) : ℂ) * I := by
        refine inv_eq_of_mul_eq_one_right ?_
        have hne : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.sub_re, Complex.one_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_im,
            Complex.sub_im, Complex.one_im, Complex.add_im, Complex.I_re, Complex.I_im]
          field_simp [hne]; ring
        · simp only [Complex.mul_im, Complex.sub_re, Complex.one_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re,
            Complex.sub_im, Complex.one_im, Complex.add_im, Complex.I_re, Complex.I_im]
          field_simp [hne]; ring
      dsimp only [G]
      rw [div_eq_mul_inv, ← Complex.ofReal_log hr.1.le, complex_log_one_sub_I_mul hr.1, hinv,
        show ((Real.log r : ℝ) : ℂ) = ((Real.log r : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I by
          push_cast; ring,
        complex_add_mul_I_mul, complex_add_mul_I_mul, complex_add_mul_I_re]
      ring
    have hint1 : IntervalIntegrable (fun r : ℝ ↦ 1 / 2 * (Real.log r * Real.log (1 + r ^ 2) /
        (1 + r ^ 2))) volume 0 1 := by
      refine ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).abs.const_mul
        (1 / 2)).mono_fun' (by fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
      rw [uIoc_of_le zero_le_one] at hr
      obtain ⟨hn, hle⟩ := log_one_add_bounds (sq_nonneg r)
      have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_div, abs_mul,
        abs_of_nonneg hn, abs_of_pos (by positivity : 0 < 1 + r ^ 2)]
      calc 1 / 2 * (|Real.log r| * Real.log (1 + r ^ 2) / (1 + r ^ 2))
          ≤ 1 / 2 * (|Real.log r| * r ^ 2 / 1) := by
            gcongr; linarith [sq_nonneg r]
        _ ≤ 1 / 2 * |Real.log r| := by rw [div_one]; nlinarith [abs_nonneg (Real.log r), hr2]
    have hint2 : IntervalIntegrable (fun r : ℝ ↦ r * Real.log r * arctan r / (1 + r ^ 2))
        volume 0 1 := by
      simpa [Nat.add_sub_cancel] using intervalIntegrable_paperI_integrand 2 1 1 1
    rw [hcongr, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      integral_mul_log_mul_arctan_ibp]
    ring
  have him_piece : ∫ r in (0 : ℝ)..1, (I * G (I * (r : ℂ))).re =
      -Real.pi / 4 * (Real.log 2) ^ 2 := by
    have hcongr : ∫ r in (0 : ℝ)..1, (I * G (I * (r : ℂ))).re =
        ∫ r in (0 : ℝ)..1, (-Real.pi / 2 * (Real.log (1 + r) / (1 + r))) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
      rw [uIoc_of_le zero_le_one] at hr
      have hir : Complex.log (I * (r : ℂ)) = (Real.log r : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I :=
        complex_log_of_re_im (θ := Real.pi / 2) hr.1
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          (by simp [Real.cos_pi_div_two]) (by simp [Real.sin_pi_div_two])
      have h1r : 1 - I * (I * (r : ℂ)) = ((1 + r : ℝ) : ℂ) := by
        rw [← mul_assoc, Complex.I_mul_I]; push_cast; ring
      dsimp only [G]
      rw [hir, h1r, ← Complex.ofReal_log (by linarith [hr.1] : 0 ≤ 1 + r),
        mul_div_assoc', ← mul_assoc,
        show I * (((Real.log r : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) =
          ((-Real.pi / 2 : ℝ) : ℂ) + ((Real.log r : ℝ) : ℂ) * I by
          apply Complex.ext <;> simp; ring]
      simp only [Complex.div_ofReal_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hint_l : IntervalIntegrable (fun r : ℝ ↦ Real.log (1 + r) / (1 + r)) volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        ((Real.continuousOn_log.comp (by fun_prop) fun r (hr : r ∈ Icc (0 : ℝ) 1) ↦
          (by linarith [hr.1] : 0 < 1 + r).ne').div (by fun_prop) fun r (hr : r ∈ Icc (0 : ℝ) 1) ↦
          (by linarith [hr.1] : 0 < 1 + r).ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ by
        rw [uIcc_of_le zero_le_one] at hr
        have h1r : 1 + r ≠ 0 := by linarith [hr.1]
        refine ((((hasDerivAt_id r).const_add 1).log h1r).pow 2 |>.const_mul (1 / 2)).congr_deriv ?_
        simp only [id_eq, show 2 - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]; field_simp [h1r])
      hint_l
    norm_num at hftc
    rw [hcongr, intervalIntegral.integral_const_mul, hftc]; ring
  have harc_piece : ∫ θ in (0 : ℝ)..Real.pi / 2,
      (I * Complex.exp (I * θ) * G (Complex.exp (I * θ))).re =
      -1 / 192 * Real.pi ^ 3 - Real.pi / 4 * (Real.log 2) ^ 2 +
        ∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (2 * Real.cos u)) ^ 2 := by
    have hcongr : ∫ θ in (0 : ℝ)..Real.pi / 2,
        (I * Complex.exp (I * θ) * G (Complex.exp (I * θ))).re =
        ∫ θ in (0 : ℝ)..Real.pi / 2,
          (-θ / 2 * Real.tan (Real.pi / 4 - θ / 2) * Real.log (2 * Real.cos (Real.pi / 4 - θ / 2)) -
            θ * (Real.pi / 4 - θ / 2) / 2) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun θ hθ ↦ ?_)
      rw [uIoc_of_le (by positivity)] at hθ
      rcases eq_or_lt_of_le hθ.2 with hpi | hlt
      · rw [hpi]
        have hexp : Complex.exp (I * ((Real.pi / 2 : ℝ) : ℂ)) = I := by
          rw [mul_comm, Complex.ofReal_div]; exact Complex.exp_pi_div_two_mul_I
        dsimp only [G]
        rw [hexp, Complex.log_I]
        have h1 : 1 - I * I = (2 : ℂ) := by rw [Complex.I_mul_I]; norm_num
        rw [h1, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log zero_le_two,
          show Real.pi / 4 - (Real.pi / 2) / 2 = 0 by ring, Real.tan_zero]
        simp only [Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      · have hθo : θ ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨hθ.1, hlt⟩
        have hlog1 : Complex.log (Complex.exp (I * θ)) = (θ : ℂ) * I := by
          simpa using complex_log_polar zero_lt_one ⟨hθ.1.le, hθ.2⟩
        dsimp only [G]
        rw [← mul_div_assoc, mul_div_right_comm,
          I_mul_exp_div_one_sub_I_mul_exp hθo, hlog1,
          complex_log_one_sub_I_mul_exp_I_mul hθo]
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
    have hint_lin : IntervalIntegrable (fun θ : ℝ ↦ θ * (Real.pi / 4 - θ / 2) / 2)
        volume 0 (Real.pi / 2) :=
      ContinuousOn.intervalIntegrable (by fun_prop)
    have hlin_val : ∫ θ in (0 : ℝ)..Real.pi / 2, θ * (Real.pi / 4 - θ / 2) / 2 =
        Real.pi ^ 3 / 192 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ _ ↦ (((hasDerivAt_pow 2 θ).const_mul (Real.pi / 16)).sub
          ((hasDerivAt_pow 3 θ).const_mul (1 / 12))).congr_deriv (by
          simp only [show 2 - 1 = 1 by rfl, show 3 - 1 = 2 by rfl, pow_one, Nat.cast_ofNat]; ring))
        hint_lin
      norm_num at hftc
      rw [← intervalIntegral.integral_div] at hftc
      linear_combination hftc
    have hint_tan_log : IntervalIntegrable
        (fun θ : ℝ ↦ -θ / 2 * Real.tan (Real.pi / 4 - θ / 2) *
          Real.log (2 * Real.cos (Real.pi / 4 - θ / 2))) volume 0 (Real.pi / 2) :=
      ContinuousOn.intervalIntegrable_of_Icc (by positivity)
        (((by fun_prop : Continuous fun θ : ℝ ↦ -θ / 2).continuousOn.mul
          (Real.continuousOn_tan.comp (by fun_prop) fun θ (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) ↦
            (Real.cos_pos_of_mem_Ioo (x := Real.pi / 4 - θ / 2)
              ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1, Real.pi_pos]⟩).ne')).mul
          (ContinuousOn.log (by fun_prop : Continuous fun θ : ℝ ↦
            2 * Real.cos (Real.pi / 4 - θ / 2)).continuousOn
            fun θ (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) ↦ by
              have hcp := Real.cos_pos_of_mem_Ioo (x := Real.pi / 4 - θ / 2)
                ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1, Real.pi_pos]⟩
              exact (mul_pos zero_lt_two hcp).ne'))
    have hsub_u : ∫ θ in (0 : ℝ)..Real.pi / 2,
        -θ / 2 * Real.tan (Real.pi / 4 - θ / 2) *
          Real.log (2 * Real.cos (Real.pi / 4 - θ / 2)) =
        -∫ u in (0 : ℝ)..Real.pi / 4,
          (Real.pi / 2 - 2 * u) * (Real.tan u * Real.log (2 * Real.cos u)) := by
      have h1 := intervalIntegral.integral_comp_mul_right
        (fun v : ℝ ↦ -(2 * v) / 2 * Real.tan (Real.pi / 4 - v) *
          Real.log (2 * Real.cos (Real.pi / 4 - v))) (by norm_num : (2 : ℝ)⁻¹ ≠ 0)
        (a := (0 : ℝ)) (b := Real.pi / 2)
      simp only [zero_mul, mul_comm (Real.pi / 2) (2 : ℝ)⁻¹, ← div_eq_inv_mul, smul_eq_mul,
        div_inv_eq_mul] at h1
      have heq1 : ∫ θ in (0 : ℝ)..Real.pi / 2,
          -θ / 2 * Real.tan (Real.pi / 4 - θ / 2) *
            Real.log (2 * Real.cos (Real.pi / 4 - θ / 2)) =
          ∫ θ in (0 : ℝ)..Real.pi / 2,
            -(2 * (θ * 2⁻¹)) / 2 * Real.tan (Real.pi / 4 - θ * 2⁻¹) *
              Real.log (2 * Real.cos (Real.pi / 4 - θ * 2⁻¹)) :=
        intervalIntegral.integral_congr fun θ _ ↦ by ring_nf
      have h2 := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ -(2 * (Real.pi / 4 - u)) / 2 * Real.tan u * Real.log (2 * Real.cos u))
        (Real.pi / 4) (a := (0 : ℝ)) (b := Real.pi / 4)
      rw [sub_self, sub_zero] at h2
      have heq2 : ∫ v in (0 : ℝ)..Real.pi / 4,
          -(2 * v) / 2 * Real.tan (Real.pi / 4 - v) *
            Real.log (2 * Real.cos (Real.pi / 4 - v)) =
          ∫ v in (0 : ℝ)..Real.pi / 4,
            -(2 * (Real.pi / 4 - (Real.pi / 4 - v))) / 2 *
              Real.tan (Real.pi / 4 - v) *
              Real.log (2 * Real.cos (Real.pi / 4 - v)) :=
        intervalIntegral.integral_congr fun v _ ↦ by ring_nf
      rw [heq1, h1, show Real.pi / 2 / 2 = Real.pi / 4 by ring, heq2, h2,
        ← intervalIntegral.integral_neg]
      have h3 : (2 : ℝ) * ∫ u in (0 : ℝ)..Real.pi / 4,
          -(2 * (Real.pi / 4 - u)) / 2 * Real.tan u * Real.log (2 * Real.cos u) =
          ∫ u in (0 : ℝ)..Real.pi / 4,
            -((Real.pi / 2 - 2 * u) * (Real.tan u * Real.log (2 * Real.cos u))) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u _ ↦ by ring
      linarith
    have hint_ibp : IntervalIntegrable
        (fun u : ℝ ↦ (Real.pi / 2 - 2 * u) * (Real.tan u * Real.log (2 * Real.cos u)))
        volume 0 (Real.pi / 4) :=
      ContinuousOn.intervalIntegrable_of_Icc (by positivity)
        (((by fun_prop : Continuous fun u : ℝ ↦ Real.pi / 2 - 2 * u).continuousOn).mul
          ((Real.continuousOn_tan.mono fun u (hθ : u ∈ Icc (0 : ℝ) (Real.pi / 4)) ↦
            (Real.cos_pos_of_mem_Ioo (x := u)
              ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne').mul
            (ContinuousOn.log (by fun_prop : Continuous fun u : ℝ ↦ 2 * Real.cos u).continuousOn
              fun u (hθ : u ∈ Icc (0 : ℝ) (Real.pi / 4)) ↦ by
                have hcp := Real.cos_pos_of_mem_Ioo (x := u)
                  ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
                exact (mul_pos zero_lt_two hcp).ne')))
    have hint_sq2 : IntervalIntegrable (fun u : ℝ ↦ (Real.log (2 * Real.cos u)) ^ 2)
        volume 0 (Real.pi / 4) :=
      ContinuousOn.intervalIntegrable_of_Icc (by positivity)
        ((ContinuousOn.log (by fun_prop : Continuous fun u : ℝ ↦ 2 * Real.cos u).continuousOn
          fun u (hθ : u ∈ Icc (0 : ℝ) (Real.pi / 4)) ↦ by
            have hcp := Real.cos_pos_of_mem_Ioo (x := u)
              ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
            exact (mul_pos zero_lt_two hcp).ne').pow 2)
    have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ by
        rw [uIcc_of_le (by positivity)] at hu
        have hcp : Real.cos u ≠ 0 := (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩).ne'
        have hd1 : HasDerivAt (fun t : ℝ ↦ Real.pi / 2 - 2 * t) (-2) u := by
          simpa using ((hasDerivAt_id u).const_mul 2).const_sub (Real.pi / 2)
        have hd2 : HasDerivAt (fun t : ℝ ↦ -1 / 2 * (Real.log (2 * Real.cos t)) ^ 2)
            (Real.tan u * Real.log (2 * Real.cos u)) u := by
          have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (2 * Real.cos t)) (-Real.tan u) u := by
            refine (((Real.hasDerivAt_cos u).const_mul 2).log (by positivity)).congr_deriv ?_
            rw [Real.tan_eq_sin_div_cos]; field_simp [hcp]
          refine ((hlog.pow 2).const_mul (-1 / 2)).congr_deriv ?_
          simp only [show 2 - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]; ring
        refine (hd1.mul hd2).congr_deriv ?_; ring)
      ((hint_sq2).add hint_ibp)
    simp only [Pi.mul_apply] at hibp
    rw [mul_zero, sub_zero, Real.cos_zero, mul_one, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
      sub_self, zero_mul, zero_sub, intervalIntegral.integral_add hint_sq2 hint_ibp] at hibp
    rw [hcongr, intervalIntegral.integral_sub hint_tan_log hint_lin]
    linear_combination -hlin_val + hsub_u - hibp
  linear_combination -hsec + him_piece - hre_piece - harc_piece

/-- Closed-form unit-interval evaluation from Section 2 (`arXiv:2308.01583v1`, line 340):
$\int_0^1 \frac{x \log x \arctan x}{1 + x^2}\,dx =
\frac{1}{96}\bigl(3\pi^3 + 6\pi (\log 2)^2 - 192\,W(3)\bigr)$. -/
theorem integral_mul_log_mul_arctan_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, x * Real.log x * Real.arctan x / (1 + x ^ 2) =
      1 / 96 * (3 * Real.pi ^ 3 + 6 * Real.pi * (Real.log 2) ^ 2 - 192 * paperW3) := by
  have hsub : ∫ x in (0 : ℝ)..1, Real.log x * Real.log (1 + x ^ 2) / (1 + x ^ 2) =
      -2 * ∫ u in (0 : ℝ)..Real.pi / 4, Real.log (Real.tan u) * Real.log (Real.cos u) := by
    rw [integral_zero_one_div_one_add_sq_eq_tan (fun x ↦ Real.log x * Real.log (1 + x ^ 2)),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
    rw [uIoc_of_le (by positivity)] at hu
    have hcos_p : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
    rw [show 1 + Real.tan u ^ 2 = (Real.cos u ^ 2)⁻¹ by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_p.ne']; nlinarith [Real.sin_sq_add_cos_sq u],
      Real.log_inv, Real.log_pow]
    ring
  have htan_cos : ∫ u in (0 : ℝ)..Real.pi / 4, Real.log (Real.tan u) * Real.log (Real.cos u) =
      (∫ u in (0 : ℝ)..Real.pi / 4, Real.log (Real.sin u) * Real.log (Real.cos u)) -
      ∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (Real.cos u)) ^ 2 := by
    have hint_sin_cos : IntervalIntegrable
        (fun u : ℝ ↦ Real.log (Real.sin u) * Real.log (Real.cos u)) volume 0 (Real.pi / 4) := by
      have h1 := (intervalIntegrable_log_two_mul_sin 1 0 le_rfl (by linarith [Real.pi_pos])
        (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 4)).sub
        (intervalIntegrable_const (c := Real.log 2))
      have h2 : ContinuousOn (fun u : ℝ ↦ Real.log (Real.cos u)) (uIcc 0 (Real.pi / 4)) := by
        rw [uIcc_of_le (by positivity)]
        exact ContinuousOn.log (by fun_prop) fun u (hθ : u ∈ Icc (0 : ℝ) (Real.pi / 4)) ↦
          (Real.cos_pos_of_mem_Ioo (x := u)
            ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne'
      refine (h1.continuousOn_mul h2).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (Eventually.of_forall fun u hu ↦ ?_))
      rw [uIoc_of_le (by positivity)] at hu
      have hsp : 0 < Real.sin u :=
        Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
      dsimp only [Pi.sub_apply]; simp only [pow_zero, pow_one, one_mul]
      rw [Real.log_mul two_ne_zero hsp.ne']; ring
    have hint_cos_sq : IntervalIntegrable (fun u : ℝ ↦ (Real.log (Real.cos u)) ^ 2)
        volume 0 (Real.pi / 4) :=
      ContinuousOn.intervalIntegrable_of_Icc (by positivity)
        ((ContinuousOn.log (by fun_prop) fun u (hθ : u ∈ Icc (0 : ℝ) (Real.pi / 4)) ↦
          (Real.cos_pos_of_mem_Ioo (x := u)
            ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne').pow 2)
    have hcongr : ∫ u in (0 : ℝ)..Real.pi / 4, Real.log (Real.tan u) * Real.log (Real.cos u) =
        ∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (Real.sin u) * Real.log (Real.cos u) -
          (Real.log (Real.cos u)) ^ 2) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
    · rw [hcongr, intervalIntegral.integral_sub hint_sin_cos hint_cos_sq]
    · rw [uIoc_of_le (by positivity)] at hu
      have hsp : 0 < Real.sin u :=
        Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
      have hcp : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
      rw [Real.tan_eq_sin_div_cos, Real.log_div hsp.ne' hcp.ne']; ring
  have hcos_expand : ∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (Real.cos u)) ^ 2 =
      (∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (2 * Real.cos u)) ^ 2) -
      2 * Real.log 2 * (∫ u in (0 : ℝ)..Real.pi / 4, Real.log (Real.cos u)) -
      Real.pi / 4 * (Real.log 2) ^ 2 := by
    have hint_2cos_sq : IntervalIntegrable (fun u : ℝ ↦ (Real.log (2 * Real.cos u)) ^ 2)
        volume 0 (Real.pi / 4) :=
      ContinuousOn.intervalIntegrable_of_Icc (by positivity)
        ((ContinuousOn.log (by fun_prop : Continuous fun u : ℝ ↦ 2 * Real.cos u).continuousOn
          fun u (hθ : u ∈ Icc (0 : ℝ) (Real.pi / 4)) ↦ by
            have hcp := Real.cos_pos_of_mem_Ioo (x := u)
              ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
            exact (mul_pos zero_lt_two hcp).ne').pow 2)
    have hint_cos : IntervalIntegrable (fun u : ℝ ↦ Real.log (Real.cos u))
        volume 0 (Real.pi / 4) :=
      ContinuousOn.intervalIntegrable_of_Icc (by positivity)
        (ContinuousOn.log (by fun_prop : Continuous fun u : ℝ ↦ Real.cos u).continuousOn
          fun u (hθ : u ∈ Icc (0 : ℝ) (Real.pi / 4)) ↦
            (Real.cos_pos_of_mem_Ioo (x := u)
              ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne')
    have hcongr : ∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (Real.cos u)) ^ 2 =
        ∫ u in (0 : ℝ)..Real.pi / 4, ((Real.log (2 * Real.cos u)) ^ 2 -
          2 * Real.log 2 * Real.log (Real.cos u) - (Real.log 2) ^ 2) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
    · rw [hcongr, intervalIntegral.integral_sub (hint_2cos_sq.sub (hint_cos.const_mul _))
        intervalIntegrable_const, intervalIntegral.integral_sub hint_2cos_sq (hint_cos.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    · rw [uIoc_of_le (by positivity)] at hu
      have hcp : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
      rw [Real.log_mul two_ne_zero hcp.ne']; ring
  rw [integral_mul_log_mul_arctan_ibp, hsub, htan_cos, hcos_expand,
    integral_log_sin_mul_log_cos_zero_pi_div_four, integral_log_two_mul_cos_sq_zero_pi_div_four,
    integral_log_cos_zero_pi_div_four]
  ring

end Theorem1

end Papers.arxiv_2308_01583
