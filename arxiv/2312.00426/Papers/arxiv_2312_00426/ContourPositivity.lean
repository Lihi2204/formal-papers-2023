module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Zullo, "Integral representations
   and zeros of the Lommel function and the hypergeometric $_1F_2$ function", arXiv:2312.00426,
   https://arxiv.org/abs/2312.00426v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Contour.Argument.Rectangle.Basic
public import TauCeti.Analysis.Contour.Curve.Rectangle
public import Papers.arxiv_2312_00426.Defs

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Contour.LogDerivFTC

/-!
# Contour Argument Principle and Positivity Estimates (`arXiv:2312.00426`)

General contour-integration, sine-moment positivity, and Laplace-asymptotic horizontal-edge
positivity lemmas supporting Pólya's theorem (`Lommel.tex:200-206`) and Szegő's shifted
cosine-sine integral `W_θ` (`Lommel.tex:495-502`).

## Main declarations

* `Papers.arxiv_2312_00426.szegoW`: Szegő's shifted trigonometric integral
  `W_θ(f, z) = ∫ t in 0..1, f(t) * cos(z * t - θ)`.
* `Papers.arxiv_2312_00426.rectBoundary_zero_sum_of_rotPos`: corner-rotator rectangle zero
  counting for entire functions positive along rotated edges.
* `Papers.arxiv_2312_00426.integral_sin_pos_of_antitoneOn`: positivity of sine moments of
  positive nonincreasing functions on `(0, 1)`.
* `Papers.arxiv_2312_00426.szegoW_horizontal_rot_pos`: uniform horizontal-edge positivity of
  `szegoW θ f` for large `|Im z|`.
* `Papers.arxiv_2312_00426.strip_zero_count`,
  `Papers.arxiv_2312_00426.interval_zero_count_center`,
  `Papers.arxiv_2312_00426.interval_zero_count_mid`,
  `Papers.arxiv_2312_00426.interval_zero_count_of_pos`,
  `Papers.arxiv_2312_00426.interval_zero_count_of_neg`, and
  `Papers.arxiv_2312_00426.interval_zero_count`: exact zero counts for `szegoW θ f`.

## Source correspondence

* `Lommel.tex:200-206`: Pólya's theorem contour and positivity machinery.
* `Lommel.tex:495-502`: Szegő's shifted integral `W_θ` and its zero intervals.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

namespace Papers.arxiv_2312_00426

private lemma intervalIntegrable_mono_Icc {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b c d : ℝ} (hg : IntervalIntegrable g volume c d)
    (ha : a ∈ Set.Icc c d) (hb : b ∈ Set.Icc c d) :
    IntervalIntegrable g volume a b :=
  hg.mono_set ((Set.uIcc_subset_Icc ha hb).trans Set.Icc_subset_uIcc)

private lemma intervalIntegral_nonneg_of_Ioo {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ∀ x ∈ Set.Ioo a b, 0 ≤ φ x) :
    0 ≤ ∫ x in a..b, φ x := by
  have hnull : ∀ᵐ x ∂volume, x ≠ b := by rw [ae_iff]; simp [ne_eq]
  rw [intervalIntegral.integral_of_le hab]
  refine MeasureTheory.integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
  filter_upwards [hnull] with x hxb hx
  exact hφ x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩

/-! ### 1. Szegő's Shifted Trigonometric Integral and Analyticity -/

/-- Szegő's shifted trigonometric integral
`W_θ(f, z) = ∫ t in (0 : ℝ)..1, (f t : ℂ) * Complex.cos (z * t - θ)` (`Lommel.tex:497`). -/
def szegoW (θ : ℝ) (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (f t : ℂ) * Complex.cos (z * t - θ)

/-- Definitional unfolding of `szegoW`. -/
theorem szegoW_def (θ : ℝ) (f : ℝ → ℝ) (z : ℂ) :
    szegoW θ f z = ∫ t in (0 : ℝ)..1, (f t : ℂ) * Complex.cos (z * t - θ) := by rfl

private lemma szegoW_integrand_integrable {θ : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (z : ℂ) :
    IntervalIntegrable (fun t : ℝ ↦ (f t : ℂ) * Complex.cos (z * t - θ)) volume 0 1 := by
  have hfc : IntervalIntegrable (fun t : ℝ ↦ (f t : ℂ)) volume 0 1 :=
    ⟨Complex.ofRealCLM.integrableOn_comp hf.1, Complex.ofRealCLM.integrableOn_comp hf.2⟩
  exact hfc.mul_continuousOn (Complex.continuous_cos.comp
    ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const)).continuousOn

/-- Schwarz reflection `szegoW θ f (starRingEnd ℂ z) = starRingEnd ℂ (szegoW θ f z)`. -/
theorem szegoW_conj (θ : ℝ) (f : ℝ → ℝ) (z : ℂ) :
    szegoW θ f (starRingEnd ℂ z) = starRingEnd ℂ (szegoW θ f z) := by
  have hcongr : (fun t : ℝ ↦ (f t : ℂ) * Complex.cos (starRingEnd ℂ z * t - θ)) =
      fun t : ℝ ↦ Complex.conjCLE ((f t : ℂ) * Complex.cos (z * t - θ)) := by
    funext t; rw [Complex.conjCLE_apply, map_mul, Complex.conj_ofReal, ← Complex.cos_conj]
    simp [map_sub, map_mul, Complex.conj_ofReal]
  rw [szegoW_def, szegoW_def, hcongr]
  by_cases hi :
      IntervalIntegrable (fun t : ℝ ↦ (f t : ℂ) * Complex.cos (z * t - θ)) volume 0 1
  · exact ContinuousLinearMap.intervalIntegral_comp_comm (Complex.conjCLE : ℂ →L[ℝ] ℂ) hi
  · have hi' : ¬ IntervalIntegrable
        (fun t : ℝ ↦ Complex.conjCLE ((f t : ℂ) * Complex.cos (z * t - θ))) volume 0 1 := by
      intro h
      let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.symm
      have h' : IntervalIntegrable
          (fun t : ℝ ↦ L (Complex.conjCLE ((f t : ℂ) * Complex.cos (z * t - θ)))) volume 0 1 :=
        ⟨L.integrableOn_comp h.1, L.integrableOn_comp h.2⟩
      have hcongr' : (fun t : ℝ ↦ L (Complex.conjCLE ((f t : ℂ) * Complex.cos (z * t - θ)))) =
          fun t : ℝ ↦ (f t : ℂ) * Complex.cos (z * t - θ) :=
        funext fun t ↦ Complex.conjCLE.symm_apply_apply _
      rw [hcongr'] at h'
      exact hi h'
    rw [intervalIntegral.integral_undef hi', intervalIntegral.integral_undef hi, map_zero]

/-- On the real axis, `szegoW θ f x` has zero imaginary part. -/
@[simp]
theorem szegoW_ofReal_im (θ : ℝ) (f : ℝ → ℝ) (x : ℝ) : (szegoW θ f x).im = 0 := by
  have h := szegoW_conj θ f (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- On the real axis, `szegoW θ f x` equals its real part coerced to `ℂ`. -/
theorem szegoW_ofReal_eq_re (θ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    szegoW θ f x = ((szegoW θ f x).re : ℂ) :=
  Complex.ext rfl (szegoW_ofReal_im θ f x)

/-- Real-part integral formula for `szegoW θ f x` at real `x`. -/
theorem szegoW_ofReal_re (θ : ℝ) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (x : ℝ) :
    (szegoW θ f x).re = ∫ t in (0 : ℝ)..1, f t * Real.cos (x * t - θ) := by
  rw [szegoW_def]
  have hi := szegoW_integrand_integrable (θ := θ) hf (x : ℂ)
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hi]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hcos : Complex.cos ((x : ℂ) * t - θ) = ((Real.cos (x * t - θ) : ℝ) : ℂ) := by
    exact_mod_cast (Complex.ofReal_cos (x * t - θ)).symm
  rw [Complex.reCLM_apply, hcos, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- `szegoW θ f` is entire whenever `f` is interval-integrable on `[0, 1]`. -/
theorem analyticOnNhd_szegoW (θ : ℝ) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    AnalyticOnNhd ℂ (szegoW θ f) Set.univ := by
  rw [analyticOnNhd_univ_iff_differentiable]; intro z₀
  let F : ℂ → ℝ → ℂ := fun z t ↦ (f t : ℂ) * Complex.cos (z * t - θ)
  let F' : ℂ → ℝ → ℂ := fun z t ↦ -(f t : ℂ) * t * Complex.sin (z * t - θ)
  let C : ℝ := Real.exp (‖z₀‖ + 1 + |θ|)
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (F z) (volume.restrict (Set.uIoc 0 1)) :=
    Eventually.of_forall fun z ↦ by
      rw [Set.uIoc_of_le zero_le_one]
      exact (szegoW_integrand_integrable (θ := θ) hf z).1.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.uIoc 0 1)) := by
    have hfc : IntervalIntegrable (fun t : ℝ ↦ (f t : ℂ)) volume 0 1 :=
      ⟨Complex.ofRealCLM.integrableOn_comp hf.1, Complex.ofRealCLM.integrableOn_comp hf.2⟩
    have h2 : IntervalIntegrable (fun t : ℝ ↦ -(f t : ℂ) * (t * Complex.sin (z₀ * t - θ)))
        volume 0 1 := hfc.neg.mul_continuousOn (Complex.continuous_ofReal.mul
          (Complex.continuous_sin.comp
            ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const))).continuousOn
    have h2' : F' z₀ = fun t : ℝ ↦ -(f t : ℂ) * (t * Complex.sin (z₀ * t - θ)) := by
      funext t; simp [F', mul_assoc]
    rw [Set.uIoc_of_le zero_le_one, h2']
    exact h2.1.aestronglyMeasurable
  have hbound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ z ∈ Metric.ball z₀ 1,
      ‖F' z t‖ ≤ ‖f t‖ * C := by
    refine Eventually.of_forall fun t ht z hz ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hz' : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      linarith [norm_sub_norm_le z z₀]
    have harg : ‖z * (t : ℂ) - (θ : ℂ)‖ ≤ ‖z₀‖ + 1 + |θ| := by
      calc ‖z * (t : ℂ) - (θ : ℂ)‖ ≤ ‖z * (t : ℂ)‖ + ‖(θ : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ * |t| + |θ| := by simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (‖z₀‖ + 1) * 1 + |θ| := by gcongr; rw [abs_of_nonneg ht.1.le]; exact ht.2
        _ = ‖z₀‖ + 1 + |θ| := by ring
    have hsin : ‖Complex.sin (z * (t : ℂ) - (θ : ℂ))‖ ≤ C := by
      set w : ℂ := z * (t : ℂ) - (θ : ℂ)
      have hre1 : (-w * Complex.I).re ≤ ‖w‖ :=
        (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq (by simp))
      have hre2 : (w * Complex.I).re ≤ ‖w‖ :=
        (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq (by simp))
      calc ‖Complex.sin w‖
          = ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ / 2 := by
            rw [Complex.sin]; simp
        _ ≤ (Real.exp (-w * Complex.I).re + Real.exp (w * Complex.I).re) / 2 := by
            rw [← Complex.norm_exp (-w * Complex.I), ← Complex.norm_exp (w * Complex.I)]
            exact div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
        _ ≤ (Real.exp ‖w‖ + Real.exp ‖w‖) / 2 := by gcongr
        _ ≤ C := by linarith [Real.exp_le_exp.mpr harg]
    calc ‖F' z t‖ = ‖f t‖ * |t| * ‖Complex.sin (z * (t : ℂ) - (θ : ℂ))‖ := by
          simp [F', norm_neg, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖f t‖ * 1 * C := by gcongr; rw [abs_of_nonneg ht.1.le]; exact ht.2
      _ = ‖f t‖ * C := by ring
  have hdiff : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun x ↦ F x t) (F' z t) z := Eventually.of_forall fun t _ z _ ↦ by
    have h1 : HasDerivAt (fun x : ℂ ↦ x * (t : ℂ) - (θ : ℂ)) (t : ℂ) z := by
      simpa using ((hasDerivAt_id z).mul_const (t : ℂ)).sub_const (θ : ℂ)
    simpa [F, F', mul_comm, mul_left_comm, mul_assoc] using
      ((Complex.hasDerivAt_cos _).comp z h1).const_mul (f t : ℂ)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ one_pos) hF_meas (szegoW_integrand_integrable (θ := θ) hf z₀)
    hF'_meas hbound (hf.norm.mul_const C) hdiff).2.differentiableAt

/-! ### 2. Corner-Rotator Rectangle Zero-Counting Machinery -/

private lemma log_exp_mul_sub_log_exp_mul {w : ℂ} {φ₁ φ₂ δ : ℝ} {k : ℤ}
    (h1 : 0 < (Complex.exp (Complex.I * φ₁) * w).re)
    (h2 : 0 < (Complex.exp (Complex.I * φ₂) * w).re)
    (hδ : |δ| < Real.pi) (hdiff : φ₁ - φ₂ = δ + 2 * Real.pi * (k : ℝ)) :
    Complex.log (Complex.exp (Complex.I * φ₁) * w) -
        Complex.log (Complex.exp (Complex.I * φ₂) * w) =
      Complex.I * δ := by
  set u₁ : ℂ := Complex.exp (Complex.I * φ₁) * w
  set u₂ : ℂ := Complex.exp (Complex.I * φ₂) * w
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ by simp [h] at h1
  have hu₂_ne : u₂ ≠ 0 := fun h ↦ by simp [h] at h2
  have hw_ne : w ≠ 0 := fun h ↦ hu₁_ne (by simp [u₁, h])
  have harg1 : |u₁.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1)
  have harg2 : |u₂.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h2)
  have hexp : Complex.exp (Complex.log u₁ - Complex.log u₂) = Complex.exp (Complex.I * δ) := by
    rw [Complex.exp_sub, Complex.exp_log hu₁_ne, Complex.exp_log hu₂_ne]
    calc u₁ / u₂ = Complex.exp (Complex.I * φ₁) / Complex.exp (Complex.I * φ₂) := by
          dsimp [u₁, u₂]; exact mul_div_mul_right _ _ hw_ne
      _ = Complex.exp (Complex.I * φ₁ - Complex.I * φ₂) := (Complex.exp_sub _ _).symm
      _ = Complex.exp (Complex.I * δ + (k : ℤ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
          congr 1
          have hdiffC : ((φ₁ : ℂ) - (φ₂ : ℂ)) = (δ : ℂ) + 2 * (Real.pi : ℂ) * (k : ℂ) := by
            exact_mod_cast hdiff
          linear_combination Complex.I * hdiffC
      _ = Complex.exp (Complex.I * δ) := by
          rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hm
  simp only [sub_im, Complex.log_im, mul_im, I_re, ofReal_im, zero_mul, I_im, ofReal_re, one_mul,
    zero_add, add_im, mul_re, intCast_re, intCast_im, re_ofNat, im_ofNat, mul_zero,
    sub_zero] at him
  have hlt : |(m : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
    rw [show (m : ℝ) * (2 * Real.pi) = u₁.arg - u₂.arg - δ by linarith]
    calc |u₁.arg - u₂.arg - δ| ≤ |u₁.arg| + |u₂.arg| + |δ| :=
          (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ < Real.pi / 2 + Real.pi / 2 + Real.pi := by linarith
      _ = 2 * Real.pi := by ring
  have hm0 : m = 0 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hlt
    have habs_int : |m| < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : |(m : ℝ)| < 1)
    rcases abs_lt.mp habs_int with ⟨_, _⟩; omega
  rw [hm, hm0]; simp

open TauCeti.Contour in
private lemma rect_edge_log_integral {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F Set.univ)
    {γ : ℝ → ℂ} {a₀ b₀ t₀ φ₀ φ' φa φb : ℝ} {c₀ d pa pb res_c : ℂ} (hab : a₀ ≤ b₀)
    (heq : Set.EqOn γ (fun t ↦ c₀ + ((t - t₀ : ℝ) : ℂ) * d) (Set.Ioo a₀ b₀))
    (hpos : ∀ t ∈ Set.Icc a₀ b₀,
      0 < (Complex.exp (Complex.I * ((φ₀ + φ' * (t - t₀) : ℝ) : ℂ)) *
        F (c₀ + ((t - t₀ : ℝ) : ℂ) * d)).re)
    (hc : -Complex.I * (φ' : ℂ) * ((b₀ : ℂ) - (a₀ : ℂ)) = res_c)
    (hφa : φ₀ + φ' * (a₀ - t₀) = φa) (hφb : φ₀ + φ' * (b₀ - t₀) = φb)
    (hpa : c₀ + ((a₀ - t₀ : ℝ) : ℂ) * d = pa) (hpb : c₀ + ((b₀ - t₀ : ℝ) : ℂ) * d = pb) :
    ∫ t in a₀..b₀, deriv γ t • logDeriv F (γ t) =
      res_c + Complex.log (Complex.exp (Complex.I * φb) * F pb) -
        Complex.log (Complex.exp (Complex.I * φa) * F pa) := by
  let γ₀ : ℝ → ℂ := fun t ↦ c₀ + ((t - t₀ : ℝ) : ℂ) * d
  let φ : ℝ → ℝ := fun t ↦ φ₀ + φ' * (t - t₀)
  let r : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (φ t : ℂ))
  let h : ℝ → ℂ := fun t ↦ r t * F (γ₀ t)
  have hγ₀_deriv : ∀ t : ℝ, HasDerivAt γ₀ d t := fun t ↦ by
    simpa [γ₀] using ((((hasDerivAt_id t).sub_const t₀).ofReal_comp).mul_const d).const_add c₀
  have hγ₀_diff : Differentiable ℝ γ₀ := fun t ↦ (hγ₀_deriv t).differentiableAt
  have hγ₀_deriv_eq : deriv γ₀ = fun _ ↦ d := funext fun t ↦ (hγ₀_deriv t).deriv
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ φ' t := fun t ↦ by
    simpa [φ] using (((hasDerivAt_id t).sub_const t₀).const_mul φ').const_add φ₀
  have hr_deriv : ∀ t : ℝ, HasDerivAt r (r t * (Complex.I * (φ' : ℂ))) t := fun t ↦
    (((hφ_deriv t).ofReal_comp).const_mul Complex.I).cexp.congr_deriv (by ring)
  have hFγ_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ F (γ₀ s)) (deriv F (γ₀ t) * d) t := fun t ↦
    (((hF (γ₀ t) (Set.mem_univ _)).differentiableAt.hasDerivAt).scomp t
      (hγ₀_deriv t)).congr_deriv (by rw [smul_eq_mul, mul_comm])
  have hh_diff : Differentiable ℝ h := fun t ↦ ((hr_deriv t).mul (hFγ_deriv t)).differentiableAt
  have hh_deriv_eq : ∀ t : ℝ,
      deriv h t = r t * (Complex.I * (φ' : ℂ) * F (γ₀ t) + deriv F (γ₀ t) * d) := fun t ↦ by
    have hd := ((hr_deriv t).mul (hFγ_deriv t)).deriv; change deriv h t = _ at hd; rw [hd]; ring
  have hh_deriv_cont : Continuous (deriv h) := by
    rw [show deriv h = fun t ↦ r t * (Complex.I * (φ' : ℂ) * F (γ₀ t) +
        deriv F (γ₀ t) * d) from funext hh_deriv_eq]
    have hF_c : Continuous fun t ↦ F (γ₀ t) :=
      (analyticOnNhd_univ_iff_differentiable.mp hF).continuous.comp hγ₀_diff.continuous
    have hdF_c : Continuous fun t ↦ deriv F (γ₀ t) :=
      (analyticOnNhd_univ_iff_differentiable.mp hF.deriv).continuous.comp hγ₀_diff.continuous
    exact (Complex.continuous_exp.comp (by fun_prop)).mul
      ((continuous_const.mul hF_c).add (hdF_c.mul continuous_const))
  have hh_slit : ∀ t ∈ Set.Icc a₀ b₀, h t ∈ Complex.slitPlane :=
    fun t ht ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hpos t ht))
  have hftc :=
    intervalIntegrable_deriv_div_and_integral_deriv_div_eq_log_sub_log_of_mem_slitPlane_of_le
      hab hh_diff.continuous.continuousOn (fun t _ ↦ hh_diff t) hh_deriv_cont.continuousOn
      hh_slit (fun _ _ ↦ rfl) rfl rfl
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a₀ b₀ →
      deriv γ t • logDeriv F (γ t) = -Complex.I * (φ' : ℂ) + deriv h t / h t := by
    have hnull : ∀ᵐ t ∂volume, t ≠ a₀ ∧ t ≠ b₀ := by
      rw [ae_iff, show {t : ℝ | ¬ (t ≠ a₀ ∧ t ≠ b₀)} = ({a₀, b₀} : Set ℝ) by ext; simp; tauto]
      exact (Set.toFinite ({a₀, b₀} : Set ℝ)).measure_zero volume
    filter_upwards [hnull] with t ⟨_, htb⟩ ht
    rw [Set.uIoc_of_le hab] at ht
    have htIoo : t ∈ Set.Ioo a₀ b₀ := ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
    have hh_ne : h t ≠ 0 := Complex.slitPlane_ne_zero (hh_slit t (Set.Ioo_subset_Icc_self htIoo))
    have hF_ne : F (γ₀ t) ≠ 0 := fun h0 ↦ hh_ne (by simp [h, h0])
    have heq' : Set.EqOn γ γ₀ (Set.Ioo a₀ b₀) := heq
    rw [heq' htIoo, heq'.deriv isOpen_Ioo htIoo, hγ₀_deriv_eq, smul_eq_mul, logDeriv_apply,
      hh_deriv_eq t]
    dsimp [h, r]; field_simp [Complex.exp_ne_zero _, hF_ne]; ring
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_add intervalIntegrable_const hftc.1, hftc.2,
    intervalIntegral.integral_const, Complex.real_smul]
  dsimp [h, r, γ₀, φ]; rw [hφa, hφb, hpa, hpb, ← hc]; push_cast; ring

open TauCeti.Contour in
/-- **Corner-rotator rectangle zero-counting lemma.** For an entire function `F` that has positive
real part on the four edges of `[a, b] × [-Y, Y]` after rotating by `exp (-I * (x - α))` (bottom),
`exp (I * (x - α))` (top), `exp (-I * βL)` (left), and `exp (-I * βR)` (right), the weighted zero
count inside the rectangle is determined by `2 * (b - a) + δ₁ + δ₂ + δ₃ + δ₄` (`Lommel.tex:200-206`,
`495-502`). -/
theorem rectBoundary_zero_sum_of_rotPos {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F Set.univ)
    (S : Finset ℂ) {a b Y α βL βR δ₁ δ₂ δ₃ δ₄ : ℝ} {k₁ k₂ k₃ k₄ : ℤ}
    [DecidablePred (· ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I))]
    (hab : a < b) (hY : 0 < Y)
    (hzeros : ∀ z ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I),
      F z = 0 → z ∈ S)
    (hδ₁ : |δ₁| < Real.pi) (hδ₂ : |δ₂| < Real.pi)
    (hδ₃ : |δ₃| < Real.pi) (hδ₄ : |δ₄| < Real.pi)
    (hk₁ : βR - (b - α) = δ₁ + 2 * Real.pi * k₁)
    (hk₂ : -βR - (b - α) = δ₂ + 2 * Real.pi * k₂)
    (hk₃ : (a - α) + βL = δ₃ + 2 * Real.pi * k₃)
    (hk₄ : (a - α) - βL = δ₄ + 2 * Real.pi * k₄)
    (hbot : ∀ x ∈ Set.Icc a b,
      0 < (Complex.exp (-Complex.I * (x - α)) * F (x - Y * Complex.I)).re)
    (htop : ∀ x ∈ Set.Icc a b,
      0 < (Complex.exp (Complex.I * (x - α)) * F (x + Y * Complex.I)).re)
    (hleft : ∀ y ∈ Set.Icc (-Y) Y,
      0 < (Complex.exp (-Complex.I * βL) * F (a + y * Complex.I)).re)
    (hright : ∀ y ∈ Set.Icc (-Y) Y,
      0 < (Complex.exp (-Complex.I * βR) * F (b + y * Complex.I)).re) :
    (2 * (Real.pi : ℂ) * Complex.I) *
        ∑ s ∈ S with s ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I),
          (analyticOrderNatAt F s : ℂ) =
      Complex.I * (2 * (b - a) + δ₁ + δ₂ + δ₃ + δ₄) := by
  classical
  let z₀ : ℂ := (a : ℂ) - (Y : ℂ) * Complex.I; let w₀ : ℂ := (b : ℂ) + (Y : ℂ) * Complex.I
  let γ : ℝ → ℂ := Complex.rectBoundary z₀ w₀
  have hz₀_re : z₀.re = a := by simp [z₀]
  have hz₀_im : z₀.im = -Y := by simp [z₀]
  have hw₀_re : w₀.re = b := by simp [w₀]
  have hw₀_im : w₀.im = Y := by simp [w₀]
  have hfr_ne : ∀ z ∈ frontier (Complex.Rectangle z₀ w₀), F z ≠ 0 := by
    intro z hz hFz
    rw [Complex.frontier_rectangle, Set.mem_union, Complex.mem_reProdIm,
      Complex.mem_reProdIm, hz₀_re, hz₀_im, hw₀_re, hw₀_im, Set.uIcc_of_le hab.le,
      Set.uIcc_of_le (by linarith : -Y ≤ Y)] at hz
    rcases hz with ⟨hx, hy | hy⟩ | ⟨hx | hx, hy⟩
    · have h := hbot z.re hx; rw [show (z.re : ℂ) - Y * Complex.I = z from
        Complex.ext (by simp) (by simp [Set.mem_singleton_iff.mp hy]), hFz] at h; simp at h
    · have h := htop z.re hx; rw [show (z.re : ℂ) + Y * Complex.I = z from
        Complex.ext (by simp) (by simp [Set.mem_singleton_iff.mp hy]), hFz] at h; simp at h
    · have h := hleft z.im hy; rw [show (a : ℂ) + z.im * Complex.I = z from
        Complex.ext (by simp [Set.mem_singleton_iff.mp hx]) (by simp), hFz] at h; simp at h
    · have h := hright z.im hy; rw [show (b : ℂ) + z.im * Complex.I = z from
        Complex.ext (by simp [Set.mem_singleton_iff.mp hx]) (by simp), hFz] at h; simp at h
  let R : ℝ := |a| + |b| + Y + 1
  have hrect_sub : Complex.Rectangle z₀ w₀ ⊆ Metric.ball (0 : ℂ) R := fun z hz ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm, hz₀_re, hz₀_im, hw₀_re, hw₀_im,
      Set.uIcc_of_le hab.le, Set.uIcc_of_le (by linarith : -Y ≤ Y)] at hz
    have hre : |z.re| ≤ |a| + |b| := abs_le.mpr
      ⟨by linarith [hz.1.1, neg_le_abs a, abs_nonneg b],
       by linarith [hz.1.2, le_abs_self b, abs_nonneg a]⟩
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ |a| + |b| + Y := by linarith [abs_le.mpr hz.2]
      _ < R := by dsimp [R]; linarith
  have hz₀_fr : z₀ ∈ frontier (Complex.Rectangle z₀ w₀) := by
    simpa [Complex.rectBoundary_zero] using Complex.rectBoundary_mem_frontier (z := z₀) (w := w₀) 0
  have hz₀_rect : z₀ ∈ Complex.Rectangle z₀ w₀ := by
    simpa [Complex.rectBoundary_zero] using Complex.rectBoundary_mem_rectangle (z := z₀) (w := w₀) 0
  have hfin : {z ∈ Metric.closedBall (0 : ℂ) R | F z = 0}.Finite :=
    (hF.mono (Set.subset_univ _)).finite_setOf_mem_and_eq_zero_of_isCompact
      (convex_closedBall (0 : ℂ) R).isPreconnected
      (Metric.ball_subset_closedBall (hrect_sub hz₀_rect))
      (hfr_ne z₀ hz₀_fr) (isCompact_closedBall (0 : ℂ) R) subset_rfl
  let S' : Finset ℂ := S ∪ hfin.toFinset
  have harg_p := argumentPrinciple_rectBoundary_of_analyticOnNhd
    (by linarith : z₀.re ≤ w₀.re) (by linarith : z₀.im ≤ w₀.im)
    Metric.isOpen_ball hrect_sub (hF.mono (Set.subset_univ _))
    (fun z hz hFz ↦ Finset.mem_union_right S
      (hfin.mem_toFinset.mpr ⟨Metric.ball_subset_closedBall hz, hFz⟩)) hfr_ne
  have hsum_eq :
      @Finset.sum ℂ ℂ _ (@Finset.filter ℂ (fun s ↦ s ∈ Complex.Rectangle z₀ w₀)
          (fun _ ↦ Classical.propDecidable _) S') (fun s ↦ (analyticOrderNatAt F s : ℂ)) =
      ∑ s ∈ S with s ∈ Complex.Rectangle z₀ w₀, (analyticOrderNatAt F s : ℂ) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine (Finset.sum_subset Finset.subset_union_left fun s _ hns ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun s _ ↦ ?_)
    · by_cases hmem : s ∈ Complex.Rectangle z₀ w₀
      · simp [hmem, analyticOrderNatAt, (hF s (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr
          fun hFs ↦ hns (hzeros s hmem hFs)]
      · simp [hmem]
    · by_cases hmem : s ∈ Complex.Rectangle z₀ w₀ <;> simp [hmem]
  have hint04 : IntervalIntegrable (fun t ↦ deriv γ t • logDeriv F (γ t)) volume 0 4 :=
    intervalIntegrable_deriv_smul_logDeriv (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
      (fun t _ ↦ hF (γ t) (Set.mem_univ _))
      (fun t _ ↦ hfr_ne (γ t) (Complex.rectBoundary_mem_frontier t))
  have hsplit : ∫ t in (0 : ℝ)..4, deriv γ t • logDeriv F (γ t) =
      (∫ t in (0 : ℝ)..1, deriv γ t • logDeriv F (γ t)) +
        (∫ t in (1 : ℝ)..2, deriv γ t • logDeriv F (γ t)) +
        (∫ t in (2 : ℝ)..3, deriv γ t • logDeriv F (γ t)) +
        (∫ t in (3 : ℝ)..4, deriv γ t • logDeriv F (γ t)) := by
    have hs := (intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ)) (n := 4) fun k hk ↦ intervalIntegrable_mono_Icc hint04
        ⟨Nat.cast_nonneg k, by exact_mod_cast (by omega : k ≤ 4)⟩
        ⟨Nat.cast_nonneg _, by exact_mod_cast (by omega : k + 1 ≤ 4)⟩).symm
    norm_num [Finset.sum_range_succ] at hs; exact hs
  have h1 := rect_edge_log_integral hF (γ := γ) (a₀ := 0) (b₀ := 1) (t₀ := 0)
    (φ₀ := -(a - α)) (φ' := -(b - a)) (φa := -(a - α)) (φb := -(b - α)) (c₀ := z₀)
    (d := ((b - a : ℝ) : ℂ)) (pa := (a : ℂ) - Y * Complex.I) (pb := (b : ℂ) - Y * Complex.I)
    (res_c := Complex.I * ((b : ℂ) - a)) (by norm_num)
    (fun t ht ↦ by
      rw [show γ t = Complex.rectBoundary z₀ w₀ t from rfl,
        Complex.rectBoundary_of_mem_Icc_zero_one (Set.Ioo_subset_Icc_self ht), hz₀_re, hw₀_re,
        hz₀_im]; dsimp [z₀]; push_cast; ring)
    (fun t ht ↦ by
      rw [show Complex.I * ((-(a - α) + -(b - a) * (t - 0) : ℝ) : ℂ) =
          -Complex.I * (((a + t * (b - a) : ℝ) : ℂ) - α) by push_cast; ring,
        show z₀ + ((t - 0 : ℝ) : ℂ) * ((b - a : ℝ) : ℂ) =
          ((a + t * (b - a) : ℝ) : ℂ) - (Y : ℂ) * Complex.I by dsimp [z₀]; push_cast; ring]
      exact hbot (a + t * (b - a)) ⟨by nlinarith [ht.1, hab], by nlinarith [ht.2, hab]⟩)
    (by push_cast; ring) (by ring) (by ring)
    (by dsimp [z₀]; push_cast; ring) (by dsimp [z₀]; push_cast; ring)
  have h2 := rect_edge_log_integral hF (γ := γ) (a₀ := 1) (b₀ := 2) (t₀ := 1)
    (φ₀ := -βR) (φ' := 0) (φa := -βR) (φb := -βR) (c₀ := (b : ℂ) - Y * Complex.I)
    (d := ((2 * Y : ℝ) : ℂ) * Complex.I) (pa := (b : ℂ) - Y * Complex.I)
    (pb := (b : ℂ) + Y * Complex.I) (res_c := 0) (by norm_num)
    (fun t ht ↦ by
      rw [show γ t = Complex.rectBoundary z₀ w₀ t from rfl,
        Complex.rectBoundary_of_mem_Icc_one_two (Set.Ioo_subset_Icc_self ht), hw₀_re, hz₀_im,
        hw₀_im]; push_cast; ring)
    (fun t ht ↦ by
      rw [show Complex.I * ((-βR + 0 * (t - 1) : ℝ) : ℂ) = -Complex.I * (βR : ℂ) by
          push_cast; ring, show (b : ℂ) - Y * Complex.I + ((t - 1 : ℝ) : ℂ) *
          (((2 * Y : ℝ) : ℂ) * Complex.I) = (b : ℂ) + ((-Y + (t - 1) * (2 * Y) : ℝ) : ℂ) *
          Complex.I by push_cast; ring]
      exact hright (-Y + (t - 1) * (2 * Y)) ⟨by nlinarith [ht.1, hY], by nlinarith [ht.2, hY]⟩)
    (by simp) (by ring) (by ring) (by push_cast; ring) (by push_cast; ring)
  have h3 := rect_edge_log_integral hF (γ := γ) (a₀ := 2) (b₀ := 3) (t₀ := 2)
    (φ₀ := b - α) (φ' := a - b) (φa := b - α) (φb := a - α) (c₀ := w₀) (d := ((a - b : ℝ) : ℂ))
    (pa := (b : ℂ) + Y * Complex.I) (pb := (a : ℂ) + Y * Complex.I)
    (res_c := Complex.I * ((b : ℂ) - a)) (by norm_num)
    (fun t ht ↦ by
      rw [show γ t = Complex.rectBoundary z₀ w₀ t from rfl,
        Complex.rectBoundary_of_mem_Icc_two_three (Set.Ioo_subset_Icc_self ht), hw₀_re, hz₀_re,
        hw₀_im]; dsimp [w₀]; push_cast; ring)
    (fun t ht ↦ by
      rw [show Complex.I * ((b - α + (a - b) * (t - 2) : ℝ) : ℂ) =
          Complex.I * (((b + (t - 2) * (a - b) : ℝ) : ℂ) - α) by push_cast; ring,
        show w₀ + ((t - 2 : ℝ) : ℂ) * ((a - b : ℝ) : ℂ) =
          ((b + (t - 2) * (a - b) : ℝ) : ℂ) + Y * Complex.I by dsimp [w₀]; push_cast; ring]
      exact htop (b + (t - 2) * (a - b)) ⟨by nlinarith [ht.2, hab], by nlinarith [ht.1, hab]⟩)
    (by push_cast; ring) (by ring) (by ring)
    (by dsimp [w₀]; push_cast; ring) (by dsimp [w₀]; push_cast; ring)
  have h4 := rect_edge_log_integral hF (γ := γ) (a₀ := 3) (b₀ := 4) (t₀ := 3)
    (φ₀ := -βL) (φ' := 0) (φa := -βL) (φb := -βL) (c₀ := (a : ℂ) + Y * Complex.I)
    (d := ((-2 * Y : ℝ) : ℂ) * Complex.I) (pa := (a : ℂ) + Y * Complex.I)
    (pb := (a : ℂ) - Y * Complex.I) (res_c := 0) (by norm_num)
    (fun t ht ↦ by
      rw [show γ t = Complex.rectBoundary z₀ w₀ t from rfl,
        Complex.rectBoundary_of_mem_Icc_three_four (Set.Ioo_subset_Icc_self ht), hz₀_re, hw₀_im,
        hz₀_im]; push_cast; ring)
    (fun t ht ↦ by
      rw [show Complex.I * ((-βL + 0 * (t - 3) : ℝ) : ℂ) = -Complex.I * (βL : ℂ) by
          push_cast; ring, show (a : ℂ) + Y * Complex.I + ((t - 3 : ℝ) : ℂ) *
          (((-2 * Y : ℝ) : ℂ) * Complex.I) = (a : ℂ) + ((Y + (t - 3) * (-2 * Y) : ℝ) : ℂ) *
          Complex.I by push_cast; ring]
      exact hleft (Y + (t - 3) * (-2 * Y)) ⟨by nlinarith [ht.2, hY], by nlinarith [ht.1, hY]⟩)
    (by simp) (by ring) (by ring) (by push_cast; ring) (by push_cast; ring)
  have hc1 := log_exp_mul_sub_log_exp_mul (w := F (b - Y * Complex.I))
    (φ₁ := -(b - α)) (φ₂ := -βR) (δ := δ₁) (k := k₁)
    (by simpa only [Complex.ofReal_neg, Complex.ofReal_sub, mul_neg, neg_mul] using
      hbot b (right_mem_Icc.mpr hab.le))
    (by simpa only [Complex.ofReal_neg, mul_neg, neg_mul, ← sub_eq_add_neg] using
      hright (-Y) (left_mem_Icc.mpr (by linarith))) hδ₁ (by linarith)
  have hc2 := log_exp_mul_sub_log_exp_mul (w := F (b + Y * Complex.I))
    (φ₁ := -βR) (φ₂ := b - α) (δ := δ₂) (k := k₂)
    (by simpa only [Complex.ofReal_neg, mul_neg, neg_mul] using
      hright Y (right_mem_Icc.mpr (by linarith)))
    (by simpa only [Complex.ofReal_sub] using htop b (right_mem_Icc.mpr hab.le)) hδ₂ (by linarith)
  have hc3 := log_exp_mul_sub_log_exp_mul (w := F (a + Y * Complex.I))
    (φ₁ := a - α) (φ₂ := -βL) (δ := δ₃) (k := k₃)
    (by simpa only [Complex.ofReal_sub] using htop a (left_mem_Icc.mpr hab.le))
    (by simpa only [Complex.ofReal_neg, mul_neg, neg_mul] using
      hleft Y (right_mem_Icc.mpr (by linarith))) hδ₃ (by linarith)
  have hc4 := log_exp_mul_sub_log_exp_mul (w := F (a - Y * Complex.I))
    (φ₁ := -βL) (φ₂ := -(a - α)) (δ := δ₄) (k := k₄)
    (by simpa only [Complex.ofReal_neg, mul_neg, neg_mul, ← sub_eq_add_neg] using
      hleft (-Y) (left_mem_Icc.mpr (by linarith)))
    (by simpa only [Complex.ofReal_neg, Complex.ofReal_sub, mul_neg, neg_mul] using
      hbot a (left_mem_Icc.mpr hab.le)) hδ₄ (by linarith)
  rw [← hsum_eq, ← harg_p, hsplit, h1, h2, h3, h4]
  linear_combination hc1 + hc2 + hc3 + hc4

/-- Existence of a finite zero set inside `[a, b] × [-Y, Y]` with exact multiplicity sum `M`. -/
theorem exists_finset_zero_count_of_rotPos {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F Set.univ)
    {a b Y α βL βR δ₁ δ₂ δ₃ δ₄ : ℝ} {k₁ k₂ k₃ k₄ : ℤ} {M : ℕ}
    (hab : a < b) (hY : 0 < Y)
    (hδ₁ : |δ₁| < Real.pi) (hδ₂ : |δ₂| < Real.pi)
    (hδ₃ : |δ₃| < Real.pi) (hδ₄ : |δ₄| < Real.pi)
    (hk₁ : βR - (b - α) = δ₁ + 2 * Real.pi * k₁) (hk₂ : -βR - (b - α) = δ₂ + 2 * Real.pi * k₂)
    (hk₃ : (a - α) + βL = δ₃ + 2 * Real.pi * k₃) (hk₄ : (a - α) - βL = δ₄ + 2 * Real.pi * k₄)
    (hM : 2 * (b - a) + δ₁ + δ₂ + δ₃ + δ₄ = 2 * Real.pi * M)
    (hbot : ∀ x ∈ Set.Icc a b,
      0 < (Complex.exp (-Complex.I * (x - α)) * F (x - Y * Complex.I)).re)
    (htop : ∀ x ∈ Set.Icc a b,
      0 < (Complex.exp (Complex.I * (x - α)) * F (x + Y * Complex.I)).re)
    (hleft : ∀ y ∈ Set.Icc (-Y) Y,
      0 < (Complex.exp (-Complex.I * βL) * F (a + y * Complex.I)).re)
    (hright : ∀ y ∈ Set.Icc (-Y) Y,
      0 < (Complex.exp (-Complex.I * βR) * F (b + y * Complex.I)).re) :
    ∃ S : Finset ℂ,
      (∀ s ∈ S, s ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I)) ∧
      (∀ z ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I), F z = 0 → z ∈ S) ∧
      ∑ s ∈ S, analyticOrderNatAt F s = M := by
  classical
  let z₀ : ℂ := (a : ℂ) - (Y : ℂ) * Complex.I; let w₀ : ℂ := (b : ℂ) + (Y : ℂ) * Complex.I
  have hFa : F z₀ ≠ 0 := fun h0 ↦ by
    have h := hbot a (left_mem_Icc.mpr hab.le)
    simp only [z₀, h0, mul_zero, Complex.zero_re] at h; exact lt_irrefl 0 h
  have hz₀_rect : z₀ ∈ Complex.Rectangle z₀ w₀ := by
    simpa [Complex.rectBoundary_zero] using Complex.rectBoundary_mem_rectangle (z := z₀) (w := w₀) 0
  have hcomp : IsCompact (Complex.Rectangle z₀ w₀) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hfin : {z ∈ Complex.Rectangle z₀ w₀ | F z = 0}.Finite :=
    (hF.mono (Set.subset_univ _)).finite_setOf_mem_and_eq_zero_of_isCompact
      (Complex.convex_rectangle z₀ w₀).isPreconnected hz₀_rect hFa hcomp subset_rfl
  let S : Finset ℂ := hfin.toFinset
  have hS_sub : ∀ s ∈ S, s ∈ Complex.Rectangle z₀ w₀ := fun s hs ↦ (hfin.mem_toFinset.mp hs).1
  have hS_zeros : ∀ z ∈ Complex.Rectangle z₀ w₀, F z = 0 → z ∈ S := fun z hz hFz ↦
    hfin.mem_toFinset.mpr ⟨hz, hFz⟩
  have hsum := rectBoundary_zero_sum_of_rotPos hF S hab hY hS_zeros hδ₁ hδ₂ hδ₃ hδ₄
    hk₁ hk₂ hk₃ hk₄ hbot htop hleft hright
  have hM_c : (2 * ((b : ℂ) - a) + δ₁ + δ₂ + δ₃ + δ₄) = 2 * (Real.pi : ℂ) * (M : ℂ) := by
    exact_mod_cast hM
  rw [hM_c, Finset.filter_true_of_mem hS_sub] at hsum
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcnt : ∑ s ∈ S, analyticOrderNatAt F s = M := by
    apply Nat.cast_injective (R := ℂ)
    apply mul_left_cancel₀ h2piI
    push_cast at hsum ⊢
    linear_combination hsum
  exact ⟨S, hS_sub, hS_zeros, hcnt⟩

/-! ### 3. Sine-Moment Positivity for Positive Antitone Functions -/

private lemma sin_mul_add_period {L : ℝ} (hL : 0 < L) (m : ℕ) (u : ℝ) :
    Real.sin (L * (u + m * (2 * Real.pi / L))) = Real.sin (L * u) := by
  have heq : L * (u + m * (2 * Real.pi / L)) = L * u + (m : ℤ) * (2 * Real.pi) := by
    field_simp [hL.ne']; push_cast; ring
  rw [heq, Real.sin_add_int_mul_two_pi]

private lemma sin_mul_add_period_add_half {L : ℝ} (hL : 0 < L) (m : ℕ) (u : ℝ) :
    Real.sin (L * (u + m * (2 * Real.pi / L) + Real.pi / L)) = -Real.sin (L * u) := by
  have heq : L * (u + m * (2 * Real.pi / L) + Real.pi / L) =
      L * u + Real.pi + (m : ℤ) * (2 * Real.pi) := by
    field_simp [hL.ne']; push_cast; ring
  rw [heq, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]

private lemma sin_mul_pos_of_mem_Ioo_half {L : ℝ} (hL : 0 < L) {u : ℝ}
    (hu : u ∈ Set.Ioo 0 (Real.pi / L)) : 0 < Real.sin (L * u) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos hL hu.1) (by
    calc L * u < L * (Real.pi / L) := mul_lt_mul_of_pos_left hu.2 hL
      _ = Real.pi := by field_simp [hL.ne'])

private lemma integral_sin_shift_eq {g : ℝ → ℝ} (hg_int : IntervalIntegrable g volume 0 1)
    {L c d sgn : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d ≤ 1)
    (hG : ∀ u : ℝ, Real.sin (L * (u + c)) = sgn * Real.sin (L * u)) :
    IntervalIntegrable (fun u ↦ g (u + c) * Real.sin (L * u)) volume 0 d ∧
    ∫ s in c..(c + d), g s * Real.sin (L * s) =
      sgn * ∫ u in (0 : ℝ)..d, g (u + c) * Real.sin (L * u) := by
  have hg_cd : IntervalIntegrable (fun u ↦ g (u + c)) volume 0 d := by
    simpa only [sub_self, add_sub_cancel_left] using
      (intervalIntegrable_mono_Icc hg_int ⟨hc, by linarith⟩ ⟨by linarith, hcd⟩).comp_add_right c
  have hintu : IntervalIntegrable (fun u ↦ g (u + c) * Real.sin (L * u)) volume 0 d :=
    hg_cd.mul_continuousOn
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  refine ⟨hintu, ?_⟩
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun s ↦ g s * Real.sin (L * s)) c (a := 0) (b := d)
  rw [zero_add, add_comm d c] at hcomp
  rw [← hcomp, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun u _ ↦ by rw [hG u]; ring

private lemma period_integral_eq {g : ℝ → ℝ} (hg_int : IntervalIntegrable g volume 0 1)
    {L : ℝ} (hL : 0 < L) (m : ℕ) (hm : ((m : ℝ) + 1) * (2 * Real.pi / L) ≤ 1) :
    let P : ℝ := 2 * Real.pi / L
    let H : ℝ := Real.pi / L
    IntervalIntegrable (fun u ↦ (g (u + m * P) - g (u + m * P + H)) * Real.sin (L * u))
      volume 0 H ∧
    ∫ s in ((m : ℝ) * P)..(((m : ℝ) + 1) * P), g s * Real.sin (L * s) =
      ∫ u in (0 : ℝ)..H, (g (u + m * P) - g (u + m * P + H)) * Real.sin (L * u) := by
  intro P H
  have hP_pos : 0 < P := div_pos Real.two_pi_pos hL
  have hH_pos : 0 < H := div_pos Real.pi_pos hL
  have hP2H : P = 2 * H := by dsimp [P, H]; ring
  have hm0 : 0 ≤ (m : ℝ) * P := mul_nonneg (Nat.cast_nonneg _) hP_pos.le
  have hm1 : (m : ℝ) * P + H ≤ 1 := by linarith [hP2H]
  have hm2 : (m : ℝ) * P + H + H ≤ 1 := by linarith [hP2H]
  have hG_int : IntervalIntegrable (fun s ↦ g s * Real.sin (L * s)) volume 0 1 :=
    hg_int.mul_continuousOn
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have ha1 := intervalIntegrable_mono_Icc hG_int ⟨hm0, by linarith⟩ ⟨by linarith, hm1⟩
  have ha2 := intervalIntegrable_mono_Icc hG_int ⟨by linarith, hm1⟩ ⟨by linarith, hm⟩
  obtain ⟨hint1u, hi1⟩ := integral_sin_shift_eq (L := L) (sgn := 1) hg_int hm0 hH_pos.le hm1
    (fun u ↦ by rw [one_mul]; exact sin_mul_add_period hL m u)
  obtain ⟨hint2u, hi2⟩ := integral_sin_shift_eq (L := L) (sgn := -1) hg_int (by linarith)
    hH_pos.le hm2
    (fun u ↦ by rw [neg_one_mul, ← add_assoc]; exact sin_mul_add_period_add_half hL m u)
  refine ⟨by simpa [sub_mul, add_assoc] using hint1u.sub hint2u, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals ha1 ha2,
    show ((m : ℝ) + 1) * P = (m : ℝ) * P + H + H by linarith [hP2H],
    hi1, hi2, one_mul, neg_one_mul, ← sub_eq_add_neg, ← intervalIntegral.integral_sub hint1u hint2u]
  exact intervalIntegral.integral_congr fun u _ ↦ by simp [add_assoc]; ring

private lemma period_integral_eq_zero_imp_const {g : ℝ → ℝ}
    (hg_anti : AntitoneOn g (Set.Ioo (0 : ℝ) 1)) (hg_int : IntervalIntegrable g volume 0 1)
    {L : ℝ} (hL : 0 < L) (m : ℕ) (hm : ((m : ℝ) + 1) * (2 * Real.pi / L) ≤ 1)
    (hzero : ∫ s in ((m : ℝ) * (2 * Real.pi / L))..(((m : ℝ) + 1) * (2 * Real.pi / L)),
      g s * Real.sin (L * s) = 0) :
    ∀ s ∈ Set.Ioo ((m : ℝ) * (2 * Real.pi / L)) (((m : ℝ) + 1) * (2 * Real.pi / L)),
      g s = g ((m : ℝ) * (2 * Real.pi / L) + Real.pi / L) := by
  set P : ℝ := 2 * Real.pi / L; set H : ℝ := Real.pi / L
  have hP2H : P = 2 * H := by dsimp [P, H]; ring
  have hP_pos : 0 < P := div_pos Real.two_pi_pos hL
  have hH_pos : 0 < H := div_pos Real.pi_pos hL
  have hmP : 0 ≤ (m : ℝ) * P := mul_nonneg (Nat.cast_nonneg _) hP_pos.le
  obtain ⟨hint, heq⟩ := period_integral_eq hg_int hL m hm
  rw [heq] at hzero
  let φ : ℝ → ℝ := fun u ↦ (g (u + m * P) - g (u + m * P + H)) * Real.sin (L * u)
  have hφ_ae : 0 ≤ᵐ[volume.restrict (Set.uIoc 0 H)] φ := by
    rw [Set.uIoc_of_le hH_pos.le]; change ∀ᵐ u ∂volume.restrict (Set.Ioc 0 H), 0 ≤ φ u
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hneH : ∀ᵐ u ∂volume, u ≠ H := by rw [ae_iff]; simp [ne_eq]
    filter_upwards [hneH] with u huH hu
    have hu' : u ∈ Set.Ioo 0 H := ⟨hu.1, lt_of_le_of_ne hu.2 huH⟩
    exact mul_nonneg (sub_nonneg.mpr (hg_anti
      ⟨by linarith [hu'.1], by nlinarith [hu'.2, hm, hP2H]⟩
      ⟨by linarith [hu'.1, hH_pos], by nlinarith [hu'.2, hm, hP2H]⟩ (by linarith)))
      (sin_mul_pos_of_mem_Ioo_half hL hu').le
  have hvol0 : volume (Function.support φ ∩ Set.Ioc 0 H) = 0 := by
    by_contra hne
    linarith [(intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hφ_ae hint).mpr
      ⟨hH_pos, pos_iff_ne_zero.mpr hne⟩]
  have hex_eq : ∀ c d : ℝ, 0 ≤ c → c < d → d ≤ H →
      ∃ u ∈ Set.Ioo c d, g (u + m * P) = g (u + m * P + H) := fun c d hc hcd hd ↦ by
    by_contra hno; push Not at hno
    have hsub : Set.Ioo c d ⊆ Function.support φ ∩ Set.Ioc 0 H := fun u hu ↦ by
      have hu0H : u ∈ Set.Ioo 0 H := ⟨hc.trans_lt hu.1, hu.2.trans_le hd⟩
      refine ⟨?_, hu0H.1, hu0H.2.le⟩
      simp only [Function.mem_support, φ, ne_eq, mul_eq_zero, sub_eq_zero, not_or]
      exact ⟨hno u hu, (sin_mul_pos_of_mem_Ioo_half hL hu0H).ne'⟩
    have hle := measure_mono (μ := volume) hsub
    rw [hvol0, Real.volume_Ioo, le_zero_iff, ENNReal.ofReal_eq_zero] at hle; linarith
  intro s hs
  have hs_mem : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by nlinarith [hs.2, hm]⟩
  have hmid_mem : (m : ℝ) * P + H ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hH_pos], by nlinarith [hH_pos, hm, hP2H]⟩
  have hP1 : (m : ℝ) * P + 2 * H ≤ 1 := by nlinarith [hP2H, hm]
  rcases lt_trichotomy s ((m : ℝ) * P + H) with hlt | rfl | hgt
  · obtain ⟨u, hu, heqg⟩ := hex_eq 0 (s - m * P) le_rfl (by linarith [hs.1]) (by linarith)
    have h1 := hg_anti (a := u + m * P) ⟨by linarith [hu.1], by linarith [hu.2, hs_mem.2]⟩
      hs_mem (by linarith [hu.2])
    have h2 := hg_anti hs_mem hmid_mem hlt.le
    have h3 := hg_anti (b := u + m * P + H) hmid_mem
      ⟨by linarith [hu.1, hH_pos], by linarith [hu.2, hlt, hP1]⟩ (by linarith [hu.1])
    linarith [h1, h2, h3, heqg]
  · rfl
  · obtain ⟨u, hu, heqg⟩ := hex_eq (s - (m * P + H)) H (by linarith)
      (by linarith [hs.2, hP2H]) le_rfl
    have h1 := hg_anti (a := u + m * P)
      ⟨by linarith [hu.1, hgt, hmP], by linarith [hu.2, hmid_mem.2]⟩
      hmid_mem (by linarith [hu.2])
    have h2 := hg_anti hmid_mem hs_mem hgt.le
    have h3 := hg_anti (b := u + m * P + H) hs_mem
      ⟨by linarith [hu.1, hH_pos], by linarith [hu.2, hP1]⟩ (by linarith [hu.1])
    linarith [h1, h2, h3, heqg]

private lemma integral_sin_periods_nonneg {g : ℝ → ℝ}
    (hg_anti : AntitoneOn g (Set.Ioo (0 : ℝ) 1)) (hg_int : IntervalIntegrable g volume 0 1)
    {L : ℝ} (hL : 0 < L) (K : ℕ) (hK : (K : ℝ) * (2 * Real.pi / L) ≤ 1) :
    let P : ℝ := 2 * Real.pi / L
    ∫ s in (0 : ℝ)..((K : ℝ) * P), g s * Real.sin (L * s) =
      ∑ m ∈ Finset.range K, ∫ s in ((m : ℝ) * P)..(((m : ℝ) + 1) * P), g s * Real.sin (L * s) ∧
    ∀ m ∈ Finset.range K,
      0 ≤ ∫ s in ((m : ℝ) * P)..(((m : ℝ) + 1) * P), g s * Real.sin (L * s) := by
  intro P; set H : ℝ := Real.pi / L
  have hP_pos : 0 < P := div_pos Real.two_pi_pos hL
  have hH_pos : 0 < H := div_pos Real.pi_pos hL
  have hP2H : P = 2 * H := by dsimp [P, H]; ring
  have hG_int : IntervalIntegrable (fun s ↦ g s * Real.sin (L * s)) volume 0 1 :=
    hg_int.mul_continuousOn
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hm_le : ∀ m ∈ Finset.range K, ((m : ℝ) + 1) * P ≤ 1 := fun m hm ↦
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hm))
      hP_pos.le).trans hK
  refine ⟨?_, fun m hm ↦ ?_⟩
  · simpa using (intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ) * P) (n := K) fun k hk ↦
        intervalIntegrable_mono_Icc hG_int ⟨mul_nonneg (Nat.cast_nonneg _) hP_pos.le,
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_lt hk)) hP_pos.le).trans hK⟩
          ⟨mul_nonneg (Nat.cast_nonneg _) hP_pos.le,
            by push_cast; exact hm_le k (Finset.mem_range.mpr hk)⟩).symm
  · have hm1 := hm_le m hm
    have hmP : 0 ≤ (m : ℝ) * P := mul_nonneg (Nat.cast_nonneg _) hP_pos.le
    rw [(period_integral_eq hg_int hL m hm1).2]
    refine intervalIntegral_nonneg_of_Ioo hH_pos.le fun u hu ↦ mul_nonneg (sub_nonneg.mpr
      (hg_anti ⟨by linarith [hu.1], by nlinarith [hu.2, hm1, hP2H]⟩
        ⟨by linarith [hu.1, hH_pos], by nlinarith [hu.2, hm1, hP2H]⟩ (by linarith)))
      (sin_mul_pos_of_mem_Ioo_half hL hu).le

private lemma integral_sin_split_and_tail {g : ℝ → ℝ}
    (hg_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < g s) (hg_anti : AntitoneOn g (Set.Ioo (0 : ℝ) 1))
    (hg_int : IntervalIntegrable g volume 0 1) {L : ℝ} (hL : 0 < L) :
    let P : ℝ := 2 * Real.pi / L
    let M : ℕ := Nat.floor (L / (2 * Real.pi))
    (M : ℝ) * P ≤ 1 ∧ (∫ s in (0 : ℝ)..1, g s * Real.sin (L * s) =
      (∑ m ∈ Finset.range M, ∫ s in ((m : ℝ) * P)..(((m : ℝ) + 1) * P), g s * Real.sin (L * s)) +
        ∫ s in ((M : ℝ) * P)..1, g s * Real.sin (L * s)) ∧
    (∀ m ∈ Finset.range M,
      0 ≤ ∫ s in ((m : ℝ) * P)..(((m : ℝ) + 1) * P), g s * Real.sin (L * s)) ∧
    (0 ≤ ∫ s in ((M : ℝ) * P)..1, g s * Real.sin (L * s) ∧
      ((M : ℝ) * P < 1 → 0 < ∫ s in ((M : ℝ) * P)..1, g s * Real.sin (L * s))) := by
  intro P M; set H : ℝ := Real.pi / L
  have hP_pos : 0 < P := div_pos Real.two_pi_pos hL
  have hH_pos : 0 < H := div_pos Real.pi_pos hL
  have hP2H : P = 2 * H := by dsimp [P, H]; ring
  have hMP_nn : 0 ≤ (M : ℝ) * P := mul_nonneg (Nat.cast_nonneg _) hP_pos.le
  have hMP_le : (M : ℝ) * P ≤ 1 := by
    have := Nat.floor_le (by positivity : 0 ≤ L / (2 * Real.pi))
    calc (M : ℝ) * P ≤ (L / (2 * Real.pi)) * P := by gcongr
      _ = 1 := by dsimp [P]; field_simp [hL.ne', Real.pi_ne_zero]
  have h1_lt : 1 < ((M : ℝ) + 1) * P := by
    have := Nat.lt_floor_add_one (L / (2 * Real.pi))
    calc 1 = (L / (2 * Real.pi)) * P := by dsimp [P]; field_simp [hL.ne', Real.pi_ne_zero]
      _ < ((M : ℝ) + 1) * P := by gcongr
  have hG_int : IntervalIntegrable (fun s ↦ g s * Real.sin (L * s)) volume 0 1 :=
    hg_int.mul_continuousOn
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨hsum_eq, hper_nn⟩ := integral_sin_periods_nonneg hg_anti hg_int hL M hMP_le
  have hsplit : ∫ s in (0 : ℝ)..1, g s * Real.sin (L * s) =
      (∑ m ∈ Finset.range M, ∫ s in ((m : ℝ) * P)..(((m : ℝ) + 1) * P), g s * Real.sin (L * s)) +
        ∫ s in ((M : ℝ) * P)..1, g s * Real.sin (L * s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_mono_Icc hG_int ⟨le_rfl, zero_le_one⟩ ⟨hMP_nn, hMP_le⟩)
        (intervalIntegrable_mono_Icc hG_int ⟨hMP_nn, hMP_le⟩ ⟨zero_le_one, le_rfl⟩), hsum_eq]
  refine ⟨hMP_le, hsplit, hper_nn, ?_⟩
  rcases le_or_gt 1 ((M : ℝ) * P + H) with hle | hlt
  · have hpos_on : ∀ s ∈ Set.Ioo ((M : ℝ) * P) 1, 0 < g s * Real.sin (L * s) := fun s hs ↦ by
      rw [show L * s = L * (s - M * P) + (M : ℤ) * (2 * Real.pi) by
        dsimp [P]; field_simp [hL.ne']; push_cast; ring, Real.sin_add_int_mul_two_pi]
      exact mul_pos (hg_pos s ⟨by linarith [hs.1], hs.2⟩)
        (sin_mul_pos_of_mem_Ioo_half hL ⟨by linarith [hs.1], by linarith [hs.2, hle]⟩)
    exact ⟨intervalIntegral_nonneg_of_Ioo hMP_le fun s hs ↦ (hpos_on s hs).le, fun hlt_MP ↦
      intervalIntegral.intervalIntegral_pos_of_pos_on
        (intervalIntegrable_mono_Icc hG_int ⟨hMP_nn, hMP_le⟩ ⟨zero_le_one, le_rfl⟩)
        hpos_on hlt_MP⟩
  · set r' : ℝ := 1 - ((M : ℝ) * P + H)
    have hr'_pos : 0 < r' := by linarith
    have hr'_lt : r' < H := by linarith [h1_lt, hP2H]
    obtain ⟨hint1u, hi1⟩ := integral_sin_shift_eq (L := L) (c := (M : ℝ) * P) (d := H) (sgn := 1)
      hg_int hMP_nn hH_pos.le hlt.le (fun u ↦ by rw [one_mul]; exact sin_mul_add_period hL M u)
    obtain ⟨hint2u, hi2⟩ := integral_sin_shift_eq (L := L) (c := (M : ℝ) * P + H) (d := r')
      (sgn := -1) hg_int (by linarith) hr'_pos.le (by dsimp [r']; linarith)
      (fun u ↦ by rw [neg_one_mul, ← add_assoc]; exact sin_mul_add_period_add_half hL M u)
    have hint1a := intervalIntegrable_mono_Icc hint1u ⟨le_rfl, hH_pos.le⟩ ⟨hr'_pos.le, hr'_lt.le⟩
    have hint1b := intervalIntegrable_mono_Icc hint1u ⟨hr'_pos.le, hr'_lt.le⟩ ⟨hH_pos.le, le_rfl⟩
    have hi2' : ∫ s in ((M : ℝ) * P + H)..1, g s * Real.sin (L * s) =
        -∫ u in (0 : ℝ)..r', g (u + ((M : ℝ) * P + H)) * Real.sin (L * u) := by
      rw [show (1 : ℝ) = (M : ℝ) * P + H + r' by dsimp [r']; ring, hi2, neg_one_mul]
    have htail_eq : ∫ s in ((M : ℝ) * P)..1, g s * Real.sin (L * s) =
        (∫ u in (0 : ℝ)..r', (g (u + M * P) - g (u + M * P + H)) * Real.sin (L * u)) +
          ∫ u in r'..H, g (u + M * P) * Real.sin (L * u) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_mono_Icc hG_int ⟨hMP_nn, hMP_le⟩ ⟨by linarith, hlt.le⟩)
          (intervalIntegrable_mono_Icc hG_int ⟨by linarith, hlt.le⟩ ⟨zero_le_one, le_rfl⟩),
        hi1, hi2', one_mul, ← intervalIntegral.integral_add_adjacent_intervals hint1a hint1b,
        add_assoc, add_comm (∫ u in r'..H, _), ← add_assoc, ← sub_eq_add_neg,
        ← intervalIntegral.integral_sub hint1a hint2u]
      congr 1; exact intervalIntegral.integral_congr fun u _ ↦ by simp [add_assoc]; ring
    have ha_nn : 0 ≤ ∫ u in (0 : ℝ)..r',
        (g (u + M * P) - g (u + M * P + H)) * Real.sin (L * u) :=
      intervalIntegral_nonneg_of_Ioo hr'_pos.le fun u hu ↦ mul_nonneg (sub_nonneg.mpr
        (hg_anti ⟨by linarith [hu.1], by linarith [hu.2, hlt]⟩
          ⟨by linarith [hu.1, hH_pos], by linarith [hu.2, r']⟩ (by linarith)))
        (sin_mul_pos_of_mem_Ioo_half hL ⟨hu.1, hu.2.trans hr'_lt⟩).le
    have hb_pos : 0 < ∫ u in r'..H, g (u + M * P) * Real.sin (L * u) :=
      intervalIntegral.intervalIntegral_pos_of_pos_on hint1b (fun u hu ↦ mul_pos
        (hg_pos _ ⟨by linarith [hu.1, hr'_pos], by linarith [hu.2, hlt]⟩)
        (sin_mul_pos_of_mem_Ioo_half hL ⟨hr'_pos.trans hu.1, hu.2⟩)) hr'_lt
    rw [htail_eq]; exact ⟨by linarith, fun _ ↦ by linarith⟩

/-- Nonnegativity of sine moments of positive nonincreasing functions on `(0, 1)`. -/
theorem integral_sin_nonneg_of_antitoneOn {g : ℝ → ℝ}
    (hg_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < g s) (hg_anti : AntitoneOn g (Set.Ioo (0 : ℝ) 1))
    (hg_int : IntervalIntegrable g volume 0 1) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ ∫ s in (0 : ℝ)..1, g s * Real.sin (L * s) := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simp
  obtain ⟨_, hsplit, hper_nn, htail_nn, _⟩ :=
    integral_sin_split_and_tail hg_pos hg_anti hg_int hL_pos
  rw [hsplit]; exact add_nonneg (Finset.sum_nonneg hper_nn) htail_nn

/-- Strict positivity of sine moments of positive nonincreasing functions on `(0, 1)` when `L > 0`
is not an integer multiple of `2π`. -/
theorem integral_sin_pos_of_antitoneOn_of_not_mul_two_pi {g : ℝ → ℝ}
    (hg_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < g s) (hg_anti : AntitoneOn g (Set.Ioo (0 : ℝ) 1))
    (hg_int : IntervalIntegrable g volume 0 1) {L : ℝ} (hL : 0 < L)
    (hL_ne : ∀ k : ℤ, L ≠ 2 * (k : ℝ) * Real.pi) :
    0 < ∫ s in (0 : ℝ)..1, g s * Real.sin (L * s) := by
  obtain ⟨hMP_le, hsplit, hper_nn, _, htail_pos⟩ :=
    integral_sin_split_and_tail hg_pos hg_anti hg_int hL
  set P : ℝ := 2 * Real.pi / L; set M : ℕ := Nat.floor (L / (2 * Real.pi))
  have hMP_lt : (M : ℝ) * P < 1 := lt_of_le_of_ne hMP_le fun heq ↦ hL_ne M (by
    have h1 : L * ((M : ℝ) * P) = L := by rw [heq, mul_one]
    dsimp [P] at h1; field_simp [hL.ne'] at h1; push_cast; linarith)
  rw [hsplit]; exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg hper_nn) (htail_pos hMP_lt)

/-- **Sine-moment positivity lemma.** For a positive nonincreasing integrable function `g` on
`(0, 1)` and `L > 0`, the sine moment `∫ s in 0..1, g s * Real.sin (L * s)` is strictly positive
whenever either `L ∉ 2πℤ`, or `L = 2 M π` (`M ≥ 1`) and `g` is not piecewise constant on the
`M` subintervals `(m/M, (m+1)/M)` (`Lommel.tex:200-206`). -/
theorem integral_sin_pos_of_antitoneOn {g : ℝ → ℝ}
    (hg_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < g s) (hg_anti : AntitoneOn g (Set.Ioo (0 : ℝ) 1))
    (hg_int : IntervalIntegrable g volume 0 1) {L : ℝ} (hL : 0 < L)
    (hnc : ∀ M : ℕ, 1 ≤ M → L = 2 * (M : ℝ) * Real.pi →
      ¬ ∃ c : Fin M → ℝ, ∀ m : Fin M,
        ∀ s ∈ Set.Ioo ((m : ℝ) / M) (((m : ℝ) + 1) / M), g s = c m) :
    0 < ∫ s in (0 : ℝ)..1, g s * Real.sin (L * s) := by
  by_cases hmul : ∃ k : ℤ, L = 2 * (k : ℝ) * Real.pi
  · obtain ⟨k, hk⟩ := hmul
    have hk_pos : 0 < k := by exact_mod_cast (by nlinarith [Real.pi_pos, hL, hk] : (0 : ℝ) < k)
    let M : ℕ := Int.toNat k; have hM_ge : 1 ≤ M := by omega
    have hkM : (k : ℝ) = (M : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hk_pos.le).symm
    have hLM : L = 2 * (M : ℝ) * Real.pi := by rw [hk, hkM]
    refine lt_of_le_of_ne (integral_sin_nonneg_of_antitoneOn hg_pos hg_anti hg_int hL.le)
      fun heq0 ↦ (hnc M hM_ge hLM) ?_
    set P : ℝ := 2 * Real.pi / L
    have hP_eq : P = 1 / (M : ℝ) := by dsimp [P]; rw [hLM]; field_simp [Real.pi_ne_zero]
    have hMP1 : (M : ℝ) * P = 1 := by rw [hP_eq]; field_simp
    obtain ⟨hsum_eq, hper_nn⟩ := integral_sin_periods_nonneg hg_anti hg_int hL M hMP1.le
    rw [← hMP1, hsum_eq] at heq0
    have hper0 := (Finset.sum_eq_zero_iff_of_nonneg hper_nn).mp heq0.symm
    refine ⟨fun m : Fin M ↦ g ((m : ℝ) * P + Real.pi / L), fun m s hs ↦ ?_⟩
    have hm1 : (((m : ℕ) : ℝ) + 1) * P ≤ 1 := by
      rw [hP_eq]; have : ((m : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast m.isLt
      nlinarith [show (0 : ℝ) < 1 / (M : ℝ) by positivity]
    have hs' : s ∈ Set.Ioo (((m : ℕ) : ℝ) * P) ((((m : ℕ) : ℝ) + 1) * P) := by
      simpa [hP_eq, div_eq_mul_inv, mul_comm, mul_assoc] using hs
    exact period_integral_eq_zero_imp_const hg_anti hg_int hL m.1 hm1
      (hper0 m.1 (Finset.mem_range.mpr m.isLt)) s hs'
  · push Not at hmul
    exact integral_sin_pos_of_antitoneOn_of_not_mul_two_pi hg_pos hg_anti hg_int hL hmul

/-- When `y ≠ 0`, `s ↦ f (1 - s) * Real.cosh (y * (1 - s))` is never piecewise constant on
`(m/M, (m+1)/M)` for positive nondecreasing `f`. -/
theorem not_piecewise_const_mul_cosh_rev {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t) (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    {y : ℝ} (hy : y ≠ 0) {M : ℕ} (hM : 1 ≤ M) :
    ¬ ∃ c : Fin M → ℝ, ∀ m : Fin M, ∀ s ∈ Set.Ioo ((m : ℝ) / M) (((m : ℝ) + 1) / M),
      f (1 - s) * Real.cosh (y * (1 - s)) = c m := by
  rintro ⟨c, hc⟩
  let s₁ : ℝ := 1 / (3 * (M : ℝ)); let s₂ : ℝ := 2 / (3 * (M : ℝ))
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hM_ge : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hs₁_lt : s₁ < 1 / (M : ℝ) := by rw [div_lt_div_iff₀ (by positivity) hM_pos]; linarith
  have hs₂_lt : s₂ < 1 / (M : ℝ) := by rw [div_lt_div_iff₀ (by positivity) hM_pos]; linarith
  have hs₁_mem : s₁ ∈ Set.Ioo ((0 : ℝ) / M) (((0 : ℝ) + 1) / M) := by
    simpa only [zero_div, zero_add] using ⟨(by dsimp [s₁]; positivity : 0 < s₁), hs₁_lt⟩
  have hs₂_mem : s₂ ∈ Set.Ioo ((0 : ℝ) / M) (((0 : ℝ) + 1) / M) := by
    simpa only [zero_div, zero_add] using ⟨(by dsimp [s₂]; positivity : 0 < s₂), hs₂_lt⟩
  have hs₁₀ : 1 - s₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (hs₁_lt.trans_le (div_le_self zero_le_one hM_ge)), sub_lt_self 1 (by positivity)⟩
  have hs₂₀ : 1 - s₂ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (hs₂_lt.trans_le (div_le_self zero_le_one hM_ge)), sub_lt_self 1 (by positivity)⟩
  have hs₂₁ : s₁ < s₂ := div_lt_div_of_pos_right (by norm_num) (by positivity)
  have hle_f : f (1 - s₂) ≤ f (1 - s₁) := hf_mono hs₂₀ hs₁₀ (by linarith)
  have hlt_cosh : Real.cosh (y * (1 - s₂)) < Real.cosh (y * (1 - s₁)) := by
    refine Real.cosh_lt_cosh.mpr ?_
    rw [abs_mul, abs_mul, abs_of_pos hs₂₀.1, abs_of_pos hs₁₀.1]
    exact mul_lt_mul_of_pos_left (by linarith) (abs_pos.mpr hy)
  nlinarith [hc ⟨0, hM⟩ s₁ (by simpa using hs₁_mem), hc ⟨0, hM⟩ s₂ (by simpa using hs₂_mem),
    hf_pos (1 - s₂) hs₂₀, Real.cosh_pos (y * (1 - s₂))]

/-- Under `SteadyGrowth f`, `f` is never piecewise constant on `(m/M, (m+1)/M)`. -/
theorem not_piecewise_const_of_steadyGrowth {f : ℝ → ℝ} (hf_sg : SteadyGrowth f)
    {M : ℕ} (hM : 1 ≤ M) :
    ¬ ∃ c : Fin M → ℝ, ∀ m : Fin M, ∀ s ∈ Set.Ioo ((m : ℝ) / M) (((m : ℝ) + 1) / M),
      f s = c m := by
  rw [steadyGrowth_def] at hf_sg; rintro ⟨c, hc⟩; apply hf_sg
  refine ⟨(Finset.range (M + 1)).image fun k : ℕ ↦ (k : ℚ) / (M : ℚ),
    fun a b ha0 hab hb1 hdisj ↦ ?_⟩
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  let m : ℕ := Nat.floor ((M : ℝ) * a)
  have hMa0 : 0 ≤ (M : ℝ) * a := mul_nonneg hM_pos.le ha0
  have hm_lt : m < M := by
    exact_mod_cast (Nat.floor_le hMa0).trans_lt (by nlinarith : (M : ℝ) * a < M)
  have hm_le : (m : ℝ) / M ≤ a := by rw [div_le_iff₀ hM_pos, mul_comm]; exact Nat.floor_le hMa0
  have hm_ge : b ≤ ((m : ℝ) + 1) / M := by
    by_contra hlt; push Not at hlt
    have hlt' : a < ((m : ℝ) + 1) / M := by
      rw [lt_div_iff₀ hM_pos, mul_comm]; exact Nat.lt_floor_add_one ((M : ℝ) * a)
    let q : ℚ := ((m + 1 : ℕ) : ℚ) / (M : ℚ)
    have hq_mem : q ∈ (Finset.range (M + 1)).image fun k : ℕ ↦ (k : ℚ) / (M : ℚ) :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_lt))
    have hq_real : (q : ℝ) = ((m : ℝ) + 1) / M := by dsimp [q]; push_cast; rfl
    exact hdisj q hq_mem ⟨by linarith, by linarith⟩
  exact ⟨c ⟨m, hm_lt⟩, fun t ht ↦
    hc ⟨m, hm_lt⟩ t ⟨lt_of_le_of_lt hm_le ht.1, lt_of_lt_of_le ht.2 hm_ge⟩⟩

private lemma steadyGrowth_comp_one_sub {f : ℝ → ℝ} (hf_sg : SteadyGrowth f) :
    SteadyGrowth fun t ↦ f (1 - t) := by
  rw [steadyGrowth_def] at hf_sg ⊢; rintro ⟨S, hS⟩; apply hf_sg
  refine ⟨S.image (1 - ·), fun a b ha0 hab hb1 hdisj ↦ ?_⟩
  obtain ⟨c, hc⟩ := hS (1 - b) (1 - a) (by linarith) (by linarith) (by linarith) fun q hq hqab ↦
    hdisj (1 - q) (Finset.mem_image_of_mem _ hq) ⟨by push_cast; linarith, by push_cast; linarith⟩
  exact ⟨c, fun t ht ↦ by simpa using hc (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

/-- Under `SteadyGrowth f`, `s ↦ f (1 - s)` is never piecewise constant on `(m/M, (m+1)/M)`. -/
theorem not_piecewise_const_rev_of_steadyGrowth {f : ℝ → ℝ} (hf_sg : SteadyGrowth f)
    {M : ℕ} (hM : 1 ≤ M) :
    ¬ ∃ c : Fin M → ℝ, ∀ m : Fin M, ∀ s ∈ Set.Ioo ((m : ℝ) / M) (((m : ℝ) + 1) / M),
      f (1 - s) = c m :=
  not_piecewise_const_of_steadyGrowth (steadyGrowth_comp_one_sub hf_sg) hM

/-- If `0 < f s` on `(0, 1)` and `f s → 0` as `s → 1⁻`, then `f` is never piecewise constant on
`(m/M, (m+1)/M)`. -/
theorem not_piecewise_const_of_tendsto_zero {f : ℝ → ℝ}
    (hf_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < f s)
    (hf_lim : Filter.Tendsto f (𝓝[<] 1) (𝓝 0)) {M : ℕ} (hM : 1 ≤ M) :
    ¬ ∃ c : Fin M → ℝ, ∀ m : Fin M, ∀ s ∈ Set.Ioo ((m : ℝ) / M) (((m : ℝ) + 1) / M),
      f s = c m := by
  rintro ⟨c, hc⟩; have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  let mLast : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
  have hlast_eq : (((mLast : ℕ) : ℝ) + 1) / M = 1 := by
    dsimp [mLast]
    rw [show ((M - 1 : ℕ) : ℝ) + 1 = M by exact_mod_cast Nat.sub_add_cancel hM, div_self hM_pos.ne']
  have hlt1 : ((mLast : ℕ) : ℝ) / M < 1 := by
    rw [← hlast_eq]; exact div_lt_div_of_pos_right (by linarith) hM_pos
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), f s = c mLast := by
    filter_upwards [Ioo_mem_nhdsLT hlt1] with s hs
    exact hc mLast s ⟨hs.1, by simpa [hlast_eq] using hs.2⟩
  have hc0 : c mLast = 0 := (tendsto_nhds_unique (hf_lim.congr' hev) tendsto_const_nhds).symm
  let s₀ : ℝ := (((mLast : ℕ) : ℝ) / M + 1) / 2
  have hs₀_last : s₀ ∈ Set.Ioo (((mLast : ℕ) : ℝ) / M) ((((mLast : ℕ) : ℝ) + 1) / M) := by
    rw [hlast_eq]; exact ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  have hs₀_01 : s₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hlast_eq] at hs₀_last; exact ⟨lt_of_le_of_lt (by positivity) hs₀_last.1, hs₀_last.2⟩
  linarith [hf_pos s₀ hs₀_01, hc mLast s₀ hs₀_last, hc0]

/-- Vertical-line real part formula for `szegoW θ f (a + y * I)`. -/
theorem szegoW_re_add_mul_I (θ : ℝ) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (a y : ℝ) :
    (szegoW θ f (a + y * Complex.I)).re =
      ∫ t in (0 : ℝ)..1, f t * Real.cos (a * t - θ) * Real.cosh (y * t) := by
  rw [szegoW_def]
  have hi := szegoW_integrand_integrable (θ := θ) hf ((a : ℂ) + y * Complex.I)
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hi]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have harg : ((a : ℂ) + y * Complex.I) * t - θ =
      ((a * t - θ : ℝ) : ℂ) + ((y * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [Complex.reCLM_apply, harg, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
  simp only [Complex.mul_re, Complex.sub_re, Complex.mul_im, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma neg_one_zpow_sq (m : ℤ) : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
  rcases Int.even_or_odd m with hm | hm <;> simp [hm.neg_one_zpow]

private lemma neg_one_zpow_mul_succ (m : ℤ) : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1) = -1 := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, ← mul_assoc, neg_one_zpow_sq, one_mul]

private lemma szegoW_re_vertical_shift {θ : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (k : ℤ) (y : ℝ) :
    let a : ℝ := ((k : ℝ) - 1 / 2) * Real.pi + θ
    (szegoW θ f (a + y * Complex.I)).re =
      (-1 : ℝ) ^ (k + 1) * ∫ s in (0 : ℝ)..1,
        (f (1 - s) * Real.cosh (y * (1 - s))) * Real.sin (a * s) := by
  intro a
  rw [szegoW_re_add_mul_I θ hf a y]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t ↦ f t * Real.cos (a * t - θ) * Real.cosh (y * t)) 1 (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hcos : Real.cos (a * (1 - s) - θ) = (-1 : ℝ) ^ (k + 1) * Real.sin (a * s) := by
    have haθ : a * (1 - s) - θ = (-(a * s) - Real.pi / 2) + (k : ℝ) * Real.pi := by
      dsimp [a]; ring
    rw [haθ, Real.cos_add_int_mul_pi, Real.cos_sub_pi_div_two, Real.sin_neg,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
    ring
  rw [hcos]; ring

private lemma integral_rev_cosh_sin_pos {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1)
    {c : ℝ} (hc_pos : 0 < c)
    (hy_or : ∀ y : ℝ, y = 0 → SteadyGrowth f ∨ ∀ m : ℤ, c ≠ 2 * (m : ℝ) * Real.pi)
    (y : ℝ) :
    0 < ∫ s in (0 : ℝ)..1, (f (1 - s) * Real.cosh (y * (1 - s))) * Real.sin (c * s) := by
  let g : ℝ → ℝ := fun s ↦ f (1 - s) * Real.cosh (y * (1 - s))
  have hg_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < g s := fun s hs ↦
    mul_pos (hf_pos (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩) (Real.cosh_pos _)
  have hg_anti : AntitoneOn g (Set.Ioo (0 : ℝ) 1) := fun s₁ hs₁ s₂ hs₂ _ ↦ by
    have h1 : 1 - s₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩
    have h2 : 1 - s₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩
    have hcosh_le : Real.cosh (y * (1 - s₂)) ≤ Real.cosh (y * (1 - s₁)) := by
      refine Real.cosh_le_cosh.mpr ?_
      rw [abs_mul, abs_mul, abs_of_pos h1.1, abs_of_pos h2.1]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg y)
    exact mul_le_mul (hf_mono h1 h2 (by linarith)) hcosh_le (Real.cosh_pos _).le (hf_pos _ h2).le
  have hg_int : IntervalIntegrable g volume 0 1 :=
    (by simpa using (hf_int.comp_sub_left 1).symm :
      IntervalIntegrable (fun s ↦ f (1 - s)) volume 0 1).mul_continuousOn
      (Real.continuous_cosh.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  refine integral_sin_pos_of_antitoneOn hg_pos hg_anti hg_int hc_pos fun M hM haM ↦ ?_
  by_cases hy0 : y = 0
  · subst hy0
    rcases hy_or 0 rfl with hsg | hne
    · simpa [g] using not_piecewise_const_rev_of_steadyGrowth hsg hM
    · exact absurd haM (hne M)
  · exact not_piecewise_const_mul_cosh_rev hf_pos hf_mono hy0 hM

private lemma exp_neg_I_mul_int_pi (m : ℤ) :
    Complex.exp (-Complex.I * ((m : ℝ) * Real.pi)) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
  have heq : -Complex.I * (((m : ℝ) : ℂ) * (Real.pi : ℂ)) =
      (((-(m : ℝ) * Real.pi : ℝ) : ℂ)) * Complex.I := by push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I,
    show -(m : ℝ) * Real.pi = ((-m : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.cos_int_mul_pi, Real.sin_int_mul_pi, zpow_neg, ← inv_zpow]
  norm_num

/-- Positivity of rotated vertical values of `szegoW θ f` at `a = (k - 1/2)π + θ > 0`. -/
theorem szegoW_re_vertical_pos_of_pos {θ : ℝ} {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1)
    {k : ℤ} (ha_pos : 0 < ((k : ℝ) - 1 / 2) * Real.pi + θ)
    (hy_or : ∀ y : ℝ, y = 0 → SteadyGrowth f ∨
      ∀ m : ℤ, ((k : ℝ) - 1 / 2) * Real.pi + θ ≠ 2 * (m : ℝ) * Real.pi)
    (y : ℝ) :
    let a : ℝ := ((k : ℝ) - 1 / 2) * Real.pi + θ
    0 < (Complex.exp (-Complex.I * (((k + 1 : ℤ) : ℝ) * Real.pi)) *
      szegoW θ f (a + y * Complex.I)).re := by
  intro a
  rw [exp_neg_I_mul_int_pi (k + 1), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, szegoW_re_vertical_shift hf_int k y, ← mul_assoc, neg_one_zpow_sq, one_mul]
  exact integral_rev_cosh_sin_pos hf_pos hf_mono hf_int ha_pos hy_or y

/-- Positivity of rotated vertical values of `szegoW θ f` at `a = (k - 1/2)π + θ < 0`. -/
theorem szegoW_re_vertical_pos_of_neg {θ : ℝ} {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1)
    {k : ℤ} (ha_neg : ((k : ℝ) - 1 / 2) * Real.pi + θ < 0)
    (hy_or : ∀ y : ℝ, y = 0 → SteadyGrowth f ∨
      ∀ m : ℤ, -(((k : ℝ) - 1 / 2) * Real.pi + θ) ≠ 2 * (m : ℝ) * Real.pi)
    (y : ℝ) :
    let a : ℝ := ((k : ℝ) - 1 / 2) * Real.pi + θ
    0 < (Complex.exp (-Complex.I * ((k : ℝ) * Real.pi)) *
      szegoW θ f (a + y * Complex.I)).re := by
  intro a
  rw [exp_neg_I_mul_int_pi k, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, szegoW_re_vertical_shift hf_int k y, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  have hfn : (fun s ↦ (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (k + 1) *
      (f (1 - s) * Real.cosh (y * (1 - s)) * Real.sin (a * s)))) =
      fun s ↦ (f (1 - s) * Real.cosh (y * (1 - s))) * Real.sin ((-a) * s) := by
    funext s
    rw [← mul_assoc ((-1 : ℝ) ^ k), neg_one_zpow_mul_succ k, neg_mul a s, Real.sin_neg]
    ring
  rw [hfn]
  exact integral_rev_cosh_sin_pos hf_pos hf_mono hf_int (neg_pos.mpr ha_neg) hy_or y

/-! ### 4. Laplace Horizontal-Edge Positivity -/

private lemma szegoW_rot_upper_re (θ : ℝ) {f : ℝ → ℝ} (hf_int : IntervalIntegrable f volume 0 1)
    (x Y : ℝ) :
    (Complex.exp (Complex.I * (x - θ)) * szegoW θ f (x + Y * Complex.I)).re =
      ∫ t in (0 : ℝ)..1, f t * (Real.exp (Y * t) * Real.cos (x * (1 - t)) +
        Real.exp (-Y * t) * Real.cos (x * (1 + t) - 2 * θ)) / 2 := by
  rw [szegoW_def, ← intervalIntegral.integral_const_mul]
  have hi : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (Complex.I * (x - θ)) *
      ((f t : ℂ) * Complex.cos ((x + Y * Complex.I) * t - θ))) volume 0 1 :=
    (szegoW_integrand_integrable (θ := θ) hf_int (x + Y * Complex.I)).const_mul _
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hi]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Complex.reCLM_apply]
  have hcos : Complex.cos (((x : ℂ) + Y * Complex.I) * t - θ) =
      (Complex.exp (Complex.I * (((x : ℂ) + Y * Complex.I) * t - θ)) +
        Complex.exp (-Complex.I * (((x : ℂ) + Y * Complex.I) * t - θ))) / 2 := by
    rw [Complex.cos]; congr 1; ring_nf
  have h1 : Complex.exp (Complex.I * (x - θ)) *
      Complex.exp (Complex.I * (((x : ℂ) + Y * Complex.I) * t - θ)) =
      Complex.exp (((-Y * t : ℝ) : ℂ) + ((x * (1 + t) - 2 * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring_nf; simp [Complex.I_sq]; ring
  have h2 : Complex.exp (Complex.I * (x - θ)) *
      Complex.exp (-Complex.I * (((x : ℂ) + Y * Complex.I) * t - θ)) =
      Complex.exp (((Y * t : ℝ) : ℂ) + ((x * (1 - t) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring_nf; simp [Complex.I_sq]
  have hprod : Complex.exp (Complex.I * (x - θ)) *
        ((f t : ℂ) * Complex.cos (((x : ℂ) + Y * Complex.I) * t - θ)) =
      (f t : ℂ) * (Complex.exp (((-Y * t : ℝ) : ℂ) +
          ((x * (1 + t) - 2 * θ : ℝ) : ℂ) * Complex.I) +
        Complex.exp (((Y * t : ℝ) : ℂ) + ((x * (1 - t) : ℝ) : ℂ) * Complex.I)) / 2 := by
    rw [hcos, ← h1, ← h2]; ring
  have hre_exp (u v : ℝ) :
      (Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I)).re = Real.exp u * Real.cos v := by
    rw [Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hprod]
  simp only [Complex.div_ofNat_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.add_re, hre_exp]
  ring

/-- **Laplace horizontal-edge positivity.** For any `θ : ℝ`, positive nondecreasing integrable `f`
on `(0, 1)`, and bounded `x ∈ [a, b]`, the rotated values of `szegoW θ f` along `Im z = ±Y` have
strictly positive real part uniformly for all sufficiently large `Y` (`Lommel.tex:200-206`,
`495-502`). -/
theorem szegoW_horizontal_rot_pos (θ : ℝ) {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t) (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (a b : ℝ) :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y ≥ Y₀, ∀ x ∈ Set.Icc a b,
      0 < (Complex.exp (Complex.I * (x - θ)) * szegoW θ f (x + Y * Complex.I)).re ∧
      0 < (Complex.exp (-Complex.I * (x - θ)) * szegoW θ f (x - Y * Complex.I)).re := by
  let M : ℝ := max (|a| + |b|) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := min (1 / 2 : ℝ) (Real.pi / (3 * M))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos Real.pi_pos (by positivity))
  have h1δ : 1 - δ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [min_le_left (1 / 2 : ℝ) (Real.pi / (3 * M))], by linarith⟩
  have hf1δ : 0 < f (1 - δ) := hf_pos (1 - δ) h1δ
  let If : ℝ := ∫ t in (0 : ℝ)..1, f t
  have hIf_nn : 0 ≤ If := intervalIntegral_nonneg_of_Ioo zero_le_one fun t ht ↦ (hf_pos t ht).le
  let Y₀ : ℝ := max 1 (8 * If / (f (1 - δ) * δ ^ 2) + 1)
  refine ⟨Y₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun Y hY x hx ↦ ?_⟩
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hY)
  have hcos_lb (ft et B c : ℝ) (hft : 0 ≤ ft) (het : 0 ≤ et) (hB : et ≤ B) (hc : -1 ≤ c) :
      -(B / 2 * ft) ≤ ft * (et * c) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hc het
    have h2 := mul_le_mul_of_nonneg_left (by linarith : -B ≤ et * c) hft; linarith
  have hupper : 0 < (Complex.exp (Complex.I * (x - θ)) * szegoW θ f (x + Y * Complex.I)).re := by
    rw [szegoW_rot_upper_re θ hf_int x Y]
    have hx_abs : |x| ≤ M := (abs_le.mpr ⟨by linarith [hx.1, neg_le_abs a, abs_nonneg b],
      by linarith [hx.2, le_abs_self b, abs_nonneg a]⟩).trans (le_max_left _ _)
    let φ₁ : ℝ → ℝ := fun t ↦ f t * (Real.exp (Y * t) * Real.cos (x * (1 - t))) / 2
    let φ₂ : ℝ → ℝ := fun t ↦ f t * (Real.exp (-Y * t) * Real.cos (x * (1 + t) - 2 * θ)) / 2
    have hφ₁_int : IntervalIntegrable φ₁ volume 0 1 := by
      simpa [φ₁, mul_div_assoc] using
        hf_int.mul_continuousOn (Continuous.continuousOn (by fun_prop))
    have hφ₂_int : IntervalIntegrable φ₂ volume 0 1 := by
      simpa [φ₂, mul_div_assoc] using
        hf_int.mul_continuousOn (Continuous.continuousOn (by fun_prop))
    rw [show (fun t ↦ f t * (Real.exp (Y * t) * Real.cos (x * (1 - t)) +
          Real.exp (-Y * t) * Real.cos (x * (1 + t) - 2 * θ)) / 2) = fun t ↦ φ₁ t + φ₂ t by
        funext t; dsimp [φ₁, φ₂]; ring, intervalIntegral.integral_add hφ₁_int hφ₂_int]
    have hφ₁_0 := intervalIntegrable_mono_Icc hφ₁_int ⟨le_rfl, zero_le_one⟩ ⟨h1δ.1.le, h1δ.2.le⟩
    have hφ₁_1 := intervalIntegrable_mono_Icc hφ₁_int ⟨h1δ.1.le, h1δ.2.le⟩ ⟨zero_le_one, le_rfl⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hφ₁_0 hφ₁_1]
    have hlb_main : f (1 - δ) / 4 * ((Real.exp Y - Real.exp (Y * (1 - δ))) / Y) ≤
        ∫ t in (1 - δ)..1, φ₁ t := by
      have hint_exp :
          IntervalIntegrable (fun t ↦ f (1 - δ) / 4 * Real.exp (Y * t)) volume (1 - δ) 1 :=
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable
      have hexp_int : ∫ t in (1 - δ)..1, f (1 - δ) / 4 * Real.exp (Y * t) =
          f (1 - δ) / 4 * ((Real.exp Y - Real.exp (Y * (1 - δ))) / Y) := by
        have hderiv : ∀ t ∈ Set.uIcc (1 - δ) 1,
            HasDerivAt (fun s : ℝ ↦ f (1 - δ) / 4 * (Real.exp (Y * s) / Y))
              (f (1 - δ) / 4 * Real.exp (Y * t)) t := fun t _ ↦ by
          have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (Y * s)) (Real.exp (Y * t) * Y) t :=
            ((Real.hasDerivAt_exp (Y * t)).comp t ((hasDerivAt_id t).const_mul Y)).congr_deriv
              (by ring)
          exact ((hd.div_const Y).congr_deriv (mul_div_cancel_right₀ _ hY_pos.ne')).const_mul _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_exp,
          mul_one, ← mul_sub, sub_div]
      rw [← hexp_int]
      have hsub_nn : 0 ≤ ∫ t in (1 - δ)..1, (φ₁ t - f (1 - δ) / 4 * Real.exp (Y * t)) := by
        refine intervalIntegral_nonneg_of_Ioo h1δ.2.le fun t ht ↦ ?_
        have hf_le : f (1 - δ) ≤ f t := hf_mono h1δ ⟨h1δ.1.trans ht.1, ht.2⟩ ht.1.le
        have hcos_ge : 1 / 2 ≤ Real.cos (x * (1 - t)) := by
          have harg_le : |x * (1 - t)| ≤ Real.pi / 3 := calc
            |x * (1 - t)| = |x| * (1 - t) := by rw [abs_mul, abs_of_pos (sub_pos.mpr ht.2)]
            _ ≤ M * δ := mul_le_mul hx_abs (by linarith [ht.1]) (by linarith [ht.2]) (by positivity)
            _ ≤ M * (Real.pi / (3 * M)) := by gcongr; exact min_le_right _ _
            _ = Real.pi / 3 := by field_simp [hM_pos.ne']
          rw [← Real.cos_pi_div_three, ← Real.cos_abs (x * (1 - t))]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨abs_nonneg _, harg_le.trans (by linarith [Real.pi_pos])⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ harg_le
        have hprod := mul_le_mul hf_le hcos_ge (by norm_num) (hf_pos _ ⟨h1δ.1.trans ht.1, ht.2⟩).le
        have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (Y * t)).le
        dsimp [φ₁]; linarith
      rw [intervalIntegral.integral_sub hφ₁_1 hint_exp] at hsub_nn; linarith
    have hlb_tail1 : -(Real.exp (Y * (1 - δ)) / 2 * If) ≤ ∫ t in (0 : ℝ)..(1 - δ), φ₁ t := by
      have hf_0 := intervalIntegrable_mono_Icc hf_int ⟨le_rfl, zero_le_one⟩ ⟨h1δ.1.le, h1δ.2.le⟩
      have hf_1 := intervalIntegrable_mono_Icc hf_int ⟨h1δ.1.le, h1δ.2.le⟩ ⟨zero_le_one, le_rfl⟩
      have hIf_le : ∫ t in (0 : ℝ)..(1 - δ), f t ≤ If := by
        have h1_nn : 0 ≤ ∫ t in (1 - δ)..1, f t := intervalIntegral_nonneg_of_Ioo h1δ.2.le
          fun t ht ↦ (hf_pos t ⟨h1δ.1.trans ht.1, ht.2⟩).le
        linarith [intervalIntegral.integral_add_adjacent_intervals hf_0 hf_1]
      have hsub_nn : 0 ≤ ∫ t in (0 : ℝ)..(1 - δ), (φ₁ t + Real.exp (Y * (1 - δ)) / 2 * f t) := by
        refine intervalIntegral_nonneg_of_Ioo h1δ.1.le fun t ht ↦ ?_
        have h := hcos_lb (f t) (Real.exp (Y * t)) (Real.exp (Y * (1 - δ))) (Real.cos (x * (1 - t)))
          (hf_pos t ⟨ht.1, ht.2.trans h1δ.2⟩).le (Real.exp_pos _).le (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left ht.2.le hY_pos.le)) (Real.neg_one_le_cos _)
        dsimp [φ₁]; linarith
      rw [intervalIntegral.integral_add hφ₁_0 (hf_0.const_mul _),
        intervalIntegral.integral_const_mul] at hsub_nn
      linarith [mul_le_mul_of_nonneg_left hIf_le (by positivity : 0 ≤ Real.exp (Y * (1 - δ)) / 2)]
    have hlb_tail2 : -(If / 2) ≤ ∫ t in (0 : ℝ)..1, φ₂ t := by
      have hsub_nn : 0 ≤ ∫ t in (0 : ℝ)..1, (φ₂ t + f t / 2) :=
        intervalIntegral_nonneg_of_Ioo zero_le_one fun t ht ↦ by
          have h := hcos_lb (f t) (Real.exp (-Y * t)) 1 (Real.cos (x * (1 + t) - 2 * θ))
            (hf_pos t ht).le (Real.exp_pos _).le
            (Real.exp_le_one_iff.mpr (by nlinarith [ht.1, hY_pos])) (Real.neg_one_le_cos _)
          dsimp [φ₂]; linarith
      have hdiv2 : ∫ t in (0 : ℝ)..1, f t / 2 = If / 2 := by rw [intervalIntegral.integral_div]
      rw [intervalIntegral.integral_add hφ₂_int (hf_int.div_const 2), hdiv2] at hsub_nn; linarith
    have hexp_gap : Y * δ ^ 2 / 2 ≤ (Real.exp (Y * δ) - 1) / Y := by
      have h3 := Real.sum_le_exp_of_nonneg (mul_nonneg hY_pos.le hδ_pos.le) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at h3
      rw [le_div_iff₀ hY_pos, show Y * δ ^ 2 / 2 * Y = (Y * δ) ^ 2 / 2 by ring]
      nlinarith [mul_nonneg hY_pos.le hδ_pos.le]
    have hexp_fac : Real.exp Y - Real.exp (Y * (1 - δ)) =
        Real.exp (Y * (1 - δ)) * (Real.exp (Y * δ) - 1) := by
      rw [show Real.exp Y = Real.exp (Y * (1 - δ)) * Real.exp (Y * δ) by
        rw [← Real.exp_add]; congr 1; ring]; ring
    have hexp_ge1 : 1 ≤ Real.exp (Y * (1 - δ)) :=
      Real.one_le_exp (mul_nonneg hY_pos.le h1δ.1.le)
    have hY_gt : If < f (1 - δ) * δ ^ 2 / 8 * Y := by
      have h1 : 8 * If / (f (1 - δ) * δ ^ 2) + 1 ≤ Y := (le_max_right _ _).trans hY
      have hden : 0 < f (1 - δ) * δ ^ 2 := by positivity
      have h2 := mul_lt_mul_of_pos_right (lt_of_lt_of_le (lt_add_one _) h1) hden
      rw [div_mul_cancel₀ _ hden.ne'] at h2; linarith only [h2]
    have hmain_ge : Real.exp (Y * (1 - δ)) * (f (1 - δ) * δ ^ 2 / 8 * Y) ≤
        f (1 - δ) / 4 * ((Real.exp Y - Real.exp (Y * (1 - δ))) / Y) := by
      rw [hexp_fac]
      calc Real.exp (Y * (1 - δ)) * (f (1 - δ) * δ ^ 2 / 8 * Y)
          = Real.exp (Y * (1 - δ)) * (f (1 - δ) / 4) * (Y * δ ^ 2 / 2) := by ring
        _ ≤ Real.exp (Y * (1 - δ)) * (f (1 - δ) / 4) * ((Real.exp (Y * δ) - 1) / Y) := by gcongr
        _ = f (1 - δ) / 4 * ((Real.exp (Y * (1 - δ)) * (Real.exp (Y * δ) - 1)) / Y) := by ring
    have hdom : Real.exp (Y * (1 - δ)) / 2 * If + If / 2 < ∫ t in (1 - δ)..1, φ₁ t :=
      (show Real.exp (Y * (1 - δ)) / 2 * If + If / 2 ≤ Real.exp (Y * (1 - δ)) * If by
        nlinarith [hexp_ge1, hIf_nn]).trans_lt
        (((mul_lt_mul_of_pos_left hY_gt (Real.exp_pos _)).trans_le hmain_ge).trans_le hlb_main)
    linarith only [hlb_tail1, hlb_tail2, hdom]
  have hlower : 0 < (Complex.exp (-Complex.I * (x - θ)) * szegoW θ f (x - Y * Complex.I)).re := by
    have hconj : Complex.exp (-Complex.I * (x - θ)) * szegoW θ f (x - Y * Complex.I) =
        starRingEnd ℂ (Complex.exp (Complex.I * (x - θ)) * szegoW θ f (x + Y * Complex.I)) := by
      rw [map_mul, ← Complex.exp_conj, ← szegoW_conj]; congr 1
      · simp [map_mul, Complex.conj_ofReal]
      · simp [map_add, map_mul, Complex.conj_ofReal, sub_eq_add_neg]
    rw [hconj, Complex.conj_re]; exact hupper
  exact ⟨hupper, hlower⟩

/-! ### 5. Strip and Subinterval Zero Counts for `szegoW θ f` -/

private lemma szegoW_rect_zero_count_quarter (θ : ℝ) {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t) (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1)
    {a b βL βR δ₁ δ₂ δ₃ δ₄ : ℝ} {k₁ k₂ k₃ k₄ : ℤ} {M : ℕ}
    (hab : a < b) (hδ₁ : δ₁ = -Real.pi / 2 ∨ δ₁ = Real.pi / 2)
    (hδ₂ : δ₂ = -Real.pi / 2 ∨ δ₂ = Real.pi / 2) (hδ₃ : δ₃ = -Real.pi / 2 ∨ δ₃ = Real.pi / 2)
    (hδ₄ : δ₄ = -Real.pi / 2 ∨ δ₄ = Real.pi / 2)
    (hk₁ : βR - (b - θ) = δ₁ + 2 * Real.pi * k₁) (hk₂ : -βR - (b - θ) = δ₂ + 2 * Real.pi * k₂)
    (hk₃ : (a - θ) + βL = δ₃ + 2 * Real.pi * k₃) (hk₄ : (a - θ) - βL = δ₄ + 2 * Real.pi * k₄)
    (hM : 2 * (b - a) + δ₁ + δ₂ + δ₃ + δ₄ = 2 * Real.pi * M)
    (hleft : ∀ y : ℝ, 0 < (Complex.exp (-Complex.I * βL) * szegoW θ f (a + y * Complex.I)).re)
    (hright : ∀ y : ℝ, 0 < (Complex.exp (-Complex.I * βR) * szegoW θ f (b + y * Complex.I)).re) :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y ≥ Y₀, ∃ S : Finset ℂ,
      (∀ s ∈ S, s ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I)) ∧
      (∀ z ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I), szegoW θ f z = 0 → z ∈ S) ∧
      ∑ s ∈ S, analyticOrderNatAt (szegoW θ f) s = M := by
  obtain ⟨Y₀, hY₀, hhoriz⟩ := szegoW_horizontal_rot_pos θ hf_pos hf_mono hf_int a b
  refine ⟨Y₀, hY₀, fun Y hY ↦ ?_⟩
  have hpi2 {δ : ℝ} (h : δ = -Real.pi / 2 ∨ δ = Real.pi / 2) : |δ| < Real.pi :=
    abs_lt.mpr (by rcases h with rfl | rfl <;> constructor <;> linarith [Real.pi_pos])
  exact exists_finset_zero_count_of_rotPos (analyticOnNhd_szegoW θ hf_int) hab (hY₀.trans_le hY)
    (hpi2 hδ₁) (hpi2 hδ₂) (hpi2 hδ₃) (hpi2 hδ₄) hk₁ hk₂ hk₃ hk₄ hM
    (fun x hx ↦ (hhoriz Y hY x hx).2) (fun x hx ↦ (hhoriz Y hY x hx).1)
    (fun y _ ↦ hleft y) (fun y _ ↦ hright y)

private lemma szegoW_vert_pos {θ a β : ℝ} {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t) (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) {k : ℤ}
    (ha_eq : ((k : ℝ) - 1 / 2) * Real.pi + θ = a) (hβ_eq : ((k + 1 : ℤ) : ℝ) * Real.pi = β)
    (ha_pos : 0 < a) (hy_or : SteadyGrowth f ∨ ∀ m : ℤ, a ≠ 2 * (m : ℝ) * Real.pi) (y : ℝ) :
    0 < (Complex.exp (-Complex.I * (β : ℂ)) * szegoW θ f (a + y * Complex.I)).re := by
  have h := szegoW_re_vertical_pos_of_pos (θ := θ) (k := k) hf_pos hf_mono hf_int
    (ha_eq.symm ▸ ha_pos) (fun _ _ ↦ ha_eq.symm ▸ hy_or) y
  have hβ' : (((k + 1 : ℤ) : ℝ) : ℂ) * (Real.pi : ℂ) = (β : ℂ) := by exact_mod_cast hβ_eq
  dsimp only at h; rw [ha_eq] at h; simpa only [Complex.ofReal_mul, hβ'] using h

private lemma szegoW_vert_neg {θ a β : ℝ} {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t) (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) {k : ℤ}
    (ha_eq : ((k : ℝ) - 1 / 2) * Real.pi + θ = a) (hβ_eq : (k : ℝ) * Real.pi = β)
    (ha_neg : a < 0) (hy_or : SteadyGrowth f ∨ ∀ m : ℤ, -a ≠ 2 * (m : ℝ) * Real.pi) (y : ℝ) :
    0 < (Complex.exp (-Complex.I * (β : ℂ)) * szegoW θ f (a + y * Complex.I)).re := by
  have h := szegoW_re_vertical_pos_of_neg (θ := θ) (k := k) hf_pos hf_mono hf_int
    (ha_eq.symm ▸ ha_neg) (fun _ _ ↦ ha_eq.symm ▸ hy_or) y
  have hβ' : ((k : ℝ) : ℂ) * (Real.pi : ℂ) = (β : ℂ) := by exact_mod_cast hβ_eq
  dsimp only at h; rw [ha_eq] at h; simpa only [Complex.ofReal_mul, hβ'] using h

private lemma ne_int_mul_two_pi_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 2 * Real.pi) (m : ℤ) :
    x ≠ 2 * (m : ℝ) * Real.pi := by
  intro hm; rw [hm] at hx0 hx1
  have hm1 : 0 < m := by exact_mod_cast (by nlinarith [Real.pi_pos] : (0 : ℝ) < m)
  have hm2 : m < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : (m : ℝ) < 1)
  omega

/-- **Strip zero count.** For `θ ∈ [0, π)`, `N ≥ 1`, and a positive nondecreasing integrable
function `f` with `SteadyGrowth f`, for all sufficiently large `Y`, `szegoW θ f` has exact zero
count `2 * N` in `[x_{-N}, x_{N+1}] × [-Y, Y]`, where `x_k = (k - 1/2) * π + θ`. -/
theorem strip_zero_count {θ : ℝ} (hθ : θ ∈ Set.Ico 0 Real.pi)
    {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f) {N : ℕ} (hN : 1 ≤ N) :
    let a : ℝ := (-(N : ℝ) - 1 / 2) * Real.pi + θ
    let b : ℝ := ((N : ℝ) + 1 / 2) * Real.pi + θ
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y ≥ Y₀, ∃ S : Finset ℂ,
      (∀ s ∈ S, s ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I)) ∧
      (∀ z ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I), szegoW θ f z = 0 → z ∈ S) ∧
      ∑ s ∈ S, analyticOrderNatAt (szegoW θ f) s = 2 * N := by
  intro a b; have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine szegoW_rect_zero_count_quarter θ (a := a) (b := b) hf_pos hf_mono hf_int
    (by dsimp [a, b]; nlinarith [Real.pi_pos]) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    (βL := -(N : ℝ) * Real.pi) (βR := ((N : ℝ) + 2) * Real.pi)
    (k₁ := 1) (k₂ := -(N + 1 : ℤ)) (k₃ := -(N : ℤ)) (k₄ := 0) (M := 2 * N)
    (by dsimp [b]; push_cast; ring) (by dsimp [b]; push_cast; ring)
    (by dsimp [a]; push_cast; ring) (by dsimp [a]; push_cast; ring)
    (by dsimp [a, b]; push_cast; ring)
    (szegoW_vert_neg hf_pos hf_mono hf_int (k := -(N : ℤ)) (by dsimp [a]; push_cast; ring)
      (by push_cast; ring) (by dsimp [a]; nlinarith [hθ.1, hθ.2, Real.pi_pos]) (Or.inl hf_sg))
    (szegoW_vert_pos hf_pos hf_mono hf_int (k := (N + 1 : ℤ)) (by dsimp [b]; push_cast; ring)
      (by push_cast; ring) (by dsimp [b]; nlinarith [hθ.1, Real.pi_pos]) (Or.inl hf_sg))

/-- Center-interval zero count (`0`) for `szegoW 0 f` (`polyaU`) on `[-π/2, π/2] × [-Y, Y]`. -/
theorem interval_zero_count_center {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t) (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y ≥ Y₀, ∃ S : Finset ℂ,
      (∀ s ∈ S, s ∈ Complex.Rectangle (-(Real.pi / 2) - Y * Complex.I)
        (Real.pi / 2 + Y * Complex.I)) ∧
      (∀ z ∈ Complex.Rectangle (-(Real.pi / 2) - Y * Complex.I)
        (Real.pi / 2 + Y * Complex.I), szegoW 0 f z = 0 → z ∈ S) ∧
      ∑ s ∈ S, analyticOrderNatAt (szegoW 0 f) s = 0 := by
  have hnot2pi := ne_int_mul_two_pi_of_Ioo (x := Real.pi / 2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat] using
    szegoW_rect_zero_count_quarter 0 (a := -(Real.pi / 2)) (b := Real.pi / 2)
      hf_pos hf_mono hf_int (by linarith [Real.pi_pos]) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (Or.inl rfl) (βL := 0) (βR := 2 * Real.pi)
      (k₁ := 1) (k₂ := -1) (k₃ := 0) (k₄ := 0) (M := 0)
      (by ring) (by ring) (by simp [neg_div]) (by simp [neg_div]) (by ring)
      (szegoW_vert_neg hf_pos hf_mono hf_int (k := 0) (by norm_num; ring) (by simp)
        (by linarith [Real.pi_pos]) (Or.inr (fun m hm ↦ hnot2pi m (by linarith))))
      (szegoW_vert_pos hf_pos hf_mono hf_int (k := 1) (by norm_num; ring) (by norm_num)
        (by linarith [Real.pi_pos]) (Or.inr (fun m hm ↦ hnot2pi m (by linarith))))

/-- Middle-interval zero count (`1`) for `szegoW θ f` (`θ ∈ (0, π)`) on
`[-(3 * π / 2) + θ, π / 2 + θ] × [-Y, Y]`. -/
theorem interval_zero_count_mid {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi)
    {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1)) (hf_int : IntervalIntegrable f volume 0 1) :
    let a : ℝ := -(3 * Real.pi / 2) + θ
    let b : ℝ := Real.pi / 2 + θ
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y ≥ Y₀, ∃ S : Finset ℂ,
      (∀ s ∈ S, s ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I)) ∧
      (∀ z ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I), szegoW θ f z = 0 → z ∈ S) ∧
      ∑ s ∈ S, analyticOrderNatAt (szegoW θ f) s = 1 := by
  intro a b
  have ha_n2 : ∀ m : ℤ, -a ≠ 2 * (m : ℝ) * Real.pi := fun m ↦ ne_int_mul_two_pi_of_Ioo
    (x := -a) (by dsimp [a]; linarith [hθ.2, Real.pi_pos])
    (by dsimp [a]; linarith [hθ.1, Real.pi_pos]) m
  have hb_n2 : ∀ m : ℤ, b ≠ 2 * (m : ℝ) * Real.pi := fun m ↦ ne_int_mul_two_pi_of_Ioo
    (x := b) (by dsimp [b]; linarith [hθ.1, Real.pi_pos])
    (by dsimp [b]; linarith [hθ.2, Real.pi_pos]) m
  refine szegoW_rect_zero_count_quarter θ (a := a) (b := b) hf_pos hf_mono hf_int
    (by dsimp [a, b]; linarith [Real.pi_pos]) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    (βL := -Real.pi) (βR := 2 * Real.pi) (k₁ := 1) (k₂ := -1) (k₃ := -1) (k₄ := 0) (M := 1)
    (by dsimp [b]; ring) (by dsimp [b]; ring) (by dsimp [a]; ring) (by dsimp [a]; ring)
    (by dsimp [a, b]; ring)
    (szegoW_vert_neg hf_pos hf_mono hf_int (k := -1) (by dsimp [a]; norm_num; ring) (by simp)
      (by dsimp [a]; linarith [hθ.2, Real.pi_pos]) (Or.inr ha_n2))
    (szegoW_vert_pos hf_pos hf_mono hf_int (k := 1) (by dsimp [b]; norm_num; ring) (by norm_num)
      (by dsimp [b]; linarith [hθ.1, Real.pi_pos]) (Or.inr hb_n2))

/-- **Subinterval zero count (`1`)** on `[((k : ℝ) - 1/2)π + θ, ((k : ℝ) + 1/2)π + θ] × [-Y, Y]`
whenever the left endpoint `(k - 1/2)π + θ > 0`. -/
theorem interval_zero_count_of_pos (θ : ℝ) {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t) (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f)
    {k : ℤ} (ha_pos : 0 < ((k : ℝ) - 1 / 2) * Real.pi + θ) :
    let a : ℝ := ((k : ℝ) - 1 / 2) * Real.pi + θ
    let b : ℝ := ((k : ℝ) + 1 / 2) * Real.pi + θ
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y ≥ Y₀, ∃ S : Finset ℂ,
      (∀ s ∈ S, s ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I)) ∧
      (∀ z ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I), szegoW θ f z = 0 → z ∈ S) ∧
      ∑ s ∈ S, analyticOrderNatAt (szegoW θ f) s = 1 := by
  intro a b
  refine szegoW_rect_zero_count_quarter θ (a := a) (b := b) hf_pos hf_mono hf_int
    (by dsimp [a, b]; linarith [Real.pi_pos]) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
    (βL := ((k + 1 : ℤ) : ℝ) * Real.pi) (βR := (((k + 1 : ℤ) + 1 : ℤ) : ℝ) * Real.pi)
    (k₁ := 1) (k₂ := -(k + 1 : ℤ)) (k₃ := k) (k₄ := -1) (M := 1)
    (by dsimp [b]; push_cast; ring) (by dsimp [b]; push_cast; ring)
    (by dsimp [a]; push_cast; ring) (by dsimp [a]; push_cast; ring) (by dsimp [a, b]; ring)
    (szegoW_vert_pos hf_pos hf_mono hf_int (k := k) rfl rfl ha_pos (Or.inl hf_sg))
    (szegoW_vert_pos hf_pos hf_mono hf_int (k := k + 1) (by dsimp [b]; push_cast; ring) rfl
      (by dsimp [b]; linarith [Real.pi_pos]) (Or.inl hf_sg))

/-- **Subinterval zero count (`1`)** on `[((k : ℝ) - 1/2)π + θ, ((k : ℝ) + 1/2)π + θ] × [-Y, Y]`
whenever the right endpoint `(k + 1/2)π + θ < 0`. -/
theorem interval_zero_count_of_neg (θ : ℝ) {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t) (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f)
    {k : ℤ} (hb_neg : ((k : ℝ) + 1 / 2) * Real.pi + θ < 0) :
    let a : ℝ := ((k : ℝ) - 1 / 2) * Real.pi + θ
    let b : ℝ := ((k : ℝ) + 1 / 2) * Real.pi + θ
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y ≥ Y₀, ∃ S : Finset ℂ,
      (∀ s ∈ S, s ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I)) ∧
      (∀ z ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I), szegoW θ f z = 0 → z ∈ S) ∧
      ∑ s ∈ S, analyticOrderNatAt (szegoW θ f) s = 1 := by
  intro a b
  refine szegoW_rect_zero_count_quarter θ (a := a) (b := b) hf_pos hf_mono hf_int
    (by dsimp [a, b]; linarith [Real.pi_pos]) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
    (βL := (k : ℝ) * Real.pi) (βR := ((k + 1 : ℤ) : ℝ) * Real.pi)
    (k₁ := 0) (k₂ := -(k + 1 : ℤ)) (k₃ := k) (k₄ := 0) (M := 1)
    (by dsimp [b]; push_cast; ring) (by dsimp [b]; push_cast; ring)
    (by dsimp [a]; ring) (by dsimp [a]; ring) (by dsimp [a, b]; ring)
    (szegoW_vert_neg hf_pos hf_mono hf_int (k := k) rfl rfl (by dsimp [a]; linarith [Real.pi_pos])
      (Or.inl hf_sg))
    (szegoW_vert_neg hf_pos hf_mono hf_int (k := k + 1) (by dsimp [b]; push_cast; ring) rfl
      hb_neg (Or.inl hf_sg))

/-- **Subinterval zero count (`1`)** on `[((k : ℝ) - 1/2)π + θ, ((k : ℝ) + 1/2)π + θ] × [-Y, Y]`
for `k ≥ 1`, `θ ∈ [0, π)`, and steady-growth positive nondecreasing integrable `f`. -/
theorem interval_zero_count {θ : ℝ} (hθ : θ ∈ Set.Ico 0 Real.pi)
    {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f) {k : ℕ} (hk : 1 ≤ k) :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y ≥ Y₀, ∃ S : Finset ℂ,
      (∀ s ∈ S, s ∈ Complex.Rectangle
        ((((k : ℝ) - 1 / 2) * Real.pi + θ : ℝ) - Y * Complex.I)
        ((((k : ℝ) + 1 / 2) * Real.pi + θ : ℝ) + Y * Complex.I)) ∧
      (∀ z ∈ Complex.Rectangle
        ((((k : ℝ) - 1 / 2) * Real.pi + θ : ℝ) - Y * Complex.I)
        ((((k : ℝ) + 1 / 2) * Real.pi + θ : ℝ) + Y * Complex.I),
        szegoW θ f z = 0 → z ∈ S) ∧
      ∑ s ∈ S, analyticOrderNatAt (szegoW θ f) s = 1 := by
  simpa only [Int.cast_natCast] using
    interval_zero_count_of_pos θ hf_pos hf_mono hf_int hf_sg (k := (k : ℤ))
      (by have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          push_cast; nlinarith [hθ.1, Real.pi_pos])

end Papers.arxiv_2312_00426

end
