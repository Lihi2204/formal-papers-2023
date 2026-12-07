module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Zullo, "Integral representations
   and zeros of the Lommel function and the hypergeometric $_1F_2$ function", arXiv:2312.00426v3,
   https://arxiv.org/abs/2312.00426v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00426.ContourPositivity

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Pólya's Theorem, Szegő's Shifted Integral `W_θ`, and Antitone Positivity (`arXiv:2312.00426v3`)

Formalization of Pólya's theorem (`\ref{ThP}`, `\ref{P}`), Szegő's shifted cosine--sine
integral extension `W_θ` (`Lommel.tex:495-502`, `\ref{genint}`), and positivity of `polyaV`
for positive antitone kernels.

## Main declarations

* `Papers.arxiv_2312_00426.polyaV`, `Papers.arxiv_2312_00426.polyaU`: Pólya's sine and cosine
  Fourier transforms on `(0, 1)` (`Lommel.tex:203`).
* `Papers.arxiv_2312_00426.szegoW_eq_cos_polyaU_add_sin_polyaV`: trigonometric decomposition
  `W_θ(f, z) = cos θ * U(z) + sin θ * V(z)` (`Lommel.tex:497`).
* `Papers.arxiv_2312_00426.szegoW_simple_and_zeros_of_steadyGrowth`,
  `Papers.arxiv_2312_00426.polyaV_simple_and_zeros_of_steadyGrowth`,
  `Papers.arxiv_2312_00426.polyaU_simple_and_zeros_of_steadyGrowth`: realness, simplicity, and
  subinterval localization under `SteadyGrowth f`.
* `Papers.arxiv_2312_00426.szegoW_eq_zero_imp_im_eq_zero`,
  `Papers.arxiv_2312_00426.polyaV_eq_zero_imp_im_eq_zero`,
  `Papers.arxiv_2312_00426.polyaU_eq_zero_imp_im_eq_zero`: realness of all zeros for general
  positive nondecreasing integrable `f`, proved via `TauCeti.hurwitz`.
* `Papers.arxiv_2312_00426.polyaV_nonneg_of_antitone_pos`,
  `Papers.arxiv_2312_00426.polyaV_pos_of_antitone_pos`,
  `Papers.arxiv_2312_00426.polyaV_strictly_pos_of_strictAnti_pos`,
  `Papers.arxiv_2312_00426.polyaV_pos_of_antitone_pos_of_tendsto_zero`: positivity of `polyaV`
  on `(0, ∞)` for positive antitone integrable kernels.

## Source correspondence

* `Lommel.tex:200-207`: `polyaV`, `polyaU`,
  `polyaV_eq_zero_imp_im_eq_zero`, `polyaU_eq_zero_imp_im_eq_zero`,
  `polyaV_simple_and_zeros_of_steadyGrowth`, `polyaU_simple_and_zeros_of_steadyGrowth`.
* `Lommel.tex:495-502`: `szegoW_eq_cos_polyaU_add_sin_polyaV`,
  `szegoW_eq_zero_imp_im_eq_zero`, `szegoW_simple_and_zeros_of_steadyGrowth`,
  `szegoW_pi_div_two_zero_not_in_open_intervals`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2312_00426

/-! ### 1. Pólya's `V`, `U`, and Szegő's `W_θ` API -/

/-- Pólya's sine transform `V(z) = ∫ t in 0..1, f(t) * sin(z * t)` (`Lommel.tex:203`). -/
def polyaV (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (f t : ℂ) * Complex.sin (z * t)

/-- Definitional unfolding of `polyaV`. -/
theorem polyaV_def (f : ℝ → ℝ) (z : ℂ) :
    polyaV f z = ∫ t in (0 : ℝ)..1, (f t : ℂ) * Complex.sin (z * t) := by rfl

/-- Pólya's cosine transform `U(z) = ∫ t in 0..1, f(t) * cos(z * t)` (`Lommel.tex:203`). -/
def polyaU (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (f t : ℂ) * Complex.cos (z * t)

/-- Definitional unfolding of `polyaU`. -/
theorem polyaU_def (f : ℝ → ℝ) (z : ℂ) :
    polyaU f z = ∫ t in (0 : ℝ)..1, (f t : ℂ) * Complex.cos (z * t) := by rfl

/-- Oddness of `polyaV f` in `z`. -/
theorem polyaV_neg (f : ℝ → ℝ) (z : ℂ) : polyaV f (-z) = -polyaV f z := by
  rw [polyaV_def, polyaV_def, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [neg_mul, Complex.sin_neg, mul_neg]

/-- Evenness of `polyaU f` in `z`. -/
theorem polyaU_neg (f : ℝ → ℝ) (z : ℂ) : polyaU f (-z) = polyaU f z := by
  rw [polyaU_def, polyaU_def]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [neg_mul, Complex.cos_neg]

/-- Specialization `szegoW 0 f z = polyaU f z`. -/
@[simp]
theorem szegoW_zero (f : ℝ → ℝ) (z : ℂ) : szegoW 0 f z = polyaU f z := by
  simp [szegoW_def, polyaU_def]

/-- Specialization `szegoW (π / 2) f z = polyaV f z`. -/
@[simp]
theorem szegoW_pi_div_two (f : ℝ → ℝ) (z : ℂ) : szegoW (Real.pi / 2) f z = polyaV f z := by
  rw [szegoW_def, polyaV_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [show ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 by push_cast; rfl,
    Complex.cos_sub_pi_div_two]

/-- Schwarz reflection for `polyaV f`. -/
theorem polyaV_conj (f : ℝ → ℝ) (z : ℂ) :
    polyaV f (starRingEnd ℂ z) = starRingEnd ℂ (polyaV f z) := by
  simpa only [szegoW_pi_div_two] using szegoW_conj (Real.pi / 2) f z

/-- Schwarz reflection for `polyaU f`. -/
theorem polyaU_conj (f : ℝ → ℝ) (z : ℂ) :
    polyaU f (starRingEnd ℂ z) = starRingEnd ℂ (polyaU f z) := by
  simpa only [szegoW_zero] using szegoW_conj 0 f z

/-- On the real axis, `polyaV f x` has zero imaginary part. -/
@[simp]
theorem polyaV_ofReal_im (f : ℝ → ℝ) (x : ℝ) : (polyaV f x).im = 0 := by
  simpa only [szegoW_pi_div_two] using szegoW_ofReal_im (Real.pi / 2) f x

/-- On the real axis, `polyaU f x` has zero imaginary part. -/
@[simp]
theorem polyaU_ofReal_im (f : ℝ → ℝ) (x : ℝ) : (polyaU f x).im = 0 := by
  simpa only [szegoW_zero] using szegoW_ofReal_im 0 f x

/-- Real-part integral formula for `polyaV f x` at real `x`. -/
theorem polyaV_ofReal_re {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (x : ℝ) :
    (polyaV f x).re = ∫ t in (0 : ℝ)..1, f t * Real.sin (x * t) := by
  simpa only [szegoW_pi_div_two, Real.cos_sub_pi_div_two] using szegoW_ofReal_re (Real.pi / 2) hf x

/-- Real-part integral formula for `polyaU f x` at real `x`. -/
theorem polyaU_ofReal_re {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (x : ℝ) :
    (polyaU f x).re = ∫ t in (0 : ℝ)..1, f t * Real.cos (x * t) := by
  simpa only [szegoW_zero, sub_zero] using szegoW_ofReal_re 0 hf x

private lemma ofReal_intervalIntegrable {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun t : ℝ ↦ (f t : ℂ)) volume 0 1 :=
  ⟨Complex.ofRealCLM.integrableOn_comp hf.1, Complex.ofRealCLM.integrableOn_comp hf.2⟩

private lemma szegoW_integrand_int {θ : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (z : ℂ) :
    IntervalIntegrable (fun t : ℝ ↦ (f t : ℂ) * Complex.cos (z * t - θ)) volume 0 1 :=
  (ofReal_intervalIntegrable hf).mul_continuousOn (Complex.continuous_cos.comp
    ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const)).continuousOn

/-- Decomposition `szegoW θ f z = cos θ * polyaU f z + sin θ * polyaV f z` (`Lommel.tex:497`). -/
theorem szegoW_eq_cos_polyaU_add_sin_polyaV (θ : ℝ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (z : ℂ) :
    szegoW θ f z = (Real.cos θ : ℂ) * polyaU f z + (Real.sin θ : ℂ) * polyaV f z := by
  have hcos : IntervalIntegrable (fun t : ℝ ↦ (Real.cos θ : ℂ) *
      ((f t : ℂ) * Complex.cos (z * t))) volume 0 1 := by
    simpa only [sub_zero, Complex.ofReal_zero] using
      (szegoW_integrand_int (θ := 0) hf z).const_mul (Real.cos θ : ℂ)
  have hsin : IntervalIntegrable (fun t : ℝ ↦ (Real.sin θ : ℂ) *
      ((f t : ℂ) * Complex.sin (z * t))) volume 0 1 := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.cos_sub_pi_div_two] using
      (szegoW_integrand_int (θ := Real.pi / 2) hf z).const_mul (Real.sin θ : ℂ)
  rw [szegoW_def, polyaU_def, polyaV_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hcos hsin]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Complex.cos_sub, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

/-- Symmetry `szegoW (-θ) f (-z) = szegoW θ f z`. -/
theorem szegoW_neg_arg (θ : ℝ) (f : ℝ → ℝ) (z : ℂ) : szegoW (-θ) f (-z) = szegoW θ f z := by
  rw [szegoW_def, szegoW_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Complex.ofReal_neg, neg_mul, show -(z * t) - -↑θ = -(z * t - θ) by ring, Complex.cos_neg]

/-- Periodicity `szegoW (θ + k * π) f z = (-1) ^ k * szegoW θ f z` for integers `k`. -/
theorem szegoW_add_int_mul_pi (θ : ℝ) (k : ℤ) (f : ℝ → ℝ) (z : ℂ) :
    szegoW (θ + (k : ℝ) * Real.pi) f z = (-1 : ℂ) ^ k * szegoW θ f z := by
  rw [szegoW_def, szegoW_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have harg : z * (t : ℂ) - ((θ + (k : ℝ) * Real.pi : ℝ) : ℂ) =
      (z * t - θ) - (((k : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
  have hcosk : Complex.cos (((k : ℝ) * Real.pi : ℝ) : ℂ) = (-1 : ℂ) ^ k := by
    rw [← Complex.ofReal_cos, Real.cos_int_mul_pi]; push_cast; rfl
  have hsink : Complex.sin (((k : ℝ) * Real.pi : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_sin, Real.sin_int_mul_pi, Complex.ofReal_zero]
  rw [harg, Complex.cos_sub, hcosk, hsink]; ring

/-- Entirety of `polyaV f` when `f` is interval-integrable on `[0, 1]`. -/
theorem analyticOnNhd_polyaV {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    AnalyticOnNhd ℂ (polyaV f) Set.univ := by
  rw [show polyaV f = szegoW (Real.pi / 2) f from funext fun z ↦ (szegoW_pi_div_two f z).symm]
  exact analyticOnNhd_szegoW (Real.pi / 2) hf

/-- Entirety of `polyaU f` when `f` is interval-integrable on `[0, 1]`. -/
theorem analyticOnNhd_polyaU {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    AnalyticOnNhd ℂ (polyaU f) Set.univ := by
  rw [show polyaU f = szegoW 0 f from funext fun z ↦ (szegoW_zero f z).symm]
  exact analyticOnNhd_szegoW 0 hf

/-- Origin zero `polyaV f 0 = 0`. -/
@[simp]
theorem polyaV_zero (f : ℝ → ℝ) : polyaV f 0 = 0 := by
  simp [polyaV_def]

/-- Positivity of `polyaU f 0` when `f` is positive on `(0, 1)` and integrable. -/
theorem polyaU_zero_pos {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_int : IntervalIntegrable f volume 0 1) : 0 < (polyaU f 0).re := by
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl, polyaU_ofReal_re hf_int 0]
  simp only [zero_mul, Real.cos_zero, mul_one]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on hf_int hf_pos zero_lt_one

/-- Nonvanishing `polyaU f 0 ≠ 0` when `f` is positive on `(0, 1)` and integrable. -/
theorem polyaU_zero_ne_zero {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_int : IntervalIntegrable f volume 0 1) : polyaU f 0 ≠ 0 := fun h0 ↦ by
  have h := polyaU_zero_pos hf_pos hf_int
  rw [h0, Complex.zero_re] at h
  exact lt_irrefl 0 h

/-- Locally uniform convergence `szegoW θ (fun t ↦ f t + ε * t) → szegoW θ f` as `ε → 0`. -/
theorem tendstoLocallyUniformly_szegoW_add_id (θ : ℝ) {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume 0 1) :
    TendstoLocallyUniformly (fun ε : ℝ ↦ szegoW θ (fun t ↦ f t + ε * t)) (szegoW θ f) (𝓝 0) := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  have hid_int : IntervalIntegrable id volume 0 1 := continuous_id.continuousOn.intervalIntegrable
  have hcont : Continuous (szegoW θ id) :=
    (analyticOnNhd_univ_iff_differentiable.mp (analyticOnNhd_szegoW θ hid_int)).continuous
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  intro u hu
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hu hM_pos)] with ε hε z hz
  have hlin : szegoW θ (fun t ↦ f t + ε * t) z = szegoW θ f z + (ε : ℂ) * szegoW θ id z := by
    have h1 := szegoW_integrand_int (θ := θ) hf_int z
    have h2 : IntervalIntegrable
        (fun t : ℝ ↦ (ε : ℂ) * (((id t : ℝ) : ℂ) * Complex.cos (z * t - θ))) volume 0 1 :=
      (szegoW_integrand_int (θ := θ) hid_int z).const_mul _
    rw [szegoW_def, szegoW_def, szegoW_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [id_eq, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  rw [hlin, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hε_lt : |ε| < u / M := by simpa [Metric.mem_ball, Real.dist_eq] using hε
  calc |ε| * ‖szegoW θ id z‖ ≤ |ε| * M :=
        mul_le_mul_of_nonneg_left ((hC z hz).trans (le_max_left C 1)) (abs_nonneg ε)
    _ < (u / M) * M := mul_lt_mul_of_pos_right hε_lt hM_pos
    _ = u := div_mul_cancel₀ u hM_pos.ne'

/-! ### 2. Steady-Growth Simplicity, Realness, and Subinterval Zero Localization -/

private lemma mem_rect_iff {a b Y : ℝ} (hab : a ≤ b) (hY : 0 ≤ Y) (w : ℂ) :
    w ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I) ↔
      w.re ∈ Set.Icc a b ∧ |w.im| ≤ Y := by
  rw [Complex.Rectangle, Complex.mem_reProdIm]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, sub_zero, Complex.add_re, Complex.sub_im,
    Complex.mul_im, mul_one, add_zero, zero_sub, zero_add, Complex.add_im]
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by linarith : -Y ≤ Y), abs_le,
    and_congr_right fun _ ↦ Set.mem_Icc]

private lemma one_le_analyticOrderNatAt {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F Set.univ)
    (hne : ∃ z₁ : ℂ, F z₁ ≠ 0) {w : ℂ} (hFw : F w = 0) :
    analyticOrderAt F w ≠ ⊤ ∧ 1 ≤ analyticOrderNatAt F w := by
  have htop : analyticOrderAt F w ≠ ⊤ := fun h ↦ by
    rw [analyticOrderAt_eq_top] at h
    obtain ⟨z₁, hz₁⟩ := hne
    exact hz₁ (hF.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ w) (h.filter_mono nhdsWithin_le_nhds).frequently (Set.mem_univ z₁))
  have hord0 : analyticOrderAt F w ≠ 0 := (hF w (Set.mem_univ _)).analyticOrderAt_ne_zero.mpr hFw
  refine ⟨htop, Nat.pos_of_ne_zero fun he ↦ ?_⟩
  rw [← Nat.cast_analyticOrderNatAt htop, he, Nat.cast_zero] at hord0
  exact hord0 rfl

private lemma no_zero_of_rect_count_zero {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F Set.univ)
    {a b : ℝ} (hab : a < b)
    (hrect : ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y ≥ Y₀, ∃ S : Finset ℂ,
      (∀ s ∈ S, s ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I)) ∧
      (∀ z ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I), F z = 0 → z ∈ S) ∧
      ∑ s ∈ S, analyticOrderNatAt F s = 0)
    {w : ℂ} (hw_re : w.re ∈ Set.Icc a b) (hFw : F w = 0) : False := by
  obtain ⟨Y₀, hY₀, hS⟩ := hrect
  let Y : ℝ := max Y₀ (|w.im| + 1)
  have hY_ge : Y₀ ≤ Y := le_max_left _ _
  have hY_nn : 0 ≤ Y := (hY₀.trans_le hY_ge).le
  obtain ⟨S, _, hS_zeros, hS_sum⟩ := hS Y hY_ge
  have hw_rect : w ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I) :=
    (mem_rect_iff hab.le hY_nn w).mpr ⟨hw_re, by linarith [le_max_right Y₀ (|w.im| + 1)]⟩
  have hne : ∃ z₁ : ℂ, F z₁ ≠ 0 := by
    by_contra h0
    push Not at h0
    have hinf : ((Complex.ofReal '' Set.Icc a b) : Set ℂ).Infinite :=
      (Set.Icc_infinite hab).image Complex.ofReal_injective.injOn
    obtain ⟨z, ⟨x, hx, rfl⟩, hz_nmem⟩ := hinf.exists_notMem_finset S
    exact hz_nmem (hS_zeros (x : ℂ) ((mem_rect_iff hab.le hY_nn x).mpr
      ⟨hx, by simpa using hY_nn⟩) (h0 x))
  have hnat := (one_le_analyticOrderNatAt hF hne hFw).2
  have hw_le := Finset.single_le_sum (f := fun s ↦ analyticOrderNatAt F s)
    (fun _ _ ↦ Nat.zero_le _) (hS_zeros w hw_rect hFw)
  omega

private lemma rect_count_one_props {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F Set.univ)
    (hconj : ∀ z : ℂ, F (starRingEnd ℂ z) = starRingEnd ℂ (F z))
    {a b : ℝ} (hab : a < b)
    (hrect : ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y ≥ Y₀, ∃ S : Finset ℂ,
      (∀ s ∈ S, s ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I)) ∧
      (∀ z ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I), F z = 0 → z ∈ S) ∧
      ∑ s ∈ S, analyticOrderNatAt F s = 1) :
    (∀ w : ℂ, w.re ∈ Set.Icc a b → F w = 0 →
      w.im = 0 ∧ analyticOrderNatAt F w = 1 ∧ deriv F w ≠ 0) ∧
    (∃! x : ℝ, x ∈ Set.Icc a b ∧ F x = 0) := by
  obtain ⟨Y₀, hY₀, hS⟩ := hrect
  obtain ⟨S₀, hS₀_sub, hS₀_zeros, hS₀_sum⟩ := hS Y₀ le_rfl
  have hex_s₀ : ∃ s₀ ∈ S₀, analyticOrderNatAt F s₀ ≠ 0 := by
    by_contra h0; push Not at h0
    have := Finset.sum_eq_zero h0; omega
  obtain ⟨s₀, hs₀_mem, hs₀_ord⟩ := hex_s₀
  have hne : ∃ z₁ : ℂ, F z₁ ≠ 0 := by
    by_contra h0; push Not at h0
    have htop : analyticOrderAt F s₀ = ⊤ := analyticOrderAt_eq_top.mpr (Eventually.of_forall h0)
    exact hs₀_ord (by simp [analyticOrderNatAt, htop])
  have hprops : ∀ w : ℂ, w.re ∈ Set.Icc a b → F w = 0 →
      w.im = 0 ∧ analyticOrderNatAt F w = 1 ∧ deriv F w ≠ 0 := fun w hw_re hFw ↦ by
    let Y : ℝ := max Y₀ (|w.im| + 1)
    have hY_ge : Y₀ ≤ Y := le_max_left _ _
    have hY_nn : 0 ≤ Y := (hY₀.trans_le hY_ge).le
    obtain ⟨S, _, hS_zeros, hS_sum⟩ := hS Y hY_ge
    have hw_rect := (mem_rect_iff hab.le hY_nn w).mpr
      ⟨hw_re, by linarith [le_max_right Y₀ (|w.im| + 1)]⟩
    obtain ⟨htop, hnat_pos⟩ := one_le_analyticOrderNatAt hF hne hFw
    have hw_le := Finset.single_le_sum (f := fun s ↦ analyticOrderNatAt F s)
      (fun _ _ ↦ Nat.zero_le _) (hS_zeros w hw_rect hFw)
    have hnat_eq : analyticOrderNatAt F w = 1 := by omega
    have hord_eq : analyticOrderAt F w = 1 := by
      rw [← Nat.cast_analyticOrderNatAt htop, hnat_eq, Nat.cast_one]
    have hderiv : deriv F w ≠ 0 := by
      have hsub := (hF w (Set.mem_univ _)).analyticOrderAt_sub_eq_one_iff_deriv_ne_zero
      rw [show (fun z ↦ F z - F w) = F from funext fun z ↦ by simp [hFw]] at hsub
      exact hsub.mp hord_eq
    have him : w.im = 0 := by
      by_contra him_ne
      let w' : ℂ := starRingEnd ℂ w
      have hw'_ne : w' ≠ w := fun heq ↦ by
        have him' := congrArg Complex.im heq
        simp only [w', Complex.conj_im] at him'
        exact him_ne (by linarith)
      have hw'_rect : w' ∈ Complex.Rectangle (a - Y * Complex.I) (b + Y * Complex.I) :=
        (mem_rect_iff hab.le hY_nn w').mpr ⟨by simpa [w'] using hw_re,
          by simp only [w', Complex.conj_im, abs_neg]; linarith [le_max_right Y₀ (|w.im| + 1)]⟩
      have hFw' : F w' = 0 := by rw [hconj, hFw, map_zero]
      have hnat_pos' := (one_le_analyticOrderNatAt hF hne hFw').2
      have hsub : {w, w'} ⊆ S := by
        intro s hs; rcases Finset.mem_insert.mp hs with hsw | hs'
        · rw [hsw]; exact hS_zeros w hw_rect hFw
        · rw [Finset.mem_singleton.mp hs']; exact hS_zeros w' hw'_rect hFw'
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s ↦ analyticOrderNatAt F s)
        hsub (fun _ _ _ ↦ Nat.zero_le _)
      rw [Finset.sum_pair hw'_ne.symm] at hpair; omega
    exact ⟨him, hnat_eq, hderiv⟩
  refine ⟨hprops, ?_⟩
  have hs₀_re : s₀.re ∈ Set.Icc a b :=
    ((mem_rect_iff hab.le hY₀.le s₀).mp (hS₀_sub s₀ hs₀_mem)).1
  have hFs₀ : F s₀ = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hs₀_ord
  have hs₀_eq : (s₀.re : ℂ) = s₀ := Complex.ext rfl (hprops s₀ hs₀_re hFs₀).1.symm
  refine ⟨s₀.re, ⟨hs₀_re, by rwa [hs₀_eq]⟩, fun x ⟨hx_mem, hFx⟩ ↦ ?_⟩
  by_contra hx_ne
  have hxc_ne : (x : ℂ) ≠ s₀ := fun h ↦ hx_ne (by simpa [hs₀_eq] using congrArg Complex.re h)
  have hx_rect := (mem_rect_iff hab.le hY₀.le (x : ℂ)).mpr ⟨hx_mem, by simpa using hY₀.le⟩
  have hnat_x := (one_le_analyticOrderNatAt hF hne hFx).2
  have hsub : {(x : ℂ), s₀} ⊆ S₀ := by
    intro s hs; rcases Finset.mem_insert.mp hs with hsx | hs'
    · rw [hsx]; exact hS₀_zeros (x : ℂ) hx_rect hFx
    · rw [Finset.mem_singleton.mp hs']; exact hs₀_mem
  have hpair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s ↦ analyticOrderNatAt F s)
    hsub (fun _ _ _ ↦ Nat.zero_le _)
  rw [Finset.sum_pair hxc_ne] at hpair; omega

private lemma uniq_open_of_Icc {F : ℂ → ℂ} {a b : ℝ} (ha : F a ≠ 0) (hb : F b ≠ 0)
    (h : ∃! x : ℝ, x ∈ Set.Icc a b ∧ F x = 0) :
    ∃! x : ℝ, x ∈ Set.Ioo a b ∧ F x = 0 := by
  obtain ⟨x₀, hx₀, huniq⟩ := h
  exact ⟨x₀, ⟨⟨lt_of_le_of_ne hx₀.1.1 (fun he ↦ ha (he ▸ hx₀.2)),
    lt_of_le_of_ne hx₀.1.2 (fun he ↦ hb (he ▸ hx₀.2))⟩, hx₀.2⟩,
    fun y ⟨hy1, hy2⟩ ↦ huniq y ⟨Set.Ioo_subset_Icc_self hy1, hy2⟩⟩

private lemma szegoW_ne_zero_of_pos_edge {θ a : ℝ} {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f)
    (k : ℤ) (ha_eq : ((k : ℝ) - 1 / 2) * Real.pi + θ = a) (ha_pos : 0 < a) :
    szegoW θ f a ≠ 0 := fun h0 ↦ by
  subst ha_eq
  have hpos := szegoW_re_vertical_pos_of_pos (θ := θ) hf_pos hf_mono hf_int ha_pos
    (fun _ _ ↦ Or.inl hf_sg) 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hpos
  rw [h0, mul_zero, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

private lemma szegoW_ne_zero_of_neg_edge {θ a : ℝ} {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f)
    (k : ℤ) (ha_eq : ((k : ℝ) - 1 / 2) * Real.pi + θ = a) (ha_neg : a < 0) :
    szegoW θ f a ≠ 0 := fun h0 ↦ by
  subst ha_eq
  have hpos := szegoW_re_vertical_pos_of_neg (θ := θ) hf_pos hf_mono hf_int ha_neg
    (fun _ _ ↦ Or.inl hf_sg) 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hpos
  rw [h0, mul_zero, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

private lemma szegoW_simple_and_real_of_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico 0 Real.pi)
    {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f) :
    ∀ w : ℂ, szegoW θ f w = 0 →
      w.im = 0 ∧ analyticOrderNatAt (szegoW θ f) w = 1 ∧ deriv (szegoW θ f) w ≠ 0 := by
  intro w hFw
  have hF := analyticOnNhd_szegoW θ hf_int
  have hconj := szegoW_conj θ f
  let k : ℤ := Int.floor ((w.re - θ) / Real.pi + 1 / 2)
  have hk_le : ((k : ℝ) - 1 / 2) * Real.pi + θ ≤ w.re := by
    have := Int.floor_le ((w.re - θ) / Real.pi + 1 / 2)
    nlinarith [Real.pi_pos, mul_div_cancel₀ (w.re - θ) Real.pi_ne_zero]
  have hk_lt : w.re < ((k : ℝ) + 1 / 2) * Real.pi + θ := by
    have := Int.lt_floor_add_one ((w.re - θ) / Real.pi + 1 / 2)
    nlinarith [Real.pi_pos, mul_div_cancel₀ (w.re - θ) Real.pi_ne_zero]
  have hpos_branch : 0 < ((k : ℝ) - 1 / 2) * Real.pi + θ →
      w.im = 0 ∧ analyticOrderNatAt (szegoW θ f) w = 1 ∧ deriv (szegoW θ f) w ≠ 0 := fun ha ↦
    (rect_count_one_props hF hconj (by linarith [Real.pi_pos])
      (interval_zero_count_of_pos θ hf_pos hf_mono hf_int hf_sg ha)).1 w
      ⟨hk_le, hk_lt.le⟩ hFw
  have hneg_branch : ((k : ℝ) + 1 / 2) * Real.pi + θ < 0 →
      w.im = 0 ∧ analyticOrderNatAt (szegoW θ f) w = 1 ∧ deriv (szegoW θ f) w ≠ 0 := fun hb ↦
    (rect_count_one_props hF hconj (by linarith [Real.pi_pos])
      (interval_zero_count_of_neg θ hf_pos hf_mono hf_int hf_sg hb)).1 w
      ⟨hk_le, hk_lt.le⟩ hFw
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · by_cases hk1 : 1 ≤ k
    · have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      exact hpos_branch (by nlinarith [Real.pi_pos])
    · by_cases hk0 : k = 0
      · rw [hk0, Int.cast_zero] at hk_le hk_lt
        exact absurd hFw fun h0 ↦ no_zero_of_rect_count_zero hF
          (a := -(Real.pi / 2)) (b := Real.pi / 2) (by linarith [Real.pi_pos])
          (by simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat] using
            interval_zero_count_center hf_pos hf_mono hf_int)
          ⟨by linarith, by linarith⟩ h0
      · have hkle : k ≤ -1 := by omega
        have hkler : (k : ℝ) ≤ -1 := by exact_mod_cast hkle
        exact hneg_branch (by nlinarith [Real.pi_pos])
  · by_cases hk1 : 1 ≤ k
    · have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      exact hpos_branch (by nlinarith [Real.pi_pos, hθ_pos])
    · by_cases hk2 : k ≤ -2
      · have hk2r : (k : ℝ) ≤ -2 := by exact_mod_cast hk2
        exact hneg_branch (by nlinarith [Real.pi_pos, hθ.2])
      · have hk_mid : k = -1 ∨ k = 0 := by omega
        have hw_mem : w.re ∈ Set.Icc (-(3 * Real.pi / 2) + θ) (Real.pi / 2 + θ) := by
          rcases hk_mid with hk_neg1 | hk_zero
          · rw [hk_neg1, Int.cast_neg, Int.cast_one] at hk_le hk_lt
            exact ⟨by linarith, by linarith [Real.pi_pos]⟩
          · rw [hk_zero, Int.cast_zero] at hk_le hk_lt
            exact ⟨by linarith [Real.pi_pos], by linarith⟩
        exact (rect_count_one_props hF hconj (by linarith [Real.pi_pos])
          (interval_zero_count_mid ⟨hθ_pos, hθ.2⟩ hf_pos hf_mono hf_int)).1 w hw_mem hFw

/-- For any `θ : ℝ` and positive nondecreasing integrable `f` with `SteadyGrowth f`, all zeros
of `szegoW θ f` are real and simple. -/
theorem szegoW_simple_and_real_of_steadyGrowth (θ : ℝ) {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f) :
    ∀ w : ℂ, szegoW θ f w = 0 →
      w.im = 0 ∧ analyticOrderNatAt (szegoW θ f) w = 1 ∧ deriv (szegoW θ f) w ≠ 0 := by
  intro w hw
  let m : ℤ := Int.floor (θ / Real.pi)
  let θ₀ : ℝ := θ - (m : ℝ) * Real.pi
  have hθ₀ : θ₀ ∈ Set.Ico 0 Real.pi := by
    have h1 := Int.floor_le (θ / Real.pi)
    have h2 := Int.lt_floor_add_one (θ / Real.pi)
    refine ⟨?_, ?_⟩
    · nlinarith [Real.pi_pos, mul_div_cancel₀ θ Real.pi_ne_zero]
    · nlinarith [Real.pi_pos, mul_div_cancel₀ θ Real.pi_ne_zero]
  have heq : szegoW θ f = fun z ↦ (-1 : ℂ) ^ m * szegoW θ₀ f z := funext fun z ↦ by
    rw [show θ = θ₀ + (m : ℝ) * Real.pi by ring, szegoW_add_int_mul_pi]
  have hmc : (-1 : ℂ) ^ m ≠ 0 := zpow_ne_zero m (by norm_num)
  have hw₀ : szegoW θ₀ f w = 0 := ((mul_eq_zero.mp ((congrFun heq w).symm.trans hw)).resolve_left
    hmc)
  obtain ⟨him, hnat, hd⟩ :=
    szegoW_simple_and_real_of_Ico hθ₀ hf_pos hf_mono hf_int hf_sg w hw₀
  have hnat' : analyticOrderNatAt (szegoW θ f) w = 1 := by
    have han0 := analyticOnNhd_szegoW θ₀ hf_int w (Set.mem_univ _)
    have hc : AnalyticAt ℂ (fun _ : ℂ ↦ (-1 : ℂ) ^ m) w := analyticAt_const
    have hne_top_c : analyticOrderAt (fun _ : ℂ ↦ (-1 : ℂ) ^ m) w ≠ ⊤ := by
      rw [hc.analyticOrderAt_eq_zero.mpr hmc]; exact ENat.zero_ne_top
    have hne_top_0 : analyticOrderAt (szegoW θ₀ f) w ≠ ⊤ := fun htop ↦ by
      simp [analyticOrderNatAt, htop] at hnat
    rw [heq]
    change analyticOrderNatAt ((fun _ : ℂ ↦ (-1 : ℂ) ^ m) * szegoW θ₀ f) w = 1
    rw [analyticOrderNatAt_mul hc han0 hne_top_c hne_top_0, hnat]
    simp [analyticOrderNatAt, hc.analyticOrderAt_eq_zero.mpr hmc]
  have hd' : deriv (szegoW θ f) w ≠ 0 := by
    rw [heq, deriv_const_mul _ (analyticOnNhd_szegoW θ₀ hf_int w (Set.mem_univ _)).differentiableAt]
    exact mul_ne_zero hmc hd
  exact ⟨him, hnat', hd'⟩

private lemma szegoW_real_zero_exhaustion {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi)
    {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f)
    (hmid_uniq : ∃! x : ℝ,
      x ∈ Set.Ioo (-(3 * Real.pi / 2) + θ) (Real.pi / 2 + θ) ∧ szegoW θ f x = 0)
    (hlt_ex : θ < Real.pi / 2 →
      ∃ x : ℝ, x ∈ Set.Ioo (-(3 * Real.pi / 2) + θ) (-(Real.pi / 2) + θ) ∧ szegoW θ f x = 0)
    (heq_ex : θ = Real.pi / 2 → szegoW θ f 0 = 0)
    (hgt_ex : Real.pi / 2 < θ →
      ∃ x : ℝ, x ∈ Set.Ioo (-(Real.pi / 2) + θ) (Real.pi / 2 + θ) ∧ szegoW θ f x = 0)
    {x : ℝ} (hFx : szegoW θ f x = 0) :
    (∃ k : ℤ, (1 ≤ k ∨ k ≤ -2) ∧
      x ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Real.pi + θ) (((k : ℝ) + 1 / 2) * Real.pi + θ)) ∨
    (θ < Real.pi / 2 ∧ x ∈ Set.Ioo (-(3 * Real.pi / 2) + θ) (-(Real.pi / 2) + θ)) ∨
    (θ = Real.pi / 2 ∧ x = 0) ∨
    (Real.pi / 2 < θ ∧ x ∈ Set.Ioo (-(Real.pi / 2) + θ) (Real.pi / 2 + θ)) := by
  let k : ℤ := Int.floor ((x - θ) / Real.pi + 1 / 2)
  have hk_le : ((k : ℝ) - 1 / 2) * Real.pi + θ ≤ x := by
    have h1 : (k : ℝ) - 1 / 2 ≤ (x - θ) / Real.pi := by
      have := Int.floor_le ((x - θ) / Real.pi + 1 / 2); dsimp [k] at this ⊢; linarith
    linarith [(le_div_iff₀ Real.pi_pos).mp h1]
  have hk_lt : x < ((k : ℝ) + 1 / 2) * Real.pi + θ := by
    have h1 : (x - θ) / Real.pi < (k : ℝ) + 1 / 2 := by
      have := Int.lt_floor_add_one ((x - θ) / Real.pi + 1 / 2); dsimp [k] at this ⊢; linarith
    linarith [(div_lt_iff₀ Real.pi_pos).mp h1]
  by_cases hk1 : 1 ≤ k
  · have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hmul : (1 / 2 : ℝ) * Real.pi ≤ ((k : ℝ) - 1 / 2) * Real.pi :=
      mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le
    have ha_pos : 0 < ((k : ℝ) - 1 / 2) * Real.pi + θ := by linarith [Real.pi_pos, hθ.1]
    have hx_gt : ((k : ℝ) - 1 / 2) * Real.pi + θ < x :=
      lt_of_le_of_ne hk_le fun he ↦
        szegoW_ne_zero_of_pos_edge hf_pos hf_mono hf_int hf_sg k he (he ▸ ha_pos) hFx
    exact Or.inl ⟨k, Or.inl hk1, hx_gt, hk_lt⟩
  · by_cases hk2 : k ≤ -2
    · have hk2r : (k : ℝ) ≤ -2 := by exact_mod_cast hk2
      have hmul : ((k : ℝ) - 1 / 2) * Real.pi ≤ (-5 / 2 : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le
      have ha_neg : ((k : ℝ) - 1 / 2) * Real.pi + θ < 0 := by linarith [Real.pi_pos, hθ.2]
      have hx_gt : ((k : ℝ) - 1 / 2) * Real.pi + θ < x :=
        lt_of_le_of_ne hk_le fun he ↦
          szegoW_ne_zero_of_neg_edge hf_pos hf_mono hf_int hf_sg k he (he ▸ ha_neg) hFx
      exact Or.inl ⟨k, Or.inr hk2, hx_gt, hk_lt⟩
    · have hk_mid : k = -1 ∨ k = 0 := by omega
      have hx_mid : x ∈ Set.Ioo (-(3 * Real.pi / 2) + θ) (Real.pi / 2 + θ) := by
        rcases hk_mid with hk_neg1 | hk_zero
        · rw [hk_neg1, Int.cast_neg, Int.cast_one] at hk_le hk_lt
          have hx_gt : -(3 * Real.pi / 2) + θ < x :=
            lt_of_le_of_ne (by linarith) fun he ↦
              szegoW_ne_zero_of_neg_edge hf_pos hf_mono hf_int hf_sg (-1)
                (by push_cast; linarith) (by linarith [hθ.2, Real.pi_pos]) hFx
          exact ⟨hx_gt, by linarith [Real.pi_pos]⟩
        · rw [hk_zero, Int.cast_zero] at hk_le hk_lt
          exact ⟨by linarith [Real.pi_pos], by linarith⟩
      obtain ⟨_, _, huniq⟩ := hmid_uniq
      rcases lt_trichotomy θ (Real.pi / 2) with hlt | heq | hgt
      · obtain ⟨z, hz⟩ := hlt_ex hlt
        have hxz : x = z := (huniq x ⟨hx_mid, hFx⟩).trans
          (huniq z ⟨⟨hz.1.1, by linarith [hz.1.2, Real.pi_pos]⟩, hz.2⟩).symm
        exact Or.inr (Or.inl ⟨hlt, hxz ▸ hz.1⟩)
      · have hx0 : x = 0 := (huniq x ⟨hx_mid, hFx⟩).trans
          (huniq 0 ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, heq_ex heq⟩).symm
        exact Or.inr (Or.inr (Or.inl ⟨heq, hx0⟩))
      · obtain ⟨z, hz⟩ := hgt_ex hgt
        have hxz : x = z := (huniq x ⟨hx_mid, hFx⟩).trans
          (huniq z ⟨⟨by linarith [hz.1.1, Real.pi_pos], hz.1.2⟩, hz.2⟩).symm
        exact Or.inr (Or.inr (Or.inr ⟨hgt, hxz ▸ hz.1⟩))

/-- **Szegő `W_θ` theorem (`Lommel.tex:495-502`, `\ref{genint}`).** For `θ ∈ (0, π)` and positive
nondecreasing integrable `f` with `SteadyGrowth f`:
1. All zeros of `szegoW θ f` are real and simple;
2. Every interval `((k - 1/2)π + θ, (k + 1/2)π + θ)` with `k ≥ 1` or `k ≤ -2` contains a unique
   zero;
3. The combined middle interval `(-3π/2 + θ, π/2 + θ)` contains a unique zero, whose subinterval
   (`k = -1` for `θ < π/2`, endpoint `0` for `θ = π/2`, `k = 0` for `π/2 < θ`) is determined by
   the sign of `θ - π/2`;
4. Every real zero of `szegoW θ f` lies in one of these open subintervals (or equals `0` when
   `θ = π/2`), excluding all grid endpoints `((k - 1/2)π + θ)` and the interior midpoint when
   `θ ≠ π/2`. -/
theorem szegoW_simple_and_zeros_of_steadyGrowth {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi)
    {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f) :
    (∀ w : ℂ, szegoW θ f w = 0 →
      w.im = 0 ∧ analyticOrderNatAt (szegoW θ f) w = 1 ∧ deriv (szegoW θ f) w ≠ 0) ∧
    (∀ k : ℤ, 1 ≤ k ∨ k ≤ -2 →
      ∃! x : ℝ, x ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Real.pi + θ)
          (((k : ℝ) + 1 / 2) * Real.pi + θ) ∧
        szegoW θ f x = 0) ∧
    (∃! x : ℝ, x ∈ Set.Ioo (-(3 * Real.pi / 2) + θ) (Real.pi / 2 + θ) ∧ szegoW θ f x = 0) ∧
    (θ < Real.pi / 2 →
      (∃! x : ℝ, x ∈ Set.Ioo (-(3 * Real.pi / 2) + θ) (-(Real.pi / 2) + θ) ∧ szegoW θ f x = 0) ∧
      ∀ x ∈ Set.Ioo (-(Real.pi / 2) + θ) (Real.pi / 2 + θ), szegoW θ f x ≠ 0) ∧
    (θ = Real.pi / 2 →
      szegoW θ f 0 = 0 ∧
      (∀ x ∈ Set.Ioo (-Real.pi) 0, szegoW θ f x ≠ 0) ∧
      (∀ x ∈ Set.Ioo 0 Real.pi, szegoW θ f x ≠ 0)) ∧
    (Real.pi / 2 < θ →
      (∃! x : ℝ, x ∈ Set.Ioo (-(Real.pi / 2) + θ) (Real.pi / 2 + θ) ∧ szegoW θ f x = 0) ∧
      ∀ x ∈ Set.Ioo (-(3 * Real.pi / 2) + θ) (-(Real.pi / 2) + θ), szegoW θ f x ≠ 0) ∧
    (∀ x : ℝ, szegoW θ f x = 0 →
      (∃ k : ℤ, (1 ≤ k ∨ k ≤ -2) ∧
        x ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Real.pi + θ) (((k : ℝ) + 1 / 2) * Real.pi + θ)) ∨
      (θ < Real.pi / 2 ∧ x ∈ Set.Ioo (-(3 * Real.pi / 2) + θ) (-(Real.pi / 2) + θ)) ∨
      (θ = Real.pi / 2 ∧ x = 0) ∨
      (Real.pi / 2 < θ ∧ x ∈ Set.Ioo (-(Real.pi / 2) + θ) (Real.pi / 2 + θ))) := by
  have hF := analyticOnNhd_szegoW θ hf_int
  have hconj := szegoW_conj θ f
  have hreal := szegoW_simple_and_real_of_Ico ⟨hθ.1.le, hθ.2⟩ hf_pos hf_mono hf_int hf_sg
  have hk_branch : ∀ k : ℤ, 1 ≤ k ∨ k ≤ -2 →
      ∃! x : ℝ, x ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Real.pi + θ)
          (((k : ℝ) + 1 / 2) * Real.pi + θ) ∧
        szegoW θ f x = 0 := fun k hk ↦ by
    rcases hk with hk | hk
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have ha_pos : 0 < ((k : ℝ) - 1 / 2) * Real.pi + θ := by nlinarith [Real.pi_pos, hθ.1]
      have hb_pos : 0 < ((k : ℝ) + 1 / 2) * Real.pi + θ := by nlinarith [Real.pi_pos, hθ.1]
      exact uniq_open_of_Icc
        (szegoW_ne_zero_of_pos_edge hf_pos hf_mono hf_int hf_sg k rfl ha_pos)
        (szegoW_ne_zero_of_pos_edge hf_pos hf_mono hf_int hf_sg (k + 1)
          (by push_cast; ring) hb_pos)
        (rect_count_one_props hF hconj (by linarith [Real.pi_pos])
          (interval_zero_count_of_pos θ hf_pos hf_mono hf_int hf_sg ha_pos)).2
    · have hk2 : (k : ℝ) ≤ -2 := by exact_mod_cast hk
      have hb_neg : ((k : ℝ) + 1 / 2) * Real.pi + θ < 0 := by nlinarith [Real.pi_pos, hθ.2]
      have ha_neg : ((k : ℝ) - 1 / 2) * Real.pi + θ < 0 := by linarith [Real.pi_pos]
      exact uniq_open_of_Icc
        (szegoW_ne_zero_of_neg_edge hf_pos hf_mono hf_int hf_sg k rfl ha_neg)
        (szegoW_ne_zero_of_neg_edge hf_pos hf_mono hf_int hf_sg (k + 1)
          (by push_cast; ring) hb_neg)
        (rect_count_one_props hF hconj (by linarith [Real.pi_pos])
          (interval_zero_count_of_neg θ hf_pos hf_mono hf_int hf_sg hb_neg)).2
  have hmid_uniq : ∃! x : ℝ,
      x ∈ Set.Ioo (-(3 * Real.pi / 2) + θ) (Real.pi / 2 + θ) ∧ szegoW θ f x = 0 :=
    uniq_open_of_Icc
      (szegoW_ne_zero_of_neg_edge hf_pos hf_mono hf_int hf_sg (-1)
        (by push_cast; ring) (by linarith [hθ.2, Real.pi_pos]))
      (szegoW_ne_zero_of_pos_edge hf_pos hf_mono hf_int hf_sg 1
        (by push_cast; ring) (by linarith [hθ.1, Real.pi_pos]))
      (rect_count_one_props hF hconj (by linarith [Real.pi_pos])
        (interval_zero_count_mid hθ hf_pos hf_mono hf_int)).2
  have hlt_branch : θ < Real.pi / 2 →
      (∃! x : ℝ, x ∈ Set.Ioo (-(3 * Real.pi / 2) + θ) (-(Real.pi / 2) + θ) ∧
        szegoW θ f x = 0) ∧
      ∀ x ∈ Set.Ioo (-(Real.pi / 2) + θ) (Real.pi / 2 + θ), szegoW θ f x ≠ 0 := fun hlt ↦ by
    have hsub : ∃! x : ℝ,
        x ∈ Set.Ioo (-(3 * Real.pi / 2) + θ) (-(Real.pi / 2) + θ) ∧ szegoW θ f x = 0 := by
      have hre := (rect_count_one_props hF hconj (by linarith [Real.pi_pos])
        (interval_zero_count_of_neg θ hf_pos hf_mono hf_int hf_sg (k := -1)
          (by push_cast; linarith))).2
      rw [show (((-1 : ℤ) : ℝ) - 1 / 2) * Real.pi + θ = -(3 * Real.pi / 2) + θ by
          push_cast; ring,
        show (((-1 : ℤ) : ℝ) + 1 / 2) * Real.pi + θ = -(Real.pi / 2) + θ by
          push_cast; ring] at hre
      exact uniq_open_of_Icc
        (szegoW_ne_zero_of_neg_edge hf_pos hf_mono hf_int hf_sg (-1)
          (by push_cast; ring) (by linarith [Real.pi_pos]))
        (szegoW_ne_zero_of_neg_edge hf_pos hf_mono hf_int hf_sg 0
          (by push_cast; ring) (by linarith)) hre
    refine ⟨hsub, fun x hx hFx ↦ ?_⟩
    obtain ⟨y, _, huniq⟩ := hmid_uniq
    obtain ⟨z, hz, _⟩ := hsub
    have hyz := huniq z ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2, Real.pi_pos]⟩, hz.2⟩
    have hxy := huniq x ⟨⟨by linarith [hx.1, Real.pi_pos], hx.2⟩, hFx⟩
    linarith [hz.1.2, hx.1]
  have heq_branch : θ = Real.pi / 2 →
      szegoW θ f 0 = 0 ∧
      (∀ x ∈ Set.Ioo (-Real.pi) 0, szegoW θ f x ≠ 0) ∧
      (∀ x ∈ Set.Ioo 0 Real.pi, szegoW θ f x ≠ 0) := fun heq ↦ by
    subst heq
    have h0 : szegoW (Real.pi / 2) f 0 = 0 := by rw [szegoW_pi_div_two, polyaV_zero]
    refine ⟨h0, fun x hx hFx ↦ ?_, fun x hx hFx ↦ ?_⟩
    · obtain ⟨_, _, huniq⟩ := hmid_uniq
      have := huniq x ⟨⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩, hFx⟩
      have := huniq 0 ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, h0⟩
      linarith [hx.2]
    · obtain ⟨_, _, huniq⟩ := hmid_uniq
      have := huniq x ⟨⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩, hFx⟩
      have := huniq 0 ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, h0⟩
      linarith [hx.1]
  have hgt_branch : Real.pi / 2 < θ →
      (∃! x : ℝ, x ∈ Set.Ioo (-(Real.pi / 2) + θ) (Real.pi / 2 + θ) ∧ szegoW θ f x = 0) ∧
      ∀ x ∈ Set.Ioo (-(3 * Real.pi / 2) + θ) (-(Real.pi / 2) + θ), szegoW θ f x ≠ 0 :=
    fun hgt ↦ by
    have hsub : ∃! x : ℝ,
        x ∈ Set.Ioo (-(Real.pi / 2) + θ) (Real.pi / 2 + θ) ∧ szegoW θ f x = 0 := by
      have hre := (rect_count_one_props hF hconj (by linarith [Real.pi_pos])
        (interval_zero_count_of_pos θ hf_pos hf_mono hf_int hf_sg (k := 0)
          (by push_cast; linarith))).2
      rw [show (((0 : ℤ) : ℝ) - 1 / 2) * Real.pi + θ = -(Real.pi / 2) + θ by
          push_cast; ring,
        show (((0 : ℤ) : ℝ) + 1 / 2) * Real.pi + θ = Real.pi / 2 + θ by
          push_cast; ring] at hre
      exact uniq_open_of_Icc
        (szegoW_ne_zero_of_pos_edge hf_pos hf_mono hf_int hf_sg 0
          (by push_cast; ring) (by linarith))
        (szegoW_ne_zero_of_pos_edge hf_pos hf_mono hf_int hf_sg 1
          (by push_cast; ring) (by linarith [Real.pi_pos])) hre
    refine ⟨hsub, fun x hx hFx ↦ ?_⟩
    obtain ⟨y, _, huniq⟩ := hmid_uniq
    obtain ⟨z, hz, _⟩ := hsub
    have hyz := huniq z ⟨⟨by linarith [hz.1.1, Real.pi_pos], hz.1.2⟩, hz.2⟩
    have hxy := huniq x ⟨⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩, hFx⟩
    linarith [hz.1.1, hx.2]
  exact ⟨hreal, hk_branch, hmid_uniq, hlt_branch, heq_branch, hgt_branch, fun _ hFx ↦
    szegoW_real_zero_exhaustion hθ hf_pos hf_mono hf_int hf_sg hmid_uniq
      (fun h ↦ (hlt_branch h).1.exists) (fun h ↦ (heq_branch h).1)
      (fun h ↦ (hgt_branch h).1.exists) hFx⟩

/-- At `θ = π / 2`, `szegoW (π / 2) f = polyaV f` vanishes at `0`, which lies on the boundary
between the `k = -1` and `k = 0` open intervals `((k - 1/2)π + π/2, (k + 1/2)π + π/2)`. -/
theorem szegoW_pi_div_two_zero_not_in_open_intervals (f : ℝ → ℝ) :
    szegoW (Real.pi / 2) f 0 = 0 ∧
      (0 : ℝ) ∉ ⋃ k : ℤ, Set.Ioo (((k : ℝ) - 1 / 2) * Real.pi + Real.pi / 2)
        (((k : ℝ) + 1 / 2) * Real.pi + Real.pi / 2) := by
  refine ⟨by rw [szegoW_pi_div_two, polyaV_zero], fun hmem ↦ ?_⟩
  rcases Set.mem_iUnion.mp hmem with ⟨k, hk1, hk2⟩
  have hk1' : k < 0 := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 0)
  have hk2' : 0 < k + 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : (0 : ℝ) < (k : ℝ) + 1)
  omega

/-- **Pólya's theorem (`\ref{ThP}`, steady-growth part for `V`)**: if `f` is positive,
nondecreasing, integrable on `[0, 1]`, and grows steadily, then all zeros of `polyaV f` are real
and simple, `polyaV f 0 = 0`, `(-π, 0) ∪ (0, π)` is zero-free, each `(kπ, (k+1)π)` (`k ≥ 1`) and
`(-(k+1)π, -kπ)` (`k ≥ 1`) contains a unique zero, and these open intervals exhaust all nonzero
real zeros (excluding every `±kπ` for `k ≥ 1`). -/
theorem polyaV_simple_and_zeros_of_steadyGrowth {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f) :
    (∀ w : ℂ, polyaV f w = 0 →
      w.im = 0 ∧ analyticOrderNatAt (polyaV f) w = 1 ∧ deriv (polyaV f) w ≠ 0) ∧
    polyaV f 0 = 0 ∧
    (∀ x ∈ Set.Ioo (-Real.pi) 0, polyaV f x ≠ 0) ∧
    (∀ x ∈ Set.Ioo 0 Real.pi, polyaV f x ≠ 0) ∧
    (∀ k : ℕ, 1 ≤ k →
      ∃! x : ℝ, x ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) ∧
        polyaV f x = 0) ∧
    (∀ k : ℕ, 1 ≤ k →
      ∃! x : ℝ, x ∈ Set.Ioo (-(((k : ℝ) + 1) * Real.pi)) (-((k : ℝ) * Real.pi)) ∧
        polyaV f x = 0) ∧
    (∀ x : ℝ, 0 < x → polyaV f x = 0 →
      ∃ k : ℕ, 1 ≤ k ∧ x ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)) ∧
    (∀ x : ℝ, x < 0 → polyaV f x = 0 →
      ∃ k : ℕ, 1 ≤ k ∧
        x ∈ Set.Ioo (-(((k : ℝ) + 1) * Real.pi)) (-((k : ℝ) * Real.pi))) := by
  have hθ : Real.pi / 2 ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨hreal, hk, _, _, hmid, _, hexh⟩ :=
    szegoW_simple_and_zeros_of_steadyGrowth hθ hf_pos hf_mono hf_int hf_sg
  obtain ⟨_, hneg0, hpos0⟩ := hmid rfl
  have heq : polyaV f = szegoW (Real.pi / 2) f := funext fun z ↦ (szegoW_pi_div_two f z).symm
  have hpos_k : ∀ k : ℕ, 1 ≤ k →
      ∃! x : ℝ, x ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) ∧
        polyaV f x = 0 := fun k hkle ↦ by
    have h1 := hk (k : ℤ) (Or.inl (by exact_mod_cast hkle))
    rw [show (((k : ℤ) : ℝ) - 1 / 2) * Real.pi + Real.pi / 2 = (k : ℝ) * Real.pi by
        push_cast; ring,
      show (((k : ℤ) : ℝ) + 1 / 2) * Real.pi + Real.pi / 2 = ((k : ℝ) + 1) * Real.pi by
        push_cast; ring] at h1
    simpa only [heq] using h1
  have hneg_k : ∀ k : ℕ, 1 ≤ k →
      ∃! x : ℝ, x ∈ Set.Ioo (-(((k : ℝ) + 1) * Real.pi)) (-((k : ℝ) * Real.pi)) ∧
        polyaV f x = 0 := fun k hkle ↦ by
    obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, huniq⟩ := hpos_k k hkle
    refine ⟨-x₀, ⟨⟨by linarith [hx₀1.2], by linarith [hx₀1.1]⟩, ?_⟩, fun y ⟨hy1, hy2⟩ ↦ ?_⟩
    · rw [Complex.ofReal_neg, polyaV_neg, neg_eq_zero]; exact hx₀2
    · have hy' : -y ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) ∧
          polyaV f ((-y : ℝ) : ℂ) = 0 := by
        refine ⟨⟨by linarith [hy1.2], by linarith [hy1.1]⟩, ?_⟩
        rw [Complex.ofReal_neg, polyaV_neg, neg_eq_zero]; exact hy2
      linarith [huniq (-y) hy']
  have hpos_exh : ∀ x : ℝ, 0 < x → polyaV f x = 0 →
      ∃ k : ℕ, 1 ≤ k ∧ x ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) := by
    intro x hx hFx
    rcases hexh x (by rw [← heq]; exact hFx) with ⟨k, hk_case, hmem⟩ | h1 | h2 | h3
    · rcases hk_case with hk1 | hk2
      · refine ⟨k.toNat, by omega, ?_⟩
        have hk_cast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [hk_cast]
        exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      · have hk2r : (k : ℝ) ≤ -2 := by exact_mod_cast hk2
        have hmul : ((k : ℝ) + 1 / 2) * Real.pi ≤ (-3 / 2 : ℝ) * Real.pi :=
          mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le
        linarith [hmem.2, Real.pi_pos]
    · exact absurd h1.1 (lt_irrefl _)
    · linarith [h2.2]
    · exact absurd h3.1 (lt_irrefl _)
  refine ⟨fun w hw ↦ heq ▸ hreal w (heq ▸ hw), polyaV_zero f,
    fun x hx hFx ↦ hneg0 x hx (by rw [← heq]; exact hFx),
    fun x hx hFx ↦ hpos0 x hx (by rw [← heq]; exact hFx), hpos_k, hneg_k, hpos_exh, ?_⟩
  intro x hx hFx
  have hneg : polyaV f ((-x : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_neg, polyaV_neg, neg_eq_zero]; exact hFx
  obtain ⟨k, hkle, hkmem⟩ := hpos_exh (-x) (neg_pos.mpr hx) hneg
  exact ⟨k, hkle, by linarith [hkmem.2], by linarith [hkmem.1]⟩

private lemma polyaU_pos_zero_exhaustion {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f)
    (hcenter : ∀ x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), polyaU f x ≠ 0)
    {x : ℝ} (hx : 0 ≤ x) (hFx : polyaU f x = 0) :
    ∃ k : ℕ, x ∈ Set.Ioo ((2 * (k : ℝ) + 1) * Real.pi / 2)
      ((2 * (k : ℝ) + 3) * Real.pi / 2) := by
  have hx_gt : Real.pi / 2 < x := by
    by_contra hle
    push Not at hle
    exact hcenter x ⟨by linarith [Real.pi_pos], hle⟩ hFx
  have harg_nn : 0 ≤ x / Real.pi - 1 / 2 := by
    have : 1 / 2 < x / Real.pi := by rw [lt_div_iff₀ Real.pi_pos]; linarith
    linarith
  let k : ℕ := Nat.floor (x / Real.pi - 1 / 2)
  have hk_le : (2 * (k : ℝ) + 1) * Real.pi / 2 ≤ x := by
    have h1 : (k : ℝ) + 1 / 2 ≤ x / Real.pi := by
      have := Nat.floor_le harg_nn; dsimp [k] at this ⊢; linarith
    linarith [(le_div_iff₀ Real.pi_pos).mp h1]
  have hk_lt : x < (2 * (k : ℝ) + 3) * Real.pi / 2 := by
    have h1 : x / Real.pi < (k : ℝ) + 3 / 2 := by
      have := Nat.lt_floor_add_one (x / Real.pi - 1 / 2); dsimp [k] at this ⊢; linarith
    linarith [(div_lt_iff₀ Real.pi_pos).mp h1]
  have hx_strict : (2 * (k : ℝ) + 1) * Real.pi / 2 < x :=
    lt_of_le_of_ne hk_le fun he ↦
      szegoW_ne_zero_of_pos_edge (θ := 0) (a := x) hf_pos hf_mono hf_int hf_sg (k + 1 : ℤ)
        (by push_cast; linarith) (by linarith [Real.pi_pos]) (by rw [szegoW_zero]; exact hFx)
  exact ⟨k, hx_strict, hk_lt⟩

/-- **Pólya's theorem (`\ref{ThP}`, steady-growth part for `U`)**: if `f` is positive,
nondecreasing, integrable on `[0, 1]`, and grows steadily, then all zeros of `polyaU f` are real
and simple, `[-π/2, π/2]` is zero-free, each `((2k+1)π/2, (2k+3)π/2)` (`k : ℕ`) and its negative
reflection contains a unique zero, and these open intervals exhaust all real zeros (excluding every
`±(2k+1)π/2` for `k : ℕ`). -/
theorem polyaU_simple_and_zeros_of_steadyGrowth {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f) :
    (∀ w : ℂ, polyaU f w = 0 →
      w.im = 0 ∧ analyticOrderNatAt (polyaU f) w = 1 ∧ deriv (polyaU f) w ≠ 0) ∧
    (∀ x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), polyaU f x ≠ 0) ∧
    (∀ k : ℕ,
      ∃! x : ℝ, x ∈ Set.Ioo ((2 * (k : ℝ) + 1) * Real.pi / 2)
          ((2 * (k : ℝ) + 3) * Real.pi / 2) ∧
        polyaU f x = 0) ∧
    (∀ k : ℕ,
      ∃! x : ℝ, x ∈ Set.Ioo (-((2 * (k : ℝ) + 3) * Real.pi / 2))
          (-((2 * (k : ℝ) + 1) * Real.pi / 2)) ∧
        polyaU f x = 0) ∧
    (∀ x : ℝ, 0 ≤ x → polyaU f x = 0 →
      ∃ k : ℕ, x ∈ Set.Ioo ((2 * (k : ℝ) + 1) * Real.pi / 2)
        ((2 * (k : ℝ) + 3) * Real.pi / 2)) ∧
    (∀ x : ℝ, x ≤ 0 → polyaU f x = 0 →
      ∃ k : ℕ, x ∈ Set.Ioo (-((2 * (k : ℝ) + 3) * Real.pi / 2))
        (-((2 * (k : ℝ) + 1) * Real.pi / 2))) := by
  have heq : polyaU f = szegoW 0 f := funext fun z ↦ (szegoW_zero f z).symm
  have hreal := szegoW_simple_and_real_of_Ico ⟨le_rfl, Real.pi_pos⟩ hf_pos hf_mono hf_int hf_sg
  have hF := analyticOnNhd_szegoW 0 hf_int
  have hconj := szegoW_conj 0 f
  have hcenter : ∀ x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), polyaU f x ≠ 0 :=
    fun x hx hFx ↦ no_zero_of_rect_count_zero hF (by linarith [Real.pi_pos])
      (by simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat] using
        interval_zero_count_center hf_pos hf_mono hf_int)
      (a := -(Real.pi / 2)) (b := Real.pi / 2) hx (by rw [← heq]; exact hFx)
  have hpos_k : ∀ k : ℕ,
      ∃! x : ℝ, x ∈ Set.Ioo ((2 * (k : ℝ) + 1) * Real.pi / 2)
          ((2 * (k : ℝ) + 3) * Real.pi / 2) ∧
        polyaU f x = 0 := fun k ↦ by
    have hre := (rect_count_one_props hF hconj (by linarith [Real.pi_pos])
      (interval_zero_count ⟨le_rfl, Real.pi_pos⟩ hf_pos hf_mono hf_int hf_sg
        (k := k + 1) (by omega))).2
    have hre' : ∃! x : ℝ, x ∈ Set.Icc ((2 * (k : ℝ) + 1) * Real.pi / 2)
        ((2 * (k : ℝ) + 3) * Real.pi / 2) ∧ szegoW 0 f x = 0 := by
      rwa [show (((k + 1 : ℕ) : ℝ) - 1 / 2) * Real.pi + 0 = (2 * (k : ℝ) + 1) * Real.pi / 2 by
          push_cast; ring,
        show (((k + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi + 0 = (2 * (k : ℝ) + 3) * Real.pi / 2 by
          push_cast; ring] at hre
    have ha_ne : szegoW 0 f ((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ) ≠ 0 :=
      szegoW_ne_zero_of_pos_edge (θ := 0) hf_pos hf_mono hf_int hf_sg (k + 1 : ℤ)
        (by push_cast; ring) (by positivity)
    have hb_ne : szegoW 0 f ((2 * (k : ℝ) + 3) * Real.pi / 2 : ℝ) ≠ 0 :=
      szegoW_ne_zero_of_pos_edge (θ := 0) hf_pos hf_mono hf_int hf_sg (k + 2 : ℤ)
        (by push_cast; ring) (by positivity)
    simpa only [heq] using uniq_open_of_Icc ha_ne hb_ne hre'
  have hneg_k : ∀ k : ℕ,
      ∃! x : ℝ, x ∈ Set.Ioo (-((2 * (k : ℝ) + 3) * Real.pi / 2))
          (-((2 * (k : ℝ) + 1) * Real.pi / 2)) ∧
        polyaU f x = 0 := fun k ↦ by
    obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, huniq⟩ := hpos_k k
    refine ⟨-x₀, ⟨⟨by linarith [hx₀1.2], by linarith [hx₀1.1]⟩, ?_⟩, fun y ⟨hy1, hy2⟩ ↦ ?_⟩
    · rw [Complex.ofReal_neg, polyaU_neg]; exact hx₀2
    · have hy' : -y ∈ Set.Ioo ((2 * (k : ℝ) + 1) * Real.pi / 2)
          ((2 * (k : ℝ) + 3) * Real.pi / 2) ∧ polyaU f ((-y : ℝ) : ℂ) = 0 := by
        refine ⟨⟨by linarith [hy1.2], by linarith [hy1.1]⟩, ?_⟩
        rw [Complex.ofReal_neg, polyaU_neg]; exact hy2
      linarith [huniq (-y) hy']
  refine ⟨fun w hw ↦ heq ▸ hreal w (heq ▸ hw), hcenter, hpos_k, hneg_k,
    fun x hx hFx ↦ polyaU_pos_zero_exhaustion hf_pos hf_mono hf_int hf_sg hcenter hx hFx, ?_⟩
  intro x hx hFx
  have hneg : polyaU f ((-x : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_neg, polyaU_neg]; exact hFx
  obtain ⟨k, hkmem⟩ :=
    polyaU_pos_zero_exhaustion hf_pos hf_mono hf_int hf_sg hcenter (neg_nonneg.mpr hx) hneg
  exact ⟨k, by linarith [hkmem.2], by linarith [hkmem.1]⟩

/-! ### 3. General Nondecreasing Realness via Hurwitz -/

/-- **General Szegő `W_θ` realness (`Lommel.tex:495-502`)**: for any `θ : ℝ` and any positive
nondecreasing integrable function `f` on `(0, 1)` (without `SteadyGrowth`), every complex zero
of `szegoW θ f` is real. -/
theorem szegoW_eq_zero_imp_im_eq_zero (θ : ℝ) {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) {z : ℂ} (hz : szegoW θ f z = 0) :
    z.im = 0 := by
  let Ω : Set ℂ := {w : ℂ | 0 < w.im}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_im
  have hconn : IsPreconnected Ω := (convex_halfSpace_im_gt 0).isPreconnected
  let F : ℝ → ℂ → ℂ := fun ε w ↦ szegoW θ (fun t ↦ f t + ε * t) w
  have hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableOn ℂ (F ε) Ω :=
    Eventually.of_forall fun ε ↦ (analyticOnNhd_univ_iff_differentiable.mp
      (analyticOnNhd_szegoW θ (hf_int.add
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable))).differentiableOn
  have hlu := (tendstoLocallyUniformly_szegoW_add_id θ hf_int).tendstoLocallyUniformlyOn (s := Ω)
  have hconv : TendstoLocallyUniformlyOn F (szegoW θ f) (𝓝[>] (0 : ℝ)) Ω :=
    fun u hu w hw ↦ let ⟨t, ht, h⟩ := hlu u hu w hw; ⟨t, ht, h.filter_mono nhdsWithin_le_nhds⟩
  have hne : ∃ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ Ω, F ε w ≠ 0 :=
    (Filter.Eventually.frequently
      (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε)).mono fun ε hε w hw h0 ↦ by
      have hfε_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t + ε * t := fun t ht ↦
        add_pos (hf_pos t ht) (mul_pos hε ht.1)
      have hfε_mono : MonotoneOn (fun t ↦ f t + ε * t) (Set.Ioo (0 : ℝ) 1) :=
        fun t₁ ht₁ t₂ ht₂ h12 ↦ add_le_add (hf_mono ht₁ ht₂ h12)
          (mul_le_mul_of_nonneg_left h12 hε.le)
      have hfε_smono : StrictMonoOn (fun t ↦ f t + ε * t) (Set.Ioo (0 : ℝ) 1) :=
        fun t₁ ht₁ t₂ ht₂ h12 ↦ add_lt_add_of_le_of_lt (hf_mono ht₁ ht₂ h12.le)
          (mul_lt_mul_of_pos_left h12 hε)
      have hfε_int : IntervalIntegrable (fun t ↦ f t + ε * t) volume 0 1 :=
        hf_int.add (Continuous.continuousOn (by fun_prop)).intervalIntegrable
      have him := (szegoW_simple_and_real_of_steadyGrowth θ hfε_pos hfε_mono hfε_int
        (steadyGrowth_of_strictMonoOn hfε_smono) w h0).1
      exact hw.ne' him
  have h_uhp : ∀ w ∈ Ω, szegoW θ f w ≠ 0 := by
    rcases TauCeti.hurwitz hΩ hconn hF hconv hne with h | hall0
    · exact h
    · obtain ⟨Y₀, hY₀, hpos⟩ := szegoW_horizontal_rot_pos θ hf_pos hf_mono hf_int 0 0
      have hrot := (hpos Y₀ le_rfl 0 (left_mem_Icc.mpr le_rfl)).1
      have hmem : ((0 : ℝ) : ℂ) + (Y₀ : ℂ) * Complex.I ∈ Ω := by simp [Ω, hY₀]
      rw [hall0 _ hmem, mul_zero, Complex.zero_re] at hrot
      exact False.elim (lt_irrefl 0 hrot)
  rcases lt_trichotomy z.im 0 with hlt | heq | hgt
  · have hmem : starRingEnd ℂ z ∈ Ω := by simp [Ω, hlt]
    have h0 : szegoW θ f (starRingEnd ℂ z) = 0 := by rw [szegoW_conj, hz, map_zero]
    exact absurd h0 (h_uhp _ hmem)
  · exact heq
  · exact absurd hz (h_uhp z hgt)

/-- **Pólya's theorem (`\ref{ThP}`, realness of zeros for `V`)**: for any positive nondecreasing
integrable function `f` on `(0, 1)`, every complex zero of `polyaV f` is real. -/
theorem polyaV_eq_zero_imp_im_eq_zero {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) {z : ℂ} (hz : polyaV f z = 0) :
    z.im = 0 :=
  szegoW_eq_zero_imp_im_eq_zero (Real.pi / 2) hf_pos hf_mono hf_int
    (by simpa only [szegoW_pi_div_two] using hz)

/-- **Pólya's theorem (`\ref{ThP}`, realness of zeros for `U`)**: for any positive nondecreasing
integrable function `f` on `(0, 1)`, every complex zero of `polyaU f` is real. -/
theorem polyaU_eq_zero_imp_im_eq_zero {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) {z : ℂ} (hz : polyaU f z = 0) :
    z.im = 0 :=
  szegoW_eq_zero_imp_im_eq_zero 0 hf_pos hf_mono hf_int
    (by simpa only [szegoW_zero] using hz)

/-! ### 4. Antitone Positivity of `polyaV` on `(0, ∞)` -/

/-- Nonnegativity of `polyaV f x` for `x ≥ 0` when `f` is positive and antitone on `(0, 1)`. -/
theorem polyaV_nonneg_of_antitone_pos {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_anti : AntitoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (polyaV f x).re := by
  rw [polyaV_ofReal_re hf_int x]
  exact integral_sin_nonneg_of_antitoneOn hf_pos hf_anti hf_int hx

/-- Strict positivity of `polyaV f x` for `x > 0` when `f` is positive, antitone on `(0, 1)`, and
not piecewise constant on equal subintervals `(m/M, (m+1)/M)`. -/
theorem polyaV_pos_of_antitone_pos {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_anti : AntitoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) {x : ℝ} (hx : 0 < x)
    (hnc : ∀ M : ℕ, 1 ≤ M → x = 2 * (M : ℝ) * Real.pi →
      ¬ ∃ c : Fin M → ℝ, ∀ m : Fin M,
        ∀ s ∈ Set.Ioo ((m : ℝ) / M) (((m : ℝ) + 1) / M), f s = c m) :
    0 < (polyaV f x).re := by
  rw [polyaV_ofReal_re hf_int x]
  exact integral_sin_pos_of_antitoneOn hf_pos hf_anti hf_int hx hnc

/-- Strict positivity of `polyaV f x` for `x > 0` when `f` is positive, antitone, and satisfies
`SteadyGrowth f`. -/
theorem polyaV_pos_of_antitone_pos_of_steadyGrowth {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_anti : AntitoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f) {x : ℝ} (hx : 0 < x) :
    0 < (polyaV f x).re :=
  polyaV_pos_of_antitone_pos hf_pos hf_anti hf_int hx fun _ hM _ ↦
    not_piecewise_const_of_steadyGrowth hf_sg hM

/-- Strict positivity of `polyaV f x` for `x > 0` when `f` is positive and strictly antitone on
`(0, 1)`. -/
theorem polyaV_strictly_pos_of_strictAnti_pos {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_anti : StrictAntiOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) {x : ℝ} (hx : 0 < x) :
    0 < (polyaV f x).re :=
  polyaV_pos_of_antitone_pos_of_steadyGrowth hf_pos hf_anti.antitoneOn hf_int
    (steadyGrowth_of_strictAntiOn hf_anti) hx

/-- Strict positivity of `polyaV f x` for `x > 0` when `f` is positive, antitone on `(0, 1)`, and
tends to `0` as `t → 1⁻`. -/
theorem polyaV_pos_of_antitone_pos_of_tendsto_zero {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_anti : AntitoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1)
    (hf_lim : Filter.Tendsto f (𝓝[<] 1) (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    0 < (polyaV f x).re :=
  polyaV_pos_of_antitone_pos hf_pos hf_anti hf_int hx fun _ hM _ ↦
    not_piecewise_const_of_tendsto_zero hf_pos hf_lim hM

end Papers.arxiv_2312_00426

end
