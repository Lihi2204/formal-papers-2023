module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schlosser, "Infinite order
   differential operators associated with superoscillations in the half-plane barrier",
   arXiv:2305.19715 (v1), https://arxiv.org/abs/2305.19715v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Fresnel Integral Contour Rotation Lemma

This module formalizes the Fresnel integral contour-rotation lemma (`lem_Fresnel_integral`,
`Eq_Fresnel_estimate`) of `arXiv:2305.19715v1`, Section 2, justifying the rotation of the radial
integral from $(0, \infty)$ to the complex ray $e^{i\alpha}(0, \infty)$ for $\alpha \in (0, \pi/2)$
and the $\varepsilon \to 0^+$ limit, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_19715.integrableOn_fresnel_real`: integrability on $(0, \infty)$ of the
  $\varepsilon$-regularized Fresnel integrand along the positive real axis for $\varepsilon > 0$.
* `Papers.arxiv_2305_19715.integrableOn_fresnel_rotated`: integrability on $(0, \infty)$ of the
  rotated Fresnel integrand along $e^{i\alpha}(0, \infty)$ for
  $0 \le \varepsilon \le \frac{a}{2}\sin(2\alpha)$.
* `Papers.arxiv_2305_19715.fresnel_rotated_integrableOn`: unregularized ($\varepsilon = 0$)
  integrability on $(0, \infty)$ along $e^{i\alpha}(0, \infty)$.
* `Papers.arxiv_2305_19715.fresnel_integral_shift_eq`: Cauchy–Goursat contour rotation identity
  for $0 < \varepsilon \le \frac{a}{2}\sin(2\alpha)$.
* `Papers.arxiv_2305_19715.tendsto_fresnel_integral`: convergence as $\varepsilon \to 0^+$ to the
  unregularized rotated Fresnel integral (`lem_Fresnel_integral`).

## Source correspondence

* `main.tex` (`arXiv:2305.19715v1`, Section 2, L204–217):
  `lem_Fresnel_integral` and `Eq_Fresnel_estimate`.

## Formalization Notes

None.
-/

public section

open scoped Real Topology Interval
open MeasureTheory Set Filter

namespace Papers.arxiv_2305_19715

/-! ### Elementary Trigonometric and Decay Bounds -/

private lemma cos_pos_of_mem_Icc_Ioo {α φ : ℝ}
    (hα : α ∈ Ioo 0 (Real.pi / 2)) (hφ : φ ∈ Icc 0 α) :
    0 < Real.cos φ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hφ.1], hφ.2.trans_lt hα.2⟩

private lemma sin_two_mul_pos {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    0 < Real.sin (2 * α) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2])

private lemma fresnel_decay_const_le {a α ε φ : ℝ} (ha : 0 < a)
    (hα : α ∈ Ioo 0 (Real.pi / 2)) (hε0 : 0 ≤ ε)
    (hε : ε ≤ a * Real.sin (2 * α) / 2) (hφ : φ ∈ Icc 0 α) :
    min ε (a * Real.sin (2 * α) / 2) ≤ a * Real.sin (2 * φ) + ε * Real.cos (2 * φ) := by
  by_cases hφpi : φ ≤ Real.pi / 4
  · have h2φ_nonneg : 0 ≤ 2 * φ := by linarith [hφ.1]
    have h2φ_le : 2 * φ ≤ Real.pi / 2 := by linarith
    have hsin : 0 ≤ Real.sin (2 * φ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi h2φ_nonneg (by linarith [Real.pi_pos])
    have hcos : 0 ≤ Real.cos (2 * φ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h2φ_le⟩
    have hsum_sq : 1 ≤ (Real.sin (2 * φ) + Real.cos (2 * φ)) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (2 * φ)
      nlinarith [mul_nonneg hsin hcos]
    have hsum : 1 ≤ Real.sin (2 * φ) + Real.cos (2 * φ) := by
      nlinarith [add_nonneg hsin hcos]
    have hεa : ε ≤ a := by
      have hsin_le : Real.sin (2 * α) ≤ 1 := Real.sin_le_one _
      nlinarith
    have h1 : ε ≤ ε * (Real.sin (2 * φ) + Real.cos (2 * φ)) := by nlinarith
    have h2 : ε * Real.sin (2 * φ) ≤ a * Real.sin (2 * φ) :=
      mul_le_mul_of_nonneg_right hεa hsin
    exact (min_le_left _ _).trans (by linarith)
  · have hlt : Real.pi / 4 < φ := lt_of_not_ge hφpi
    have hpi_a_nonneg : -(Real.pi / 2) ≤ Real.pi - 2 * α := by linarith [hα.2, Real.pi_pos]
    have hpi_phi_le : Real.pi - 2 * φ ≤ Real.pi / 2 := by linarith
    have hpi_le : Real.pi - 2 * α ≤ Real.pi - 2 * φ := by linarith [hφ.2]
    have hmem_a : Real.pi - 2 * α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨hpi_a_nonneg, hpi_le.trans hpi_phi_le⟩
    have hmem_phi : Real.pi - 2 * φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨hpi_a_nonneg.trans hpi_le, hpi_phi_le⟩
    have hsin_le : Real.sin (2 * α) ≤ Real.sin (2 * φ) := by
      rw [← Real.sin_pi_sub (2 * α), ← Real.sin_pi_sub (2 * φ)]
      exact Real.strictMonoOn_sin.monotoneOn hmem_a hmem_phi hpi_le
    have hcos_ge : -1 ≤ Real.cos (2 * φ) := Real.neg_one_le_cos _
    have hεcos : -ε ≤ ε * Real.cos (2 * φ) := by nlinarith
    have hasin : a * Real.sin (2 * α) ≤ a * Real.sin (2 * φ) :=
      mul_le_mul_of_nonneg_left hsin_le ha.le
    exact (min_le_right _ _).trans (by linarith)

private lemma fresnel_decay_const_at_alpha {a α ε : ℝ}
    (hα : α ∈ Ioo 0 (Real.pi / 2)) (hε0 : 0 ≤ ε)
    (hε : ε ≤ a * Real.sin (2 * α) / 2) :
    a * Real.sin (2 * α) / 2 ≤ a * Real.sin (2 * α) + ε * Real.cos (2 * α) := by
  by_cases hαpi : α ≤ Real.pi / 4
  · have hcos : 0 ≤ Real.cos (2 * α) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, Real.pi_pos], by linarith⟩
    nlinarith [mul_nonneg hε0 hcos]
  · have hcos : -1 ≤ Real.cos (2 * α) := Real.neg_one_le_cos _
    nlinarith

private lemma norm_fresnelKernel (a ε y φ : ℝ) :
    ‖Complex.exp (-((ε : ℂ) * ((y : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ 2)) *
        Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ 2)‖ =
      Real.exp (-(a * Real.sin (2 * φ) + ε * Real.cos (2 * φ)) * y ^ 2) := by
  let z : ℂ := (y : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  have hz2 : z ^ 2 = ((y ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) := by
    dsimp [z]
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hexp :
      Complex.exp (-((ε : ℂ) * z ^ 2)) * Complex.exp (Complex.I * (a : ℂ) * z ^ 2) =
        Complex.exp ((Complex.I * (a : ℂ) - (ε : ℂ)) * z ^ 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hexp, Complex.norm_exp, hz2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  congr 1
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
    Complex.I_im, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.sub_im]
  ring

/-! ### Integrability on `(0, ∞)` -/

private lemma integrableOn_Ioi_of_sq_exp_bound {c A B : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    {g : ℝ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hbound : ∀ y ∈ Ioi (0 : ℝ), ‖g y‖ ≤ A * Real.exp (-c * y ^ 2 + B * y)) :
    IntegrableOn g (Ioi (0 : ℝ)) := by
  let M : ℝ := A * Real.exp (B ^ 2 / (2 * c))
  have hdom : IntegrableOn (fun y : ℝ ↦ M * Real.exp (-(c / 2) * y ^ 2)) (Ioi (0 : ℝ)) :=
    ((integrable_exp_neg_mul_sq (half_pos hc)).const_mul M).integrableOn
  refine hdom.mono' hg ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hquad : -c * y ^ 2 + B * y ≤ -(c / 2) * y ^ 2 + B ^ 2 / (2 * c) := by
    have hsq : 0 ≤ (c / 2) * (y - B / c) ^ 2 := mul_nonneg (half_pos hc).le (sq_nonneg _)
    have hne : c ≠ 0 := hc.ne'
    have hid : (c / 2) * (y - B / c) ^ 2 = (c / 2) * y ^ 2 - B * y + B ^ 2 / (2 * c) := by
      field_simp [hne]; ring
    linarith
  calc ‖g y‖ ≤ A * Real.exp (-c * y ^ 2 + B * y) := hbound y hy
    _ ≤ A * Real.exp (-(c / 2) * y ^ 2 + B ^ 2 / (2 * c)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) hA
    _ = M * Real.exp (-(c / 2) * y ^ 2) := by
        dsimp [M]; rw [Real.exp_add]; ring

/-- Integrability on `(0, ∞)` of the regularized Fresnel integrand along the positive real axis
for `ε > 0`. -/
theorem integrableOn_fresnel_real (a : ℝ) {ε A B : ℝ} (hε : 0 < ε) (hA : 0 ≤ A)
    {f : ℂ → ℂ} (hf : ContinuousOn f {z : ℂ | 0 < z.re})
    (hbound : ∀ z : ℂ, 0 < z.re → ‖f z‖ ≤ A * Real.exp (B * ‖z‖)) :
    IntegrableOn (fun y : ℝ ↦
      Complex.exp (-((ε : ℂ) * (y : ℂ) ^ 2)) *
        Complex.exp (Complex.I * (a : ℂ) * (y : ℂ) ^ 2) * f (y : ℂ)) (Ioi (0 : ℝ)) := by
  let g : ℝ → ℂ := fun y ↦
    Complex.exp (-((ε : ℂ) * (y : ℂ) ^ 2)) *
      Complex.exp (Complex.I * (a : ℂ) * (y : ℂ) ^ 2) * f (y : ℂ)
  have hmaps : MapsTo (fun y : ℝ ↦ (y : ℂ)) (Ioi (0 : ℝ)) {z : ℂ | 0 < z.re} := by
    intro y hy
    simpa using hy
  have hf_cont : ContinuousOn (fun y : ℝ ↦ f (y : ℂ)) (Ioi (0 : ℝ)) :=
    hf.comp Complex.continuous_ofReal.continuousOn hmaps
  have hg_cont : ContinuousOn g (Ioi (0 : ℝ)) := by
    refine ((Continuous.continuousOn ?_).mul (Continuous.continuousOn ?_)).mul hf_cont
    · exact Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.pow 2)).neg)
    · exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.pow 2))
  change IntegrableOn g (Ioi (0 : ℝ))
  refine integrableOn_Ioi_of_sq_exp_bound (B := B) hε hA
    (hg_cont.aestronglyMeasurable measurableSet_Ioi) ?_
  intro y hy
  have hy_pos : 0 < y := hy
  have hnorm_ker :
      ‖Complex.exp (-((ε : ℂ) * (y : ℂ) ^ 2)) *
          Complex.exp (Complex.I * (a : ℂ) * (y : ℂ) ^ 2)‖ =
        Real.exp (-ε * y ^ 2) := by
    simpa using norm_fresnelKernel a ε y 0
  have hfz : ‖f (y : ℂ)‖ ≤ A * Real.exp (B * y) := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hy_pos.le] using hbound (y : ℂ) hy_pos
  calc ‖g y‖
      = ‖Complex.exp (-((ε : ℂ) * (y : ℂ) ^ 2)) *
          Complex.exp (Complex.I * (a : ℂ) * (y : ℂ) ^ 2)‖ * ‖f (y : ℂ)‖ := norm_mul _ _
    _ ≤ Real.exp (-ε * y ^ 2) * (A * Real.exp (B * y)) := by
        rw [hnorm_ker]
        exact mul_le_mul_of_nonneg_left hfz (Real.exp_pos _).le
    _ = A * Real.exp (-ε * y ^ 2 + B * y) := by
        rw [Real.exp_add]; ring

/-- Integrability on `(0, ∞)` of the rotated Fresnel integrand along the ray `e^{iα}(0, ∞)`
whenever `0 < a * sin(2α) + ε * cos(2α)`. -/
theorem integrableOn_fresnel_rotated_of_pos {a α ε A B : ℝ}
    (hα : α ∈ Ioo 0 (Real.pi / 2)) (hc : 0 < a * Real.sin (2 * α) + ε * Real.cos (2 * α))
    (hA : 0 ≤ A) {f : ℂ → ℂ} (hf : ContinuousOn f {z : ℂ | 0 < z.re})
    (hbound : ∀ z : ℂ, 0 < z.re → ‖f z‖ ≤ A * Real.exp (B * ‖z‖)) :
    IntegrableOn (fun y : ℝ ↦
      Complex.exp (-((ε : ℂ) * ((y : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ 2)) *
        Complex.exp (Complex.I * (a : ℂ) *
          ((y : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ 2) *
        f ((y : ℂ) * Complex.exp (Complex.I * (α : ℂ)))) (Ioi (0 : ℝ)) := by
  let rot : ℂ := Complex.exp (Complex.I * (α : ℂ))
  let ray : ℝ → ℂ := fun y ↦ (y : ℂ) * rot
  have hcos_pos : 0 < Real.cos α := cos_pos_of_mem_Icc_Ioo hα ⟨hα.1.le, le_rfl⟩
  have hmaps : MapsTo ray (Ioi (0 : ℝ)) {z : ℂ | 0 < z.re} := by
    intro y hy
    have hre : (ray y).re = y * Real.cos α := by
      dsimp [ray, rot]
      rw [mul_comm Complex.I (α : ℂ), Complex.exp_mul_I]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    rw [Set.mem_ofPred_eq, hre]
    exact mul_pos hy hcos_pos
  have hf_cont : ContinuousOn (fun y : ℝ ↦ f (ray y)) (Ioi (0 : ℝ)) :=
    hf.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hmaps
  let g : ℝ → ℂ := fun y ↦
    Complex.exp (-((ε : ℂ) * (ray y) ^ 2)) *
      Complex.exp (Complex.I * (a : ℂ) * (ray y) ^ 2) * f (ray y)
  have hg_cont : ContinuousOn g (Ioi (0 : ℝ)) := by
    have hray_cont : Continuous ray := Complex.continuous_ofReal.mul continuous_const
    refine ((Continuous.continuousOn ?_).mul (Continuous.continuousOn ?_)).mul hf_cont
    · exact Complex.continuous_exp.comp ((continuous_const.mul (hray_cont.pow 2)).neg)
    · exact Complex.continuous_exp.comp (continuous_const.mul (hray_cont.pow 2))
  change IntegrableOn g (Ioi (0 : ℝ))
  refine integrableOn_Ioi_of_sq_exp_bound (B := B) hc hA
    (hg_cont.aestronglyMeasurable measurableSet_Ioi) ?_
  intro y hy
  have hy_pos : 0 < y := hy
  have hnorm_rot : ‖rot‖ = 1 := by
    dsimp [rot]
    rw [mul_comm Complex.I (α : ℂ)]
    exact Complex.norm_exp_ofReal_mul_I α
  have hnorm_ray : ‖ray y‖ = y := by
    dsimp [ray]
    rw [norm_mul, hnorm_rot, mul_one, Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
  have hfz : ‖f (ray y)‖ ≤ A * Real.exp (B * y) := by
    have hfz0 := hbound (ray y) (hmaps hy)
    rwa [hnorm_ray] at hfz0
  calc ‖g y‖
      = ‖Complex.exp (-((ε : ℂ) * (ray y) ^ 2)) *
          Complex.exp (Complex.I * (a : ℂ) * (ray y) ^ 2)‖ * ‖f (ray y)‖ := norm_mul _ _
    _ ≤ Real.exp (-(a * Real.sin (2 * α) + ε * Real.cos (2 * α)) * y ^ 2) *
          (A * Real.exp (B * y)) := by
        rw [norm_fresnelKernel a ε y α]
        exact mul_le_mul_of_nonneg_left hfz (Real.exp_pos _).le
    _ = A * Real.exp (-(a * Real.sin (2 * α) + ε * Real.cos (2 * α)) * y ^ 2 + B * y) := by
        rw [Real.exp_add]; ring

/-- Integrability on `(0, ∞)` of the rotated Fresnel integrand along `e^{iα}(0, ∞)` for
`0 ≤ ε ≤ a * sin(2α) / 2`. -/
theorem integrableOn_fresnel_rotated {a α ε A B : ℝ} (ha : 0 < a)
    (hα : α ∈ Ioo 0 (Real.pi / 2)) (hε0 : 0 ≤ ε)
    (hε : ε ≤ a * Real.sin (2 * α) / 2) (hA : 0 ≤ A)
    {f : ℂ → ℂ} (hf : ContinuousOn f {z : ℂ | 0 < z.re})
    (hbound : ∀ z : ℂ, 0 < z.re → ‖f z‖ ≤ A * Real.exp (B * ‖z‖)) :
    IntegrableOn (fun y : ℝ ↦
      Complex.exp (-((ε : ℂ) * ((y : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ 2)) *
        Complex.exp (Complex.I * (a : ℂ) *
          ((y : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ 2) *
        f ((y : ℂ) * Complex.exp (Complex.I * (α : ℂ)))) (Ioi (0 : ℝ)) := by
  have hc_pos : 0 < a * Real.sin (2 * α) / 2 := half_pos (mul_pos ha (sin_two_mul_pos hα))
  have hc : 0 < a * Real.sin (2 * α) + ε * Real.cos (2 * α) :=
    hc_pos.trans_le (fresnel_decay_const_at_alpha hα hε0 hε)
  exact integrableOn_fresnel_rotated_of_pos hα hc hA hf hbound

/-- Integrability on `(0, ∞)` of the unregularized (`ε = 0`) rotated Fresnel integrand along
`e^{iα}(0, ∞)`. -/
theorem fresnel_rotated_integrableOn {a α A B : ℝ} (ha : 0 < a)
    (hα : α ∈ Ioo 0 (Real.pi / 2)) (hA : 0 ≤ A)
    {f : ℂ → ℂ} (hf : ContinuousOn f {z : ℂ | 0 < z.re})
    (hbound : ∀ z : ℂ, 0 < z.re → ‖f z‖ ≤ A * Real.exp (B * ‖z‖)) :
    IntegrableOn (fun y : ℝ ↦
      Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ 2) *
        f ((y : ℂ) * Complex.exp (Complex.I * (α : ℂ)))) (Ioi (0 : ℝ)) := by
  have h0 : 0 ≤ a * Real.sin (2 * α) / 2 :=
    (half_pos (mul_pos ha (sin_two_mul_pos hα))).le
  simpa using integrableOn_fresnel_rotated ha hα le_rfl h0 hA hf hbound

/-! ### Contour Rotation and Improper Integral Limits -/

private lemma tendsto_setIntegral_Ioi_nhdsGT {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi (0 : ℝ))) :
    Tendsto (fun δ : ℝ ↦ ∫ y in Ioi δ, g y) (𝓝[>] (0 : ℝ)) (𝓝 (∫ y in Ioi (0 : ℝ), g y)) := by
  let F : ℝ → ℝ → ℂ := fun δ ↦ (Ioi δ).indicator g
  have h_eq : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∫ y in Ioi δ, g y) = ∫ y in Ioi (0 : ℝ), F δ y := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ0 : 0 < δ := hδ
    have hsub : Ioi δ ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hδ0.le
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right hsub]
  have hlim_F : Tendsto (fun δ : ℝ ↦ ∫ y in Ioi (0 : ℝ), F δ y)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ y in Ioi (0 : ℝ), g y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖g y‖) ?_ ?_ hg.norm ?_
    · exact Eventually.of_forall fun δ ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioi
    · refine Eventually.of_forall fun δ ↦ ae_of_all _ fun y ↦ ?_
      by_cases hy : y ∈ Ioi δ <;> simp [F, hy]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hmem : Iio y ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds hy)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hmem] with δ hδ
      exact (indicator_of_mem (show y ∈ Ioi δ from hδ) g).symm
  exact hlim_F.congr' (h_eq.mono fun _ h ↦ h.symm)

private lemma tendsto_mul_exp_neg_sq_add_mul_atTop {c A B : ℝ} (hc : 0 < c) :
    Tendsto (fun R : ℝ ↦ R * A * Real.exp (-c * R ^ 2 + B * R)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ ↦ (2 * |A| * Real.exp (B ^ 2 / (2 * c)) / c) * R⁻¹)
      atTop (𝓝 ((2 * |A| * Real.exp (B ^ 2 / (2 * c)) / c) * 0)) :=
    tendsto_inv_atTop_zero.const_mul _
  rw [mul_zero] at h1
  have hnorm : Tendsto (fun R : ℝ ↦ ‖R * A * Real.exp (-c * R ^ 2 + B * R)‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun R ↦ norm_nonneg _) ?_ h1
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hquad : -c * R ^ 2 + B * R ≤ -(c / 2) * R ^ 2 + B ^ 2 / (2 * c) := by
      have hsq : 0 ≤ (c / 2) * (R - B / c) ^ 2 := mul_nonneg (half_pos hc).le (sq_nonneg _)
      have hid : (c / 2) * (R - B / c) ^ 2 = (c / 2) * R ^ 2 - B * R + B ^ 2 / (2 * c) := by
        field_simp [hc.ne']; ring
      linarith
    have hexp_le : Real.exp (-(c / 2) * R ^ 2) ≤ 2 / (c * R ^ 2) := by
      have hle : (c / 2) * R ^ 2 ≤ Real.exp ((c / 2) * R ^ 2) := by
        linarith [Real.add_one_le_exp ((c / 2) * R ^ 2)]
      have hpos : 0 < (c / 2) * R ^ 2 := mul_pos (half_pos hc) (sq_pos_of_pos hR)
      rw [show -(c / 2) * R ^ 2 = -((c / 2) * R ^ 2) by ring, Real.exp_neg]
      calc (Real.exp ((c / 2) * R ^ 2))⁻¹
          ≤ ((c / 2) * R ^ 2)⁻¹ := (inv_le_inv₀ (Real.exp_pos _) hpos).mpr hle
        _ = 2 / (c * R ^ 2) := by field_simp [hc.ne', hR.ne']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hR, abs_of_pos (Real.exp_pos _)]
    calc R * |A| * Real.exp (-c * R ^ 2 + B * R)
        ≤ R * |A| * Real.exp (-(c / 2) * R ^ 2 + B ^ 2 / (2 * c)) := by
          gcongr
      _ = R * |A| * Real.exp (B ^ 2 / (2 * c)) * Real.exp (-(c / 2) * R ^ 2) := by
          rw [Real.exp_add]; ring
      _ ≤ R * |A| * Real.exp (B ^ 2 / (2 * c)) * (2 / (c * R ^ 2)) := by
          gcongr
      _ = (2 * |A| * Real.exp (B ^ 2 / (2 * c)) / c) * R⁻¹ := by
          field_simp [hc.ne', hR.ne']
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Contour rotation identity (`fresnel_integral_shift_eq`): for `a > 0`, `α ∈ (0, π/2)`,
`0 < ε ≤ a * sin(2α) / 2`, and `f` holomorphic on `{z | 0 < z.re}` with `‖f z‖ ≤ A * exp(B * ‖z‖)`,
the regularized integral along `(0, ∞)` equals `e^{iα}` times the regularized integral along
`e^{iα}(0, ∞)`. -/
theorem fresnel_integral_shift_eq {a α ε A B : ℝ} (ha : 0 < a)
    (hα : α ∈ Ioo 0 (Real.pi / 2)) (hε0 : 0 < ε)
    (hε : ε ≤ a * Real.sin (2 * α) / 2) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (hbound : ∀ z : ℂ, 0 < z.re → ‖f z‖ ≤ A * Real.exp (B * ‖z‖)) :
    (∫ y in Ioi (0 : ℝ),
      Complex.exp (-((ε : ℂ) * (y : ℂ) ^ 2)) *
        Complex.exp (Complex.I * (a : ℂ) * (y : ℂ) ^ 2) * f (y : ℂ)) =
      Complex.exp (Complex.I * (α : ℂ)) *
        ∫ y in Ioi (0 : ℝ),
          Complex.exp (-((ε : ℂ) * ((y : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ 2)) *
            Complex.exp (Complex.I * (a : ℂ) *
              ((y : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ 2) *
            f ((y : ℂ) * Complex.exp (Complex.I * (α : ℂ))) := by
  let F_real : ℝ → ℂ := fun y ↦
    Complex.exp (-((ε : ℂ) * (y : ℂ) ^ 2)) *
      Complex.exp (Complex.I * (a : ℂ) * (y : ℂ) ^ 2) * f (y : ℂ)
  let rot : ℂ := Complex.exp (Complex.I * (α : ℂ))
  let F_rot : ℝ → ℂ := fun y ↦
    Complex.exp (-((ε : ℂ) * ((y : ℂ) * rot) ^ 2)) *
      Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * rot) ^ 2) * f ((y : ℂ) * rot)
  let g : ℂ → ℂ := fun z ↦
    Complex.exp (-((ε : ℂ) * z ^ 2)) * Complex.exp (Complex.I * (a : ℂ) * z ^ 2) * f z
  let h : ℂ → ℂ := fun w ↦ Complex.exp w * g (Complex.exp w)
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.re} := by
    have hd1 : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (-((ε : ℂ) * z ^ 2))) :=
      ((differentiable_id.pow 2).const_mul (ε : ℂ)).neg.cexp
    have hd2 : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (Complex.I * (a : ℂ) * z ^ 2)) :=
      ((differentiable_id.pow 2).const_mul (Complex.I * (a : ℂ))).cexp
    exact (hd1.differentiableOn.mul hd2.differentiableOn).mul hf
  have hF_real_int : IntegrableOn F_real (Ioi (0 : ℝ)) :=
    integrableOn_fresnel_real a hε0 hA hf.continuousOn hbound
  have hF_rot_int : IntegrableOn F_rot (Ioi (0 : ℝ)) :=
    integrableOn_fresnel_rotated ha hα hε0.le hε hA hf.continuousOn hbound
  let V : ℝ → ℂ := fun r ↦ Complex.I • ∫ φ in (0 : ℝ)..α, h ((Real.log r : ℂ) + (φ : ℂ) * Complex.I)
  have h_rect : ∀ {δ R : ℝ}, 0 < δ → δ ≤ R →
      (∫ y in δ..R, F_real y) - rot * (∫ y in δ..R, F_rot y) + V R - V δ = 0 := by
    intro δ R hδ hδR
    have hR : 0 < R := hδ.trans_le hδR
    let z₀ : ℂ := (Real.log δ : ℂ)
    let w₀ : ℂ := (Real.log R : ℂ) + (α : ℂ) * Complex.I
    have hz₀_re : z₀.re = Real.log δ := by simp [z₀]
    have hz₀_im : z₀.im = 0 := by simp [z₀]
    have hw₀_re : w₀.re = Real.log R := by simp [w₀]
    have hw₀_im : w₀.im = α := by simp [w₀]
    have hrect_maps : MapsTo Complex.exp ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]])
        {z : ℂ | 0 < z.re} := by
      intro w hw
      have him : w.im ∈ Icc 0 α := by
        simpa [hz₀_im, hw₀_im, uIcc_of_le hα.1.le] using hw.2
      have hcos : 0 < Real.cos w.im := cos_pos_of_mem_Icc_Ioo hα him
      simpa [Set.mem_ofPred_eq, Complex.exp_re] using mul_pos (Real.exp_pos w.re) hcos
    have hh_diff : DifferentiableOn ℂ h ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]) :=
      Complex.differentiable_exp.differentiableOn.mul
        (hg_diff.comp Complex.differentiable_exp.differentiableOn hrect_maps)
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h z₀ w₀ hh_diff
    have hbot : (∫ u : ℝ in z₀.re..w₀.re, h ((u : ℂ) + (z₀.im : ℂ) * Complex.I)) =
        ∫ y in δ..R, F_real y := by
      have hfun : (fun u : ℝ ↦ h ((u : ℂ) + (z₀.im : ℂ) * Complex.I)) =
          fun u : ℝ ↦ Real.exp u • (F_real ∘ Real.exp) u := by
        ext u
        rw [hz₀_im, Complex.ofReal_zero, zero_mul, add_zero]
        dsimp [h, Function.comp_apply, F_real, g]
        rw [← Complex.ofReal_exp]
      have hcont_F : ContinuousOn F_real (Real.exp '' [[Real.log δ, Real.log R]]) := by
        have hmaps_exp : MapsTo (fun y : ℝ ↦ (y : ℂ)) (Real.exp '' [[Real.log δ, Real.log R]])
            {z : ℂ | 0 < z.re} := by
          rintro _ ⟨u, _, rfl⟩
          rw [Set.mem_ofPred_eq, Complex.ofReal_re]
          exact Real.exp_pos u
        exact (hg_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn hmaps_exp)
      rw [hz₀_re, hw₀_re, hfun,
        intervalIntegral.integral_deriv_smul_comp' (fun x _ ↦ Real.hasDerivAt_exp x)
          Real.continuous_exp.continuousOn hcont_F,
        Real.exp_log hδ, Real.exp_log hR]
    have htop : (∫ u : ℝ in z₀.re..w₀.re, h ((u : ℂ) + (w₀.im : ℂ) * Complex.I)) =
        rot * ∫ y in δ..R, F_rot y := by
      have hfun : (fun u : ℝ ↦ h ((u : ℂ) + (w₀.im : ℂ) * Complex.I)) =
          fun u : ℝ ↦ rot * (Real.exp u • (F_rot ∘ Real.exp) u) := by
        ext u
        have hexp_split : Complex.exp ((u : ℂ) + (w₀.im : ℂ) * Complex.I) =
            (Real.exp u : ℂ) * rot := by
          rw [Complex.exp_add, Complex.ofReal_exp, hw₀_im, mul_comm (α : ℂ) Complex.I]
        simp only [h, hexp_split, Function.comp_apply, F_rot, g, Complex.real_smul]
        ring
      have hcont_F : ContinuousOn F_rot (Real.exp '' [[Real.log δ, Real.log R]]) := by
        have hcos_pos : 0 < Real.cos α := cos_pos_of_mem_Icc_Ioo hα ⟨hα.1.le, le_rfl⟩
        have hmaps_exp : MapsTo (fun y : ℝ ↦ (y : ℂ) * rot)
            (Real.exp '' [[Real.log δ, Real.log R]]) {z : ℂ | 0 < z.re} := by
          rintro _ ⟨u, _, rfl⟩
          have hre : (((Real.exp u : ℝ) : ℂ) * rot).re = Real.exp u * Real.cos α := by
            rw [Complex.re_ofReal_mul]
            dsimp [rot]
            rw [mul_comm Complex.I (α : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
              ← Complex.ofReal_sin, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
            ring
          rw [Set.mem_ofPred_eq, hre]
          exact mul_pos (Real.exp_pos u) hcos_pos
        exact hg_diff.continuousOn.comp
          (Complex.continuous_ofReal.mul continuous_const).continuousOn hmaps_exp
      rw [hz₀_re, hw₀_re, hfun, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_deriv_smul_comp' (fun x _ ↦ Real.hasDerivAt_exp x)
          Real.continuous_exp.continuousOn hcont_F,
        Real.exp_log hδ, Real.exp_log hR]
    have h_cauchy_eq :
        (∫ y in δ..R, F_real y) - rot * (∫ y in δ..R, F_rot y) + V R - V δ = 0 := by
      dsimp [V]
      rw [← hbot, ← htop, ← hz₀_re, ← hw₀_re, ← hz₀_im, ← hw₀_im]
      exact hcauchy
    exact h_cauchy_eq
  have hV_right : Tendsto V atTop (𝓝 0) := by
    let c : ℝ := min ε (a * Real.sin (2 * α) / 2)
    have hc_pos : 0 < c := lt_min hε0 (half_pos (mul_pos ha (sin_two_mul_pos hα)))
    have hnorm_le : ∀ᶠ R in atTop,
        ‖V R‖ ≤ α * (R * A * Real.exp (-c * R ^ 2 + B * R)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hR_pos : 0 < R := hR
      have hbound_φ : ∀ φ ∈ Ι (0 : ℝ) α,
          ‖h ((Real.log R : ℂ) + (φ : ℂ) * Complex.I)‖ ≤
            R * A * Real.exp (-c * R ^ 2 + B * R) := by
        intro φ hφ_uIoc
        have hφ : φ ∈ Icc 0 α := by
          rw [uIoc_of_le hα.1.le] at hφ_uIoc
          exact ⟨hφ_uIoc.1.le, hφ_uIoc.2⟩
        let z : ℂ := Complex.exp ((Real.log R : ℂ) + (φ : ℂ) * Complex.I)
        have hz_eq : z = (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
          dsimp [z]
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR_pos,
            mul_comm (φ : ℂ) Complex.I]
        have hz_norm : ‖z‖ = R := by
          rw [hz_eq, norm_mul, mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I,
            mul_one, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
        have hz_re : 0 < z.re := by
          have hcos := cos_pos_of_mem_Icc_Ioo hα hφ
          have hre : z.re = R * Real.cos φ := by
            rw [hz_eq, mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I]
            simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
          rw [hre]
          exact mul_pos hR_pos hcos
        have hdecay : c ≤ a * Real.sin (2 * φ) + ε * Real.cos (2 * φ) :=
          fresnel_decay_const_le ha hα hε0.le hε hφ
        have hker :
            ‖Complex.exp (-((ε : ℂ) * z ^ 2)) * Complex.exp (Complex.I * (a : ℂ) * z ^ 2)‖ ≤
              Real.exp (-c * R ^ 2) := by
          rw [hz_eq, norm_fresnelKernel a ε R φ]
          exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg R])
        have hfz : ‖f z‖ ≤ A * Real.exp (B * R) := by
          simpa [hz_norm] using hbound z hz_re
        calc ‖h ((Real.log R : ℂ) + (φ : ℂ) * Complex.I)‖
            = ‖z‖ * (‖Complex.exp (-((ε : ℂ) * z ^ 2)) *
                Complex.exp (Complex.I * (a : ℂ) * z ^ 2)‖ * ‖f z‖) := by
                dsimp [h, g, z]
                rw [norm_mul, norm_mul]
          _ ≤ R * (Real.exp (-c * R ^ 2) * (A * Real.exp (B * R))) := by
                rw [hz_norm]
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul hker hfz (norm_nonneg _) (Real.exp_pos _).le) hR_pos.le
          _ = R * A * Real.exp (-c * R ^ 2 + B * R) := by
                rw [Real.exp_add]; ring
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound_φ
      rw [sub_zero, abs_of_nonneg hα.1.le] at hint_le
      calc ‖V R‖
          = ‖∫ φ in (0 : ℝ)..α, h ((Real.log R : ℂ) + (φ : ℂ) * Complex.I)‖ := by
              dsimp [V]
              rw [norm_mul, Complex.norm_I, one_mul]
        _ ≤ R * A * Real.exp (-c * R ^ 2 + B * R) * α := hint_le
        _ = α * (R * A * Real.exp (-c * R ^ 2 + B * R)) := mul_comm _ _
    have hlim_bd : Tendsto (fun R : ℝ ↦ α * (R * A * Real.exp (-c * R ^ 2 + B * R)))
        atTop (𝓝 (α * 0)) :=
      (tendsto_mul_exp_neg_sq_add_mul_atTop hc_pos).const_mul α
    rw [mul_zero] at hlim_bd
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_le hlim_bd)
  have h_Ioi : ∀ δ : ℝ, 0 < δ →
      (∫ y in Ioi δ, F_real y) - rot * (∫ y in Ioi δ, F_rot y) - V δ = 0 := by
    intro δ hδ
    have hlim_real :
        Tendsto (fun R ↦ ∫ y in δ..R, F_real y) atTop (𝓝 (∫ y in Ioi δ, F_real y)) :=
      intervalIntegral_tendsto_integral_Ioi δ
        (hF_real_int.mono_set (Ioi_subset_Ioi hδ.le)) tendsto_id
    have hlim_rot :
        Tendsto (fun R ↦ ∫ y in δ..R, F_rot y) atTop (𝓝 (∫ y in Ioi δ, F_rot y)) :=
      intervalIntegral_tendsto_integral_Ioi δ
        (hF_rot_int.mono_set (Ioi_subset_Ioi hδ.le)) tendsto_id
    have hlim_comb :
        Tendsto (fun R ↦ (∫ y in δ..R, F_real y) - rot * (∫ y in δ..R, F_rot y) + V R - V δ)
          atTop (𝓝 ((∫ y in Ioi δ, F_real y) - rot * (∫ y in Ioi δ, F_rot y) + 0 - V δ)) :=
      (((hlim_real.sub (hlim_rot.const_mul rot)).add hV_right).sub tendsto_const_nhds)
    have hlim_zero :
        Tendsto (fun R ↦ (∫ y in δ..R, F_real y) - rot * (∫ y in δ..R, F_rot y) + V R - V δ)
          atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop δ] with R hδR
        exact (h_rect hδ hδR).symm)
    simpa only [add_zero] using tendsto_nhds_unique hlim_comb hlim_zero
  have hV_left : Tendsto V (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hnorm_le : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖V δ‖ ≤ α * (δ * A * Real.exp (ε * δ ^ 2 + B)) := by
      have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
        rw [← Ioi_inter_Iio]
        exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))
      filter_upwards [hIoo] with δ hδ
      have hδ_pos : 0 < δ := hδ.1
      have hδ_le : δ ≤ 1 := hδ.2.le
      have hbound_φ : ∀ φ ∈ Ι (0 : ℝ) α,
          ‖h ((Real.log δ : ℂ) + (φ : ℂ) * Complex.I)‖ ≤
            δ * A * Real.exp (ε * δ ^ 2 + B) := by
        intro φ hφ_uIoc
        have hφ : φ ∈ Icc 0 α := by
          rw [uIoc_of_le hα.1.le] at hφ_uIoc
          exact ⟨hφ_uIoc.1.le, hφ_uIoc.2⟩
        let z : ℂ := Complex.exp ((Real.log δ : ℂ) + (φ : ℂ) * Complex.I)
        have hz_eq : z = (δ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
          dsimp [z]
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hδ_pos,
            mul_comm (φ : ℂ) Complex.I]
        have hz_norm : ‖z‖ = δ := by
          rw [hz_eq, norm_mul, mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I,
            mul_one, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
        have hz_re : 0 < z.re := by
          have hcos := cos_pos_of_mem_Icc_Ioo hα hφ
          have hre : z.re = δ * Real.cos φ := by
            rw [hz_eq, mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I]
            simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
          rw [hre]
          exact mul_pos hδ_pos hcos
        have hsin_nonneg : 0 ≤ Real.sin (2 * φ) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1])
            (by linarith [hφ.2, hα.2])
        have hcos_ge : -1 ≤ Real.cos (2 * φ) := Real.neg_one_le_cos _
        have hexp_le : -(a * Real.sin (2 * φ) + ε * Real.cos (2 * φ)) * δ ^ 2 ≤ ε * δ ^ 2 := by
          have ha_term : 0 ≤ a * Real.sin (2 * φ) := mul_nonneg ha.le hsin_nonneg
          nlinarith [sq_nonneg δ, mul_le_mul_of_nonneg_left hcos_ge hε0.le]
        have hker :
            ‖Complex.exp (-((ε : ℂ) * z ^ 2)) * Complex.exp (Complex.I * (a : ℂ) * z ^ 2)‖ ≤
              Real.exp (ε * δ ^ 2) := by
          rw [hz_eq, norm_fresnelKernel a ε δ φ]
          exact Real.exp_le_exp.mpr hexp_le
        have hfz : ‖f z‖ ≤ A * Real.exp B := by
          have h1 := hbound z hz_re
          rw [hz_norm] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [hB])) hA)
        calc ‖h ((Real.log δ : ℂ) + (φ : ℂ) * Complex.I)‖
            = ‖z‖ * (‖Complex.exp (-((ε : ℂ) * z ^ 2)) *
                Complex.exp (Complex.I * (a : ℂ) * z ^ 2)‖ * ‖f z‖) := by
                dsimp [h, g, z]
                rw [norm_mul, norm_mul]
          _ ≤ δ * (Real.exp (ε * δ ^ 2) * (A * Real.exp B)) := by
                rw [hz_norm]
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul hker hfz (norm_nonneg _) (Real.exp_pos _).le) hδ_pos.le
          _ = δ * A * Real.exp (ε * δ ^ 2 + B) := by
                rw [Real.exp_add]; ring
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound_φ
      rw [sub_zero, abs_of_nonneg hα.1.le] at hint_le
      calc ‖V δ‖
          = ‖∫ φ in (0 : ℝ)..α, h ((Real.log δ : ℂ) + (φ : ℂ) * Complex.I)‖ := by
              dsimp [V]
              rw [norm_mul, Complex.norm_I, one_mul]
        _ ≤ δ * A * Real.exp (ε * δ ^ 2 + B) * α := hint_le
        _ = α * (δ * A * Real.exp (ε * δ ^ 2 + B)) := mul_comm _ _
    have hcont : Continuous (fun δ : ℝ ↦ α * (δ * A * Real.exp (ε * δ ^ 2 + B))) := by
      fun_prop
    have hlim_bd : Tendsto (fun δ : ℝ ↦ α * (δ * A * Real.exp (ε * δ ^ 2 + B)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have ht : Tendsto (fun δ : ℝ ↦ α * (δ * A * Real.exp (ε * δ ^ 2 + B)))
          (𝓝[>] (0 : ℝ)) (𝓝 (α * (0 * A * Real.exp (ε * 0 ^ 2 + B)))) :=
        (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using ht
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_le hlim_bd)
  have hlim_final :
      Tendsto (fun δ : ℝ ↦ (∫ y in Ioi δ, F_real y) - rot * (∫ y in Ioi δ, F_rot y) - V δ)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((∫ y in Ioi (0 : ℝ), F_real y) - rot * (∫ y in Ioi (0 : ℝ), F_rot y) - 0)) :=
    (((tendsto_setIntegral_Ioi_nhdsGT hF_real_int).sub
      ((tendsto_setIntegral_Ioi_nhdsGT hF_rot_int).const_mul rot)).sub hV_left)
  have hlim_zero :
      Tendsto (fun δ : ℝ ↦ (∫ y in Ioi δ, F_real y) - rot * (∫ y in Ioi δ, F_rot y) - V δ)
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact (h_Ioi δ hδ).symm)
  have hdiff_zero :
      (∫ y in Ioi (0 : ℝ), F_real y) - rot * (∫ y in Ioi (0 : ℝ), F_rot y) = 0 := by
    simpa only [sub_zero] using tendsto_nhds_unique hlim_final hlim_zero
  exact sub_eq_zero.mp hdiff_zero

/-- **Fresnel integral lemma** (`lem_Fresnel_integral`): for `a > 0`,
`α ∈ (0, π/2)`, and `f` holomorphic on `{z | 0 < z.re}` satisfying `‖f z‖ ≤ A * exp(B * ‖z‖)`,
$$\lim_{\varepsilon \to 0^+} \int_0^\infty e^{-\varepsilon y^2} e^{i a y^2} f(y)\,dy
  = e^{i\alpha} \int_0^\infty e^{i a (y e^{i\alpha})^2} f(y e^{i\alpha})\,dy.$$ -/
theorem tendsto_fresnel_integral {a α A B : ℝ} (ha : 0 < a)
    (hα : α ∈ Ioo 0 (Real.pi / 2)) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (hbound : ∀ z : ℂ, 0 < z.re → ‖f z‖ ≤ A * Real.exp (B * ‖z‖)) :
    Tendsto (fun ε : ℝ ↦
      ∫ y in Ioi (0 : ℝ),
        Complex.exp (-((ε : ℂ) * (y : ℂ) ^ 2)) *
          Complex.exp (Complex.I * (a : ℂ) * (y : ℂ) ^ 2) * f (y : ℂ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.exp (Complex.I * (α : ℂ)) *
        ∫ y in Ioi (0 : ℝ),
          Complex.exp (Complex.I * (a : ℂ) *
            ((y : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ 2) *
            f ((y : ℂ) * Complex.exp (Complex.I * (α : ℂ))))) := by
  let rot : ℂ := Complex.exp (Complex.I * (α : ℂ))
  let F : ℝ → ℝ → ℂ := fun ε y ↦
    Complex.exp (-((ε : ℂ) * ((y : ℂ) * rot) ^ 2)) *
      Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * rot) ^ 2) * f ((y : ℂ) * rot)
  let F₀ : ℝ → ℂ := fun y ↦
    Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * rot) ^ 2) * f ((y : ℂ) * rot)
  let c₀ : ℝ := a * Real.sin (2 * α) / 2
  have hc₀_pos : 0 < c₀ := half_pos (mul_pos ha (sin_two_mul_pos hα))
  have hIoo : Ioo (0 : ℝ) c₀ ∈ 𝓝[>] (0 : ℝ) := by
    rw [← Ioi_inter_Iio]
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hc₀_pos))
  have hshift_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      (∫ y in Ioi (0 : ℝ),
        Complex.exp (-((ε : ℂ) * (y : ℂ) ^ 2)) *
          Complex.exp (Complex.I * (a : ℂ) * (y : ℂ) ^ 2) * f (y : ℂ)) =
        rot * ∫ y in Ioi (0 : ℝ), F ε y := by
    filter_upwards [hIoo] with ε hε
    exact fresnel_integral_shift_eq ha hα hε.1 hε.2.le hA hB hf hbound
  have hcos_pos : 0 < Real.cos α := cos_pos_of_mem_Icc_Ioo hα ⟨hα.1.le, le_rfl⟩
  have hnorm_rot : ‖rot‖ = 1 := by
    dsimp [rot]
    rw [mul_comm Complex.I (α : ℂ)]
    exact Complex.norm_exp_ofReal_mul_I α
  let bound : ℝ → ℝ := fun y ↦ A * Real.exp (-c₀ * y ^ 2 + B * y)
  have hbound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) := by
    let M : ℝ := A * Real.exp (B ^ 2 / (2 * c₀))
    have hdom : IntegrableOn (fun y : ℝ ↦ M * Real.exp (-(c₀ / 2) * y ^ 2)) (Ioi (0 : ℝ)) :=
      ((integrable_exp_neg_mul_sq (half_pos hc₀_pos)).const_mul M).integrableOn
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    have hquad : -c₀ * y ^ 2 + B * y ≤ -(c₀ / 2) * y ^ 2 + B ^ 2 / (2 * c₀) := by
      have hsq : 0 ≤ (c₀ / 2) * (y - B / c₀) ^ 2 := mul_nonneg (half_pos hc₀_pos).le (sq_nonneg _)
      have hid : (c₀ / 2) * (y - B / c₀) ^ 2 = (c₀ / 2) * y ^ 2 - B * y + B ^ 2 / (2 * c₀) := by
        field_simp [hc₀_pos.ne']; ring
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg hA (Real.exp_pos _).le)]
    calc A * Real.exp (-c₀ * y ^ 2 + B * y)
        ≤ A * Real.exp (-(c₀ / 2) * y ^ 2 + B ^ 2 / (2 * c₀)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) hA
      _ = M * Real.exp (-(c₀ / 2) * y ^ 2) := by
          dsimp [M]; rw [Real.exp_add]; ring
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F ε) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [hIoo] with ε hε
    exact (integrableOn_fresnel_rotated ha hα hε.1.le hε.2.le hA
      hf.continuousOn hbound).aestronglyMeasurable
  have hF_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), ‖F ε y‖ ≤ bound y := by
    filter_upwards [hIoo] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy_pos : 0 < y := hy
    have hre : ((y : ℂ) * rot).re = y * Real.cos α := by
      dsimp [rot]
      rw [mul_comm Complex.I (α : ℂ), Complex.exp_mul_I]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have hmem : 0 < ((y : ℂ) * rot).re := by rw [hre]; exact mul_pos hy_pos hcos_pos
    have hnorm_yrot : ‖(y : ℂ) * rot‖ = y := by
      rw [norm_mul, hnorm_rot, mul_one, Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
    have hfz : ‖f ((y : ℂ) * rot)‖ ≤ A * Real.exp (B * y) := by
      have hfz0 := hbound ((y : ℂ) * rot) hmem
      rwa [hnorm_yrot] at hfz0
    have hdecay : c₀ ≤ a * Real.sin (2 * α) + ε * Real.cos (2 * α) :=
      fresnel_decay_const_at_alpha hα hε.1.le hε.2.le
    calc ‖F ε y‖
        = ‖Complex.exp (-((ε : ℂ) * ((y : ℂ) * rot) ^ 2)) *
            Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * rot) ^ 2)‖ *
          ‖f ((y : ℂ) * rot)‖ := norm_mul _ _
      _ ≤ Real.exp (-c₀ * y ^ 2) * (A * Real.exp (B * y)) := by
          rw [norm_fresnelKernel a ε y α]
          refine mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y]))
            hfz (norm_nonneg _) (Real.exp_pos _).le
      _ = bound y := by
          dsimp [bound]; rw [Real.exp_add]; ring
  have hF_lim : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun ε : ℝ ↦ F ε y) (𝓝[>] (0 : ℝ)) (𝓝 (F₀ y)) := by
    refine ae_of_all _ fun y ↦ ?_
    have hcont : Continuous (fun ε : ℝ ↦ F ε y) := by
      dsimp [F]
      fun_prop
    have ht : Tendsto (fun ε : ℝ ↦ F ε y) (𝓝[>] (0 : ℝ)) (𝓝 (F 0 y)) :=
      (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa [F, F₀] using ht
  have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ y in Ioi (0 : ℝ), F ε y)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ y in Ioi (0 : ℝ), F₀ y)) :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hbound_int hF_lim
  exact (hlim_int.const_mul rot).congr' (hshift_ev.mono fun _ h ↦ h.symm)

end Papers.arxiv_2305_19715
