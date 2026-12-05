module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Grønborg, "Chimeras in the
   two-community Kuramoto model with an external drive", arXiv:2309.12848 (v1),
   https://arxiv.org/abs/2309.12848v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12848.KuramotoVlasov
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Cauchy

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Lorentzian Frequency Integral and Two-Community Complex ODE

This module formalizes the continuum order-parameter evaluation on the
Ott-Antonsen ansatz for a Lorentzian (Cauchy) frequency density and derives the finite-dimensional
two-community complex Ott-Antonsen ODE, together with trajectory invariance of
the unit circle and unit disk and the erratum counterexample for `\label{1f}`.

## Main declarations

- `Papers.arxiv_2309_12848.ottAntonsen_theta_integral`: inner phase integral
  $\int_0^{2\pi} f_{\mathrm{OA}}(g, \alpha, \theta) e^{i\theta}\,d\theta = g\bar\alpha$
  via Cauchy's integral formula on the unit circle.
- `Papers.arxiv_2309_12848.cauchyPDFReal_integral_eval`: exact Cayley-Cauchy evaluation
  $\int_{-\infty}^\infty F(\omega) g_{\omega_0, \Delta}(\omega)\,d\omega = F(\omega_0 - i\Delta)$
  for any function $F$ holomorphic and bounded on $\{z \mid z.\mathrm{im} \le 0\}$.
- `Papers.arxiv_2309_12848.ottAntonsen_orderParam_lorentzian`: combined double-integral
  order-parameter theorem.
- `Papers.arxiv_2309_12848.twoCommunityComplexODE`: exact right-hand side of the coupled
  two-community complex order-parameter ODE.
- `Papers.arxiv_2309_12848.ottAntonsen_lorentzian_reduces_to_complexODE`: exact derivation of
  `twoCommunityComplexODE` from the Ott-Antonsen Riccati ODE.
- `Papers.arxiv_2309_12848.twoCommunityComplexODE_unitCircle_invariant`,
  `Papers.arxiv_2309_12848.twoCommunityComplexODE_unitDisk_invariant`: trajectory invariance of
  $\|r_\sigma\| = 1$ and $\|r_\sigma\| < 1$.
- `Papers.arxiv_2309_12848.twoCommunityComplexODE_erratum_counterexample`: counterexample for
  item 3 of `README.md#formalization-notes`.

## Source correspondence

- `oa.tex`: `\label{r}` (lines 18–20, 67–71), `\label{1f}`
  (lines 73–78).

## Formalization Notes

3. In `oa.tex` (`\label{1f}`, lines 74–77), complex conjugation and sign of the linear dispersion
   term $-\Delta_\sigma + i(\omega_{\sigma 0} - \Omega)$ and coupling terms are misprinted when
   conjugating `\label{1e}` at $\omega_{\sigma 0} - i\Delta_\sigma$; `twoCommunityComplexODE`
   formalizes the exact conjugate ODE, proved in `ottAntonsen_lorentzian_reduces_to_complexODE`,
   and `twoCommunityComplexODE_erratum_counterexample` verifies the discrepancy at $r = 0$,
   $\Delta = 1$, $\Lambda = 0$.
-/

public section

open Complex MeasureTheory ProbabilityTheory Set Filter
open scoped Real Topology Interval NNReal

namespace Papers.arxiv_2309_12848

/-! ### 1. Inner Phase Integral & Cayley-Cauchy Lorentzian Frequency Integral -/

/-- Inner $\theta$-integral of the continuum order parameter:
$\int_0^{2\pi} f_{\mathrm{OA}}(g, \alpha, \theta) e^{i\theta}\,d\theta = g \cdot \bar\alpha$
for $\|\alpha\| < 1$. -/
theorem ottAntonsen_theta_integral (g : ℝ) {α : ℂ} (hα : ‖α‖ < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (ottAntonsenDensity g α θ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
    (g : ℂ) * starRingEnd ℂ α := by
  have h1 : ∀ θ : ℝ, (ottAntonsenDensity g α θ : ℂ) =
      ((g / (2 * Real.pi) : ℝ) : ℂ) *
        (1 + α * Complex.exp (Complex.I * (θ : ℂ)) /
            (1 - α * Complex.exp (Complex.I * (θ : ℂ))) +
          starRingEnd ℂ α * Complex.exp (-Complex.I * (θ : ℂ)) /
            (1 - starRingEnd ℂ α * Complex.exp (-Complex.I * (θ : ℂ)))) := by
    intro θ
    rw [ottAntonsenDensity_eq_re]
    have hconj : starRingEnd ℂ (α * Complex.exp (Complex.I * (θ : ℂ)) /
        (1 - α * Complex.exp (Complex.I * (θ : ℂ)))) =
        starRingEnd ℂ α * Complex.exp (-Complex.I * (θ : ℂ)) /
          (1 - starRingEnd ℂ α * Complex.exp (-Complex.I * (θ : ℂ))) := by
      simp only [map_div₀, map_sub, map_one, map_mul, ← Complex.exp_conj]
      congr 3 <;> simp [neg_mul]
    have him : (ottAntonsenDensityComplex g α θ).im = 0 := by
      rw [ottAntonsenDensityComplex_def]
      have hre_c : (1 + α * Complex.exp (Complex.I * (θ : ℂ)) /
          (1 - α * Complex.exp (Complex.I * (θ : ℂ))) +
          starRingEnd ℂ α * Complex.exp (-Complex.I * (θ : ℂ)) /
          (1 - starRingEnd ℂ α * Complex.exp (-Complex.I * (θ : ℂ)))) =
          ((1 + 2 * (α * Complex.exp (Complex.I * (θ : ℂ)) /
            (1 - α * Complex.exp (Complex.I * (θ : ℂ)))).re : ℝ) : ℂ) := by
        rw [← hconj, add_assoc, Complex.add_conj]
        push_cast
        ring
      rw [hre_c, ← Complex.ofReal_mul, Complex.ofReal_im]
    have hre_eq : ((ottAntonsenDensityComplex g α θ).re : ℂ) =
        ottAntonsenDensityComplex g α θ := Complex.conj_eq_iff_re.mp (by
      rw [Complex.conj_eq_iff_im]
      exact him)
    rw [hre_eq, ottAntonsenDensityComplex_def]
  have h_holo : ∮ z in C(0, 1),
      ((g / (2 * Real.pi) : ℝ) : ℂ) * (1 + α * z / (1 - α * z)) = 0 := by
    have hdiff : DifferentiableOn ℂ
        (fun z : ℂ ↦ ((g / (2 * Real.pi) : ℝ) : ℂ) * (1 + α * z / (1 - α * z)))
        (Metric.closedBall 0 1) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have h1z : 1 - α * z ≠ 0 := by
        intro h0
        have : α * z = 1 := (sub_eq_zero.mp h0).symm
        have hn := congrArg norm this
        rw [norm_mul, norm_one] at hn
        nlinarith [norm_nonneg α, norm_nonneg z]
      have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - α * w) z := by fun_prop
      have hq1 : DifferentiableAt ℂ (fun w : ℂ ↦ α * w / (1 - α * w)) z :=
        DifferentiableAt.div (by fun_prop) hd1 h1z
      exact (((differentiableAt_const 1).add hq1).const_mul _).differentiableWithinAt
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
      zero_le_one countable_empty hdiff.continuousOn
      (fun z hz ↦ hdiff.differentiableAt (Metric.closedBall_mem_nhds_of_mem hz.1))
  have h_pole : ∮ z in C(0, 1),
      ((g / (2 * Real.pi) : ℝ) : ℂ) *
        (starRingEnd ℂ α * z⁻¹ / (1 - starRingEnd ℂ α * z⁻¹)) =
      (2 * Real.pi * Complex.I) * ((g / (2 * Real.pi) : ℝ) : ℂ) * starRingEnd ℂ α := by
    have h_eq : EqOn
        (fun z : ℂ ↦ ((g / (2 * Real.pi) : ℝ) : ℂ) *
          (starRingEnd ℂ α * z⁻¹ / (1 - starRingEnd ℂ α * z⁻¹)))
        (fun z : ℂ ↦ (((g / (2 * Real.pi) : ℝ) : ℂ) * starRingEnd ℂ α) *
          (z - starRingEnd ℂ α)⁻¹)
        (Metric.sphere (0 : ℂ) 1) := by
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      have hz0 : z ≠ 0 := by intro h0; simp [h0] at hz
      have h2z : z - starRingEnd ℂ α ≠ 0 := by
        intro h0
        have : z = starRingEnd ℂ α := sub_eq_zero.mp h0
        have hn := congrArg norm this
        rw [hz, RCLike.norm_conj] at hn
        linarith
      have h3z : 1 - starRingEnd ℂ α * z⁻¹ ≠ 0 := by
        intro h0
        have h' : z * (1 - starRingEnd ℂ α * z⁻¹) = 0 := by rw [h0, mul_zero]
        rw [mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ hz0, mul_one] at h'
        exact h2z h'
      field_simp [hz0, h2z, h3z]
    rw [circleIntegral.integral_congr zero_le_one h_eq, circleIntegral.integral_const_mul]
    have hw : starRingEnd ℂ α ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, RCLike.norm_conj]
      exact hα
    rw [circleIntegral.integral_sub_inv_of_mem_ball hw]
    ring
  rw [circleIntegral] at h_holo h_pole
  have hcm : ∀ θ : ℝ, circleMap 0 1 θ = Complex.exp (Complex.I * (θ : ℂ)) :=
    fun θ ↦ by simp [circleMap, mul_comm]
  have hdcm : ∀ θ : ℝ, deriv (circleMap 0 1) θ =
      Complex.I * Complex.exp (Complex.I * (θ : ℂ)) :=
    fun θ ↦ by simp [deriv_circleMap, circleMap, mul_comm]
  have h_int_holo : IntervalIntegrable
      (fun θ : ℝ ↦ deriv (circleMap 0 1) θ •
        (((g / (2 * Real.pi) : ℝ) : ℂ) *
          (1 + α * circleMap 0 1 θ / (1 - α * circleMap 0 1 θ))))
      volume 0 (2 * Real.pi) := by
    refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
    simp_rw [hdcm, hcm, smul_eq_mul]
    refine (continuous_const.mul (by fun_prop)).mul
      (continuous_const.mul (continuous_const.add (Continuous.div (by fun_prop) (by fun_prop)
        fun θ h0 ↦ ?_)))
    have : α * Complex.exp (Complex.I * (θ : ℂ)) = 1 := (sub_eq_zero.mp h0).symm
    have hn := congrArg norm this
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, norm_one] at hn
    linarith
  have h_int_pole : IntervalIntegrable
      (fun θ : ℝ ↦ deriv (circleMap 0 1) θ •
        (((g / (2 * Real.pi) : ℝ) : ℂ) *
          (starRingEnd ℂ α * (circleMap 0 1 θ)⁻¹ /
            (1 - starRingEnd ℂ α * (circleMap 0 1 θ)⁻¹))))
      volume 0 (2 * Real.pi) := by
    refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
    simp_rw [hdcm, hcm, smul_eq_mul]
    have hinv_cont : Continuous (fun θ : ℝ ↦ (Complex.exp (Complex.I * (θ : ℂ)))⁻¹) :=
      (by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))).inv₀
        (fun θ ↦ Complex.exp_ne_zero _)
    refine (continuous_const.mul (by fun_prop)).mul
      (continuous_const.mul (Continuous.div (continuous_const.mul hinv_cont)
        (continuous_const.sub (continuous_const.mul hinv_cont)) fun θ h0 ↦ ?_))
    have : starRingEnd ℂ α * (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ = 1 :=
      (sub_eq_zero.mp h0).symm
    have hn := congrArg norm this
    rw [norm_mul, RCLike.norm_conj, norm_inv, Complex.norm_exp_I_mul_ofReal, inv_one,
      mul_one, norm_one] at hn
    linarith
  have h_sum := (intervalIntegral.integral_add h_int_holo h_int_pole).symm
  rw [h_holo, h_pole, zero_add] at h_sum
  have h_param : ∀ θ : ℝ,
      deriv (circleMap 0 1) θ •
        (((g / (2 * Real.pi) : ℝ) : ℂ) *
          (1 + α * circleMap 0 1 θ / (1 - α * circleMap 0 1 θ))) +
      deriv (circleMap 0 1) θ •
        (((g / (2 * Real.pi) : ℝ) : ℂ) *
          (starRingEnd ℂ α * (circleMap 0 1 θ)⁻¹ /
            (1 - starRingEnd ℂ α * (circleMap 0 1 θ)⁻¹))) =
      Complex.I * ((ottAntonsenDensity g α θ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
    intro θ
    rw [← smul_add, hdcm, hcm, smul_eq_mul, h1 θ]
    have hexp_inv : (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ = Complex.exp (-Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [hexp_inv]
    ring
  simp_rw [h_param, intervalIntegral.integral_const_mul] at h_sum
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  apply mul_left_cancel₀ hI
  rw [← h_sum]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

private lemma one_add_exp_I_ne_zero_of_mem_Ioo {θ : ℝ} (hlo : -Real.pi < θ) (hhi : θ < Real.pi) :
    1 + Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := by
  intro h0
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hfact : 1 + Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
    have h1 : Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hcos_c : ((2 * Real.cos (θ / 2) : ℝ) : ℂ) =
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
      have hp : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
          (Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * Complex.I := by
        rw [mul_comm, Complex.exp_mul_I]; simp
      have hm : Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) =
          (Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * Complex.I := by
        have : -Complex.I * ((θ / 2 : ℝ) : ℂ) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.exp_mul_I]; simp [sub_eq_add_neg]
      rw [hp, hm]; push_cast; ring
    rw [h1, hcos_c, mul_add, h2, add_comm]
  rw [hfact] at h0
  have h2cos_ne : ((2 * Real.cos (θ / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero hcos_pos.ne')
  exact h2cos_ne ((mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _))

private lemma cayley_exp_two_mul (ω₀ Δ u : ℝ) (hu_cos : Real.cos u ≠ 0) :
    (ω₀ : ℂ) - Complex.I * (Δ : ℂ) *
        ((1 - Complex.exp (Complex.I * ((2 * u : ℝ) : ℂ))) /
          (1 + Complex.exp (Complex.I * ((2 * u : ℝ) : ℂ)))) =
      ((ω₀ - Δ * Real.tan u : ℝ) : ℂ) := by
  have hne : 1 + Complex.exp (Complex.I * ((2 * u : ℝ) : ℂ)) ≠ 0 := by
    intro h0
    have hexp : Complex.exp (Complex.I * ((2 * u : ℝ) : ℂ)) = -1 :=
      eq_neg_of_add_eq_zero_right h0
    have hre := congrArg Complex.re hexp
    rw [mul_comm, Complex.exp_mul_I] at hre
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.neg_re, Complex.one_re] at hre
    rw [Real.cos_two_mul] at hre
    have hsq0 : Real.cos u ^ 2 = 0 := by linarith
    exact hu_cos (sq_eq_zero_iff.mp hsq0)
  have hquot : (1 - Complex.exp (Complex.I * ((2 * u : ℝ) : ℂ))) /
      (1 + Complex.exp (Complex.I * ((2 * u : ℝ) : ℂ))) =
      -Complex.I * (Real.tan u : ℂ) := by
    rw [div_eq_iff hne, Real.tan_eq_sin_div_cos, Complex.ofReal_div]
    have hcos_c : (Real.cos u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_cos
    rw [mul_div_assoc', div_mul_eq_mul_div, eq_div_iff hcos_c]
    have hexp2 : Complex.exp (Complex.I * ((2 * u : ℝ) : ℂ)) =
        (Real.cos (2 * u) : ℂ) + (Real.sin (2 * u) : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
      simp
    rw [hexp2, Real.cos_two_mul, Real.sin_two_mul]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_one]
    have hcs : (Real.sin u : ℂ) ^ 2 + (Real.cos u : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq u
    linear_combination (-2 * (Real.cos u : ℂ)) * hcs +
      (2 * (Real.cos u : ℂ) * (Real.sin u : ℂ) ^ 2) * Complex.I_sq
  rw [hquot]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination ((Δ : ℂ) * (Real.tan u : ℂ)) * hI2

/-- Cayley-Cauchy evaluation of the Lorentzian frequency integral: for any function
$F : \mathbb{C} \to \mathbb{C}$ holomorphic on the closed lower half-plane
$\{z \mid z.\mathrm{im} \le 0\}$ and bounded there by $M \ge 0$,
$\int_{-\infty}^\infty F(\omega) \, \mathrm{cauchyPDFReal}\,\omega_0\,\Delta\,\omega\,d\omega
= F(\omega_0 - i\Delta)$ for all $\Delta > 0$. -/
theorem cauchyPDFReal_integral_eval (ω₀ : ℝ) {Δ : ℝ≥0} (hΔ : 0 < Δ)
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F {z : ℂ | z.im ≤ 0})
    {M : ℝ} (hF_bdd : ∀ z : ℂ, z.im ≤ 0 → ‖F z‖ ≤ M) :
    ∫ ω : ℝ, F (ω : ℂ) * (ProbabilityTheory.cauchyPDFReal ω₀ Δ ω : ℂ) =
      F ((ω₀ : ℂ) - Complex.I * (Δ : ℂ)) := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := NNReal.coe_pos.mpr hΔ
  let Φ : ℂ → ℂ := fun z ↦ (ω₀ : ℂ) - Complex.I * (Δ : ℂ) * ((1 - z) / (1 + z))
  have hΦ_im : ∀ z : ℂ, 1 + z ≠ 0 →
      (Φ z).im = -(Δ : ℝ) * ((1 - Complex.normSq z) / Complex.normSq (1 + z)) := by
    intro z _
    have hre : ((1 - z) / (1 + z)).re = (1 - Complex.normSq z) / Complex.normSq (1 + z) := by
      rw [Complex.div_re]
      simp [Complex.normSq_apply]
      ring
    simp [Φ, hre, neg_mul]
  have hΦ_lhp : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 + z ≠ 0 → (Φ z).im ≤ 0 := by
    intro z hz h1z
    rw [hΦ_im z h1z]
    have h1m : 0 ≤ 1 - Complex.normSq z := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hΔ_pos.le)
      (div_nonneg h1m (Complex.normSq_nonneg _))
  -- Step 1: Cauchy integral formula on circles of radius `r ∈ (0, 1)`
  have h_inner : ∀ r : ℝ, 0 < r → r < 1 →
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ θ in (-Real.pi)..Real.pi, F (Φ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
      F ((ω₀ : ℂ) - Complex.I * (Δ : ℂ)) := by
    intro r hr0 hr1
    have hdiff_r : DifferentiableOn ℂ (fun z : ℂ ↦ F (Φ ((r : ℂ) * z)))
        (Metric.closedBall 0 1) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hrz_norm : ‖(r : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_of_nonneg hr0.le]
        nlinarith [norm_nonneg z]
      have h1rz : 1 + (r : ℂ) * z ≠ 0 := by
        intro h0
        have : (r : ℂ) * z = -1 := eq_neg_of_add_eq_zero_right h0
        have hn := congrArg norm this
        rw [norm_neg, norm_one] at hn
        linarith
      have hΦ_diff : DifferentiableAt ℂ Φ ((r : ℂ) * z) := by
        dsimp [Φ]
        exact (((differentiableAt_const 1).sub differentiableAt_id).div
          ((differentiableAt_const 1).add differentiableAt_id) h1rz).const_mul _
          |>.const_sub _
      have him_lt : (Φ ((r : ℂ) * z)).im < 0 := by
        rw [hΦ_im _ h1rz]
        have h1m : 0 < 1 - Complex.normSq ((r : ℂ) * z) := by
          rw [Complex.normSq_eq_norm_sq]
          nlinarith [norm_nonneg ((r : ℂ) * z)]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hΔ_pos)
          (div_pos h1m (Complex.normSq_pos.mpr h1rz))
      have hopen : IsOpen {w : ℂ | w.im < 0} := isOpen_lt continuous_im continuous_const
      have hsub_lhp : {w : ℂ | w.im < 0} ⊆ {z : ℂ | z.im ≤ 0} :=
        fun _ hw ↦ (Set.mem_ofPred_eq.mp hw).le
      have hF_at : DifferentiableAt ℂ F (Φ ((r : ℂ) * z)) :=
        (hF_diff.mono hsub_lhp).differentiableAt (hopen.mem_nhds him_lt)
      exact (hF_at.comp z (hΦ_diff.comp z (differentiableAt_id.const_mul (r : ℂ))))
        |>.differentiableWithinAt
    have hcauchy :=
      Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
        zero_lt_one countable_empty hdiff_r.continuousOn
        (fun z hz ↦ hdiff_r.differentiableAt (Metric.closedBall_mem_nhds_of_mem hz.1))
    have hper : Function.Periodic
        (fun θ : ℝ ↦ deriv (circleMap 0 1) θ •
          ((circleMap 0 1 θ - 0)⁻¹ • F (Φ ((r : ℂ) * circleMap 0 1 θ)))) (2 * Real.pi) := by
      intro θ
      have hcm : circleMap 0 1 (θ + 2 * Real.pi) = circleMap 0 1 θ :=
        periodic_circleMap 0 1 θ
      have hdcm : deriv (circleMap 0 1) (θ + 2 * Real.pi) = deriv (circleMap 0 1) θ := by
        simp [deriv_circleMap, hcm]
      simp [hdcm, hcm]
    have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
    have hbounds1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have hbounds2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
    rw [hbounds1, hbounds2] at hshift
    rw [circleIntegral, ← hshift] at hcauchy
    have hsimp_integrand : ∀ θ : ℝ,
        deriv (circleMap 0 1) θ •
          ((circleMap 0 1 θ - 0)⁻¹ • F (Φ ((r : ℂ) * circleMap 0 1 θ))) =
        Complex.I * F (Φ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
      intro θ
      have hcm : circleMap 0 1 θ = Complex.exp (Complex.I * (θ : ℂ)) := by
        simp [circleMap, mul_comm]
      rw [deriv_circleMap, sub_zero, smul_smul, hcm, mul_comm _ Complex.I,
        mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one, smul_eq_mul]
    simp_rw [hsimp_integrand, intervalIntegral.integral_const_mul] at hcauchy
    have hΦ0 : Φ ((r : ℂ) * 0) = (ω₀ : ℂ) - Complex.I * (Δ : ℂ) := by
      simp [Φ]
    rw [hΦ0, smul_eq_mul] at hcauchy
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have h1 : (2 * Real.pi : ℂ) * F ((ω₀ : ℂ) - Complex.I * (Δ : ℂ)) =
        ∫ θ in (-Real.pi)..Real.pi, F (Φ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
      apply mul_left_cancel₀ hI
      linear_combination -hcauchy
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [← h1, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  -- Step 2: Pass to the boundary `rSeq n = 1 - 1 / (n + 2) → 1⁻` via Dominated Convergence
  let rSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_pos : ∀ n : ℕ, 0 < rSeq n := by
    intro n
    dsimp [rSeq]
    have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  have hr_lt_one : ∀ n : ℕ, rSeq n < 1 := by
    intro n
    dsimp [rSeq]
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hr_tendsto : Tendsto rSeq atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hbase : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 := hbase.comp (tendsto_add_atTop_nat 1)
      convert h1 using 1
      ext n
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    simpa [rSeq] using tendsto_const_nhds.sub h0
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have h_ae_Ioo : ∀ᵐ (θ : ℝ) ∂(volume.restrict (Ioc (-Real.pi) Real.pi)),
      θ ∈ Ioo (-Real.pi) Real.pi := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hnull : volume ({Real.pi} : Set ℝ) = 0 := measure_singleton Real.pi
    rw [← compl_compl ({Real.pi} : Set ℝ)] at hnull
    filter_upwards [hnull] with θ hθ_ne hθ_mem
    refine ⟨hθ_mem.1, lt_of_le_of_ne hθ_mem.2 ?_⟩
    simpa using hθ_ne
  have h_lim :
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ θ in (-Real.pi)..Real.pi, F (Φ (Complex.exp (Complex.I * (θ : ℂ)))) =
      F ((ω₀ : ℂ) - Complex.I * (Δ : ℂ)) := by
    have h_int_eq : ∀ n : ℕ,
        ∫ θ in (-Real.pi)..Real.pi, F (Φ ((rSeq n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
        ∫ θ in Ioc (-Real.pi) Real.pi,
          F (Φ ((rSeq n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
      fun n ↦ intervalIntegral.integral_of_le hpi_le
    have h_int_lim_eq :
        ∫ θ in (-Real.pi)..Real.pi, F (Φ (Complex.exp (Complex.I * (θ : ℂ)))) =
        ∫ θ in Ioc (-Real.pi) Real.pi, F (Φ (Complex.exp (Complex.I * (θ : ℂ)))) :=
      intervalIntegral.integral_of_le hpi_le
    have hF_cont : ContinuousOn F {z : ℂ | z.im ≤ 0} := hF_diff.continuousOn
    have h_meas : ∀ n : ℕ,
        AEStronglyMeasurable
          (fun θ : ℝ ↦ F (Φ ((rSeq n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
          (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
      intro n
      have hcont : Continuous
          (fun θ : ℝ ↦ F (Φ ((rSeq n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) := by
        have hmap_cont : Continuous
            (fun θ : ℝ ↦ Φ ((rSeq n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
          dsimp [Φ]
          refine continuous_const.sub (continuous_const.mul (Continuous.div ?_ ?_ ?_))
          · fun_prop
          · fun_prop
          · intro θ h0
            have : (rSeq n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) = -1 :=
              eq_neg_of_add_eq_zero_right h0
            have hn := congrArg norm this
            rw [norm_mul, Complex.norm_of_nonneg (hr_pos n).le,
              Complex.norm_exp_I_mul_ofReal, mul_one, norm_neg, norm_one] at hn
            linarith [hr_lt_one n]
        have hmem : ∀ θ : ℝ, Φ ((rSeq n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ∈
            {z : ℂ | z.im ≤ 0} := by
          intro θ
          refine hΦ_lhp _ ?_ ?_
          · rw [norm_mul, Complex.norm_of_nonneg (hr_pos n).le,
              Complex.norm_exp_I_mul_ofReal, mul_one]
            exact (hr_lt_one n).le
          · intro h0
            have : (rSeq n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) = -1 :=
              eq_neg_of_add_eq_zero_right h0
            have hn := congrArg norm this
            rw [norm_mul, Complex.norm_of_nonneg (hr_pos n).le,
              Complex.norm_exp_I_mul_ofReal, mul_one, norm_neg, norm_one] at hn
            linarith [hr_lt_one n]
        exact hF_cont.comp_continuous hmap_cont hmem
      exact hcont.aestronglyMeasurable
    have h_bound : ∀ n : ℕ, ∀ᵐ (θ : ℝ) ∂(volume.restrict (Ioc (-Real.pi) Real.pi)),
        ‖F (Φ ((rSeq n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖ ≤ M := by
      intro n
      refine Filter.Eventually.of_forall fun (θ : ℝ) ↦ hF_bdd _ (hΦ_lhp _ ?_ ?_)
      · rw [norm_mul, Complex.norm_of_nonneg (hr_pos n).le,
          Complex.norm_exp_I_mul_ofReal, mul_one]
        exact (hr_lt_one n).le
      · intro h0
        have : (rSeq n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) = -1 :=
          eq_neg_of_add_eq_zero_right h0
        have hn := congrArg norm this
        rw [norm_mul, Complex.norm_of_nonneg (hr_pos n).le,
          Complex.norm_exp_I_mul_ofReal, mul_one, norm_neg, norm_one] at hn
        linarith [hr_lt_one n]
    have h_ae_tendsto : ∀ᵐ (θ : ℝ) ∂(volume.restrict (Ioc (-Real.pi) Real.pi)),
        Tendsto (fun n : ℕ ↦ F (Φ ((rSeq n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
          atTop (𝓝 (F (Φ (Complex.exp (Complex.I * (θ : ℂ)))))) := by
      refine h_ae_Ioo.mono fun θ hθ ↦ ?_
      have h1e : 1 + Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
        one_add_exp_I_ne_zero_of_mem_Ioo hθ.1 hθ.2
      have harg_tendsto : Tendsto
          (fun n : ℕ ↦ (rSeq n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
          atTop (𝓝 (Complex.exp (Complex.I * (θ : ℂ)))) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tendsto).mul_const
          (Complex.exp (Complex.I * (θ : ℂ)))
      have hΦ_cont : ContinuousAt Φ (Complex.exp (Complex.I * (θ : ℂ))) := by
        dsimp [Φ]
        exact continuousAt_const.sub (continuousAt_const.mul
          ((continuousAt_const.sub continuousAt_id).div
            (continuousAt_const.add continuousAt_id) h1e))
      have hΦ_tendsto : Tendsto
          (fun n : ℕ ↦ Φ ((rSeq n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
          atTop (𝓝 (Φ (Complex.exp (Complex.I * (θ : ℂ))))) :=
        hΦ_cont.tendsto.comp harg_tendsto
      have h_mem_nhds : ∀ n : ℕ,
          Φ ((rSeq n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ∈ {z : ℂ | z.im ≤ 0} := by
        intro n
        refine hΦ_lhp _ ?_ ?_
        · rw [norm_mul, Complex.norm_of_nonneg (hr_pos n).le,
            Complex.norm_exp_I_mul_ofReal, mul_one]
          exact (hr_lt_one n).le
        · intro h0
          have : (rSeq n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) = -1 :=
            eq_neg_of_add_eq_zero_right h0
          have hn := congrArg norm this
          rw [norm_mul, Complex.norm_of_nonneg (hr_pos n).le,
            Complex.norm_exp_I_mul_ofReal, mul_one, norm_neg, norm_one] at hn
          linarith [hr_lt_one n]
      have h_lim_mem : Φ (Complex.exp (Complex.I * (θ : ℂ))) ∈ {z : ℂ | z.im ≤ 0} :=
        hΦ_lhp _ (by simp [Complex.norm_exp_I_mul_ofReal]) h1e
      have hF_within : Tendsto F (𝓝[{z : ℂ | z.im ≤ 0}] (Φ (Complex.exp (Complex.I * (θ : ℂ)))))
          (𝓝 (F (Φ (Complex.exp (Complex.I * (θ : ℂ)))))) :=
        hF_diff.continuousOn _ h_lim_mem
      exact hF_within.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hΦ_tendsto (Filter.Eventually.of_forall h_mem_nhds))
    have h_dct := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      h_meas (integrableOn_const (by simp)) h_bound h_ae_tendsto
    have h_mul_dct :=
      (tendsto_const_nhds (x := ((2 * Real.pi : ℝ)⁻¹ : ℂ))).mul h_dct
    have h_const_seq :
        (fun n : ℕ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          ∫ θ in Ioc (-Real.pi) Real.pi,
            F (Φ ((rSeq n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) =
        fun _ : ℕ ↦ F ((ω₀ : ℂ) - Complex.I * (Δ : ℂ)) := by
      ext n
      rw [← h_int_eq n]
      exact h_inner (rSeq n) (hr_pos n) (hr_lt_one n)
    rw [h_const_seq] at h_mul_dct
    rw [h_int_lim_eq]
    exact tendsto_nhds_unique h_mul_dct tendsto_const_nhds
  -- Step 3: Change variables `θ = 2 * u` and `ω = ω₀ - Δ * Real.tan u`
  have h_half :
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ θ in (-Real.pi)..Real.pi, F (Φ (Complex.exp (Complex.I * (θ : ℂ)))) =
      (Real.pi⁻¹ : ℂ) *
        ∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2),
          F ((ω₀ - (Δ : ℝ) * Real.tan u : ℝ) : ℂ) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ F (Φ (Complex.exp (Complex.I * (θ : ℂ)))))
      (two_ne_zero : (2 : ℝ) ≠ 0) (a := -(Real.pi / 2)) (b := Real.pi / 2)
    have hb1 : (2 : ℝ) * -(Real.pi / 2) = -Real.pi := by ring
    have hb2 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    rw [hb1, hb2] at hcomp
    have hcomp' :
        ∫ θ in (-Real.pi)..Real.pi, F (Φ (Complex.exp (Complex.I * (θ : ℂ)))) =
        (2 : ℂ) * ∫ x in -(Real.pi / 2)..(Real.pi / 2),
          F (Φ (Complex.exp (Complex.I * ((2 * x : ℝ) : ℂ)))) := by
      have hsmul := congrArg (fun z : ℂ ↦ (2 : ℂ) * z) hcomp
      rw [real_smul, ← mul_assoc] at hsmul
      have h2inv : (2 : ℂ) * (((2 : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by norm_num
      rw [h2inv, one_mul] at hsmul
      exact hsmul.symm
    rw [hcomp']
    have hle2 : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    rw [intervalIntegral.integral_of_le hle2,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : EqOn
        (fun u : ℝ ↦ F (Φ (Complex.exp (Complex.I * ((2 * u : ℝ) : ℂ)))))
        (fun u : ℝ ↦ F ((ω₀ - (Δ : ℝ) * Real.tan u : ℝ) : ℂ))
        (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
      intro u hu
      have hcos_ne : Real.cos u ≠ 0 := (Real.cos_pos_of_mem_Ioo hu).ne'
      dsimp [Φ]
      rw [cayley_exp_two_mul ω₀ (Δ : ℝ) u hcos_ne]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr]
    push_cast
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2_ne : (2 : ℂ) ≠ 0 := two_ne_zero
    field_simp [hpi_ne, h2_ne]
  let s : Set ℝ := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  let φ : ℝ → ℝ := fun u ↦ ω₀ - (Δ : ℝ) * Real.tan u
  let φ' : ℝ → ℝ := fun u ↦ -((Δ : ℝ) / Real.cos u ^ 2)
  have hφ_deriv : ∀ u ∈ s, HasDerivWithinAt φ (φ' u) s u := by
    intro u hu
    have hcos_ne : Real.cos u ≠ 0 := (Real.cos_pos_of_mem_Ioo hu).ne'
    have hd : HasDerivAt φ (φ' u) u := by
      simpa [φ, φ', div_eq_mul_inv] using
        ((Real.hasDerivAt_tan hcos_ne).const_mul (Δ : ℝ)).const_sub ω₀
    exact hd.hasDerivWithinAt
  have hφ_inj : InjOn φ s := by
    intro u₁ hu₁ u₂ hu₂ heq
    have htan : Real.tan u₁ = Real.tan u₂ := by
      dsimp [φ] at heq
      exact mul_left_cancel₀ hΔ_pos.ne' (by linarith)
    have h1 := Real.arctan_tan hu₁.1 hu₁.2
    have h2 := Real.arctan_tan hu₂.1 hu₂.2
    rw [← h1, ← h2, htan]
  have hφ_image : φ '' s = univ := by
    ext ω
    simp only [mem_image, mem_univ, iff_true]
    let y : ℝ := (ω₀ - ω) / (Δ : ℝ)
    refine ⟨Real.arctan y, ⟨Real.neg_pi_div_two_lt_arctan y, Real.arctan_lt_pi_div_two y⟩, ?_⟩
    dsimp [φ, y]
    rw [Real.tan_arctan]
    field_simp [hΔ_pos.ne']
    ring
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hφ_deriv hφ_inj
    (fun ω : ℝ ↦ F (ω : ℂ) * (ProbabilityTheory.cauchyPDFReal ω₀ Δ ω : ℂ))
  rw [hφ_image, MeasureTheory.setIntegral_univ] at hcov
  rw [← h_lim, h_half, hcov, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hcos_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo hu
  have hcos_ne : Real.cos u ≠ 0 := hcos_pos.ne'
  have habs : |φ' u| = (Δ : ℝ) / Real.cos u ^ 2 := by
    dsimp [φ']
    rw [abs_neg, abs_of_pos (div_pos hΔ_pos (sq_pos_of_pos hcos_pos))]
  have hpdf : ProbabilityTheory.cauchyPDFReal ω₀ Δ (φ u) =
      Real.pi⁻¹ * (Real.cos u ^ 2 / (Δ : ℝ)) := by
    rw [ProbabilityTheory.cauchyPDFReal_def]
    dsimp [φ]
    have hsub : ω₀ - (Δ : ℝ) * Real.tan u - ω₀ = -(Δ : ℝ) * Real.tan u := by ring
    rw [hsub, Real.tan_eq_sin_div_cos]
    have hcs := Real.sin_sq_add_cos_sq u
    have hdenom : (-(Δ : ℝ) * (Real.sin u / Real.cos u)) ^ 2 + (Δ : ℝ) ^ 2 =
        (Δ : ℝ) ^ 2 / Real.cos u ^ 2 := by
      field_simp [hcos_ne]
      nlinarith [hcs]
    rw [hdenom]
    field_simp [hΔ_pos.ne', hcos_ne, Real.pi_ne_zero]
  rw [real_smul, habs, hpdf]
  dsimp only [φ]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_pow]
  have hΔ_c : ((Δ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ_pos.ne'
  have hcos_c : (Real.cos u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_ne
  field_simp [hΔ_c, hcos_c]

/-- Combined continuum order-parameter evaluation (`\label{r}`, `oa.tex` line 70): for a
Lorentzian frequency density $g = \mathrm{cauchyPDFReal}\,\omega_0\,\Delta$ ($\Delta > 0$) and
any Ott-Antonsen mode function $\alpha : \mathbb{C} \to \mathbb{C}$ satisfying $\|\alpha(\omega)\|
< 1$ on $\mathbb{R}$ that is holomorphic and bounded by $M$ on the closed lower half-plane
$\{z \mid z.\mathrm{im} \le 0\}$,
$\int_{-\infty}^\infty \int_0^{2\pi} f_{\mathrm{OA}}(g(\omega), \alpha(\omega), \theta)
e^{i\theta}\,d\theta\,d\omega = \overline{\alpha(\omega_0 - i\Delta)}$. -/
theorem ottAntonsen_orderParam_lorentzian (ω₀ : ℝ) {Δ : ℝ≥0} (hΔ : 0 < Δ)
    {α : ℂ → ℂ}
    (hα_disk : ∀ ω : ℝ, ‖α (ω : ℂ)‖ < 1)
    (hα_diff : DifferentiableOn ℂ α {z : ℂ | z.im ≤ 0})
    {M : ℝ}
    (hα_bdd : ∀ z : ℂ, z.im ≤ 0 → ‖α z‖ ≤ M) :
    ∫ ω : ℝ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (ottAntonsenDensity (ProbabilityTheory.cauchyPDFReal ω₀ Δ ω) (α (ω : ℂ)) θ : ℂ) *
          Complex.exp (Complex.I * (θ : ℂ)) =
    starRingEnd ℂ (α ((ω₀ : ℂ) - Complex.I * (Δ : ℂ))) := by
  have hinner : ∀ ω : ℝ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (ottAntonsenDensity (ProbabilityTheory.cauchyPDFReal ω₀ Δ ω) (α (ω : ℂ)) θ : ℂ) *
          Complex.exp (Complex.I * (θ : ℂ))) =
      starRingEnd ℂ (α (ω : ℂ) * (ProbabilityTheory.cauchyPDFReal ω₀ Δ ω : ℂ)) := by
    intro ω
    rw [ottAntonsen_theta_integral _ (hα_disk ω), map_mul, Complex.conj_ofReal, mul_comm]
  simp_rw [hinner]
  change ∫ ω : ℝ, Complex.conjCLE (α (ω : ℂ) * (ProbabilityTheory.cauchyPDFReal ω₀ Δ ω : ℂ)) =
    starRingEnd ℂ (α ((ω₀ : ℂ) - Complex.I * (Δ : ℂ)))
  rw [ContinuousLinearEquiv.integral_comp_comm Complex.conjCLE]
  simp only [Complex.conjCLE_apply]
  rw [cauchyPDFReal_integral_eval ω₀ hΔ hα_diff hα_bdd]

/-! ### 2. Exact Two-Community Complex ODE & Disk Invariance -/

/-- Right-hand side of the two-community complex Ott-Antonsen ODE system:
$\dot r_\sigma = (-\Delta_\sigma + i(\omega_{\sigma 0} - \Omega)) r_\sigma +
\frac{1}{2}\left(H_\sigma - \overline{H_\sigma} r_\sigma^2\right)$ where
$H_\sigma = \sum_{\sigma'=1}^2 K_{\sigma\sigma'} r_{\sigma'} e^{-i\beta} + \Lambda$. -/
noncomputable def twoCommunityComplexODE (ω₀ Δ : Fin 2 → ℝ) (K : Fin 2 → Fin 2 → ℝ)
    (β Λ Ω : ℝ) (r : Fin 2 → ℂ) (σ : Fin 2) : ℂ :=
  let Hσ := twoCommunityCouplingField K r β Λ σ
  ((-(Δ σ) : ℝ) + Complex.I * ((ω₀ σ - Ω : ℝ) : ℂ)) * r σ +
    (1 / 2 : ℂ) * (Hσ - starRingEnd ℂ Hσ * r σ ^ 2)

/-- Unfolding identity for `twoCommunityComplexODE`. -/
theorem twoCommunityComplexODE_def (ω₀ Δ : Fin 2 → ℝ) (K : Fin 2 → Fin 2 → ℝ)
    (β Λ Ω : ℝ) (r : Fin 2 → ℂ) (σ : Fin 2) :
    twoCommunityComplexODE ω₀ Δ K β Λ Ω r σ =
      ((-(Δ σ) : ℝ) + Complex.I * ((ω₀ σ - Ω : ℝ) : ℂ)) * r σ +
        (1 / 2 : ℂ) * (twoCommunityCouplingField K r β Λ σ -
          starRingEnd ℂ (twoCommunityCouplingField K r β Λ σ) * r σ ^ 2) := by
  unfold twoCommunityComplexODE
  rfl

/-- Exact derivation of `twoCommunityComplexODE` from the Ott-Antonsen Riccati
ODE: when $r_\sigma = \overline{\alpha_\sigma(\omega_{\sigma 0} - i\Delta_\sigma)}$
and $\alpha_\sigma'(\omega_{\sigma 0} - i\Delta_\sigma) =
\mathcal{R}(\omega_{\sigma 0} - i\Delta_\sigma, \Omega, H_\sigma,
\alpha_\sigma(\omega_{\sigma 0} - i\Delta_\sigma))$ with
$H_\sigma = \sum_{\sigma'} K_{\sigma\sigma'} r_{\sigma'} e^{-i\beta} + \Lambda$, the conjugate
derivative $\overline{\alpha_\sigma'(\omega_{\sigma 0} - i\Delta_\sigma)}$ equals
`twoCommunityComplexODE ω₀ Δ K β Λ Ω r σ`. -/
theorem ottAntonsen_lorentzian_reduces_to_complexODE (ω₀ Δ : Fin 2 → ℝ)
    (K : Fin 2 → Fin 2 → ℝ) (β Λ Ω : ℝ) (r : Fin 2 → ℂ) (σ : Fin 2) :
    let zσ : ℂ := (ω₀ σ : ℂ) - Complex.I * (Δ σ : ℂ)
    let ασ : ℂ := starRingEnd ℂ (r σ)
    let Hσ : ℂ := twoCommunityCouplingField K r β Λ σ
    starRingEnd ℂ (-Complex.I * (zσ - (Ω : ℂ)) * ασ -
        (1 / 2 : ℂ) * (Hσ * ασ ^ 2 - starRingEnd ℂ Hσ)) =
      twoCommunityComplexODE ω₀ Δ K β Λ Ω r σ := by
  intro zσ ασ Hσ
  have hz_conj : starRingEnd ℂ (-Complex.I * (zσ - (Ω : ℂ))) =
      ((-(Δ σ) : ℝ) + Complex.I * ((ω₀ σ - Ω : ℝ) : ℂ)) := by
    dsimp [zσ]
    simp only [map_neg, map_mul, map_sub, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (Δ σ : ℂ) * hI2
  have h_ric : starRingEnd ℂ (-Complex.I * (zσ - (Ω : ℂ)) * ασ -
      (1 / 2 : ℂ) * (Hσ * ασ ^ 2 - starRingEnd ℂ Hσ)) =
      starRingEnd ℂ (-Complex.I * (zσ - (Ω : ℂ))) * r σ -
        (1 / 2 : ℂ) * (starRingEnd ℂ Hσ * r σ ^ 2 - Hσ) := by
    simp only [ασ, map_sub, map_mul, map_div₀, map_one, map_ofNat, map_pow,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [h_ric, hz_conj, twoCommunityComplexODE_def]
  dsimp only [Hσ]
  ring

/-- Radial derivative identity along `twoCommunityComplexODE`:
$\frac{d}{dt}(1 - \|r_\sigma(t)\|^2) = 2\Delta_\sigma \|r_\sigma(t)\|^2 -
(1 - \|r_\sigma(t)\|^2) \mathrm{Re}(\overline{H_\sigma(t)} r_\sigma(t))$. -/
theorem twoCommunityComplexODE_norm_sq_deriv {r : Fin 2 → ℝ → ℂ}
    (ω₀ Δ : Fin 2 → ℝ) (K : Fin 2 → Fin 2 → ℝ) (β Λ Ω : ℝ) (σ : Fin 2) {t : ℝ}
    (hr : HasDerivAt (r σ) (twoCommunityComplexODE ω₀ Δ K β Λ Ω (fun τ ↦ r τ t) σ) t) :
    let Hσ := twoCommunityCouplingField K (fun τ ↦ r τ t) β Λ σ
    HasDerivAt (fun s ↦ 1 - Complex.normSq (r σ s))
      (2 * Δ σ * Complex.normSq (r σ t) -
        (1 - Complex.normSq (r σ t)) * (starRingEnd ℂ Hσ * r σ t).re) t := by
  intro Hσ
  have hconj_deriv : HasDerivAt (fun s ↦ starRingEnd ℂ (r σ s))
      (starRingEnd ℂ (twoCommunityComplexODE ω₀ Δ K β Λ Ω (fun τ ↦ r τ t) σ)) t :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hr
  have hmul : HasDerivAt (fun s ↦ r σ s * starRingEnd ℂ (r σ s))
      (twoCommunityComplexODE ω₀ Δ K β Λ Ω (fun τ ↦ r τ t) σ * starRingEnd ℂ (r σ t) +
        r σ t * starRingEnd ℂ (twoCommunityComplexODE ω₀ Δ K β Λ Ω (fun τ ↦ r τ t) σ)) t :=
    hr.mul hconj_deriv
  have hnsq_fn : (fun s ↦ Complex.normSq (r σ s)) =
      fun s ↦ (r σ s * starRingEnd ℂ (r σ s)).re := by
    ext s; rw [Complex.mul_conj, Complex.ofReal_re]
  have hnsq : HasDerivAt (fun s ↦ Complex.normSq (r σ s))
      (2 * (starRingEnd ℂ (r σ t) *
        twoCommunityComplexODE ω₀ Δ K β Λ Ω (fun τ ↦ r τ t) σ).re) t := by
    rw [hnsq_fn]
    have hre_deriv : HasDerivAt (fun s ↦ (r σ s * starRingEnd ℂ (r σ s)).re)
        (twoCommunityComplexODE ω₀ Δ K β Λ Ω (fun τ ↦ r τ t) σ * starRingEnd ℂ (r σ t) +
          r σ t * starRingEnd ℂ (twoCommunityComplexODE ω₀ Δ K β Λ Ω (fun τ ↦ r τ t) σ)).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hmul
    convert hre_deriv using 2
    have hconj_eq :
        (r σ t * starRingEnd ℂ (twoCommunityComplexODE ω₀ Δ K β Λ Ω (fun τ ↦ r τ t) σ)).re =
        (starRingEnd ℂ (r σ t) * twoCommunityComplexODE ω₀ Δ K β Λ Ω (fun τ ↦ r τ t) σ).re := by
      rw [← Complex.conj_re, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    rw [Complex.add_re, mul_comm (twoCommunityComplexODE _ _ _ _ _ _ _ _), hconj_eq]
    ring
  convert hnsq.const_sub 1 using 2
  rw [twoCommunityComplexODE_def]
  have hH_def : twoCommunityCouplingField K (fun τ ↦ r τ t) β Λ σ = Hσ := rfl
  rw [hH_def]
  have hnsq_c : starRingEnd ℂ (r σ t) * r σ t = ((Complex.normSq (r σ t) : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
  have h1 : starRingEnd ℂ (r σ t) * (((-(Δ σ) : ℝ) + Complex.I * ((ω₀ σ - Ω : ℝ) : ℂ)) * r σ t) =
      ((-(Δ σ) * Complex.normSq (r σ t) : ℝ) : ℂ) +
        Complex.I * (((ω₀ σ - Ω) * Complex.normSq (r σ t) : ℝ) : ℂ) := by
    calc
      starRingEnd ℂ (r σ t) * (((-(Δ σ) : ℝ) + Complex.I * ((ω₀ σ - Ω : ℝ) : ℂ)) * r σ t)
        = ((-(Δ σ) : ℝ) + Complex.I * ((ω₀ σ - Ω : ℝ) : ℂ)) *
            (starRingEnd ℂ (r σ t) * r σ t) := by ring
      _ = ((-(Δ σ) * Complex.normSq (r σ t) : ℝ) : ℂ) +
            Complex.I * (((ω₀ σ - Ω) * Complex.normSq (r σ t) : ℝ) : ℂ) := by
          rw [hnsq_c]; push_cast; ring
  have h2 : starRingEnd ℂ (r σ t) * ((1 / 2 : ℂ) * (Hσ - starRingEnd ℂ Hσ * r σ t ^ 2)) =
      (1 / 2 : ℂ) * (starRingEnd ℂ (r σ t) * Hσ -
        ((Complex.normSq (r σ t) : ℝ) : ℂ) * (starRingEnd ℂ Hσ * r σ t)) := by
    calc
      starRingEnd ℂ (r σ t) * ((1 / 2 : ℂ) * (Hσ - starRingEnd ℂ Hσ * r σ t ^ 2))
        = (1 / 2 : ℂ) * (starRingEnd ℂ (r σ t) * Hσ -
            (starRingEnd ℂ (r σ t) * r σ t) * (starRingEnd ℂ Hσ * r σ t)) := by ring
      _ = (1 / 2 : ℂ) * (starRingEnd ℂ (r σ t) * Hσ -
            ((Complex.normSq (r σ t) : ℝ) : ℂ) * (starRingEnd ℂ Hσ * r σ t)) := by rw [hnsq_c]
  have h3 : (starRingEnd ℂ (r σ t) * Hσ).re = (starRingEnd ℂ Hσ * r σ t).re := by
    rw [← Complex.conj_re, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  rw [mul_add, h1, h2]
  simp [h3]
  ring

/-- Zero-dispersion unit-circle invariance (`nr.tex` line 6): when $\Delta_\sigma = 0$, a
community initialized on the synchronized circle $\|r_\sigma(t_0)\| = 1$ remains on
$\|r_\sigma(t)\| = 1$ for all $t \in [a, b]$. -/
theorem twoCommunityComplexODE_unitCircle_invariant {r : Fin 2 → ℝ → ℂ}
    (ω₀ Δ : Fin 2 → ℝ) (K : Fin 2 → Fin 2 → ℝ) (β Λ Ω : ℝ) (σ : Fin 2)
    (hΔ0 : Δ σ = 0) {a b : ℝ} (hab : a ≤ b)
    (hr_cont : ∀ τ : Fin 2, ContinuousOn (r τ) (Icc a b))
    (hr_ode : ∀ s ∈ Icc a b,
      HasDerivAt (r σ) (twoCommunityComplexODE ω₀ Δ K β Λ Ω (fun τ ↦ r τ s) σ) s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hunit : ‖r σ t₀‖ = 1) :
    ∀ t ∈ Icc a b, ‖r σ t‖ = 1 := by
  let α : ℝ → ℂ := fun s ↦ starRingEnd ℂ (r σ s)
  let H : ℝ → ℂ := fun s ↦ twoCommunityCouplingField K (fun τ ↦ r τ s) β Λ σ
  have hH_cont : ContinuousOn H (Icc a b) := by
    have hH_eq : H = fun s ↦
        (K σ 0 : ℂ) * r 0 s * Complex.exp (-Complex.I * (β : ℂ)) +
          (K σ 1 : ℂ) * r 1 s * Complex.exp (-Complex.I * (β : ℂ)) + (Λ : ℂ) := by
      ext s; simp [H, twoCommunityCouplingField_def, Fin.sum_univ_two]
    rw [hH_eq]
    exact (((continuousOn_const.mul (hr_cont 0)).mul continuousOn_const).add
      ((continuousOn_const.mul (hr_cont 1)).mul continuousOn_const)).add continuousOn_const
  have hα_ode : ∀ s ∈ Icc a b,
      HasDerivAt α (ottAntonsenRiccatiRHS (ω₀ σ) Ω (H s) (α s)) s := by
    intro s hs
    have hd : HasDerivAt α
        (starRingEnd ℂ (twoCommunityComplexODE ω₀ Δ K β Λ Ω (fun τ ↦ r τ s) σ)) s :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s (hr_ode s hs)
    convert hd using 1
    have hred := ottAntonsen_lorentzian_reduces_to_complexODE ω₀ Δ K β Λ Ω (fun τ ↦ r τ s) σ
    dsimp only at hred
    rw [← hred, RingHomCompTriple.comp_apply, RingHom.id_apply, hΔ0]
    simp [ottAntonsenRiccatiRHS_def, α, H]
  have hunit_α : ‖α t₀‖ = 1 := by simp [α, hunit]
  intro t ht
  have hres := ottAntonsen_unitCircle_invariant (ω₀ σ) Ω hab hH_cont hα_ode ht₀ hunit_α t ht
  simpa [α] using hres

/-- Open unit-disk invariance for `twoCommunityComplexODE`: in the zero-dispersion
limit $\Delta_\sigma = 0$, any trajectory initialized inside the open unit disk $\|r_\sigma(t_0)\|
< 1$ remains in $\|r_\sigma(t)\| < 1$ for all $t \in [a, b]$. -/
theorem twoCommunityComplexODE_unitDisk_invariant {r : Fin 2 → ℝ → ℂ}
    (ω₀ Δ : Fin 2 → ℝ) (K : Fin 2 → Fin 2 → ℝ) (β Λ Ω : ℝ) (σ : Fin 2)
    (hΔ0 : Δ σ = 0) {a b : ℝ} (hab : a ≤ b)
    (hr_cont : ∀ τ : Fin 2, ContinuousOn (r τ) (Icc a b))
    (hr_ode : ∀ s ∈ Icc a b,
      HasDerivAt (r σ) (twoCommunityComplexODE ω₀ Δ K β Λ Ω (fun τ ↦ r τ s) σ) s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hdisk : ‖r σ t₀‖ < 1) :
    ∀ t ∈ Icc a b, ‖r σ t‖ < 1 := by
  let α : ℝ → ℂ := fun s ↦ starRingEnd ℂ (r σ s)
  let H : ℝ → ℂ := fun s ↦ twoCommunityCouplingField K (fun τ ↦ r τ s) β Λ σ
  have hH_cont : ContinuousOn H (Icc a b) := by
    have hH_eq : H = fun s ↦
        (K σ 0 : ℂ) * r 0 s * Complex.exp (-Complex.I * (β : ℂ)) +
          (K σ 1 : ℂ) * r 1 s * Complex.exp (-Complex.I * (β : ℂ)) + (Λ : ℂ) := by
      ext s; simp [H, twoCommunityCouplingField_def, Fin.sum_univ_two]
    rw [hH_eq]
    exact (((continuousOn_const.mul (hr_cont 0)).mul continuousOn_const).add
      ((continuousOn_const.mul (hr_cont 1)).mul continuousOn_const)).add continuousOn_const
  have hα_ode : ∀ s ∈ Icc a b,
      HasDerivAt α (ottAntonsenRiccatiRHS (ω₀ σ) Ω (H s) (α s)) s := by
    intro s hs
    have hd : HasDerivAt α
        (starRingEnd ℂ (twoCommunityComplexODE ω₀ Δ K β Λ Ω (fun τ ↦ r τ s) σ)) s :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s (hr_ode s hs)
    convert hd using 1
    have hred := ottAntonsen_lorentzian_reduces_to_complexODE ω₀ Δ K β Λ Ω (fun τ ↦ r τ s) σ
    dsimp only at hred
    rw [← hred, RingHomCompTriple.comp_apply, RingHom.id_apply, hΔ0]
    simp [ottAntonsenRiccatiRHS_def, α, H]
  have hdisk_α : ‖α t₀‖ < 1 := by simpa [α] using hdisk
  intro t ht
  have hres := ottAntonsen_unitDisk_invariant (ω₀ σ) Ω hab hH_cont hα_ode ht₀ hdisk_α t ht
  simpa [α] using hres

/-- Counterexample verifying item 3 of `README.md#formalization-notes` (`oa.tex`, eq. `\label{1f}`,
lines 74–77): at
$r_0 = r_1 = 0$, $\Delta_\sigma = 1$, $\Lambda = 0$, the exact complex ODE gives
`twoCommunityComplexODE = 0`, whereas the misprinted formula gives `1 ≠ 0`. -/
theorem twoCommunityComplexODE_erratum_counterexample (ω₀ : Fin 2 → ℝ)
    (K : Fin 2 → Fin 2 → ℝ) (β Ω : ℝ) (σ : Fin 2) :
    twoCommunityComplexODE ω₀ (fun _ ↦ 1) K β 0 Ω (fun _ ↦ 0) σ = 0 ∧
      ((1 : ℂ) + Complex.I * ((ω₀ σ - Ω : ℝ) : ℂ) * starRingEnd ℂ (0 : ℂ) +
        (1 / 2 : ℂ) * ∑ σ' : Fin 2,
          (((K σ σ' : ℂ) * starRingEnd ℂ (0 : ℂ) * Complex.exp (-Complex.I * (β : ℂ)) + 0) *
            (0 : ℂ) ^ 2 -
          starRingEnd ℂ ((K σ σ' : ℂ) * starRingEnd ℂ (0 : ℂ) *
            Complex.exp (-Complex.I * (β : ℂ)) + 0))) ≠ 0 := by
  simp [twoCommunityComplexODE_def, twoCommunityCouplingField_def]

end Papers.arxiv_2309_12848
