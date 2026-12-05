module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. J. Gutierrez Guillen, E. Aldo Arroyo, P.
   Mardesic, D. Sugny, "Signatures of physical constraints in rotating rigid bodies",
   arXiv:2302.01758 (v1), https://arxiv.org/abs/2302.01758v1, DOI:
   https://doi.org/10.1088/1751-8121/acded5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01758.ParameterDependence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extremal Bounds in the Asymptotic Tennis Racket Regime

This module formalizes the extremal numerical bounds in Section 7 (`\label{sec.parameters}`,
Eqs. (32)–(33)) of G. J. Gutierrez Guillen, E. Aldo Arroyo, P. Mardesic, and D. Sugny,
*Signatures of physical constraints in rotating rigid bodies* (`arXiv:2302.01758v1`):

* Exact closed form at $(\chi, \beta) = (1, 0)$ giving the minimal physical separatrix defect
  $\varepsilon_{0,\min} = \pi - 2\arctan(e^\pi) \in (0.0863, 0.0864)$ and maximal quasi-perfect
  twist $\pi - 2\varepsilon_{0,\min} \in (2.9688, 2.9689)$ (Eq. (32)).
* Existence, uniqueness, and numerical enclosure $\beta \in (0.028, 0.030)$ of the asymptotic
  perfect-TRE parameter at $\chi = 1$ (Eq. (33)).

## Main declarations

* `Papers.arxiv_2302_01758.minSeparatrixTreDefect`,
  `Papers.arxiv_2302_01758.minSeparatrixTreDefect_eq`,
  `Papers.arxiv_2302_01758.minSeparatrixTreDefect_bounds`: Eq. (32).
* `Papers.arxiv_2302_01758.exists_unique_asymptotic_perfect_tre_beta`,
  `Papers.arxiv_2302_01758.asymptotic_perfect_tre_beta_bounds`: Eq. (33).

## Source correspondence

* `file_01_02_23.tex` (`arXiv:2302.01758v1`), Section 7, lines 701–730, Eqs. (32)–(33).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_01758

open Real MeasureTheory intervalIntegral Filter Set
open scoped Topology

/-- Minimal physical separatrix flip defect
$\varepsilon_{0,\min} = \frac{\pi}{2} - \mathrm{am}(\pi \mid 1)$ attained in the limit
$(\chi, \beta) \to (1, 0)$ (Eq. (32)). -/
noncomputable def minSeparatrixTreDefect : ℝ :=
  π / 2 - jacobiAmplitude π 1

/-- Definitional expansion of `minSeparatrixTreDefect`. -/
theorem minSeparatrixTreDefect_def :
    minSeparatrixTreDefect = π / 2 - jacobiAmplitude π 1 :=
  rfl

/-- **Equation (32)**: Closed-form expression
$\varepsilon_{0,\min} = \pi - 2\arctan(e^\pi)$. -/
theorem minSeparatrixTreDefect_eq :
    minSeparatrixTreDefect = π - 2 * arctan (exp π) := by
  rw [minSeparatrixTreDefect_def, jacobiAmplitude_one_eq Real.pi_pos.le]
  ring

/-- Polynomial sandwich bounds $y - y^3/3 \le \arctan y \le y - y^3/3 + y^5/5$ for $y \ge 0$. -/
private lemma arctan_bounds_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    y - y ^ 3 / 3 ≤ arctan y ∧ arctan y ≤ y - y ^ 3 / 3 + y ^ 5 / 5 := by
  have hatan_int : arctan y = ∫ t in (0 : ℝ)..y, 1 / (1 + t ^ 2) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ Real.hasDerivAt_arctan t)
      ((Continuous.div continuous_const (by fun_prop) (fun t ↦ by positivity)).intervalIntegrable
        0 y)
    simp only [arctan_zero, sub_zero] at hftc
    exact hftc.symm
  have hlo_int : ∫ t in (0 : ℝ)..y, (1 - t ^ 2) = y - y ^ 3 / 3 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ by
        refine ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 3)).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, id]
        ring)
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2).intervalIntegrable 0 y)
    simpa using hftc
  have hhi_int : ∫ t in (0 : ℝ)..y, (1 - t ^ 2 + t ^ 4) = y - y ^ 3 / 3 + y ^ 5 / 5 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ by
        refine ((((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 3)).add
          (((hasDerivAt_id t).pow 5).div_const 5))).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, id]
        ring)
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2 + t ^ 4).intervalIntegrable 0 y)
    simpa using hftc
  refine ⟨?_, ?_⟩
  · rw [hatan_int, ← hlo_int]
    refine intervalIntegral.integral_mono_on hy
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2).intervalIntegrable 0 y)
      ((Continuous.div continuous_const (by fun_prop) (fun t ↦ by positivity)).intervalIntegrable
        0 y)
      fun t _ ↦ ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (t ^ 2)]
  · rw [hatan_int, ← hhi_int]
    refine intervalIntegral.integral_mono_on hy
      ((Continuous.div continuous_const (by fun_prop) (fun t ↦ by positivity)).intervalIntegrable
        0 y)
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2 + t ^ 4).intervalIntegrable 0 y)
      fun t _ ↦ ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (t ^ 3)]

/-- Numerical enclosure $23.139 < e^\pi < 23.142$. -/
private lemma exp_pi_bounds : 23.139 < exp π ∧ exp π < 23.142 := by
  have hpi_lo : 3.141592 < π := Real.pi_gt_d6
  have hpi_hi : π < 3.141593 := Real.pi_lt_d6
  have he_lo : 2.7182818283 < exp 1 := Real.exp_one_gt_d9
  have he_hi : exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h3 : exp 3 = exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hsplit : exp π = exp 3 * exp (π - 3) := by
    rw [← Real.exp_add]
    ring_nf
  set δ := π - 3
  have hδ0 : 0 ≤ δ := by unfold δ; linarith
  have hδ1 : δ ≤ 1 := by unfold δ; linarith
  have hexpδ_lo : 1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 ≤ exp δ := by
    have hsum := Real.sum_le_exp_of_nonneg hδ0 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_mul, div_one] at hsum
    linarith
  have hexpδ_hi : exp δ ≤ 1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4 * (5 / 96) := by
    have hbnd := Real.exp_bound (by rw [abs_of_nonneg hδ0]; exact hδ1) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_mul, div_one] at hbnd
    have habs := (abs_sub_le_iff.1 hbnd).1
    rw [abs_of_nonneg hδ0] at habs
    linarith
  have hδ_lo : 0.141592 < δ := by unfold δ; linarith
  have hδ_hi : δ < 0.141593 := by unfold δ; linarith
  have hpoly_lo : 1.152089 < 1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 := by nlinarith [sq_nonneg δ]
  have hpoly_hi : 1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4 * (5 / 96) < 1.152115 := by
    have h1 : δ ^ 2 < 0.141593 ^ 2 := by nlinarith
    have h2 : δ ^ 3 < 0.141593 ^ 3 := by nlinarith [sq_nonneg δ]
    have h3' : δ ^ 4 < 0.141593 ^ 4 := by nlinarith [sq_nonneg δ, sq_nonneg (δ ^ 2)]
    linarith
  have he3_lo : 20.085536 < exp 3 := by
    rw [h3]
    nlinarith [sq_nonneg (exp 1)]
  have he3_hi : exp 3 < 20.085538 := by
    rw [h3]
    nlinarith [sq_nonneg (exp 1)]
  rw [hsplit]
  constructor
  · nlinarith
  · nlinarith

/-- **Equation (32) numerical bounds**: $\varepsilon_{0,\min} \in (0.0863, 0.0864)$ and
$\pi - 2\varepsilon_{0,\min} \in (2.9688, 2.9689)$. -/
theorem minSeparatrixTreDefect_bounds :
    (0.0863 < minSeparatrixTreDefect ∧ minSeparatrixTreDefect < 0.0864) ∧
      (2.9688 < π - 2 * minSeparatrixTreDefect ∧ π - 2 * minSeparatrixTreDefect < 2.9689) := by
  have hexp := exp_pi_bounds
  have hinv_id : π - 2 * arctan (exp π) = 2 * arctan (exp (-π)) := by
    rw [Real.exp_neg, Real.arctan_inv_of_pos (exp_pos π)]
    ring
  rw [minSeparatrixTreDefect_eq, hinv_id]
  set y := exp (-π)
  have hy0 : 0 < y := exp_pos (-π)
  have hy_eq : y = (exp π)⁻¹ := Real.exp_neg π
  have hy_lo : 0.043211 < y := by
    rw [hy_eq, lt_inv_comm₀ (by norm_num) (exp_pos π)]
    linarith
  have hy_hi : y < 0.043218 := by
    rw [hy_eq, inv_lt_comm₀ (exp_pos π) (by norm_num)]
    linarith
  obtain ⟨hat_lo, hat_hi⟩ := arctan_bounds_of_nonneg hy0.le
  have hpoly_lo : 0.043184 < y - y ^ 3 / 3 := by
    have : y ^ 3 < 0.043218 ^ 3 := by nlinarith [sq_nonneg y]
    linarith
  have hpoly_hi : y - y ^ 3 / 3 + y ^ 5 / 5 < 0.043192 := by
    have h3 : 0.043211 ^ 3 < y ^ 3 := by nlinarith [sq_nonneg y]
    have h5 : y ^ 5 < 0.043218 ^ 5 := by nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
    linarith
  have hpi_lo : 3.141592 < π := Real.pi_gt_d6
  have hpi_hi : π < 3.141593 := Real.pi_lt_d6
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### Asymptotic perfect TRE for $\chi = 1$ (Eq. (33)) -/

/-- Rewriting $\frac{1}{\sqrt{1+\beta}} F(\pi/2 \mid \frac{1}{1+\beta})$ as
$\int_0^{\pi/2} \frac{d\theta}{\sqrt{\beta + \sin^2\theta}}$ for $\beta > 0$. -/
private lemma jacobiEllipticF_pi_div_two_div_sqrt_eq {β : ℝ} (hβ : 0 < β) :
    (1 / √(1 + β)) * jacobiEllipticF (π / 2) (1 / (1 + β)) =
      ∫ θ in (0 : ℝ)..(π / 2), 1 / √(β + sin θ ^ 2) := by
  have h1β : 0 < 1 + β := by linarith
  have h1β0 : 1 + β ≠ 0 := h1β.ne'
  have hcos_int : (1 / √(1 + β)) * jacobiEllipticF (π / 2) (1 / (1 + β)) =
      ∫ θ in (0 : ℝ)..(π / 2), 1 / √(β + cos θ ^ 2) := by
    rw [jacobiEllipticF_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hid : β + cos θ ^ 2 = (1 + β) * (1 - 1 / (1 + β) * sin θ ^ 2) := by
      have hsc := sin_sq_add_cos_sq θ
      field_simp
      linarith
    rw [hid, Real.sqrt_mul h1β.le]
    have hsqβ : √(1 + β) ≠ 0 := (Real.sqrt_pos.2 h1β).ne'
    field_simp
  rw [hcos_int]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ 1 / √(β + cos θ ^ 2)) (π / 2) (a := 0) (b := π / 2)
  simp only [sub_self, sub_zero, cos_pi_div_two_sub] at hcomp
  exact hcomp.symm

/-- Strict anti-monotonicity of
$\beta \mapsto \int_0^{\pi/2} \frac{d\theta}{\sqrt{\beta + \sin^2\theta}}$ on $(0, \infty)$. -/
private lemma strictAntiOn_asymptotic_elliptic_integral :
    StrictAntiOn (fun β : ℝ ↦ ∫ θ in (0 : ℝ)..(π / 2), 1 / √(β + sin θ ^ 2)) (Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hβ₁0 : 0 < β₁ := hβ₁
  have hβ₂0 : 0 < β₂ := hβ₂
  have hcont1 : ContinuousOn (fun θ : ℝ ↦ 1 / √(β₁ + sin θ ^ 2)) (Icc 0 (π / 2)) := by
    refine ContinuousOn.div continuousOn_const (ContinuousOn.sqrt (by fun_prop)) fun θ _ ↦ ?_
    have : 0 < β₁ + sin θ ^ 2 := by positivity
    exact (Real.sqrt_pos.2 this).ne'
  have hcont2 : ContinuousOn (fun θ : ℝ ↦ 1 / √(β₂ + sin θ ^ 2)) (Icc 0 (π / 2)) := by
    refine ContinuousOn.div continuousOn_const (ContinuousOn.sqrt (by fun_prop)) fun θ _ ↦ ?_
    have : 0 < β₂ + sin θ ^ 2 := by positivity
    exact (Real.sqrt_pos.2 this).ne'
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.pi_div_two_pos hcont2 hcont1 (fun θ _ ↦ ?_)
    ⟨0, ⟨le_rfl, Real.pi_div_two_pos.le⟩, ?_⟩
  · have hpos1 : 0 < β₁ + sin θ ^ 2 := by positivity
    refine div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 hpos1) (Real.sqrt_le_sqrt ?_)
    linarith
  · simp only [sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact div_lt_div_of_pos_left zero_lt_one (Real.sqrt_pos.2 hβ₁0) (Real.sqrt_lt_sqrt hβ₁0.le hlt)

/-- Continuity of $\beta \mapsto \int_0^{\pi/2} \frac{d\theta}{\sqrt{\beta + \sin^2\theta}}$
on $(0, \infty)$. -/
private lemma continuousOn_asymptotic_elliptic_integral :
    ContinuousOn (fun β : ℝ ↦ ∫ θ in (0 : ℝ)..(π / 2), 1 / √(β + sin θ ^ 2)) (Ioi 0) := by
  intro β₀ hβ₀
  have hβ₀0 : 0 < β₀ := hβ₀
  have hnhds : Ioi (β₀ / 2) ∈ 𝓝 β₀ := Ioi_mem_nhds (by linarith)
  have hdom : IntervalIntegrable (fun _ : ℝ ↦ 1 / √(β₀ / 2)) volume 0 (π / 2) :=
    intervalIntegrable_const
  have hlim : ContinuousAt (fun β : ℝ ↦ ∫ θ in (0 : ℝ)..(π / 2), 1 / √(β + sin θ ^ 2)) β₀ := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ 1 / √(β₀ / 2)) ?_ ?_ hdom ?_
    · filter_upwards [hnhds] with β hβ
      rw [mem_Ioi] at hβ
      refine Continuous.aestronglyMeasurable ?_
      refine Continuous.div continuous_const (Continuous.sqrt (by fun_prop)) fun θ ↦ ?_
      have : 0 < β + sin θ ^ 2 := by linarith [sq_nonneg (sin θ)]
      exact (Real.sqrt_pos.2 this).ne'
    · filter_upwards [hnhds] with β hβ
      rw [mem_Ioi] at hβ
      refine Filter.Eventually.of_forall fun θ _ ↦ ?_
      have hpos : 0 < β + sin θ ^ 2 := by linarith [sq_nonneg (sin θ)]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 (by positivity))
        (Real.sqrt_le_sqrt ?_)
      linarith [sq_nonneg (sin θ)]
    · refine Filter.Eventually.of_forall fun θ _ ↦ ?_
      have hpos : 0 < β₀ + sin θ ^ 2 := by positivity
      have hrad : Continuous (fun β : ℝ ↦ √(β + sin θ ^ 2)) := by fun_prop
      exact tendsto_const_nhds.div (hrad.tendsto β₀) (Real.sqrt_pos.2 hpos).ne'
  exact hlim.continuousWithinAt

/-- Exact antiderivative evaluation for $\int_a^b \frac{d\theta}{\sqrt{\beta + (p + q\theta)^2}}$
when $\beta > 0$ and $q > 0$. -/
private lemma integral_one_div_sqrt_add_linear_sq {β p q a b : ℝ} (hβ : 0 < β) (hq : 0 < q) :
    ∫ θ in a..b, 1 / √(β + (p + q * θ) ^ 2) =
      (1 / q) * Real.log
        ((p + q * b + √(β + (p + q * b) ^ 2)) / (p + q * a + √(β + (p + q * a) ^ 2))) := by
  have hpos_arg : ∀ x : ℝ, 0 < p + q * x + √(β + (p + q * x) ^ 2) := by
    intro x
    set u := p + q * x
    have hlt : |u| < √(β + u ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
    linarith [neg_abs_le u]
  have hderiv : ∀ θ ∈ uIcc a b,
      HasDerivAt (fun t ↦ (1 / q) * Real.log (p + q * t + √(β + (p + q * t) ^ 2)))
        (1 / √(β + (p + q * θ) ^ 2)) θ := by
    intro θ _
    set u := p + q * θ
    set s := √(β + u ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hs0 : s ≠ 0 := hs_pos.ne'
    have hu' : HasDerivAt (fun t ↦ p + q * t) q θ := by
      refine ((hasDerivAt_const θ p).add ((hasDerivAt_id θ).const_mul q)).congr_deriv ?_
      simp
    have hrad' : HasDerivAt (fun t ↦ β + (p + q * t) ^ 2) (2 * u * q) θ := by
      refine ((hasDerivAt_const θ β).add ((hu'.pow 2))).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have hs' : HasDerivAt (fun t ↦ √(β + (p + q * t) ^ 2)) ((2 * u * q) / (2 * s)) θ :=
      hrad'.sqrt (by positivity)
    have hsum' : HasDerivAt (fun t ↦ p + q * t + √(β + (p + q * t) ^ 2))
        (q + (2 * u * q) / (2 * s)) θ := hu'.add hs'
    refine ((hsum'.log (hpos_arg θ).ne').const_mul (1 / q)).congr_deriv ?_
    have hq0 : q ≠ 0 := hq.ne'
    have harg0 : p + q * θ + √(β + (p + q * θ) ^ 2) ≠ 0 := (hpos_arg θ).ne'
    have hs0' : √(β + (p + q * θ) ^ 2) ≠ 0 := hs0
    field_simp
    ring
  have hint : IntervalIntegrable (fun θ : ℝ ↦ 1 / √(β + (p + q * θ) ^ 2)) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    refine Continuous.div continuous_const (Continuous.sqrt (by fun_prop)) fun θ ↦ ?_
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc, ← mul_sub, ← Real.log_div (hpos_arg b).ne' (hpos_arg a).ne']

/-- Tangent upper bound $\sin \theta \le \sin \alpha + \cos \alpha \cdot (\theta - \alpha)$ for
$\alpha, \theta \in [0, \pi]$. -/
private lemma sin_le_tangent {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ π) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ π) :
    sin θ ≤ sin α + cos α * (θ - α) := by
  set f : ℝ → ℝ := fun t ↦ sin α + cos α * (t - α) - sin t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (cos α - cos t) t := by
    intro t
    refine (((hasDerivAt_const t (sin α)).add
      (((hasDerivAt_id t).sub (hasDerivAt_const t α)).const_mul (cos α))).sub
      (hasDerivAt_sin t)).congr_deriv ?_
    simp
  have hfα : f α = 0 := by unfold f; ring
  rcases le_or_gt α θ with hle | hgt
  · have hmono : MonotoneOn f (Icc α θ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc α θ) (by unfold f; fun_prop)
        (fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hf_deriv t).deriv]
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hα0 (ht.2.le.trans hθ1) ht.1.le
      linarith
    have h0 := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    unfold f at h0
    linarith [hfα]
  · have hanti : AntitoneOn f (Icc θ α) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc θ α) (by unfold f; fun_prop)
        (fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hf_deriv t).deriv]
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (hθ0.trans ht.1.le) hα1 ht.2.le
      linarith
    have h0 := hanti ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le
    unfold f at h0
    linarith [hfα]

/-- Secant lower bound $\sin a + \frac{\sin b - \sin a}{b - a}(\theta - a) \le \sin \theta$ for
$0 \le a < b \le \pi$ and $\theta \in [a, b]$. -/
private lemma secant_le_sin {a b θ : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ π)
    (hθa : a ≤ θ) (hθb : θ ≤ b) :
    sin a + ((sin b - sin a) / (b - a)) * (θ - a) ≤ sin θ := by
  rcases eq_or_lt_of_le hθa with rfl | hlt_a
  · simp
  rcases eq_or_lt_of_le hθb with rfl | hlt_b
  · have hba : θ - a ≠ 0 := (sub_pos.2 hab).ne'
    field_simp
    ring_nf
    exact le_rfl
  by_contra hlt
  push Not at hlt
  have h1 : (sin θ - sin a) / (θ - a) < (sin b - sin a) / (b - a) := by
    rw [div_lt_div_iff₀ (sub_pos.2 hlt_a) (sub_pos.2 hab)]
    rw [← sub_lt_iff_lt_add', ← div_lt_iff₀ (sub_pos.2 hlt_a),
      div_lt_div_iff₀ (sub_pos.2 hlt_a) (sub_pos.2 hab)] at hlt
    exact hlt
  have h2 : (sin b - sin a) / (b - a) < (sin b - sin θ) / (b - θ) := by
    rw [div_lt_div_iff₀ (sub_pos.2 hab) (sub_pos.2 hlt_b)]
    rw [div_lt_div_iff₀ (sub_pos.2 hlt_a) (sub_pos.2 hab)] at h1
    nlinarith
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope sin (fun x ↦ cos x)
    hlt_a (fun x _ ↦ (Real.hasDerivAt_sin x).continuousAt.continuousWithinAt)
    (fun x _ ↦ Real.hasDerivAt_sin x)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope sin (fun x ↦ cos x)
    hlt_b (fun x _ ↦ (Real.hasDerivAt_sin x).continuousAt.continuousWithinAt)
    (fun x _ ↦ Real.hasDerivAt_sin x)
  have hcos_anti : cos c₂ ≤ cos c₁ := Real.cos_le_cos_of_nonneg_of_le_pi
    (ha0.trans hc₁.1.le) (hc₂.2.le.trans hb1) (hc₁.2.trans hc₂.1).le
  linarith

/-- Odd-power series bounds for $\ln(A / B)$ when $0 < B \le A$:
with $t = \frac{A - B}{A + B} \in [0, 1)$,
$2(t + t^3/3 + t^5/5 + t^7/7) \le \ln(A / B) \le 2(t + t^3/3 + t^5/5 + t^7/(7(1 - t^2)))$. -/
private lemma log_div_bounds {A B : ℝ} (hB : 0 < B) (hBA : B ≤ A) :
    let t := (A - B) / (A + B)
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) ≤ Real.log (A / B) ∧
      Real.log (A / B) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) := by
  intro t
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hBA) (by linarith)
  have ht1 : t < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have hlog_eq : Real.log (A / B) = Real.log (1 + t) - Real.log (1 - t) := by
    rw [← Real.log_div (by linarith) h1t.ne']
    congr 1
    have hAB0 : A + B ≠ 0 := by linarith
    have hB0 : B ≠ 0 := hB.ne'
    have h2B0 : 2 * B ≠ 0 := by positivity
    symm
    calc (1 + t) / (1 - t)
        = (1 + (A - B) / (A + B)) / (1 - (A - B) / (A + B)) := rfl
      _ = ((A + B + (A - B)) / (A + B)) / ((A + B - (A - B)) / (A + B)) := by
          congr 1 <;> field_simp
      _ = (2 * A) / (2 * B) := by
          rw [div_div_div_cancel_right₀ hAB0]
          ring_nf
      _ = A / B := mul_div_mul_left A B two_ne_zero
  have hlog_int : Real.log (1 + t) - Real.log (1 - t) =
      ∫ s in (0 : ℝ)..t, (2 / (1 - s ^ 2)) := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun x ↦ Real.log (1 + x) - Real.log (1 - x)) (2 / (1 - s ^ 2)) s := by
      intro s hs
      rw [uIcc_of_le ht0] at hs
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 ht1
      have h1s : 1 - s ≠ 0 := (sub_pos.2 hs1).ne'
      have h1ps : 1 + s ≠ 0 := by linarith [hs.1]
      have h1s2 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs1]
      have hd1 : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + s)) s :=
        ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s) |>.congr_deriv (by ring)).log h1ps
      have hd2 : HasDerivAt (fun x ↦ Real.log (1 - x)) ((-1) / (1 - s)) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s) |>.congr_deriv (by ring)).log h1s
      refine (hd1.sub hd2).congr_deriv ?_
      field_simp
      linarith
    have hint : IntervalIntegrable (fun s : ℝ ↦ 2 / (1 - s ^ 2)) volume 0 t := by
      refine ContinuousOn.intervalIntegrable_of_Icc ht0 ?_
      refine ContinuousOn.div continuousOn_const (by fun_prop) fun s hs ↦ ?_
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 ht1
      nlinarith [hs.1, hs1]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [add_zero, sub_zero, Real.log_one, sub_self] at hftc
    exact hftc.symm
  have hlo_int : ∫ s in (0 : ℝ)..t, 2 * (1 + s ^ 2 + s ^ 4 + s ^ 6) =
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ by
        refine (((((hasDerivAt_id s).add (((hasDerivAt_id s).pow 3).div_const 3)).add
          (((hasDerivAt_id s).pow 5).div_const 5)).add
          (((hasDerivAt_id s).pow 7).div_const 7)).const_mul 2).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, id]
        ring)
      ((by fun_prop : Continuous fun s : ℝ ↦
        2 * (1 + s ^ 2 + s ^ 4 + s ^ 6)).intervalIntegrable 0 t)
    simpa using hftc
  have hhi_int : ∫ s in (0 : ℝ)..t, 2 * (1 + s ^ 2 + s ^ 4 + s ^ 6 / (1 - t ^ 2)) =
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ by
        refine (((((hasDerivAt_id s).add (((hasDerivAt_id s).pow 3).div_const 3)).add
          (((hasDerivAt_id s).pow 5).div_const 5)).add
          ((((hasDerivAt_id s).pow 7).div_const 7).div_const (1 - t ^ 2))).const_mul 2).congr_deriv
          ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, id]
        ring)
      ((by fun_prop : Continuous fun s : ℝ ↦
        2 * (1 + s ^ 2 + s ^ 4 + s ^ 6 / (1 - t ^ 2))).intervalIntegrable 0 t)
    simpa [div_div] using hftc
  have hint_mid : IntervalIntegrable (fun s : ℝ ↦ 2 / (1 - s ^ 2)) volume 0 t := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht0 ?_
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun s hs ↦ ?_
    have hs1 : s < 1 := lt_of_le_of_lt hs.2 ht1
    nlinarith [hs.1, hs1]
  rw [hlog_eq, hlog_int, ← hlo_int, ← hhi_int]
  refine ⟨?_, ?_⟩
  · refine intervalIntegral.integral_mono_on ht0
      ((by fun_prop : Continuous fun s : ℝ ↦
        2 * (1 + s ^ 2 + s ^ 4 + s ^ 6)).intervalIntegrable 0 t)
      hint_mid fun s hs ↦ ?_
    have hs1 : s < 1 := lt_of_le_of_lt hs.2 ht1
    have h1s2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs1]
    rw [le_div_iff₀ h1s2]
    nlinarith [sq_nonneg (s ^ 4)]
  · refine intervalIntegral.integral_mono_on ht0 hint_mid
      ((by fun_prop : Continuous fun s : ℝ ↦
        2 * (1 + s ^ 2 + s ^ 4 + s ^ 6 / (1 - t ^ 2))).intervalIntegrable 0 t)
      fun s hs ↦ ?_
    have hs1 : s < 1 := lt_of_le_of_lt hs.2 ht1
    have h1s2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs1]
    have hs_le : s ^ 2 ≤ t ^ 2 := by nlinarith [hs.1, hs.2]
    have h1s2_ge : 1 - t ^ 2 ≤ 1 - s ^ 2 := by linarith
    rw [div_le_iff₀ h1s2]
    have h1 : 2 * (1 + s ^ 2 + s ^ 4) * (1 - s ^ 2) = 2 * (1 - s ^ 6) := by ring
    have h2 : s ^ 6 / (1 - t ^ 2) * (1 - s ^ 2) ≥ s ^ 6 := by
      rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ h1t2]
      nlinarith [sq_nonneg (s ^ 3)]
    nlinarith

/-- Splitting $\int_a^c \frac{d\theta}{\sqrt{\beta + \sin^2\theta}}$ at $b$ for $\beta > 0$. -/
private lemma integral_split_elliptic {β : ℝ} (hβ : 0 < β) (a b c : ℝ) :
    ∫ θ in a..c, 1 / √(β + sin θ ^ 2) =
      (∫ θ in a..b, 1 / √(β + sin θ ^ 2)) + ∫ θ in b..c, 1 / √(β + sin θ ^ 2) := by
  have hcont : Continuous (fun θ : ℝ ↦ 1 / √(β + sin θ ^ 2)) :=
    Continuous.div continuous_const (Continuous.sqrt (by fun_prop))
      (fun θ ↦ (Real.sqrt_pos.2 (by positivity)).ne')
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a b) (hcont.intervalIntegrable b c)).symm

/-- Lower bound helper for a linear upper bound `sin θ ≤ p + q * θ` on `[a, b]`. -/
private lemma lower_bound_linear_piece (p q : ℝ) {β a b lo : ℝ} (hβ : 0 < β) (hq : 0 < q)
    (hab : a ≤ b) (hsin : ∀ θ ∈ Icc a b, sin θ ≤ p + q * θ)
    (hsin0 : ∀ θ ∈ Icc a b, 0 ≤ sin θ)
    (hlo : lo < (1 / q) * Real.log
      ((p + q * b + √(β + (p + q * b) ^ 2)) / (p + q * a + √(β + (p + q * a) ^ 2)))) :
    lo < ∫ θ in a..b, 1 / √(β + sin θ ^ 2) := by
  have hcont_f : Continuous (fun θ : ℝ ↦ 1 / √(β + sin θ ^ 2)) :=
    Continuous.div continuous_const (Continuous.sqrt (by fun_prop))
      (fun θ ↦ (Real.sqrt_pos.2 (by positivity)).ne')
  have hmono : ∫ θ in a..b, 1 / √(β + (p + q * θ) ^ 2) ≤
      ∫ θ in a..b, 1 / √(β + sin θ ^ 2) := by
    refine intervalIntegral.integral_mono_on hab
      ((Continuous.div continuous_const (Continuous.sqrt (by fun_prop))
        (fun _ ↦ (Real.sqrt_pos.2 (by positivity)).ne')).intervalIntegrable a b)
      (hcont_f.intervalIntegrable a b) fun θ hθ ↦ ?_
    have hs1 := hsin θ hθ
    have hs0 := hsin0 θ hθ
    refine div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 (by positivity))
      (Real.sqrt_le_sqrt ?_)
    nlinarith
  rw [integral_one_div_sqrt_add_linear_sq hβ hq] at hmono
  linarith

/-- Upper bound helper for a linear lower bound `p + q * θ ≤ sin θ` on `[a, b]`. -/
private lemma upper_bound_linear_piece (p q : ℝ) {β a b hi : ℝ} (hβ : 0 < β) (hq : 0 < q)
    (hab : a ≤ b) (hsin : ∀ θ ∈ Icc a b, p + q * θ ≤ sin θ)
    (hlin0 : ∀ θ ∈ Icc a b, 0 ≤ p + q * θ)
    (hhi : (1 / q) * Real.log
      ((p + q * b + √(β + (p + q * b) ^ 2)) / (p + q * a + √(β + (p + q * a) ^ 2))) < hi) :
    ∫ θ in a..b, 1 / √(β + sin θ ^ 2) < hi := by
  have hcont_f : Continuous (fun θ : ℝ ↦ 1 / √(β + sin θ ^ 2)) :=
    Continuous.div continuous_const (Continuous.sqrt (by fun_prop))
      (fun θ ↦ (Real.sqrt_pos.2 (by positivity)).ne')
  have hmono : ∫ θ in a..b, 1 / √(β + sin θ ^ 2) ≤
      ∫ θ in a..b, 1 / √(β + (p + q * θ) ^ 2) := by
    refine intervalIntegral.integral_mono_on hab
      (hcont_f.intervalIntegrable a b)
      ((Continuous.div continuous_const (Continuous.sqrt (by fun_prop))
        (fun _ ↦ (Real.sqrt_pos.2 (by positivity)).ne')).intervalIntegrable a b)
      fun θ hθ ↦ ?_
    have hs1 := hsin θ hθ
    have hl0 := hlin0 θ hθ
    refine div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 (by positivity))
      (Real.sqrt_le_sqrt ?_)
    nlinarith
  rw [integral_one_div_sqrt_add_linear_sq hβ hq] at hmono
  linarith

/-- Lower bound on $[0, \pi/6]$ for $\beta = 0.028$. -/
private lemma pi_lt_at_0028_part12 :
    0.7185 + 0.5118 + 0.6345 < ∫ θ in (0 : ℝ)..(π / 6), 1 / √(0.028 + sin θ ^ 2) := by
  have hpi_lo : 3.141592 < π := Real.pi_gt_d6
  have hpi_hi : π < 3.141593 := Real.pi_lt_d6
  have hβ : (0 : ℝ) < 0.028 := by norm_num
  have ht01 : (0 : ℝ) ≤ π / 24 := by linarith
  have ht12 : π / 24 ≤ π / 12 := by linarith
  have ht23 : π / 12 ≤ π / 6 := by linarith
  have hsin_pi24_hi : sin (π / 24) ≤ π / 24 := by
    have h := sin_le_tangent le_rfl Real.pi_pos.le ht01 (by linarith)
    simpa using h
  have hsin_pi24_lo : 1 / 8 ≤ sin (π / 24) := by
    have h := secant_le_sin le_rfl (by positivity : (0 : ℝ) < π / 6) (by linarith)
      ht01 (by linarith)
    rw [Real.sin_zero, Real.sin_pi_div_six] at h
    have heq : (0 : ℝ) + (1 / 2 - 0) / (π / 6 - 0) * (π / 24 - 0) = 1 / 8 := by
      have hpi0 : π ≠ 0 := Real.pi_pos.ne'; field_simp; ring
    linarith
  have hcos_pi24_hi : cos (π / 24) ≤ 0.99216 := by
    have hcos_nn : 0 ≤ cos (π / 24) :=
      cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hsq : cos (π / 24) ^ 2 ≤ 63 / 64 := by
      have := Real.sin_sq_add_cos_sq (π / 24)
      nlinarith
    nlinarith
  have hsin_pi12_hi : sin (π / 12) ≤ 0.26078 := by
    have h := sin_le_tangent ht01 (by linarith) (ht01.trans ht12) (by linarith)
    have h1 : π / 24 - 0 < 0.13090 := by linarith
    have h2 : 0 ≤ π / 12 - π / 24 := by linarith
    nlinarith
  have hsin_pi12_lo : 1 / 4 ≤ sin (π / 12) := by
    have h := secant_le_sin le_rfl (by positivity : (0 : ℝ) < π / 6) (by linarith)
      (ht01.trans ht12) (by linarith)
    rw [Real.sin_zero, Real.sin_pi_div_six] at h
    have heq : (0 : ℝ) + (1 / 2 - 0) / (π / 6 - 0) * (π / 12 - 0) = 1 / 4 := by
      have hpi0 : π ≠ 0 := Real.pi_pos.ne'; field_simp; ring
    linarith
  have hcos_pi12_hi : cos (π / 12) ≤ 0.96825 := by
    have hcos_nn : 0 ≤ cos (π / 12) :=
      cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hsq : cos (π / 12) ^ 2 ≤ 15 / 16 := by
      have := Real.sin_sq_add_cos_sq (π / 12)
      nlinarith
    nlinarith
  have hI1 : 0.7185 < ∫ θ in (0 : ℝ)..(π / 24), 1 / √(0.028 + sin θ ^ 2) := by
    refine lower_bound_linear_piece 0 1 hβ zero_lt_one ht01
      (fun θ hθ ↦ by
        have h := sin_le_tangent le_rfl Real.pi_pos.le hθ.1 (hθ.2.trans (by linarith))
        simpa using h)
      (fun θ hθ ↦ sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (by linarith))) ?_
    simp only [one_mul, mul_zero, add_zero, zero_add]
    have hB_hi : √0.028 < 0.16734 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hA_lo : 0.34334 < π / 24 + √(0.028 + (π / 24) ^ 2) := by
      have hs : 0.212445 < √(0.028 + (π / 24) ^ 2) := by
        rw [Real.lt_sqrt (by norm_num)]; nlinarith
      linarith
    have hB_eq : √(0.028 + 0 ^ 2) = √0.028 := by ring_nf
    rw [hB_eq]
    have hlog_mono : Real.log (0.34334 / 0.16734) ≤
        Real.log ((π / 24 + √(0.028 + (π / 24) ^ 2)) / √0.028) :=
      Real.log_le_log (by norm_num)
        (div_le_div₀ (by positivity) hA_lo.le (Real.sqrt_pos.2 hβ) hB_hi.le)
    norm_num at hlog_mono
    have hlb := (log_div_bounds (A := 0.34334) (B := 0.16734) (by norm_num) (by norm_num)).1
    norm_num at hlb
    have hlb' : (0.7186 : ℝ) ≤ Real.log (17167 / 8367) := by linarith only [hlb]
    norm_num at hlb' ⊢
    linarith only [hlog_mono, hlb']
  have hI2 : 0.5118 < ∫ θ in (π / 24)..(π / 12), 1 / √(0.028 + sin θ ^ 2) := by
    have hq : (0 : ℝ) < 0.99216 := by norm_num
    refine lower_bound_linear_piece (0.00784 * (π / 24)) 0.99216 hβ hq ht12
      (fun θ hθ ↦ by
        have h := sin_le_tangent ht01 (by linarith)
          (ht01.trans hθ.1) (hθ.2.trans (by linarith))
        have hsub : 0 ≤ θ - π / 24 := sub_nonneg.2 hθ.1
        nlinarith)
      (fun θ hθ ↦ sin_nonneg_of_nonneg_of_le_pi (ht01.trans hθ.1) (hθ.2.trans (by linarith))) ?_
    have hu1 : 0.00784 * (π / 24) + 0.99216 * (π / 24) = π / 24 := by ring
    have hu2 : 0.00784 * (π / 24) + 0.99216 * (π / 12) = 1.99216 * (π / 24) := by ring
    rw [hu1, hu2]
    have hB_hi : π / 24 + √(0.028 + (π / 24) ^ 2) < 0.34336 := by
      have hs : √(0.028 + (π / 24) ^ 2) < 0.21246 := by
        rw [Real.sqrt_lt' (by norm_num)]; nlinarith
      linarith
    have hA_lo : 0.57061 < 1.99216 * (π / 24) + √(0.028 + (1.99216 * (π / 24)) ^ 2) := by
      have hs : 0.30984 < √(0.028 + (1.99216 * (π / 24)) ^ 2) := by
        rw [Real.lt_sqrt (by norm_num)]; nlinarith
      linarith
    have hlog_mono : Real.log (0.57061 / 0.34336) ≤
        Real.log ((1.99216 * (π / 24) + √(0.028 + (1.99216 * (π / 24)) ^ 2)) /
          (π / 24 + √(0.028 + (π / 24) ^ 2))) :=
      Real.log_le_log (by norm_num)
        (div_le_div₀ (by positivity) hA_lo.le (by positivity) hB_hi.le)
    norm_num at hlog_mono
    have hlb := (log_div_bounds (A := 0.57061) (B := 0.34336) (by norm_num) (by norm_num)).1
    norm_num at hlb
    have hlb' : (0.5078 : ℝ) ≤ Real.log (57061 / 34336) := by linarith only [hlb]
    norm_num at hlb' ⊢
    linarith only [hlog_mono, hlb']
  have hI3 : 0.6345 < ∫ θ in (π / 12)..(π / 6), 1 / √(0.028 + sin θ ^ 2) := by
    have hq : (0 : ℝ) < 0.96825 := by norm_num
    refine lower_bound_linear_piece (0.26078 - 0.96825 * (π / 12)) 0.96825 hβ hq ht23
      (fun θ hθ ↦ by
        have h := sin_le_tangent (ht01.trans ht12) (by linarith)
          ((ht01.trans ht12).trans hθ.1) (hθ.2.trans (by linarith))
        have hsub : 0 ≤ θ - π / 12 := sub_nonneg.2 hθ.1
        nlinarith)
      (fun θ hθ ↦ sin_nonneg_of_nonneg_of_le_pi
        ((ht01.trans ht12).trans hθ.1) (hθ.2.trans (by linarith))) ?_
    have hu1 : (0.26078 - 0.96825 * (π / 12)) + 0.96825 * (π / 12) = 0.26078 := by ring
    have hu2 : (0.26078 - 0.96825 * (π / 12)) + 0.96825 * (π / 6) =
        0.26078 + 0.96825 * (π / 12) := by ring
    rw [hu1, hu2]
    have hB_hi : (0.26078 : ℝ) + √(0.028 + 0.26078 ^ 2) < 0.57064 := by
      have hs : √(0.028 + (0.26078 : ℝ) ^ 2) < 0.30986 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hA_lo : 1.05506 < (0.26078 + 0.96825 * (π / 12)) +
        √(0.028 + (0.26078 + 0.96825 * (π / 12)) ^ 2) := by
      have hs : 0.54080 < √(0.028 + (0.26078 + 0.96825 * (π / 12)) ^ 2) := by
        rw [Real.lt_sqrt (by norm_num)]; nlinarith
      linarith
    have hlog_mono : Real.log (1.05506 / 0.57064) ≤
        Real.log (((0.26078 + 0.96825 * (π / 12)) +
          √(0.028 + (0.26078 + 0.96825 * (π / 12)) ^ 2)) /
          (0.26078 + √(0.028 + 0.26078 ^ 2))) :=
      Real.log_le_log (by norm_num)
        (div_le_div₀ (by positivity) hA_lo.le (by positivity) hB_hi.le)
    norm_num at hlog_mono
    have hlb := (log_div_bounds (A := 1.05506) (B := 0.57064) (by norm_num) (by norm_num)).1
    norm_num at hlb
    have hlb' : (0.6145 : ℝ) ≤ Real.log (52753 / 28532) := by linarith only [hlb]
    norm_num at hlb' ⊢
    linarith only [hlog_mono, hlb']
  rw [integral_split_elliptic hβ 0 (π / 24) (π / 6),
    integral_split_elliptic hβ (π / 24) (π / 12) (π / 6)]
  linarith

/-- Lower bound on $[\pi/6, \pi/2]$ for $\beta = 0.028$. -/
private lemma pi_lt_at_0028_part345 :
    0.2257 + 0.3609 + 0.1532 + 0.27895 + 0.2581 <
      ∫ θ in (π / 6)..(π / 2), 1 / √(0.028 + sin θ ^ 2) := by
  have hpi_lo : 3.141592 < π := Real.pi_gt_d6
  have hpi_hi : π < 3.141593 := Real.pi_lt_d6
  have hs2_lo : 1.41421 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : √2 < 1.41422 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3_lo : 1.73205 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_hi : √3 < 1.73206 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hβ : (0 : ℝ) < 0.028 := by norm_num
  have ht12 : π / 6 ≤ 5 * π / 24 := by linarith only [Real.pi_pos]
  have ht23 : 5 * π / 24 ≤ 7 * π / 24 := by linarith only [Real.pi_pos]
  have ht34 : 7 * π / 24 ≤ π / 3 := by linarith only [Real.pi_pos]
  have ht4a : π / 3 ≤ 3 * π / 8 := by linarith only [Real.pi_pos]
  have ht4b : 3 * π / 8 ≤ 5 * π / 12 := by linarith only [Real.pi_pos]
  have ht56 : 5 * π / 12 ≤ π / 2 := by linarith only [Real.pi_pos]
  have hI1 : 0.2257 < ∫ θ in (π / 6)..(5 * π / 24), 1 / √(0.028 + sin θ ^ 2) := by
    refine lower_bound_linear_piece (1 / 2 - (√3 / 2) * (π / 6)) (√3 / 2) hβ (by positivity) ht12
      (fun θ hθ ↦ by
        have h := sin_le_tangent (by positivity : (0 : ℝ) ≤ π / 6) (by linarith only [Real.pi_pos])
          ((by linarith only [Real.pi_pos] : (0 : ℝ) ≤ π / 6).trans hθ.1)
          (hθ.2.trans (by linarith only [Real.pi_pos]))
        rw [Real.sin_pi_div_six, Real.cos_pi_div_six] at h
        have hlin : (1 : ℝ) / 2 + √3 / 2 * (θ - π / 6) =
            (1 / 2 - (√3 / 2) * (π / 6)) + (√3 / 2) * θ := by ring
        rw [hlin] at h; exact h)
      (fun θ hθ ↦ sin_nonneg_of_nonneg_of_le_pi
        ((by linarith only [Real.pi_pos] : (0 : ℝ) ≤ π / 6).trans hθ.1)
        (hθ.2.trans (by linarith only [Real.pi_pos]))) ?_
    have hu1 : (1 / 2 - (√3 / 2) * (π / 6)) + (√3 / 2) * (π / 6) = 1 / 2 := by ring
    have hu2 : (1 / 2 - (√3 / 2) * (π / 6)) + (√3 / 2) * (5 * π / 24) =
        1 / 2 + (√3 / 2) * (π / 24) := by ring
    rw [hu1, hu2]
    have hB_hi : (1 : ℝ) / 2 + √(0.028 + (1 / 2) ^ 2) < 1.02726 := by
      have hs : √(0.028 + ((1 : ℝ) / 2) ^ 2) < 0.52726 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith only [hs]
    have hA_lo : 1.24913 < (1 / 2 + (√3 / 2) * (π / 24)) +
        √(0.028 + (1 / 2 + (√3 / 2) * (π / 24)) ^ 2) := by
      have hu_lo : (0.61336 : ℝ) < 1 / 2 + (√3 / 2) * (π / 24) := by
        nlinarith only [hpi_lo, hs3_lo]
      have hs : 0.63577 < √(0.028 + (1 / 2 + (√3 / 2) * (π / 24)) ^ 2) := by
        rw [Real.lt_sqrt (by norm_num)]; nlinarith only [hu_lo]
      linarith only [hu_lo, hs]
    have hlog_mono : Real.log (1.24913 / 1.02726) ≤
        Real.log (((1 / 2 + (√3 / 2) * (π / 24)) +
          √(0.028 + (1 / 2 + (√3 / 2) * (π / 24)) ^ 2)) /
          (1 / 2 + √(0.028 + (1 / 2) ^ 2))) :=
      Real.log_le_log (by norm_num)
        (div_le_div₀ (by positivity) hA_lo.le (by positivity) hB_hi.le)
    norm_num at hlog_mono
    have hlb := (log_div_bounds (A := 1.24913) (B := 1.02726) (by norm_num) (by norm_num)).1
    norm_num at hlb
    have hlb' : (0.1955 : ℝ) ≤ Real.log (124913 / 102726) := by linarith only [hlb]
    have h1q : 1.15469 < 1 / (√3 / 2) := by
      rw [one_div_div, lt_div_iff₀ (by positivity)]; linarith only [hs3_hi]
    norm_num at hlb' h1q ⊢
    nlinarith only [hlog_mono, hlb', h1q]
  have hI2 : 0.3609 < ∫ θ in (5 * π / 24)..(7 * π / 24), 1 / √(0.028 + sin θ ^ 2) := by
    refine lower_bound_linear_piece (√2 / 2 - (√2 / 2) * (π / 4)) (√2 / 2) hβ (by positivity) ht23
      (fun θ hθ ↦ by
        have h := sin_le_tangent (by positivity : (0 : ℝ) ≤ π / 4) (by linarith only [Real.pi_pos])
          ((by linarith only [Real.pi_pos] : (0 : ℝ) ≤ 5 * π / 24).trans hθ.1)
          (hθ.2.trans (by linarith only [Real.pi_pos]))
        rw [Real.sin_pi_div_four, Real.cos_pi_div_four] at h
        have hlin : √2 / 2 + √2 / 2 * (θ - π / 4) =
            (√2 / 2 - (√2 / 2) * (π / 4)) + (√2 / 2) * θ := by ring
        rw [hlin] at h; exact h)
      (fun θ hθ ↦ sin_nonneg_of_nonneg_of_le_pi
        ((by linarith only [Real.pi_pos] : (0 : ℝ) ≤ 5 * π / 24).trans hθ.1)
        (hθ.2.trans (by linarith only [Real.pi_pos]))) ?_
    have hu1 : (√2 / 2 - (√2 / 2) * (π / 4)) + (√2 / 2) * (5 * π / 24) =
        (√2 / 2) * (1 - π / 24) := by ring
    have hu2 : (√2 / 2 - (√2 / 2) * (π / 4)) + (√2 / 2) * (7 * π / 24) =
        (√2 / 2) * (1 + π / 24) := by ring
    rw [hu1, hu2]
    have hu_lo : (0 : ℝ) < (√2 / 2) * (1 - π / 24) := by
      nlinarith only [hpi_hi, hs2_lo]
    have hu_hi : (√2 / 2) * (1 - π / 24) < 0.61455 := by
      nlinarith only [hpi_lo, hpi_hi, hs2_hi]
    have hB_pos : 0 < (√2 / 2) * (1 - π / 24) + √(0.028 + ((√2 / 2) * (1 - π / 24)) ^ 2) :=
      add_pos hu_lo (Real.sqrt_pos.2 (by positivity))
    have hB_hi : (√2 / 2) * (1 - π / 24) + √(0.028 + ((√2 / 2) * (1 - π / 24)) ^ 2) < 1.252 := by
      have hs : √(0.028 + ((√2 / 2) * (1 - π / 24)) ^ 2) < 0.6374 := by
        rw [Real.sqrt_lt' (by norm_num)]; nlinarith only [hu_lo, hu_hi]
      linarith only [hu_hi, hs]
    have hv_lo : (0.79966 : ℝ) < (√2 / 2) * (1 + π / 24) := by
      nlinarith only [hpi_lo, hs2_lo]
    have hA_lo : 1.616 < (√2 / 2) * (1 + π / 24) + √(0.028 + ((√2 / 2) * (1 + π / 24)) ^ 2) := by
      have hs : 0.8165 < √(0.028 + ((√2 / 2) * (1 + π / 24)) ^ 2) := by
        rw [Real.lt_sqrt (by norm_num)]; nlinarith only [hv_lo]
      linarith only [hv_lo, hs]
    have hlog_mono : Real.log (1.616 / 1.252) ≤
        Real.log (((√2 / 2) * (1 + π / 24) + √(0.028 + ((√2 / 2) * (1 + π / 24)) ^ 2)) /
          ((√2 / 2) * (1 - π / 24) + √(0.028 + ((√2 / 2) * (1 - π / 24)) ^ 2))) :=
      Real.log_le_log (by norm_num)
        (div_le_div₀ (by positivity) hA_lo.le hB_pos hB_hi.le)
    norm_num at hlog_mono
    have hlb := (log_div_bounds (A := 1.616) (B := 1.252) (by norm_num) (by norm_num)).1
    norm_num at hlb
    have hlb' : (0.2552 : ℝ) ≤ Real.log (404 / 313) := by linarith only [hlb]
    have h1q : 1.41420 < 1 / (√2 / 2) := by
      rw [one_div_div, lt_div_iff₀ (by positivity)]; linarith only [hs2_hi]
    norm_num at hlb' h1q ⊢
    nlinarith only [hlog_mono, hlb', h1q]
  have hI3 : 0.1532 < ∫ θ in (7 * π / 24)..(π / 3), 1 / √(0.028 + sin θ ^ 2) := by
    refine lower_bound_linear_piece (√3 / 2 - (1 / 2) * (π / 3)) (1 / 2) hβ (by norm_num) ht34
      (fun θ hθ ↦ by
        have h := sin_le_tangent (by positivity : (0 : ℝ) ≤ π / 3) (by linarith only [Real.pi_pos])
          ((by linarith only [Real.pi_pos] : (0 : ℝ) ≤ 7 * π / 24).trans hθ.1)
          (hθ.2.trans (by linarith only [Real.pi_pos]))
        rw [Real.sin_pi_div_three, Real.cos_pi_div_three] at h
        have hlin : √3 / 2 + 1 / 2 * (θ - π / 3) =
            (√3 / 2 - (1 / 2) * (π / 3)) + (1 / 2) * θ := by ring
        rw [hlin] at h; exact h)
      (fun θ hθ ↦ sin_nonneg_of_nonneg_of_le_pi
        ((by linarith only [Real.pi_pos] : (0 : ℝ) ≤ 7 * π / 24).trans hθ.1)
        (hθ.2.trans (by linarith only [Real.pi_pos]))) ?_
    have hu1 : (√3 / 2 - (1 / 2) * (π / 3)) + (1 / 2) * (7 * π / 24) =
        √3 / 2 - π / 48 := by ring
    have hu2 : (√3 / 2 - (1 / 2) * (π / 3)) + (1 / 2) * (π / 3) = √3 / 2 := by ring
    rw [hu1, hu2]
    have hu_lo : (0 : ℝ) < √3 / 2 - π / 48 := by linarith only [hpi_hi, hs3_lo]
    have hu_hi : √3 / 2 - π / 48 < 0.80059 := by linarith only [hpi_lo, hs3_hi]
    have hB_pos : 0 < √3 / 2 - π / 48 + √(0.028 + (√3 / 2 - π / 48) ^ 2) :=
      add_pos hu_lo (Real.sqrt_pos.2 (by positivity))
    have hB_hi : √3 / 2 - π / 48 + √(0.028 + (√3 / 2 - π / 48) ^ 2) < 1.619 := by
      have hs : √(0.028 + (√3 / 2 - π / 48) ^ 2) < 0.8184 := by
        rw [Real.sqrt_lt' (by norm_num)]; nlinarith only [hu_lo, hu_hi]
      linarith only [hu_hi, hs]
    have hA_lo : 1.7480 < √3 / 2 + √(0.028 + (√3 / 2) ^ 2) := by
      have hs : 0.88202 < √(0.028 + (√3 / 2) ^ 2) := by
        rw [Real.lt_sqrt (by norm_num)]; nlinarith only [hs3_lo]
      linarith only [hs3_lo, hs]
    have hlog_mono : Real.log (1.7480 / 1.619) ≤
        Real.log ((√3 / 2 + √(0.028 + (√3 / 2) ^ 2)) /
          (√3 / 2 - π / 48 + √(0.028 + (√3 / 2 - π / 48) ^ 2))) :=
      Real.log_le_log (by norm_num)
        (div_le_div₀ (by positivity) hA_lo.le hB_pos hB_hi.le)
    norm_num at hlog_mono
    have hlb := (log_div_bounds (A := 1.7480) (B := 1.619) (by norm_num) (by norm_num)).1
    norm_num at hlb
    have hlb' : (0.07664 : ℝ) ≤ Real.log (1748 / 1619) := by linarith only [hlb]
    norm_num at hlb' ⊢
    linarith only [hlog_mono, hlb']
  have hI4a : 0.14315 < ∫ θ in (π / 3)..(3 * π / 8), 1 / √(0.028 + sin θ ^ 2) := by
    refine lower_bound_linear_piece (√3 / 2 - (1 / 2) * (π / 3)) (1 / 2) hβ (by norm_num) ht4a
      (fun θ hθ ↦ by
        have h := sin_le_tangent (by positivity : (0 : ℝ) ≤ π / 3) (by linarith only [Real.pi_pos])
          ((by linarith only [Real.pi_pos] : (0 : ℝ) ≤ π / 3).trans hθ.1)
          (hθ.2.trans (by linarith only [Real.pi_pos]))
        rw [Real.sin_pi_div_three, Real.cos_pi_div_three] at h
        have hlin : √3 / 2 + 1 / 2 * (θ - π / 3) =
            (√3 / 2 - (1 / 2) * (π / 3)) + (1 / 2) * θ := by ring
        rw [hlin] at h; exact h)
      (fun θ hθ ↦ sin_nonneg_of_nonneg_of_le_pi
        ((by linarith only [Real.pi_pos] : (0 : ℝ) ≤ π / 3).trans hθ.1)
        (hθ.2.trans (by linarith only [Real.pi_pos]))) ?_
    have hu1 : (√3 / 2 - (1 / 2) * (π / 3)) + (1 / 2) * (π / 3) = √3 / 2 := by ring
    have hu2 : (√3 / 2 - (1 / 2) * (π / 3)) + (1 / 2) * (3 * π / 8) =
        √3 / 2 + π / 48 := by ring
    rw [hu1, hu2]
    have hB_hi : √3 / 2 + √(0.028 + (√3 / 2) ^ 2) < 1.74808 := by
      have hs : √(0.028 + (√3 / 2) ^ 2) < 0.88205 := by
        rw [Real.sqrt_lt' (by norm_num)]; nlinarith only [hs3_lo, hs3_hi]
      linarith only [hs3_hi, hs]
    have hu_lo : (0.93147 : ℝ) < √3 / 2 + π / 48 := by linarith only [hpi_lo, hs3_lo]
    have hA_lo : 1.87784 < √3 / 2 + π / 48 + √(0.028 + (√3 / 2 + π / 48) ^ 2) := by
      have hs : 0.94638 < √(0.028 + (√3 / 2 + π / 48) ^ 2) := by
        rw [Real.lt_sqrt (by norm_num)]; nlinarith only [hu_lo]
      linarith only [hu_lo, hs]
    have hlog_mono : Real.log (1.87784 / 1.74808) ≤
        Real.log ((√3 / 2 + π / 48 + √(0.028 + (√3 / 2 + π / 48) ^ 2)) /
          (√3 / 2 + √(0.028 + (√3 / 2) ^ 2))) :=
      Real.log_le_log (by norm_num)
        (div_le_div₀ (by positivity) hA_lo.le (by positivity) hB_hi.le)
    norm_num at hlog_mono
    have hlb := (log_div_bounds (A := 1.87784) (B := 1.74808) (by norm_num) (by norm_num)).1
    norm_num at hlb
    have hlb' : (0.07160 : ℝ) ≤ Real.log (23473 / 21851) := by linarith only [hlb]
    norm_num at hlb' ⊢
    linarith only [hlog_mono, hlb']
  have hI4b : 0.13580 < ∫ θ in (3 * π / 8)..(5 * π / 12), 1 / √(0.028 + sin θ ^ 2) := by
    have hsin12_lo : (0.2588 : ℝ) ≤ sin (π / 12) := by
      have hgt := Real.sin_gt_sub_cube (by positivity : (0 : ℝ) < π / 12)
      have hx_lo : (0.2617993 : ℝ) < π / 12 := by linarith only [hpi_lo]
      have hx_hi : π / 12 < 0.26180 := by linarith only [hpi_hi]
      have hx2 : (π / 12) ^ 2 < 0.06854 := by nlinarith only [hx_lo, hx_hi]
      have hx3 : (π / 12) ^ 3 < 0.01795 := by nlinarith only [hx_lo, hx_hi, hx2]
      linarith only [hgt, hx_lo, hx3]
    have hcos_512_lo : (0.2588 : ℝ) ≤ cos (5 * π / 12) := by
      have hcos_eq : cos (5 * π / 12) = sin (π / 12) := by
        rw [← Real.sin_pi_div_two_sub]; congr 1; ring
      linarith only [hcos_eq, hsin12_lo]
    have hsin_512_hi : sin (5 * π / 12) ≤ 0.965935 := by
      have hsin_eq : sin (5 * π / 12) = cos (π / 12) := by
        rw [← Real.cos_pi_div_two_sub]; congr 1; ring
      have hcos_nn : 0 ≤ cos (π / 12) :=
        cos_nonneg_of_mem_Icc ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
      have hsq := Real.sin_sq_add_cos_sq (π / 12)
      nlinarith only [hsin_eq, hsin12_lo, hcos_nn, hsq]
    have hq : (0 : ℝ) < 0.2588 := by norm_num
    refine lower_bound_linear_piece ((0.965935 : ℝ) - 0.2588 * (5 * π / 12)) 0.2588 hβ hq ht4b
      (fun θ hθ ↦ by
        have h := sin_le_tangent (by positivity : (0 : ℝ) ≤ 5 * π / 12)
          (by linarith only [Real.pi_pos])
          ((by linarith only [Real.pi_pos] : (0 : ℝ) ≤ 3 * π / 8).trans hθ.1)
          (hθ.2.trans (by linarith only [Real.pi_pos]))
        have hsub : 0 ≤ 5 * π / 12 - θ := sub_nonneg.2 hθ.2
        have hmul : (0.2588 : ℝ) * (5 * π / 12 - θ) ≤ cos (5 * π / 12) * (5 * π / 12 - θ) :=
          mul_le_mul_of_nonneg_right hcos_512_lo hsub
        linarith only [h, hsin_512_hi, hmul])
      (fun θ hθ ↦ sin_nonneg_of_nonneg_of_le_pi
        ((by linarith only [Real.pi_pos] : (0 : ℝ) ≤ 3 * π / 8).trans hθ.1)
        (hθ.2.trans (by linarith only [Real.pi_pos]))) ?_
    have hu1 : ((0.965935 : ℝ) - 0.2588 * (5 * π / 12)) + 0.2588 * (3 * π / 8) =
        0.965935 - 0.2588 * (π / 24) := by ring
    have hu2 : ((0.965935 : ℝ) - 0.2588 * (5 * π / 12)) + 0.2588 * (5 * π / 12) =
        0.965935 := by ring
    rw [hu1, hu2]
    have hu_lo : (0 : ℝ) < 0.965935 - 0.2588 * (π / 24) := by linarith only [hpi_hi]
    have hu_hi : 0.965935 - 0.2588 * (π / 24) < 0.93206 := by linarith only [hpi_lo]
    have hB_pos : 0 < 0.965935 - 0.2588 * (π / 24) +
        √(0.028 + (0.965935 - 0.2588 * (π / 24)) ^ 2) :=
      add_pos hu_lo (Real.sqrt_pos.2 (by positivity))
    have hB_hi : 0.965935 - 0.2588 * (π / 24) +
        √(0.028 + (0.965935 - 0.2588 * (π / 24)) ^ 2) < 1.87903 := by
      have hs : √(0.028 + (0.965935 - 0.2588 * (π / 24)) ^ 2) < 0.94697 := by
        rw [Real.sqrt_lt' (by norm_num)]; nlinarith only [hu_lo, hu_hi]
      linarith only [hu_hi, hs]
    have hA_lo : 1.94625 < (0.965935 : ℝ) + √(0.028 + 0.965935 ^ 2) := by
      have hs : 0.98032 < √(0.028 + (0.965935 : ℝ) ^ 2) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith only [hs]
    have hlog_mono : Real.log (1.94625 / 1.87903) ≤
        Real.log (((0.965935 : ℝ) + √(0.028 + 0.965935 ^ 2)) /
          (0.965935 - 0.2588 * (π / 24) + √(0.028 + (0.965935 - 0.2588 * (π / 24)) ^ 2))) :=
      Real.log_le_log (by norm_num)
        (div_le_div₀ (by positivity) hA_lo.le hB_pos hB_hi.le)
    norm_num at hlog_mono
    have hlb := (log_div_bounds (A := 1.94625) (B := 1.87903) (by norm_num) (by norm_num)).1
    norm_num at hlb
    have hlb' : (0.035148 : ℝ) ≤ Real.log (194625 / 187903) := by linarith only [hlb]
    norm_num at hlb' ⊢
    linarith only [hlog_mono, hlb']
  have hI5 : 0.2581 < ∫ θ in (5 * π / 12)..(π / 2), 1 / √(0.028 + sin θ ^ 2) := by
    have hcont_f : Continuous (fun θ : ℝ ↦ 1 / √(0.028 + sin θ ^ 2)) :=
      Continuous.div continuous_const (Continuous.sqrt (by fun_prop))
        (fun θ ↦ (Real.sqrt_pos.2 (by positivity)).ne')
    have hmono : ∫ θ in (5 * π / 12)..(π / 2), 1 / √(0.028 + 1) ≤
        ∫ θ in (5 * π / 12)..(π / 2), 1 / √(0.028 + sin θ ^ 2) := by
      refine intervalIntegral.integral_mono_on ht56 intervalIntegrable_const
        (hcont_f.intervalIntegrable _ _) fun θ _ ↦ ?_
      refine div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 (by positivity))
        (Real.sqrt_le_sqrt ?_)
      linarith [sin_sq_le_one θ]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hs_hi : √(0.028 + 1) < 1.014 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hinv : 1 / 1.014 < 1 / √(0.028 + 1) :=
      one_div_lt_one_div_of_lt (by positivity) hs_hi
    have hlen : 0.261799 < π / 2 - 5 * π / 12 := by linarith only [hpi_lo]
    nlinarith only [hinv, hlen, hmono]
  rw [integral_split_elliptic hβ (π / 6) (5 * π / 24) (π / 2),
    integral_split_elliptic hβ (5 * π / 24) (7 * π / 24) (π / 2),
    integral_split_elliptic hβ (7 * π / 24) (π / 3) (π / 2),
    integral_split_elliptic hβ (π / 3) (3 * π / 8) (π / 2),
    integral_split_elliptic hβ (3 * π / 8) (5 * π / 12) (π / 2)]
  linarith only [hI1, hI2, hI3, hI4a, hI4b, hI5]

/-- Lower bound $\pi < \int_0^{\pi/2} \frac{d\theta}{\sqrt{0.028 + \sin^2\theta}}$ establishing
$\beta_{\mathrm{perf}} > 0.028$. -/
private lemma pi_lt_asymptotic_elliptic_integral_at_0028 :
    π < ∫ θ in (0 : ℝ)..(π / 2), 1 / √(0.028 + sin θ ^ 2) := by
  have hpi_hi : π < 3.141593 := Real.pi_lt_d6
  have hβ : (0 : ℝ) < 0.028 := by norm_num
  have h12 := pi_lt_at_0028_part12
  have h345 := pi_lt_at_0028_part345
  rw [integral_split_elliptic hβ 0 (π / 6) (π / 2)]
  linarith only [hpi_hi, h12, h345]

/-- Upper bound $\int_0^{\pi/2} \frac{d\theta}{\sqrt{0.031 + \sin^2\theta}} < \pi$ establishing
$\beta_{\mathrm{perf}} < 0.031$. -/
private lemma asymptotic_elliptic_integral_at_0031_lt_pi :
    (∫ θ in (0 : ℝ)..(π / 2), 1 / √(0.031 + sin θ ^ 2)) < π := by
  have hpi_lo : 3.141592 < π := Real.pi_gt_d6
  have hpi_hi : π < 3.141593 := Real.pi_lt_d6
  have hs2_lo : 1.41421 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : √2 < 1.41422 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3_lo : 1.73205 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_hi : √3 < 1.73206 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hβ : (0 : ℝ) < 0.031 := by norm_num
  have ht01 : (0 : ℝ) ≤ π / 12 := by linarith only [Real.pi_pos]
  have ht12 : π / 12 ≤ π / 6 := by linarith only [Real.pi_pos]
  have ht23 : π / 6 ≤ π / 4 := by linarith only [Real.pi_pos]
  have ht34 : π / 4 ≤ π / 3 := by linarith only [Real.pi_pos]
  have ht45 : π / 3 ≤ π / 2 := by linarith only [Real.pi_pos]
  have hsin_linear_01 : ∀ θ ∈ Icc (0 : ℝ) (π / 12), 0.9828 * θ ≤ sin θ := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.1 with rfl | hpos
    · simp
    · have hgt : θ - θ ^ 3 / 6 < sin θ := Real.sin_gt_sub_cube hpos
      have hθ_hi : θ ≤ 0.262 := by linarith only [hθ.2, hpi_hi]
      have hsq : θ ^ 2 ≤ (0.262 : ℝ) ^ 2 := by nlinarith only [hθ.1, hθ_hi]
      have hcube : θ ^ 3 ≤ 0.0687 * θ := by nlinarith only [hθ.1, hsq]
      calc 0.9828 * θ ≤ θ - (0.0687 * θ) / 6 := by
            have hcoef : (0.9828 : ℝ) ≤ 1 - 0.0687 / 6 := by norm_num
            nlinarith only [hθ.1, hcoef]
        _ ≤ θ - θ ^ 3 / 6 := by linarith only [hcube]
        _ ≤ sin θ := hgt.le
  have hI1 : ∫ θ in (0 : ℝ)..(π / 12), 1 / √(0.031 + sin θ ^ 2) < 1.195 := by
    refine upper_bound_linear_piece 0 0.9828 hβ (by norm_num) ht01
      (fun θ hθ ↦ by simpa using hsin_linear_01 θ hθ)
      (fun θ hθ ↦ by nlinarith only [hθ.1]) ?_
    simp only [mul_zero, add_zero, zero_add]
    have hA_hi : 0.9828 * (π / 12) + √(0.031 + (0.9828 * (π / 12)) ^ 2) < 0.5691 := by
      have hs : √(0.031 + (0.9828 * (π / 12)) ^ 2) < 0.3118 := by
        rw [Real.sqrt_lt' (by norm_num)]; nlinarith only [hpi_lo, hpi_hi]
      linarith only [hpi_hi, hs]
    have hB_lo : 0.17606 < √0.031 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hB_eq : √(0.031 + 0 ^ 2) = √0.031 := by ring_nf
    rw [hB_eq]
    have hlog_mono : Real.log ((0.9828 * (π / 12) + √(0.031 + (0.9828 * (π / 12)) ^ 2)) / √0.031) ≤
        Real.log (0.5691 / 0.17606) :=
      Real.log_le_log (by positivity)
        (div_le_div₀ (by norm_num) hA_hi.le (by norm_num) hB_lo.le)
    have hub := (log_div_bounds (A := 0.5691) (B := 0.17606) (by norm_num) (by norm_num)).2
    norm_num at hub
    have hub' : Real.log (0.5691 / 0.17606) ≤ 1.1736 := by
      have heq : (0.5691 : ℝ) / 0.17606 = 28455 / 8803 := by norm_num
      rw [heq]; linarith only [hub]
    have h1q : 1 / (0.9828 : ℝ) < 1.01751 := by norm_num
    have hlog_nn :
        0 ≤ Real.log ((0.9828 * (π / 12) + √(0.031 + (0.9828 * (π / 12)) ^ 2)) / √0.031) := by
      refine Real.log_nonneg ?_
      rw [one_le_div (Real.sqrt_pos.2 hβ)]
      have hsq_le : √0.031 ≤ √(0.031 + (0.9828 * (π / 12)) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith only [sq_nonneg (0.9828 * (π / 12))])
      have hterm : 0 ≤ 0.9828 * (π / 12) := by positivity
      linarith only [hsq_le, hterm]
    nlinarith only [hlog_mono, hub', h1q, hlog_nn]
  have hI2 : ∫ θ in (π / 12)..(π / 6), 1 / √(0.031 + sin θ ^ 2) < 0.641 := by
    have hq : 0 < (1 / 2 - 0.25729) / (π / 12) := div_pos (by norm_num) (by positivity)
    have hsin12 : 0.25729 ≤ sin (π / 12) := by
      have h := hsin_linear_01 (π / 12) ⟨ht01, le_rfl⟩
      nlinarith only [h, hpi_lo]
    refine upper_bound_linear_piece (0.25729 - ((1 / 2 - 0.25729) / (π / 12)) * (π / 12))
      ((1 / 2 - 0.25729) / (π / 12)) hβ hq ht12
      (fun θ hθ ↦ by
        have h := secant_le_sin ht01 (by linarith only [Real.pi_pos] : π / 12 < π / 6)
          (by linarith only [Real.pi_pos] : π / 6 ≤ π) hθ.1 hθ.2
        rw [Real.sin_pi_div_six] at h
        have hsub : 0 ≤ θ - π / 12 := sub_nonneg.2 hθ.1
        have hdiv_le : (θ - π / 12) / (π / 12) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith only [hθ.2]
        have hdiff : 0 ≤ (sin (π / 12) - 0.25729) * (1 - (θ - π / 12) / (π / 12)) :=
          mul_nonneg (by linarith only [hsin12]) (sub_nonneg.2 hdiv_le)
        have heq_alg : (0.25729 - ((1 / 2 - 0.25729) / (π / 12)) * (π / 12)) +
            ((1 / 2 - 0.25729) / (π / 12)) * θ +
            (sin (π / 12) - 0.25729) * (1 - (θ - π / 12) / (π / 12)) =
            sin (π / 12) + (1 / 2 - sin (π / 12)) / (π / 6 - π / 12) * (θ - π / 12) := by
          have hpi0 : π ≠ 0 := Real.pi_pos.ne'; field_simp; ring
        linarith only [h, hdiff, heq_alg])
      (fun θ hθ ↦ by
        have h1 : (0.25729 - ((1 / 2 - 0.25729) / (π / 12)) * (π / 12)) +
            ((1 / 2 - 0.25729) / (π / 12)) * (π / 12) = 0.25729 := by ring
        nlinarith only [h1, hq, hθ.1]) ?_
    have hu1 : (0.25729 - ((1 / 2 - 0.25729) / (π / 12)) * (π / 12)) +
        ((1 / 2 - 0.25729) / (π / 12)) * (π / 12) = 0.25729 := by ring
    have hu2 : (0.25729 - ((1 / 2 - 0.25729) / (π / 12)) * (π / 12)) +
        ((1 / 2 - 0.25729) / (π / 12)) * (π / 6) = 1 / 2 := by
      have hpi0 : π ≠ 0 := Real.pi_pos.ne'; field_simp; ring
    rw [hu1, hu2]
    have hA_hi : (1 : ℝ) / 2 + √(0.031 + (1 / 2) ^ 2) < 1.0301 := by
      have hs : √(0.031 + ((1 : ℝ) / 2) ^ 2) < 0.5301 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith only [hs]
    have hB_lo : 0.5690 < (0.25729 : ℝ) + √(0.031 + 0.25729 ^ 2) := by
      have hs : 0.31171 < √(0.031 + (0.25729 : ℝ) ^ 2) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith only [hs]
    have hlog_mono : Real.log (((1 : ℝ) / 2 + √(0.031 + (1 / 2) ^ 2)) /
        ((0.25729 : ℝ) + √(0.031 + 0.25729 ^ 2))) ≤ Real.log (1.0301 / 0.5690) :=
      Real.log_le_log (by positivity)
        (div_le_div₀ (by norm_num) hA_hi.le (by norm_num) hB_lo.le)
    have hub := (log_div_bounds (A := 1.0301) (B := 0.5690) (by norm_num) (by norm_num)).2
    norm_num at hub
    have hub' : Real.log (1.0301 / 0.5690) ≤ 0.5936 := by
      have heq : (1.0301 : ℝ) / 0.5690 = 10301 / 5690 := by norm_num
      rw [heq]; linarith only [hub]
    have h1q : 1 / ((1 / 2 - 0.25729) / (π / 12)) < 1.0787 := by
      rw [one_div_div, div_lt_iff₀ (by norm_num)]
      linarith only [hpi_hi]
    have hlog_nn : 0 ≤ Real.log (((1 : ℝ) / 2 + √(0.031 + (1 / 2) ^ 2)) /
        ((0.25729 : ℝ) + √(0.031 + 0.25729 ^ 2))) := by
      refine Real.log_nonneg ?_
      rw [one_le_div (by positivity)]
      have hsq_le : √(0.031 + (0.25729 : ℝ) ^ 2) ≤ √(0.031 + ((1 : ℝ) / 2) ^ 2) :=
        Real.sqrt_le_sqrt (by norm_num)
      linarith only [hsq_le]
    nlinarith only [hlog_mono, hub', h1q, hlog_nn]
  have hI3 : ∫ θ in (π / 6)..(π / 4), 1 / √(0.031 + sin θ ^ 2) < 0.421 := by
    have hq : 0 < (√2 / 2 - 1 / 2) / (π / 12) := div_pos (by linarith only [hs2_lo]) (by positivity)
    refine upper_bound_linear_piece (1 / 2 - ((√2 / 2 - 1 / 2) / (π / 12)) * (π / 6))
      ((√2 / 2 - 1 / 2) / (π / 12)) hβ hq ht23
      (fun θ hθ ↦ by
        have h := secant_le_sin (by positivity : (0 : ℝ) ≤ π / 6)
          (by linarith only [Real.pi_pos] : π / 6 < π / 4)
          (by linarith only [Real.pi_pos] : π / 4 ≤ π) hθ.1 hθ.2
        rw [Real.sin_pi_div_six, Real.sin_pi_div_four] at h
        have hlin : (1 : ℝ) / 2 + (√2 / 2 - 1 / 2) / (π / 4 - π / 6) * (θ - π / 6) =
            (1 / 2 - ((√2 / 2 - 1 / 2) / (π / 12)) * (π / 6)) +
              ((√2 / 2 - 1 / 2) / (π / 12)) * θ := by
          have hpi0 : π ≠ 0 := Real.pi_pos.ne'; field_simp; ring
        rw [hlin] at h; exact h)
      (fun θ hθ ↦ by
        have h1 : (1 / 2 - ((√2 / 2 - 1 / 2) / (π / 12)) * (π / 6)) +
            ((√2 / 2 - 1 / 2) / (π / 12)) * (π / 6) = 1 / 2 := by ring
        nlinarith only [h1, hq, hθ.1]) ?_
    have hu1 : (1 / 2 - ((√2 / 2 - 1 / 2) / (π / 12)) * (π / 6)) +
        ((√2 / 2 - 1 / 2) / (π / 12)) * (π / 6) = 1 / 2 := by ring
    have hu2 : (1 / 2 - ((√2 / 2 - 1 / 2) / (π / 12)) * (π / 6)) +
        ((√2 / 2 - 1 / 2) / (π / 12)) * (π / 4) = √2 / 2 := by
      have hpi0 : π ≠ 0 := Real.pi_pos.ne'; field_simp; ring
    rw [hu1, hu2]
    have hsq2 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    have hA_hi : √2 / 2 + √(0.031 + (√2 / 2) ^ 2) < 1.4366 := by
      have hs : √(0.031 + (√2 / 2) ^ 2) < 0.7294 := by
        rw [Real.sqrt_lt' (by norm_num), hsq2]; norm_num
      linarith only [hs2_hi, hs]
    have hB_lo : 1.0300 < (1 : ℝ) / 2 + √(0.031 + (1 / 2) ^ 2) := by
      have hs : 0.5300 < √(0.031 + ((1 : ℝ) / 2) ^ 2) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith only [hs]
    have hlog_mono : Real.log ((√2 / 2 + √(0.031 + (√2 / 2) ^ 2)) /
        ((1 : ℝ) / 2 + √(0.031 + (1 / 2) ^ 2))) ≤ Real.log (1.4366 / 1.0300) :=
      Real.log_le_log (by positivity)
        (div_le_div₀ (by norm_num) hA_hi.le (by norm_num) hB_lo.le)
    have hub := (log_div_bounds (A := 1.4366) (B := 1.0300) (by norm_num) (by norm_num)).2
    norm_num at hub
    have hub' : Real.log (1.4366 / 1.0300) ≤ 0.3328 := by
      have heq : (1.4366 : ℝ) / 1.0300 = 7183 / 5150 := by norm_num
      rw [heq]; linarith only [hub]
    have h1q : 1 / ((√2 / 2 - 1 / 2) / (π / 12)) < 1.26430 := by
      rw [one_div_div, div_lt_iff₀ (by linarith only [hs2_lo])]
      have hnum_gt : (0.20710 : ℝ) < √2 / 2 - 1 / 2 := by linarith only [hs2_lo]
      have hpi_lt : π / 12 < 0.26180 := by linarith only [hpi_hi]
      linarith only [hnum_gt, hpi_lt, show (1.26430 : ℝ) * 0.20710 > 0.26180 by norm_num]
    have hlog_nn : 0 ≤ Real.log ((√2 / 2 + √(0.031 + (√2 / 2) ^ 2)) /
        ((1 : ℝ) / 2 + √(0.031 + (1 / 2) ^ 2))) := by
      refine Real.log_nonneg ?_
      rw [one_le_div (by positivity)]
      have hsq_le : √(0.031 + ((1 : ℝ) / 2) ^ 2) ≤ √(0.031 + (√2 / 2) ^ 2) := by
        rw [hsq2]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith only [hs2_lo, hsq_le]
    nlinarith only [hlog_mono, hub', h1q, hlog_nn]
  have hI4 : ∫ θ in (π / 4)..(π / 3), 1 / √(0.031 + sin θ ^ 2) < 0.327 := by
    have hq : 0 < (√3 / 2 - √2 / 2) / (π / 12) :=
      div_pos (by linarith only [hs3_lo, hs2_hi]) (by positivity)
    refine upper_bound_linear_piece (√2 / 2 - ((√3 / 2 - √2 / 2) / (π / 12)) * (π / 4))
      ((√3 / 2 - √2 / 2) / (π / 12)) hβ hq ht34
      (fun θ hθ ↦ by
        have h := secant_le_sin (by positivity : (0 : ℝ) ≤ π / 4)
          (by linarith only [Real.pi_pos] : π / 4 < π / 3)
          (by linarith only [Real.pi_pos] : π / 3 ≤ π) hθ.1 hθ.2
        rw [Real.sin_pi_div_four, Real.sin_pi_div_three] at h
        have hlin : √2 / 2 + (√3 / 2 - √2 / 2) / (π / 3 - π / 4) * (θ - π / 4) =
            (√2 / 2 - ((√3 / 2 - √2 / 2) / (π / 12)) * (π / 4)) +
              ((√3 / 2 - √2 / 2) / (π / 12)) * θ := by
          have hpi0 : π ≠ 0 := Real.pi_pos.ne'; field_simp; ring
        rw [hlin] at h; exact h)
      (fun θ hθ ↦ by
        have h1 : (√2 / 2 - ((√3 / 2 - √2 / 2) / (π / 12)) * (π / 4)) +
            ((√3 / 2 - √2 / 2) / (π / 12)) * (π / 4) = √2 / 2 := by ring
        have h2 : (0 : ℝ) ≤ √2 / 2 := by positivity
        nlinarith only [h1, h2, hq, hθ.1]) ?_
    have hu1 : (√2 / 2 - ((√3 / 2 - √2 / 2) / (π / 12)) * (π / 4)) +
        ((√3 / 2 - √2 / 2) / (π / 12)) * (π / 4) = √2 / 2 := by ring
    have hu2 : (√2 / 2 - ((√3 / 2 - √2 / 2) / (π / 12)) * (π / 4)) +
        ((√3 / 2 - √2 / 2) / (π / 12)) * (π / 3) = √3 / 2 := by
      have hpi0 : π ≠ 0 := Real.pi_pos.ne'; field_simp; ring
    rw [hu1, hu2]
    have hsq2 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    have hsq3 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hA_hi : √3 / 2 + √(0.031 + (√3 / 2) ^ 2) < 1.7506 := by
      have hs : √(0.031 + (√3 / 2) ^ 2) < 0.8845 := by
        rw [Real.sqrt_lt' (by norm_num), hsq3]; norm_num
      linarith only [hs3_hi, hs]
    have hB_lo : 1.4357 < √2 / 2 + √(0.031 + (√2 / 2) ^ 2) := by
      have hs : 0.72869 < √(0.031 + (√2 / 2) ^ 2) := by
        rw [Real.lt_sqrt (by norm_num), hsq2]; norm_num
      linarith only [hs2_lo, hs]
    have hlog_mono : Real.log ((√3 / 2 + √(0.031 + (√3 / 2) ^ 2)) /
        (√2 / 2 + √(0.031 + (√2 / 2) ^ 2))) ≤ Real.log (1.7506 / 1.4357) :=
      Real.log_le_log (by positivity)
        (div_le_div₀ (by norm_num) hA_hi.le (by norm_num) hB_lo.le)
    have hub := (log_div_bounds (A := 1.7506) (B := 1.4357) (by norm_num) (by norm_num)).2
    norm_num at hub
    have hub' : Real.log (1.7506 / 1.4357) ≤ 0.1984 := by
      have heq : (1.7506 : ℝ) / 1.4357 = 17506 / 14357 := by norm_num
      rw [heq]; linarith only [hub]
    have h1q : 1 / ((√3 / 2 - √2 / 2) / (π / 12)) < 1.6480 := by
      rw [one_div_div, div_lt_iff₀ (by linarith only [hs3_lo, hs2_hi])]
      have hnum_gt : (0.15891 : ℝ) < √3 / 2 - √2 / 2 := by linarith only [hs3_lo, hs2_hi]
      have hpi_lt : π / 12 < 0.26180 := by linarith only [hpi_hi]
      linarith only [hnum_gt, hpi_lt, show (1.6480 : ℝ) * 0.15891 > 0.26180 by norm_num]
    have hlog_nn : 0 ≤ Real.log ((√3 / 2 + √(0.031 + (√3 / 2) ^ 2)) /
        (√2 / 2 + √(0.031 + (√2 / 2) ^ 2))) := by
      refine Real.log_nonneg ?_
      rw [one_le_div (by positivity)]
      have hsq_le : √(0.031 + (√2 / 2) ^ 2) ≤ √(0.031 + (√3 / 2) ^ 2) := by
        rw [hsq2, hsq3]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith only [hs3_lo, hs2_hi, hsq_le]
    nlinarith only [hlog_mono, hub', h1q, hlog_nn]
  have hI5 : ∫ θ in (π / 3)..(π / 2), 1 / √(0.031 + sin θ ^ 2) < 0.553 := by
    have hq : 0 < (1 - √3 / 2) / (π / 6) := div_pos (by linarith only [hs3_hi]) (by positivity)
    refine upper_bound_linear_piece (√3 / 2 - ((1 - √3 / 2) / (π / 6)) * (π / 3))
      ((1 - √3 / 2) / (π / 6)) hβ hq ht45
      (fun θ hθ ↦ by
        have h := secant_le_sin (by positivity : (0 : ℝ) ≤ π / 3)
          (by linarith only [Real.pi_pos] : π / 3 < π / 2)
          (by linarith only [Real.pi_pos] : π / 2 ≤ π) hθ.1 hθ.2
        rw [Real.sin_pi_div_three, Real.sin_pi_div_two] at h
        have hlin : √3 / 2 + (1 - √3 / 2) / (π / 2 - π / 3) * (θ - π / 3) =
            (√3 / 2 - ((1 - √3 / 2) / (π / 6)) * (π / 3)) +
              ((1 - √3 / 2) / (π / 6)) * θ := by
          have hpi0 : π ≠ 0 := Real.pi_pos.ne'; field_simp; ring
        rw [hlin] at h; exact h)
      (fun θ hθ ↦ by
        have h1 : (√3 / 2 - ((1 - √3 / 2) / (π / 6)) * (π / 3)) +
            ((1 - √3 / 2) / (π / 6)) * (π / 3) = √3 / 2 := by ring
        have h2 : (0 : ℝ) ≤ √3 / 2 := by positivity
        nlinarith only [h1, h2, hq, hθ.1]) ?_
    have hu1 : (√3 / 2 - ((1 - √3 / 2) / (π / 6)) * (π / 3)) +
        ((1 - √3 / 2) / (π / 6)) * (π / 3) = √3 / 2 := by ring
    have hu2 : (√3 / 2 - ((1 - √3 / 2) / (π / 6)) * (π / 3)) +
        ((1 - √3 / 2) / (π / 6)) * (π / 2) = 1 := by
      have hpi0 : π ≠ 0 := Real.pi_pos.ne'; field_simp; ring
    rw [hu1, hu2]
    have hsq3 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hA_hi : (1 : ℝ) + √(0.031 + 1 ^ 2) < 2.0154 := by
      have hs : √(0.031 + (1 : ℝ) ^ 2) < 1.0154 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith only [hs]
    have hB_lo : 1.7497 < √3 / 2 + √(0.031 + (√3 / 2) ^ 2) := by
      have hs : 0.8837 < √(0.031 + (√3 / 2) ^ 2) := by
        rw [Real.lt_sqrt (by norm_num), hsq3]; norm_num
      linarith only [hs3_lo, hs]
    have hlog_mono : Real.log (((1 : ℝ) + √(0.031 + 1 ^ 2)) /
        (√3 / 2 + √(0.031 + (√3 / 2) ^ 2))) ≤ Real.log (2.0154 / 1.7497) :=
      Real.log_le_log (by positivity)
        (div_le_div₀ (by norm_num) hA_hi.le (by norm_num) hB_lo.le)
    have hub := (log_div_bounds (A := 2.0154) (B := 1.7497) (by norm_num) (by norm_num)).2
    norm_num at hub
    have hub' : Real.log (2.0154 / 1.7497) ≤ 0.1414 := by
      have heq : (2.0154 : ℝ) / 1.7497 = 20154 / 17497 := by norm_num
      rw [heq]; linarith only [hub]
    have h1q : 1 / ((1 - √3 / 2) / (π / 6)) < 3.90860 := by
      rw [one_div_div, div_lt_iff₀ (by linarith only [hs3_hi])]
      have hnum_gt : (0.13397 : ℝ) < 1 - √3 / 2 := by linarith only [hs3_hi]
      have hpi_lt : π / 6 < 0.52360 := by linarith only [hpi_hi]
      linarith only [hnum_gt, hpi_lt, show (3.90860 : ℝ) * 0.13397 > 0.52360 by norm_num]
    have hlog_nn : 0 ≤ Real.log (((1 : ℝ) + √(0.031 + 1 ^ 2)) /
        (√3 / 2 + √(0.031 + (√3 / 2) ^ 2))) := by
      refine Real.log_nonneg ?_
      rw [one_le_div (by positivity)]
      have hsq_le : √(0.031 + (√3 / 2) ^ 2) ≤ √(0.031 + (1 : ℝ) ^ 2) := by
        rw [hsq3]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith only [hs3_hi, hsq_le]
    nlinarith only [hlog_mono, hub', h1q, hlog_nn]
  rw [integral_split_elliptic hβ 0 (π / 12) (π / 2),
    integral_split_elliptic hβ (π / 12) (π / 6) (π / 2),
    integral_split_elliptic hβ (π / 6) (π / 4) (π / 2),
    integral_split_elliptic hβ (π / 4) (π / 3) (π / 2)]
  linarith only [hpi_lo, hI1, hI2, hI3, hI4, hI5]

/-- **Equation (33)**: For $\chi = 1$, there exists a unique $\beta > 0$
satisfying the asymptotic perfect-TRE equation
$F\left(\frac{\pi}{2} \;\middle|\; \frac{1}{1+\beta}\right) = \pi\sqrt{1+\beta}$,
and at this unique parameter $\frac{\pi}{2} - \mathrm{am}\left(\pi\sqrt{1+\beta} \;\middle|\;
\frac{1}{1+\beta}\right) = 0$. -/
theorem exists_unique_asymptotic_perfect_tre_beta :
    ∃! β : ℝ, 0 < β ∧ jacobiEllipticF (π / 2) (1 / (1 + β)) = π * √(1 + β) := by
  set G : ℝ → ℝ := fun β ↦ ∫ θ in (0 : ℝ)..(π / 2), 1 / √(β + sin θ ^ 2)
  have heq_G : ∀ {β : ℝ}, 0 < β →
      (jacobiEllipticF (π / 2) (1 / (1 + β)) = π * √(1 + β) ↔ G β = π) := by
    intro β hβ
    have h1β : 0 < 1 + β := by linarith
    have hsq : 0 < √(1 + β) := Real.sqrt_pos.2 h1β
    have hsq0 : √(1 + β) ≠ 0 := hsq.ne'
    have hrel := jacobiEllipticF_pi_div_two_div_sqrt_eq hβ
    change (1 / √(1 + β)) * jacobiEllipticF (π / 2) (1 / (1 + β)) = G β at hrel
    constructor
    · intro h
      rw [← hrel, h]
      field_simp
    · intro h
      rw [← hrel] at h
      calc jacobiEllipticF (π / 2) (1 / (1 + β))
          = √(1 + β) * ((1 / √(1 + β)) * jacobiEllipticF (π / 2) (1 / (1 + β))) := by field_simp
        _ = √(1 + β) * π := by rw [h]
        _ = π * √(1 + β) := by ring
  have hlo : G 0.031 < π := asymptotic_elliptic_integral_at_0031_lt_pi
  have hhi : π < G 0.028 := pi_lt_asymptotic_elliptic_integral_at_0028
  have hmem : π ∈ Icc (G 0.031) (G 0.028) := ⟨hlo.le, hhi.le⟩
  obtain ⟨β, hβ_mem, hGβ⟩ := intermediate_value_Icc' (by norm_num : (0.028 : ℝ) ≤ 0.031)
    (continuousOn_asymptotic_elliptic_integral.mono
      (Icc_subset_Ioi_iff (by norm_num : (0.028 : ℝ) ≤ 0.031) |>.2 (by norm_num)))
    hmem
  have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num) hβ_mem.1
  refine ⟨β, ⟨hβ_pos, (heq_G hβ_pos).2 hGβ⟩, ?_⟩
  intro β' ⟨hβ'_pos, heq'⟩
  have hGβ' : G β' = π := (heq_G hβ'_pos).1 heq'
  rcases lt_trichotomy β' β with hlt | rfl | hgt
  · have hstrict := strictAntiOn_asymptotic_elliptic_integral hβ'_pos hβ_pos hlt
    linarith
  · rfl
  · have hstrict := strictAntiOn_asymptotic_elliptic_integral hβ_pos hβ'_pos hgt
    linarith

/-- **Equation (33) numerical enclosure**: The unique asymptotic perfect-TRE parameter $\beta > 0$
for $\chi = 1$ satisfies $0.028 < \beta < 0.031$ (and $\frac{\pi}{2} - \mathrm{am}(\pi\sqrt{1+\beta}
\mid \frac{1}{1+\beta}) = 0$). -/
theorem asymptotic_perfect_tre_beta_bounds {β : ℝ} (hβ : 0 < β)
    (heq : jacobiEllipticF (π / 2) (1 / (1 + β)) = π * √(1 + β)) :
    (0.028 < β ∧ β < 0.031) ∧
      π / 2 - jacobiAmplitude (π * √(1 + β)) (1 / (1 + β)) = 0 := by
  set G : ℝ → ℝ := fun b ↦ ∫ θ in (0 : ℝ)..(π / 2), 1 / √(b + sin θ ^ 2)
  have h1β : 0 < 1 + β := by linarith
  have hsq : 0 < √(1 + β) := Real.sqrt_pos.2 h1β
  have hsq0 : √(1 + β) ≠ 0 := hsq.ne'
  have hrel : (1 / √(1 + β)) * jacobiEllipticF (π / 2) (1 / (1 + β)) = G β :=
    jacobiEllipticF_pi_div_two_div_sqrt_eq hβ
  have hGβ : G β = π := by
    rw [← hrel, heq]
    field_simp
  have hlo : 0.028 < β := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith [pi_lt_asymptotic_elliptic_integral_at_0028]
    · have hgt := strictAntiOn_asymptotic_elliptic_integral hβ (by norm_num : (0 : ℝ) < 0.028) hlt
      linarith [pi_lt_asymptotic_elliptic_integral_at_0028]
  have hhi : β < 0.031 := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith [asymptotic_elliptic_integral_at_0031_lt_pi]
    · have hlt' := strictAntiOn_asymptotic_elliptic_integral (by norm_num : (0 : ℝ) < 0.031) hβ hlt
      linarith [asymptotic_elliptic_integral_at_0031_lt_pi]
  have ham : jacobiAmplitude (π * √(1 + β)) (1 / (1 + β)) = π / 2 := by
    rw [jacobiAmplitude_def]
    have hm_lt : 1 / (1 + β) < 1 := by
      rw [div_lt_one h1β]
      linarith
    have hset : {φ ∈ Ico (0 : ℝ) (π / 2) |
        (∀ θ ∈ Icc (0 : ℝ) φ, 0 < 1 - (1 / (1 + β)) * sin θ ^ 2) ∧
          jacobiEllipticF φ (1 / (1 + β)) ≤ π * √(1 + β)} = Ico 0 (π / 2) := by
      ext φ
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hφ
      refine ⟨fun θ _ ↦ ?_, ?_⟩
      · have hsin1 : sin θ ^ 2 ≤ 1 := sin_sq_le_one θ
        have hm0 : 0 ≤ 1 / (1 + β) := by positivity
        nlinarith [sq_nonneg (sin θ)]
      · rw [← heq]
        exact (strictMonoOn_jacobiEllipticF_of_lt_one hm_lt).monotoneOn
          ⟨hφ.1, hφ.2.le⟩ ⟨Real.pi_div_two_pos.le, le_rfl⟩ hφ.2.le
    rw [hset]
    exact csSup_Ico Real.pi_div_two_pos
  exact ⟨⟨hlo, hhi⟩, by rw [ham]; ring⟩

end Papers.arxiv_2302_01758
