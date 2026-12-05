module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvam Pal, Gourab Kumar Sar, Dibakar Ghosh,
   Arnab Pal, "Directional synchrony among self-propelled particles under spatial influence",
   arXiv:2312.09581 (v1), https://arxiv.org/abs/2312.09581. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
public import Papers.arxiv_2312_09581.Model

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stationary Order Parameter Self-Consistency and Critical Coupling (`arXiv:2312.09581v1`)

This module formalizes Section III.A (Eqs. 7, 19–20, and near-threshold scaling on line 151) from
Pal, Sar, Ghosh, and Pal, *Directional synchrony among self-propelled particles under spatial
influence* (`arXiv:2312.09581v1`):

1. Evaluation of the stationary order parameter integral
   $r = \int_0^{2\pi} e^{i\theta} \rho_{st}(\theta)\,d\theta = I_1(\kappa) / I_0(\kappa)$
   for the von Mises stationary density
   $\rho_{st}(\theta) = \exp(\kappa\cos\theta)/(2\pi I_0(\kappa))$
   and vanishing of its imaginary part $\int_0^{2\pi} \sin\theta\,\rho_{st}(\theta)\,d\theta = 0$.
2. The self-consistency equation $r = I_1(Kr/D) / I_0(Kr/D)$, its trivial incoherent root
   $r = 0$, the linear-limit bifurcation slope $K/(2D)$, and the critical coupling threshold
   $K_c = 2D$ ($K_c = \eta^2 / 12$ for $D = \eta^2 / 24$).
3. Complete phase transition characterization: strict sublinearity
   $I_1(\kappa)/I_0(\kappa) < \kappa/2$ for $\kappa > 0$, uniqueness of $r = 0$ in the subcritical
   regime $0 \le K \le 2D$, existence of a nontrivial synchronized branch $r \in (0, 1)$ in the
   supercritical regime $K > 2D$, and the near-threshold quadratic coupling curve
   $K(r) - 2D = O(r^2)$ as $r \to 0^+$.
-/

namespace Papers.arxiv_2312_09581

open Real Complex MeasureTheory intervalIntegral Filter Topology Asymptotics

public section

noncomputable section

/-! ### Stationary von Mises density and order parameter integrals (Eqs. 7 and 19) -/

/-- Normalized stationary orientation probability density
$\rho_{st}(\theta) = \frac{\exp(\kappa \cos\theta)}{2\pi I_0(\kappa)}$ on $[0, 2\pi)$
(Eq. 17 of `arXiv:2312.09581v1`). -/
def vonMisesDensity (κ θ : ℝ) : ℝ :=
  Real.exp (κ * Real.cos θ) / (2 * Real.pi * Real.besselI 0 κ)

theorem vonMisesDensity_def (κ θ : ℝ) :
    vonMisesDensity κ θ = Real.exp (κ * Real.cos θ) / (2 * Real.pi * Real.besselI 0 κ) := by
  unfold vonMisesDensity; rfl

/-- Strict positivity of the stationary von Mises density $\rho_{st}(\theta) > 0$. -/
theorem vonMisesDensity_pos (κ θ : ℝ) : 0 < vonMisesDensity κ θ := by
  rw [vonMisesDensity_def]
  exact div_pos (Real.exp_pos _) (mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos κ))

/-- $2\pi$-periodicity of the stationary von Mises density
$\rho_{st}(\theta + 2\pi) = \rho_{st}(\theta)$. -/
theorem vonMisesDensity_periodic (κ : ℝ) :
    Function.Periodic (vonMisesDensity κ) (2 * Real.pi) := by
  intro θ
  simp only [vonMisesDensity_def, Real.cos_add_two_pi]

/-- Normalization $\int_0^{2\pi} \rho_{st}(\theta)\,d\theta = 1$ (Section III.A, line 159). -/
theorem integral_vonMisesDensity (κ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), vonMisesDensity κ θ = 1 := by
  have hper : Function.Periodic (vonMisesDensity κ) (2 * Real.pi) := vonMisesDensity_periodic κ
  have hshift :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), vonMisesDensity κ θ =
        ∫ θ in (-Real.pi)..Real.pi, vonMisesDensity κ θ := by
    have h1 := hper.intervalIntegral_add_eq 0 (-Real.pi)
    have h0 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
    have hp : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rwa [h0, hp] at h1
  rw [hshift]
  simp only [vonMisesDensity_def, intervalIntegral.integral_div]
  have hint0 := Real.integral_exp_mul_cos_mul_cos κ 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hint0
  rw [hint0]
  have hden : 2 * Real.pi * Real.besselI 0 κ ≠ 0 :=
    (mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos κ)).ne'
  exact div_self hden

private lemma besselI_zero_neg (κ : ℝ) : Real.besselI 0 (-κ) = Real.besselI 0 κ := by
  have h1 := Real.hasSum_besselI_natCast 0 (-κ)
  have h2 := Real.hasSum_besselI_natCast 0 κ
  have heq :
      (fun j : ℕ ↦ (-κ / 2) ^ (2 * j + 0) / ((j.factorial : ℝ) * ((j + 0).factorial : ℝ))) =
        (fun j : ℕ ↦ (κ / 2) ^ (2 * j + 0) / ((j.factorial : ℝ) * ((j + 0).factorial : ℝ))) := by
    ext j
    have hpow : (-κ / 2) ^ (2 * j + 0) = (κ / 2) ^ (2 * j + 0) := by
      rw [neg_div, add_zero, Even.neg_pow ⟨j, two_mul j⟩]
    rw [hpow]
  rw [heq] at h1
  simpa using h1.unique h2

private lemma besselI_one_neg (κ : ℝ) : Real.besselI 1 (-κ) = -Real.besselI 1 κ := by
  have h1 := Real.hasSum_besselI_natCast 1 (-κ)
  have h2 := (Real.hasSum_besselI_natCast 1 κ).neg
  have heq :
      (fun j : ℕ ↦ (-κ / 2) ^ (2 * j + 1) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))) =
        (fun j : ℕ ↦ -((κ / 2) ^ (2 * j + 1) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)))) := by
    ext j
    have hpow : (-κ / 2) ^ (2 * j + 1) = -((κ / 2) ^ (2 * j + 1)) := by
      rw [neg_div, Odd.neg_pow ⟨j, rfl⟩]
    rw [hpow, neg_div]
  rw [heq] at h1
  simpa using h1.unique h2

/-- Exact ratio identity $A_0(\kappa) = I_1(\kappa) / I_0(\kappa)$ for all
$\kappa \in \mathbb{R}$. -/
theorem besselIRatio_zero_eq_div (κ : ℝ) :
    Real.besselIRatio 0 κ = Real.besselI 1 κ / Real.besselI 0 κ := by
  rcases lt_trichotomy κ 0 with hneg | rfl | hpos
  · have hpos' : 0 < -κ := neg_pos.mpr hneg
    have h := Real.besselIRatio_eq_div 0 hpos'
    rw [zero_add, Real.besselIRatio_neg, besselI_one_neg, besselI_zero_neg, neg_div] at h
    exact neg_inj.mp h
  · have h1 : Real.besselI 1 0 = 0 := by simp [Real.besselI_zero]
    rw [Real.besselIRatio_zero, h1, zero_div]
  · simpa using Real.besselIRatio_eq_div 0 hpos

/-- Positive-argument ratio identity $A_0(\kappa) = I_1(\kappa) / I_0(\kappa)$ for $\kappa > 0$
(Eq. 19 of `arXiv:2312.09581v1`). -/
theorem besselIRatio_zero_eq_div_of_pos {κ : ℝ} (hκ : 0 < κ) :
    Real.besselIRatio 0 κ = Real.besselI 1 κ / Real.besselI 0 κ := by
  simpa using Real.besselIRatio_eq_div 0 hκ

/-- Complex stationary order parameter integral
$\int_0^{2\pi} e^{i\theta} \rho_{st}(\theta)\,d\theta = I_1(\kappa)/I_0(\kappa)$
(Eqs. 7 and 19 of `arXiv:2312.09581v1`). -/
theorem integral_cexp_mul_vonMisesDensity (κ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (θ : ℂ)) * (vonMisesDensity κ θ : ℂ) =
      (Real.besselIRatio 0 κ : ℂ) := by
  let g : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (θ : ℂ)) * (vonMisesDensity κ θ : ℂ)
  have hper : Function.Periodic g (2 * Real.pi) := by
    intro θ
    dsimp only [g]
    have hexp :
        Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (θ : ℂ)) := by
      have harg :
          Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
            Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp, vonMisesDensity_periodic κ θ]
  have hshift :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = ∫ θ in (-Real.pi)..Real.pi, g θ := by
    have h1 := hper.intervalIntegral_add_eq 0 (-Real.pi)
    have h0 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
    have hp : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rwa [h0, hp] at h1
  have hrewr :
      ∫ θ in (-Real.pi)..Real.pi, g θ =
        (∫ θ in (-Real.pi)..Real.pi,
          (Real.exp (κ * Real.cos θ) : ℂ) * Complex.exp ((1 : ℤ) * (θ : ℂ) * Complex.I)) /
          ((2 * Real.pi * Real.besselI 0 κ : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [g]
    rw [vonMisesDensity_def, Complex.ofReal_div]
    have harg : (1 : ℤ) * (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := by
      push_cast
      ring
    rw [harg]
    ring
  rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (θ : ℂ)) * (vonMisesDensity κ θ : ℂ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ from rfl,
    hshift, hrewr, Real.integral_exp_mul_cos_mul_cexp κ 1]
  have hnat : ((1 : ℤ).natAbs : ℝ) = (1 : ℝ) := by norm_num
  rw [hnat, besselIRatio_zero_eq_div κ, Complex.ofReal_div]
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  push_cast
  field_simp [h2pi]

/-- Real part of the stationary order parameter integral (Section III.A, line 180 and Eq. 19):
$\int_0^{2\pi} \cos\theta\,\rho_{st}(\theta)\,d\theta = I_1(\kappa) / I_0(\kappa)$. -/
theorem integral_cos_mul_vonMisesDensity (κ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * vonMisesDensity κ θ = Real.besselIRatio 0 κ := by
  have hint := congrArg Complex.re (integral_cexp_mul_vonMisesDensity κ)
  have hsplit :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (θ : ℂ)) * (vonMisesDensity κ θ : ℂ) =
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * vonMisesDensity κ θ : ℝ) : ℂ) +
          Complex.I *
            ((∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * vonMisesDensity κ θ : ℝ) : ℂ) := by
    have hpt :
        ∀ θ : ℝ,
          Complex.exp (Complex.I * (θ : ℂ)) * (vonMisesDensity κ θ : ℂ) =
            ((Real.cos θ * vonMisesDensity κ θ : ℝ) : ℂ) +
              Complex.I * ((Real.sin θ * vonMisesDensity κ θ : ℝ) : ℂ) := by
      intro θ
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
      push_cast
      ring
    have hcont_cos : Continuous fun θ : ℝ ↦ Real.cos θ * vonMisesDensity κ θ := by
      unfold vonMisesDensity
      fun_prop
    have hcont_sin : Continuous fun θ : ℝ ↦ Real.sin θ * vonMisesDensity κ θ := by
      unfold vonMisesDensity
      fun_prop
    have hi1 :
        IntervalIntegrable (fun θ : ℝ ↦ ((Real.cos θ * vonMisesDensity κ θ : ℝ) : ℂ))
          MeasureSpace.volume 0 (2 * Real.pi) :=
      (Complex.continuous_ofReal.comp hcont_cos).intervalIntegrable _ _
    have hi2 :
        IntervalIntegrable
          (fun θ : ℝ ↦ Complex.I * ((Real.sin θ * vonMisesDensity κ θ : ℝ) : ℂ))
          MeasureSpace.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp hcont_sin)).intervalIntegrable _ _
    calc
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (θ : ℂ)) * (vonMisesDensity κ θ : ℂ)
        = ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (((Real.cos θ * vonMisesDensity κ θ : ℝ) : ℂ) +
              Complex.I * ((Real.sin θ * vonMisesDensity κ θ : ℝ) : ℂ)) :=
          intervalIntegral.integral_congr fun θ _ ↦ hpt θ
      _ = (∫ θ in (0 : ℝ)..(2 * Real.pi), ((Real.cos θ * vonMisesDensity κ θ : ℝ) : ℂ)) +
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.I * ((Real.sin θ * vonMisesDensity κ θ : ℝ) : ℂ) :=
          intervalIntegral.integral_add hi1 hi2
      _ = ((∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * vonMisesDensity κ θ : ℝ) : ℂ) +
            Complex.I *
              ((∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * vonMisesDensity κ θ : ℝ) : ℂ) := by
          rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_ofReal]
  rw [hsplit] at hint
  simpa using hint

/-- Imaginary part of the stationary order parameter integral vanishes
(Section III.A, line 180): $\int_0^{2\pi} \sin\theta\,\rho_{st}(\theta)\,d\theta = 0$. -/
theorem integral_sin_mul_vonMisesDensity (κ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * vonMisesDensity κ θ = 0 := by
  have hint := congrArg Complex.im (integral_cexp_mul_vonMisesDensity κ)
  have hsplit :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (θ : ℂ)) * (vonMisesDensity κ θ : ℂ) =
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * vonMisesDensity κ θ : ℝ) : ℂ) +
          Complex.I *
            ((∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * vonMisesDensity κ θ : ℝ) : ℂ) := by
    have hpt :
        ∀ θ : ℝ,
          Complex.exp (Complex.I * (θ : ℂ)) * (vonMisesDensity κ θ : ℂ) =
            ((Real.cos θ * vonMisesDensity κ θ : ℝ) : ℂ) +
              Complex.I * ((Real.sin θ * vonMisesDensity κ θ : ℝ) : ℂ) := by
      intro θ
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
      push_cast
      ring
    have hcont_cos : Continuous fun θ : ℝ ↦ Real.cos θ * vonMisesDensity κ θ := by
      unfold vonMisesDensity
      fun_prop
    have hcont_sin : Continuous fun θ : ℝ ↦ Real.sin θ * vonMisesDensity κ θ := by
      unfold vonMisesDensity
      fun_prop
    have hi1 :
        IntervalIntegrable (fun θ : ℝ ↦ ((Real.cos θ * vonMisesDensity κ θ : ℝ) : ℂ))
          MeasureSpace.volume 0 (2 * Real.pi) :=
      (Complex.continuous_ofReal.comp hcont_cos).intervalIntegrable _ _
    have hi2 :
        IntervalIntegrable
          (fun θ : ℝ ↦ Complex.I * ((Real.sin θ * vonMisesDensity κ θ : ℝ) : ℂ))
          MeasureSpace.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp hcont_sin)).intervalIntegrable _ _
    calc
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (θ : ℂ)) * (vonMisesDensity κ θ : ℂ)
        = ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (((Real.cos θ * vonMisesDensity κ θ : ℝ) : ℂ) +
              Complex.I * ((Real.sin θ * vonMisesDensity κ θ : ℝ) : ℂ)) :=
          intervalIntegral.integral_congr fun θ _ ↦ hpt θ
      _ = (∫ θ in (0 : ℝ)..(2 * Real.pi), ((Real.cos θ * vonMisesDensity κ θ : ℝ) : ℂ)) +
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.I * ((Real.sin θ * vonMisesDensity κ θ : ℝ) : ℂ) :=
          intervalIntegral.integral_add hi1 hi2
      _ = ((∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * vonMisesDensity κ θ : ℝ) : ℂ) +
            Complex.I *
              ((∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * vonMisesDensity κ θ : ℝ) : ℂ) := by
          rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_ofReal]
  rw [hsplit] at hint
  simpa using hint

/-! ### Self-consistency equation and critical coupling $K_c = 2D$ (Eqs. 19 and 20) -/

/-- Stationary self-consistency condition $r = I_1(Kr/D) / I_0(Kr/D)$ for the order parameter
$r \ge 0$ (Eqs. 7 and 19 of `arXiv:2312.09581v1`). -/
def IsSelfConsistentOrderParam (K D r : ℝ) : Prop :=
  0 ≤ r ∧ r = Real.besselIRatio 0 (K * r / D)

theorem isSelfConsistentOrderParam_iff (K D r : ℝ) :
    IsSelfConsistentOrderParam K D r ↔ 0 ≤ r ∧ r = Real.besselIRatio 0 (K * r / D) := by
  unfold IsSelfConsistentOrderParam; rfl

/-- The incoherent state $r = 0$ is always a stationary solution for all $(K, D)$. -/
theorem isSelfConsistentOrderParam_zero (K D : ℝ) : IsSelfConsistentOrderParam K D 0 := by
  rw [isSelfConsistentOrderParam_iff]
  simp [Real.besselIRatio_zero]

/-- Linear-limit bifurcation slope $\lim_{r \to 0} \frac{I_1(Kr/D)}{r I_0(Kr/D)} = \frac{K}{2D}$
(Section III.A, line 186). -/
theorem tendsto_besselIRatio_orderParam_slope {K D : ℝ} (hK : K ≠ 0) (hD : D ≠ 0) :
    Filter.Tendsto (fun r : ℝ ↦ Real.besselIRatio 0 (K * r / D) / r)
      (nhdsWithin 0 {0}ᶜ) (nhds (K / (2 * D))) := by
  have hc : K / D ≠ 0 := div_ne_zero hK hD
  have hmap :
      Filter.Tendsto (fun r : ℝ ↦ (K / D) * r) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous fun r : ℝ ↦ (K / D) * r := continuous_const.mul continuous_id
      have ht0 : Filter.Tendsto (fun r : ℝ ↦ (K / D) * r) (nhds 0) (nhds 0) := by
        simpa using hcont.tendsto 0
      exact ht0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_ne_zero hc hr
  have hbase := (Real.tendsto_besselIRatio_div_self_zero (by norm_num : (-1 : ℝ) < 0)).comp hmap
  have hmul := hbase.const_mul (K / D)
  have hlim : (K / D) * (2 * ((0 : ℝ) + 1))⁻¹ = K / (2 * D) := by ring
  rw [hlim] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  dsimp only [Function.comp_apply]
  have harg : K * r / D = (K / D) * r := by ring
  rw [harg]
  field_simp [hc, hr]

/-- Critical coupling threshold $K_c = 2D$ (Eq. 20 of `arXiv:2312.09581v1`): any nontrivial branch
$r_n \ne 0$ converging to $0$ as $n \to \infty$ forces $K = 2D$. -/
theorem criticalCoupling_eq_two_mul_diffusion {K D : ℝ} (hD : 0 < D) {r : ℕ → ℝ}
    (hr_ne : ∀ n, r n ≠ 0) (hr_lim : Filter.Tendsto r atTop (nhds 0))
    (hsc : ∀ n, IsSelfConsistentOrderParam K D (r n)) :
    K = 2 * D := by
  have hK : K ≠ 0 := by
    intro hK0
    have h0 := (hsc 0).2
    rw [hK0, zero_mul, zero_div, Real.besselIRatio_zero] at h0
    exact hr_ne 0 h0
  have hr_within : Filter.Tendsto r atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr_lim, Filter.Eventually.of_forall hr_ne⟩
  have hslope := (tendsto_besselIRatio_orderParam_slope hK hD.ne').comp hr_within
  have hconst :
      Filter.Tendsto (fun n : ℕ ↦ Real.besselIRatio 0 (K * r n / D) / r n) atTop (nhds 1) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [← (hsc n).2, div_self (hr_ne n)]
  have heq : K / (2 * D) = 1 := tendsto_nhds_unique hslope hconst
  have h2D : 2 * D ≠ 0 := by linarith
  exact (div_eq_one_iff_eq h2D).mp heq

/-- Critical coupling threshold in terms of uniform noise amplitude $\eta$:
since $D = \eta^2 / 24$, $K_c = 2D = \eta^2 / 12$ (Section II, line 125 & Eq. 20). -/
theorem criticalCoupling_eq_noiseSq_div_twelve {K η : ℝ} (hη : η ≠ 0) {r : ℕ → ℝ}
    (hr_ne : ∀ n, r n ≠ 0) (hr_lim : Filter.Tendsto r atTop (nhds 0))
    (hsc : ∀ n, IsSelfConsistentOrderParam K (noiseDiffusionCoeff η) (r n)) :
    K = η ^ 2 / 12 := by
  rw [criticalCoupling_eq_two_mul_diffusion (noiseDiffusionCoeff_pos hη) hr_ne hr_lim hsc,
    two_mul_noiseDiffusionCoeff]

/-! ### Complete phase transition characterization ($K \le 2D$ vs. $K > 2D$) -/

/-- Strict sublinearity $I_1(\kappa) / I_0(\kappa) < \kappa / 2$ for every $\kappa > 0$. -/
theorem besselIRatio_zero_lt_half_mul {κ : ℝ} (hκ : 0 < κ) :
    Real.besselIRatio 0 κ < κ / 2 := by
  by_contra hle
  push Not at hle
  let g : ℝ → ℝ := fun t ↦ Real.besselIRatio 0 t - t / 2
  have hg_cont : Continuous g :=
    (Real.continuous_besselIRatio (by norm_num : (-1 : ℝ) < 0)).sub (continuous_id.div_const 2)
  obtain ⟨c, hc_mem, hc_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hκ.le) hg_cont.continuousOn
  have hg0 : g 0 = 0 := by simp [g, Real.besselIRatio_zero]
  have hgκ : 0 ≤ g κ := sub_nonneg.mpr hle
  have hgc : 0 ≤ g c := hgκ.trans (hc_max ⟨hκ.le, le_rfl⟩)
  obtain ⟨m, hm_pos, hm_le, hm_max, hgm⟩ :
      ∃ m, 0 < m ∧ m ≤ κ ∧ IsMaxOn g (Set.Icc 0 κ) m ∧ 0 ≤ g m := by
    by_cases hc0 : c = 0
    · subst hc0
      have hκ_max : IsMaxOn g (Set.Icc 0 κ) κ := by
        intro t ht
        calc
          g t ≤ g 0 := hc_max ht
          _ = 0 := hg0
          _ ≤ g κ := hgκ
      exact ⟨κ, hκ, le_rfl, hκ_max, hgκ⟩
    · exact ⟨c, lt_of_le_of_ne hc_mem.1 (Ne.symm hc0), hc_mem.2, hc_max, hgc⟩
  have hderiv_ratio := Real.hasDerivAt_besselIRatio (by norm_num : (-1 : ℝ) < 0) hm_pos.ne'
  have hderiv_lin : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) m := by
    simpa using (hasDerivAt_id m).div_const (2 : ℝ)
  have hderiv_g :
      HasDerivAt g (1 / 2 - Real.besselIRatio 0 m / m - Real.besselIRatio 0 m ^ 2) m := by
    have hsub := hderiv_ratio.sub hderiv_lin
    have hval :
        1 - (2 * (0 : ℝ) + 1) / m * Real.besselIRatio 0 m - Real.besselIRatio 0 m ^ 2 - 1 / 2 =
          1 / 2 - Real.besselIRatio 0 m / m - Real.besselIRatio 0 m ^ 2 := by
      ring
    rwa [hval] at hsub
  have hm_half : m / 2 ≤ Real.besselIRatio 0 m := sub_nonneg.mp hgm
  have hdiv_ge : 1 / 2 ≤ Real.besselIRatio 0 m / m := by
    calc
      (1 / 2 : ℝ) = (m / 2) / m := by field_simp [hm_pos.ne']
      _ ≤ Real.besselIRatio 0 m / m := div_le_div_of_nonneg_right hm_half hm_pos.le
  have hsq_pos : 0 < Real.besselIRatio 0 m ^ 2 := by
    have hpos_ratio : 0 < Real.besselIRatio 0 m := lt_of_lt_of_le (half_pos hm_pos) hm_half
    exact sq_pos_of_pos hpos_ratio
  have hd_neg : 1 / 2 - Real.besselIRatio 0 m / m - Real.besselIRatio 0 m ^ 2 < 0 := by
    linarith
  have hslope_tend :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hderiv_g).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Iio 0) (t := {0}ᶜ) (fun _ hh ↦ ne_of_lt hh))
  have hslope_nonneg :
      ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Iio 0), 0 ≤ h⁻¹ • (g (m + h) - g m) := by
    have hmem : Set.Ioo (-m) 0 ∈ nhdsWithin (0 : ℝ) (Set.Iio 0) :=
      Ioo_mem_nhdsLT (neg_lt_zero.mpr hm_pos)
    filter_upwards [hmem] with h hh
    have hmh_mem : m + h ∈ Set.Icc 0 κ := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have hdiff_nonpos : g (m + h) - g m ≤ 0 := sub_nonpos.mpr (hm_max hmh_mem)
    have hinv_nonpos : h⁻¹ ≤ 0 := (inv_lt_zero.mpr hh.2).le
    rw [smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos hinv_nonpos hdiff_nonpos
  have hd_nonneg : 0 ≤ 1 / 2 - Real.besselIRatio 0 m / m - Real.besselIRatio 0 m ^ 2 :=
    ge_of_tendsto hslope_tend hslope_nonneg
  exact not_lt_of_ge hd_nonneg hd_neg

/-- Subcritical incoherent uniqueness (Section III.A, Eqs. 19–20): for $D > 0$ and $0 \le K \le 2D$,
$r = 0$ is the unique nonnegative self-consistent order parameter. -/
theorem eq_zero_of_isSelfConsistentOrderParam_of_le {K D r : ℝ} (hD : 0 < D) (hK0 : 0 ≤ K)
    (hK : K ≤ 2 * D) (hsc : IsSelfConsistentOrderParam K D r) :
    r = 0 := by
  by_contra hr0
  have hr_pos : 0 < r := lt_of_le_of_ne hsc.1 (Ne.symm hr0)
  have hK_pos : 0 < K := by
    by_contra hK_le
    have hK_eq : K = 0 := le_antisymm (not_lt.mp hK_le) hK0
    have h0 := hsc.2
    rw [hK_eq, zero_mul, zero_div, Real.besselIRatio_zero] at h0
    exact hr0 h0
  have hκ_pos : 0 < K * r / D := div_pos (mul_pos hK_pos hr_pos) hD
  have hlt := besselIRatio_zero_lt_half_mul hκ_pos
  rw [← hsc.2] at hlt
  have hbound : K * r / D / 2 ≤ r := by
    have h2D : 0 < 2 * D := by linarith
    calc
      K * r / D / 2 = (K / (2 * D)) * r := by ring
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right ((div_le_one h2D).mpr hK) hsc.1
      _ = r := one_mul r
  linarith

/-- Supercritical synchronized existence (Section III.A, Eqs. 19–20): for $D > 0$ and $K > 2D$,
there exists a nontrivial synchronized order parameter $r \in (0, 1)$ solving
$r = I_1(Kr/D) / I_0(Kr/D)$. -/
theorem exists_pos_isSelfConsistentOrderParam_of_gt {K D : ℝ} (hD : 0 < D) (hK : 2 * D < K) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, IsSelfConsistentOrderParam K D r := by
  have hK_pos : 0 < K := by linarith
  let f : ℝ → ℝ := fun r ↦ Real.besselIRatio 0 (K * r / D) - r
  have hf_cont : Continuous f :=
    ((Real.continuous_besselIRatio (by norm_num : (-1 : ℝ) < 0)).comp
      ((continuous_const.mul continuous_id).div_const D)).sub continuous_id
  have hf1 : f 1 < 0 := by
    dsimp only [f]
    have hlt := Real.besselIRatio_lt_one (by norm_num : (-1 / 2 : ℝ) ≤ 0) (K * 1 / D)
    linarith
  have hslope_gt : 1 < K / (2 * D) := (one_lt_div (by linarith : 0 < 2 * D)).mpr hK
  have hev_slope :
      ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), 1 < Real.besselIRatio 0 (K * r / D) / r := by
    have ht := (tendsto_besselIRatio_orderParam_slope hK_pos.ne' hD.ne').mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {0}ᶜ) (fun _ hr ↦ hr.ne'))
    exact ht.eventually (Ioi_mem_nhds hslope_gt)
  have hev_Ioo : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨r₀, hr₀_Ioo, hr₀_slope⟩ := (hev_Ioo.and hev_slope).exists
  have hfr₀ : 0 < f r₀ := by
    dsimp only [f]
    have hgt : r₀ < Real.besselIRatio 0 (K * r₀ / D) := (one_lt_div hr₀_Ioo.1).mp hr₀_slope
    linarith
  obtain ⟨r, hr_Icc, hfr⟩ :=
    intermediate_value_Icc' hr₀_Ioo.2.le hf_cont.continuousOn ⟨hf1.le, hfr₀.le⟩
  have hr_pos : 0 < r := lt_of_lt_of_le hr₀_Ioo.1 hr_Icc.1
  have hr_lt_one : r < 1 := by
    refine lt_of_le_of_ne hr_Icc.2 ?_
    intro hr1
    rw [hr1] at hfr
    linarith
  have hr_eq : r = Real.besselIRatio 0 (K * r / D) := by
    dsimp only [f] at hfr
    linarith
  exact ⟨r, ⟨hr_pos, hr_lt_one⟩, hr_pos.le, hr_eq⟩

/-- Explicit branch parameterization $K(r) = D A_0^{-1}(r) / r$ for nontrivial stationary order
parameters $r \in (0, 1)$ when $D > 0$. -/
theorem isSelfConsistentOrderParam_iff_eq_mul_besselIRatioInv {K D r : ℝ} (hD : 0 < D)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    IsSelfConsistentOrderParam K D r ↔ K = D * Real.besselIRatioInv 0 r / r := by
  have hr_Ioo : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  rw [isSelfConsistentOrderParam_iff]
  refine ⟨fun ⟨_, hsc⟩ ↦ ?_, fun hK ↦ ⟨hr.1.le, ?_⟩⟩
  · have hinv := congrArg (Real.besselIRatioInv 0) hsc
    rw [Real.besselIRatioInv_besselIRatio (by norm_num : (-1 / 2 : ℝ) ≤ 0)] at hinv
    have hr0 : r ≠ 0 := hr.1.ne'
    have hD0 : D ≠ 0 := hD.ne'
    calc
      K = D * (K * r / D) / r := by field_simp [hr0, hD0]
      _ = D * Real.besselIRatioInv 0 r / r := by rw [← hinv]
  · have hr0 : r ≠ 0 := hr.1.ne'
    have hD0 : D ≠ 0 := hD.ne'
    have harg : K * r / D = Real.besselIRatioInv 0 r := by
      rw [hK]
      field_simp [hr0, hD0]
    rw [harg, Real.besselIRatio_besselIRatioInv (by norm_num : (-1 / 2 : ℝ) ≤ 0) hr_Ioo]

/-- Any nontrivial self-consistent order parameter $r \in (0, 1)$ for $D > 0$ requires strictly
supercritical coupling $K > 2D$. -/
theorem two_mul_diffusion_lt_of_isSelfConsistentOrderParam_pos {K D r : ℝ} (hD : 0 < D)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hsc : IsSelfConsistentOrderParam K D r) :
    2 * D < K := by
  by_contra hle
  push Not at hle
  have hK0 : 0 ≤ K := by
    by_contra hK_neg
    push Not at hK_neg
    have harg_neg : K * r / D < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hK_neg hr.1) hD
    have hpos_arg : 0 < -(K * r / D) := neg_pos.mpr harg_neg
    have hratio_neg : Real.besselIRatio 0 (K * r / D) < 0 := by
      have h := Real.besselIRatio_neg 0 (-(K * r / D))
      rw [neg_neg] at h
      rw [h]
      exact neg_lt_zero.mpr (Real.besselIRatio_pos (by norm_num : (-1 : ℝ) < 0) hpos_arg)
    linarith [hr.1, hsc.2]
  exact hr.1.ne' (eq_zero_of_isSelfConsistentOrderParam_of_le hD hK0 hle hsc)

/-- Threshold limit $\lim_{r \to 0^+} D A_0^{-1}(r) / r = 2D$ along the nontrivial branch. -/
theorem tendsto_criticalCouplingCurve_nhdsGT_zero (D : ℝ) :
    Filter.Tendsto (fun r : ℝ ↦ D * Real.besselIRatioInv 0 r / r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * D)) := by
  have hd := Real.hasDerivAt_besselIRatioInv_zero (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  have hslope :
      Filter.Tendsto (fun r : ℝ ↦ Real.besselIRatioInv 0 r / r)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {0}ᶜ) (fun _ hr ↦ hr.ne'))
    have h0 : Real.besselIRatioInv 0 0 = 0 :=
      Real.besselIRatioInv_zero (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    have hlim : 2 * ((0 : ℝ) + 1) = 2 := by ring
    rw [hlim] at h1
    refine h1.congr fun r ↦ ?_
    rw [zero_add, h0, sub_zero, smul_eq_mul, inv_mul_eq_div]
  have hmul := hslope.const_mul D
  have h2D : D * 2 = 2 * D := by ring
  rw [h2D] at hmul
  refine hmul.congr fun r ↦ ?_
  ring

/-- Near-threshold quadratic coupling scaling $K(r) - 2D = O(r^2)$ as $r \to 0^+$ along the
synchronized branch $K(r) = D A_0^{-1}(r) / r$, corresponding to $r \propto (K - K_c)^{1/2}$
near $K_c = 2D$ (Section III.A, line 151). -/
theorem criticalCouplingCurve_sub_critical_isBigO (D : ℝ) :
    (fun r : ℝ ↦ D * Real.besselIRatioInv 0 r / r - 2 * D) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun r : ℝ ↦ r ^ 2) := by
  have h0 : Real.besselIRatioInv 0 0 = 0 :=
    Real.besselIRatioInv_zero (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  have hinv_cont : Tendsto (Real.besselIRatioInv 0) (nhds 0) (nhds 0) := by
    have hc := (Real.analyticAt_besselIRatioInv (by norm_num : (-1 / 2 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1)).continuousAt.tendsto
    rwa [h0] at hc
  have hcomp :=
    (Real.besselIRatio_sub_linear_isBigO (by norm_num : (-1 : ℝ) < 0)).comp_tendsto hinv_cont
  have hinv_O : Real.besselIRatioInv 0 =O[nhds 0] (fun r : ℝ ↦ r) := by
    have hd0 := (Real.hasDerivAt_besselIRatioInv_zero (by norm_num : (-1 / 2 : ℝ) ≤ 0)).isBigO_sub
    simpa [h0] using hd0
  have hinv_cube :
      (fun r : ℝ ↦ (Real.besselIRatioInv 0 r) ^ 3) =O[nhds 0] (fun r : ℝ ↦ r ^ 3) :=
    hinv_O.pow 3
  have hsub_cube :
      (fun r : ℝ ↦ r - Real.besselIRatioInv 0 r / 2) =O[nhds 0] (fun r : ℝ ↦ r ^ 3) := by
    refine (hcomp.trans hinv_cube).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with r hr
    dsimp only [Function.comp_apply]
    rw [Real.besselIRatio_besselIRatioInv (by norm_num : (-1 / 2 : ℝ) ≤ 0) hr]
    ring
  have hscaled :
      (fun r : ℝ ↦ D * Real.besselIRatioInv 0 r - 2 * D * r) =O[nhds 0] (fun r : ℝ ↦ r ^ 3) := by
    refine (hsub_cube.const_mul_left (-2 * D)).congr (fun r ↦ ?_) (fun _ ↦ rfl)
    ring
  have hwithin := hscaled.mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hdiv := hwithin.mul (isBigO_refl (fun r : ℝ ↦ r⁻¹) (nhdsWithin 0 (Set.Ioi 0)))
  refine hdiv.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hr0 : r ≠ 0 := hr.ne'
    field_simp [hr0]
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hr0 : r ≠ 0 := hr.ne'
    field_simp [hr0]

end

end

end Papers.arxiv_2312_09581
