module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas L. P. Lundström, Gunnar J.
   Söderbacka, "Analytical approximations of Lotka-Volterra integrals", arXiv:2311.03069,
   https://arxiv.org/abs/2311.03069. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_03069/README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Papers.arxiv_2311_03069.FirstOrderPade

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Two-species Lotka-Volterra nondimensionalization and trajectory bounds

This module formalizes the two-species Lotka-Volterra nondimensionalization, conserved Lyapunov
integral, prey/predator level-return and extremal biomass estimates, and a concrete global
two-species intersection witness via `ODE.globalSolution` from Section 1 of Niklas L. P. Lundström
and Gunnar J. Söderbacka, "Analytical approximations of Lotka-Volterra integrals"
(arXiv:2311.03069, CC0 1.0).

## Main declarations

* `Papers.arxiv_2311_03069.predatorPrey_nondim`: nondimensionalization to
  $s' = (1 - x)s$, $x' = \alpha x(s - 1)$.
* `Papers.arxiv_2311_03069.lyapunovInvariant`,
  `Papers.arxiv_2311_03069.hasDerivAt_lyapunovInvariant_eq_zero`,
  `Papers.arxiv_2311_03069.lyapunovInvariant_eq_const_of_sol`: conserved Lyapunov integral
  $V(x, s) = \frac{1}{\alpha}(x - \ln x) + s - \ln s$.
* `Papers.arxiv_2311_03069.prey_intersection_bounds`,
  `Papers.arxiv_2311_03069.predator_intersection_bounds`,
  `Papers.arxiv_2311_03069.predator_extremal_bounds`,
  `Papers.arxiv_2311_03069.prey_extremal_bounds`,
  `Papers.arxiv_2311_03069.exists_two_species_intersection_witness`: trajectory intersection and
  extremal biomass estimates and a concrete global witness.

## Source correspondence

* `LV_2024_05.tex` lines 132–160:
  `Papers.arxiv_2311_03069.predatorPrey_nondim`, `Papers.arxiv_2311_03069.lyapunovInvariant`,
  `Papers.arxiv_2311_03069.hasDerivAt_lyapunovInvariant_eq_zero`,
  `Papers.arxiv_2311_03069.lyapunovInvariant_eq_const_of_sol`.
* `LV_2024_05.tex` lines 172–216:
  `Papers.arxiv_2311_03069.prey_intersection_bounds`,
  `Papers.arxiv_2311_03069.predator_intersection_bounds`,
  `Papers.arxiv_2311_03069.predator_extremal_bounds`,
  `Papers.arxiv_2311_03069.prey_extremal_bounds`,
  `Papers.arxiv_2311_03069.exists_two_species_intersection_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_03069

open Filter MeasureTheory Set Topology
open scoped NNReal

/-! ### Lotka-Volterra nondimensionalization, invariant, and intersection bounds -/

/-- Nondimensionalization of the standard Lotka-Volterra system
$S' = a S - b S X$, $X' = c S X - d X$ ($a, b, c, d > 0$) via
$x(\tau) = \frac{b}{a} X(\tau / a)$, $s(\tau) = \frac{c}{d} S(\tau / a)$, and $\alpha = d / a$. -/
theorem predatorPrey_nondim {a b c d τ : ℝ} {S X : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hS : HasDerivAt S (a * S (τ / a) - b * S (τ / a) * X (τ / a)) (τ / a))
    (hX : HasDerivAt X (c * S (τ / a) * X (τ / a) - d * X (τ / a)) (τ / a)) :
    let x : ℝ → ℝ := fun u ↦ (b / a) * X (u / a)
    let s : ℝ → ℝ := fun u ↦ (c / d) * S (u / a)
    let α : ℝ := d / a
    HasDerivAt s ((1 - x τ) * s τ) τ ∧ HasDerivAt x (α * x τ * (s τ - 1)) τ ∧ 0 < α ∧
    (0 < x τ ↔ 0 < X (τ / a)) ∧ (0 < s τ ↔ 0 < S (τ / a)) := by
  intro x s α
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / a) (1 / a) τ := by
    simpa [one_div] using (hasDerivAt_id τ).div_const a
  refine ⟨((hS.comp τ hdiv).const_mul (c / d)).congr_deriv ?_,
    ((hX.comp τ hdiv).const_mul (b / a)).congr_deriv ?_, div_pos hd ha,
    mul_pos_iff_of_pos_left (div_pos hb ha), mul_pos_iff_of_pos_left (div_pos hc hd)⟩
  · dsimp only [x, s]; field_simp [ha.ne', hd.ne']
  · dsimp only [x, s, α]; field_simp [ha.ne', hd.ne']

/-- Lyapunov invariant $V(x, s) = \frac{1}{\alpha}(x - \ln x) + s - \ln s$. -/
noncomputable def lyapunovInvariant (α x s : ℝ) : ℝ :=
  (x - Real.log x) / α + s - Real.log s

/-- Definitional unfolding of `lyapunovInvariant`. -/
theorem lyapunovInvariant_def :
    lyapunovInvariant = fun α x s ↦ (x - Real.log x) / α + s - Real.log s := by rfl
@[simp, grind =] theorem lyapunovInvariant_apply (α x s : ℝ) :
    lyapunovInvariant α x s = (x - Real.log x) / α + s - Real.log s := by rfl

/-- Time derivative of `lyapunovInvariant` vanishes along a positive Lotka-Volterra solution. -/
theorem hasDerivAt_lyapunovInvariant_eq_zero {α τ : ℝ} {x s : ℝ → ℝ}
    (hα : 0 < α) (hx0 : 0 < x τ) (hs0 : 0 < s τ)
    (hs : HasDerivAt s ((1 - x τ) * s τ) τ) (hx : HasDerivAt x (α * x τ * (s τ - 1)) τ) :
    HasDerivAt (fun u ↦ lyapunovInvariant α (x u) (s u)) 0 τ := by
  simp_rw [lyapunovInvariant_def]
  have hlx : HasDerivAt (fun u ↦ Real.log (x u)) ((x τ)⁻¹ * (α * x τ * (s τ - 1))) τ :=
    (Real.hasDerivAt_log hx0.ne').comp τ hx
  have hls : HasDerivAt (fun u ↦ Real.log (s u)) ((s τ)⁻¹ * ((1 - x τ) * s τ)) τ :=
    (Real.hasDerivAt_log hs0.ne').comp τ hs
  refine ((((hx.sub hlx).div_const α).add hs).sub hls).congr_deriv ?_
  field_simp [hα.ne', hx0.ne', hs0.ne']; ring

/-- Constancy of `lyapunovInvariant` along any positive trajectory on $[\tau_0, \tau_1]$. -/
theorem lyapunovInvariant_eq_const_of_sol {α τ₀ τ₁ : ℝ} {x s : ℝ → ℝ}
    (hα : 0 < α) (hτ : τ₀ ≤ τ₁)
    (hx_pos : ∀ τ ∈ Set.Icc τ₀ τ₁, 0 < x τ) (hs_pos : ∀ τ ∈ Set.Icc τ₀ τ₁, 0 < s τ)
    (hs_ode : ∀ τ ∈ Set.Icc τ₀ τ₁, HasDerivAt s ((1 - x τ) * s τ) τ)
    (hx_ode : ∀ τ ∈ Set.Icc τ₀ τ₁, HasDerivAt x (α * x τ * (s τ - 1)) τ) :
    ∀ τ ∈ Set.Icc τ₀ τ₁, lyapunovInvariant α (x τ) (s τ) = lyapunovInvariant α (x τ₀) (s τ₀) := by
  let V : ℝ → ℝ := fun τ ↦ lyapunovInvariant α (x τ) (s τ)
  have hV_deriv : ∀ τ ∈ Set.Icc τ₀ τ₁, HasDerivAt V 0 τ := fun τ hmem ↦
    hasDerivAt_lyapunovInvariant_eq_zero hα (hx_pos τ hmem) (hs_pos τ hmem)
      (hs_ode τ hmem) (hx_ode τ hmem)
  have hV_cont : ContinuousOn V (Set.Icc τ₀ τ₁) := fun τ hmem ↦
    (hV_deriv τ hmem).continuousAt.continuousWithinAt
  have hmono : MonotoneOn V (Set.Icc τ₀ τ₁) :=
    monotoneOn_of_deriv_nonneg (convex_Icc τ₀ τ₁) hV_cont
      (fun τ hmem ↦ (hV_deriv τ (interior_subset hmem)).differentiableAt.differentiableWithinAt)
      fun τ hmem ↦ by rw [(hV_deriv τ (interior_subset hmem)).deriv]
  have hanti : AntitoneOn V (Set.Icc τ₀ τ₁) :=
    antitoneOn_of_deriv_nonpos (convex_Icc τ₀ τ₁) hV_cont
      (fun τ hmem ↦ (hV_deriv τ (interior_subset hmem)).differentiableAt.differentiableWithinAt)
      fun τ hmem ↦ by rw [(hV_deriv τ (interior_subset hmem)).deriv]
  intro τ hmem
  exact le_antisymm (hanti ⟨le_rfl, hτ⟩ hmem hmem.1) (hmono ⟨le_rfl, hτ⟩ hmem hmem.1)

private lemma intersection_bounds_of_log_sub_eq {y₀ y₁ : ℝ}
    (hy₀ : 1 < y₀) (hy₁_pos : 0 < y₁) (hy₁_lt : y₁ < 1)
    (heq : y₁ - Real.log y₁ = y₀ - Real.log y₀) :
    let Y := y₀ * Real.exp (-y₀)
    y₁ = invIntegralFactor y₀ * y₀ * Real.exp (-y₀) ∧
    y₁ = -Real.lambertW (-y₀ * Real.exp (-y₀)) ∧
    1 < padeLowerBound Y ∧ padeLowerBound Y < (y₁ / y₀) * Real.exp y₀ ∧
    (y₁ / y₀) * Real.exp y₀ < padeUpperBound Y ∧
    padeUpperBound Y < padeLinearBound Y ∧ padeLinearBound Y < Real.exp 1 := by
  intro Y
  have hsol : y₁ = invIntegralSol y₀ := invIntegralSol_unique hy₀ hy₁_pos hy₁_lt heq
  have hy₁_mul : y₁ = invIntegralFactor y₀ * y₀ * Real.exp (-y₀) := by
    rw [hsol, invIntegralSol_eq_mul hy₀, mul_assoc]
  have hy₁_W : y₁ = -Real.lambertW (-y₀ * Real.exp (-y₀)) := by rw [hsol, invIntegralSol_apply]
  have hratio : (y₁ / y₀) * Real.exp y₀ = invIntegralFactor y₀ := by
    rw [hy₁_mul]
    have hexp : Real.exp (-y₀) * Real.exp y₀ = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hy₀0 : y₀ ≠ 0 := (zero_lt_one.trans hy₀).ne'
    calc invIntegralFactor y₀ * y₀ * Real.exp (-y₀) / y₀ * Real.exp y₀
        = invIntegralFactor y₀ * (Real.exp (-y₀) * Real.exp y₀) := by field_simp [hy₀0]
      _ = invIntegralFactor y₀ := by rw [hexp, mul_one]
  rcases invIntegralFactor_bounds hy₀ with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨hy₁_mul, hy₁_W, h1, by simpa [hratio] using h2, by simpa [hratio] using h3, h4, h5⟩

/-- Prey-level intersection estimate on $[\tau_0, \tau_1]$ when $x(\tau_1) = x(\tau_0)$ and
$s(\tau_0) > 1 > s(\tau_1) > 0$. -/
theorem prey_intersection_bounds {α τ₀ τ₁ : ℝ} {x s : ℝ → ℝ}
    (hα : 0 < α) (hτ : τ₀ ≤ τ₁)
    (hx_pos : ∀ τ ∈ Set.Icc τ₀ τ₁, 0 < x τ) (hs_pos : ∀ τ ∈ Set.Icc τ₀ τ₁, 0 < s τ)
    (hs_ode : ∀ τ ∈ Set.Icc τ₀ τ₁, HasDerivAt s ((1 - x τ) * s τ) τ)
    (hx_ode : ∀ τ ∈ Set.Icc τ₀ τ₁, HasDerivAt x (α * x τ * (s τ - 1)) τ)
    (hx_ret : x τ₁ = x τ₀) (hs₀ : 1 < s τ₀) (hs₁ : s τ₁ < 1) :
    let s₀ := s τ₀; let s₁ := s τ₁; let Y := s₀ * Real.exp (-s₀)
    s₁ = invIntegralFactor s₀ * s₀ * Real.exp (-s₀) ∧
    s₁ = -Real.lambertW (-s₀ * Real.exp (-s₀)) ∧
    1 < padeLowerBound Y ∧ padeLowerBound Y < (s₁ / s₀) * Real.exp s₀ ∧
    (s₁ / s₀) * Real.exp s₀ < padeUpperBound Y ∧
    padeUpperBound Y < padeLinearBound Y ∧ padeLinearBound Y < Real.exp 1 := by
  have hV := lyapunovInvariant_eq_const_of_sol hα hτ hx_pos hs_pos hs_ode hx_ode τ₁ ⟨hτ, le_rfl⟩
  simp only [lyapunovInvariant_apply, hx_ret] at hV
  exact intersection_bounds_of_log_sub_eq hs₀ (hs_pos τ₁ ⟨hτ, le_rfl⟩) hs₁ (by linarith)

/-- Predator-level intersection estimate on $[\tau_0, \tau_1]$ when $s(\tau_1) = s(\tau_0)$ and
$x(\tau_0) > 1 > x(\tau_1) > 0$. -/
theorem predator_intersection_bounds {α τ₀ τ₁ : ℝ} {x s : ℝ → ℝ}
    (hα : 0 < α) (hτ : τ₀ ≤ τ₁)
    (hx_pos : ∀ τ ∈ Set.Icc τ₀ τ₁, 0 < x τ) (hs_pos : ∀ τ ∈ Set.Icc τ₀ τ₁, 0 < s τ)
    (hs_ode : ∀ τ ∈ Set.Icc τ₀ τ₁, HasDerivAt s ((1 - x τ) * s τ) τ)
    (hx_ode : ∀ τ ∈ Set.Icc τ₀ τ₁, HasDerivAt x (α * x τ * (s τ - 1)) τ)
    (hs_ret : s τ₁ = s τ₀) (hx₀ : 1 < x τ₀) (hx₁ : x τ₁ < 1) :
    let x₀ := x τ₀; let x₁ := x τ₁; let Y := x₀ * Real.exp (-x₀)
    x₁ = invIntegralFactor x₀ * x₀ * Real.exp (-x₀) ∧
    x₁ = -Real.lambertW (-x₀ * Real.exp (-x₀)) ∧
    1 < padeLowerBound Y ∧ padeLowerBound Y < (x₁ / x₀) * Real.exp x₀ ∧
    (x₁ / x₀) * Real.exp x₀ < padeUpperBound Y ∧
    padeUpperBound Y < padeLinearBound Y ∧ padeLinearBound Y < Real.exp 1 := by
  have hV := lyapunovInvariant_eq_const_of_sol hα hτ hx_pos hs_pos hs_ode hx_ode τ₁ ⟨hτ, le_rfl⟩
  simp only [lyapunovInvariant_apply, hs_ret] at hV
  have hx_eq : x τ₁ - Real.log (x τ₁) = x τ₀ - Real.log (x τ₀) :=
    (div_left_inj₀ hα.ne').mp (by linarith)
  exact intersection_bounds_of_log_sub_eq hx₀ (hx_pos τ₁ ⟨hτ, le_rfl⟩) hx₁ hx_eq

/-- Isocline characterization for the predator biomass: along a positive solution, $x'(\tau) = 0$
if and only if $s(\tau) = 1$. -/
theorem hasDerivAt_x_eq_zero_iff_prey_eq_one {α τ : ℝ} {x s : ℝ → ℝ}
    (hα : 0 < α) (hx0 : 0 < x τ) (hx : HasDerivAt x (α * x τ * (s τ - 1)) τ) :
    HasDerivAt x 0 τ ↔ s τ = 1 := by
  refine ⟨fun h0 ↦ ?_, fun hs1 ↦ by rwa [hs1, sub_self, mul_zero] at hx⟩
  rcases mul_eq_zero.mp (hx.unique h0) with hax | hs1
  · exfalso; linarith [mul_pos hα hx0]
  · exact sub_eq_zero.mp hs1

/-- Isocline characterization for the prey biomass: along a positive solution, $s'(\tau) = 0$
if and only if $x(\tau) = 1$. -/
theorem hasDerivAt_s_eq_zero_iff_predator_eq_one {τ : ℝ} {x s : ℝ → ℝ}
    (hs0 : 0 < s τ) (hs : HasDerivAt s ((1 - x τ) * s τ) τ) :
    HasDerivAt s 0 τ ↔ x τ = 1 := by
  refine ⟨fun h0 ↦ ?_, fun hx1 ↦ by rwa [hx1, sub_self, zero_mul] at hs⟩
  rcases mul_eq_zero.mp (hs.unique h0) with hx1 | hs_zero
  · linarith
  · exfalso; linarith

/-- Extremal predator biomass bounds between a local maximum $x_{\max} > 1$ and local minimum
$x_{\min} < 1$. -/
theorem predator_extremal_bounds {α τ_max τ_min : ℝ} {x s : ℝ → ℝ} (hα : 0 < α)
    (hx_pos : ∀ τ ∈ Set.Icc (min τ_max τ_min) (max τ_max τ_min), 0 < x τ)
    (hs_pos : ∀ τ ∈ Set.Icc (min τ_max τ_min) (max τ_max τ_min), 0 < s τ)
    (hs_ode : ∀ τ ∈ Set.Icc (min τ_max τ_min) (max τ_max τ_min), HasDerivAt s ((1 - x τ) * s τ) τ)
    (hx_ode : ∀ τ ∈ Set.Icc (min τ_max τ_min) (max τ_max τ_min),
      HasDerivAt x (α * x τ * (s τ - 1)) τ)
    (hmax : IsLocalMax x τ_max) (hmin : IsLocalMin x τ_min)
    (hx_max : 1 < x τ_max) (hx_min : x τ_min < 1) :
    let x₀ := x τ_max; let x₁ := x τ_min; let Y := x₀ * Real.exp (-x₀)
    x₁ = invIntegralFactor x₀ * x₀ * Real.exp (-x₀) ∧
    x₁ = -Real.lambertW (-x₀ * Real.exp (-x₀)) ∧
    1 < padeLowerBound Y ∧ padeLowerBound Y < (x₁ / x₀) * Real.exp x₀ ∧
    (x₁ / x₀) * Real.exp x₀ < padeUpperBound Y ∧
    padeUpperBound Y < padeLinearBound Y ∧ padeLinearBound Y < Real.exp 1 := by
  have hm1 : τ_max ∈ Set.Icc (min τ_max τ_min) (max τ_max τ_min) :=
    ⟨min_le_left _ _, le_max_left _ _⟩
  have hm2 : τ_min ∈ Set.Icc (min τ_max τ_min) (max τ_max τ_min) :=
    ⟨min_le_right _ _, le_max_right _ _⟩
  have hs_max : s τ_max = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (hmax.hasDerivAt_eq_zero
    (hx_ode τ_max hm1))).resolve_left (mul_pos hα (hx_pos τ_max hm1)).ne')
  have hs_min : s τ_min = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (hmin.hasDerivAt_eq_zero
    (hx_ode τ_min hm2))).resolve_left (mul_pos hα (hx_pos τ_min hm2)).ne')
  have hVc := lyapunovInvariant_eq_const_of_sol hα min_le_max hx_pos hs_pos hs_ode hx_ode
  have hV := (hVc τ_min hm2).trans (hVc τ_max hm1).symm
  simp only [lyapunovInvariant_apply, hs_min, hs_max] at hV
  exact intersection_bounds_of_log_sub_eq hx_max (hx_pos τ_min hm2) hx_min
    ((div_left_inj₀ hα.ne').mp (by linarith))

/-- Extremal prey biomass bounds between a local maximum $s_{\max} > 1$ and local minimum
$s_{\min} < 1$. -/
theorem prey_extremal_bounds {α τ_max τ_min : ℝ} {x s : ℝ → ℝ} (hα : 0 < α)
    (hx_pos : ∀ τ ∈ Set.Icc (min τ_max τ_min) (max τ_max τ_min), 0 < x τ)
    (hs_pos : ∀ τ ∈ Set.Icc (min τ_max τ_min) (max τ_max τ_min), 0 < s τ)
    (hs_ode : ∀ τ ∈ Set.Icc (min τ_max τ_min) (max τ_max τ_min), HasDerivAt s ((1 - x τ) * s τ) τ)
    (hx_ode : ∀ τ ∈ Set.Icc (min τ_max τ_min) (max τ_max τ_min),
      HasDerivAt x (α * x τ * (s τ - 1)) τ)
    (hmax : IsLocalMax s τ_max) (hmin : IsLocalMin s τ_min)
    (hs_max : 1 < s τ_max) (hs_min : s τ_min < 1) :
    let s₀ := s τ_max; let s₁ := s τ_min; let Y := s₀ * Real.exp (-s₀)
    s₁ = invIntegralFactor s₀ * s₀ * Real.exp (-s₀) ∧
    s₁ = -Real.lambertW (-s₀ * Real.exp (-s₀)) ∧
    1 < padeLowerBound Y ∧ padeLowerBound Y < (s₁ / s₀) * Real.exp s₀ ∧
    (s₁ / s₀) * Real.exp s₀ < padeUpperBound Y ∧
    padeUpperBound Y < padeLinearBound Y ∧ padeLinearBound Y < Real.exp 1 := by
  have hm1 : τ_max ∈ Set.Icc (min τ_max τ_min) (max τ_max τ_min) :=
    ⟨min_le_left _ _, le_max_left _ _⟩
  have hm2 : τ_min ∈ Set.Icc (min τ_max τ_min) (max τ_max τ_min) :=
    ⟨min_le_right _ _, le_max_right _ _⟩
  have hx_max : x τ_max = 1 := by
    have h := (mul_eq_zero.mp (hmax.hasDerivAt_eq_zero (hs_ode τ_max hm1))).resolve_right
      (hs_pos τ_max hm1).ne'
    linarith
  have hx_min : x τ_min = 1 := by
    have h := (mul_eq_zero.mp (hmin.hasDerivAt_eq_zero (hs_ode τ_min hm2))).resolve_right
      (hs_pos τ_min hm2).ne'
    linarith
  have hVc := lyapunovInvariant_eq_const_of_sol hα min_le_max hx_pos hs_pos hs_ode hx_ode
  have hV := (hVc τ_min hm2).trans (hVc τ_max hm1).symm
  simp only [lyapunovInvariant_apply, hx_min, hx_max] at hV
  exact intersection_bounds_of_log_sub_eq hs_max (hs_pos τ_min hm2) hs_min (by linarith)

/-! ### Concrete global two-species intersection witness -/

private def clamp3 (t : ℝ) : ℝ := max (-3) (min 3 t)

private lemma clamp3_mem (t : ℝ) : clamp3 t ∈ Set.Icc (-3) 3 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clamp3_eq_self {t : ℝ} (ht : t ∈ Set.Icc (-3) 3) : clamp3 t = t := by
  dsimp only [clamp3]; rw [min_eq_right ht.2, max_eq_right ht.1]

private lemma abs_clamp3_sub_le (t₁ t₂ : ℝ) : |clamp3 t₁ - clamp3 t₂| ≤ |t₁ - t₂| := by
  have hmin : |min 3 t₁ - min 3 t₂| ≤ |t₁ - t₂| := by
    rw [abs_le]; rcases le_total 3 t₁ with h1 | h1 <;> rcases le_total 3 t₂ with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, h1, h2] <;> constructor <;>
      linarith [le_abs_self (t₁ - t₂), neg_le_abs (t₁ - t₂)]
  have hmax : |max (-3) (min 3 t₁) - max (-3) (min 3 t₂)| ≤ |min 3 t₁ - min 3 t₂| := by
    rw [abs_le]; rcases le_total (-3) (min 3 t₁) with h1 | h1 <;>
      rcases le_total (-3) (min 3 t₂) with h2 | h2 <;>
      simp only [max_eq_left, max_eq_right, h1, h2] <;> constructor <;>
      linarith [le_abs_self (min 3 t₁ - min 3 t₂), neg_le_abs (min 3 t₁ - min 3 t₂)]
  exact hmax.trans hmin

private noncomputable def twoSpeciesClampedVF (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp (clamp3 p.2) - 1, 1 - Real.exp (clamp3 p.1))

private lemma lipschitzWith_twoSpeciesClampedVF : LipschitzWith 27 twoSpeciesClampedVF := by
  have hexp_lip : LipschitzOnWith 27 Real.exp (Set.Icc (-3) 3) := by
    refine (convex_Icc (-3 : ℝ) 3).lipschitzOnWith_of_nnNorm_deriv_le
      (fun _ _ ↦ Real.differentiableAt_exp) fun t ht ↦ ?_
    rw [Real.deriv_exp, Real.nnNorm_of_nonneg (Real.exp_pos t).le]
    have hexp_le : Real.exp t ≤ 27 := by
      have h1 : Real.exp t ≤ Real.exp (3 : ℕ) := Real.exp_le_exp.mpr (by simpa using ht.2)
      have h2 : Real.exp (3 : ℕ) = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; simp
      have h3 : Real.exp 1 ^ 3 ≤ 27 :=
        (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 3).trans (by norm_num)
      exact h1.trans (h2.le.trans h3)
    exact_mod_cast hexp_le
  refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
  rw [show ((27 : ℝ≥0) : ℝ) = 27 by norm_num, Prod.dist_eq, max_le_iff]
  have hd : ∀ a b : ℝ, |a - b| ≤ dist p₁ p₂ →
      |Real.exp (clamp3 a) - Real.exp (clamp3 b)| ≤ 27 * dist p₁ p₂ := fun a b hab ↦ by
    have h1 := hexp_lip.dist_le_mul (clamp3 a) (clamp3_mem a) (clamp3 b) (clamp3_mem b)
    simp only [NNReal.coe_ofNat, Real.dist_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ((abs_clamp3_sub_le a b).trans hab) (by norm_num))
  have hd1 := hd p₁.1 p₂.1 (by rw [← Real.dist_eq]; exact le_max_left _ _)
  have hd2 := hd p₁.2 p₂.2 (by rw [← Real.dist_eq]; exact le_max_right _ _)
  refine ⟨?_, ?_⟩
  · simpa [twoSpeciesClampedVF, Real.dist_eq] using hd2
  · rw [twoSpeciesClampedVF, twoSpeciesClampedVF, Real.dist_eq]
    dsimp only
    rw [show (1 - Real.exp (clamp3 p₁.1)) - (1 - Real.exp (clamp3 p₂.1)) =
      -(Real.exp (clamp3 p₁.1) - Real.exp (clamp3 p₂.1)) by ring, abs_neg]
    exact hd1

private noncomputable def clampPot (t : ℝ) : ℝ :=
  1 + ∫ s in (0 : ℝ)..t, (Real.exp (clamp3 s) - 1)

private lemma hasDerivAt_clampPot (t : ℝ) : HasDerivAt clampPot (Real.exp (clamp3 t) - 1) t := by
  have hg : Continuous fun s : ℝ ↦ Real.exp (clamp3 s) - 1 := by unfold clamp3; fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_add 1

private lemma clampPot_monotoneOn : MonotoneOn clampPot (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_clampPot x).continuousAt).continuousOn
    (fun s _ ↦ (hasDerivAt_clampPot s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
  rw [interior_Ici] at hs; rw [(hasDerivAt_clampPot s).deriv]
  have hcs : 0 ≤ clamp3 s := le_max_of_le_right (le_min (by norm_num) hs.le)
  linarith [Real.one_le_exp hcs]

private lemma clampPot_antitoneOn : AntitoneOn clampPot (Set.Iic 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
    (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_clampPot x).continuousAt).continuousOn
    (fun s _ ↦ (hasDerivAt_clampPot s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
  rw [interior_Iic] at hs; rw [(hasDerivAt_clampPot s).deriv]
  have hcs : clamp3 s ≤ 0 := max_le (by norm_num) (min_le_of_right_le hs.le)
  linarith [Real.exp_le_one_iff.mpr hcs]

private lemma clampPot_eq_exp_sub {t : ℝ} (ht : t ∈ Set.Icc (-3) 3) :
    clampPot t = Real.exp t - t := by
  have hcongr : ∫ s in (0 : ℝ)..t, (Real.exp (clamp3 s) - 1) =
      ∫ s in (0 : ℝ)..t, (Real.exp s - 1) :=
    intervalIntegral.integral_congr fun _ hs ↦ by
      rw [clamp3_eq_self (Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ht hs)]
  have hint : ∫ s in (0 : ℝ)..t, (Real.exp s - 1) = (Real.exp t - t) - (Real.exp 0 - 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (Real.hasDerivAt_exp s).sub (hasDerivAt_id s))
      ((Real.continuous_exp.sub continuous_const).intervalIntegrable 0 t)
  rw [clampPot, hcongr, hint, Real.exp_zero, sub_zero]; ring

private lemma one_le_clampPot (t : ℝ) : 1 ≤ clampPot t := by
  have h0 : clampPot 0 = 1 := by simp [clampPot]
  rcases le_total 0 t with ht | ht
  · exact h0 ▸ clampPot_monotoneOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  · exact h0 ▸ clampPot_antitoneOn ht (le_rfl : (0 : ℝ) ∈ Set.Iic 0) ht

private lemma abs_lt_three_of_clampPot_lt_two {t : ℝ} (ht : clampPot t < 2) : -3 < t ∧ t < 3 := by
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hval : clampPot (-3) = Real.exp (-3) + 3 := by
      simpa using clampPot_eq_exp_sub (by norm_num : (-3 : ℝ) ∈ Set.Icc (-3) 3)
    have hle_val := clampPot_antitoneOn (hle.trans (by norm_num)) (by norm_num : (-3 : ℝ) ≤ 0) hle
    linarith [Real.exp_pos (-3)]
  · by_contra hle; push Not at hle
    have hval : clampPot 3 = Real.exp 3 - 3 :=
      clampPot_eq_exp_sub (by norm_num : (3 : ℝ) ∈ Set.Icc (-3) 3)
    have hle_val := clampPot_monotoneOn (by norm_num : (0 : ℝ) ≤ 3) (by linarith : (0 : ℝ) ≤ t) hle
    have hexp3 : (8 : ℝ) < Real.exp 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have h2 := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num : 3 ≠ 0)
      norm_num at h2
      simpa using h2
    linarith

private lemma v_sub_le_neg_of_u_ge_log2 {u v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hv_ode : ∀ t, HasDerivAt v (1 - Real.exp (u t)) t)
    (hu : ∀ t ∈ Set.Icc a b, Real.log 2 ≤ u t) : v b - v a ≤ -(b - a) := by
  have hd : ∀ t, HasDerivAt (fun r ↦ v r + r) (2 - Real.exp (u t)) t := fun t ↦
    ((hv_ode t).add (hasDerivAt_id t)).congr_deriv (by ring)
  have hanti : AntitoneOn (fun r ↦ v r + r) (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hd t).deriv]
    have hexp : 2 ≤ Real.exp (u t) := by
      simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
        Real.exp_le_exp.mpr (hu t (interior_subset ht))
    linarith
  have hle := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  linarith

/-- Concrete intended-domain witness for `predatorPrey_nondim` and `prey_intersection_bounds`:
the global positive Lotka-Volterra trajectory with $\alpha = 1$ starting at $(x(0), s(0)) = (2, 2)$
returns to $x(\tau_1) = 2$ at some $\tau_1 > 0$ with $0 < s(\tau_1) < 1$ and satisfies the
two-sided Padé intersection bounds. -/
theorem exists_two_species_intersection_witness :
    ∃ (x s : ℝ → ℝ) (τ₁ : ℝ),
      0 < τ₁ ∧ x 0 = 2 ∧ s 0 = 2 ∧ x τ₁ = 2 ∧ 0 < s τ₁ ∧ s τ₁ < 1 ∧
      (∀ τ, 0 < x τ ∧ 0 < s τ) ∧
      (∀ τ, HasDerivAt s ((1 - x τ) * s τ) τ) ∧
      (∀ τ, HasDerivAt x (1 * x τ * (s τ - 1)) τ) ∧
      (let Y := s 0 * Real.exp (-s 0)
       s τ₁ = invIntegralFactor (s 0) * s 0 * Real.exp (-s 0) ∧
       s τ₁ = -Real.lambertW (-s 0 * Real.exp (-s 0)) ∧
       1 < padeLowerBound Y ∧ padeLowerBound Y < (s τ₁ / s 0) * Real.exp (s 0) ∧
       (s τ₁ / s 0) * Real.exp (s 0) < padeUpperBound Y ∧
       padeUpperBound Y < padeLinearBound Y ∧ padeLinearBound Y < Real.exp 1) := by
  let γ := ODE.globalSolution twoSpeciesClampedVF lipschitzWith_twoSpeciesClampedVF
    (Real.log 2, Real.log 2)
  have hγ0 : γ 0 = (Real.log 2, Real.log 2) := ODE.globalSolution_zero _ _ _
  have hγ_d := ODE.hasDerivAt_globalSolution twoSpeciesClampedVF
    lipschitzWith_twoSpeciesClampedVF (Real.log 2, Real.log 2)
  let u : ℝ → ℝ := fun τ ↦ (γ τ).1
  let v : ℝ → ℝ := fun τ ↦ (γ τ).2
  have hu0 : u 0 = Real.log 2 := by simp [u, hγ0]
  have hv0 : v 0 = Real.log 2 := by simp [v, hγ0]
  have hu_d : ∀ τ, HasDerivAt u (Real.exp (clamp3 (v τ)) - 1) τ := fun τ ↦ (hγ_d τ).fst
  have hv_d : ∀ τ, HasDerivAt v (1 - Real.exp (clamp3 (u τ))) τ := fun τ ↦ (hγ_d τ).snd
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun τ ↦ (hu_d τ).continuousAt
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun τ ↦ (hv_d τ).continuousAt
  have hpot_d : ∀ τ, HasDerivAt (fun t ↦ clampPot (u t) + clampPot (v t)) 0 τ := fun τ ↦ by
    refine (((hasDerivAt_clampPot (u τ)).comp τ (hu_d τ)).add
      ((hasDerivAt_clampPot (v τ)).comp τ (hv_d τ))).congr_deriv ?_; ring
  have hpot_const : ∀ τ, clampPot (u τ) + clampPot (v τ) = clampPot (u 0) + clampPot (v 0) :=
    fun τ ↦ is_const_of_deriv_eq_zero (fun t ↦ (hpot_d t).differentiableAt)
      (fun t ↦ (hpot_d t).deriv) τ 0
  have hlog2_mem : Real.log 2 ∈ Set.Icc (-3) 3 := by
    have h0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : Real.log 2 < 1 := by
      simpa [Real.log_exp] using Real.log_lt_log (by norm_num) Real.exp_one_gt_two
    exact ⟨by linarith, by linarith⟩
  have hpot0_lt : clampPot (u 0) + clampPot (v 0) < 3 := by
    rw [hu0, hv0, clampPot_eq_exp_sub hlog2_mem, Real.exp_log (by norm_num)]
    have hlog4 : 1 < Real.log 4 := by
      simpa [Real.log_exp] using
        Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans (by norm_num))
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    linarith
  have hbox : ∀ τ, u τ ∈ Set.Ioo (-3) 3 ∧ v τ ∈ Set.Ioo (-3) 3 := fun τ ↦ by
    have hsum : clampPot (u τ) + clampPot (v τ) < 3 := (hpot_const τ).symm ▸ hpot0_lt
    exact ⟨abs_lt_three_of_clampPot_lt_two (by linarith [one_le_clampPot (v τ)]),
      abs_lt_three_of_clampPot_lt_two (by linarith [one_le_clampPot (u τ)])⟩
  have hu_ode : ∀ τ, HasDerivAt u (Real.exp (v τ) - 1) τ := fun τ ↦ by
    simpa [clamp3_eq_self ⟨(hbox τ).2.1.le, (hbox τ).2.2.le⟩] using hu_d τ
  have hv_ode : ∀ τ, HasDerivAt v (1 - Real.exp (u τ)) τ := fun τ ↦ by
    simpa [clamp3_eq_self ⟨(hbox τ).1.1.le, (hbox τ).1.2.le⟩] using hv_d τ
  let x : ℝ → ℝ := fun τ ↦ Real.exp (u τ)
  let s : ℝ → ℝ := fun τ ↦ Real.exp (v τ)
  have hx0 : x 0 = 2 := by simp [x, hu0, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hs0 : s 0 = 2 := by simp [s, hv0, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hx_ode : ∀ τ, HasDerivAt x (1 * x τ * (s τ - 1)) τ := fun τ ↦ by
    refine ((hu_ode τ).exp).congr_deriv ?_; dsimp only [x, s]; ring
  have hs_ode : ∀ τ, HasDerivAt s ((1 - x τ) * s τ) τ := fun τ ↦ by
    refine ((hv_ode τ).exp).congr_deriv ?_; dsimp only [x, s]; ring
  let S₁ : Set ℝ := Set.Ici 0 ∩ v ⁻¹' Set.Iic 0
  have hS₁_ne : S₁.Nonempty := by
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
    have hv_pos : ∀ τ ≥ 0, 0 < v τ := fun τ hτ ↦ by
      by_contra hle; push Not at hle
      have hm : τ ∈ S₁ := ⟨hτ, hle⟩; rw [hne] at hm; exact hm
    have hu_mono : MonotoneOn u (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hu_cont.continuousOn
        (fun τ _ ↦ (hu_ode τ).differentiableAt.differentiableWithinAt) fun τ hτ ↦ by
          rw [interior_Ici] at hτ; rw [(hu_ode τ).deriv]
          linarith [Real.one_le_exp (hv_pos τ hτ.le).le]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hle := v_sub_le_neg_of_u_ge_log2 (a := 0) (b := Real.log 2 + 1) (by linarith) hv_ode
      fun t ht ↦ hu0 ▸ hu_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.1 ht.1
    linarith [hv_pos (Real.log 2 + 1) (by linarith)]
  let τ_a : ℝ := sInf S₁
  have hS₁_bdd : BddBelow S₁ := ⟨0, fun _ ht ↦ ht.1⟩
  have hτa_mem : τ_a ∈ S₁ :=
    (isClosed_Ici.inter (isClosed_Iic.preimage hv_cont)).csInf_mem hS₁_ne hS₁_bdd
  have hτa_pos : 0 < τ_a := lt_of_le_of_ne hτa_mem.1 fun heq ↦ by
    have hv0_le : v 0 ≤ 0 := heq ▸ hτa_mem.2
    linarith [hv0, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hv_pos_lt : ∀ τ ∈ Set.Ico 0 τ_a, 0 < v τ := fun τ hτ ↦ by
    by_contra hle; push Not at hle; exact not_le_of_gt hτ.2 (csInf_le hS₁_bdd ⟨hτ.1, hle⟩)
  have hv_τa : v τ_a = 0 := by
    refine le_antisymm hτa_mem.2 ?_
    by_contra hlt; push Not at hlt
    obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hτa_pos.le hv_cont.continuousOn
      ⟨hlt.le, (hv0 ▸ Real.log_pos (by norm_num) : 0 < v 0).le⟩
    exact absurd hc_eq
      (hv_pos_lt c ⟨hc_mem.1, lt_of_le_of_ne hc_mem.2 fun h ↦ by subst h; linarith⟩).ne'
  have hu_strict : StrictMonoOn u (Set.Icc 0 τ_a) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 τ_a) hu_cont.continuousOn fun τ hτ ↦ by
      rw [interior_Icc] at hτ; rw [(hu_ode τ).deriv]
      linarith [Real.one_lt_exp_iff.mpr (hv_pos_lt τ ⟨hτ.1.le, hτ.2⟩)]
  have hu_τa_gt : Real.log 2 < u τ_a :=
    hu0 ▸ hu_strict ⟨le_rfl, hτa_pos.le⟩ ⟨hτa_pos.le, le_rfl⟩ hτa_pos
  let S₂ : Set ℝ := Set.Ici τ_a ∩ u ⁻¹' Set.Iic (Real.log 2)
  have hS₂_ne : S₂.Nonempty := by
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
    have hu_gt : ∀ τ ≥ τ_a, Real.log 2 < u τ := fun τ hτ ↦ by
      by_contra hle; push Not at hle
      have hm : τ ∈ S₂ := ⟨hτ, hle⟩; rw [hne] at hm; exact hm
    have hle := v_sub_le_neg_of_u_ge_log2 (a := τ_a) (b := τ_a + 4) (by linarith) hv_ode
      fun t ht ↦ (hu_gt t ht.1).le
    linarith [(hbox (τ_a + 4)).2.1]
  let τ₁ : ℝ := sInf S₂
  have hS₂_bdd : BddBelow S₂ := ⟨τ_a, fun _ ht ↦ ht.1⟩
  have hτ₁_mem : τ₁ ∈ S₂ :=
    (isClosed_Ici.inter (isClosed_Iic.preimage hu_cont)).csInf_mem hS₂_ne hS₂_bdd
  have hτa_lt_τ₁ : τ_a < τ₁ := lt_of_le_of_ne hτ₁_mem.1 fun heq ↦ by
    have hle : u τ_a ≤ Real.log 2 := heq.symm ▸ hτ₁_mem.2; linarith
  have hu_gt_lt : ∀ τ ∈ Set.Ico τ_a τ₁, Real.log 2 < u τ := fun τ hτ ↦ by
    by_contra hle; push Not at hle; exact not_le_of_gt hτ.2 (csInf_le hS₂_bdd ⟨hτ.1, hle⟩)
  have hu_τ₁ : u τ₁ = Real.log 2 := by
    refine le_antisymm hτ₁_mem.2 ?_
    by_contra hlt; push Not at hlt
    obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hτa_lt_τ₁.le hu_cont.continuousOn
      ⟨hlt.le, hu_τa_gt.le⟩
    exact absurd hc_eq
      (hu_gt_lt c ⟨hc_mem.1, lt_of_le_of_ne hc_mem.2 fun h ↦ by subst h; linarith⟩).ne'
  have hv_τ₁_neg : v τ₁ < 0 := by
    have hle := v_sub_le_neg_of_u_ge_log2 hτa_lt_τ₁.le hv_ode fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hu_τ₁.ge
      · exact (hu_gt_lt t ⟨ht.1, hlt⟩).le
    linarith
  have hτ₁_pos : 0 < τ₁ := hτa_pos.trans hτa_lt_τ₁
  have hx_τ₁ : x τ₁ = 2 := by simp [x, hu_τ₁, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hs_τ₁_lt : s τ₁ < 1 := Real.exp_lt_one_iff.mpr hv_τ₁_neg
  have hbounds := prey_intersection_bounds (x := x) (s := s) zero_lt_one hτ₁_pos.le
    (fun _ _ ↦ Real.exp_pos _) (fun _ _ ↦ Real.exp_pos _) (fun τ _ ↦ hs_ode τ)
    (fun τ _ ↦ hx_ode τ) (hx_τ₁.trans hx0.symm) (by rw [hs0]; norm_num) hs_τ₁_lt
  exact ⟨x, s, τ₁, hτ₁_pos, hx0, hs0, hx_τ₁, Real.exp_pos _, hs_τ₁_lt,
    fun _ ↦ ⟨Real.exp_pos _, Real.exp_pos _⟩, hs_ode, hx_ode, hbounds⟩


end Papers.arxiv_2311_03069

end
