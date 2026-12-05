module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daria Bolbot, Dimitrios Mitsotakis,
   Athanasios E. Tzavaras, "Dispersive shocks in diffusive-dispersive approximations of
   elasticity and quantum-hydrodynamics", arXiv:2301.00197, https://arxiv.org/abs/2301.00197.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.BistableTravelingWave.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearized Optimality of Moderate Dispersion (`δ = o(ε)`) for Elasticity Shocks

This module formalizes Section 3.4 (`sec:linsystem`, `mod-disp.tex` lines 1207–1235) of
Bolbot–Mitsotakis–Tzavaras (`arXiv:2301.00197`) under standard Lean axioms:

* `linearizedElasticityWave`, `linearizedElasticityWave_apply`, `linearizedElasticityWave_zero`,
  `abs_linearizedElasticityWave_le`, `continuous_linearizedElasticityWave`, and
  `linearizedElasticityWave_solves_ode`: explicit damped oscillatory solution of
  `u'' + c u' + ω₀ u = 0` (`c² < 4 ω₀`), modeling the right-state linearization coefficient
  `ω₀ = φ'(uᵣ) = s² - σ'(uᵣ) > 0`.
* `linearizedElasticityWave_moderate_dispersion_convergence` and
  `linearizedElasticityWave_moderate_dispersion_witness`: eventual linearized ODE satisfaction,
  `ε, δ → 0`, and pointwise (`x > s t`) and `L^p_loc([s t, b])` convergence to `0` in the
  underdamped moderate-dispersion regime `(s * ε i)² < 4 * ω₀ * δ i`, `δ = o(ε)`.
* `linearizedElasticityWave_strong_dispersion_non_L2_convergence`: breakdown of strong `L²`
  convergence on `[s t, b]` (`b > s t`, `A ≠ 0`) when `s ε ≤ M δ` and `δ → 0⁺` (covering both
  `ε = o(δ)` and `δ = ε`).
* `linearizedElasticityWave_weak_average_convergence`: local spatial average convergence
  `∫ → 0` via integration by parts whenever `ε / √δ → 0` and `δ → 0⁺`.

## Source correspondence

* `mod-disp.tex`: Section 3.4 (`\label{sec:linsystem}`,
  lines 1207–1235).

## Formalization notes

* Line 1214 writes the right-state linearization coefficient as `α = φ(u_+)`; the true
  linearization coefficient is `ω₀ = φ'(u_+) = s² - σ'(u_+) > 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2301_00197

section LinearizedOptimality

/-- General oscillatory solution `A exp(-c τ / 2) cos(√(ω₀ - c² / 4) τ + β)` of the
underdamped linearized equation `u'' + c u' + ω₀ u = 0` (`c² < 4 ω₀`), modeling the right-state
linearization (`ω₀ = deriv (twForce σ uₗ s) uᵣ = s² - deriv σ uᵣ > 0`,
`mod-disp.tex` Section 3.4). -/
def linearizedElasticityWave (A ω₀ c β τ : ℝ) : ℝ :=
  A * Real.exp (-c * τ / 2) * Real.cos (Real.sqrt (ω₀ - c ^ 2 / 4) * τ + β)

/-- Pointwise evaluation formula for `linearizedElasticityWave`. -/
theorem linearizedElasticityWave_apply (A ω₀ c β τ : ℝ) :
    linearizedElasticityWave A ω₀ c β τ =
      A * Real.exp (-c * τ / 2) * Real.cos (Real.sqrt (ω₀ - c ^ 2 / 4) * τ + β) := by
  rfl

/-- Initial value `linearizedElasticityWave A ω₀ c β 0 = A * cos β`. -/
@[simp]
theorem linearizedElasticityWave_zero (A ω₀ c β : ℝ) :
    linearizedElasticityWave A ω₀ c β 0 = A * Real.cos β := by
  simp [linearizedElasticityWave_apply]

/-- Amplitude bound `|linearizedElasticityWave A ω₀ c β τ| ≤ |A| * exp (-c τ / 2)`. -/
theorem abs_linearizedElasticityWave_le (A ω₀ c β τ : ℝ) :
    |linearizedElasticityWave A ω₀ c β τ| ≤ |A| * Real.exp (-c * τ / 2) := by
  rw [linearizedElasticityWave_apply, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- Continuity of `linearizedElasticityWave A ω₀ c β`. -/
@[fun_prop]
theorem continuous_linearizedElasticityWave (A ω₀ c β : ℝ) :
    Continuous (linearizedElasticityWave A ω₀ c β) := by
  have heq : linearizedElasticityWave A ω₀ c β =
      fun τ ↦ A * Real.exp (-c * τ / 2) * Real.cos (Real.sqrt (ω₀ - c ^ 2 / 4) * τ + β) :=
    funext fun τ ↦ linearizedElasticityWave_apply A ω₀ c β τ
  rw [heq]
  fun_prop

private lemma hasDerivAt_exp_neg_half_cos (A c ω β τ : ℝ) :
    HasDerivAt (fun t ↦ A * Real.exp (-c * t / 2) * Real.cos (ω * t + β))
      (A * Real.exp (-c * τ / 2) *
        ((-c / 2) * Real.cos (ω * τ + β) - ω * Real.sin (ω * τ + β))) τ := by
  have hexp : HasDerivAt (fun t ↦ A * Real.exp (-c * t / 2))
      (A * (-c / 2) * Real.exp (-c * τ / 2)) τ := by
    have h1 := ((((hasDerivAt_id τ).const_mul (-c)).div_const 2).exp).const_mul A
    exact h1.congr_deriv (by simp; ring)
  have hcos : HasDerivAt (fun t ↦ Real.cos (ω * t + β)) (-ω * Real.sin (ω * τ + β)) τ := by
    have harg : HasDerivAt (fun t ↦ ω * t + β) ω τ := by
      simpa using ((hasDerivAt_id τ).const_mul ω).add_const β
    exact harg.cos.congr_deriv (by ring)
  exact (hexp.mul hcos).congr_deriv (by ring)

private lemma hasDerivAt_exp_neg_half_deriv_combo (A c ω β τ : ℝ) :
    HasDerivAt
      (fun t ↦ A * Real.exp (-c * t / 2) *
        ((-c / 2) * Real.cos (ω * t + β) - ω * Real.sin (ω * t + β)))
      (A * Real.exp (-c * τ / 2) *
        ((c ^ 2 / 4 - ω ^ 2) * Real.cos (ω * τ + β) + c * ω * Real.sin (ω * τ + β))) τ := by
  have hexp : HasDerivAt (fun t ↦ A * Real.exp (-c * t / 2))
      (A * (-c / 2) * Real.exp (-c * τ / 2)) τ := by
    have h1 := ((((hasDerivAt_id τ).const_mul (-c)).div_const 2).exp).const_mul A
    exact h1.congr_deriv (by simp; ring)
  have harg : HasDerivAt (fun t ↦ ω * t + β) ω τ := by
    simpa using ((hasDerivAt_id τ).const_mul ω).add_const β
  have hcos : HasDerivAt (fun t ↦ (-c / 2) * Real.cos (ω * t + β))
      ((-c / 2) * (-Real.sin (ω * τ + β) * ω)) τ :=
    (harg.cos.const_mul (-c / 2)).congr_deriv (by ring)
  have hsin : HasDerivAt (fun t ↦ ω * Real.sin (ω * t + β))
      (ω * (Real.cos (ω * τ + β) * ω)) τ :=
    harg.sin.const_mul ω
  exact (hexp.mul (hcos.sub hsin)).congr_deriv (by simp only [Pi.sub_apply]; ring)

/-- `linearizedElasticityWave A ω₀ c β` solves the linearized damped harmonic oscillator ODE
`u'' + c u' + ω₀ u = 0` whenever `c² < 4 ω₀`. -/
theorem linearizedElasticityWave_solves_ode {A ω₀ c β : ℝ} (hunder : c ^ 2 < 4 * ω₀) :
    ODE.IsDampedSecondOrderSolution (fun u ↦ ω₀ * u) c
      (linearizedElasticityWave A ω₀ c β) := by
  let ω : ℝ := Real.sqrt (ω₀ - c ^ 2 / 4)
  have hω_sq : ω ^ 2 = ω₀ - c ^ 2 / 4 := Real.sq_sqrt (by linarith)
  have heq : linearizedElasticityWave A ω₀ c β =
      fun t ↦ A * Real.exp (-c * t / 2) * Real.cos (ω * t + β) :=
    funext fun t ↦ linearizedElasticityWave_apply A ω₀ c β t
  have hderiv : deriv (linearizedElasticityWave A ω₀ c β) = fun τ ↦
      A * Real.exp (-c * τ / 2) *
        ((-c / 2) * Real.cos (ω * τ + β) - ω * Real.sin (ω * τ + β)) :=
    funext fun τ ↦ by
      rw [heq]
      exact (hasDerivAt_exp_neg_half_cos A c ω β τ).deriv
  intro τ
  refine ⟨?_, ?_⟩
  · rw [hderiv, heq]
    exact hasDerivAt_exp_neg_half_cos A c ω β τ
  · rw [hderiv]
    refine (hasDerivAt_exp_neg_half_deriv_combo A c ω β τ).congr_deriv ?_
    simp only [linearizedElasticityWave_apply]
    rw [hω_sq]; ring

private lemma abs_integral_exp_neg_mul_cos_le {γ Ω β u₀ u₁ : ℝ}
    (hγ : 0 ≤ γ) (hΩ : 0 < Ω) (hu₀ : 0 ≤ u₀) (hu : u₀ ≤ u₁) :
    |∫ y in u₀..u₁, Real.exp (-γ * y) * Real.cos (Ω * y + β)| ≤ 3 / Ω := by
  let G : ℝ → ℝ := fun y ↦ Real.exp (-γ * y) * Real.sin (Ω * y + β)
  have hG_deriv : ∀ y ∈ uIcc u₀ u₁,
      HasDerivAt G (Ω * (Real.exp (-γ * y) * Real.cos (Ω * y + β)) -
        γ * (Real.exp (-γ * y) * Real.sin (Ω * y + β))) y := fun y _ ↦ by
    have hexp : HasDerivAt (fun z ↦ Real.exp (-γ * z)) (-γ * Real.exp (-γ * y)) y := by
      simpa [mul_comm] using ((hasDerivAt_id y).const_mul (-γ)).exp
    have harg : HasDerivAt (fun z ↦ Ω * z + β) Ω y := by
      simpa using ((hasDerivAt_id y).const_mul Ω).add_const β
    exact (hexp.mul harg.sin).congr_deriv (by ring)
  have hcos_int : IntervalIntegrable (fun y ↦ Real.exp (-γ * y) * Real.cos (Ω * y + β))
      volume u₀ u₁ := Continuous.intervalIntegrable (by fun_prop) u₀ u₁
  have hsin_int : IntervalIntegrable (fun y ↦ Real.exp (-γ * y) * Real.sin (Ω * y + β))
      volume u₀ u₁ := Continuous.intervalIntegrable (by fun_prop) u₀ u₁
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
    ((hcos_int.const_mul Ω).sub (hsin_int.const_mul γ))
  rw [intervalIntegral.integral_sub (hcos_int.const_mul Ω) (hsin_int.const_mul γ),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  have hG_bd : ∀ y, 0 ≤ y → |G y| ≤ 1 := fun y hy ↦ by
    dsimp [G]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-γ * y) * |Real.sin (Ω * y + β)|
        ≤ 1 * 1 := mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith))
          (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsin_bd : γ * |∫ y in u₀..u₁, Real.exp (-γ * y) * Real.sin (Ω * y + β)| ≤ 1 := by
    rcases eq_or_lt_of_le hγ with rfl | hγ_pos
    · simp
    · have hmono : ∫ y in u₀..u₁, |Real.exp (-γ * y) * Real.sin (Ω * y + β)| ≤
          ∫ y in u₀..u₁, Real.exp (-γ * y) :=
        intervalIntegral.integral_mono_on hu
          (Continuous.intervalIntegrable (by fun_prop) u₀ u₁)
          (Continuous.intervalIntegrable (by fun_prop) u₀ u₁)
          fun y _ ↦ by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
      have hexp_int : ∫ y in u₀..u₁, Real.exp (-γ * y) =
          (Real.exp (-γ * u₀) - Real.exp (-γ * u₁)) / γ := by
        have hd : ∀ y ∈ uIcc u₀ u₁,
            HasDerivAt (fun z ↦ -Real.exp (-γ * z) / γ) (Real.exp (-γ * y)) y := fun y _ ↦ by
          have h1 := (((hasDerivAt_id y).const_mul (-γ)).exp.neg).div_const γ
          exact h1.congr_deriv (by simp only [id_eq]; field_simp [hγ_pos.ne'])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) u₀ u₁)]
        ring
      have h1 := mul_le_mul_of_nonneg_left
        ((intervalIntegral.abs_integral_le_integral_abs hu).trans hmono) hγ_pos.le
      rw [hexp_int, mul_div_cancel₀ _ hγ_pos.ne'] at h1
      have hle1 : Real.exp (-γ * u₀) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith [h1, Real.exp_pos (-γ * u₁)]
  have hΩ_mul : Ω * |∫ y in u₀..u₁, Real.exp (-γ * y) * Real.cos (Ω * y + β)| ≤ 3 := by
    have heq : Ω * ∫ y in u₀..u₁, Real.exp (-γ * y) * Real.cos (Ω * y + β) =
        G u₁ - G u₀ + γ * ∫ y in u₀..u₁, Real.exp (-γ * y) * Real.sin (Ω * y + β) := by linarith
    have habs : Ω * |∫ y in u₀..u₁, Real.exp (-γ * y) * Real.cos (Ω * y + β)| =
        |Ω * ∫ y in u₀..u₁, Real.exp (-γ * y) * Real.cos (Ω * y + β)| := by
      rw [abs_mul, abs_of_pos hΩ]
    rw [habs, heq]
    calc |G u₁ - G u₀ + γ * ∫ y in u₀..u₁, Real.exp (-γ * y) * Real.sin (Ω * y + β)|
        ≤ |G u₁ - G u₀| + |γ * ∫ y in u₀..u₁, Real.exp (-γ * y) * Real.sin (Ω * y + β)| :=
          abs_add_le _ _
      _ ≤ |G u₁| + |G u₀| + γ * |∫ y in u₀..u₁, Real.exp (-γ * y) * Real.sin (Ω * y + β)| := by
          rw [abs_mul, abs_of_nonneg hγ]
          linarith [abs_sub (G u₁) (G u₀)]
      _ ≤ 1 + 1 + 1 := add_le_add (add_le_add (hG_bd u₁ (hu₀.trans hu)) (hG_bd u₀ hu₀)) hsin_bd
      _ = 3 := by norm_num
  exact (le_div_iff₀' hΩ).mpr hΩ_mul

/-- **Moderate-dispersion convergence of the linearized tail (`δ = o(ε)` in the underdamped
regime `(s * ε i)² < 4 * ω₀ * δ i`)**: `linearizedElasticityWave` solves the linearized ODE
`u'' + c u' + ω₀ u = 0` eventually along `l`, `ε, δ → 0`, and the wave converges to `0`
pointwise on `x > s t` and in `L^p_loc` on `[s t, b]` (`1 ≤ p`, `s t ≤ b`). -/
theorem linearizedElasticityWave_moderate_dispersion_convergence {ι : Type*} {l : Filter ι}
    {ε δ : ι → ℝ} {A ω₀ s β : ℝ} (hs : 0 < s)
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hδ_pos : ∀ᶠ i in l, 0 < δ i)
    (hunder : ∀ᶠ i in l, (s * ε i) ^ 2 < 4 * ω₀ * δ i)
    (hδ_o_ε : Tendsto (fun i ↦ δ i / ε i) l (𝓝 0)) :
    (∀ᶠ i in l, ODE.IsDampedSecondOrderSolution (fun u ↦ ω₀ * u)
      (s * ε i / Real.sqrt (δ i))
      (linearizedElasticityWave A ω₀ (s * ε i / Real.sqrt (δ i)) β)) ∧
    Tendsto ε l (𝓝 0) ∧ Tendsto δ l (𝓝 0) ∧
    (∀ {x t : ℝ}, s * t < x →
      Tendsto (fun i ↦ linearizedElasticityWave A ω₀ (s * ε i / Real.sqrt (δ i)) β
        ((x - s * t) / Real.sqrt (δ i))) l (𝓝 0)) ∧
    (∀ {p b t : ℝ}, 1 ≤ p → s * t ≤ b →
      Tendsto (fun i ↦ ∫ x in (s * t)..b,
        |linearizedElasticityWave A ω₀ (s * ε i / Real.sqrt (δ i)) β
          ((x - s * t) / Real.sqrt (δ i))| ^ p) l (𝓝 0)) := by
  have hode_ev : ∀ᶠ i in l, ODE.IsDampedSecondOrderSolution (fun u ↦ ω₀ * u)
      (s * ε i / Real.sqrt (δ i))
      (linearizedElasticityWave A ω₀ (s * ε i / Real.sqrt (δ i)) β) := by
    filter_upwards [hδ_pos, hunder] with i hδi hunder_i
    refine linearizedElasticityWave_solves_ode ?_
    rw [div_pow, Real.sq_sqrt hδi.le, div_lt_iff₀ hδi]
    exact hunder_i
  have hε_lim : Tendsto ε l (𝓝 0) := by
    have hε_nn : ∀ᶠ i in l, 0 ≤ ε i := hε_pos.mono fun _ h ↦ h.le
    have hε_ub : ∀ᶠ i in l, ε i ≤ (4 * ω₀ / s ^ 2) * (δ i / ε i) := by
      filter_upwards [hε_pos, hunder] with i hεi hunder_i
      have h1 : s ^ 2 * ε i < 4 * ω₀ * (δ i / ε i) := by
        have h2 : s ^ 2 * ε i * ε i < 4 * ω₀ * (δ i / ε i) * ε i := by
          calc s ^ 2 * ε i * ε i = (s * ε i) ^ 2 := by ring
            _ < 4 * ω₀ * δ i := hunder_i
            _ = 4 * ω₀ * (δ i / ε i) * ε i := by field_simp [hεi.ne']
        exact lt_of_mul_lt_mul_right h2 hεi.le
      exact ((lt_div_iff₀' (sq_pos_of_pos hs)).mpr h1).le.trans_eq (by ring)
    have hrhs : Tendsto (fun i ↦ (4 * ω₀ / s ^ 2) * (δ i / ε i)) l (𝓝 0) := by
      simpa only [mul_zero] using hδ_o_ε.const_mul (4 * ω₀ / s ^ 2)
    exact squeeze_zero' hε_nn hε_ub hrhs
  have hδ_lim : Tendsto δ l (𝓝 0) := by
    have hprod : Tendsto (fun i ↦ (δ i / ε i) * ε i) l (𝓝 0) := by
      simpa only [mul_zero] using hδ_o_ε.mul hε_lim
    exact hprod.congr' (hε_pos.mono fun i hεi ↦ div_mul_cancel₀ _ hεi.ne')
  have hγ_lim : Tendsto (fun i ↦ s * (ε i / δ i) / 2) l atTop := by
    have hquot : Tendsto (fun i ↦ δ i / ε i) l (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hδ_o_ε, (hδ_pos.and hε_pos).mono fun _ h ↦ div_pos h.1 h.2⟩
    have hinv : Tendsto (fun i ↦ ε i / δ i) l atTop :=
      hquot.inv_tendsto_nhdsGT_zero.congr fun i ↦ by simp [inv_div]
    simpa [mul_div_assoc] using (hinv.const_mul_atTop hs).atTop_div_const two_pos
  have hpt_bd : ∀ {ε' δ' x t : ℝ}, 0 < ε' → 0 < δ' →
      |linearizedElasticityWave A ω₀ (s * ε' / Real.sqrt δ') β ((x - s * t) / Real.sqrt δ')| ≤
        |A| * Real.exp (-(s * (ε' / δ') / 2) * (x - s * t)) := fun {ε' δ' x t} _ hδ' ↦ by
    rw [linearizedElasticityWave_apply, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_eq : -(s * ε' / Real.sqrt δ') * ((x - s * t) / Real.sqrt δ') / 2 =
        -(s * (ε' / δ') / 2) * (x - s * t) := by
      calc -(s * ε' / Real.sqrt δ') * ((x - s * t) / Real.sqrt δ') / 2
          = -(s * (ε' / (Real.sqrt δ') ^ 2) / 2) * (x - s * t) := by ring
        _ = -(s * (ε' / δ') / 2) * (x - s * t) := by rw [Real.sq_sqrt hδ'.le]
    rw [hexp_eq]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  refine ⟨hode_ev, hε_lim, hδ_lim, fun {x t} hxt ↦ ?_, fun {p b t} hp hstb ↦ ?_⟩
  · have hnorm : ∀ᶠ i in l,
        ‖linearizedElasticityWave A ω₀ (s * ε i / Real.sqrt (δ i)) β
          ((x - s * t) / Real.sqrt (δ i))‖ ≤
          |A| * Real.exp (-(s * (ε i / δ i) / 2) * (x - s * t)) :=
      (hε_pos.and hδ_pos).mono fun i ⟨h1, h2⟩ ↦ by simpa [Real.norm_eq_abs] using hpt_bd h1 h2
    have hrhs : Tendsto (fun i ↦ |A| * Real.exp (-(s * (ε i / δ i) / 2) * (x - s * t)))
        l (𝓝 0) := by
      have harg : Tendsto (fun i ↦ -(s * (ε i / δ i) / 2) * (x - s * t)) l atBot :=
        (tendsto_neg_atTop_atBot.comp (hγ_lim.const_mul_atTop (sub_pos.mpr hxt))).congr
          fun _ ↦ by simp only [Function.comp_def]; ring
      simpa using (Real.tendsto_exp_atBot.comp harg).const_mul |A|
    exact squeeze_zero_norm' hnorm hrhs
  · have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hbd : ∀ᶠ i in l,
        ∫ x in (s * t)..b, |linearizedElasticityWave A ω₀ (s * ε i / Real.sqrt (δ i)) β
          ((x - s * t) / Real.sqrt (δ i))| ^ p ≤
          |A| ^ p / (p * (s * (ε i / δ i) / 2)) :=
      (hε_pos.and hδ_pos).mono fun i ⟨hεi, hδi⟩ ↦ by
        let γ : ℝ := s * (ε i / δ i) / 2
        have hγ : 0 < γ := by dsimp [γ]; positivity
        have hint_lhs : IntervalIntegrable (fun x ↦ |linearizedElasticityWave A ω₀
            (s * ε i / Real.sqrt (δ i)) β ((x - s * t) / Real.sqrt (δ i))| ^ p)
            volume (s * t) b := by
          have hcont : Continuous (fun x ↦ |linearizedElasticityWave A ω₀
              (s * ε i / Real.sqrt (δ i)) β ((x - s * t) / Real.sqrt (δ i))| ^ p) := by
            simp only [linearizedElasticityWave_apply]
            exact (by fun_prop : Continuous _).rpow_const fun _ ↦ Or.inr hp_pos.le
          exact hcont.intervalIntegrable (s * t) b
        have hint_rhs : IntervalIntegrable (fun x ↦ |A| ^ p * Real.exp (-(p * γ) * (x - s * t)))
            volume (s * t) b := Continuous.intervalIntegrable (by fun_prop) _ _
        have hmono : ∫ x in (s * t)..b, |linearizedElasticityWave A ω₀
            (s * ε i / Real.sqrt (δ i)) β ((x - s * t) / Real.sqrt (δ i))| ^ p ≤
            ∫ x in (s * t)..b, |A| ^ p * Real.exp (-(p * γ) * (x - s * t)) :=
          intervalIntegral.integral_mono_on hstb hint_lhs hint_rhs fun x _ ↦ by
            have h1 := Real.rpow_le_rpow (abs_nonneg _)
              (hpt_bd (x := x) (t := t) hεi hδi) hp_pos.le
            rw [Real.mul_rpow (abs_nonneg A) (Real.exp_pos _).le, ← Real.exp_mul] at h1
            rwa [show -(s * (ε i / δ i) / 2) * (x - s * t) * p = -(p * γ) * (x - s * t) by
              dsimp [γ]; ring] at h1
        have hcomp : ∫ x in (s * t)..b, Real.exp (-(p * γ) * (x - s * t)) =
            ∫ y in (0 : ℝ)..(b - s * t), Real.exp (-(p * γ) * y) := by
          simpa [sub_self] using intervalIntegral.integral_comp_sub_right
            (fun y ↦ Real.exp (-(p * γ) * y)) (s * t) (a := s * t) (b := b)
        have hexp_le : ∫ y in (0 : ℝ)..(b - s * t), Real.exp (-(p * γ) * y) ≤
            (p * γ)⁻¹ * Real.exp (-(p * γ) * 0) := by
          have hd : ∀ y ∈ uIcc (0 : ℝ) (b - s * t),
              HasDerivAt (fun z ↦ -(p * γ)⁻¹ * Real.exp (-(p * γ) * z))
                (Real.exp (-(p * γ) * y)) y := fun y _ ↦ by
            refine (((hasDerivAt_id y).const_mul (-(p * γ))).exp.const_mul
              (-(p * γ)⁻¹)).congr_deriv ?_
            simp only [id_eq]; field_simp [(mul_pos hp_pos hγ).ne']
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (Continuous.intervalIntegrable (by fun_prop) _ _)]
          have hnn : 0 ≤ (p * γ)⁻¹ * Real.exp (-(p * γ) * (b - s * t)) :=
            mul_nonneg (inv_nonneg.mpr (mul_pos hp_pos hγ).le) (Real.exp_pos _).le
          linarith
        calc ∫ x in (s * t)..b, |linearizedElasticityWave A ω₀
              (s * ε i / Real.sqrt (δ i)) β ((x - s * t) / Real.sqrt (δ i))| ^ p
            ≤ |A| ^ p * ∫ x in (s * t)..b, Real.exp (-(p * γ) * (x - s * t)) := by
              rwa [intervalIntegral.integral_const_mul] at hmono
          _ = |A| ^ p * ∫ y in (0 : ℝ)..(b - s * t), Real.exp (-(p * γ) * y) := by rw [hcomp]
          _ ≤ |A| ^ p * ((p * γ)⁻¹ * Real.exp (-(p * γ) * 0)) :=
              mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg (abs_nonneg A) p)
          _ = |A| ^ p / (p * γ) := by rw [mul_zero, Real.exp_zero, mul_one, div_eq_mul_inv]
    have hnn : ∀ᶠ i in l, 0 ≤ ∫ x in (s * t)..b,
        |linearizedElasticityWave A ω₀ (s * ε i / Real.sqrt (δ i)) β
          ((x - s * t) / Real.sqrt (δ i))| ^ p :=
      Eventually.of_forall fun _ ↦
        intervalIntegral.integral_nonneg hstb fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hrhs_lim : Tendsto (fun i ↦ |A| ^ p / (p * (s * (ε i / δ i) / 2))) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hγ_lim.const_mul_atTop hp_pos)
    exact squeeze_zero' hnn hbd hrhs_lim

/-- Concrete non-vacuity witness (`δ(ε) = ε^(3/2)`, `ε → 0⁺`) verifying the hypotheses and
conclusions of `linearizedElasticityWave_moderate_dispersion_convergence`. -/
theorem linearizedElasticityWave_moderate_dispersion_witness
    {A ω₀ s β : ℝ} (hs : 0 < s) (hω : 0 < ω₀) :
    let δ : ℝ → ℝ := fun ε ↦ ε ^ (3 / 2 : ℝ)
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε) ∧
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < δ ε) ∧
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), (s * ε) ^ 2 < 4 * ω₀ * δ ε) ∧
    Tendsto (fun ε ↦ δ ε / ε) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ODE.IsDampedSecondOrderSolution (fun u ↦ ω₀ * u)
      (s * ε / Real.sqrt (δ ε))
      (linearizedElasticityWave A ω₀ (s * ε / Real.sqrt (δ ε)) β)) := by
  intro δ
  have hε_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
  have hδ_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < δ ε :=
    hε_pos.mono fun ε hε ↦ Real.rpow_pos_of_pos hε _
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hδ_o_ε : Tendsto (fun ε ↦ δ ε / ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine hsqrt.congr' (hε_pos.mono fun ε hε ↦ ?_)
    have hhalf : (ε : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt ε := (Real.sqrt_eq_rpow ε).symm
    have hpow : δ ε = Real.sqrt ε * ε := by
      dsimp [δ]
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hε, Real.rpow_one, hhalf]
    dsimp only
    rw [hpow, mul_div_cancel_right₀ _ hε.ne']
  have hunder : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (s * ε) ^ 2 < 4 * ω₀ * δ ε := by
    have hlim : Tendsto (fun ε ↦ s ^ 2 * Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using hsqrt.const_mul (s ^ 2)
    have hlt := hlim.eventually (Iio_mem_nhds (mul_pos (by norm_num : (0 : ℝ) < 4) hω))
    filter_upwards [hε_pos, hlt] with ε hε hε_lt
    have hhalf : (ε : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt ε := (Real.sqrt_eq_rpow ε).symm
    have hpow : δ ε = Real.sqrt ε * ε := by
      dsimp [δ]
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hε, Real.rpow_one, hhalf]
    calc (s * ε) ^ 2 = (s ^ 2 * Real.sqrt ε) * (Real.sqrt ε * ε) := by
          have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
          calc (s * ε) ^ 2 = s ^ 2 * (ε * ε) := by ring
            _ = s ^ 2 * ((Real.sqrt ε * Real.sqrt ε) * ε) := by rw [hsq]
            _ = (s ^ 2 * Real.sqrt ε) * (Real.sqrt ε * ε) := by ring
      _ < (4 * ω₀) * (Real.sqrt ε * ε) :=
          mul_lt_mul_of_pos_right hε_lt (mul_pos (Real.sqrt_pos.mpr hε) hε)
      _ = 4 * ω₀ * δ ε := by rw [hpow, mul_assoc]
  obtain ⟨hode, _⟩ := linearizedElasticityWave_moderate_dispersion_convergence
    (A := A) (β := β) hs hε_pos hδ_pos hunder hδ_o_ε
  exact ⟨hε_pos, hδ_pos, hunder, hδ_o_ε, hode⟩

/-- **Strong-dispersion failure of `L²` convergence (`s ε ≤ M δ`, `δ → 0⁺`)**: covers both
`ε = o(δ)` and `δ = ε`, showing that for `A ≠ 0` and `b > s t`, the `L²([s t, b])` norm squared
remains eventually strictly bounded below by a fixed positive constant. -/
theorem linearizedElasticityWave_strong_dispersion_non_L2_convergence {ι : Type*} {l : Filter ι}
    {ε δ : ι → ℝ} {A ω₀ s β b t M : ℝ}
    (hA : A ≠ 0) (hs : 0 < s) (hω : 0 < ω₀) (hb : s * t < b)
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hδ : Tendsto δ l (𝓝[>] 0))
    (hM : ∀ᶠ i in l, s * ε i ≤ M * δ i) :
    ∃ c₀ > 0, ∀ᶠ i in l,
      c₀ < ∫ x in (s * t)..b,
        (linearizedElasticityWave A ω₀ (s * ε i / Real.sqrt (δ i)) β
          ((x - s * t) / Real.sqrt (δ i))) ^ 2 := by
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  let L : ℝ := b - s * t
  have hL : 0 < L := sub_pos.mpr hb
  let c_lb : ℝ := L * Real.exp (-M' * L)
  have hc_lb : 0 < c_lb := mul_pos hL (Real.exp_pos _)
  let c₀ : ℝ := (A ^ 2 / 8) * c_lb
  have hc₀ : 0 < c₀ := by positivity
  obtain ⟨hδ_lim, hδ_pos⟩ := tendsto_nhdsWithin_iff.mp hδ
  have hc_small : ∀ᶠ i in l, (s * ε i / Real.sqrt (δ i)) ^ 2 < 2 * ω₀ := by
    have hδ_small : ∀ᶠ i in l, M' ^ 2 * δ i < 2 * ω₀ :=
      (by simpa using hδ_lim.const_mul (M' ^ 2) :
        Tendsto (fun i ↦ M' ^ 2 * δ i) l (𝓝 0)).eventually (Iio_mem_nhds (mul_pos two_pos hω))
    filter_upwards [hε_pos, hδ_pos, hM, hδ_small] with i hεi hδi_mem hMi hδsi
    have hδi : 0 < δ i := hδi_mem
    have hMi' : s * ε i ≤ M' * δ i :=
      hMi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδi.le)
    have hdiv : s * ε i / δ i ≤ M' := (div_le_iff₀ hδi).mpr hMi'
    have hsq : (s * ε i / Real.sqrt (δ i)) ^ 2 = (s * ε i / δ i) ^ 2 * δ i := by
      calc (s * ε i / Real.sqrt (δ i)) ^ 2
          = (s * ε i) ^ 2 / (Real.sqrt (δ i)) ^ 2 := by ring
        _ = (s * ε i) ^ 2 / δ i := by rw [Real.sq_sqrt hδi.le]
        _ = (s * ε i / δ i) ^ 2 * δ i := by field_simp [hδi.ne']
    have hdiv_sq : (s * ε i / δ i) ^ 2 ≤ M' ^ 2 :=
      sq_le_sq' (by linarith [div_pos (mul_pos hs hεi) hδi, hM'_nn]) hdiv
    have hle : (s * ε i / Real.sqrt (δ i)) ^ 2 ≤ M' ^ 2 * δ i := by
      rw [hsq]; exact mul_le_mul_of_nonneg_right hdiv_sq hδi.le
    exact hle.trans_lt hδsi
  have hΩ_lim : Tendsto (fun i ↦
      Real.sqrt (ω₀ - (s * ε i / Real.sqrt (δ i)) ^ 2 / 4) / Real.sqrt (δ i)) l atTop := by
    have hrt_lim : Tendsto (fun i ↦ Real.sqrt (δ i)) l (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hδ_pos.mono fun _ h ↦ Real.sqrt_pos.mpr h⟩
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hδ_lim
    have hlb : Tendsto (fun i ↦ Real.sqrt (ω₀ / 2) / Real.sqrt (δ i)) l atTop := by
      simpa [div_eq_mul_inv] using
        hrt_lim.inv_tendsto_nhdsGT_zero.const_mul_atTop (Real.sqrt_pos.mpr (half_pos hω))
    refine tendsto_atTop_mono' l ?_ hlb
    filter_upwards [hc_small, hδ_pos] with i hci hδi
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_pos.mpr hδi).le
  have hΩ_large : ∀ᶠ i in l,
      3 / (2 * (Real.sqrt (ω₀ - (s * ε i / Real.sqrt (δ i)) ^ 2 / 4) / Real.sqrt (δ i))) ≤
        c_lb / 2 :=
    (tendsto_const_nhds.div_atTop (hΩ_lim.const_mul_atTop two_pos)).eventually
      (Iic_mem_nhds (half_pos hc_lb))
  refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [hε_pos, hδ_pos, hM, hc_small, hΩ_large] with i hεi hδi_mem hMi hci hΩi
  have hδi : 0 < δ i := hδi_mem
  let r : ℝ := Real.sqrt (δ i)
  have hr : 0 < r := Real.sqrt_pos.mpr hδi
  let c : ℝ := s * ε i / r
  let γ : ℝ := s * ε i / (2 * δ i)
  let Ω : ℝ := Real.sqrt (ω₀ - c ^ 2 / 4) / r
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have h2γ_le : 2 * γ ≤ M' := by
    have hMi' : s * ε i ≤ M' * δ i :=
      hMi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδi.le)
    have h1 : 2 * γ = s * ε i / δ i := by dsimp [γ]; ring
    rw [h1, div_le_iff₀ hδi]; exact hMi'
  have hΩ : 0 < Ω := div_pos (Real.sqrt_pos.mpr (by linarith)) hr
  have hsub_eq : ∫ x in (s * t)..b,
      (linearizedElasticityWave A ω₀ c β ((x - s * t) / r)) ^ 2 =
      ∫ y in (0 : ℝ)..L, (A * Real.exp (-γ * y) * Real.cos (Ω * y + β)) ^ 2 := by
    have heq : (fun x ↦ (linearizedElasticityWave A ω₀ c β ((x - s * t) / r)) ^ 2) =
        fun x ↦ (A * Real.exp (-γ * (x - s * t)) * Real.cos (Ω * (x - s * t) + β)) ^ 2 :=
      funext fun x ↦ by
        simp only [linearizedElasticityWave_apply]
        have h1 : -c * ((x - s * t) / r) / 2 = -γ * (x - s * t) := by
          dsimp [c, γ, r]
          calc -(s * ε i / Real.sqrt (δ i)) * ((x - s * t) / Real.sqrt (δ i)) / 2
              = -(s * ε i / (2 * (Real.sqrt (δ i)) ^ 2)) * (x - s * t) := by ring
            _ = -(s * ε i / (2 * δ i)) * (x - s * t) := by rw [Real.sq_sqrt hδi.le]
        have h2 : Real.sqrt (ω₀ - c ^ 2 / 4) * ((x - s * t) / r) + β = Ω * (x - s * t) + β := by
          dsimp [Ω, r]; ring
        rw [h1, h2]
    rw [heq]
    simpa [sub_self, L] using intervalIntegral.integral_comp_sub_right
      (fun y ↦ (A * Real.exp (-γ * y) * Real.cos (Ω * y + β)) ^ 2) (s * t) (a := s * t) (b := b)
  have hsplit : ∫ y in (0 : ℝ)..L, (A * Real.exp (-γ * y) * Real.cos (Ω * y + β)) ^ 2 =
      (A ^ 2 / 2) * ((∫ y in (0 : ℝ)..L, Real.exp (-(2 * γ) * y)) +
        (∫ y in (0 : ℝ)..L, Real.exp (-(2 * γ) * y) * Real.cos (2 * Ω * y + 2 * β))) := by
    have heq : (fun y ↦ (A * Real.exp (-γ * y) * Real.cos (Ω * y + β)) ^ 2) =
        fun y ↦ (A ^ 2 / 2) * (Real.exp (-(2 * γ) * y) +
          Real.exp (-(2 * γ) * y) * Real.cos (2 * Ω * y + 2 * β)) := funext fun y ↦ by
      have hexp : Real.exp (-γ * y) ^ 2 = Real.exp (-(2 * γ) * y) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [mul_pow, mul_pow, hexp, Real.cos_sq, show 2 * (Ω * y + β) = 2 * Ω * y + 2 * β by ring]
      ring
    have hi1 : IntervalIntegrable (fun y ↦ Real.exp (-(2 * γ) * y)) volume 0 L :=
      Continuous.intervalIntegrable (by fun_prop) 0 L
    have hi2 : IntervalIntegrable
        (fun y ↦ Real.exp (-(2 * γ) * y) * Real.cos (2 * Ω * y + 2 * β)) volume 0 L :=
      Continuous.intervalIntegrable (by fun_prop) 0 L
    rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2]
  have hmain_ge : c_lb ≤ ∫ y in (0 : ℝ)..L, Real.exp (-(2 * γ) * y) := by
    have hconst : c_lb = ∫ _ in (0 : ℝ)..L, Real.exp (-M' * L) := by simp [c_lb]
    rw [hconst]
    exact intervalIntegral.integral_mono_on hL.le intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) 0 L) fun y hy ↦
        Real.exp_le_exp.mpr (by
          have hmul : 2 * γ * y ≤ M' * L := mul_le_mul h2γ_le hy.2 hy.1 hM'_nn
          linarith)
  have hosc_le : |∫ y in (0 : ℝ)..L, Real.exp (-(2 * γ) * y) * Real.cos (2 * Ω * y + 2 * β)| ≤
      c_lb / 2 :=
    (abs_integral_exp_neg_mul_cos_le (by positivity) (by positivity) le_rfl hL.le).trans hΩi
  have hsum_ge : c_lb / 2 ≤ (∫ y in (0 : ℝ)..L, Real.exp (-(2 * γ) * y)) +
      (∫ y in (0 : ℝ)..L, Real.exp (-(2 * γ) * y) * Real.cos (2 * Ω * y + 2 * β)) := by
    linarith [(abs_le.mp hosc_le).1]
  have hres : 2 * c₀ ≤ ∫ x in (s * t)..b,
      (linearizedElasticityWave A ω₀ c β ((x - s * t) / r)) ^ 2 := by
    rw [hsub_eq, hsplit]
    calc 2 * c₀ = (A ^ 2 / 2) * (c_lb / 2) := by dsimp [c₀]; ring
      _ ≤ (A ^ 2 / 2) * ((∫ y in (0 : ℝ)..L, Real.exp (-(2 * γ) * y)) +
          (∫ y in (0 : ℝ)..L, Real.exp (-(2 * γ) * y) * Real.cos (2 * Ω * y + 2 * β))) :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  linarith

/-- **Weak local-average convergence of the linearized oscillatory tail** (`ε / √δ → 0`,
`δ → 0⁺`, covering both `ε = o(δ)` and `ε = O(δ)`): the local spatial average `∫ x in a..b`
converges to `0` by integration by parts, both when extended by `0` on `x < s t` (for arbitrary
`a ≤ b`) and directly on `[a, b]` whenever `s t ≤ a ≤ b`. -/
theorem linearizedElasticityWave_weak_average_convergence {ι : Type*} {l : Filter ι}
    {ε δ : ι → ℝ} {A ω₀ s β a b t : ℝ}
    (hs : 0 < s) (hω : 0 < ω₀) (hab : a ≤ b)
    (hε_nonneg : ∀ᶠ i in l, 0 ≤ ε i) (hδ : Tendsto δ l (𝓝[>] 0))
    (hlim : Tendsto (fun i ↦ ε i / Real.sqrt (δ i)) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x in a..b,
        if x < s * t then 0
        else linearizedElasticityWave A ω₀ (s * ε i / Real.sqrt (δ i)) β
          ((x - s * t) / Real.sqrt (δ i))) l (𝓝 0) ∧
      (s * t ≤ a → Tendsto (fun i ↦ ∫ x in a..b,
        linearizedElasticityWave A ω₀ (s * ε i / Real.sqrt (δ i)) β
          ((x - s * t) / Real.sqrt (δ i))) l (𝓝 0)) := by
  obtain ⟨hδ_lim, hδ_pos⟩ := tendsto_nhdsWithin_iff.mp hδ
  have hc_small : ∀ᶠ i in l, (s * ε i / Real.sqrt (δ i)) ^ 2 < 2 * ω₀ := by
    have hc_lim : Tendsto (fun i ↦ s * ε i / Real.sqrt (δ i)) l (𝓝 0) := by
      simpa [mul_div_assoc] using hlim.const_mul s
    have hsq_lim : Tendsto (fun i ↦ (s * ε i / Real.sqrt (δ i)) ^ 2) l (𝓝 0) := by
      simpa using hc_lim.pow 2
    exact hsq_lim.eventually (Iio_mem_nhds (mul_pos two_pos hω))
  have hΩ_lim : Tendsto (fun i ↦
      Real.sqrt (ω₀ - (s * ε i / Real.sqrt (δ i)) ^ 2 / 4) / Real.sqrt (δ i)) l atTop := by
    have hrt_lim : Tendsto (fun i ↦ Real.sqrt (δ i)) l (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hδ_pos.mono fun _ h ↦ Real.sqrt_pos.mpr h⟩
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hδ_lim
    have hlb : Tendsto (fun i ↦ Real.sqrt (ω₀ / 2) / Real.sqrt (δ i)) l atTop := by
      simpa [div_eq_mul_inv] using
        hrt_lim.inv_tendsto_nhdsGT_zero.const_mul_atTop (Real.sqrt_pos.mpr (half_pos hω))
    refine tendsto_atTop_mono' l ?_ hlb
    filter_upwards [hc_small, hδ_pos] with i hci hδi
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_pos.mpr hδi).le
  have hseg_bd : ∀ {u₀ u₁ : ℝ}, s * t ≤ u₀ → u₀ ≤ u₁ →
      Tendsto (fun i ↦ ∫ x in u₀..u₁,
        linearizedElasticityWave A ω₀ (s * ε i / Real.sqrt (δ i)) β
          ((x - s * t) / Real.sqrt (δ i))) l (𝓝 0) := fun {u₀ u₁} hu₀ hu ↦ by
    have hnorm : ∀ᶠ i in l,
        ‖∫ x in u₀..u₁, linearizedElasticityWave A ω₀ (s * ε i / Real.sqrt (δ i)) β
          ((x - s * t) / Real.sqrt (δ i))‖ ≤
          3 * |A| / (Real.sqrt (ω₀ - (s * ε i / Real.sqrt (δ i)) ^ 2 / 4) / Real.sqrt (δ i)) := by
      filter_upwards [hε_nonneg, hδ_pos, hc_small] with i hεi hδi_mem hci
      have hδi : 0 < δ i := hδi_mem
      let r : ℝ := Real.sqrt (δ i)
      have hr : 0 < r := Real.sqrt_pos.mpr hδi
      let c : ℝ := s * ε i / r
      let γ : ℝ := s * ε i / (2 * δ i)
      let Ω : ℝ := Real.sqrt (ω₀ - c ^ 2 / 4) / r
      have hγ : 0 ≤ γ := by dsimp [γ]; positivity
      have hΩ : 0 < Ω := div_pos (Real.sqrt_pos.mpr (by linarith)) hr
      have hcomp : ∫ x in u₀..u₁, linearizedElasticityWave A ω₀ c β ((x - s * t) / r) =
          A * ∫ y in (u₀ - s * t)..(u₁ - s * t), Real.exp (-γ * y) * Real.cos (Ω * y + β) := by
        have heq : (fun x ↦ linearizedElasticityWave A ω₀ c β ((x - s * t) / r)) =
            fun x ↦ A * (Real.exp (-γ * (x - s * t)) * Real.cos (Ω * (x - s * t) + β)) :=
          funext fun x ↦ by
            simp only [linearizedElasticityWave_apply]
            have h1 : -c * ((x - s * t) / r) / 2 = -γ * (x - s * t) := by
              dsimp [c, γ, r]
              calc -(s * ε i / Real.sqrt (δ i)) * ((x - s * t) / Real.sqrt (δ i)) / 2
                  = -(s * ε i / (2 * (Real.sqrt (δ i)) ^ 2)) * (x - s * t) := by ring
                _ = -(s * ε i / (2 * δ i)) * (x - s * t) := by rw [Real.sq_sqrt hδi.le]
            have h2 : Real.sqrt (ω₀ - c ^ 2 / 4) * ((x - s * t) / r) + β =
                Ω * (x - s * t) + β := by dsimp [Ω, r]; ring
            rw [h1, h2, mul_assoc]
        rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
          (fun y ↦ Real.exp (-γ * y) * Real.cos (Ω * y + β)) (s * t)]
      rw [Real.norm_eq_abs, hcomp, abs_mul]
      have hbd := abs_integral_exp_neg_mul_cos_le (β := β) hγ hΩ
        (sub_nonneg.mpr hu₀) (sub_le_sub_right hu (s * t))
      calc |A| * |∫ y in (u₀ - s * t)..(u₁ - s * t), Real.exp (-γ * y) * Real.cos (Ω * y + β)|
          ≤ |A| * (3 / Ω) := mul_le_mul_of_nonneg_left hbd (abs_nonneg A)
        _ = 3 * |A| / Ω := by ring
    exact squeeze_zero_norm' hnorm (tendsto_const_nhds.div_atTop hΩ_lim)
  refine ⟨?_, fun hsta ↦ hseg_bd hsta hab⟩
  rcases le_or_gt b (s * t) with hbst | hstb
  · have hzero : ∀ i : ι, (∫ x in a..b, if x < s * t then 0 else
        linearizedElasticityWave A ω₀ (s * ε i / Real.sqrt (δ i)) β
          ((x - s * t) / Real.sqrt (δ i))) = 0 := fun i ↦ by
      have hae : ∀ᵐ x ∂volume, x ≠ s * t := by rw [ae_iff]; simp
      rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_,
        intervalIntegral.integral_zero]
      filter_upwards [hae] with x hne hx
      rw [uIoc_of_le hab] at hx
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (lt_of_le_of_ne (hx.2.trans hbst) hne))
    exact tendsto_const_nhds.congr fun i ↦ (hzero i).symm
  · rcases le_or_gt (s * t) a with hsta | hast
    · have heq : ∀ i : ι, (∫ x in a..b, if x < s * t then 0 else
          linearizedElasticityWave A ω₀ (s * ε i / Real.sqrt (δ i)) β
            ((x - s * t) / Real.sqrt (δ i))) =
          ∫ x in a..b, linearizedElasticityWave A ω₀ (s * ε i / Real.sqrt (δ i)) β
            ((x - s * t) / Real.sqrt (δ i)) := fun i ↦
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ by
          rw [uIoc_of_le hab] at hx
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr (hsta.trans hx.1.le) h))
      exact (hseg_bd hsta hab).congr fun i ↦ (heq i).symm
    · have heq : ∀ i : ι, (∫ x in a..b, if x < s * t then 0 else
          linearizedElasticityWave A ω₀ (s * ε i / Real.sqrt (δ i)) β
            ((x - s * t) / Real.sqrt (δ i))) =
          ∫ x in (s * t)..b, linearizedElasticityWave A ω₀ (s * ε i / Real.sqrt (δ i)) β
            ((x - s * t) / Real.sqrt (δ i)) := fun i ↦ by
        let f : ℝ → ℝ := fun x ↦ linearizedElasticityWave A ω₀ (s * ε i / Real.sqrt (δ i)) β
          ((x - s * t) / Real.sqrt (δ i))
        let g : ℝ → ℝ := fun x ↦ if x < s * t then 0 else f x
        have hf_cont : Continuous f := by
          simp only [f, linearizedElasticityWave_apply]; fun_prop
        have hae_lt : g =ᵐ[volume.restrict (uIoc a (s * t))] fun _ ↦ (0 : ℝ) := by
          have hae : ∀ᵐ x ∂volume, x ≠ s * t := by rw [ae_iff]; simp
          refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
          filter_upwards [hae] with x hne hx
          rw [uIoc_of_le hast.le] at hx
          simp [g, lt_of_le_of_ne hx.2 hne]
        have hae_gt : g =ᵐ[volume.restrict (uIoc (s * t) b)] f := by
          refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun x hx ↦ ?_)
          rw [uIoc_of_le hstb.le] at hx
          simp [g, not_lt.mpr hx.1.le]
        have hi1 : IntervalIntegrable g volume a (s * t) :=
          (IntervalIntegrable.zero (μ := volume) (a := a) (b := s * t)).congr_ae hae_lt.symm
        have hi2 : IntervalIntegrable g volume (s * t) b :=
          (hf_cont.intervalIntegrable (s * t) b).congr_ae hae_gt.symm
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        have hint1 : ∫ x in a..(s * t), g x = 0 := by
          rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_,
            intervalIntegral.integral_zero]
          have hae : ∀ᵐ x ∂volume, x ≠ s * t := by rw [ae_iff]; simp
          filter_upwards [hae] with x hne hx
          rw [uIoc_of_le hast.le] at hx
          exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (lt_of_le_of_ne hx.2 hne))
        have hint2 : ∫ x in (s * t)..b, g x = ∫ x in (s * t)..b, f x :=
          intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ by
            rw [uIoc_of_le hstb.le] at hx
            exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hx.1.le h))
        change ∫ x in a..b, g x = ∫ x in (s * t)..b, f x
        rw [← hsplit, hint1, zero_add, hint2]
      exact (hseg_bd le_rfl hstb.le).congr fun i ↦ (heq i).symm

end LinearizedOptimality

end Papers.arxiv_2301_00197
