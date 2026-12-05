module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wei Kang, Liang Xu, and Hong Zhou, "A Surrogate Data Assimilation Model for the Estimation of
Dynamical System in a Limited Area", arXiv:2307.07178 (v1), https://arxiv.org/abs/2307.07178v1.
Original paper copyright (c) 2023 Wei Kang, Liang Xu, and Hong Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Papers.arxiv_2307_07178.NonlinearObservability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# One-Dimensional Shallow Water Equations, Lax–Friedrichs Scheme, and Tsunami Predictability

This module formalizes Section 5 of Wei Kang, Liang Xu, and Hong Zhou,
*A Surrogate Data Assimilation Model for the Estimation of Dynamical System in a Limited Area*
(`arXiv:2307.07178v1`):

1. **Continuous 1D shallow water equations over a sloping seabed**: mass-conservation and
   momentum-balance differential residual operators `shallowWaterMassResidual` and
   `shallowWaterMomentumResidual` for flow depth $h(t, x)$, flow velocity $u(t, x)$, seabed height
   $B(x)$, and gravitational acceleration $g$, together with exact preservation of the resting
   level state $(h(t, x), u(t, x)) \equiv (H_0, 0)$ over a flat seabed ($B'(x) = 0$).
2. **Tsunami seabed profile, boundary/initial conditions, and Table 4 benchmark geometry**:
   sloping seabed `tsunamiSeabed L x = 40 * x / L`, offshore boundary depth and velocity
   `tsunamiLeftDepth` and `tsunamiLeftVelocity`, strict depth positivity
   `tsunamiLeftDepth_pos` for all $M_h \in [0.2, 3.2]$ and $t \in \mathbb{R}$, initial-boundary
   compatibility at $t = 0$ and $x = L$, and exact grid, sensor, facility, and lead-time
   identities ($L = 1{,}296{,}000\text{ m}$, $N_x = 4001$, $\Delta x = 324\text{ m}$, $81$ sensors
   spaced $16{,}200\text{ m} = 50\,\Delta x$ apart yielding $162$ sensor channels, target
   facility at $x = 749{,}412\text{ m} = 2313\,\Delta x$, and prediction horizon $9000\text{ s} =
   900\,\Delta t$).
3. **Conservative Lax–Friedrichs scheme and predictability radius**:
   conservative shallow-water flux `shallowWaterFlux` and bed-slope source `shallowWaterSource`,
   one-step Lax–Friedrichs update `shallowWaterLaxFriedrichsStep` built directly on
   `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux` with wave speed
   $\alpha = \Delta x / \Delta t$, exact stencil equivalence
   `shallowWaterLaxFriedrichsStep_eq_stencil`, flat-bottom steady-state preservation,
   telescoping discrete mass conservation over interior cells, and the tsunami predictability
   radius `tsunamiPredictabilityRadius` at lead time $K + \Delta K$.

## Main declarations

* `shallowWaterMassResidual`, `shallowWaterMomentumResidual`,
  `shallowWaterResidual_const_resting_flat`.
* `tsunamiSeabed`, `deriv_tsunamiSeabed`, `tsunamiLeftDepth`, `tsunamiLeftVelocity`,
  `tsunamiLeftDepth_pos`, `tsunamiLeftBoundary_at_zero`,
  `tsunami_benchmark_grid_and_sensor_identities`.
* `shallowWaterFlux`, `shallowWaterSource`, `shallowWaterLaxFriedrichsStep`,
  `shallowWaterLaxFriedrichsStep_eq_stencil`, `shallowWaterLaxFriedrichsStep_const_resting`,
  `sum_Icc_shallowWaterLaxFriedrichsStep_fst`, `tsunamiPredictabilityRadius`.

## Source correspondence

From `main_SurrogateDA_1.tex` (`arXiv:2307.07178v1`):
* Section 5 (`\label{sec_prediction}`, lines 645–701) and Table 4:
  `shallowWaterMassResidual`, `shallowWaterMomentumResidual`,
  `shallowWaterResidual_const_resting_flat`, `tsunamiSeabed`, `deriv_tsunamiSeabed`,
  `tsunamiLeftDepth`, `tsunamiLeftVelocity`, `tsunamiLeftDepth_pos`,
  `tsunamiLeftBoundary_at_zero`, `tsunami_benchmark_grid_and_sensor_identities`,
  `shallowWaterFlux`, `shallowWaterSource`, `shallowWaterLaxFriedrichsStep`,
  `shallowWaterLaxFriedrichsStep_eq_stencil`, `shallowWaterLaxFriedrichsStep_const_resting`,
  `sum_Icc_shallowWaterLaxFriedrichsStep_fst`, `tsunamiPredictabilityRadius`.

## Formalization Notes

* In Section 5 (line 651), the second shallow-water equation prints
  $\partial_x(v^2 h + \frac{1}{2} g h^2)$ with $v$ instead of the flow velocity $u(t, x)$
  defined on line 653; `shallowWaterMomentumResidual` and `shallowWaterFlux` use the physical
  velocity $u$ (and momentum $q = u h$).
-/

@[expose] public section

open NumericalAnalysis.FiniteVolume
open scoped BigOperators

namespace Papers.arxiv_2307_07178

/-! ### 1. Continuous 1D Shallow Water Equations with Sloping Seabed -/

section ContinuousShallowWater

/-- Mass conservation residual $\partial_t h + \partial_x (u h)$ of the 1D shallow water system
for flow depth `h : ℝ → ℝ → ℝ` and flow velocity `u : ℝ → ℝ → ℝ`. -/
noncomputable def shallowWaterMassResidual (h u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun τ ↦ h τ x) t + deriv (fun ξ ↦ u t ξ * h t ξ) x

theorem shallowWaterMassResidual_def (h u : ℝ → ℝ → ℝ) (t x : ℝ) :
    shallowWaterMassResidual h u t x =
      deriv (fun τ ↦ h τ x) t + deriv (fun ξ ↦ u t ξ * h t ξ) x := rfl

/-- Momentum balance residual
$\partial_t (u h) + \partial_x (u^2 h + \frac{1}{2} g h^2) + g h B'(x)$
of the 1D shallow water system over seabed profile `B : ℝ → ℝ` with gravity `g : ℝ`. -/
noncomputable def shallowWaterMomentumResidual (g : ℝ) (B : ℝ → ℝ) (h u : ℝ → ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  deriv (fun τ ↦ u τ x * h τ x) t +
    deriv (fun ξ ↦ u t ξ ^ 2 * h t ξ + (1 / 2) * g * h t ξ ^ 2) x +
    g * h t x * deriv B x

theorem shallowWaterMomentumResidual_def (g : ℝ) (B : ℝ → ℝ) (h u : ℝ → ℝ → ℝ) (t x : ℝ) :
    shallowWaterMomentumResidual g B h u t x =
      deriv (fun τ ↦ u τ x * h τ x) t +
        deriv (fun ξ ↦ u t ξ ^ 2 * h t ξ + (1 / 2) * g * h t ξ ^ 2) x +
        g * h t x * deriv B x := rfl

/-- A resting water column `(h(t, x), u(t, x)) = (H₀, 0)` over a constant seabed `B(x) = B₀`
satisfies both shallow water equations identically. -/
theorem shallowWaterResidual_const_resting_flat (g H₀ B₀ t x : ℝ) :
    shallowWaterMassResidual (fun _ _ ↦ H₀) (fun _ _ ↦ 0) t x = 0 ∧
    shallowWaterMomentumResidual g (fun _ ↦ B₀) (fun _ _ ↦ H₀) (fun _ _ ↦ 0) t x = 0 := by
  have hd_const : ∀ c : ℝ, deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := fun c ↦ by ext; simp
  simp [shallowWaterMassResidual_def, shallowWaterMomentumResidual_def, hd_const]

end ContinuousShallowWater

/-! ### 2. Tsunami Seabed, Boundary Conditions, and Table 4 Benchmark Geometry -/

section TsunamiBoundaryAndGeometry

/-- Linearly sloping seabed elevation $B(x) = 40 x / L$ on $[0, L]$. -/
noncomputable def tsunamiSeabed (L x : ℝ) : ℝ := 40 * x / L

theorem tsunamiSeabed_def (L x : ℝ) : tsunamiSeabed L x = 40 * x / L := rfl

@[simp, grind =]
theorem tsunamiSeabed_zero (L : ℝ) : tsunamiSeabed L 0 = 0 := by simp [tsunamiSeabed_def]

@[simp, grind =]
theorem tsunamiSeabed_self {L : ℝ} (hL : L ≠ 0) : tsunamiSeabed L L = 40 := by
  rw [tsunamiSeabed_def]; field_simp [hL]

/-- Constant seabed slope $B'(x) = 40 / L$ of `tsunamiSeabed L`. -/
theorem deriv_tsunamiSeabed (L x : ℝ) : deriv (tsunamiSeabed L) x = 40 / L := by
  have hfun : tsunamiSeabed L = fun ξ ↦ (40 / L) * ξ := by
    ext ξ; rw [tsunamiSeabed_def]; ring
  rw [hfun]
  simp

/-- Offshore ($x = 0$) tsunami wave-maker water depth
$h(t, 0) = 64.5 + M_h \sin(\pi (4 t / 86400 - 1 / 2))$. -/
noncomputable def tsunamiLeftDepth (M_h t : ℝ) : ℝ :=
  64.5 + M_h * Real.sin (Real.pi * (4 * t / 86400 - 1 / 2))

theorem tsunamiLeftDepth_def (M_h t : ℝ) :
    tsunamiLeftDepth M_h t = 64.5 + M_h * Real.sin (Real.pi * (4 * t / 86400 - 1 / 2)) := rfl

/-- Offshore ($x = 0$) tsunami inflow velocity
$u(t, 0) = \sqrt{g} (\sqrt{h(t, 0)} - \sqrt{H_0})$. -/
noncomputable def tsunamiLeftVelocity (g H₀ M_h t : ℝ) : ℝ :=
  Real.sqrt g * (Real.sqrt (tsunamiLeftDepth M_h t) - Real.sqrt H₀)

theorem tsunamiLeftVelocity_def (g H₀ M_h t : ℝ) :
    tsunamiLeftVelocity g H₀ M_h t =
      Real.sqrt g * (Real.sqrt (tsunamiLeftDepth M_h t) - Real.sqrt H₀) := rfl

/-- Uniform strict positivity `61.3 ≤ tsunamiLeftDepth M_h t` (hence `0 < tsunamiLeftDepth M_h t`)
for every amplitude `M_h ∈ [0.2, 3.2]` and every time `t : ℝ`. -/
theorem tsunamiLeftDepth_pos {M_h : ℝ} (hM_lo : 0.2 ≤ M_h) (hM_hi : M_h ≤ 3.2) (t : ℝ) :
    0 < tsunamiLeftDepth M_h t := by
  rw [tsunamiLeftDepth_def]
  have hsin : -1 ≤ Real.sin (Real.pi * (4 * t / 86400 - 1 / 2)) := Real.neg_one_le_sin _
  have hM_nonneg : 0 ≤ M_h := by linarith
  have hprod : -3.2 ≤ M_h * Real.sin (Real.pi * (4 * t / 86400 - 1 / 2)) := by
    nlinarith
  linarith

/-- Exact evaluation at `t = 0`: `tsunamiLeftDepth M_h 0 = 64.5 - M_h`, matching the resting depth
`H₀ = 61.5` and zero inflow velocity `tsunamiLeftVelocity g 61.5 3 0 = 0` when `M_h = 3`. -/
theorem tsunamiLeftBoundary_at_zero (g M_h : ℝ) :
    tsunamiLeftDepth M_h 0 = 64.5 - M_h ∧
    tsunamiLeftDepth 3 0 = 61.5 ∧
    tsunamiLeftVelocity g 61.5 3 0 = 0 := by
  have harg : Real.pi * (4 * (0 : ℝ) / 86400 - 1 / 2) = -(Real.pi / 2) := by ring
  have hsin : Real.sin (Real.pi * (4 * (0 : ℝ) / 86400 - 1 / 2)) = -1 := by
    rw [harg, Real.sin_neg, Real.sin_pi_div_two]
  have h0 : tsunamiLeftDepth M_h 0 = 64.5 - M_h := by
    rw [tsunamiLeftDepth_def, hsin]; ring
  have h3 : tsunamiLeftDepth 3 0 = 61.5 := by
    rw [tsunamiLeftDepth_def, hsin]; ring
  refine ⟨h0, h3, ?_⟩
  rw [tsunamiLeftVelocity_def, h3, sub_self, mul_zero]

/-- Exact Table 4 and grid/sensor/facility geometry verification for the tsunami forecast model:
- Spatial grid: `4000 * 324 = 1296000 = L` (`N_x = 4001` nodes at spacing `Δx = 324` m).
- Time grid: `6000 * 10 = 60000 = T` (`N_t = 6000` steps of `Δt = 10` s).
- Sensor array: `81` sensors at spacing `50 * 324 = 16200` m (`80 * 50 = 4000`,
  `80 * 16200 = 1296000 = L`), measuring `[h, u h]ᵀ` for `81 * 2 = 162` inputs.
- Target facility at node `j = 2313 < 4001` (`2313 * 324 = 749412` m) and lead time `ΔK = 900`
  steps (`900 * 10 = 9000` s). -/
theorem tsunami_benchmark_grid_and_sensor_identities :
    4000 * 324 = 1296000 ∧
    6000 * 10 = 60000 ∧
    50 * 324 = 16200 ∧
    80 * 50 = 4000 ∧
    80 * 16200 = 1296000 ∧
    81 * 2 = 162 ∧
    2313 < 4001 ∧
    2313 * 324 = 749412 ∧
    900 * 10 = 9000 := by
  decide

end TsunamiBoundaryAndGeometry

/-! ### 3. Conservative Lax–Friedrichs Scheme and Tsunami Predictability -/

section LaxFriedrichsShallowWater

/-- Conservative 1D shallow-water physical flux `F(h, q) = (q, q² / h + (1 / 2) * g * h²)` in
terms of water depth `h` and discharge `q = u * h`. -/
noncomputable def shallowWaterFlux (g : ℝ) (U : ℝ × ℝ) : ℝ × ℝ :=
  (U.2, U.2 ^ 2 / U.1 + (1 / 2) * g * U.1 ^ 2)

theorem shallowWaterFlux_def (g : ℝ) (U : ℝ × ℝ) :
    shallowWaterFlux g U = (U.2, U.2 ^ 2 / U.1 + (1 / 2) * g * U.1 ^ 2) := rfl

@[simp, grind =]
theorem shallowWaterFlux_fst (g : ℝ) (U : ℝ × ℝ) : (shallowWaterFlux g U).1 = U.2 := rfl

@[simp, grind =]
theorem shallowWaterFlux_snd (g : ℝ) (U : ℝ × ℝ) :
    (shallowWaterFlux g U).2 = U.2 ^ 2 / U.1 + (1 / 2) * g * U.1 ^ 2 := rfl

/-- Bed-slope source term `S(h, q) = (0, -g * h * slope)` for the conservative 1D shallow water
equations. -/
def shallowWaterSource (g slope : ℝ) (U : ℝ × ℝ) : ℝ × ℝ :=
  (0, -g * U.1 * slope)

theorem shallowWaterSource_def (g slope : ℝ) (U : ℝ × ℝ) :
    shallowWaterSource g slope U = (0, -g * U.1 * slope) := rfl

@[simp, grind =]
theorem shallowWaterSource_fst (g slope : ℝ) (U : ℝ × ℝ) :
    (shallowWaterSource g slope U).1 = 0 := rfl

@[simp, grind =]
theorem shallowWaterSource_snd (g slope : ℝ) (U : ℝ × ℝ) :
    (shallowWaterSource g slope U).2 = -g * U.1 * slope := rfl

/-- One-step first-order Lax–Friedrichs conservative update at cell `j : ℤ` for the 1D shallow
water equations with wave-speed parameter `α = dx / dt` and seabed slope `slope : ℤ → ℝ`, built
directly from `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux` and `conservativeUpdate`. -/
noncomputable def shallowWaterLaxFriedrichsStep (g dx dt : ℝ) (slope : ℤ → ℝ)
    (U : ℤ → ℝ × ℝ) (j : ℤ) : ℝ × ℝ :=
  let Fnum : ℤ → ℝ × ℝ := fun k ↦
    laxFriedrichsFlux (shallowWaterFlux g) (dx / dt) (U k) (U (k + 1))
  conservativeUpdate dt dx U Fnum j + dt • shallowWaterSource g (slope j) (U j)

theorem shallowWaterLaxFriedrichsStep_def (g dx dt : ℝ) (slope : ℤ → ℝ)
    (U : ℤ → ℝ × ℝ) (j : ℤ) :
    shallowWaterLaxFriedrichsStep g dx dt slope U j =
      conservativeUpdate dt dx U
        (fun k ↦ laxFriedrichsFlux (shallowWaterFlux g) (dx / dt) (U k) (U (k + 1))) j +
        dt • shallowWaterSource g (slope j) (U j) := rfl

/-- Exact stencil expansion of `shallowWaterLaxFriedrichsStep` for `dx ≠ 0` and `dt ≠ 0`:
$U_j^{n+1} = \frac{1}{2}(U_{j-1}^n + U_{j+1}^n) - \frac{\Delta t}{2\Delta x}(F(U_{j+1}^n) -
F(U_{j-1}^n)) + \Delta t S_j(U_j^n)$. -/
theorem shallowWaterLaxFriedrichsStep_eq_stencil (g : ℝ) {dx dt : ℝ} (hdx : dx ≠ 0) (hdt : dt ≠ 0)
    (slope : ℤ → ℝ) (U : ℤ → ℝ × ℝ) (j : ℤ) :
    shallowWaterLaxFriedrichsStep g dx dt slope U j =
      ((1 / 2 : ℝ) * ((U (j - 1)).1 + (U (j + 1)).1) -
          (dt / (2 * dx)) * ((shallowWaterFlux g (U (j + 1))).1 -
            (shallowWaterFlux g (U (j - 1))).1) +
          dt * (shallowWaterSource g (slope j) (U j)).1,
       (1 / 2 : ℝ) * ((U (j - 1)).2 + (U (j + 1)).2) -
          (dt / (2 * dx)) * ((shallowWaterFlux g (U (j + 1))).2 -
            (shallowWaterFlux g (U (j - 1))).2) +
          dt * (shallowWaterSource g (slope j) (U j)).2) := by
  ext <;>
  · simp only [shallowWaterLaxFriedrichsStep_def, conservativeUpdate_def, laxFriedrichsFlux_def,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, sub_add_cancel]
    field_simp [hdx, hdt]
    ring

/-- Lake-at-rest steady-state preservation: over a flat seabed (`slope = 0`), a uniform resting
state `U _ = (H₀, 0)` is an exact fixed point of `shallowWaterLaxFriedrichsStep`. -/
theorem shallowWaterLaxFriedrichsStep_const_resting (g dx dt H₀ : ℝ) (j : ℤ) :
    shallowWaterLaxFriedrichsStep g dx dt 0 (fun _ ↦ (H₀, 0)) j = (H₀, 0) := by
  rw [shallowWaterLaxFriedrichsStep_def,
    conservativeUpdate_laxFriedrichsFlux_of_const dt dx (shallowWaterFlux g) (dx / dt)
      (fun _ ↦ rfl) j]
  ext <;> simp [shallowWaterSource]

/-- Exact discrete mass conservation over any integer cell interval `[a, b]` (`a ≤ b`) for
`shallowWaterLaxFriedrichsStep`: `dx * ∑_{j=a}^b h_j^{n+1}` equals `dx * ∑_{j=a}^b h_j^n` minus
the net Lax–Friedrichs numerical mass flux across the endpoints `b + 1/2` and `a - 1/2`. -/
theorem sum_Icc_shallowWaterLaxFriedrichsStep_fst (g : ℝ) {dx dt : ℝ} (hdx : dx ≠ 0)
    (slope : ℤ → ℝ) (U : ℤ → ℝ × ℝ) {a b : ℤ} (hab : a ≤ b) :
    dx * ∑ j ∈ Finset.Icc a b, (shallowWaterLaxFriedrichsStep g dx dt slope U j).1 =
      dx * ∑ j ∈ Finset.Icc a b, (U j).1 -
        dt * ((laxFriedrichsFlux (shallowWaterFlux g) (dx / dt) (U b) (U (b + 1))).1 -
          (laxFriedrichsFlux (shallowWaterFlux g) (dx / dt) (U (a - 1)) (U a)).1) := by
  let Fnum : ℤ → ℝ × ℝ := fun k ↦
    laxFriedrichsFlux (shallowWaterFlux g) (dx / dt) (U k) (U (k + 1))
  have hcons := congrArg Prod.fst (sum_Icc_conservativeUpdate dt dx U Fnum hab)
  simp only [Prod.smul_fst, Prod.fst_sum, smul_eq_mul, Prod.fst_sub, Fnum, sub_add_cancel] at hcons
  have hsum : (∑ j ∈ Finset.Icc a b, (shallowWaterLaxFriedrichsStep g dx dt slope U j).1) =
      ∑ j ∈ Finset.Icc a b, (conservativeUpdate dt dx U Fnum j).1 :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp [shallowWaterLaxFriedrichsStep_def, shallowWaterSource, Fnum]
  rw [hsum, hcons]
  field_simp [hdx]

/-- Tsunami predictability radius `ρ` at lead time `K + ΔK` (e.g. `ΔK = 900` steps for the
`9000` s facility wave-height forecast in Section 5) given observations over `[0, K]`. -/
noncomputable def tsunamiPredictabilityRadius {n m : Type*} [DecidableEq n] [Fintype m]
    (f : (n → ℝ) → (n → ℝ)) (h : (n → ℝ) → (m → ℝ)) (w : (n → ℝ) → ℝ)
    (u₀ : n → ℝ) (step : ℝ) (K ΔK : ℕ) (ε δ : ℝ) (I : Finset n) : ℝ :=
  empiricalPredictabilityRadius f h w u₀ step K ΔK ε δ I

theorem tsunamiPredictabilityRadius_def {n m : Type*} [DecidableEq n] [Fintype m]
    (f : (n → ℝ) → (n → ℝ)) (h : (n → ℝ) → (m → ℝ)) (w : (n → ℝ) → ℝ)
    (u₀ : n → ℝ) (step : ℝ) (K ΔK : ℕ) (ε δ : ℝ) (I : Finset n) :
    tsunamiPredictabilityRadius f h w u₀ step K ΔK ε δ I =
      empiricalPredictabilityRadius f h w u₀ step K ΔK ε δ I := rfl

end LaxFriedrichsShallowWater

end Papers.arxiv_2307_07178
