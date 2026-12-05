/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Moehle, "Optimal Racing of an
   Energy-Limited Vehicle", arXiv:2306.06419, https://arxiv.org/abs/2306.06419v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Vehicle Model, Optimal Control Problems, and Lossless Reformulations (`arXiv:2306.06419`)

This module formalizes the physical vehicle and drivetrain parameters, trajectory carriers,
feasibility predicates, and lossless kinetic-energy reformulations for the optimal racing control
problem `(10)` and its convex relaxation `(14)` from Sections 2–3.1 of Nicholas Moehle, *"Optimal
Racing of an Energy-Limited Vehicle"* (`arXiv:2306.06419`).

## Main declarations

- `Papers.arxiv_2306_06419.VehicleParams`: time horizon `T`, physical vehicle constants, bounds,
  and strictly increasing, continuous convex engine characteristic `fEng` on `[P_min, P_max]`.
- `Papers.arxiv_2306_06419.VehicleParams.fEngInv`: inverse of `fEng` on
  `[fEng P_min, fEng P_max]` with continuity, monotonicity, and cancellation API.
- `Papers.arxiv_2306_06419.VehicleParams.kineticEnergyVel_le_iff` and
  `Papers.arxiv_2306_06419.VehicleParams.deriv_kineticEnergyVel_le_iff`: lossless kinetic-energy
  equivalences for the speed and acceleration constraints (Section 3.1).
- `Papers.arxiv_2306_06419.Trajectory` / `RelaxedTrajectory` / `HorizonTrajectory` /
  `HorizonRelaxedTrajectory`: genuine function-space trajectory carriers over `[0, T]`.
- `Papers.arxiv_2306_06419.IsFeasible` / `IsRelaxedFeasible` / `IsSmoothFeasible` /
  `IsSmoothRelaxedFeasible`: feasibility predicates matching `(10)` and `(14)` in AC a.e. and
  pointwise-differentiable formulations.

## Source correspondence

- `opt_racing.tex` (Sections 2–3.1, labels `e-dynamics`,
  `e-speed-limits`, `e-accel-limits`, `e-energy`, `e-energy-dyn`, `e-drivetrain`,
  `e-energy-limits`, `e-opt-ctrl`, `e-relaxed-energy-def`, `e-relaxed-energy-dyn`,
  `e-power-bounds`, `e-relaxed-opt-ctrl`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2306_06419

/-! ### Vehicle and problem parameters (Sections 2 & 3) -/

/-- Parameters for the longitudinal energy-limited vehicle optimal control problem over `[0, T]`,
covering physical vehicle constants, initial/terminal states, time-varying speed and acceleration
bounds, internal energy limits, and an increasing convex engine characteristic `fEng` on
`[P^{drv,min}, P^{drv,max}]`. -/
structure VehicleParams where
  /-- Time horizon `T ≥ 0`. -/
  T : ℝ
  /-- Initial position `x^{init}`. -/
  xInit : ℝ
  /-- Initial velocity `v^{init}`. -/
  vInit : ℝ
  /-- Initial internal energy `E^{init}`. -/
  EInit : ℝ
  /-- Required minimum terminal position `x^{end}`. -/
  xEnd : ℝ
  /-- Vehicle mass `m > 0`. -/
  m : ℝ
  /-- Air density `ρ > 0`. -/
  rho : ℝ
  /-- Vehicle frontal area `A > 0`. -/
  A : ℝ
  /-- Aerodynamic drag coefficient `C_D > 0`. -/
  CD : ℝ
  /-- Rolling resistance coefficient `C^{rr} > 0`. -/
  Crr : ℝ
  /-- Minimum internal energy `E^{min}`. -/
  EMin : ℝ
  /-- Maximum internal energy `E^{max}`. -/
  EMax : ℝ
  /-- Minimum drive power `P^{drv,min}`. -/
  PMin : ℝ
  /-- Maximum drive power `P^{drv,max}`. -/
  PMax : ℝ
  /-- Time-varying lower velocity limit `v^{min}_t ≥ 0`. -/
  vMin : ℝ → ℝ
  /-- Time-varying upper velocity limit `v^{max}_t`. -/
  vMax : ℝ → ℝ
  /-- Time-varying upper acceleration limit `a^{max}_t`. -/
  aMax : ℝ → ℝ
  /-- Engine characteristic `f^{eng} : ℝ → ℝ` considered on `[P^{drv,min}, P^{drv,max}]`. -/
  fEng : ℝ → ℝ
  hT : 0 ≤ T
  hm : 0 < m
  hrho : 0 < rho
  hA : 0 < A
  hCD : 0 < CD
  hCrr : 0 < Crr
  hvMin_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ vMin t
  hvMax_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ vMax t
  hvInit_nonneg : 0 ≤ vInit
  hP_le : PMin ≤ PMax
  hfEng_cont : ContinuousOn fEng (Icc PMin PMax)
  hfEng_strictMono : StrictMonoOn fEng (Icc PMin PMax)
  hfEng_convex : ConvexOn ℝ (Icc PMin PMax) fEng
  haMax_int : IntervalIntegrable aMax volume 0 T

namespace VehicleParams

/-- Update the travel horizon `T ≥ 0` of a `VehicleParams` specification while preserving all
physical constants, initial/terminal conditions, bounds, and engine characteristic. -/
def withHorizon (p : VehicleParams) (T : ℝ) (hT : 0 ≤ T)
    (hvMin : ∀ t ∈ Icc 0 T, 0 ≤ p.vMin t) (hvMax : ∀ t ∈ Icc 0 T, 0 ≤ p.vMax t)
    (haMax : IntervalIntegrable p.aMax volume 0 T) : VehicleParams :=
  { p with
    T := T
    hT := hT
    hvMin_nonneg := hvMin
    hvMax_nonneg := hvMax
    haMax_int := haMax }

@[simp]
theorem withHorizon_T (p : VehicleParams) (T : ℝ) (hT : 0 ≤ T)
    (hvMin : ∀ t ∈ Icc 0 T, 0 ≤ p.vMin t) (hvMax : ∀ t ∈ Icc 0 T, 0 ≤ p.vMax t)
    (haMax : IntervalIntegrable p.aMax volume 0 T) :
    (p.withHorizon T hT hvMin hvMax haMax).T = T := rfl

@[simp]
theorem withHorizon_EInit (p : VehicleParams) (T : ℝ) (hT : 0 ≤ T)
    (hvMin : ∀ t ∈ Icc 0 T, 0 ≤ p.vMin t) (hvMax : ∀ t ∈ Icc 0 T, 0 ≤ p.vMax t)
    (haMax : IntervalIntegrable p.aMax volume 0 T) :
    (p.withHorizon T hT hvMin hvMax haMax).EInit = p.EInit := rfl

@[simp]
theorem withHorizon_aMax (p : VehicleParams) (T : ℝ) (hT : 0 ≤ T)
    (hvMin : ∀ t ∈ Icc 0 T, 0 ≤ p.vMin t) (hvMax : ∀ t ∈ Icc 0 T, 0 ≤ p.vMax t)
    (haMax : IntervalIntegrable p.aMax volume 0 T) :
    (p.withHorizon T hT hvMin hvMax haMax).aMax = p.aMax := rfl

/-- Domain `[P^{drv,min}, P^{drv,max}]` of the engine characteristic `fEng`. -/
def powerDomain (p : VehicleParams) : Set ℝ := Icc p.PMin p.PMax

/-- Image `[f^{eng}(P^{drv,min}), f^{eng}(P^{drv,max})]` of `powerDomain` under `fEng`. -/
def engineRange (p : VehicleParams) : Set ℝ := Icc (p.fEng p.PMin) (p.fEng p.PMax)

theorem powerDomain_eq (p : VehicleParams) : p.powerDomain = Icc p.PMin p.PMax := rfl

theorem engineRange_eq (p : VehicleParams) :
    p.engineRange = Icc (p.fEng p.PMin) (p.fEng p.PMax) := rfl

@[simp]
theorem mem_powerDomain_iff (p : VehicleParams) {P : ℝ} :
    P ∈ p.powerDomain ↔ p.PMin ≤ P ∧ P ≤ p.PMax := Iff.rfl

@[simp]
theorem mem_engineRange_iff (p : VehicleParams) {y : ℝ} :
    y ∈ p.engineRange ↔ p.fEng p.PMin ≤ y ∧ y ≤ p.fEng p.PMax := Iff.rfl

/-- The image of `[PMin, PMax]` under continuous monotone `fEng` equals
`[fEng PMin, fEng PMax]`. -/
theorem image_powerDomain (p : VehicleParams) : p.fEng '' p.powerDomain = p.engineRange :=
  p.hfEng_cont.image_Icc_of_monotoneOn p.hP_le p.hfEng_strictMono.monotoneOn

/-- Left inverse of `fEng` on `engineRange = [fEng PMin, fEng PMax]`. -/
noncomputable def fEngInv (p : VehicleParams) (y : ℝ) : ℝ :=
  Function.invFunOn p.fEng p.powerDomain y

theorem fEngInv_def (p : VehicleParams) (y : ℝ) :
    p.fEngInv y = Function.invFunOn p.fEng p.powerDomain y := rfl

/-- For `y ∈ [fEng PMin, fEng PMax]`, `fEngInv y ∈ [PMin, PMax]`. -/
theorem fEngInv_mem_powerDomain (p : VehicleParams) {y : ℝ} (hy : y ∈ p.engineRange) :
    p.fEngInv y ∈ p.powerDomain := by
  rw [← p.image_powerDomain] at hy
  exact Function.invFunOn_mem hy

/-- For `y ∈ [fEng PMin, fEng PMax]`, `fEng (fEngInv y) = y`. -/
@[simp]
theorem fEng_fEngInv (p : VehicleParams) {y : ℝ} (hy : y ∈ p.engineRange) :
    p.fEng (p.fEngInv y) = y := by
  rw [← p.image_powerDomain] at hy
  exact Function.invFunOn_eq hy

/-- For `P ∈ [PMin, PMax]`, `fEngInv (fEng P) = P`. -/
@[simp]
theorem fEngInv_fEng (p : VehicleParams) {P : ℝ} (hP : P ∈ p.powerDomain) :
    p.fEngInv (p.fEng P) = P := by
  have hy : p.fEng P ∈ p.engineRange := by
    rw [← p.image_powerDomain]
    exact ⟨P, hP, rfl⟩
  exact p.hfEng_strictMono.injOn (p.fEngInv_mem_powerDomain hy) hP (p.fEng_fEngInv hy)

/-- Monotonicity of `fEngInv` on `[fEng PMin, fEng PMax]`. -/
theorem fEngInv_monotone (p : VehicleParams) : MonotoneOn p.fEngInv p.engineRange := by
  intro y₁ hy₁ y₂ hy₂ hle
  by_contra hlt
  push Not at hlt
  have hf := p.hfEng_strictMono (p.fEngInv_mem_powerDomain hy₂) (p.fEngInv_mem_powerDomain hy₁) hlt
  rw [p.fEng_fEngInv hy₂, p.fEng_fEngInv hy₁] at hf
  linarith

/-- Strict monotonicity of `fEngInv` on `[fEng PMin, fEng PMax]`. -/
theorem fEngInv_strictMono (p : VehicleParams) : StrictMonoOn p.fEngInv p.engineRange := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hle := p.fEngInv_monotone hy₁ hy₂ hlt.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h1 := p.fEng_fEngInv hy₁
  have h2 := p.fEng_fEngInv hy₂
  rw [heq] at h1
  linarith

/-- Continuity of `fEngInv` on `[fEng PMin, fEng PMax]`. -/
theorem continuousOn_fEngInv (p : VehicleParams) : ContinuousOn p.fEngInv p.engineRange := by
  let F : p.powerDomain ≃ p.engineRange :=
    { toFun := fun x ↦ ⟨p.fEng x.1, p.image_powerDomain ▸ ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨p.fEngInv y.1, p.fEngInv_mem_powerDomain y.2⟩
      left_inv := fun x ↦ Subtype.ext (p.fEngInv_fEng x.2)
      right_inv := fun y ↦ Subtype.ext (p.fEng_fEngInv y.2) }
  have hF_cont : Continuous F :=
    (continuousOn_iff_continuous_domRestrict.mp p.hfEng_cont).subtype_mk _
  have : CompactSpace p.powerDomain := isCompact_iff_compactSpace.mp isCompact_Icc
  have hinv_cont : Continuous F.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 hF_cont
  have hval : Continuous (fun y : p.engineRange ↦ p.fEngInv y.1) :=
    continuous_subtype_val.comp hinv_cont
  exact continuousOn_iff_continuous_domRestrict.mpr hval

/-- Inversion of `fEng P ≤ y` for `P ∈ [PMin, PMax]` and `y ∈ [fEng PMin, fEng PMax]`:
`P ≤ fEngInv y`. -/
theorem le_fEngInv_of_fEng_le (p : VehicleParams) {P y : ℝ} (hP : P ∈ p.powerDomain)
    (hy : y ∈ p.engineRange) (h : p.fEng P ≤ y) : P ≤ p.fEngInv y := by
  have hPy : p.fEng P ∈ p.engineRange := by
    rw [← p.image_powerDomain]
    exact ⟨P, hP, rfl⟩
  have hmono := p.fEngInv_monotone hPy hy h
  rwa [p.fEngInv_fEng hP] at hmono

/-- Aerodynamic drag power in terms of velocity: `(1/2) ρ A C_D v^3`. -/
noncomputable def dragPowerVel (p : VehicleParams) (v : ℝ) : ℝ :=
  (1 / 2) * p.rho * p.A * p.CD * v ^ 3

theorem dragPowerVel_def (p : VehicleParams) (v : ℝ) :
    p.dragPowerVel v = (1 / 2) * p.rho * p.A * p.CD * v ^ 3 := rfl

@[simp]
theorem dragPowerVel_apply (p : VehicleParams) (v : ℝ) :
    p.dragPowerVel v = (1 / 2) * p.rho * p.A * p.CD * v ^ 3 := rfl

/-- Rolling resistance power in terms of velocity: `C^{rr} v^2`. -/
def rrPowerVel (p : VehicleParams) (v : ℝ) : ℝ :=
  p.Crr * v ^ 2

theorem rrPowerVel_def (p : VehicleParams) (v : ℝ) :
    p.rrPowerVel v = p.Crr * v ^ 2 := rfl

@[simp]
theorem rrPowerVel_apply (p : VehicleParams) (v : ℝ) :
    p.rrPowerVel v = p.Crr * v ^ 2 := rfl

/-- Kinetic energy `(1/2) m v^2`. -/
noncomputable def kineticEnergyVel (p : VehicleParams) (v : ℝ) : ℝ :=
  (1 / 2) * p.m * v ^ 2

theorem kineticEnergyVel_def (p : VehicleParams) (v : ℝ) :
    p.kineticEnergyVel v = (1 / 2) * p.m * v ^ 2 := rfl

@[simp]
theorem kineticEnergyVel_apply (p : VehicleParams) (v : ℝ) :
    p.kineticEnergyVel v = (1 / 2) * p.m * v ^ 2 := rfl

/-- Aerodynamic drag power in terms of kinetic energy: `(1/2) ρ A C_D (2 K / m)^(3/2)`. -/
noncomputable def dragPowerEnergy (p : VehicleParams) (K : ℝ) : ℝ :=
  (1 / 2) * p.rho * p.A * p.CD * (2 * K / p.m) ^ ((3 : ℝ) / 2)

theorem dragPowerEnergy_def (p : VehicleParams) (K : ℝ) :
    p.dragPowerEnergy K = (1 / 2) * p.rho * p.A * p.CD * (2 * K / p.m) ^ ((3 : ℝ) / 2) := rfl

@[simp]
theorem dragPowerEnergy_apply (p : VehicleParams) (K : ℝ) :
    p.dragPowerEnergy K = (1 / 2) * p.rho * p.A * p.CD * (2 * K / p.m) ^ ((3 : ℝ) / 2) := rfl

/-- Rolling resistance power in terms of kinetic energy: `2 C^{rr} K / m`. -/
noncomputable def rrPowerEnergy (p : VehicleParams) (K : ℝ) : ℝ :=
  2 * p.Crr * K / p.m

theorem rrPowerEnergy_def (p : VehicleParams) (K : ℝ) :
    p.rrPowerEnergy K = 2 * p.Crr * K / p.m := rfl

@[simp]
theorem rrPowerEnergy_apply (p : VehicleParams) (K : ℝ) :
    p.rrPowerEnergy K = 2 * p.Crr * K / p.m := rfl

/-- Equivalence between `dragPowerVel p v` and `dragPowerEnergy p ((1/2) * m * v^2)` for `v ≥ 0`. -/
theorem dragPowerVel_eq_dragPowerEnergy (p : VehicleParams) {v : ℝ} (hv : 0 ≤ v) :
    p.dragPowerVel v = p.dragPowerEnergy ((1 / 2) * p.m * v ^ 2) := by
  rw [dragPowerVel_def, dragPowerEnergy_def]
  have hm : p.m ≠ 0 := p.hm.ne'
  have hinner : 2 * ((1 / 2) * p.m * v ^ 2) / p.m = v ^ 2 := by field_simp [hm]
  rw [hinner]
  congr 1
  rw [← Real.rpow_natCast v 2, ← Real.rpow_mul hv]
  norm_num

/-- Equivalence between `rrPowerVel p v` and `rrPowerEnergy p ((1/2) * m * v^2)`. -/
theorem rrPowerVel_eq_rrPowerEnergy (p : VehicleParams) (v : ℝ) :
    p.rrPowerVel v = p.rrPowerEnergy ((1 / 2) * p.m * v ^ 2) := by
  rw [rrPowerVel_def, rrPowerEnergy_def]
  have hm : p.m ≠ 0 := p.hm.ne'
  field_simp [hm]

/-- `dragPowerEnergy` matches `(1/2) ρ A C_D (√(2 K / m))^3` for `K ≥ 0`. -/
theorem dragPowerEnergy_eq_dragPowerVel_sqrt (p : VehicleParams) {K : ℝ} (hK : 0 ≤ K) :
    p.dragPowerEnergy K = p.dragPowerVel (Real.sqrt (2 * K / p.m)) := by
  rw [p.dragPowerVel_eq_dragPowerEnergy (Real.sqrt_nonneg _)]
  have hsq : (1 / 2) * p.m * (Real.sqrt (2 * K / p.m)) ^ 2 = K := by
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hK) p.hm.le)]
    field_simp [p.hm.ne']
  rw [hsq]

/-- `rrPowerEnergy` matches `rrPowerVel (√(2 K / m))` for `K ≥ 0`. -/
theorem rrPowerEnergy_eq_rrPowerVel_sqrt (p : VehicleParams) {K : ℝ} (hK : 0 ≤ K) :
    p.rrPowerEnergy K = p.rrPowerVel (Real.sqrt (2 * K / p.m)) := by
  rw [p.rrPowerVel_eq_rrPowerEnergy]
  have hsq : (1 / 2) * p.m * (Real.sqrt (2 * K / p.m)) ^ 2 = K := by
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hK) p.hm.le)]
    field_simp [p.hm.ne']
  rw [hsq]

/-- Lossless velocity-limit reformulation (Section 3.1): for nonnegative velocities `v₁, v₂ ≥ 0`,
`(1/2) m v₁^2 ≤ (1/2) m v₂^2` if and only if `v₁ ≤ v₂`. -/
theorem kineticEnergyVel_le_iff (p : VehicleParams) {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    p.kineticEnergyVel v₁ ≤ p.kineticEnergyVel v₂ ↔ v₁ ≤ v₂ := by
  rw [kineticEnergyVel_def, kineticEnergyVel_def]
  have hm2 : 0 < (1 / 2 : ℝ) * p.m := mul_pos (by norm_num) p.hm
  rw [mul_le_mul_iff_right₀ hm2]
  constructor
  · intro hsq
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hv₁, Real.sqrt_sq hv₂] at hsqrt
  · intro hle
    nlinarith

/-- Lossless acceleration-limit reformulation (Section 3.1, line 358): where `v t > 0` and
`K = (1/2) m v^2` near `t`, `deriv K t ≤ √(2 m K t) * a` if and only if `deriv v t ≤ a`. -/
theorem deriv_kineticEnergyVel_le_iff (p : VehicleParams) {v K : ℝ → ℝ} {t a : ℝ}
    (hv_pos : 0 < v t) (hv_diff : DifferentiableAt ℝ v t)
    (hK_ev : K =ᶠ[𝓝 t] fun s ↦ p.kineticEnergyVel (v s)) :
    deriv K t ≤ Real.sqrt (2 * p.m * K t) * a ↔ deriv v t ≤ a := by
  have hd : HasDerivAt (fun s ↦ (1 / 2) * p.m * (v s) ^ 2) (p.m * v t * deriv v t) t := by
    have h := (hv_diff.hasDerivAt.pow 2).const_mul ((1 / 2) * p.m)
    exact h.congr_deriv (by ring)
  have hK_deriv : deriv K t = p.m * v t * deriv v t := by
    have hK_eq : K =ᶠ[𝓝 t] fun s ↦ (1 / 2) * p.m * (v s) ^ 2 := by
      filter_upwards [hK_ev] with s hs
      simpa [kineticEnergyVel_def] using hs
    rw [hK_eq.deriv_eq, hd.deriv]
  have hKt : K t = (1 / 2) * p.m * (v t) ^ 2 := by
    simpa [kineticEnergyVel_def] using hK_ev.eq_of_nhds
  have hsqrt : Real.sqrt (2 * p.m * K t) = p.m * v t := by
    rw [hKt, show 2 * p.m * ((1 / 2) * p.m * (v t) ^ 2) = (p.m * v t) ^ 2 by ring]
    exact Real.sqrt_sq (mul_pos p.hm hv_pos).le
  rw [hK_deriv, hsqrt]
  exact mul_le_mul_iff_right₀ (mul_pos p.hm hv_pos)

end VehicleParams

/-! ### Trajectory carriers and feasibility predicates (Sections 2–4) -/

/-- Function-space decision variables for the unrelaxed optimal control problem `(10)`:
`(x, v, K, P^{drv}, P^{brk}, E)` on `[0, T]`. -/
@[ext]
structure Trajectory where
  /-- Position `x : ℝ → ℝ`. -/
  x : ℝ → ℝ
  /-- Velocity `v : ℝ → ℝ`. -/
  v : ℝ → ℝ
  /-- Kinetic energy `K : ℝ → ℝ`. -/
  K : ℝ → ℝ
  /-- Drive power `P^{drv} : ℝ → ℝ`. -/
  PDrv : ℝ → ℝ
  /-- Brake power `P^{brk} : ℝ → ℝ`. -/
  PBrk : ℝ → ℝ
  /-- Internal energy `E : ℝ → ℝ`. -/
  E : ℝ → ℝ

/-- Function-space decision variables for the relaxed optimal control problem `(14)`:
`(x, v, K, P^{drv}, E)` on `[0, T]`. -/
@[ext]
structure RelaxedTrajectory where
  /-- Position `x : ℝ → ℝ`. -/
  x : ℝ → ℝ
  /-- Velocity `v : ℝ → ℝ`. -/
  v : ℝ → ℝ
  /-- Kinetic energy `K : ℝ → ℝ`. -/
  K : ℝ → ℝ
  /-- Drive power `P^{drv} : ℝ → ℝ`. -/
  PDrv : ℝ → ℝ
  /-- Internal energy `E : ℝ → ℝ`. -/
  E : ℝ → ℝ

/-- Natural projection from a `Trajectory` to a `RelaxedTrajectory` dropping `PBrk`. -/
def Trajectory.toRelaxed (z : Trajectory) : RelaxedTrajectory :=
  { x := z.x
    v := z.v
    K := z.K
    PDrv := z.PDrv
    E := z.E }

@[simp]
theorem Trajectory.toRelaxed_x (z : Trajectory) : z.toRelaxed.x = z.x := rfl

@[simp]
theorem Trajectory.toRelaxed_v (z : Trajectory) : z.toRelaxed.v = z.v := rfl

@[simp]
theorem Trajectory.toRelaxed_K (z : Trajectory) : z.toRelaxed.K = z.K := rfl

@[simp]
theorem Trajectory.toRelaxed_PDrv (z : Trajectory) : z.toRelaxed.PDrv = z.PDrv := rfl

@[simp]
theorem Trajectory.toRelaxed_E (z : Trajectory) : z.toRelaxed.E = z.E := rfl

/-- Horizon-parameterized decision point `(T, z)` with `T ≥ 0` for the unrelaxed problem `(10)`
(Section 4 Pareto trade-off). -/
@[ext]
structure HorizonTrajectory where
  /-- Travel horizon `T`. -/
  T : ℝ
  /-- Nonnegativity `0 ≤ T`. -/
  hT : 0 ≤ T
  /-- Unrelaxed trajectory `z` on `[0, T]`. -/
  traj : Trajectory

/-- Horizon-parameterized decision point `(T, z)` with `T ≥ 0` for the relaxed problem `(14)`
(Section 4 Pareto trade-off). -/
@[ext]
structure HorizonRelaxedTrajectory where
  /-- Travel horizon `T`. -/
  T : ℝ
  /-- Nonnegativity `0 ≤ T`. -/
  hT : 0 ≤ T
  /-- Relaxed trajectory `z` on `[0, T]`. -/
  traj : RelaxedTrajectory

/-- Projection from `HorizonTrajectory` to `HorizonRelaxedTrajectory`. -/
def HorizonTrajectory.toRelaxed (w : HorizonTrajectory) : HorizonRelaxedTrajectory :=
  { T := w.T
    hT := w.hT
    traj := w.traj.toRelaxed }

@[simp]
theorem HorizonTrajectory.toRelaxed_T (w : HorizonTrajectory) : w.toRelaxed.T = w.T := rfl

@[simp]
theorem HorizonTrajectory.toRelaxed_traj (w : HorizonTrajectory) :
    w.toRelaxed.traj = w.traj.toRelaxed := rfl

/-- Feasibility predicate for the unrelaxed optimal control problem `(10)` over `[0, T]` with
absolutely continuous states `(x, v, K, E)` and a.e. ODE / power-bound satisfaction. -/
structure IsFeasible (p : VehicleParams) (z : Trajectory) : Prop where
  hx_ac : AbsolutelyContinuousOnInterval z.x 0 p.T
  hv_ac : AbsolutelyContinuousOnInterval z.v 0 p.T
  hK_ac : AbsolutelyContinuousOnInterval z.K 0 p.T
  hE_ac : AbsolutelyContinuousOnInterval z.E 0 p.T
  hx_init : z.x 0 = p.xInit
  hv_init : z.v 0 = p.vInit
  hE_init : z.E 0 = p.EInit
  hx_end : p.xEnd ≤ z.x p.T
  hx_dyn : ∀ᵐ t ∂volume.restrict (Icc 0 p.T), deriv z.x t = z.v t
  hv_bounds : ∀ t ∈ Icc 0 p.T, p.vMin t ≤ z.v t ∧ z.v t ≤ p.vMax t
  hv_accel : ∀ᵐ t ∂volume.restrict (Icc 0 p.T), deriv z.v t ≤ p.aMax t
  hK_def : ∀ t ∈ Icc 0 p.T, z.K t = p.kineticEnergyVel (z.v t)
  hPDrv_bounds : ∀ᵐ t ∂volume.restrict (Icc 0 p.T), z.PDrv t ∈ p.powerDomain
  hPBrk_nonneg : ∀ᵐ t ∂volume.restrict (Icc 0 p.T), 0 ≤ z.PBrk t
  hK_dyn : ∀ᵐ t ∂volume.restrict (Icc 0 p.T),
    deriv z.K t = z.PDrv t - p.dragPowerVel (z.v t) - p.rrPowerVel (z.v t) - z.PBrk t
  hE_dyn : ∀ᵐ t ∂volume.restrict (Icc 0 p.T), deriv z.E t = -p.fEng (z.PDrv t)
  hE_bounds : ∀ t ∈ Icc 0 p.T, p.EMin ≤ z.E t ∧ z.E t ≤ p.EMax

/-- Feasibility predicate for the relaxed convex optimal control problem `(14)` over `[0, T]` with
absolutely continuous states `(x, v, K, E)` and a.e. differential inequalities. -/
structure IsRelaxedFeasible (p : VehicleParams) (z : RelaxedTrajectory) : Prop where
  hx_ac : AbsolutelyContinuousOnInterval z.x 0 p.T
  hv_ac : AbsolutelyContinuousOnInterval z.v 0 p.T
  hK_ac : AbsolutelyContinuousOnInterval z.K 0 p.T
  hE_ac : AbsolutelyContinuousOnInterval z.E 0 p.T
  hx_init : z.x 0 = p.xInit
  hK_init : z.K 0 = p.kineticEnergyVel p.vInit
  hE_init : z.E 0 = p.EInit
  hx_end : p.xEnd ≤ z.x p.T
  hx_dyn : ∀ᵐ t ∂volume.restrict (Icc 0 p.T), deriv z.x t = z.v t
  hv_min : ∀ t ∈ Icc 0 p.T, p.vMin t ≤ z.v t
  hK_max : ∀ t ∈ Icc 0 p.T, z.K t ≤ p.kineticEnergyVel (p.vMax t)
  hK_accel : ∀ᵐ t ∂volume.restrict (Icc 0 p.T),
    deriv z.K t ≤ Real.sqrt (2 * p.m * z.K t) * p.aMax t
  hK_rel : ∀ t ∈ Icc 0 p.T, p.kineticEnergyVel (z.v t) ≤ z.K t
  hPDrv_bounds : ∀ᵐ t ∂volume.restrict (Icc 0 p.T), z.PDrv t ∈ p.powerDomain
  hK_dyn : ∀ᵐ t ∂volume.restrict (Icc 0 p.T),
    deriv z.K t ≤ z.PDrv t - p.dragPowerEnergy (z.K t) - p.rrPowerEnergy (z.K t)
  hE_dyn : ∀ᵐ t ∂volume.restrict (Icc 0 p.T), deriv z.E t ≤ -p.fEng (z.PDrv t)
  hE_bounds : ∀ t ∈ Icc 0 p.T, p.EMin ≤ z.E t ∧ z.E t ≤ p.EMax
  hEdot_bounds : ∀ᵐ t ∂volume.restrict (Icc 0 p.T), -deriv z.E t ∈ p.engineRange

/-- Pointwise-differentiable feasibility specialization of `(10)` on `[0, T]`. -/
structure IsSmoothFeasible (p : VehicleParams) (z : Trajectory) : Prop where
  hx_diff : ∀ t ∈ Icc 0 p.T, DifferentiableAt ℝ z.x t
  hv_diff : ∀ t ∈ Icc 0 p.T, DifferentiableAt ℝ z.v t
  hK_diff : ∀ t ∈ Icc 0 p.T, DifferentiableAt ℝ z.K t
  hE_diff : ∀ t ∈ Icc 0 p.T, DifferentiableAt ℝ z.E t
  hx_init : z.x 0 = p.xInit
  hv_init : z.v 0 = p.vInit
  hE_init : z.E 0 = p.EInit
  hx_end : p.xEnd ≤ z.x p.T
  hx_dyn : ∀ t ∈ Icc 0 p.T, deriv z.x t = z.v t
  hv_bounds : ∀ t ∈ Icc 0 p.T, p.vMin t ≤ z.v t ∧ z.v t ≤ p.vMax t
  hv_accel : ∀ t ∈ Icc 0 p.T, deriv z.v t ≤ p.aMax t
  hK_def : ∀ t ∈ Icc 0 p.T, z.K t = p.kineticEnergyVel (z.v t)
  hPDrv_bounds : ∀ t ∈ Icc 0 p.T, z.PDrv t ∈ p.powerDomain
  hPBrk_nonneg : ∀ t ∈ Icc 0 p.T, 0 ≤ z.PBrk t
  hK_dyn : ∀ t ∈ Icc 0 p.T,
    deriv z.K t = z.PDrv t - p.dragPowerVel (z.v t) - p.rrPowerVel (z.v t) - z.PBrk t
  hE_dyn : ∀ t ∈ Icc 0 p.T, deriv z.E t = -p.fEng (z.PDrv t)
  hE_bounds : ∀ t ∈ Icc 0 p.T, p.EMin ≤ z.E t ∧ z.E t ≤ p.EMax

/-- Pointwise-differentiable feasibility specialization of `(14)` on `[0, T]`. -/
structure IsSmoothRelaxedFeasible (p : VehicleParams) (z : RelaxedTrajectory) : Prop where
  hx_diff : ∀ t ∈ Icc 0 p.T, DifferentiableAt ℝ z.x t
  hv_diff : ∀ t ∈ Icc 0 p.T, DifferentiableAt ℝ z.v t
  hK_diff : ∀ t ∈ Icc 0 p.T, DifferentiableAt ℝ z.K t
  hE_diff : ∀ t ∈ Icc 0 p.T, DifferentiableAt ℝ z.E t
  hx_init : z.x 0 = p.xInit
  hK_init : z.K 0 = p.kineticEnergyVel p.vInit
  hE_init : z.E 0 = p.EInit
  hx_end : p.xEnd ≤ z.x p.T
  hx_dyn : ∀ t ∈ Icc 0 p.T, deriv z.x t = z.v t
  hv_min : ∀ t ∈ Icc 0 p.T, p.vMin t ≤ z.v t
  hK_max : ∀ t ∈ Icc 0 p.T, z.K t ≤ p.kineticEnergyVel (p.vMax t)
  hK_accel : ∀ t ∈ Icc 0 p.T, deriv z.K t ≤ Real.sqrt (2 * p.m * z.K t) * p.aMax t
  hK_rel : ∀ t ∈ Icc 0 p.T, p.kineticEnergyVel (z.v t) ≤ z.K t
  hPDrv_bounds : ∀ t ∈ Icc 0 p.T, z.PDrv t ∈ p.powerDomain
  hK_dyn : ∀ t ∈ Icc 0 p.T,
    deriv z.K t ≤ z.PDrv t - p.dragPowerEnergy (z.K t) - p.rrPowerEnergy (z.K t)
  hE_dyn : ∀ t ∈ Icc 0 p.T, deriv z.E t ≤ -p.fEng (z.PDrv t)
  hE_bounds : ∀ t ∈ Icc 0 p.T, p.EMin ≤ z.E t ∧ z.E t ≤ p.EMax
  hEdot_bounds : ∀ t ∈ Icc 0 p.T, -deriv z.E t ∈ p.engineRange

/-- A pointwise-differentiable feasible trajectory of `(10)` whose state derivatives are
interval-integrable (for example, `C^1` or piecewise-smooth controls) is `IsFeasible`. -/
theorem IsSmoothFeasible.toIsFeasible {p : VehicleParams} {z : Trajectory}
    (hz : IsSmoothFeasible p z)
    (hvx_int : IntervalIntegrable (deriv z.x) volume 0 p.T)
    (hv_int : IntervalIntegrable (deriv z.v) volume 0 p.T)
    (hK_int : IntervalIntegrable (deriv z.K) volume 0 p.T)
    (hE_int : IntervalIntegrable (deriv z.E) volume 0 p.T) : IsFeasible p z := by
  have to_ac : ∀ (f : ℝ → ℝ), (∀ t ∈ Icc 0 p.T, DifferentiableAt ℝ f t) →
      IntervalIntegrable (deriv f) volume 0 p.T →
      AbsolutelyContinuousOnInterval f 0 p.T := fun f hdiff hint ↦ by
    have hcont : ContinuousOn f (uIcc 0 p.T) := fun t ht ↦
      (hdiff t (uIcc_of_le p.hT ▸ ht)).continuousAt.continuousWithinAt
    refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hcont
      countable_empty (fun t ht ↦ ?_) hint
    have ht0 : 0 < t := by simpa [min_eq_left p.hT] using ht.1.1
    have htT : t < p.T := by simpa [max_eq_right p.hT] using ht.1.2
    exact (hdiff t ⟨ht0.le, htT.le⟩).hasDerivAt
  exact
    { hx_ac := to_ac z.x hz.hx_diff hvx_int
      hv_ac := to_ac z.v hz.hv_diff hv_int
      hK_ac := to_ac z.K hz.hK_diff hK_int
      hE_ac := to_ac z.E hz.hE_diff hE_int
      hx_init := hz.hx_init
      hv_init := hz.hv_init
      hE_init := hz.hE_init
      hx_end := hz.hx_end
      hx_dyn := ae_restrict_of_forall_mem measurableSet_Icc hz.hx_dyn
      hv_bounds := hz.hv_bounds
      hv_accel := ae_restrict_of_forall_mem measurableSet_Icc hz.hv_accel
      hK_def := hz.hK_def
      hPDrv_bounds := ae_restrict_of_forall_mem measurableSet_Icc hz.hPDrv_bounds
      hPBrk_nonneg := ae_restrict_of_forall_mem measurableSet_Icc hz.hPBrk_nonneg
      hK_dyn := ae_restrict_of_forall_mem measurableSet_Icc hz.hK_dyn
      hE_dyn := ae_restrict_of_forall_mem measurableSet_Icc hz.hE_dyn
      hE_bounds := hz.hE_bounds }

/-- Every pointwise-differentiable feasible trajectory of `(10)` on a positive horizon `0 < p.T`
projects via `z.toRelaxed` to a pointwise-differentiable feasible trajectory of `(14)`. -/
theorem IsSmoothFeasible.toIsSmoothRelaxedFeasible {p : VehicleParams} {z : Trajectory}
    (hz : IsSmoothFeasible p z) (hT_pos : 0 < p.T) :
    IsSmoothRelaxedFeasible p z.toRelaxed := by
  have hv_nn : ∀ t ∈ Icc 0 p.T, 0 ≤ z.v t := fun t ht ↦
    (p.hvMin_nonneg t ht).trans (hz.hv_bounds t ht).1
  refine
    { hx_diff := hz.hx_diff
      hv_diff := hz.hv_diff
      hK_diff := hz.hK_diff
      hE_diff := hz.hE_diff
      hx_init := hz.hx_init
      hK_init := by
        simp only [Trajectory.toRelaxed_K]
        rw [hz.hK_def 0 (left_mem_Icc.mpr p.hT), hz.hv_init]
      hE_init := hz.hE_init
      hx_end := hz.hx_end
      hx_dyn := hz.hx_dyn
      hv_min := fun t ht ↦ (hz.hv_bounds t ht).1
      hK_max := fun t ht ↦ by
        simp only [Trajectory.toRelaxed_K]
        rw [hz.hK_def t ht]
        exact (p.kineticEnergyVel_le_iff (hv_nn t ht) (p.hvMax_nonneg t ht)).mpr
          (hz.hv_bounds t ht).2
      hK_accel := fun t ht ↦ by
        simp only [Trajectory.toRelaxed_K]
        have hd_rhs : HasDerivWithinAt (fun s ↦ (1 / 2) * p.m * (z.v s) ^ 2)
            (p.m * z.v t * deriv z.v t) (Icc 0 p.T) t := by
          have h := ((hz.hv_diff t ht).hasDerivAt.pow 2).const_mul ((1 / 2) * p.m)
          exact (h.congr_deriv (by ring)).hasDerivWithinAt
        have hd_lhs : HasDerivWithinAt z.K (p.m * z.v t * deriv z.v t) (Icc 0 p.T) t := by
          refine hd_rhs.congr (fun s hs ↦ ?_) ?_
          · rw [hz.hK_def s hs, p.kineticEnergyVel_def]
          · rw [hz.hK_def t ht, p.kineticEnergyVel_def]
        have hK_deriv : deriv z.K t = p.m * z.v t * deriv z.v t := by
          have h1 := (hz.hK_diff t ht).hasDerivAt.hasDerivWithinAt (s := Icc 0 p.T)
          have h := DFunLike.congr_fun ((uniqueDiffOn_Icc hT_pos t ht).eq h1 hd_lhs) (1 : ℝ)
          simpa using h
        have hKt : z.K t = (1 / 2) * p.m * (z.v t) ^ 2 := by
          rw [hz.hK_def t ht, p.kineticEnergyVel_def]
        have hsqrt : Real.sqrt (2 * p.m * z.K t) = p.m * z.v t := by
          rw [hKt, show 2 * p.m * ((1 / 2) * p.m * (z.v t) ^ 2) = (p.m * z.v t) ^ 2 by ring]
          exact Real.sqrt_sq (mul_nonneg p.hm.le (hv_nn t ht))
        rw [hK_deriv, hsqrt]
        exact mul_le_mul_of_nonneg_left (hz.hv_accel t ht) (mul_nonneg p.hm.le (hv_nn t ht))
      hK_rel := fun t ht ↦ (hz.hK_def t ht).ge
      hPDrv_bounds := hz.hPDrv_bounds
      hK_dyn := fun t ht ↦ by
        simp only [Trajectory.toRelaxed_K, Trajectory.toRelaxed_PDrv]
        rw [hz.hK_dyn t ht, hz.hK_def t ht, p.kineticEnergyVel_def,
          ← p.dragPowerVel_eq_dragPowerEnergy (hv_nn t ht), ← p.rrPowerVel_eq_rrPowerEnergy (z.v t)]
        linarith [hz.hPBrk_nonneg t ht]
      hE_dyn := fun t ht ↦ (hz.hE_dyn t ht).le
      hE_bounds := hz.hE_bounds
      hEdot_bounds := fun t ht ↦ by
        simp only [Trajectory.toRelaxed_E, hz.hE_dyn t ht, neg_neg]
        rw [← p.image_powerDomain]
        exact ⟨z.PDrv t, hz.hPDrv_bounds t ht, rfl⟩ }

/-- For a relaxed feasible trajectory, `z.K t ≥ 0` on `[0, T]`. -/
theorem IsRelaxedFeasible.K_nonneg {p : VehicleParams} {z : RelaxedTrajectory}
    (hz : IsRelaxedFeasible p z) {t : ℝ} (ht : t ∈ Icc 0 p.T) : 0 ≤ z.K t := by
  have h1 := hz.hK_rel t ht
  have h2 : 0 ≤ p.kineticEnergyVel (z.v t) := by
    rw [VehicleParams.kineticEnergyVel_def]
    exact mul_nonneg (mul_nonneg (by norm_num) p.hm.le) (sq_nonneg _)
  exact h2.trans h1

/-- For a relaxed feasible trajectory, `0 ≤ z.v t` on `[0, T]`. -/
theorem IsRelaxedFeasible.v_nonneg {p : VehicleParams} {z : RelaxedTrajectory}
    (hz : IsRelaxedFeasible p z) {t : ℝ} (ht : t ∈ Icc 0 p.T) : 0 ≤ z.v t :=
  (p.hvMin_nonneg t ht).trans (hz.hv_min t ht)

/-- For an unrelaxed feasible trajectory, `0 ≤ z.v t` on `[0, T]`. -/
theorem IsFeasible.v_nonneg {p : VehicleParams} {z : Trajectory}
    (hz : IsFeasible p z) {t : ℝ} (ht : t ∈ Icc 0 p.T) : 0 ≤ z.v t :=
  (p.hvMin_nonneg t ht).trans (hz.hv_bounds t ht).1

/-- For an unrelaxed feasible trajectory, `0 ≤ z.K t` on `[0, T]`. -/
theorem IsFeasible.K_nonneg {p : VehicleParams} {z : Trajectory}
    (hz : IsFeasible p z) {t : ℝ} (ht : t ∈ Icc 0 p.T) : 0 ≤ z.K t := by
  rw [hz.hK_def t ht, VehicleParams.kineticEnergyVel_def]
  exact mul_nonneg (mul_nonneg (by norm_num) p.hm.le) (sq_nonneg _)

/-- If `v` is absolutely continuous on `[0, T]`, then `t ↦ (1/2) * p.m * (v t)^2` is also
absolutely continuous on `[0, T]`. -/
theorem absolutelyContinuousOnInterval_kineticEnergyVel (p : VehicleParams) {v : ℝ → ℝ}
    (hv : AbsolutelyContinuousOnInterval v 0 p.T) :
    AbsolutelyContinuousOnInterval (fun t ↦ p.kineticEnergyVel (v t)) 0 p.T := by
  have hsq : AbsolutelyContinuousOnInterval (fun t ↦ v t * v t) 0 p.T := hv.mul hv
  simpa only [VehicleParams.kineticEnergyVel_def, sq] using hsq.const_mul ((1 / 2) * p.m)

end Papers.arxiv_2306_06419
