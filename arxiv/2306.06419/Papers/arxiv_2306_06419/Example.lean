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

public import PaperLib.Optimization.Multiobjective.Basic
public import Papers.arxiv_2306_06419.Tightness

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Quadratic Drivetrain Example, Pareto Trade-Off, and Idling Loss (`arXiv:2306.06419`, Section 4)

This module formalizes the mathematical structure of Section 4 of Nicholas Moehle, *"Optimal Racing
of an Energy-Limited Vehicle"* (`arXiv:2306.06419`):

1. **Quadratic engine characteristic**: For `f^{eng}(p) = α p^2 + β p + γ` (`α > 0`, `β ≥ 0`),
   continuity, strict monotonicity, and convexity on `[PMin, PMax]` with `0 ≤ PMin ≤ PMax`,
   plus exact algebraic identification of `VehicleParams.fEngInv` with the positive quadratic root
   `(-β + √(β^2 + 4 α (y - γ))) / (2 α)`.
2. **Table 1 vehicle parameters and joint intended-domain non-vacuity witness**: The SI-unit
   parameter family `table1VehicleParams` (`m = 1500 kg`, `EInit = EMax = 4000 kJ`, `EMin = 0`,
   `xInit = 0`, `vInit = 0`, `ρ = 1.22`, `C_D = 0.35`, `A = 2.3`, `C^{rr} = 5 N/(m/s)`,
   `xEnd = 5000 m`, `aMax ≡ 1 m/s^2`, quadratic drivetrain `α = 5e-6 W⁻¹`, `β = 1`, `γ = 5000 W`)
   together with an explicit non-degenerate intended-domain feasible trajectory witness reaching
   `xEnd = 5000 m` under `table1VehicleParams`.
3. **Energy-time Pareto trade-off equivalence**: Using `Multiobjective.IsEfficient` and
   `Multiobjective.IsWeaklyEfficient` on the bi-objective `(EInit - E_T, T)` pair over `T ≥ 0`,
   the achievable `(energyConsumed, T)` sets, Pareto-efficient curves, and weakly efficient curves
   of `(10)` and `(14)` coincide (`pareto_achievable_eq`, `pareto_efficient_iff_relaxed`), and a
   fixed-`T` energy minimizer yields a weakly Pareto-efficient solution of `(10)`
   (`fixed_horizon_opt_isWeaklyEfficient`), or Pareto-efficient when faster trajectories strictly
   consume more energy (`fixed_horizon_opt_isEfficient`).
4. **Finite-horizon idling-loss bound (`γ > 0`)**: Whenever `fEng p ≥ γ > 0` across `powerDomain`
   and internal energy stays in `[EMin, EMax]`, every feasible trajectory of `(10)` or `(14)`
   satisfies `EInit - z.E T ≥ γ * T` and `T ≤ (EInit - EMin) / γ`
   (`horizon_le_of_engine_lower_bound`, `quadEngine_horizon_le`).

## Main declarations

- `Papers.arxiv_2306_06419.quadEngine`: quadratic engine characteristic `α * p ^ 2 + β * p + γ`.
- `Papers.arxiv_2306_06419.quadEngineRootInv`: closed-form inverse formula for `quadEngine`.
- `Papers.arxiv_2306_06419.quadEngine_fEngInv_eq`: exact match with `VehicleParams.fEngInv`.
- `Papers.arxiv_2306_06419.table1VehicleParams`: SI-unit Table 1 parameterization.
- `Papers.arxiv_2306_06419.table1_nonvacuous_witness`: explicit intended-domain trajectory
  reaching `xEnd = 5000` under Table 1 constants.
- `Papers.arxiv_2306_06419.paretoFeasibleSet` / `paretoRelaxedFeasibleSet` /
  `paretoObj` / `paretoRelaxedObj`: Pareto feasible sets and bi-objective maps on
  `HorizonTrajectory` and `HorizonRelaxedTrajectory`.
- `Papers.arxiv_2306_06419.pareto_achievable_eq` / `table1_pareto_achievable_eq`: equality of
  achievable `(EInit - E_T, T)` sets.
- `Papers.arxiv_2306_06419.pareto_efficient_iff_relaxed` /
  `pareto_weaklyEfficient_iff_relaxed`: exact equivalence of Pareto efficiency and weak Pareto
  efficiency between `(10)` and `(14)`.
- `Papers.arxiv_2306_06419.fixed_horizon_opt_isWeaklyEfficient` /
  `fixed_horizon_opt_isWeaklyEfficient_of_nonincreasing` /
  `fixed_horizon_opt_isEfficient`: fixed-`T` optimal solutions map to (weakly) Pareto-efficient
  points of `(10)`.
- `Papers.arxiv_2306_06419.horizon_le_of_engine_lower_bound` /
  `Papers.arxiv_2306_06419.quadEngine_horizon_le` /
  `Papers.arxiv_2306_06419.table1_horizon_le`: idling-loss upper bound `T ≤ (EInit - EMin) / γ`
  (`T ≤ 800 s` for Table 1).

## Source correspondence

- `opt_racing.tex` (Section 4, Table `t-params`, Pareto curve and
  idling-loss discussion).

## Formalization Notes

None in this module (Table 1 prints `v^{init}` with unit `m` instead of `m/s` at numeric value
`0`, which does not affect any mathematical statement).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2306_06419

/-! ### 1. Quadratic drivetrain model (Section 4) -/

/-- Quadratic engine characteristic `f^{eng}(p) = α p^2 + β p + γ`. -/
def quadEngine (α β γ p : ℝ) : ℝ :=
  α * p ^ 2 + β * p + γ

theorem quadEngine_def (α β γ p : ℝ) :
    quadEngine α β γ p = α * p ^ 2 + β * p + γ := rfl

@[simp]
theorem quadEngine_apply (α β γ p : ℝ) :
    quadEngine α β γ p = α * p ^ 2 + β * p + γ := rfl

/-- Closed-form inverse `(-β + √(β^2 + 4 α (y - γ))) / (2 α)` for `quadEngine α β γ`. -/
noncomputable def quadEngineRootInv (α β γ y : ℝ) : ℝ :=
  (-β + Real.sqrt (β ^ 2 + 4 * α * (y - γ))) / (2 * α)

theorem quadEngineRootInv_def (α β γ y : ℝ) :
    quadEngineRootInv α β γ y = (-β + Real.sqrt (β ^ 2 + 4 * α * (y - γ))) / (2 * α) := rfl

/-- `quadEngine α β γ` is continuous on any set `s`. -/
theorem continuousOn_quadEngine (α β γ : ℝ) (s : Set ℝ) :
    ContinuousOn (quadEngine α β γ) s := by
  exact (((continuousOn_pow 2).const_smul α).add (continuousOn_id.const_smul β)).add
    continuousOn_const

/-- When `α > 0`, `β ≥ 0`, and `0 ≤ a`, `quadEngine α β γ` is strictly increasing on `Ici a`. -/
theorem strictMonoOn_quadEngine {α β γ a : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (ha : 0 ≤ a) :
    StrictMonoOn (quadEngine α β γ) (Ici a) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have hp₁_nn : 0 ≤ p₁ := ha.trans hp₁
  have hp₂_nn : 0 ≤ p₂ := ha.trans hp₂
  dsimp [quadEngine]
  have hsq : p₁ ^ 2 < p₂ ^ 2 := by nlinarith
  nlinarith

/-- When `α ≥ 0`, `quadEngine α β γ` is convex on any convex set `s`. -/
theorem convexOn_quadEngine {α : ℝ} (hα : 0 ≤ α) (β γ : ℝ)
    {s : Set ℝ} (hs : Convex ℝ s) :
    ConvexOn ℝ s (quadEngine α β γ) := by
  have h1 : ConvexOn ℝ s (fun p : ℝ ↦ α * p ^ 2) :=
    ((Even.convexOn_pow (by decide)).subset (subset_univ s) hs).smul hα
  have h2 : ConvexOn ℝ s (fun p : ℝ ↦ β * p + γ) := by
    refine ⟨hs, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith [show a * γ + b * γ = γ by linear_combination γ * hab]
  refine (h1.add h2).congr fun p _ ↦ ?_
  simp only [Pi.add_apply, quadEngine]
  ring

/-- Right-inverse identity for `quadEngineRootInv`: for `α > 0` and nonnegative discriminant
`0 ≤ β^2 + 4 α (y - γ)`, `quadEngine α β γ (quadEngineRootInv α β γ y) = y`. -/
theorem quadEngine_quadEngineRootInv {α β γ y : ℝ} (hα : 0 < α)
    (hdisc : 0 ≤ β ^ 2 + 4 * α * (y - γ)) :
    quadEngine α β γ (quadEngineRootInv α β γ y) = y := by
  dsimp [quadEngine, quadEngineRootInv]
  have hsq : Real.sqrt (β ^ 2 + 4 * α * (y - γ)) ^ 2 = β ^ 2 + 4 * α * (y - γ) :=
    Real.sq_sqrt hdisc
  field_simp [hα.ne']
  rw [mul_comm α 4]
  linear_combination hsq

/-- Exact agreement between `VehicleParams.fEngInv` and `quadEngineRootInv` when `p.fEng` is
`quadEngine α β γ` (`α > 0`, `β ≥ 0`, `0 ≤ p.PMin`). -/
theorem quadEngine_fEngInv_eq (p : VehicleParams) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hP_nn : 0 ≤ p.PMin) (hf : p.fEng = quadEngine α β γ)
    {y : ℝ} (hy : y ∈ p.engineRange) :
    p.fEngInv y = quadEngineRootInv α β γ y := by
  have hy' := hy
  rw [p.mem_engineRange_iff, hf] at hy'
  have hy_ge : γ ≤ y := by
    have h1 := hy'.1
    dsimp [quadEngine] at h1
    nlinarith [sq_nonneg p.PMin]
  have hdisc : 0 ≤ β ^ 2 + 4 * α * (y - γ) := by nlinarith [sq_nonneg β]
  have hroot_nn : 0 ≤ quadEngineRootInv α β γ y := by
    dsimp [quadEngineRootInv]
    refine div_nonneg ?_ (by positivity)
    have hle : β ^ 2 ≤ β ^ 2 + 4 * α * (y - γ) := by nlinarith
    have hsq := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq hβ] at hsq
    linarith
  have hp_ge_min : p.PMin ≤ quadEngineRootInv α β γ y := by
    by_contra! hlt
    have hst := strictMonoOn_quadEngine (γ := γ) hα hβ (le_refl (0 : ℝ)) hroot_nn hP_nn hlt
    rw [quadEngine_quadEngineRootInv hα hdisc] at hst
    exact not_lt_of_ge hy'.1 hst
  have hp_le_max : quadEngineRootInv α β γ y ≤ p.PMax := by
    by_contra! hgt
    have hmax_nn : 0 ≤ p.PMax := hP_nn.trans p.hP_le
    have hst := strictMonoOn_quadEngine (γ := γ) hα hβ (le_refl (0 : ℝ)) hmax_nn hroot_nn hgt
    rw [quadEngine_quadEngineRootInv hα hdisc] at hst
    exact not_lt_of_ge hy'.2 hst
  have hP_dom : quadEngineRootInv α β γ y ∈ p.powerDomain := ⟨hp_ge_min, hp_le_max⟩
  have heq_f : p.fEng (p.fEngInv y) = p.fEng (quadEngineRootInv α β γ y) := by
    rw [p.fEng_fEngInv hy, hf, quadEngine_quadEngineRootInv hα hdisc]
  exact p.hfEng_strictMono.injOn (p.fEngInv_mem_powerDomain hy) hP_dom heq_f

/-! ### 2. Table 1 SI-unit parameters and joint intended-domain non-vacuity witness -/

/-- SI-unit Table 1 parameterization from Section 4 (`m = 1500 kg`, `EInit = EMax = 4e6 J`,
`EMin = 0 J`, `xInit = 0 m`, `vInit = 0 m/s`, `ρ = 1.22 kg/m^3`, `C_D = 0.35`, `A = 2.3 m^2`,
`C^{rr} = 5 N/(m/s)`, `xEnd = 5000 m`, `aMax ≡ 1 m/s^2`, quadratic engine with
`α = 5e-6 W⁻¹`, `β = 1`, `γ = 5000 W`), parameterized by horizon `T ≥ 0`, speed bounds
`vMin, vMax`, and drive-power upper bound `PMax ≥ 0`. -/
noncomputable def table1VehicleParams (T : ℝ) (hT : 0 ≤ T) (PMax : ℝ) (hP : 0 ≤ PMax)
    (vMin vMax : ℝ → ℝ) (hvMin : ∀ t ∈ Icc 0 T, 0 ≤ vMin t)
    (hvMax : ∀ t ∈ Icc 0 T, 0 ≤ vMax t) : VehicleParams :=
  { T := T
    xInit := 0
    vInit := 0
    EInit := 4000000
    xEnd := 5000
    m := 1500
    rho := 61 / 50
    A := 23 / 10
    CD := 7 / 20
    Crr := 5
    EMin := 0
    EMax := 4000000
    PMin := 0
    PMax := PMax
    vMin := vMin
    vMax := vMax
    aMax := fun _ ↦ 1
    fEng := quadEngine (1 / 200000) 1 5000
    hT := hT
    hm := by norm_num
    hrho := by norm_num
    hA := by norm_num
    hCD := by norm_num
    hCrr := by norm_num
    hvMin_nonneg := hvMin
    hvMax_nonneg := hvMax
    hvInit_nonneg := le_rfl
    hP_le := hP
    hfEng_cont := continuousOn_quadEngine _ _ _ _
    hfEng_strictMono := (strictMonoOn_quadEngine (by norm_num) zero_le_one le_rfl).mono
      fun _ hx ↦ hx.1
    hfEng_convex := convexOn_quadEngine (by norm_num) 1 5000 (convex_Icc _ _)
    haMax_int := intervalIntegrable_const }

/-- Joint intended-domain non-vacuity witness for Table 1: over `T = 400 s` with `PMax = 15000 W`,
`vMin ≡ 0`, `vMax ≡ 30 m/s` (`108 km/h`), the constant-acceleration trajectory `v(t) = t / 16`
reaches `x(400) = 5000 m` with `0 ≤ PDrv(t) ≤ 15000 W` and nonnegative remaining battery energy
`E(t) ≥ 0` everywhere on `[0, 400]`, satisfying both `IsFeasible` and `IsRelaxedFeasible`. -/
theorem table1_nonvacuous_witness :
    let p := table1VehicleParams 400 (by norm_num) 15000 (by norm_num)
      (fun _ ↦ 0) (fun _ ↦ 30) (fun _ _ ↦ le_rfl) (fun _ _ ↦ by norm_num)
    ∃ z : Trajectory, IsFeasible p z ∧ IsRelaxedFeasible p z.toRelaxed ∧
      p.xEnd ≤ z.x p.T ∧ p.EMin ≤ z.E p.T := by
  let p := table1VehicleParams 400 (by norm_num) 15000 (by norm_num)
    (fun _ ↦ 0) (fun _ ↦ 30) (fun _ _ ↦ le_rfl) (fun _ _ ↦ by norm_num)
  let xFn : ℝ → ℝ := fun t ↦ (1 / 32 : ℝ) * t ^ 2
  let vFn : ℝ → ℝ := fun t ↦ (1 / 16 : ℝ) * t
  let KFn : ℝ → ℝ := fun t ↦ (1 / 2) * p.m * (vFn t) ^ 2
  let PDrvFn : ℝ → ℝ := fun t ↦ (1 / 16) * p.m * vFn t + p.dragPowerVel (vFn t) +
    p.rrPowerVel (vFn t)
  let EFn : ℝ → ℝ := fun t ↦ p.EInit - ∫ s in (0 : ℝ)..t, p.fEng (PDrvFn s)
  let z : Trajectory :=
    { x := xFn
      v := vFn
      K := KFn
      PDrv := PDrvFn
      PBrk := fun _ ↦ 0
      E := EFn }
  have hp_cont : Continuous PDrvFn := by
    simp only [PDrvFn, VehicleParams.dragPowerVel_def, VehicleParams.rrPowerVel_def]
    fun_prop
  have hf_cont : Continuous (fun s ↦ p.fEng (PDrvFn s)) := by
    dsimp [p, table1VehicleParams, quadEngine]
    fun_prop
  have hE_hasDeriv : ∀ t : ℝ, HasDerivAt EFn (-p.fEng (PDrvFn t)) t := by
    intro t
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hf_cont.intervalIntegrable 0 t) (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hf_cont.continuousAt
    exact hftc.const_sub p.EInit
  have hE_ac : AbsolutelyContinuousOnInterval EFn 0 p.T := by
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ p.EInit) 0 p.T :=
      (LipschitzWith.const p.EInit).lipschitzOnWith.absolutelyContinuousOnInterval
    have hint : IntervalIntegrable (fun s ↦ p.fEng (PDrvFn s)) volume 0 p.T :=
      hf_cont.intervalIntegrable 0 p.T
    exact hconst.sub (hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hP_bounds_pt : ∀ s ∈ Icc 0 p.T, 0 ≤ PDrvFn s ∧ PDrvFn s ≤ 15000 := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hsT : s ≤ 400 := by simpa [p, table1VehicleParams] using hs.2
    have hv_le : vFn s ≤ 25 := by dsimp [vFn]; linarith
    have hv_nn : 0 ≤ vFn s := by dsimp [vFn]; linarith
    have hP_val : PDrvFn s = (1 / 16 : ℝ) * 1500 * vFn s +
        ((1 / 2 : ℝ) * (61 / 50) * (23 / 10) * (7 / 20)) * (vFn s) ^ 3 +
        5 * (vFn s) ^ 2 := by
      simp only [PDrvFn, VehicleParams.dragPowerVel_def, VehicleParams.rrPowerVel_def]
      dsimp [p, table1VehicleParams]
    rw [hP_val]
    refine ⟨by positivity, ?_⟩
    have hv2 : vFn s ^ 2 ≤ 25 ^ 2 := by nlinarith
    have hv3 : vFn s ^ 3 ≤ 25 ^ 3 := by nlinarith
    nlinarith
  have hIntP_le : ∫ s in (0 : ℝ)..p.T, PDrvFn s ≤ 1652683 := by
    have hT_eq : p.T = 400 := rfl
    have hP_eq : PDrvFn = fun s : ℝ ↦
        (1500 / 256 : ℝ) * s + (9821 / 81920000 : ℝ) * s ^ 3 + (5 / 256 : ℝ) * s ^ 2 := by
      ext s
      simp only [PDrvFn, VehicleParams.dragPowerVel_def, VehicleParams.rrPowerVel_def]
      dsimp [p, table1VehicleParams, vFn]
      ring
    rw [hT_eq, hP_eq]
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ (1500 / 256 : ℝ) * s) volume 0 400 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 400
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ (9821 / 81920000 : ℝ) * s ^ 3) volume 0 400 :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 400
    have hi3 : IntervalIntegrable (fun s : ℝ ↦ (5 / 256 : ℝ) * s ^ 2) volume 0 400 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 400
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow]
    norm_num
  have hE_bounds : ∀ t ∈ Icc 0 p.T, p.EMin ≤ EFn t ∧ EFn t ≤ p.EMax := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have htT : t ≤ p.T := ht.2
    have hquad_pos : ∀ s ∈ Icc 0 p.T, 0 ≤ p.fEng (PDrvFn s) := fun s hs ↦ by
      have hp_nn := (hP_bounds_pt s hs).1
      dsimp [p, table1VehicleParams, quadEngine]
      positivity
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, p.fEng (PDrvFn s) := by
      refine intervalIntegral.integral_nonneg ht0 fun s hs ↦ hquad_pos s ⟨hs.1, hs.2.trans htT⟩
    have hint_mono : ∫ s in (0 : ℝ)..t, p.fEng (PDrvFn s) ≤
        ∫ s in (0 : ℝ)..p.T, p.fEng (PDrvFn s) := by
      refine intervalIntegral.integral_mono_interval le_rfl ht0 htT ?_
        (hf_cont.intervalIntegrable 0 p.T)
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
      exact hquad_pos s ⟨hs.1.le, hs.2⟩
    have hpt_bound : ∀ s ∈ Icc 0 p.T,
        p.fEng (PDrvFn s) ≤ (1 + 15000 / 200000 : ℝ) * PDrvFn s + 5000 := by
      intro s hs
      obtain ⟨h0, h15⟩ := hP_bounds_pt s hs
      dsimp [p, table1VehicleParams, quadEngine]
      nlinarith
    have hint_f_le : ∫ s in (0 : ℝ)..p.T, p.fEng (PDrvFn s) ≤
        ∫ s in (0 : ℝ)..p.T, ((1 + 15000 / 200000 : ℝ) * PDrvFn s + 5000) := by
      refine intervalIntegral.integral_mono_on p.hT (hf_cont.intervalIntegrable 0 p.T)
        ((hp_cont.const_mul _ |>.add continuous_const).intervalIntegrable 0 p.T) hpt_bound
    have hiP : IntervalIntegrable PDrvFn volume 0 p.T := hp_cont.intervalIntegrable 0 p.T
    have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ (5000 : ℝ)) volume 0 p.T :=
      intervalIntegrable_const
    have hcalc : ∫ s in (0 : ℝ)..p.T, ((1 + 15000 / 200000 : ℝ) * PDrvFn s + 5000) =
        (1 + 15000 / 200000 : ℝ) * (∫ s in (0 : ℝ)..p.T, PDrvFn s) + 5000 * p.T := by
      rw [intervalIntegral.integral_add (hiP.const_mul _) hconst_int,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    have hT_val : p.T = 400 := rfl
    have hE_upper : ∫ s in (0 : ℝ)..p.T, p.fEng (PDrvFn s) ≤ 4000000 := by
      have hIntP_le' : ∫ s in (0 : ℝ)..400, PDrvFn s ≤ 1652683 := by
        simpa [hT_val] using hIntP_le
      have hcalc' : ∫ s in (0 : ℝ)..400, ((1 + 15000 / 200000 : ℝ) * PDrvFn s + 5000) =
          (1 + 15000 / 200000 : ℝ) * (∫ s in (0 : ℝ)..400, PDrvFn s) + 5000 * 400 := by
        simpa [hT_val] using hcalc
      have hint_f_le' : ∫ s in (0 : ℝ)..400, p.fEng (PDrvFn s) ≤
          ∫ s in (0 : ℝ)..400, ((1 + 15000 / 200000 : ℝ) * PDrvFn s + 5000) := by
        simpa [hT_val] using hint_f_le
      rw [hT_val]
      linarith [hint_f_le', hcalc', hIntP_le']
    dsimp [EFn, p, table1VehicleParams] at hint_nn hint_mono hE_upper ⊢
    exact ⟨by linarith, by linarith⟩
  have hz : IsFeasible p z :=
    { hx_ac := (contDiff_const (c := (1 / 32 : ℝ)) |>.mul
        (contDiff_id.pow 2)).contDiffOn.absolutelyContinuousOnInterval
      hv_ac := (contDiff_const (c := (1 / 16 : ℝ)) |>.mul
        contDiff_id).contDiffOn.absolutelyContinuousOnInterval
      hK_ac := (contDiff_const (c := (1 / 2 : ℝ) * p.m) |>.mul
        ((contDiff_const (c := (1 / 16 : ℝ)) |>.mul
          contDiff_id).pow 2)).contDiffOn.absolutelyContinuousOnInterval
      hE_ac := hE_ac
      hx_init := by norm_num [z, xFn, p, table1VehicleParams]
      hv_init := by norm_num [z, vFn, p, table1VehicleParams]
      hE_init := by simp [z, EFn]
      hx_end := by norm_num [z, xFn, p, table1VehicleParams]
      hx_dyn := Eventually.of_forall fun t ↦ by
        have hd : HasDerivAt xFn (vFn t) t := by
          have h := (hasDerivAt_pow 2 t).const_mul (1 / 32 : ℝ)
          exact h.congr_deriv (by dsimp [vFn]; ring)
        exact hd.deriv
      hv_bounds := fun t ht ↦ by
        have htT : t ≤ 400 := by simpa [p, table1VehicleParams] using ht.2
        dsimp [z, vFn, p, table1VehicleParams]
        exact ⟨by linarith [ht.1], by linarith⟩
      hv_accel := Eventually.of_forall fun t ↦ by
        have hd : HasDerivAt vFn (1 / 16 : ℝ) t := by
          have h := (hasDerivAt_id t).const_mul (1 / 16 : ℝ)
          simpa [vFn] using h
        rw [hd.deriv]
        dsimp [p, table1VehicleParams]
        norm_num
      hK_def := fun t _ ↦ by
        rw [p.kineticEnergyVel_def]
      hPDrv_bounds := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact hP_bounds_pt t ht
      hPBrk_nonneg := Eventually.of_forall fun _ ↦ le_rfl
      hK_dyn := Eventually.of_forall fun t ↦ by
        have hd : HasDerivAt KFn (p.m * vFn t * (1 / 16 : ℝ)) t := by
          have hv_d : HasDerivAt vFn (1 / 16 : ℝ) t := by
            have h := (hasDerivAt_id t).const_mul (1 / 16 : ℝ)
            simpa [vFn] using h
          have hsq : HasDerivAt (fun s ↦ (vFn s) ^ 2) (2 * vFn t * (1 / 16 : ℝ)) t := by
            have h := (hasDerivAt_pow 2 (vFn t)).comp t hv_d
            exact h.congr_deriv (by ring)
          exact (hsq.const_mul ((1 / 2 : ℝ) * p.m)).congr_deriv (by ring)
        rw [hd.deriv]
        dsimp [z, PDrvFn]
        ring
      hE_dyn := Eventually.of_forall fun t ↦ (hE_hasDeriv t).deriv
      hE_bounds := hE_bounds }
  exact ⟨z, hz, hz.toRelaxedFeasible, hz.hx_end, (hz.hE_bounds p.T (right_mem_Icc.mpr p.hT)).1⟩

/-! ### 3. Energy-time Pareto curve equivalence between `(10)` and `(14)` (Section 4) -/

/-- Given a horizon-parameterized vehicle specification `P : ∀ T ≥ 0, VehicleParams`, the
feasible set of `(T, z)` for `(10)` consists of horizon trajectories `w` with `(P w.T w.hT).T = w.T`
and `IsFeasible (P w.T w.hT) w.traj`. -/
def paretoFeasibleSet (P : (T : ℝ) → 0 ≤ T → VehicleParams) : Set HorizonTrajectory :=
  { w | (P w.T w.hT).T = w.T ∧ IsFeasible (P w.T w.hT) w.traj }

/-- Relaxed feasible set of `(T, z)` for `(14)`. -/
def paretoRelaxedFeasibleSet (P : (T : ℝ) → 0 ≤ T → VehicleParams) :
    Set HorizonRelaxedTrajectory :=
  { w | (P w.T w.hT).T = w.T ∧ IsRelaxedFeasible (P w.T w.hT) w.traj }

/-- Bi-objective vector `(energyConsumed, travelTime) = (EInit - z.E T, T)` for `(10)`. -/
noncomputable def paretoObj (P : (T : ℝ) → 0 ≤ T → VehicleParams) (w : HorizonTrajectory) :
    Fin 2 → ℝ :=
  ![(P w.T w.hT).EInit - w.traj.E w.T, w.T]

/-- Bi-objective vector `(energyConsumed, travelTime) = (EInit - z.E T, T)` for `(14)`. -/
noncomputable def paretoRelaxedObj (P : (T : ℝ) → 0 ≤ T → VehicleParams)
    (w : HorizonRelaxedTrajectory) : Fin 2 → ℝ :=
  ![(P w.T w.hT).EInit - w.traj.E w.T, w.T]

theorem paretoFeasibleSet_iff (P : (T : ℝ) → 0 ≤ T → VehicleParams) (w : HorizonTrajectory) :
    w ∈ paretoFeasibleSet P ↔
      (P w.T w.hT).T = w.T ∧ IsFeasible (P w.T w.hT) w.traj := Iff.rfl

theorem paretoRelaxedFeasibleSet_iff (P : (T : ℝ) → 0 ≤ T → VehicleParams)
    (w : HorizonRelaxedTrajectory) :
    w ∈ paretoRelaxedFeasibleSet P ↔
      (P w.T w.hT).T = w.T ∧ IsRelaxedFeasible (P w.T w.hT) w.traj := Iff.rfl

@[simp]
theorem paretoObj_of_nonneg (P : (T : ℝ) → 0 ≤ T → VehicleParams) {T : ℝ} (hT : 0 ≤ T)
    (z : Trajectory) :
    paretoObj P ⟨T, hT, z⟩ = ![(P T hT).EInit - z.E T, T] := rfl

@[simp]
theorem paretoRelaxedObj_of_nonneg (P : (T : ℝ) → 0 ≤ T → VehicleParams) {T : ℝ} (hT : 0 ≤ T)
    (z : RelaxedTrajectory) :
    paretoRelaxedObj P ⟨T, hT, z⟩ = ![(P T hT).EInit - z.E T, T] := rfl

/-- Exact equality of achievable `(energyConsumed, travelTime)` regions between `(10)` and `(14)`
(Section 4, shaded region in Figure `f-pareto`) whenever `0 ≤ (P T hT).aMax t` a.e. on `[0, T]`. -/
theorem pareto_achievable_eq (P : (T : ℝ) → 0 ≤ T → VehicleParams)
    (ha : ∀ (T : ℝ) (hT : 0 ≤ T), ∀ᵐ t ∂volume.restrict (Icc 0 (P T hT).T),
      0 ≤ (P T hT).aMax t) :
    paretoObj P '' paretoFeasibleSet P =
      paretoRelaxedObj P '' paretoRelaxedFeasibleSet P := by
  ext y
  constructor
  · rintro ⟨w, ⟨hTeq, hz⟩, rfl⟩
    refine ⟨w.toRelaxed, ⟨hTeq, hz.toRelaxedFeasible⟩, rfl⟩
  · rintro ⟨wR, ⟨hTeq, hzR⟩, rfl⟩
    refine ⟨⟨wR.T, wR.hT, recoverTrajectory (P wR.T wR.hT) wR.traj⟩,
      ⟨hTeq, recoverTrajectory_isFeasible hzR (ha wR.T wR.hT)⟩, rfl⟩

/-- Exact Pareto efficiency equivalence between `(10)` and `(14)` for the `(energyConsumed, T)`
trade-off under `aMax ≥ 0`: `(T, recoverTrajectory (P T hT) zR)` is Pareto-efficient for `(10)`
if and only if `(T, zR)` is Pareto-efficient for `(14)`. -/
theorem pareto_efficient_iff_relaxed (P : (T : ℝ) → 0 ≤ T → VehicleParams)
    (ha : ∀ (T : ℝ) (hT : 0 ≤ T), ∀ᵐ t ∂volume.restrict (Icc 0 (P T hT).T),
      0 ≤ (P T hT).aMax t)
    {T : ℝ} (hT : 0 ≤ T) (hTeq : (P T hT).T = T) {zR : RelaxedTrajectory}
    (hzR : IsRelaxedFeasible (P T hT) zR) :
    Multiobjective.IsEfficient (paretoFeasibleSet P) (paretoObj P)
        ⟨T, hT, recoverTrajectory (P T hT) zR⟩ ↔
      Multiobjective.IsEfficient (paretoRelaxedFeasibleSet P) (paretoRelaxedObj P)
        ⟨T, hT, zR⟩ := by
  have hz_tilde : (⟨T, hT, recoverTrajectory (P T hT) zR⟩ : HorizonTrajectory) ∈
      paretoFeasibleSet P :=
    ⟨hTeq, recoverTrajectory_isFeasible hzR (ha T hT)⟩
  have hzR_mem : (⟨T, hT, zR⟩ : HorizonRelaxedTrajectory) ∈ paretoRelaxedFeasibleSet P :=
    ⟨hTeq, hzR⟩
  have himg := pareto_achievable_eq P ha
  have hobj_eq : paretoObj P ⟨T, hT, recoverTrajectory (P T hT) zR⟩ =
      paretoRelaxedObj P ⟨T, hT, zR⟩ := rfl
  change Multiobjective.IsEfficient (paretoFeasibleSet P) (id ∘ paretoObj P) _ ↔
    Multiobjective.IsEfficient (paretoRelaxedFeasibleSet P) (id ∘ paretoRelaxedObj P) _
  rw [← Multiobjective.isEfficient_image_iff hz_tilde,
    ← Multiobjective.isEfficient_image_iff hzR_mem, himg, hobj_eq]

/-- Exact weak Pareto efficiency equivalence between `(10)` and `(14)` for `(energyConsumed, T)`
under `aMax ≥ 0`. -/
theorem pareto_weaklyEfficient_iff_relaxed (P : (T : ℝ) → 0 ≤ T → VehicleParams)
    (ha : ∀ (T : ℝ) (hT : 0 ≤ T), ∀ᵐ t ∂volume.restrict (Icc 0 (P T hT).T),
      0 ≤ (P T hT).aMax t)
    {T : ℝ} (hT : 0 ≤ T) (hTeq : (P T hT).T = T) {zR : RelaxedTrajectory}
    (hzR : IsRelaxedFeasible (P T hT) zR) :
    Multiobjective.IsWeaklyEfficient (paretoFeasibleSet P) (paretoObj P)
        ⟨T, hT, recoverTrajectory (P T hT) zR⟩ ↔
      Multiobjective.IsWeaklyEfficient (paretoRelaxedFeasibleSet P) (paretoRelaxedObj P)
        ⟨T, hT, zR⟩ := by
  have hz_tilde : (⟨T, hT, recoverTrajectory (P T hT) zR⟩ : HorizonTrajectory) ∈
      paretoFeasibleSet P :=
    ⟨hTeq, recoverTrajectory_isFeasible hzR (ha T hT)⟩
  have hzR_mem : (⟨T, hT, zR⟩ : HorizonRelaxedTrajectory) ∈ paretoRelaxedFeasibleSet P :=
    ⟨hTeq, hzR⟩
  have himg := pareto_achievable_eq P ha
  have hobj_eq : paretoObj P ⟨T, hT, recoverTrajectory (P T hT) zR⟩ =
      paretoRelaxedObj P ⟨T, hT, zR⟩ := rfl
  change Multiobjective.IsWeaklyEfficient (paretoFeasibleSet P) (id ∘ paretoObj P) _ ↔
    Multiobjective.IsWeaklyEfficient (paretoRelaxedFeasibleSet P) (id ∘ paretoRelaxedObj P) _
  rw [← Multiobjective.isWeaklyEfficient_image_iff hz_tilde,
    ← Multiobjective.isWeaklyEfficient_image_iff hzR_mem, himg, hobj_eq]

/-- Fixed-horizon weak Pareto efficiency (Section 4): whenever `zStar` is feasible at horizon `T`
for `(14)` and no strictly shorter horizon `w.T < T` achieves strictly smaller consumed energy,
`recoverTrajectory (P T hT) zStar` is weakly Pareto-efficient for `(10)` with respect to the
bi-objective `(EInit - E_T, T)`. -/
theorem fixed_horizon_opt_isWeaklyEfficient (P : (T : ℝ) → 0 ≤ T → VehicleParams)
    (ha : ∀ (T : ℝ) (hT : 0 ≤ T), ∀ᵐ t ∂volume.restrict (Icc 0 (P T hT).T),
      0 ≤ (P T hT).aMax t)
    {T : ℝ} (hT : 0 ≤ T) (hTeq : (P T hT).T = T) {zStar : RelaxedTrajectory}
    (hzStar : IsRelaxedFeasible (P T hT) zStar)
    (hno_faster : ∀ w ∈ paretoRelaxedFeasibleSet P, w.T < T →
      paretoRelaxedObj P ⟨T, hT, zStar⟩ 0 ≤ paretoRelaxedObj P w 0) :
    Multiobjective.IsWeaklyEfficient (paretoFeasibleSet P) (paretoObj P)
      ⟨T, hT, recoverTrajectory (P T hT) zStar⟩ := by
  rw [pareto_weaklyEfficient_iff_relaxed P ha hT hTeq hzStar]
  refine ⟨⟨hTeq, hzStar⟩, fun w hw hdom ↦ ?_⟩
  rw [Multiobjective.stronglyDominates_fin_two] at hdom
  exact not_lt_of_ge (hno_faster w hw hdom.2) hdom.1

/-- Fixed-horizon weak Pareto efficiency under non-increasing optimal consumed energy across
shorter horizons (Section 4): if `zStar` minimizes consumed energy at horizon `T` for `(14)` and
every shorter-horizon relaxed feasible trajectory `w` (`w.T < T`) is matched or beaten in consumed
energy by some horizon-`T` relaxed feasible trajectory `zR`, then
`recoverTrajectory (P T hT) zStar` is weakly Pareto-efficient for `(10)`. -/
theorem fixed_horizon_opt_isWeaklyEfficient_of_nonincreasing
    (P : (T : ℝ) → 0 ≤ T → VehicleParams)
    (ha : ∀ (T : ℝ) (hT : 0 ≤ T), ∀ᵐ t ∂volume.restrict (Icc 0 (P T hT).T),
      0 ≤ (P T hT).aMax t)
    {T : ℝ} (hT : 0 ≤ T) (hTeq : (P T hT).T = T) {zStar : RelaxedTrajectory}
    (hzStar : IsRelaxedFeasible (P T hT) zStar)
    (hopt : ∀ zR : RelaxedTrajectory, IsRelaxedFeasible (P T hT) zR →
      zR.E T ≤ zStar.E T)
    (hmono : ∀ w ∈ paretoRelaxedFeasibleSet P, w.T < T →
      ∃ zR : RelaxedTrajectory, IsRelaxedFeasible (P T hT) zR ∧
        (P T hT).EInit - zR.E T ≤ (P w.T w.hT).EInit - w.traj.E w.T) :
    Multiobjective.IsWeaklyEfficient (paretoFeasibleSet P) (paretoObj P)
      ⟨T, hT, recoverTrajectory (P T hT) zStar⟩ := by
  refine fixed_horizon_opt_isWeaklyEfficient P ha hT hTeq hzStar fun w hw hwT ↦ ?_
  obtain ⟨zR, hzR, hE_mono⟩ := hmono w hw hwT
  have hzR_le : zR.E T ≤ zStar.E T := hopt zR hzR
  simp only [paretoRelaxedObj, Matrix.cons_val_zero]
  linarith

/-- Fixed-horizon Pareto efficiency (Section 4): if `zStar` maximizes terminal energy `E T` (i.e.,
minimizes consumed energy `EInit - E_T`) at fixed horizon `T` for `(14)` and every shorter-horizon
feasible trajectory `w` (`w.T < T`) strictly increases consumed energy, then
`recoverTrajectory (P T hT) zStar` is strictly Pareto-efficient for `(10)` on `(EInit - E_T, T)`. -/
theorem fixed_horizon_opt_isEfficient (P : (T : ℝ) → 0 ≤ T → VehicleParams)
    (ha : ∀ (T : ℝ) (hT : 0 ≤ T), ∀ᵐ t ∂volume.restrict (Icc 0 (P T hT).T),
      0 ≤ (P T hT).aMax t)
    {T : ℝ} (hT : 0 ≤ T) (hTeq : (P T hT).T = T) {zStar : RelaxedTrajectory}
    (hzStar : IsRelaxedFeasible (P T hT) zStar)
    (hopt : ∀ zR : RelaxedTrajectory, IsRelaxedFeasible (P T hT) zR →
      zR.E T ≤ zStar.E T)
    (hstrict_faster : ∀ w ∈ paretoRelaxedFeasibleSet P, w.T < T →
      paretoRelaxedObj P ⟨T, hT, zStar⟩ 0 < paretoRelaxedObj P w 0) :
    Multiobjective.IsEfficient (paretoFeasibleSet P) (paretoObj P)
      ⟨T, hT, recoverTrajectory (P T hT) zStar⟩ := by
  rw [pareto_efficient_iff_relaxed P ha hT hTeq hzStar]
  rw [Multiobjective.isEfficient_iff_forall_lt]
  refine ⟨⟨hTeq, hzStar⟩, fun w hw hle i hlt ↦ ?_⟩
  have hw0 : paretoRelaxedObj P w 0 ≤ paretoRelaxedObj P ⟨T, hT, zStar⟩ 0 := hle 0
  have hwT_le : w.T ≤ T := hle 1
  rcases hwT_le.eq_or_lt with hTeq_w | hTlt_w
  · obtain ⟨_, hw_feas⟩ := hw
    rcases w with ⟨wT, hw_nonneg, wtraj⟩
    dsimp only at hTeq_w hw_feas hw0 hlt
    subst hTeq_w
    have hE_le : wtraj.E wT ≤ zStar.E wT := hopt wtraj hw_feas
    have hsame_E : paretoRelaxedObj P ⟨wT, hw_nonneg, zStar⟩ 0 ≤
        paretoRelaxedObj P ⟨wT, hw_nonneg, wtraj⟩ 0 := by
      simp only [paretoRelaxedObj_of_nonneg, Matrix.cons_val_zero]
      linarith
    fin_cases i
    · exact not_lt_of_ge hsame_E hlt
    · exact lt_irrefl wT hlt
  · exact not_lt_of_ge hw0 (hstrict_faster w hw hTlt_w)

/-- Achievable `(energyConsumed, travelTime)` Pareto region equivalence specialized to the
Section 4 Table 1 vehicle parameterization (`aMax ≡ 1 ≥ 0`). -/
theorem table1_pareto_achievable_eq {PMax : ℝ} (hP : 0 ≤ PMax) {vMin vMax : ℝ → ℝ → ℝ}
    (hvMin : ∀ T, 0 ≤ T → ∀ t ∈ Icc 0 T, 0 ≤ vMin T t)
    (hvMax : ∀ T, 0 ≤ T → ∀ t ∈ Icc 0 T, 0 ≤ vMax T t) :
    let P := fun T hT ↦
      table1VehicleParams T hT PMax hP (vMin T) (vMax T) (hvMin T hT) (hvMax T hT)
    paretoObj P '' paretoFeasibleSet P =
      paretoRelaxedObj P '' paretoRelaxedFeasibleSet P := by
  intro P
  refine pareto_achievable_eq P fun T hT ↦ Eventually.of_forall fun _ ↦ ?_
  dsimp [P, table1VehicleParams]
  exact zero_le_one

/-! ### 4. Finite-horizon idling-loss bound (`γ > 0`, Section 4) -/

/-- **Idling-loss finite-time bound** (Section 4): whenever the engine characteristic satisfies
`γ ≤ p.fEng P` on `p.powerDomain` with `γ > 0`, every feasible trajectory `z` of `(14)` satisfies
`p.EInit - z.E p.T ≥ γ * p.T` and hence `p.T ≤ (p.EInit - p.EMin) / γ`. -/
theorem relaxed_horizon_le_of_engine_lower_bound {p : VehicleParams} {z : RelaxedTrajectory}
    (hz : IsRelaxedFeasible p z) {γ : ℝ} (hγ : 0 < γ)
    (hf_lb : ∀ P ∈ p.powerDomain, γ ≤ p.fEng P) :
    γ * p.T ≤ p.EInit - z.E p.T ∧ p.T ≤ (p.EInit - p.EMin) / γ := by
  have hE_ftc : ∫ t in (0 : ℝ)..p.T, deriv z.E t = z.E p.T - z.E 0 :=
    hz.hE_ac.integral_deriv_eq_sub
  have hE_deriv_le : ∀ᵐ t ∂volume.restrict (Icc 0 p.T), deriv z.E t ≤ -γ := by
    filter_upwards [hz.hE_dyn, hz.hPDrv_bounds] with t hd hp_dom
    have hlb := hf_lb (z.PDrv t) hp_dom
    linarith
  have hE_deriv_int : IntervalIntegrable (deriv z.E) volume 0 p.T :=
    hz.hE_ac.intervalIntegrable_deriv
  have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ -γ) volume 0 p.T :=
    intervalIntegrable_const
  have hint_le : ∫ t in (0 : ℝ)..p.T, deriv z.E t ≤ ∫ _t in (0 : ℝ)..p.T, (-γ) :=
    intervalIntegral.integral_mono_ae_restrict p.hT hE_deriv_int hconst_int hE_deriv_le
  have hconst_val : ∫ _t in (0 : ℝ)..p.T, (-γ) = -(γ * p.T) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  rw [hE_ftc, hz.hE_init, hconst_val] at hint_le
  have hconsumed : γ * p.T ≤ p.EInit - z.E p.T := by linarith
  have hE_min : p.EMin ≤ z.E p.T := (hz.hE_bounds p.T (right_mem_Icc.mpr p.hT)).1
  have hT_le : p.T ≤ (p.EInit - p.EMin) / γ := by
    rw [le_div_iff₀ hγ]
    nlinarith
  exact ⟨hconsumed, hT_le⟩

/-- **Idling-loss finite-time bound for `(10)`**: whenever `γ ≤ p.fEng P` on `p.powerDomain` with
`γ > 0`, every feasible trajectory `z` of `(10)` satisfies `γ * p.T ≤ p.EInit - z.E p.T` and
`p.T ≤ (p.EInit - p.EMin) / γ`. -/
theorem horizon_le_of_engine_lower_bound {p : VehicleParams} {z : Trajectory}
    (hz : IsFeasible p z) {γ : ℝ} (hγ : 0 < γ)
    (hf_lb : ∀ P ∈ p.powerDomain, γ ≤ p.fEng P) :
    γ * p.T ≤ p.EInit - z.E p.T ∧ p.T ≤ (p.EInit - p.EMin) / γ :=
  relaxed_horizon_le_of_engine_lower_bound hz.toRelaxedFeasible hγ hf_lb

/-- Specialization to the Section 4 quadratic drivetrain `fEng = quadEngine α β γ` with
`0 ≤ α`, `0 ≤ β`, `0 < γ`, and `0 ≤ p.PMin`: every feasible trajectory of `(10)` has finite
travel time bounded by `(p.EInit - p.EMin) / γ`. -/
theorem quadEngine_horizon_le {p : VehicleParams} {z : Trajectory}
    (hz : IsFeasible p z) {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hP_nn : 0 ≤ p.PMin) (hf : p.fEng = quadEngine α β γ) :
    γ * p.T ≤ p.EInit - z.E p.T ∧ p.T ≤ (p.EInit - p.EMin) / γ := by
  refine horizon_le_of_engine_lower_bound hz hγ fun P hP ↦ ?_
  rw [hf]
  dsimp [quadEngine]
  have hP0 : 0 ≤ P := hP_nn.trans hP.1
  nlinarith [sq_nonneg P]

/-- Specialization of the idling-loss finite-time bound to the Table 1 parameterization
(`EInit = 4000000 J`, `EMin = 0 J`, `γ = 5000 W`): every feasible trajectory of `(10)` satisfies
`5000 * T ≤ 4000000 - z.E T` and `T ≤ 800 s`. -/
theorem table1_horizon_le {T : ℝ} (hT : 0 ≤ T) {PMax : ℝ} (hP : 0 ≤ PMax)
    {vMin vMax : ℝ → ℝ} (hvMin : ∀ t ∈ Icc 0 T, 0 ≤ vMin t)
    (hvMax : ∀ t ∈ Icc 0 T, 0 ≤ vMax t) {z : Trajectory}
    (hz : IsFeasible (table1VehicleParams T hT PMax hP vMin vMax hvMin hvMax) z) :
    5000 * T ≤ 4000000 - z.E T ∧ T ≤ 800 := by
  have h := quadEngine_horizon_le hz (α := 1 / 200000) (β := 1) (γ := 5000)
    (by norm_num) zero_le_one (by norm_num) le_rfl rfl
  dsimp [table1VehicleParams] at h
  norm_num at h
  exact h

end Papers.arxiv_2306_06419
