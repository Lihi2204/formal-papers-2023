module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longfei Gao, Kevin Harms, "Half precision
   wave simulation", arXiv:2310.00236, https://arxiv.org/abs/2310.00236. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.StaggeredFourthOrder
public import PaperLib.NumericalAnalysis.FiniteDifference.StaggeredLeapfrog
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2310_00236.IEEEFormats
public import Papers.arxiv_2310_00236.StaggeredStencil

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Acoustic Wave System, Energy Conservation, CFL Stability, and Algorithm 1

Formalization of the 2D periodic acoustic wave system, Ricker wavelet source, baseline
simulation configuration, discrete staggered fourth-order leapfrog scheme, discrete energy
balance, sharp 2D acoustic CFL stability condition, and in-place vs temporary-RHS Algorithm 1
equivalence from Section 3 and Section 4 of Longfei Gao and Kevin Harms, *Half precision wave
simulation* (`arXiv:2310.00236`, https://arxiv.org/abs/2310.00236), proved in Lean with standard
axioms:

1. **Continuous 2D periodic acoustic wave PDE and Bochner energy conservation**:
   `IsPeriodic2D`, `IsAcousticInitialRest`, `IsAcousticWaveSolution`, `acousticContinuousEnergy`,
   `acousticContinuousEnergy_nonneg`, `acousticContinuousEnergy_hasDerivAt`,
   `acousticContinuousEnergy_conserved`, and `acousticContinuous_standingWave_witness`.
2. **Ricker wavelet source and baseline simulation configuration**:
   `rickerWavelet`, `rickerWavelet_zero`, `rickerWavelet_even`, `rickerWavelet_contDiff`,
   `acousticPointSource`, baseline constants (`baselineNx`, `baselineNy`, `baselineNt`,
   `baselineF0`, `baselineFMax`, `baselinePpw`, `baselineSourceCell`, `baselineReceiverCell`),
   `baselineDx_eq_wavelength_div_ppw`, `baselineSource_ne_receiver`, `baseline_domain_span`,
   and `baseline_time_span`.
3. **Discrete 2D staggered fourth-order acoustic leapfrog system**:
   `acousticCouplingMatrix`, `acousticCouplingMatrix_mulVec`,
   `neg_transpose_acousticCouplingMatrix_mulVec`, `acousticMassV`, `acousticMassP`,
   `acousticMassPInv`, `acousticLeapfrogStep`, `acousticLeapfrogTraj`, `acousticDiscreteEnergy`,
   `isStaggeredLeapfrogTrajectory_acousticLeapfrogTraj`, `acousticDiscreteEnergy_eq_physical`,
   `acousticDiscreteEnergy_step_eq`, `acousticDiscreteEnergy_pointSource_step_eq`,
   `acousticDiscreteEnergy_conserved`, and `acousticDiscreteEnergy_conserved_after`.
4. **Sharp 2D acoustic CFL stability condition**:
   `acoustic_cfl_schur_posDef`, `acousticDiscreteEnergy_pos_of_cfl`,
   `acousticDiscreteEnergy_nonneg_of_cfl`, `baseline_cfl_satisfied`,
   `baseline_source_nonzero_at_zero`, and `baseline_ricker_step_and_conservation_witness`.
5. **Algorithm 1 in-place vs temporary-RHS equivalence**:
   `acousticAlgBasicStep`, `acousticAlgBasicTraj`,
   `acousticAlgBasicStep_eq_staggeredLeapfrogRhsStep`, `acousticLeapfrog_inPlace_eq_rhs`, and
   `acousticLeapfrog_inPlace_traj_eq`.

## Main declarations

All declarations live in `Papers.arxiv_2310_00236`:
* Continuous PDE: `IsPeriodic2D`, `IsAcousticInitialRest`, `IsAcousticWaveSolution`,
  `acousticContinuousEnergy`, `acousticContinuousEnergy_nonneg`,
  `acousticContinuousEnergy_hasDerivAt`, `acousticContinuousEnergy_conserved`,
  `acousticContinuous_standingWave_witness`.
* Ricker & baseline: `rickerWavelet`, `rickerWavelet_zero`, `rickerWavelet_even`,
  `rickerWavelet_contDiff`, `acousticPointSource`, `baselineNx`, `baselineNy`, `baselineNt`,
  `baselineF0`, `baselineFMax`, `baselinePpw`, `baselineSourceCell`, `baselineReceiverCell`,
  `baselineDx_eq_wavelength_div_ppw`, `baselineSource_ne_receiver`, `baseline_domain_span`,
  `baseline_time_span`.
* Discrete leapfrog: `acousticCouplingMatrix`, `acousticCouplingMatrix_mulVec`,
  `neg_transpose_acousticCouplingMatrix_mulVec`, `acousticMassV`, `acousticMassP`,
  `acousticMassPInv`, `acousticLeapfrogStep`, `acousticLeapfrogTraj`, `acousticDiscreteEnergy`,
  `isStaggeredLeapfrogTrajectory_acousticLeapfrogTraj`, `acousticDiscreteEnergy_eq_physical`,
  `acousticDiscreteEnergy_step_eq`, `acousticDiscreteEnergy_pointSource_step_eq`,
  `acousticDiscreteEnergy_conserved`, `acousticDiscreteEnergy_conserved_after`.
* CFL & Algorithm 1: `acoustic_cfl_schur_posDef`, `acousticDiscreteEnergy_pos_of_cfl`,
  `acousticDiscreteEnergy_nonneg_of_cfl`, `baseline_cfl_satisfied`,
  `baseline_source_nonzero_at_zero`, `baseline_ricker_step_and_conservation_witness`,
  `acousticAlgBasicStep`, `acousticAlgBasicTraj`,
  `acousticAlgBasicStep_eq_staggeredLeapfrogRhsStep`, `acousticLeapfrog_inPlace_eq_rhs`,
  `acousticLeapfrog_inPlace_traj_eq`.

## Source correspondence

* `main.tex`:
  - Section 3, Eq. `(1)` (`\label{acoustic_wave_equation}`,
    lines 376–399): `IsPeriodic2D`, `IsAcousticInitialRest`, `IsAcousticWaveSolution`,
    `acousticContinuousEnergy_hasDerivAt`, `acousticContinuousEnergy_conserved`.
  - Section 3, Ricker source and baseline setup (lines 395, 441–454, 473):
    `rickerWavelet`, `acousticPointSource`, baseline constants and lemmas,
    `acousticDiscreteEnergy_conserved_after`.
  - Section 3, staggered discretization & energy conservation (lines 404–437):
    `acousticCouplingMatrix`, `acousticLeapfrogStep`, `acousticLeapfrogTraj`,
    `acousticDiscreteEnergy`, `acoustic_cfl_schur_posDef`.
  - Section 4, Algorithm 1 (`\label{alg_basic}`,
    lines 660–722) and storage/in-place remarks (lines 870–878):
    `acousticAlgBasicStep`, `acousticLeapfrog_inPlace_eq_rhs`,
    `acousticLeapfrog_inPlace_traj_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Interval

namespace Papers.arxiv_2310_00236

open PaperLib

/-! ### 1. Continuous 2D Periodic Acoustic Wave PDE and Energy Conservation -/

section ContinuousAcousticPDE

/-- Two-dimensional spatial periodicity with periods `(Lx, Ly)`. -/
def IsPeriodic2D (Lx Ly : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, u (x + Lx) y = u x y ∧ u x (y + Ly) = u x y

/-- Definitional expansion of `IsPeriodic2D`. -/
theorem isPeriodic2D_def (Lx Ly : ℝ) (u : ℝ → ℝ → ℝ) :
    IsPeriodic2D Lx Ly u = ∀ x y : ℝ, u (x + Lx) y = u x y ∧ u x (y + Ly) = u x y := rfl

/-- Characterization of `IsPeriodic2D`. -/
@[simp, grind =]
theorem isPeriodic2D_iff (Lx Ly : ℝ) (u : ℝ → ℝ → ℝ) :
    IsPeriodic2D Lx Ly u ↔ ∀ x y : ℝ, u (x + Lx) y = u x y ∧ u x (y + Ly) = u x y := Iff.rfl

/-- Initial rest condition `vx 0 = 0`, `vy 0 = 0`, `p 0 = 0`. -/
def IsAcousticInitialRest (vx vy p : ℝ → ℝ → ℝ → ℝ) : Prop :=
  vx 0 = 0 ∧ vy 0 = 0 ∧ p 0 = 0

/-- Definitional expansion of `IsAcousticInitialRest`. -/
theorem isAcousticInitialRest_def (vx vy p : ℝ → ℝ → ℝ → ℝ) :
    IsAcousticInitialRest vx vy p = (vx 0 = 0 ∧ vy 0 = 0 ∧ p 0 = 0) := rfl

/-- Characterization of `IsAcousticInitialRest`. -/
@[simp, grind =]
theorem isAcousticInitialRest_iff (vx vy p : ℝ → ℝ → ℝ → ℝ) :
    IsAcousticInitialRest vx vy p ↔ vx 0 = 0 ∧ vy 0 = 0 ∧ p 0 = 0 := Iff.rfl

/-- Solution predicate for the continuous 2D periodic acoustic wave system with density `ρ`,
compressibility `β`, pressure forcing `sp`, velocities `(vx, vy)`, and pressure `p`. -/
def IsAcousticWaveSolution (Lx Ly : ℝ) (ρ β : ℝ → ℝ → ℝ)
    (sp vx vy p : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ vx q.1 q.2.1 q.2.2) ∧
    ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ vy q.1 q.2.1 q.2.2) ∧
    ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ p q.1 q.2.1 q.2.2) ∧
    (∀ x y : ℝ, 0 < ρ x y) ∧ (∀ x y : ℝ, 0 < β x y) ∧
    IsPeriodic2D Lx Ly ρ ∧ IsPeriodic2D Lx Ly β ∧
    (∀ t : ℝ, IsPeriodic2D Lx Ly (vx t) ∧ IsPeriodic2D Lx Ly (vy t) ∧
      IsPeriodic2D Lx Ly (p t)) ∧
    (∀ t x y : ℝ,
      ρ x y * deriv (fun τ ↦ vx τ x y) t = deriv (fun ξ ↦ p t ξ y) x ∧
      ρ x y * deriv (fun τ ↦ vy τ x y) t = deriv (fun η ↦ p t x η) y ∧
      β x y * deriv (fun τ ↦ p τ x y) t =
        deriv (fun ξ ↦ vx t ξ y) x + deriv (fun η ↦ vy t x η) y + sp t x y)

/-- Definitional expansion of `IsAcousticWaveSolution`. -/
theorem isAcousticWaveSolution_def (Lx Ly : ℝ) (ρ β : ℝ → ℝ → ℝ)
    (sp vx vy p : ℝ → ℝ → ℝ → ℝ) :
    IsAcousticWaveSolution Lx Ly ρ β sp vx vy p =
      (ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ vx q.1 q.2.1 q.2.2) ∧
        ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ vy q.1 q.2.1 q.2.2) ∧
        ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ p q.1 q.2.1 q.2.2) ∧
        (∀ x y : ℝ, 0 < ρ x y) ∧ (∀ x y : ℝ, 0 < β x y) ∧
        IsPeriodic2D Lx Ly ρ ∧ IsPeriodic2D Lx Ly β ∧
        (∀ t : ℝ, IsPeriodic2D Lx Ly (vx t) ∧ IsPeriodic2D Lx Ly (vy t) ∧
          IsPeriodic2D Lx Ly (p t)) ∧
        (∀ t x y : ℝ,
          ρ x y * deriv (fun τ ↦ vx τ x y) t = deriv (fun ξ ↦ p t ξ y) x ∧
          ρ x y * deriv (fun τ ↦ vy τ x y) t = deriv (fun η ↦ p t x η) y ∧
          β x y * deriv (fun τ ↦ p τ x y) t =
            deriv (fun ξ ↦ vx t ξ y) x + deriv (fun η ↦ vy t x η) y + sp t x y)) := rfl

/-- Characterization of `IsAcousticWaveSolution`. -/
@[simp, grind =]
theorem isAcousticWaveSolution_iff (Lx Ly : ℝ) (ρ β : ℝ → ℝ → ℝ)
    (sp vx vy p : ℝ → ℝ → ℝ → ℝ) :
    IsAcousticWaveSolution Lx Ly ρ β sp vx vy p ↔
      ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ vx q.1 q.2.1 q.2.2) ∧
        ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ vy q.1 q.2.1 q.2.2) ∧
        ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ p q.1 q.2.1 q.2.2) ∧
        (∀ x y : ℝ, 0 < ρ x y) ∧ (∀ x y : ℝ, 0 < β x y) ∧
        IsPeriodic2D Lx Ly ρ ∧ IsPeriodic2D Lx Ly β ∧
        (∀ t : ℝ, IsPeriodic2D Lx Ly (vx t) ∧ IsPeriodic2D Lx Ly (vy t) ∧
          IsPeriodic2D Lx Ly (p t)) ∧
        (∀ t x y : ℝ,
          ρ x y * deriv (fun τ ↦ vx τ x y) t = deriv (fun ξ ↦ p t ξ y) x ∧
          ρ x y * deriv (fun τ ↦ vy τ x y) t = deriv (fun η ↦ p t x η) y ∧
          β x y * deriv (fun τ ↦ p τ x y) t =
            deriv (fun ξ ↦ vx t ξ y) x + deriv (fun η ↦ vy t x η) y + sp t x y) := Iff.rfl

/-- Total continuous 2D acoustic energy over `[0, Lx] × [0, Ly]` at time `t`. -/
noncomputable def acousticContinuousEnergy (ρ β : ℝ → ℝ → ℝ) (Lx Ly : ℝ)
    (vx vy p : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
    (ρ x y * (vx t x y) ^ 2 + ρ x y * (vy t x y) ^ 2 + β x y * (p t x y) ^ 2)

/-- Definitional expansion of `acousticContinuousEnergy`. -/
theorem acousticContinuousEnergy_def (ρ β : ℝ → ℝ → ℝ) (Lx Ly : ℝ)
    (vx vy p : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    acousticContinuousEnergy ρ β Lx Ly vx vy p t =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
        (ρ x y * (vx t x y) ^ 2 + ρ x y * (vy t x y) ^ 2 + β x y * (p t x y) ^ 2) := rfl

/-- Nonnegativity of `acousticContinuousEnergy` whenever `0 ≤ Lx`, `0 ≤ Ly`, `0 ≤ ρ`, `0 ≤ β`. -/
theorem acousticContinuousEnergy_nonneg {ρ β : ℝ → ℝ → ℝ} {Lx Ly : ℝ}
    (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (hρ : ∀ x y : ℝ, 0 ≤ ρ x y) (hβ : ∀ x y : ℝ, 0 ≤ β x y)
    (vx vy p : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ acousticContinuousEnergy ρ β Lx Ly vx vy p t := by
  rw [acousticContinuousEnergy_def]
  refine mul_nonneg (by norm_num) ?_
  refine intervalIntegral.integral_nonneg hLx fun x _ ↦ ?_
  refine intervalIntegral.integral_nonneg hLy fun y _ ↦ ?_
  have h1 := hρ x y
  have h2 := hβ x y
  positivity

private lemma hasDerivAt_t_acoustic {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)) (t x y : ℝ) :
    HasDerivAt (fun τ ↦ f τ x y)
      (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (t, x, y) (1, 0, 0)) t := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (t, x, y) :=
    hf.differentiable one_ne_zero (t, x, y)
  have hc : HasDerivAt (fun τ ↦ (τ, x, y)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk ((hasDerivAt_const t x).prodMk (hasDerivAt_const t y))
  exact hd.hasFDerivAt.comp_hasDerivAt t hc

private lemma hasDerivAt_x_acoustic {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)) (t x y : ℝ) :
    HasDerivAt (fun ξ ↦ f t ξ y)
      (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (t, x, y) (0, 1, 0)) x := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (t, x, y) :=
    hf.differentiable one_ne_zero (t, x, y)
  have hc : HasDerivAt (fun ξ ↦ (t, ξ, y)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  exact hd.hasFDerivAt.comp_hasDerivAt x hc

private lemma hasDerivAt_y_acoustic {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)) (t x y : ℝ) :
    HasDerivAt (fun η ↦ f t x η)
      (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (t, x, y) (0, 0, 1)) y := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (t, x, y) :=
    hf.differentiable one_ne_zero (t, x, y)
  have hc : HasDerivAt (fun η ↦ (t, x, η)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y t).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  exact hd.hasFDerivAt.comp_hasDerivAt y hc

private lemma continuous_deriv_t_acoustic {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ deriv (fun τ ↦ f τ q.2.1 q.2.2) q.1) := by
  have hEq : (fun q : ℝ × ℝ × ℝ ↦ deriv (fun τ ↦ f τ q.2.1 q.2.2) q.1) =
      fun q : ℝ × ℝ × ℝ ↦
        fderiv ℝ (fun r : ℝ × ℝ × ℝ ↦ f r.1 r.2.1 r.2.2) q (1, 0, 0) := by
    ext ⟨t, x, y⟩; exact (hasDerivAt_t_acoustic hf t x y).deriv
  rw [hEq]; exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_deriv_x_acoustic {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ deriv (fun ξ ↦ f q.1 ξ q.2.2) q.2.1) := by
  have hEq : (fun q : ℝ × ℝ × ℝ ↦ deriv (fun ξ ↦ f q.1 ξ q.2.2) q.2.1) =
      fun q : ℝ × ℝ × ℝ ↦
        fderiv ℝ (fun r : ℝ × ℝ × ℝ ↦ f r.1 r.2.1 r.2.2) q (0, 1, 0) := by
    ext ⟨t, x, y⟩; exact (hasDerivAt_x_acoustic hf t x y).deriv
  rw [hEq]; exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_deriv_y_acoustic {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ deriv (fun η ↦ f q.1 q.2.1 η) q.2.2) := by
  have hEq : (fun q : ℝ × ℝ × ℝ ↦ deriv (fun η ↦ f q.1 q.2.1 η) q.2.2) =
      fun q : ℝ × ℝ × ℝ ↦
        fderiv ℝ (fun r : ℝ × ℝ × ℝ ↦ f r.1 r.2.1 r.2.2) q (0, 0, 1) := by
    ext ⟨t, x, y⟩; exact (hasDerivAt_y_acoustic hf t x y).deriv
  rw [hEq]; exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma hasDerivAt_intervalIntegral_of_contDiff {f : ℝ → ℝ → ℝ} {a b t : ℝ}
    (hf : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ f q.1 q.2)) :
    HasDerivAt (fun τ ↦ ∫ s in a..b, f τ s) (∫ s in a..b, deriv (fun τ ↦ f τ s) t) t := by
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := MeasureTheory.volume) (f := f) (x₀ := t) (u := Set.univ) Filter.univ_mem
    (a := a) (b := b) hf.contDiffOn
  have hEq : (fun s ↦ fderiv ℝ (fun τ ↦ f τ s) t) =
      fun s ↦ (fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (t, s)).comp
        (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
    ext s
    have hd := hf.differentiable one_ne_zero (t, s)
    have hc : HasFDerivAt (fun τ ↦ (τ, s)) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const s t)
    have hcomp : HasFDerivAt ((fun q : ℝ × ℝ ↦ f q.1 q.2) ∘ fun τ ↦ (τ, s))
        ((fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (t, s)).comp
          (ContinuousLinearMap.inl ℝ ℝ ℝ)) t :=
      hd.hasFDerivAt.comp t hc
    exact congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hcomp.fderiv
  have hcont : Continuous (fun s ↦ fderiv ℝ (fun τ ↦ f τ s) t) := by
    rw [hEq]
    have hfd_c : Continuous (fun s : ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (t, s)) :=
      (hf.continuous_fderiv one_ne_zero).comp ((continuous_const (y := t)).prodMk continuous_id)
    exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).continuous.comp hfd_c).clm_apply
      continuous_const
  have hInt : IntervalIntegrable (fun s ↦ fderiv ℝ (fun τ ↦ f τ s) t) MeasureTheory.volume a b :=
    hcont.intervalIntegrable a b
  have h1 := ContinuousLinearMap.intervalIntegral_apply hInt 1
  have hd1 := hfd.hasDerivAt
  rw [h1] at hd1
  have hcongr : (∫ s in a..b, fderiv ℝ (fun τ ↦ f τ s) t 1) =
      ∫ s in a..b, deriv (fun τ ↦ f τ s) t := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have htau : ContDiff ℝ 1 (fun τ ↦ f τ s) := hf.comp (contDiff_id.prodMk contDiff_const)
    exact (htau.differentiable one_ne_zero t).hasFDerivAt.hasDerivAt.deriv
  rwa [hcongr] at hd1

private lemma hasDerivAt_acousticDensity_t {Lx Ly : ℝ} {ρ β : ℝ → ℝ → ℝ}
    {sp vx vy p : ℝ → ℝ → ℝ → ℝ} (hsol : IsAcousticWaveSolution Lx Ly ρ β sp vx vy p)
    (t x y : ℝ) :
    let e : ℝ → ℝ → ℝ → ℝ := fun τ ξ η ↦
      (1 / 2 : ℝ) * (ρ ξ η * vx τ ξ η ^ 2 + ρ ξ η * vy τ ξ η ^ 2 + β ξ η * p τ ξ η ^ 2)
    HasDerivAt (fun τ ↦ e τ x y)
      (deriv (fun ξ ↦ p t ξ y * vx t ξ y) x + deriv (fun η ↦ p t x η * vy t x η) y +
        p t x y * sp t x y) t := by
  rcases hsol with ⟨hvx_cd, hvy_cd, hp_cd, _, _, _, _, _, hpde⟩
  have hdvx := hasDerivAt_t_acoustic hvx_cd t x y
  have hdvy := hasDerivAt_t_acoustic hvy_cd t x y
  have hdp := hasDerivAt_t_acoustic hp_cd t x y
  rw [← hdvx.deriv] at hdvx; rw [← hdvy.deriv] at hdvy; rw [← hdp.deriv] at hdp
  have htot :=
    ((((hdvx.pow 2).const_mul (ρ x y)).add ((hdvy.pow 2).const_mul (ρ x y))).add
      ((hdp.pow 2).const_mul (β x y))).const_mul (1 / 2 : ℝ)
  have hx_p := hasDerivAt_x_acoustic hp_cd t x y
  have hx_vx := hasDerivAt_x_acoustic hvx_cd t x y
  have hy_p := hasDerivAt_y_acoustic hp_cd t x y
  have hy_vy := hasDerivAt_y_acoustic hvy_cd t x y
  have hFx_deriv : deriv (fun ξ ↦ p t ξ y * vx t ξ y) x =
      deriv (fun ξ ↦ p t ξ y) x * vx t x y + p t x y * deriv (fun ξ ↦ vx t ξ y) x := by
    have hm : HasDerivAt (fun ξ ↦ p t ξ y * vx t ξ y) _ x := hx_p.mul hx_vx
    rw [hm.deriv, hx_p.deriv, hx_vx.deriv]
  have hFy_deriv : deriv (fun η ↦ p t x η * vy t x η) y =
      deriv (fun η ↦ p t x η) y * vy t x y + p t x y * deriv (fun η ↦ vy t x η) y := by
    have hm : HasDerivAt (fun η ↦ p t x η * vy t x η) _ y := hy_p.mul hy_vy
    rw [hm.deriv, hy_p.deriv, hy_vy.deriv]
  rcases hpde t x y with ⟨h1, h2, h3⟩
  have hval :
      (1 / 2 : ℝ) * (ρ x y * (↑(2 : ℕ) * vx t x y ^ (2 - 1) * deriv (fun τ ↦ vx τ x y) t) +
          ρ x y * (↑(2 : ℕ) * vy t x y ^ (2 - 1) * deriv (fun τ ↦ vy τ x y) t) +
          β x y * (↑(2 : ℕ) * p t x y ^ (2 - 1) * deriv (fun τ ↦ p τ x y) t)) =
        deriv (fun ξ ↦ p t ξ y * vx t ξ y) x + deriv (fun η ↦ p t x η * vy t x η) y +
          p t x y * sp t x y := by
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [hFx_deriv, hFy_deriv]
    linear_combination vx t x y * h1 + vy t x y * h2 + p t x y * h3
  rwa [hval] at htot

/-- Exact forced continuous energy balance for `IsAcousticWaveSolution`:
`d/dt acousticContinuousEnergy ρ β Lx Ly vx vy p t =`
`∫ x in 0..Lx, ∫ y in 0..Ly, p t x y * sp t x y`. -/
theorem acousticContinuousEnergy_hasDerivAt {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {ρ β : ℝ → ℝ → ℝ} (hρ_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ ρ q.1 q.2))
    (hβ_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ β q.1 q.2))
    {sp vx vy p : ℝ → ℝ → ℝ → ℝ} (hsol : IsAcousticWaveSolution Lx Ly ρ β sp vx vy p)
    (t : ℝ) :
    HasDerivAt (acousticContinuousEnergy ρ β Lx Ly vx vy p)
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, p t x y * sp t x y) t := by
  have hsol' := hsol
  rcases hsol' with ⟨hvx_cd, hvy_cd, hp_cd, _, _, _, _, hper, _⟩
  let e : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    (1 / 2 : ℝ) * (ρ q.1.2 q.2 * vx q.1.1 q.1.2 q.2 ^ 2 +
      ρ q.1.2 q.2 * vy q.1.1 q.1.2 q.2 ^ 2 + β q.1.2 q.2 * p q.1.1 q.1.2 q.2 ^ 2)
  have he_cd : ContDiff ℝ 1 e := by
    have hmap : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2, q.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
    have hxy : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.2, q.2)) :=
      (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
    exact contDiff_const.mul
      ((((hρ_cd.comp hxy).mul ((hvx_cd.comp hmap).pow 2)).add
        ((hρ_cd.comp hxy).mul ((hvy_cd.comp hmap).pow 2))).add
        ((hβ_cd.comp hxy).mul ((hp_cd.comp hmap).pow 2)))
  have he_xy_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..Ly, e ((q.1, q.2), y)) :=
    he_cd.parametric_intervalIntegral
  have hd_outer := hasDerivAt_intervalIntegral_of_contDiff (a := 0) (b := Lx) (t := t)
    (f := fun τ x ↦ ∫ y in (0 : ℝ)..Ly, e ((τ, x), y)) he_xy_cd
  have hinner_deriv : ∀ x : ℝ,
      deriv (fun τ ↦ ∫ y in (0 : ℝ)..Ly, e ((τ, x), y)) t =
        ∫ y in (0 : ℝ)..Ly, deriv (fun τ ↦ e ((τ, x), y)) t := fun x ↦
    (hasDerivAt_intervalIntegral_of_contDiff (a := 0) (b := Ly) (t := t)
      (he_cd.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))).deriv
  simp_rw [hinner_deriv] at hd_outer
  let Fx : ℝ → ℝ → ℝ → ℝ := fun τ ξ η ↦ p τ ξ η * vx τ ξ η
  let Fy : ℝ → ℝ → ℝ → ℝ := fun τ ξ η ↦ p τ ξ η * vy τ ξ η
  have hFx_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ Fx q.1 q.2.1 q.2.2) := hp_cd.mul hvx_cd
  have hFy_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ Fy q.1 q.2.1 q.2.2) := hp_cd.mul hvy_cd
  have hFx_cont : Continuous (fun q : ℝ × ℝ ↦ deriv (fun ξ ↦ Fx t ξ q.2) q.1) :=
    (continuous_deriv_x_acoustic hFx_cd).comp (continuous_const.prodMk continuous_id)
  have hFy_cont : Continuous (fun q : ℝ × ℝ ↦ deriv (fun η ↦ Fy t q.1 η) q.2) :=
    (continuous_deriv_y_acoustic hFy_cd).comp (continuous_const.prodMk continuous_id)
  let e' : ℝ → ℝ → ℝ → ℝ := fun τ ξ η ↦ e ((τ, ξ), η)
  have het_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ e' q.1 q.2.1 q.2.2) :=
    he_cd.comp ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))
  have het_cont : Continuous (fun q : ℝ × ℝ ↦ deriv (fun τ ↦ e ((τ, q.1), q.2)) t) :=
    (continuous_deriv_t_acoustic het_cd).comp (continuous_const.prodMk continuous_id)
  have hsrc_cont : Continuous (fun q : ℝ × ℝ ↦ p t q.1 q.2 * sp t q.1 q.2) := by
    have hEq : (fun q : ℝ × ℝ ↦ p t q.1 q.2 * sp t q.1 q.2) =
        fun q : ℝ × ℝ ↦ deriv (fun τ ↦ e ((τ, q.1), q.2)) t -
          deriv (fun ξ ↦ Fx t ξ q.2) q.1 - deriv (fun η ↦ Fy t q.1 η) q.2 := by
      ext ⟨x, y⟩
      have hd := (hasDerivAt_acousticDensity_t hsol t x y).deriv
      change deriv (fun τ ↦ e ((τ, x), y)) t =
        deriv (fun ξ ↦ Fx t ξ y) x + deriv (fun η ↦ Fy t x η) y + p t x y * sp t x y at hd
      linarith
    rw [hEq]
    exact (het_cont.sub hFx_cont).sub hFy_cont
  have hI_Fy_zero : ∀ x : ℝ, (∫ y in (0 : ℝ)..Ly, deriv (fun η ↦ Fy t x η) y) = 0 := by
    intro x
    have hInt : IntervalIntegrable (fun η ↦ deriv (fun η' ↦ Fy t x η') η)
        MeasureTheory.volume 0 Ly :=
      (hFy_cont.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable 0 Ly
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Ly)
      (f := fun η ↦ Fy t x η) (f' := fun η ↦ deriv (fun η' ↦ Fy t x η') η)
      (fun η _ ↦ by
        have hd := hasDerivAt_y_acoustic hFy_cd t x η
        rwa [← hd.deriv] at hd) hInt
    have hpL := (hper t).2.2 x 0
    have hvyL := (hper t).2.1 x 0
    simp only [zero_add] at hpL hvyL
    rw [hftc, show Fy t x Ly = Fy t x 0 by simp [Fy, hpL.2, hvyL.2], sub_self]
  have hI_Fx_zero : ∀ y : ℝ, (∫ x in (0 : ℝ)..Lx, deriv (fun ξ ↦ Fx t ξ y) x) = 0 := by
    intro y
    have hInt : IntervalIntegrable (fun ξ ↦ deriv (fun ξ' ↦ Fx t ξ' y) ξ)
        MeasureTheory.volume 0 Lx :=
      (hFx_cont.comp (continuous_id.prodMk (continuous_const (y := y)))).intervalIntegrable 0 Lx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Lx)
      (f := fun ξ ↦ Fx t ξ y) (f' := fun ξ ↦ deriv (fun ξ' ↦ Fx t ξ' y) ξ)
      (fun ξ _ ↦ by
        have hd := hasDerivAt_x_acoustic hFx_cd t ξ y
        rwa [← hd.deriv] at hd) hInt
    have hpL := (hper t).2.2 0 y
    have hvxL := (hper t).1 0 y
    simp only [zero_add] at hpL hvxL
    rw [hftc, show Fx t Lx y = Fx t 0 y by simp [Fx, hpL.1, hvxL.1], sub_self]
  have hI_Fx_int :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, deriv (fun ξ ↦ Fx t ξ y) x) = 0 := by
    have hIntOn : MeasureTheory.IntegrableOn
        (Function.uncurry fun x y ↦ deriv (fun ξ ↦ Fx t ξ y) x)
        (Set.uIoc 0 Lx ×ˢ Set.uIoc 0 Ly) := by
      rw [Set.uIoc_of_le hLx.le, Set.uIoc_of_le hLy.le]
      exact (hFx_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hIntOn]
    simp_rw [hI_Fx_zero, intervalIntegral.integral_zero]
  have hRHS_eq :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, deriv (fun τ ↦ e ((τ, x), y)) t) =
        ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, p t x y * sp t x y := by
    have hcongr_x : ∀ x : ℝ,
        (∫ y in (0 : ℝ)..Ly, deriv (fun τ ↦ e ((τ, x), y)) t) =
          (∫ y in (0 : ℝ)..Ly, deriv (fun ξ ↦ Fx t ξ y) x) +
            ∫ y in (0 : ℝ)..Ly, p t x y * sp t x y := by
      intro x
      have hpt : (fun y ↦ deriv (fun τ ↦ e ((τ, x), y)) t) =
          fun y ↦ (deriv (fun ξ ↦ Fx t ξ y) x + deriv (fun η ↦ Fy t x η) y) +
            p t x y * sp t x y := by
        ext y; exact (hasDerivAt_acousticDensity_t hsol t x y).deriv
      have h1 : IntervalIntegrable (fun y ↦ deriv (fun ξ ↦ Fx t ξ y) x)
          MeasureTheory.volume 0 Ly :=
        (hFx_cont.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable 0 Ly
      have h2 : IntervalIntegrable (fun y ↦ deriv (fun η ↦ Fy t x η) y)
          MeasureTheory.volume 0 Ly :=
        (hFy_cont.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable 0 Ly
      have h3 : IntervalIntegrable (fun y ↦ p t x y * sp t x y)
          MeasureTheory.volume 0 Ly :=
        (hsrc_cont.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable 0 Ly
      rw [hpt, intervalIntegral.integral_add (h1.add h2) h3,
        intervalIntegral.integral_add h1 h2, hI_Fy_zero x, add_zero]
    simp_rw [hcongr_x]
    have h1 : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..Ly, deriv (fun ξ ↦ Fx t ξ y) x)
        MeasureTheory.volume 0 Lx :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y ↦ deriv (fun ξ ↦ Fx t ξ y) x) hFx_cont 0 Ly).intervalIntegrable 0 Lx
    have h2 : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..Ly, p t x y * sp t x y)
        MeasureTheory.volume 0 Lx :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y ↦ p t x y * sp t x y) hsrc_cont 0 Ly).intervalIntegrable 0 Lx
    rw [intervalIntegral.integral_add h1 h2, hI_Fx_int, zero_add]
  have hFun : (fun τ ↦ acousticContinuousEnergy ρ β Lx Ly vx vy p τ) =
      fun τ ↦ ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, e ((τ, x), y) := by
    ext τ
    rw [acousticContinuousEnergy_def]
    simp only [e, intervalIntegral.integral_const_mul]
  rw [← hFun, hRHS_eq] at hd_outer
  exact hd_outer

/-- Exact conservation of continuous acoustic energy for unforced (`sp = 0`) periodic solutions. -/
theorem acousticContinuousEnergy_conserved {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {ρ β : ℝ → ℝ → ℝ} (hρ_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ ρ q.1 q.2))
    (hβ_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ β q.1 q.2))
    {vx vy p : ℝ → ℝ → ℝ → ℝ} (hsol : IsAcousticWaveSolution Lx Ly ρ β 0 vx vy p)
    (t t₀ : ℝ) :
    acousticContinuousEnergy ρ β Lx Ly vx vy p t =
      acousticContinuousEnergy ρ β Lx Ly vx vy p t₀ := by
  refine is_const_of_deriv_eq_zero (fun τ ↦ ?_) (fun τ ↦ ?_) t t₀
  · exact (acousticContinuousEnergy_hasDerivAt hLx hLy hρ_cd hβ_cd hsol τ).differentiableAt
  · simpa using (acousticContinuousEnergy_hasDerivAt hLx hLy hρ_cd hβ_cd hsol τ).deriv

/-- Concrete non-trivial continuous standing-wave witness on `[0, 2π] × [0, 2π]` with
`ρ = 1`, `β = 1`, solving unforced Eq. (1) with constant nonzero energy `π^2 / 2`. -/
theorem acousticContinuous_standingWave_witness (t : ℝ) :
    let Lx : ℝ := 2 * Real.pi
    let Ly : ℝ := 2 * Real.pi
    let ρ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let β : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let p : ℝ → ℝ → ℝ → ℝ := fun τ x y ↦ Real.cos (Real.sqrt 2 * τ) * Real.sin x * Real.sin y
    let vx : ℝ → ℝ → ℝ → ℝ :=
      fun τ x y ↦ (1 / Real.sqrt 2) * Real.sin (Real.sqrt 2 * τ) * Real.cos x * Real.sin y
    let vy : ℝ → ℝ → ℝ → ℝ :=
      fun τ x y ↦ (1 / Real.sqrt 2) * Real.sin (Real.sqrt 2 * τ) * Real.sin x * Real.cos y
    IsAcousticWaveSolution Lx Ly ρ β 0 vx vy p ∧
      acousticContinuousEnergy ρ β Lx Ly vx vy p t = Real.pi ^ 2 / 2 ∧
      0 < acousticContinuousEnergy ρ β Lx Ly vx vy p t := by
  intro Lx Ly ρ β p vx vy
  have hLx : 0 < Lx := by positivity
  have hLy : 0 < Ly := by positivity
  have hrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hcd_t : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ Real.sqrt 2 * q.1) :=
    contDiff_const.mul contDiff_fst
  have hcd_x : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ q.2.1) := contDiff_fst.comp contDiff_snd
  have hcd_y : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ q.2.2) := contDiff_snd.comp contDiff_snd
  have hvx_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ vx q.1 q.2.1 q.2.2) :=
    ((contDiff_const.mul (Real.contDiff_sin.comp hcd_t)).mul
      (Real.contDiff_cos.comp hcd_x)).mul (Real.contDiff_sin.comp hcd_y)
  have hvy_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ vy q.1 q.2.1 q.2.2) :=
    ((contDiff_const.mul (Real.contDiff_sin.comp hcd_t)).mul
      (Real.contDiff_sin.comp hcd_x)).mul (Real.contDiff_cos.comp hcd_y)
  have hp_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ p q.1 q.2.1 q.2.2) :=
    ((Real.contDiff_cos.comp hcd_t).mul (Real.contDiff_sin.comp hcd_x)).mul
      (Real.contDiff_sin.comp hcd_y)
  have hper : ∀ τ : ℝ, IsPeriodic2D Lx Ly (vx τ) ∧ IsPeriodic2D Lx Ly (vy τ) ∧
      IsPeriodic2D Lx Ly (p τ) := fun τ ↦
    ⟨fun x y ↦ ⟨by simp [vx, Lx, Real.cos_add_two_pi], by simp [vx, Ly, Real.sin_add_two_pi]⟩,
     fun x y ↦ ⟨by simp [vy, Lx, Real.sin_add_two_pi], by simp [vy, Ly, Real.cos_add_two_pi]⟩,
     fun x y ↦ ⟨by simp [p, Lx, Real.sin_add_two_pi], by simp [p, Ly, Real.sin_add_two_pi]⟩⟩
  have hpde : ∀ τ x y : ℝ,
      ρ x y * deriv (fun s ↦ vx s x y) τ = deriv (fun ξ ↦ p τ ξ y) x ∧
      ρ x y * deriv (fun s ↦ vy s x y) τ = deriv (fun η ↦ p τ x η) y ∧
      β x y * deriv (fun s ↦ p s x y) τ =
        deriv (fun ξ ↦ vx τ ξ y) x + deriv (fun η ↦ vy τ x η) y + (0 : ℝ → ℝ → ℝ → ℝ) τ x y := by
    intro τ x y
    have harg : HasDerivAt (fun s ↦ Real.sqrt 2 * s) (Real.sqrt 2) τ := by
      simpa using (hasDerivAt_id τ).const_mul (Real.sqrt 2)
    have hdvx_t : HasDerivAt (fun s ↦ vx s x y)
        ((1 / Real.sqrt 2) * (Real.cos (Real.sqrt 2 * τ) * Real.sqrt 2) *
          Real.cos x * Real.sin y) τ := by
      simpa [vx, mul_assoc] using (((Real.hasDerivAt_sin (Real.sqrt 2 * τ)).comp τ harg).const_mul
        (1 / Real.sqrt 2)).mul_const (Real.cos x * Real.sin y)
    have hdvy_t : HasDerivAt (fun s ↦ vy s x y)
        ((1 / Real.sqrt 2) * (Real.cos (Real.sqrt 2 * τ) * Real.sqrt 2) *
          Real.sin x * Real.cos y) τ := by
      simpa [vy, mul_assoc] using (((Real.hasDerivAt_sin (Real.sqrt 2 * τ)).comp τ harg).const_mul
        (1 / Real.sqrt 2)).mul_const (Real.sin x * Real.cos y)
    have hdp_t : HasDerivAt (fun s ↦ p s x y)
        (-Real.sin (Real.sqrt 2 * τ) * Real.sqrt 2 * Real.sin x * Real.sin y) τ := by
      simpa [p, mul_assoc] using
        ((Real.hasDerivAt_cos (Real.sqrt 2 * τ)).comp τ harg).mul_const (Real.sin x * Real.sin y)
    have hdp_x : HasDerivAt (fun ξ ↦ p τ ξ y)
        (Real.cos (Real.sqrt 2 * τ) * Real.cos x * Real.sin y) x := by
      simpa [p, mul_assoc] using
        ((Real.hasDerivAt_sin x).const_mul (Real.cos (Real.sqrt 2 * τ))).mul_const (Real.sin y)
    have hdp_y : HasDerivAt (fun η ↦ p τ x η)
        (Real.cos (Real.sqrt 2 * τ) * Real.sin x * Real.cos y) y := by
      simpa [p, mul_assoc] using
        (Real.hasDerivAt_sin y).const_mul (Real.cos (Real.sqrt 2 * τ) * Real.sin x)
    have hdvx_x : HasDerivAt (fun ξ ↦ vx τ ξ y)
        ((1 / Real.sqrt 2) * Real.sin (Real.sqrt 2 * τ) * (-Real.sin x) * Real.sin y) x := by
      simpa [vx, mul_assoc] using ((Real.hasDerivAt_cos x).const_mul
        ((1 / Real.sqrt 2) * Real.sin (Real.sqrt 2 * τ))).mul_const (Real.sin y)
    have hdvy_y : HasDerivAt (fun η ↦ vy τ x η)
        ((1 / Real.sqrt 2) * Real.sin (Real.sqrt 2 * τ) * Real.sin x * (-Real.sin y)) y := by
      simpa [vy, mul_assoc] using (Real.hasDerivAt_cos y).const_mul
        ((1 / Real.sqrt 2) * Real.sin (Real.sqrt 2 * τ) * Real.sin x)
    refine ⟨?_, ?_, ?_⟩
    · rw [hdvx_t.deriv, hdp_x.deriv]; simp only [ρ, one_mul]; field_simp
    · rw [hdvy_t.deriv, hdp_y.deriv]; simp only [ρ, one_mul]; field_simp
    · rw [hdp_t.deriv, hdvx_x.deriv, hdvy_y.deriv]
      simp only [β, one_mul, Pi.zero_apply, add_zero]
      field_simp
      rw [Real.sq_sqrt (by norm_num)]
      ring
  have hsol : IsAcousticWaveSolution Lx Ly ρ β 0 vx vy p :=
    ⟨hvx_cd, hvy_cd, hp_cd, fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one,
      fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, hper, hpde⟩
  have hcons := acousticContinuousEnergy_conserved hLx hLy contDiff_const contDiff_const hsol t 0
  have hE0 : acousticContinuousEnergy ρ β Lx Ly vx vy p 0 = Real.pi ^ 2 / 2 := by
    rw [acousticContinuousEnergy_def]
    have hden : ∀ x y : ℝ,
        ρ x y * vx 0 x y ^ 2 + ρ x y * vy 0 x y ^ 2 + β x y * p 0 x y ^ 2 =
          Real.sin x ^ 2 * Real.sin y ^ 2 := fun x y ↦ by simp [ρ, β, vx, vy, p, mul_pow]
    simp_rw [hden, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    have hsin : ∫ x in (0 : ℝ)..2 * Real.pi, Real.sin x ^ 2 = Real.pi := by
      rw [integral_sin_sq]; simp [Real.sin_two_mul]
    rw [show Lx = 2 * Real.pi by rfl, show Ly = 2 * Real.pi by rfl, hsin]
    ring
  have hEt := hcons.trans hE0
  exact ⟨hsol, hEt, hEt ▸ by positivity⟩

end ContinuousAcousticPDE

/-! ### 2. Ricker Wavelet Source and Baseline Simulation Configuration -/

section RickerAndBaseline

/-- Ricker wavelet temporal profile with central frequency `f0` at time `t`:
`(1 - 2 * π^2 * f0^2 * t^2) * exp(-π^2 * f0^2 * t^2)`. -/
noncomputable def rickerWavelet (f0 t : ℝ) : ℝ :=
  (1 - 2 * Real.pi ^ 2 * f0 ^ 2 * t ^ 2) * Real.exp (-(Real.pi ^ 2 * f0 ^ 2 * t ^ 2))

/-- Definitional expansion of `rickerWavelet`. -/
theorem rickerWavelet_def (f0 t : ℝ) :
    rickerWavelet f0 t =
      (1 - 2 * Real.pi ^ 2 * f0 ^ 2 * t ^ 2) * Real.exp (-(Real.pi ^ 2 * f0 ^ 2 * t ^ 2)) := rfl

/-- Value of the Ricker wavelet at `t = 0`: `rickerWavelet f0 0 = 1`. -/
@[simp, grind =]
theorem rickerWavelet_zero (f0 : ℝ) : rickerWavelet f0 0 = 1 := by simp [rickerWavelet_def]

/-- Even symmetry of the Ricker wavelet: `rickerWavelet f0 (-t) = rickerWavelet f0 t`. -/
theorem rickerWavelet_even (f0 t : ℝ) : rickerWavelet f0 (-t) = rickerWavelet f0 t := by
  simp [rickerWavelet_def]

/-- Smoothness of `rickerWavelet f0` for every order `n : WithTop ℕ∞`. -/
theorem rickerWavelet_contDiff (f0 : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (rickerWavelet f0) := by
  have hEq : rickerWavelet f0 = fun t ↦
      (1 - 2 * Real.pi ^ 2 * f0 ^ 2 * t ^ 2) * Real.exp (-(Real.pi ^ 2 * f0 ^ 2 * t ^ 2)) := rfl
  rw [hEq]
  exact (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).mul
    ((contDiff_const.mul (contDiff_id.pow 2)).neg.exp)

/-- Discrete point-source forcing concentrated at grid cell `loc` with profile `profile`. -/
def acousticPointSource {ι : Type*} [DecidableEq ι] (loc : ι) (profile : ℕ → ℝ) (n : ℕ)
    (q : ι) : ℝ :=
  if q = loc then profile n else 0

/-- Definitional expansion of `acousticPointSource`. -/
theorem acousticPointSource_def {ι : Type*} [DecidableEq ι] (loc : ι) (profile : ℕ → ℝ)
    (n : ℕ) (q : ι) :
    acousticPointSource loc profile n q = if q = loc then profile n else 0 := rfl

/-- Evaluation of `acousticPointSource` at the source cell `loc`. -/
@[simp, grind =]
theorem acousticPointSource_self {ι : Type*} [DecidableEq ι] (loc : ι) (profile : ℕ → ℝ)
    (n : ℕ) : acousticPointSource loc profile n loc = profile n := by
  simp [acousticPointSource_def]

/-- Vanishing of `acousticPointSource` away from the source cell `loc`. -/
@[simp]
theorem acousticPointSource_ne {ι : Type*} [DecidableEq ι] {loc q : ι} (hq : q ≠ loc)
    (profile : ℕ → ℝ) (n : ℕ) : acousticPointSource loc profile n q = 0 := by
  simp [acousticPointSource_def, hq]

/-- Baseline number of grid spacings in `x`: `600`. -/
def baselineNx : ℕ := 600
theorem baselineNx_def : baselineNx = 600 := rfl

/-- Baseline number of grid spacings in `y`: `600`. -/
def baselineNy : ℕ := 600
theorem baselineNy_def : baselineNy = 600 := rfl

/-- Baseline number of time steps: `60000`. -/
def baselineNt : ℕ := 60000
theorem baselineNt_def : baselineNt = 60000 := rfl

/-- Baseline Ricker central frequency: `5` Hz. -/
noncomputable def baselineF0 : ℝ := 5
theorem baselineF0_def : baselineF0 = 5 := rfl

/-- Baseline maximal source frequency content: `12.5` Hz. -/
noncomputable def baselineFMax : ℝ := 12.5
theorem baselineFMax_def : baselineFMax = 12.5 := rfl

/-- Baseline points per minimal wavelength: `10`. -/
noncomputable def baselinePpw : ℝ := 10
theorem baselinePpw_def : baselinePpw = 10 := rfl

/-- Baseline point-source cell at one-third of the `600 × 600` grid: `(200, 200)`. -/
def baselineSourceCell : ZMod 600 × ZMod 600 := (200, 200)
theorem baselineSourceCell_def : baselineSourceCell = (200, 200) := rfl

/-- Baseline receiver cell at two-thirds of the `600 × 600` grid: `(400, 400)`. -/
def baselineReceiverCell : ZMod 600 × ZMod 600 := (400, 400)
theorem baselineReceiverCell_def : baselineReceiverCell = (400, 400) := rfl

/-- Consistency of `baselineDx = 1 / 125` with `baselineWaveSpeed / (baselineFMax * baselinePpw)`.
-/
theorem baselineDx_eq_wavelength_div_ppw :
    baselineWaveSpeed / (baselineFMax * baselinePpw) = baselineDx := by
  rw [baselineWaveSpeed_def, baselineFMax_def, baselinePpw_def, baselineDx_def]; norm_num

/-- Distinctness of `baselineSourceCell` and `baselineReceiverCell`. -/
theorem baselineSource_ne_receiver : baselineSourceCell ≠ baselineReceiverCell := by
  rw [baselineSourceCell_def, baselineReceiverCell_def]; decide

/-- Spatial extent of the baseline `600 × 600` simulation domain (`24 / 5 = 4.8` m). -/
theorem baseline_domain_span :
    (baselineNx : ℝ) * baselineDx = 24 / 5 ∧ (baselineNy : ℝ) * baselineDx = 24 / 5 := by
  rw [baselineNx_def, baselineNy_def, baselineDx_def]; norm_num

/-- Total simulated time of the baseline `60000`-step run (`6` s). -/
theorem baseline_time_span : (baselineNt : ℝ) * baselineDt = 6 := by
  rw [baselineNt_def, baselineDt_def]; norm_num

end RickerAndBaseline

/-! ### 3. Discrete 2D Staggered Fourth-Order Acoustic Leapfrog System -/

section DiscreteAcousticLeapfrog

/-- Discrete 2D staggered fourth-order acoustic spatial coupling matrix `G` mapping pressure
on `ZMod Nx × ZMod Ny` to `(D⁺_x p, D⁺_y p)` on `(ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny)`. -/
noncomputable def acousticCouplingMatrix (Nx Ny : ℕ) (hx hy : ℝ) :
    Matrix ((ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny)) (ZMod Nx × ZMod Ny) ℝ :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl p => Matrix.staggered4DiffPlusX Nx Ny hx p c
    | Sum.inr p => Matrix.staggered4DiffPlusY Nx Ny hy p c

/-- Definitional expansion of `acousticCouplingMatrix`. -/
theorem acousticCouplingMatrix_def (Nx Ny : ℕ) (hx hy : ℝ) :
    acousticCouplingMatrix Nx Ny hx hy =
      Matrix.of fun r c ↦ match r with
        | Sum.inl p => Matrix.staggered4DiffPlusX Nx Ny hx p c
        | Sum.inr p => Matrix.staggered4DiffPlusY Nx Ny hy p c := rfl

@[simp, grind =]
theorem acousticCouplingMatrix_apply_inl (Nx Ny : ℕ) (hx hy : ℝ) (p c : ZMod Nx × ZMod Ny) :
    acousticCouplingMatrix Nx Ny hx hy (Sum.inl p) c =
      Matrix.staggered4DiffPlusX Nx Ny hx p c := rfl

@[simp, grind =]
theorem acousticCouplingMatrix_apply_inr (Nx Ny : ℕ) (hx hy : ℝ) (p c : ZMod Nx × ZMod Ny) :
    acousticCouplingMatrix Nx Ny hx hy (Sum.inr p) c =
      Matrix.staggered4DiffPlusY Nx Ny hy p c := rfl

/-- Forward action of `acousticCouplingMatrix`: `G *ᵥ p = Sum.elim (D⁺_x *ᵥ p) (D⁺_y *ᵥ p)`. -/
theorem acousticCouplingMatrix_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (p : ZMod Nx × ZMod Ny → ℝ) :
    acousticCouplingMatrix Nx Ny hx hy *ᵥ p =
      Sum.elim (Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ p)
        (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ p) := by
  ext (q | q) <;> rfl

/-- Adjoint action of `acousticCouplingMatrix`:
`-(Gᵀ *ᵥ Sum.elim vx vy) = D⁻_x *ᵥ vx + D⁻_y *ᵥ vy`. -/
theorem neg_transpose_acousticCouplingMatrix_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (hx hy : ℝ) (vx vy : ZMod Nx × ZMod Ny → ℝ) :
    -((acousticCouplingMatrix Nx Ny hx hy)ᵀ *ᵥ Sum.elim vx vy) =
      Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx +
        Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy := by
  ext q
  simp only [Pi.neg_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.transpose_apply, Sum.elim_inl, Sum.elim_inr, acousticCouplingMatrix_apply_inl,
    acousticCouplingMatrix_apply_inr]
  rw [Matrix.staggered4DiffMinusX_eq_neg_transpose, Matrix.staggered4DiffMinusY_eq_neg_transpose]
  simp only [Matrix.neg_apply, Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Diagonal velocity mass matrix `Matrix.diagonal (Sum.elim ρx ρy)`. -/
noncomputable def acousticMassV (Nx Ny : ℕ) (ρx ρy : ZMod Nx × ZMod Ny → ℝ) :
    Matrix ((ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny))
      ((ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny)) ℝ :=
  Matrix.diagonal (Sum.elim ρx ρy)

theorem acousticMassV_def (Nx Ny : ℕ) (ρx ρy : ZMod Nx × ZMod Ny → ℝ) :
    acousticMassV Nx Ny ρx ρy = Matrix.diagonal (Sum.elim ρx ρy) := rfl

theorem acousticMassV_isSymm (Nx Ny : ℕ) (ρx ρy : ZMod Nx × ZMod Ny → ℝ) :
    (acousticMassV Nx Ny ρx ρy).IsSymm := Matrix.isSymm_diagonal _

theorem acousticMassV_posDef (Nx Ny : ℕ) {ρx ρy : ZMod Nx × ZMod Ny → ℝ}
    (hρx : ∀ q, 0 < ρx q) (hρy : ∀ q, 0 < ρy q) :
    (acousticMassV Nx Ny ρx ρy).PosDef := by
  rw [acousticMassV_def, Matrix.posDef_diagonal_iff]
  rintro (q | q) <;> [exact hρx q; exact hρy q]

/-- Diagonal pressure compressibility mass matrix `Matrix.diagonal β`. -/
noncomputable def acousticMassP (Nx Ny : ℕ) (β : ZMod Nx × ZMod Ny → ℝ) :
    Matrix (ZMod Nx × ZMod Ny) (ZMod Nx × ZMod Ny) ℝ :=
  Matrix.diagonal β

theorem acousticMassP_def (Nx Ny : ℕ) (β : ZMod Nx × ZMod Ny → ℝ) :
    acousticMassP Nx Ny β = Matrix.diagonal β := rfl

theorem acousticMassP_isSymm (Nx Ny : ℕ) (β : ZMod Nx × ZMod Ny → ℝ) :
    (acousticMassP Nx Ny β).IsSymm := Matrix.isSymm_diagonal β

theorem acousticMassP_posDef (Nx Ny : ℕ) {β : ZMod Nx × ZMod Ny → ℝ}
    (hβ : ∀ q, 0 < β q) : (acousticMassP Nx Ny β).PosDef := by
  rw [acousticMassP_def, Matrix.posDef_diagonal_iff]; exact hβ

/-- Explicit inverse compressibility mass matrix `Matrix.diagonal (fun q ↦ (β q)⁻¹)`. -/
noncomputable def acousticMassPInv (Nx Ny : ℕ) (β : ZMod Nx × ZMod Ny → ℝ) :
    Matrix (ZMod Nx × ZMod Ny) (ZMod Nx × ZMod Ny) ℝ :=
  Matrix.diagonal fun q ↦ (β q)⁻¹

theorem acousticMassPInv_def (Nx Ny : ℕ) (β : ZMod Nx × ZMod Ny → ℝ) :
    acousticMassPInv Nx Ny β = Matrix.diagonal fun q ↦ (β q)⁻¹ := rfl

theorem acousticMassPInv_mul_acousticMassP (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {β : ZMod Nx × ZMod Ny → ℝ} (hβ : ∀ q, β q ≠ 0) :
    acousticMassPInv Nx Ny β * acousticMassP Nx Ny β = 1 := by
  rw [acousticMassPInv_def, acousticMassP_def, Matrix.diagonal_mul_diagonal]
  ext p q
  by_cases hpq : p = q
  · subst hpq; simp [inv_mul_cancel₀ (hβ p)]
  · simp [hpq]

/-- Single discrete 2D staggered fourth-order acoustic leapfrog update. -/
noncomputable def acousticLeapfrogStep (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ) (s : ZMod Nx × ZMod Ny → ℝ)
    (vPrev : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ)
    (pCur : ZMod Nx × ZMod Ny → ℝ) :
    ((ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ) × (ZMod Nx × ZMod Ny → ℝ) :=
  NumericalAnalysis.staggeredLeapfrogStep (Sum.elim ρx ρy) β
    (acousticCouplingMatrix Nx Ny hx hy) dt s vPrev pCur

theorem acousticLeapfrogStep_def (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ) (s : ZMod Nx × ZMod Ny → ℝ)
    (vPrev : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ) (pCur : ZMod Nx × ZMod Ny → ℝ) :
    acousticLeapfrogStep Nx Ny ρx ρy β hx hy dt s vPrev pCur =
      NumericalAnalysis.staggeredLeapfrogStep (Sum.elim ρx ρy) β
        (acousticCouplingMatrix Nx Ny hx hy) dt s vPrev pCur := rfl

/-- Multi-step discrete 2D staggered fourth-order acoustic leapfrog trajectory. -/
noncomputable def acousticLeapfrogTraj (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ)
    (s : ℕ → ZMod Nx × ZMod Ny → ℝ)
    (v₀ : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ) (p₀ : ZMod Nx × ZMod Ny → ℝ) :
    ℕ → ((ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ) × (ZMod Nx × ZMod Ny → ℝ) :=
  NumericalAnalysis.staggeredLeapfrogTraj (Sum.elim ρx ρy) β
    (acousticCouplingMatrix Nx Ny hx hy) dt s v₀ p₀

theorem acousticLeapfrogTraj_def (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ)
    (s : ℕ → ZMod Nx × ZMod Ny → ℝ)
    (v₀ : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ) (p₀ : ZMod Nx × ZMod Ny → ℝ) :
    acousticLeapfrogTraj Nx Ny ρx ρy β hx hy dt s v₀ p₀ =
      NumericalAnalysis.staggeredLeapfrogTraj (Sum.elim ρx ρy) β
        (acousticCouplingMatrix Nx Ny hx hy) dt s v₀ p₀ := rfl

@[simp, grind =]
theorem acousticLeapfrogTraj_zero (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ) (s : ℕ → ZMod Nx × ZMod Ny → ℝ)
    (v₀ : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ) (p₀ : ZMod Nx × ZMod Ny → ℝ) :
    acousticLeapfrogTraj Nx Ny ρx ρy β hx hy dt s v₀ p₀ 0 = (v₀, p₀) :=
  NumericalAnalysis.staggeredLeapfrogTraj_zero _ _ _ _ _ _ _

@[simp, grind =]
theorem acousticLeapfrogTraj_succ (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ) (s : ℕ → ZMod Nx × ZMod Ny → ℝ)
    (v₀ : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ) (p₀ : ZMod Nx × ZMod Ny → ℝ)
    (n : ℕ) :
    acousticLeapfrogTraj Nx Ny ρx ρy β hx hy dt s v₀ p₀ (n + 1) =
      acousticLeapfrogStep Nx Ny ρx ρy β hx hy dt (s n)
        (acousticLeapfrogTraj Nx Ny ρx ρy β hx hy dt s v₀ p₀ n).1
        (acousticLeapfrogTraj Nx Ny ρx ρy β hx hy dt s v₀ p₀ n).2 :=
  NumericalAnalysis.staggeredLeapfrogTraj_succ _ _ _ _ _ _ _ n

/-- Verification that `acousticLeapfrogTraj` satisfies
`NumericalAnalysis.IsStaggeredLeapfrogTrajectory`. -/
theorem isStaggeredLeapfrogTrajectory_acousticLeapfrogTraj (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {ρx ρy β : ZMod Nx × ZMod Ny → ℝ}
    (hρx : ∀ q, ρx q ≠ 0) (hρy : ∀ q, ρy q ≠ 0) (hβ : ∀ q, β q ≠ 0)
    (hx hy dt : ℝ) (s : ℕ → ZMod Nx × ZMod Ny → ℝ)
    (v₀ : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ) (p₀ : ZMod Nx × ZMod Ny → ℝ) :
    NumericalAnalysis.IsStaggeredLeapfrogTrajectory
      (acousticMassV Nx Ny ρx ρy) (acousticMassP Nx Ny β)
      (acousticCouplingMatrix Nx Ny hx hy) dt s
      (fun n ↦ (acousticLeapfrogTraj Nx Ny ρx ρy β hx hy dt s v₀ p₀ n).1)
      (fun n ↦ (acousticLeapfrogTraj Nx Ny ρx ρy β hx hy dt s v₀ p₀ n).2) := by
  have hρ : ∀ a : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny), Sum.elim ρx ρy a ≠ 0 := by
    rintro (q | q) <;> [exact hρx q; exact hρy q]
  simpa only [acousticMassV_def, acousticMassP_def, acousticLeapfrogTraj_def] using
    NumericalAnalysis.isStaggeredLeapfrogTrajectory_staggeredLeapfrogTraj
      hρ hβ (acousticCouplingMatrix Nx Ny hx hy) dt s v₀ p₀

/-- Staggered discrete acoustic energy between half-step velocity `v` and consecutive pressure
levels `pCur`, `pNext`. -/
noncomputable def acousticDiscreteEnergy (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ)
    (v : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ)
    (pCur pNext : ZMod Nx × ZMod Ny → ℝ) : ℝ :=
  NumericalAnalysis.staggeredLeapfrogEnergy
    (acousticMassV Nx Ny ρx ρy) (acousticMassP Nx Ny β) v pCur pNext

theorem acousticDiscreteEnergy_def (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ)
    (v : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ)
    (pCur pNext : ZMod Nx × ZMod Ny → ℝ) :
    acousticDiscreteEnergy Nx Ny ρx ρy β v pCur pNext =
      NumericalAnalysis.staggeredLeapfrogEnergy
        (acousticMassV Nx Ny ρx ρy) (acousticMassP Nx Ny β) v pCur pNext := rfl

/-- Physical sum-of-fields expansion of `acousticDiscreteEnergy`:
`(1/2) * (∑ ρx vx^2 + ∑ ρy vy^2 + ∑ β pCur pNext)`. -/
theorem acousticDiscreteEnergy_eq_physical (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ)
    (v : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ)
    (pCur pNext : ZMod Nx × ZMod Ny → ℝ) :
    acousticDiscreteEnergy Nx Ny ρx ρy β v pCur pNext =
      (1 / 2 : ℝ) *
        (∑ q : ZMod Nx × ZMod Ny, ρx q * v (Sum.inl q) ^ 2 +
          ∑ q : ZMod Nx × ZMod Ny, ρy q * v (Sum.inr q) ^ 2 +
          ∑ q : ZMod Nx × ZMod Ny, β q * pCur q * pNext q) := by
  rw [acousticDiscreteEnergy_def, NumericalAnalysis.staggeredLeapfrogEnergy_def,
    acousticMassV_def, acousticMassP_def]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr 1
  have h1 : ∀ q, v (Sum.inl q) * (ρx q * v (Sum.inl q)) = ρx q * v (Sum.inl q) ^ 2 :=
    fun q ↦ by ring
  have h2 : ∀ q, v (Sum.inr q) * (ρy q * v (Sum.inr q)) = ρy q * v (Sum.inr q) ^ 2 :=
    fun q ↦ by ring
  have h3 : ∀ q, pCur q * (β q * pNext q) = β q * pCur q * pNext q := fun q ↦ by ring
  simp_rw [h1, h2, h3]

/-- Forced discrete energy balance along any staggered acoustic leapfrog trajectory. -/
theorem acousticDiscreteEnergy_step_eq (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ) {s : ℕ → ZMod Nx × ZMod Ny → ℝ}
    {v : ℕ → (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ} {p : ℕ → ZMod Nx × ZMod Ny → ℝ}
    (htraj : NumericalAnalysis.IsStaggeredLeapfrogTrajectory
      (acousticMassV Nx Ny ρx ρy) (acousticMassP Nx Ny β)
      (acousticCouplingMatrix Nx Ny hx hy) dt s v p) (n : ℕ) :
    2 * (acousticDiscreteEnergy Nx Ny ρx ρy β (v (n + 2)) (p (n + 1)) (p (n + 2)) -
        acousticDiscreteEnergy Nx Ny ρx ρy β (v (n + 1)) (p n) (p (n + 1))) =
      dt * dotProduct (p (n + 1)) (s (n + 1) + s n) := by
  simp only [acousticDiscreteEnergy_def]
  exact NumericalAnalysis.staggeredLeapfrogEnergy_step_eq_of_traj
    (acousticMassV_isSymm Nx Ny ρx ρy) (acousticMassP_isSymm Nx Ny β)
    (acousticCouplingMatrix Nx Ny hx hy) dt htraj n

/-- Specialization of `acousticDiscreteEnergy_step_eq` to a point source `acousticPointSource`. -/
theorem acousticDiscreteEnergy_pointSource_step_eq (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ)
    (loc : ZMod Nx × ZMod Ny) (profile : ℕ → ℝ)
    {v : ℕ → (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ} {p : ℕ → ZMod Nx × ZMod Ny → ℝ}
    (htraj : NumericalAnalysis.IsStaggeredLeapfrogTrajectory
      (acousticMassV Nx Ny ρx ρy) (acousticMassP Nx Ny β)
      (acousticCouplingMatrix Nx Ny hx hy) dt (acousticPointSource loc profile) v p) (n : ℕ) :
    2 * (acousticDiscreteEnergy Nx Ny ρx ρy β (v (n + 2)) (p (n + 1)) (p (n + 2)) -
        acousticDiscreteEnergy Nx Ny ρx ρy β (v (n + 1)) (p n) (p (n + 1))) =
      dt * (p (n + 1) loc * (profile (n + 1) + profile n)) := by
  rw [acousticDiscreteEnergy_step_eq Nx Ny ρx ρy β hx hy dt htraj n]
  congr 1
  simp [dotProduct, acousticPointSource_def, mul_add, Finset.sum_add_distrib]

/-- Exact discrete acoustic energy conservation for an unforced (`s = 0`) trajectory. -/
theorem acousticDiscreteEnergy_conserved (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ)
    {v : ℕ → (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ} {p : ℕ → ZMod Nx × ZMod Ny → ℝ}
    (htraj : NumericalAnalysis.IsStaggeredLeapfrogTrajectory
      (acousticMassV Nx Ny ρx ρy) (acousticMassP Nx Ny β)
      (acousticCouplingMatrix Nx Ny hx hy) dt (fun _ _ ↦ 0) v p) (n : ℕ) :
    acousticDiscreteEnergy Nx Ny ρx ρy β (v (n + 1)) (p n) (p (n + 1)) =
      acousticDiscreteEnergy Nx Ny ρx ρy β (v 1) (p 0) (p 1) := by
  simp only [acousticDiscreteEnergy_def]
  exact NumericalAnalysis.staggeredLeapfrogEnergy_conserved
    (acousticMassV_isSymm Nx Ny ρx ρy) (acousticMassP_isSymm Nx Ny β)
    (acousticCouplingMatrix Nx Ny hx hy) dt htraj n

/-- Exact discrete acoustic energy conservation after the forcing vanishes (`s k = 0` for `k ≥ n₀`).
-/
theorem acousticDiscreteEnergy_conserved_after (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ) {s : ℕ → ZMod Nx × ZMod Ny → ℝ}
    {v : ℕ → (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ} {p : ℕ → ZMod Nx × ZMod Ny → ℝ}
    (htraj : NumericalAnalysis.IsStaggeredLeapfrogTrajectory
      (acousticMassV Nx Ny ρx ρy) (acousticMassP Nx Ny β)
      (acousticCouplingMatrix Nx Ny hx hy) dt s v p)
    {n₀ : ℕ} (hs : ∀ k, n₀ ≤ k → s k = 0) :
    ∀ n : ℕ, n₀ ≤ n →
      acousticDiscreteEnergy Nx Ny ρx ρy β (v (n + 1)) (p n) (p (n + 1)) =
        acousticDiscreteEnergy Nx Ny ρx ρy β (v (n₀ + 1)) (p n₀) (p (n₀ + 1)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hstep := acousticDiscreteEnergy_step_eq Nx Ny ρx ρy β hx hy dt htraj k
    rw [hs (k + 1) (by omega), hs k hk, add_zero, dotProduct_zero, mul_zero] at hstep
    linarith

end DiscreteAcousticLeapfrog

/-! ### 4. Sharp 2D Acoustic CFL Stability Condition -/

section AcousticCFL

private lemma acoustic_coupling_l2_bound (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] {hx hy : ℝ}
    (hhx : hx ≠ 0) (hhy : hy ≠ 0) (vx vy : ZMod Nx × ZMod Ny → ℝ) :
    ∑ q : ZMod Nx × ZMod Ny,
        ((Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx) q +
          (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy) q) ^ 2 ≤
      (7 / 3 : ℝ) ^ 2 * (hx⁻¹ ^ 2 + hy⁻¹ ^ 2) *
        (∑ q : ZMod Nx × ZMod Ny, vx q ^ 2 + ∑ q : ZMod Nx × ZMod Ny, vy q ^ 2) := by
  set a : ℝ := |hx⁻¹|
  set b : ℝ := |hy⁻¹|
  set dx := Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx
  set dy := Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy
  have ha_pos : 0 < a := abs_pos.mpr (inv_ne_zero hhx)
  have hb_pos : 0 < b := abs_pos.mpr (inv_ne_zero hhy)
  have hpt : ∀ q : ZMod Nx × ZMod Ny,
      a ^ 2 * b ^ 2 * (dx q + dy q) ^ 2 ≤
        (a ^ 2 + b ^ 2) * (b ^ 2 * dx q ^ 2 + a ^ 2 * dy q ^ 2) := fun q ↦ by
    nlinarith [sq_nonneg (b ^ 2 * dx q - a ^ 2 * dy q)]
  have hsum :
      a ^ 2 * b ^ 2 * ∑ q : ZMod Nx × ZMod Ny, (dx q + dy q) ^ 2 ≤
        (a ^ 2 + b ^ 2) *
          (b ^ 2 * ∑ q : ZMod Nx × ZMod Ny, dx q ^ 2 +
            a ^ 2 * ∑ q : ZMod Nx × ZMod Ny, dy q ^ 2) := by
    have hs := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) ↦ hpt q
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
    simpa only [← Finset.mul_sum] using hs
  have hbounds := periodic2D_l2_norm_bounds Nx Ny hx hy vx
  have hbounds_y := periodic2D_l2_norm_bounds Nx Ny hx hy vy
  have hdx : ∑ q : ZMod Nx × ZMod Ny, dx q ^ 2 ≤
      (7 / 3 : ℝ) ^ 2 * a ^ 2 * ∑ q : ZMod Nx × ZMod Ny, vx q ^ 2 := by
    simpa [dx, a, mul_pow] using hbounds.2.2.1
  have hdy : ∑ q : ZMod Nx × ZMod Ny, dy q ^ 2 ≤
      (7 / 3 : ℝ) ^ 2 * b ^ 2 * ∑ q : ZMod Nx × ZMod Ny, vy q ^ 2 := by
    simpa [dy, b, mul_pow] using hbounds_y.2.2.2
  have hrhs :
      (a ^ 2 + b ^ 2) *
          (b ^ 2 * ∑ q : ZMod Nx × ZMod Ny, dx q ^ 2 +
            a ^ 2 * ∑ q : ZMod Nx × ZMod Ny, dy q ^ 2) ≤
        a ^ 2 * b ^ 2 *
          ((7 / 3 : ℝ) ^ 2 * (hx⁻¹ ^ 2 + hy⁻¹ ^ 2) *
            (∑ q : ZMod Nx × ZMod Ny, vx q ^ 2 + ∑ q : ZMod Nx × ZMod Ny, vy q ^ 2)) := by
    have ha2 : a ^ 2 = hx⁻¹ ^ 2 := sq_abs _
    have hb2 : b ^ 2 = hy⁻¹ ^ 2 := sq_abs _
    have hcomb :
        b ^ 2 * ∑ q : ZMod Nx × ZMod Ny, dx q ^ 2 +
            a ^ 2 * ∑ q : ZMod Nx × ZMod Ny, dy q ^ 2 ≤
          a ^ 2 * b ^ 2 * ((7 / 3 : ℝ) ^ 2 *
            (∑ q : ZMod Nx × ZMod Ny, vx q ^ 2 + ∑ q : ZMod Nx × ZMod Ny, vy q ^ 2)) := by
      have hb_dx := mul_le_mul_of_nonneg_left hdx (sq_nonneg b)
      have ha_dy := mul_le_mul_of_nonneg_left hdy (sq_nonneg a)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ a ^ 2 + b ^ 2)
    rw [ha2, hb2] at hmul ⊢
    linarith
  exact le_of_mul_le_mul_left (hsum.trans hrhs)
    (mul_pos (sq_pos_of_pos ha_pos) (sq_pos_of_pos hb_pos))

/-- Sharp 2D acoustic CFL stability theorem: whenever `0 < ρMin ≤ ρx, ρy`, `0 < βMin ≤ β`,
`cMax ^ 2 = (ρMin * βMin)⁻¹`, `hx ≠ 0`, `hy ≠ 0`, and
`(7 / 6) * cMax * |dt| * √(hx⁻¹^2 + hy⁻¹^2) < 1`, both the Schur-complement matrix
`acousticMassV - (dt^2 / 4) • (G * acousticMassPInv * Gᵀ)` and `acousticMassP` are `PosDef`. -/
theorem acoustic_cfl_schur_posDef (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {ρx ρy β : ZMod Nx × ZMod Ny → ℝ} {ρMin βMin cMax hx hy dt : ℝ}
    (hρMin : 0 < ρMin) (hρx : ∀ q, ρMin ≤ ρx q) (hρy : ∀ q, ρMin ≤ ρy q)
    (hβMin : 0 < βMin) (hβ : ∀ q, βMin ≤ β q)
    (hcMax : 0 < cMax) (hcSq : cMax ^ 2 = (ρMin * βMin)⁻¹)
    (hhx : hx ≠ 0) (hhy : hy ≠ 0)
    (hcfl : (7 / 6 : ℝ) * cMax * |dt| * Real.sqrt (hx⁻¹ ^ 2 + hy⁻¹ ^ 2) < 1) :
    let G := acousticCouplingMatrix Nx Ny hx hy
    let Mv := acousticMassV Nx Ny ρx ρy
    let Mp := acousticMassP Nx Ny β
    let MpInv := acousticMassPInv Nx Ny β
    (Mv - (dt ^ 2 / 4 : ℝ) • (G * MpInv * Gᵀ)).PosDef ∧ Mp.PosDef := by
  intro G Mv Mp MpInv
  have hMp : Mp.PosDef := acousticMassP_posDef Nx Ny fun q ↦ lt_of_lt_of_le hβMin (hβ q)
  refine ⟨?_, hMp⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hMpInvSymm : MpInv.IsSymm := Matrix.isSymm_diagonal _
  have hSymm : (Mv - (dt ^ 2 / 4 : ℝ) • (G * MpInv * Gᵀ)).IsSymm := by
    refine Matrix.IsSymm.sub (acousticMassV_isSymm Nx Ny ρx ρy) (Matrix.IsSymm.smul ?_ _)
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hMpInvSymm.eq, Matrix.mul_assoc]
  refine ⟨hSymm, fun v hv ↦ ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  set vx : ZMod Nx × ZMod Ny → ℝ := fun q ↦ v (Sum.inl q)
  set vy : ZMod Nx × ZMod Ny → ℝ := fun q ↦ v (Sum.inr q)
  have hsum_pos : 0 < ∑ q : ZMod Nx × ZMod Ny, vx q ^ 2 + ∑ q : ZMod Nx × ZMod Ny, vy q ^ 2 := by
    have hex : ∃ a, v a ≠ 0 := by
      by_contra h0; push Not at h0; exact hv (funext h0)
    rcases hex with ⟨q | q, hq⟩
    · have h1 : 0 < ∑ r : ZMod Nx × ZMod Ny, vx r ^ 2 :=
        Finset.sum_pos' (fun r _ ↦ sq_nonneg _) ⟨q, Finset.mem_univ q, sq_pos_of_ne_zero hq⟩
      have h2 : 0 ≤ ∑ r : ZMod Nx × ZMod Ny, vy r ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    · have h2 : 0 < ∑ r : ZMod Nx × ZMod Ny, vy r ^ 2 :=
        Finset.sum_pos' (fun r _ ↦ sq_nonneg _) ⟨q, Finset.mem_univ q, sq_pos_of_ne_zero hq⟩
      have h1 : 0 ≤ ∑ r : ZMod Nx × ZMod Ny, vx r ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
  have hMv_ge :
      ρMin * (∑ q : ZMod Nx × ZMod Ny, vx q ^ 2 + ∑ q : ZMod Nx × ZMod Ny, vy q ^ 2) ≤
        dotProduct v (Mv *ᵥ v) := by
    have hmv_eq : dotProduct v (Mv *ᵥ v) =
        ∑ q : ZMod Nx × ZMod Ny, ρx q * vx q ^ 2 +
          ∑ q : ZMod Nx × ZMod Ny, ρy q * vy q ^ 2 := by
      simp only [Mv, acousticMassV_def, dotProduct, Matrix.mulVec_diagonal,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, vx, vy]
      congr 1 <;> refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hmv_eq, mul_add, Finset.mul_sum, Finset.mul_sum]
    exact add_le_add
      (Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right (hρx q) (sq_nonneg _))
      (Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right (hρy q) (sq_nonneg _))
  have hquad_eq :
      dotProduct v ((G * MpInv * Gᵀ) *ᵥ v) =
        ∑ q : ZMod Nx × ZMod Ny, (β q)⁻¹ *
          ((Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx) q +
            (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy) q) ^ 2 := by
    have hGm : (G * MpInv * Gᵀ) *ᵥ v = G *ᵥ (MpInv *ᵥ (Gᵀ *ᵥ v)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hadj : dotProduct (Gᵀ *ᵥ v) (MpInv *ᵥ (Gᵀ *ᵥ v)) =
        dotProduct v (G *ᵥ (MpInv *ᵥ (Gᵀ *ᵥ v))) := by
      rw [Matrix.dotProduct_mulVec v G, Matrix.mulVec_transpose G v]
    have hv_elim : v = Sum.elim vx vy := by ext (q | q) <;> rfl
    have hgt : -(Gᵀ *ᵥ v) = Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx +
        Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy := by
      conv_lhs => rw [hv_elim]
      exact neg_transpose_acousticCouplingMatrix_mulVec Nx Ny hx hy vx vy
    have hneg_quad : dotProduct (Gᵀ *ᵥ v) (MpInv *ᵥ (Gᵀ *ᵥ v)) =
        dotProduct (-(Gᵀ *ᵥ v)) (MpInv *ᵥ (-(Gᵀ *ᵥ v))) := by
      rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    rw [hGm, ← hadj, hneg_quad, hgt]
    simp only [MpInv, acousticMassPInv_def, dotProduct, Matrix.mulVec_diagonal, Pi.add_apply]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hquad_le :
      dotProduct v ((G * MpInv * Gᵀ) *ᵥ v) ≤
        βMin⁻¹ * (7 / 3 : ℝ) ^ 2 * (hx⁻¹ ^ 2 + hy⁻¹ ^ 2) *
          (∑ q : ZMod Nx × ZMod Ny, vx q ^ 2 + ∑ q : ZMod Nx × ZMod Ny, vy q ^ 2) := by
    rw [hquad_eq]
    have h1 :
        ∑ q : ZMod Nx × ZMod Ny, (β q)⁻¹ *
            ((Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx) q +
              (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy) q) ^ 2 ≤
          βMin⁻¹ * ∑ q : ZMod Nx × ZMod Ny,
            ((Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx) q +
              (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy) q) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun q _ ↦
        mul_le_mul_of_nonneg_right (inv_anti₀ hβMin (hβ q)) (sq_nonneg _)
    have h2 := acoustic_coupling_l2_bound Nx Ny hhx hhy vx vy
    exact h1.trans (by
      calc βMin⁻¹ * _ ≤ βMin⁻¹ * ((7 / 3 : ℝ) ^ 2 * (hx⁻¹ ^ 2 + hy⁻¹ ^ 2) *
            (∑ q : ZMod Nx × ZMod Ny, vx q ^ 2 + ∑ q : ZMod Nx × ZMod Ny, vy q ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hβMin.le)
        _ = βMin⁻¹ * (7 / 3 : ℝ) ^ 2 * (hx⁻¹ ^ 2 + hy⁻¹ ^ 2) *
            (∑ q : ZMod Nx × ZMod Ny, vx q ^ 2 + ∑ q : ZMod Nx × ZMod Ny, vy q ^ 2) := by ring)
  have hcfl_sq : (7 / 6 : ℝ) ^ 2 * cMax ^ 2 * dt ^ 2 * (hx⁻¹ ^ 2 + hy⁻¹ ^ 2) < 1 := by
    have hnn : 0 ≤ (7 / 6 : ℝ) * cMax * |dt| * Real.sqrt (hx⁻¹ ^ 2 + hy⁻¹ ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcMax.le) (abs_nonneg _))
        (Real.sqrt_nonneg _)
    have hsq := pow_lt_pow_left₀ hcfl hnn (by norm_num : 2 ≠ 0)
    have hrt : (Real.sqrt (hx⁻¹ ^ 2 + hy⁻¹ ^ 2)) ^ 2 = hx⁻¹ ^ 2 + hy⁻¹ ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [mul_pow, mul_pow, mul_pow, sq_abs, hrt, one_pow] at hsq
    linarith
  have hcfl_rho : (dt ^ 2 / 4 : ℝ) * (βMin⁻¹ * (7 / 3 : ℝ) ^ 2 * (hx⁻¹ ^ 2 + hy⁻¹ ^ 2)) <
      ρMin := by
    have h1 := mul_lt_mul_of_pos_right hcfl_sq hρMin
    have hEq : (7 / 6 : ℝ) ^ 2 * cMax ^ 2 * dt ^ 2 * (hx⁻¹ ^ 2 + hy⁻¹ ^ 2) * ρMin =
        (dt ^ 2 / 4 : ℝ) * (βMin⁻¹ * (7 / 3 : ℝ) ^ 2 * (hx⁻¹ ^ 2 + hy⁻¹ ^ 2)) := by
      rw [hcSq]
      have hρ_ne := hρMin.ne'
      have hβ_ne := hβMin.ne'
      field_simp; ring
    rwa [hEq, one_mul] at h1
  have hdt_quad :
      (dt ^ 2 / 4 : ℝ) * dotProduct v ((G * MpInv * Gᵀ) *ᵥ v) ≤
        ((dt ^ 2 / 4 : ℝ) * (βMin⁻¹ * (7 / 3 : ℝ) ^ 2 * (hx⁻¹ ^ 2 + hy⁻¹ ^ 2))) *
          (∑ q : ZMod Nx × ZMod Ny, vx q ^ 2 + ∑ q : ZMod Nx × ZMod Ny, vy q ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hquad_le (by positivity : 0 ≤ dt ^ 2 / 4)
    linarith
  have hstrict := mul_lt_mul_of_pos_right hcfl_rho hsum_pos
  linarith

/-- Nonnegativity of `acousticDiscreteEnergy` under the sharp 2D acoustic CFL condition. -/
theorem acousticDiscreteEnergy_nonneg_of_cfl (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {ρx ρy β : ZMod Nx × ZMod Ny → ℝ} {ρMin βMin cMax hx hy dt : ℝ}
    (hρMin : 0 < ρMin) (hρx : ∀ q, ρMin ≤ ρx q) (hρy : ∀ q, ρMin ≤ ρy q)
    (hβMin : 0 < βMin) (hβ : ∀ q, βMin ≤ β q)
    (hcMax : 0 < cMax) (hcSq : cMax ^ 2 = (ρMin * βMin)⁻¹)
    (hhx : hx ≠ 0) (hhy : hy ≠ 0)
    (hcfl : (7 / 6 : ℝ) * cMax * |dt| * Real.sqrt (hx⁻¹ ^ 2 + hy⁻¹ ^ 2) < 1)
    {v pCur pNext}
    (hpStep : acousticMassP Nx Ny β *ᵥ (pNext - pCur) =
      dt • (-((acousticCouplingMatrix Nx Ny hx hy)ᵀ *ᵥ v))) :
    0 ≤ acousticDiscreteEnergy Nx Ny ρx ρy β v pCur pNext := by
  have hc := acoustic_cfl_schur_posDef Nx Ny hρMin hρx hρy hβMin hβ hcMax hcSq hhx hhy hcfl
  have hinv := acousticMassPInv_mul_acousticMassP Nx Ny fun q ↦ (lt_of_lt_of_le hβMin (hβ q)).ne'
  rw [acousticDiscreteEnergy_def]
  exact NumericalAnalysis.staggeredLeapfrogEnergy_nonneg_of_cfl hc.1 hc.2 hinv hpStep

/-- Strict positivity of `acousticDiscreteEnergy` for any nonzero state `(v, pMid)` under the
sharp 2D acoustic CFL condition. -/
theorem acousticDiscreteEnergy_pos_of_cfl (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {ρx ρy β : ZMod Nx × ZMod Ny → ℝ} {ρMin βMin cMax hx hy dt : ℝ}
    (hρMin : 0 < ρMin) (hρx : ∀ q, ρMin ≤ ρx q) (hρy : ∀ q, ρMin ≤ ρy q)
    (hβMin : 0 < βMin) (hβ : ∀ q, βMin ≤ β q)
    (hcMax : 0 < cMax) (hcSq : cMax ^ 2 = (ρMin * βMin)⁻¹)
    (hhx : hx ≠ 0) (hhy : hy ≠ 0)
    (hcfl : (7 / 6 : ℝ) * cMax * |dt| * Real.sqrt (hx⁻¹ ^ 2 + hy⁻¹ ^ 2) < 1)
    {v pCur pNext}
    (hpStep : acousticMassP Nx Ny β *ᵥ (pNext - pCur) =
      dt • (-((acousticCouplingMatrix Nx Ny hx hy)ᵀ *ᵥ v)))
    (hne : v ≠ 0 ∨ (1 / 2 : ℝ) • (pCur + pNext) ≠ 0) :
    0 < acousticDiscreteEnergy Nx Ny ρx ρy β v pCur pNext := by
  have hc := acoustic_cfl_schur_posDef Nx Ny hρMin hρx hρy hβMin hβ hcMax hcSq hhx hhy hcfl
  have hinv := acousticMassPInv_mul_acousticMassP Nx Ny fun q ↦ (lt_of_lt_of_le hβMin (hβ q)).ne'
  rw [acousticDiscreteEnergy_def]
  exact NumericalAnalysis.staggeredLeapfrogEnergy_pos_of_cfl hc.1 hc.2 hinv hpStep hne

/-- Verification that the paper's baseline configuration (`N = 600`, `ρ = 1`, `c = 1`,
`dx = dy = 1/125`, `dt = 1e-4`) satisfies the sharp 2D acoustic CFL inequality and yields positive
definite Schur-complement and pressure mass matrices. -/
theorem baseline_cfl_satisfied :
    let G := acousticCouplingMatrix 600 600 baselineDx baselineDx
    let Mv := acousticMassV 600 600 (fun _ ↦ baselineDensity) (fun _ ↦ baselineDensity)
    let Mp := acousticMassP 600 600 (fun _ ↦ 1)
    let MpInv := acousticMassPInv 600 600 (fun _ ↦ 1)
    (7 / 6 : ℝ) * baselineWaveSpeed * |baselineDt| *
        Real.sqrt (baselineDx⁻¹ ^ 2 + baselineDx⁻¹ ^ 2) < 1 ∧
      (Mv - (baselineDt ^ 2 / 4 : ℝ) • (G * MpInv * Gᵀ)).PosDef ∧ Mp.PosDef := by
  intro G Mv Mp MpInv
  have hcfl :
      (7 / 6 : ℝ) * baselineWaveSpeed * |baselineDt| *
        Real.sqrt (baselineDx⁻¹ ^ 2 + baselineDx⁻¹ ^ 2) < 1 := by
    rw [baselineWaveSpeed_def, baselineDt_def, baselineDx_def]
    have hnn : 0 ≤ (7 / 6 : ℝ) * 1 * |(1e-4 : ℝ)| *
        Real.sqrt ((1 / 125 : ℝ)⁻¹ ^ 2 + (1 / 125 : ℝ)⁻¹ ^ 2) := by positivity
    have hsq : ((7 / 6 : ℝ) * 1 * |(1e-4 : ℝ)| *
        Real.sqrt ((1 / 125 : ℝ)⁻¹ ^ 2 + (1 / 125 : ℝ)⁻¹ ^ 2)) ^ 2 < 1 ^ 2 := by
      have hrt : (Real.sqrt ((1 / 125 : ℝ)⁻¹ ^ 2 + (1 / 125 : ℝ)⁻¹ ^ 2)) ^ 2 =
          (1 / 125 : ℝ)⁻¹ ^ 2 + (1 / 125 : ℝ)⁻¹ ^ 2 := Real.sq_sqrt (by positivity)
      rw [mul_pow, mul_pow, mul_pow, sq_abs, hrt]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hdx_ne : baselineDx ≠ 0 := by rw [baselineDx_def]; norm_num
  have hcSq : baselineWaveSpeed ^ 2 = (baselineDensity * (1 : ℝ))⁻¹ := by
    rw [baselineWaveSpeed_def, baselineDensity_def]; norm_num
  have hcPos : 0 < baselineWaveSpeed := by rw [baselineWaveSpeed_def]; norm_num
  have hdPos : 0 < baselineDensity := by rw [baselineDensity_def]; norm_num
  have hpd := acoustic_cfl_schur_posDef 600 600 hdPos (fun _ ↦ le_rfl)
    (fun _ ↦ le_rfl) zero_lt_one (fun _ ↦ le_rfl) hcPos hcSq hdx_ne hdx_ne hcfl
  exact ⟨hcfl, hpd.1, hpd.2⟩

/-- Nonvanishing of the baseline Ricker point source at `t = 0`: the initial impulse equals `1`. -/
theorem baseline_source_nonzero_at_zero :
    acousticPointSource baselineSourceCell
      (fun n ↦ rickerWavelet baselineF0 (n * baselineDt)) 0 baselineSourceCell = 1 := by simp

/-- Baseline Ricker-forced discrete sanity witness on the `600 × 600` grid starting from rest:
exciting the system for `n < M` (`1 ≤ M`) with the baseline Ricker wavelet and turning off the
source for `k ≥ M` produces strictly positive energy after two steps and conserves energy for
all `n ≥ M`. -/
theorem baseline_ricker_step_and_conservation_witness (M : ℕ) (hM : 1 ≤ M) :
    let ρ : ZMod 600 × ZMod 600 → ℝ := fun _ ↦ baselineDensity
    let β : ZMod 600 × ZMod 600 → ℝ := fun _ ↦ 1
    let profile : ℕ → ℝ := fun n ↦ if n < M then rickerWavelet baselineF0 (n * baselineDt) else 0
    let s := acousticPointSource baselineSourceCell profile
    let v₀ : (ZMod 600 × ZMod 600) ⊕ (ZMod 600 × ZMod 600) → ℝ := fun _ ↦ 0
    let p₀ : ZMod 600 × ZMod 600 → ℝ := fun _ ↦ 0
    let traj := acousticLeapfrogTraj 600 600 ρ ρ β baselineDx baselineDx baselineDt s v₀ p₀
    let v := fun n ↦ (traj n).1
    let p := fun n ↦ (traj n).2
    acousticDiscreteEnergy 600 600 ρ ρ β (v 1) (p 0) (p 1) = 0 ∧
      0 < acousticDiscreteEnergy 600 600 ρ ρ β (v 2) (p 1) (p 2) ∧
      (∀ n : ℕ, M ≤ n →
        acousticDiscreteEnergy 600 600 ρ ρ β (v (n + 1)) (p n) (p (n + 1)) =
          acousticDiscreteEnergy 600 600 ρ ρ β (v (M + 1)) (p M) (p (M + 1))) := by
  intro ρ β profile s v₀ p₀ traj v p
  have hρ_ne : ∀ q, ρ q ≠ 0 := fun _ ↦ by dsimp [ρ]; rw [baselineDensity_def]; norm_num
  have hβ_ne : ∀ q, β q ≠ 0 := fun _ ↦ one_ne_zero
  have htraj := isStaggeredLeapfrogTrajectory_acousticLeapfrogTraj 600 600 hρ_ne hρ_ne hβ_ne
    baselineDx baselineDx baselineDt s v₀ p₀
  have hp0 : p₀ = 0 := rfl
  have hv1 : v 1 = 0 := by
    ext (q | q) <;>
    · simp only [v, traj, acousticLeapfrogTraj_succ, acousticLeapfrogStep_def,
        NumericalAnalysis.staggeredLeapfrogStep_def, acousticLeapfrogTraj_zero,
        NumericalAnalysis.staggeredLeapfrogStepV_apply, hp0, Matrix.mulVec_zero]
      simp [v₀]
  have hE0 : acousticDiscreteEnergy 600 600 ρ ρ β (v 1) (p 0) (p 1) = 0 := by
    rw [acousticDiscreteEnergy_eq_physical]
    simp [hv1, p, traj, p₀]
  have hlt0 : 0 < M := hM
  have hp1_loc : p 1 baselineSourceCell = baselineDt := by
    have hs0 : s 0 baselineSourceCell = 1 := by simp [s, profile, hlt0]
    simp only [p, traj, acousticLeapfrogTraj_succ, acousticLeapfrogStep_def,
      NumericalAnalysis.staggeredLeapfrogStep_def, acousticLeapfrogTraj_zero,
      NumericalAnalysis.staggeredLeapfrogStepP_apply, p₀, zero_add]
    have hv1' : NumericalAnalysis.staggeredLeapfrogStepV (Sum.elim ρ ρ)
        (acousticCouplingMatrix 600 600 baselineDx baselineDx) baselineDt v₀ p₀ = 0 := hv1
    have hneg0 : -(0 : ZMod 600 × ZMod 600 → ℝ) baselineSourceCell = 0 := by simp
    rw [hv1', Matrix.mulVec_zero, hneg0, zero_add, hs0]
    simp [β]
  have hprof0 : profile 0 = 1 := by simp [profile, hlt0]
  have hprof1_nonneg : 0 ≤ profile 1 := by
    by_cases h1 : 1 < M
    · simp only [profile, h1, ↓reduceIte, rickerWavelet_def]
      have hexp : 0 ≤ Real.exp (-(Real.pi ^ 2 * baselineF0 ^ 2 * ((1 : ℕ) * baselineDt) ^ 2)) :=
        (Real.exp_pos _).le
      have hlin : 0 ≤ 1 - 2 * Real.pi ^ 2 * baselineF0 ^ 2 * ((1 : ℕ) * baselineDt) ^ 2 := by
        rw [baselineF0_def, baselineDt_def]
        have hpi : Real.pi ≤ 4 := Real.pi_le_four
        nlinarith [sq_nonneg Real.pi, Real.pi_pos]
      exact mul_nonneg hlin hexp
    · simp [profile, h1]
  have hstep0 := acousticDiscreteEnergy_pointSource_step_eq 600 600 ρ ρ β
    baselineDx baselineDx baselineDt baselineSourceCell profile htraj 0
  have hdt_pos : 0 < baselineDt := by rw [baselineDt_def]; norm_num
  have hE1_pos : 0 < acousticDiscreteEnergy 600 600 ρ ρ β (v 2) (p 1) (p 2) := by
    have hstep0' :
        2 * (acousticDiscreteEnergy 600 600 ρ ρ β (v 2) (p 1) (p 2) -
          acousticDiscreteEnergy 600 600 ρ ρ β (v 1) (p 0) (p 1)) =
          baselineDt * (p 1 baselineSourceCell * (profile 1 + profile 0)) := hstep0
    rw [hE0, sub_zero, hp1_loc, hprof0] at hstep0'
    have hrhs : 0 < baselineDt * (baselineDt * (profile 1 + 1)) :=
      mul_pos hdt_pos (mul_pos hdt_pos (by linarith))
    linarith
  have hcons : ∀ n : ℕ, M ≤ n →
      acousticDiscreteEnergy 600 600 ρ ρ β (v (n + 1)) (p n) (p (n + 1)) =
        acousticDiscreteEnergy 600 600 ρ ρ β (v (M + 1)) (p M) (p (M + 1)) := by
    apply acousticDiscreteEnergy_conserved_after 600 600 ρ ρ β
      baselineDx baselineDx baselineDt htraj
    intro k hk
    ext q
    have hnot : ¬ k < M := by omega
    simp [s, profile, hnot, acousticPointSource_def]
  exact ⟨hE0, hE1_pos, hcons⟩

end AcousticCFL

/-! ### 5. Algorithm 1 (`alg_basic`) In-Place vs Temporary-RHS Equivalence -/

section Algorithm1Equivalence

/-- Single step of Algorithm 1 (`alg_basic`): computes temporary right-hand side arrays
`rvx, rvy, rp`, divides by `ρx, ρy, β`, and adds them to `vxPrev, vyPrev, pCur`. -/
noncomputable def acousticAlgBasicStep (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ) (s : ZMod Nx × ZMod Ny → ℝ)
    (vxPrev vyPrev pCur : ZMod Nx × ZMod Ny → ℝ) :
    (ZMod Nx × ZMod Ny → ℝ) × (ZMod Nx × ZMod Ny → ℝ) × (ZMod Nx × ZMod Ny → ℝ) :=
  let rvx : ZMod Nx × ZMod Ny → ℝ := Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ pCur
  let vxNext : ZMod Nx × ZMod Ny → ℝ := fun q ↦ vxPrev q + dt * ((ρx q)⁻¹ * rvx q)
  let rvy : ZMod Nx × ZMod Ny → ℝ := Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ pCur
  let vyNext : ZMod Nx × ZMod Ny → ℝ := fun q ↦ vyPrev q + dt * ((ρy q)⁻¹ * rvy q)
  let rp : ZMod Nx × ZMod Ny → ℝ :=
    Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vxNext +
      Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vyNext + s
  let pNext : ZMod Nx × ZMod Ny → ℝ := fun q ↦ pCur q + dt * ((β q)⁻¹ * rp q)
  (vxNext, vyNext, pNext)

theorem acousticAlgBasicStep_def (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ) (s : ZMod Nx × ZMod Ny → ℝ)
    (vxPrev vyPrev pCur : ZMod Nx × ZMod Ny → ℝ) :
    acousticAlgBasicStep Nx Ny ρx ρy β hx hy dt s vxPrev vyPrev pCur =
      (fun q ↦ vxPrev q + dt * ((ρx q)⁻¹ * (Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ pCur) q),
        fun q ↦ vyPrev q + dt * ((ρy q)⁻¹ * (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ pCur) q),
        fun q ↦ pCur q + dt * ((β q)⁻¹ *
          ((Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ
              fun r ↦ vxPrev r + dt * ((ρx r)⁻¹ *
                (Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ pCur) r)) q +
            (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ
              fun r ↦ vyPrev r + dt * ((ρy r)⁻¹ *
                (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ pCur) r)) q + s q))) := rfl

/-- Multi-step trajectory generated by iterating Algorithm 1 (`acousticAlgBasicStep`). -/
noncomputable def acousticAlgBasicTraj (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ) (s : ℕ → ZMod Nx × ZMod Ny → ℝ)
    (vx₀ vy₀ p₀ : ZMod Nx × ZMod Ny → ℝ) :
    ℕ → (ZMod Nx × ZMod Ny → ℝ) × (ZMod Nx × ZMod Ny → ℝ) × (ZMod Nx × ZMod Ny → ℝ)
  | 0 => (vx₀, vy₀, p₀)
  | n + 1 =>
    let cur := acousticAlgBasicTraj Nx Ny ρx ρy β hx hy dt s vx₀ vy₀ p₀ n
    acousticAlgBasicStep Nx Ny ρx ρy β hx hy dt (s n) cur.1 cur.2.1 cur.2.2

@[simp, grind =]
theorem acousticAlgBasicTraj_zero (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ) (s : ℕ → ZMod Nx × ZMod Ny → ℝ)
    (vx₀ vy₀ p₀ : ZMod Nx × ZMod Ny → ℝ) :
    acousticAlgBasicTraj Nx Ny ρx ρy β hx hy dt s vx₀ vy₀ p₀ 0 = (vx₀, vy₀, p₀) := rfl

@[simp, grind =]
theorem acousticAlgBasicTraj_succ (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ) (s : ℕ → ZMod Nx × ZMod Ny → ℝ)
    (vx₀ vy₀ p₀ : ZMod Nx × ZMod Ny → ℝ) (n : ℕ) :
    acousticAlgBasicTraj Nx Ny ρx ρy β hx hy dt s vx₀ vy₀ p₀ (n + 1) =
      acousticAlgBasicStep Nx Ny ρx ρy β hx hy dt (s n)
        (acousticAlgBasicTraj Nx Ny ρx ρy β hx hy dt s vx₀ vy₀ p₀ n).1
        (acousticAlgBasicTraj Nx Ny ρx ρy β hx hy dt s vx₀ vy₀ p₀ n).2.1
        (acousticAlgBasicTraj Nx Ny ρx ρy β hx hy dt s vx₀ vy₀ p₀ n).2.2 := rfl

/-- Single-step identification of `acousticAlgBasicStep` with
`NumericalAnalysis.staggeredLeapfrogRhsStep`. -/
theorem acousticAlgBasicStep_eq_staggeredLeapfrogRhsStep (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ) (s : ZMod Nx × ZMod Ny → ℝ)
    (vxPrev vyPrev pCur : ZMod Nx × ZMod Ny → ℝ) :
    let step := acousticAlgBasicStep Nx Ny ρx ρy β hx hy dt s vxPrev vyPrev pCur
    (Sum.elim step.1 step.2.1, step.2.2) =
      NumericalAnalysis.staggeredLeapfrogRhsStep (Sum.elim ρx ρy) β
        (acousticCouplingMatrix Nx Ny hx hy) dt s (Sum.elim vxPrev vyPrev) pCur := by
  intro step
  rw [NumericalAnalysis.staggeredLeapfrogRhsStep_def, acousticCouplingMatrix_mulVec]
  have hvEq :
      (fun a : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) ↦
          Sum.elim vxPrev vyPrev a + dt * ((Sum.elim ρx ρy a)⁻¹ *
            Sum.elim (Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ pCur)
              (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ pCur) a)) =
        Sum.elim step.1 step.2.1 := by
    ext (q | q) <;> rfl
  have hgt := congrFun (neg_transpose_acousticCouplingMatrix_mulVec Nx Ny hx hy step.1 step.2.1)
  simp only [Pi.neg_apply, Pi.add_apply] at hgt
  rw [hvEq]
  congr 1
  ext j
  rw [hgt j]
  simp [step, acousticAlgBasicStep_def]

/-- Single-step equivalence between `acousticLeapfrogStep` and Algorithm 1 (`acousticAlgBasicStep`).
-/
theorem acousticLeapfrog_inPlace_eq_rhs (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ) (s : ZMod Nx × ZMod Ny → ℝ)
    (vxPrev vyPrev pCur : ZMod Nx × ZMod Ny → ℝ) :
    let step := acousticAlgBasicStep Nx Ny ρx ρy β hx hy dt s vxPrev vyPrev pCur
    acousticLeapfrogStep Nx Ny ρx ρy β hx hy dt s (Sum.elim vxPrev vyPrev) pCur =
      (Sum.elim step.1 step.2.1, step.2.2) := by
  intro step
  rw [acousticLeapfrogStep_def, NumericalAnalysis.staggeredLeapfrog_inPlace_eq_rhs]
  exact (acousticAlgBasicStep_eq_staggeredLeapfrogRhsStep Nx Ny ρx ρy β hx hy dt s
    vxPrev vyPrev pCur).symm

/-- Multi-step trajectory equivalence between `acousticLeapfrogTraj` and Algorithm 1
(`acousticAlgBasicTraj`). -/
theorem acousticLeapfrog_inPlace_traj_eq (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρx ρy β : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ) (s : ℕ → ZMod Nx × ZMod Ny → ℝ)
    (vx₀ vy₀ p₀ : ZMod Nx × ZMod Ny → ℝ) (n : ℕ) :
    let alg := acousticAlgBasicTraj Nx Ny ρx ρy β hx hy dt s vx₀ vy₀ p₀ n
    acousticLeapfrogTraj Nx Ny ρx ρy β hx hy dt s (Sum.elim vx₀ vy₀) p₀ n =
      (Sum.elim alg.1 alg.2.1, alg.2.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [acousticLeapfrogTraj_succ, acousticAlgBasicTraj_succ, ih]
    exact acousticLeapfrog_inPlace_eq_rhs Nx Ny ρx ρy β hx hy dt (s n) _ _ _

end Algorithm1Equivalence

end Papers.arxiv_2310_00236
