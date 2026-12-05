module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Kozyreff, "Multiple-scale analysis of the simplest large-delay differential equation",
arXiv:2308.12172 (2023), https://arxiv.org/abs/2308.12172v1. Original paper copyright (c) 2023
Gregory Kozyreff, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2308_12172.TwoTimeExpansion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Time Multiple-Scale Calculation and Discussion Equations (Sections 3.2 & 4)

This module formalizes the three-time expansion (`Section 3.2`) and the
discussion equations (`Section 4`) of Gregory Kozyreff,
*Multiple-scale analysis of the simplest large-delay differential equation*
(`arXiv:2308.12172`, `KozySIREV2023pourArxiv.tex`).

## Main declarations

* `Papers.arxiv_2308_12172.threeTimeFast`, `Papers.arxiv_2308_12172.threeTimeMid`: the
  unstrained three-time coordinates `τ = t / T` (note: printed `τ = 1/T` in line 302 of the
  preprint; see `README.md#formalization-notes`), `η = t / T²`, and `z = t / T³`.
* `Papers.arxiv_2308_12172.transport_eq_const_along_char`: the `O(1/T)` transport solvability
  equation `(∂_τ + ∂_η) Y₀ = 0` and its general solution `Y₀(τ, η, z) = Y₀(τ - η, 0, z)` with
  `S = τ - η = (t/T)(1 - 1/T)` (eq. `\label{eq4Y1}`, lines 401–417).
* `Papers.arxiv_2308_12172.threeTimeOrder2_primary_solution`,
  `Papers.arxiv_2308_12172.threeTimeOrder2_secondary_solvability`: the nested solvability
  conditions at `O(T⁻²)` (eqs. `\label{SC:primary}` and `\label{SC:secondary}`, lines 420–437):
  `(∂_τ + ∂_η) Y₁ = (∂_S + (1/2) ∂_S² - ∂_z) Y₀(S, z)` implies
  `Y₁(τ, η, z) = Y₁(S, 0, z) + η * (∂_S + (1/2) ∂_S² - ∂_z) Y₀(S, z)`, whose secular
  non-divergence in `η` forces `∂_z Y₀ - ∂_S Y₀ = (1/2) ∂_S² Y₀`.
* `Papers.arxiv_2308_12172.threeTime_diffusion_change_of_vars`: changing variables to
  `s = S + z = τ - η + z = (t/T)(1 - 1/T + 1/T²)` via `Y₀(S, z) = φ(s, z)` reduces
  `∂_z Y₀ - ∂_S Y₀ = (1/2) ∂_S² Y₀` to `∂_z φ = (1/2) ∂_s² φ` (eq. `\label{threetime:diff}`,
  lines 439–448), matching the strained fast coordinate `strainedFastTime (-1) 1 T t` of
  Section 3.1.
* `Papers.arxiv_2308_12172.SatisfiesMinorskyDDE`,
  `Papers.arxiv_2308_12172.minorsky_linear_exp_iff`: Minorsky's second-order delayed oscillator
  `y''(t) + ε y'(t) + Ω² y(t) = -b y'(t - T) + ε c (y'(t - T))³` (eq. line 532) and its
  linearized characteristic equation.
* `Papers.arxiv_2308_12172.SatisfiesSquareWaveDDE`,
  `Papers.arxiv_2308_12172.squareWave_antiperiodic_plateau_values`: the negative-derivative
  counterexample `-y'(t) + y(t) = y(t - T) + y(t)³` (eq. `\label{counterexample}`, line 538) and
  its square-wave plateau states `y = ± √2` (line 541).

## Source correspondence

* `KozySIREV2023pourArxiv.tex`:
  - eqs. `\label{threetime}`–`\label{threetime:diff}` (lines 298–453):
    `threeTimeFast`, `threeTimeMid`, `threeTimeCoordS`, `threeTimeStrainCoord`,
    `threeTimeCoordS_eq`, `threeTimeStrainCoord_eq_strainedFastTime`, `threeTime_delay_shifts`,
    `threeTime_tau_discrepancy_witness`, `hasDerivAt_threeTimeComp`,
    `transport_eq_const_along_char`, `threeTimeOrder2_primary_solution`,
    `threeTimeOrder2_secondary_solvability`, `threeTime_diffusion_change_of_vars`.
  - Section 4 `\label{sec:discu}` (lines 530–542):
    `SatisfiesMinorskyDDE`, `minorsky_linear_exp_iff`, `SatisfiesSquareWaveDDE`,
    `squareWave_antiperiodic_plateau_values`, `squareWave_plateau_solves_counterexample`,
    `squareWave_not_one_periodic_at_plateau`.

## Formalization Notes

1. On line 302 (eq. `\label{threetime}` context), the preprint writes `τ = 1 / T` instead of
   `τ = t / T` (while eqs. 377, 381, 416, and 440 consistently use `τ = t / T`, since
   `dτ/dt = 1/T`, `τ(t - T) = τ - 1`, and `τ - η + z = (t/T)(1 - 1/T + 1/T²)`).
2. On line 421, the preprint writes `\partial / \partial S^2` (meaning `\partial^2 / \partial S^2`,
   as written in eq. `\label{SC:primary}` on line 426). See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Real Set
open scoped Real

namespace Papers.arxiv_2308_12172

/-! ### 1. Three-time coordinates and nested solvability conditions (§3.2) -/

section ThreeTimeAnalysis

/-- Fast time coordinate `τ = t / T` in the three-time expansion. -/
def threeTimeFast (T t : ℝ) : ℝ := t / T

/-- Intermediate time coordinate `η = t / T²` in the three-time expansion. -/
def threeTimeMid (T t : ℝ) : ℝ := t / T ^ 2

/-- Combined moving coordinate `S = τ - η = (t / T) * (1 - 1 / T)` (line 416). -/
def threeTimeCoordS (T t : ℝ) : ℝ := threeTimeFast T t - threeTimeMid T t

/-- Combined strained coordinate `s = τ - η + z = (t / T) * (1 - 1 / T + 1 / T²)` (line 440). -/
def threeTimeStrainCoord (T t : ℝ) : ℝ := threeTimeCoordS T t + slowTime T t

/-- Exact identity `threeTimeCoordS T t = (t / T) * (1 - 1 / T)` (line 416). -/
theorem threeTimeCoordS_eq (T t : ℝ) :
    threeTimeCoordS T t = (t / T) * (1 - 1 / T) := by
  simp only [threeTimeCoordS, threeTimeFast, threeTimeMid]
  ring

/-- Exact consistency with Section 3.1: `threeTimeStrainCoord T t` equals
`strainedFastTime (-1) 1 T t` (`r = 1`, `a₁ = -1`, `a₂ = 1`, line 440). -/
theorem threeTimeStrainCoord_eq_strainedFastTime (T t : ℝ) :
    threeTimeStrainCoord T t = strainedFastTime (-1) 1 T t := by
  simp only [threeTimeStrainCoord, threeTimeCoordS, threeTimeFast, threeTimeMid,
    slowTime_def, strainedFastTime_def]
  ring

/-- Exact delay shifts `(τ(t - T), η(t - T), z(t - T)) = (τ - 1, η - 1/T, z - 1/T²)` for `T ≠ 0`
(eq. `\label{3-timedelay}`). -/
theorem threeTime_delay_shifts {T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    threeTimeFast T (t - T) = threeTimeFast T t - 1 ∧
    threeTimeMid T (t - T) = threeTimeMid T t - 1 / T ∧
    slowTime T (t - T) = slowTime T t - 1 / T ^ 2 := by
  refine ⟨?_, ?_, slowTime_sub_delay hT t⟩
  · simp only [threeTimeFast]; field_simp [hT]
  · simp only [threeTimeMid]; field_simp [hT]

/-- Concrete counterexample showing `τ = 1 / T` (printed on line 302) fails the chain-rule
derivative `dτ/dt = 1 / T` and delay shift `τ(t - T) = τ(t) - 1` required in lines 377–387,
whereas `τ = t / T` satisfies both. -/
theorem threeTime_tau_discrepancy_witness :
    deriv (fun _ : ℝ ↦ (1 : ℝ) / 2) 0 ≠ 1 / (2 : ℝ) ∧
      ((1 : ℝ) / 2) ≠ ((1 : ℝ) / 2) - 1 := by
  norm_num

/-- Chain-rule derivative for the three-time ansatz `t ↦ Y(τ, η, z)` (line 377):
`d/dt Y(t/T, t/T², t/T³) = (1/T) ∂_τ Y + (1/T²) ∂_η Y + (1/T³) ∂_z Y`. -/
theorem hasDerivAt_threeTimeComp {Y Yτ Yη Yz : ℝ → ℝ → ℝ → ℝ}
    (hY : ∀ τ η z : ℝ,
      HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ Y p.1 p.2.1 p.2.2)
        (Yτ τ η z • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
         Yη τ η z • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
         Yz τ η z • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        (τ, η, z))
    (T t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Y (threeTimeFast T u) (threeTimeMid T u) (slowTime T u))
      ((1 / T) * Yτ (threeTimeFast T t) (threeTimeMid T t) (slowTime T t) +
       (1 / T ^ 2) * Yη (threeTimeFast T t) (threeTimeMid T t) (slowTime T t) +
       (1 / T ^ 3) * Yz (threeTimeFast T t) (threeTimeMid T t) (slowTime T t)) t := by
  have h1 : HasDerivAt (threeTimeFast T) (1 / T) t := by
    have h := (hasDerivAt_id t).div_const T
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp [one_div])
  have h2 : HasDerivAt (threeTimeMid T) (1 / T ^ 2) t := by
    have h := (hasDerivAt_id t).div_const (T ^ 2)
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp [one_div])
  have h3 : HasDerivAt (slowTime T) (1 / T ^ 3) t := hasDerivAt_slowTime T t
  have hpair : HasDerivAt (fun u : ℝ ↦ (threeTimeFast T u, threeTimeMid T u, slowTime T u))
      (1 / T, 1 / T ^ 2, 1 / T ^ 3) t :=
    h1.prodMk (h2.prodMk h3)
  have hcomp := (hY (threeTimeFast T t) (threeTimeMid T t) (slowTime T t)).comp_hasDerivAt t hpair
  refine hcomp.congr_deriv ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, add_apply, smul_apply]
  ring

/-- General solution of the `O(1/T)` transport equation `(∂_τ + ∂_η) Y₀ = 0` (lines 407–413):
along characteristics `τ + θ, η + θ`, `Y₀(τ, η, z) = Y₀(τ - η, 0, z)`. -/
theorem transport_eq_const_along_char {Y₀ Y₀τ Y₀η : ℝ → ℝ → ℝ → ℝ}
    (hY : ∀ τ η z : ℝ,
      HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ Y₀ p.1 p.2.1 p.2.2)
        (Y₀τ τ η z • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
         Y₀η τ η z • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        (τ, η, z))
    (hpde : ∀ τ η z : ℝ, Y₀τ τ η z + Y₀η τ η z = 0)
    (τ η z : ℝ) :
    Y₀ τ η z = Y₀ (τ - η) 0 z := by
  let g : ℝ → ℝ := fun u ↦ Y₀ (τ - η + u) u z
  have hg : ∀ u : ℝ, HasDerivAt g 0 u := fun u ↦ by
    have hpair : HasDerivAt (fun v : ℝ ↦ (τ - η + v, v, z)) (1, 1, 0) u :=
      ((hasDerivAt_id u).const_add (τ - η)).prodMk ((hasDerivAt_id u).prodMk (hasDerivAt_const u z))
    have hcomp := (hY (τ - η + u) u z).comp_hasDerivAt u hpair
    refine hcomp.congr_deriv ?_
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, add_apply, smul_apply]
    linarith [hpde (τ - η + u) u z]
  have hconst : g η = g 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hg u).differentiableAt) (fun u ↦ (hg u).deriv) η 0
  simpa [g] using hconst

/-- General solution of the primary `O(T⁻²)` solvability equation
`(∂_τ + ∂_η) Y₁ = R(τ - η, z)` (eq. `\label{SC:primary}`, lines 425–432):
`Y₁(τ, η, z) = Y₁(τ - η, 0, z) + η * R(τ - η, z)`. -/
theorem threeTimeOrder2_primary_solution {Y₁ Y₁τ Y₁η : ℝ → ℝ → ℝ → ℝ} (R : ℝ → ℝ → ℝ)
    (hY₁ : ∀ τ η z : ℝ,
      HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ Y₁ p.1 p.2.1 p.2.2)
        (Y₁τ τ η z • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
         Y₁η τ η z • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        (τ, η, z))
    (hprimary : ∀ τ η z : ℝ, Y₁τ τ η z + Y₁η τ η z = R (τ - η) z)
    (τ η z : ℝ) :
    Y₁ τ η z = Y₁ (τ - η) 0 z + η * R (τ - η) z := by
  let g : ℝ → ℝ := fun u ↦ Y₁ (τ - η + u) u z - u * R (τ - η) z
  have hg : ∀ u : ℝ, HasDerivAt g 0 u := fun u ↦ by
    have hpair : HasDerivAt (fun v : ℝ ↦ (τ - η + v, v, z)) (1, 1, 0) u :=
      ((hasDerivAt_id u).const_add (τ - η)).prodMk ((hasDerivAt_id u).prodMk (hasDerivAt_const u z))
    have hcomp := (hY₁ (τ - η + u) u z).comp_hasDerivAt u hpair
    have hlin : HasDerivAt (fun v : ℝ ↦ v * R (τ - η) z) (R (τ - η) z) u := by
      simpa using (hasDerivAt_id u).mul_const (R (τ - η) z)
    have hsub := hcomp.sub hlin
    refine hsub.congr_deriv ?_
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, add_apply, smul_apply]
    have hp := hprimary (τ - η + u) u z
    have harg : τ - η + u - u = τ - η := by ring
    rw [harg] at hp
    linarith
  have hconst : g η = g 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hg u).differentiableAt) (fun u ↦ (hg u).deriv) η 0
  simp only [g, add_zero, zero_mul, sub_zero] at hconst
  have : τ - η + η = τ := by ring
  rw [this] at hconst
  linarith

/-- Secondary solvability condition in `η` (eq. `\label{SC:secondary}`, lines 433–437):
if `Y₁(τ, η, z) = Y₁(S, 0, z) + η * (∂_S Y₀ + (1/2) ∂_S² Y₀ - ∂_z Y₀)(S, z)` remains bounded
as `η → ∞` (for fixed `S = τ - η` and `z`), then `∂_z Y₀ - ∂_S Y₀ = (1/2) ∂_S² Y₀`. -/
theorem threeTimeOrder2_secondary_solvability
    (Y₁ : ℝ → ℝ → ℝ → ℝ) (Y₀S Y₀SS Y₀z : ℝ → ℝ → ℝ)
    (hform : ∀ S η z : ℝ,
      Y₁ (S + η) η z = Y₁ S 0 z + η * (Y₀S S z + (1 / 2) * Y₀SS S z - Y₀z S z))
    (hbdd : ∀ S z : ℝ, ∃ M : ℝ, ∀ η : ℝ, 0 ≤ η → |Y₁ (S + η) η z| ≤ M) :
    ∀ S z : ℝ, Y₀z S z - Y₀S S z = (1 / 2) * Y₀SS S z := by
  intro S z
  obtain ⟨M, hM⟩ := hbdd S z
  set R : ℝ := Y₀S S z + (1 / 2) * Y₀SS S z - Y₀z S z
  have hR0 : R = 0 := by
    by_contra hRne
    have hpos : 0 < |R| := abs_pos.mpr hRne
    set η : ℝ := (M + |Y₁ S 0 z| + 1) / |R|
    have hη0 : 0 ≤ η := by
      have : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl)
      positivity
    have hbd := hM η hη0
    rw [hform S η z] at hbd
    have htri : |η * R| ≤ |Y₁ S 0 z + η * R| + |Y₁ S 0 z| := by
      have := abs_sub (Y₁ S 0 z + η * R) (Y₁ S 0 z)
      simpa [add_sub_cancel_left] using this
    have hmul : η * |R| = M + |Y₁ S 0 z| + 1 := by
      dsimp only [η]
      field_simp [hpos.ne']
    rw [abs_mul, abs_of_nonneg hη0] at htri
    linarith
  dsimp only [R] at hR0
  linarith

/-- Change of variables `Y₀(S, z) = φ(S + z, z)` (`s = S + z`, eq. `\label{threetime:diff}`,
lines 439–448): transforms the moving-frame PDE `∂_z Y₀ - ∂_S Y₀ = (1/2) ∂_S² Y₀` into the
pure diffusion equation `∂_z φ(s, z) = (1/2) ∂_s² φ(s, z)`, preserving 1-periodicity. -/
theorem threeTime_diffusion_change_of_vars {Y₀ φ φs φss φz : ℝ → ℝ → ℝ}
    (hlink : ∀ S z : ℝ, Y₀ S z = φ (S + z) z)
    (hφ : ∀ s z : ℝ,
      HasFDerivAt (fun p : ℝ × ℝ ↦ φ p.1 p.2)
        (φs s z • ContinuousLinearMap.fst ℝ ℝ ℝ + φz s z • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (s, z))
    (hφss : ∀ s z : ℝ,
      HasDerivAt (fun u : ℝ ↦ φs u z) (φss s z) s)
    (hY_pde : ∀ S z : ℝ,
      deriv (fun w : ℝ ↦ Y₀ S w) z - deriv (fun U : ℝ ↦ Y₀ U z) S =
        (1 / 2) * deriv (fun U : ℝ ↦ deriv (fun V : ℝ ↦ Y₀ V z) U) S) :
    (∀ s z : ℝ, φz s z = (1 / 2) * φss s z) ∧
      ((∀ τ η z : ℝ, Y₀ (τ - η) z = Y₀ ((τ - 1) - η) z) →
        ∀ s z : ℝ, φ s z = φ (s - 1) z) := by
  have hYz : ∀ S z : ℝ, deriv (fun w : ℝ ↦ Y₀ S w) z = φs (S + z) z + φz (S + z) z := by
    intro S z
    have hpair : HasDerivAt (fun w : ℝ ↦ (S + w, w)) (1, 1) z :=
      ((hasDerivAt_id z).const_add S).prodMk (hasDerivAt_id z)
    have hf : HasFDerivAt (fun p : ℝ × ℝ ↦ φ p.1 p.2)
        (φs (S + z) z • ContinuousLinearMap.fst ℝ ℝ ℝ +
          φz (S + z) z • ContinuousLinearMap.snd ℝ ℝ ℝ) (S + z, z) := hφ (S + z) z
    have hcomp := (hf.comp (f := fun w : ℝ ↦ (S + w, w)) z hpair.hasFDerivAt).hasDerivAt
    have hcomp' : HasDerivAt (fun w : ℝ ↦ Y₀ S w) (φs (S + z) z + φz (S + z) z) z := by
      refine (hcomp.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [hlink S w])).congr_deriv ?_
      simp [smul_eq_mul, add_apply, smul_apply]
    exact hcomp'.deriv
  have hYS : ∀ S z : ℝ, deriv (fun U : ℝ ↦ Y₀ U z) S = φs (S + z) z := by
    intro S z
    have hpair : HasDerivAt (fun U : ℝ ↦ (U + z, z)) (1, 0) S :=
      ((hasDerivAt_id S).add_const z).prodMk (hasDerivAt_const S z)
    have hf := hφ (S + z) z
    have hcomp := hf.comp_hasDerivAt S hpair
    have hcomp' : HasDerivAt (fun U : ℝ ↦ Y₀ U z) (φs (S + z) z) S := by
      refine (hcomp.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun U ↦ by simp [hlink U z])).congr_deriv ?_
      simp [smul_eq_mul, add_apply, smul_apply]
    exact hcomp'.deriv
  have hYSS : ∀ S z : ℝ,
      deriv (fun U : ℝ ↦ deriv (fun V : ℝ ↦ Y₀ V z) U) S = φss (S + z) z := by
    intro S z
    have heq : (fun U : ℝ ↦ deriv (fun V : ℝ ↦ Y₀ V z) U) = fun U : ℝ ↦ φs (U + z) z := by
      ext U; exact hYS U z
    rw [heq]
    have hd : HasDerivAt (fun U : ℝ ↦ φs (U + z) z) (φss (S + z) z) S := by
      have h := (hφss (S + z) z).comp S ((hasDerivAt_id S).add_const z)
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun U ↦ by simp)).congr_deriv
        (by ring)
    exact hd.deriv
  constructor
  · intro s z
    have hpde := hY_pde (s - z) z
    rw [hYz (s - z) z, hYS (s - z) z, hYSS (s - z) z] at hpde
    have harg : s - z + z = s := by ring
    rw [harg] at hpde
    linarith
  · intro hper s z
    have h1 := hper s z z
    rw [hlink (s - z) z, hlink (s - 1 - z) z] at h1
    have ha1 : s - z + z = s := by ring
    have ha2 : s - 1 - z + z = s - 1 := by ring
    rwa [ha1, ha2] at h1

end ThreeTimeAnalysis

/-! ### 2. Discussion equations: Minorsky's equation and square-wave counterexample (§4) -/

section DiscussionEquations

/-- Minorsky's second-order delayed oscillator (eq. line 532):
`y''(t) + ε y'(t) + Ω² y(t) = -b y'(t - T) + ε c (y'(t - T))³`. -/
def SatisfiesMinorskyDDE (ε Ω b c T : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    deriv (deriv y) t + ε * deriv y t + Ω ^ 2 * y t =
      -b * deriv y (t - T) + ε * c * (deriv y (t - T)) ^ 3

/-- Definitional unfolding of `SatisfiesMinorskyDDE`. -/
lemma satisfiesMinorskyDDE_def (ε Ω b c T : ℝ) (y : ℝ → ℝ) :
    SatisfiesMinorskyDDE ε Ω b c T y =
      (∀ t : ℝ, deriv (deriv y) t + ε * deriv y t + Ω ^ 2 * y t =
        -b * deriv y (t - T) + ε * c * (deriv y (t - T)) ^ 3) := rfl

/-- Linearized Minorsky equation (`c = 0`): a real exponential `y(t) = exp(λ t)` solves
`y''(t) + ε y'(t) + Ω² y(t) = -b y'(t - T)` iff `λ² + ε λ + Ω² = -b λ exp(-λ T)`. -/
theorem minorsky_linear_exp_iff (ε Ω b T lam : ℝ) :
    SatisfiesMinorskyDDE ε Ω b 0 T (fun t ↦ Real.exp (lam * t)) ↔
      lam ^ 2 + ε * lam + Ω ^ 2 = -b * lam * Real.exp (-lam * T) := by
  have hd1 : ∀ t : ℝ, deriv (fun u : ℝ ↦ Real.exp (lam * u)) t = lam * Real.exp (lam * t) := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ lam * u) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    simpa [mul_comm] using h1.exp.deriv
  have hd2 : ∀ t : ℝ, deriv (deriv (fun u : ℝ ↦ Real.exp (lam * u))) t =
      lam ^ 2 * Real.exp (lam * t) := by
    intro t
    have heq : deriv (fun u : ℝ ↦ Real.exp (lam * u)) = fun u : ℝ ↦ lam * Real.exp (lam * u) :=
      funext hd1
    rw [heq]
    have h1 : HasDerivAt (fun u : ℝ ↦ lam * u) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    have h2 := h1.exp.const_mul lam
    rw [h2.deriv]
    ring
  rw [satisfiesMinorskyDDE_def]
  constructor
  · intro h
    have h0 := h 0
    rw [hd2 0, hd1 0, hd1 (0 - T)] at h0
    simpa [mul_zero, Real.exp_zero, zero_sub, mul_neg, mul_assoc] using h0
  · intro hchar t
    rw [hd2 t, hd1 t, hd1 (t - T)]
    have hexp : Real.exp (lam * (t - T)) = Real.exp (-lam * T) * Real.exp (lam * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    have hzero : ε * 0 * (lam * (Real.exp (-lam * T) * Real.exp (lam * t))) ^ 3 = 0 := by ring
    rw [hzero, add_zero]
    calc lam ^ 2 * Real.exp (lam * t) + ε * (lam * Real.exp (lam * t)) + Ω ^ 2 * Real.exp (lam * t)
        = (lam ^ 2 + ε * lam + Ω ^ 2) * Real.exp (lam * t) := by ring
      _ = (-b * lam * Real.exp (-lam * T)) * Real.exp (lam * t) := by rw [hchar]
      _ = -b * (lam * (Real.exp (-lam * T) * Real.exp (lam * t))) := by ring

/-- Negative-derivative nonlinear DDE counterexample (eq. `\label{counterexample}`, line 538):
`-y'(t) + y(t) = y(t - T) + y(t)³`. -/
def SatisfiesSquareWaveDDE (T : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, -deriv y t + y t = y (t - T) + (y t) ^ 3

/-- Definitional unfolding of `SatisfiesSquareWaveDDE`. -/
lemma satisfiesSquareWaveDDE_def (T : ℝ) (y : ℝ → ℝ) :
    SatisfiesSquareWaveDDE T y = (∀ t : ℝ, -deriv y t + y t = y (t - T) + (y t) ^ 3) := rfl

/-- Constant-plateau / antiperiodic `2 T`-switching values for eq. `\label{counterexample}`:
if `y` is locally constant (`y' = 0`) and switches sign after delay `T` (`y(t - T) = -y(t)`),
then `-y'(t) + y(t) = y(t - T) + y(t)³` reduces to `y(t)³ = 2 y(t)`, whose nonzero roots are
`y = ± √2` (line 541)! -/
theorem squareWave_antiperiodic_plateau_values {y0 : ℝ} (hy0 : y0 ≠ 0) :
    (0 + y0 = -y0 + y0 ^ 3) ↔ y0 = √2 ∨ y0 = -√2 := by
  have hfact : (-y0 + y0 ^ 3) - y0 = y0 * (y0 ^ 2 - 2) := by ring
  constructor
  · intro h
    have h0 : y0 * (y0 ^ 2 - 2) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with hz | hsq
    · exact absurd hz hy0
    · have h2 : y0 ^ 2 = (√2) ^ 2 := by
        rw [Real.sq_sqrt zero_le_two]
        linarith
      exact sq_eq_sq_iff_eq_or_eq_neg.mp h2
  · rintro (rfl | rfl)
    · have hsq : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      calc (0 : ℝ) + √2 = √2 := by ring
        _ = -√2 + (√2) * ((√2) ^ 2) := by rw [hsq]; ring
        _ = -√2 + (√2) ^ 3 := by ring
    · have hsq : (-√2) ^ 2 = 2 := by rw [neg_sq, Real.sq_sqrt zero_le_two]
      calc (0 : ℝ) + -√2 = -√2 := by ring
        _ = -(-√2) + (-√2) * ((-√2) ^ 2) := by rw [hsq]; ring
        _ = -(-√2) + (-√2) ^ 3 := by ring

/-- Every `2 T`-antiperiodic square wave switching cleanly at `± √2` solves eq.
`\label{counterexample}` away from switching discontinuities. -/
theorem squareWave_plateau_solves_counterexample {T : ℝ} (y : ℝ → ℝ) (t : ℝ)
    (hconst : deriv y t = 0)
    (hanti : y (t - T) = -y t)
    (hval : y t = √2 ∨ y t = -√2) :
    -deriv y t + y t = y (t - T) + (y t) ^ 3 := by
  rw [hconst, neg_zero, zero_add, hanti]
  rcases hval with h | h
  · rw [h]
    have hsq : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    calc √2 = -√2 + √2 * (√2) ^ 2 := by rw [hsq]; ring
      _ = -√2 + (√2) ^ 3 := by ring
  · rw [h]
    have hsq : (-√2) ^ 2 = 2 := by rw [neg_sq, Real.sq_sqrt zero_le_two]
    calc -√2 = -(-√2) + (-√2) * (-√2) ^ 2 := by rw [hsq]; ring
      _ = -(-√2) + (-√2) ^ 3 := by ring

/-- Concrete demonstration that the constant `√2` (or `-√2`) satisfies `y = ±√2` as a non-trivial
fixed plateau state of `y³ = 2 y`, whereas a 1-periodic smooth linear diffusion solution of
`∂_z Y = (1/2) ∂_s² Y` cannot have a uniform non-zero `O(1)` antiperiodic plateau
(`y(t - T) = -y(t)` with `y(t) = √2 ≠ 0` vs `Y(s - 1, z) = Y(s, z)`). -/
theorem squareWave_not_one_periodic_at_plateau {Y : ℝ → ℝ → ℝ}
    (hper : ∀ s z : ℝ, Y (s - 1) z = Y s z) (s z : ℝ)
    (hanti : Y (s - 1) z = -Y s z) :
    Y s z = 0 := by
  have h := hper s z
  linarith

end DiscussionEquations

end Papers.arxiv_2308_12172
