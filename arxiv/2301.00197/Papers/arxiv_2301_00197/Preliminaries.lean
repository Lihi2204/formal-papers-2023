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

public import PaperLib.Analysis.ConservationLaw.DeltaLimit
public import PaperLib.Analysis.ODE.BistableTravelingWave.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Diffusive-Dispersive Elasticity, Shock Admissibility, and Traveling-Wave Reductions

This module formalizes the foundational elasticity PDE, Rankine-Hugoniot jump conditions, Lax and
Wendroff E-condition shock admissibility criteria, the traveling-wave ODE reduction (force,
potential, and mechanical energy), the structural hypotheses for non-genuinely-nonlinear stresses,
their derivation under genuine nonlinearity (`σ'' < 0`), and the explicit benchmark witness
`σ(u) = √u`, `uₗ = 4`, `uᵣ = 5` in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2301_00197.elWaveSpeed1`, `Papers.arxiv_2301_00197.elWaveSpeed2`:
  characteristic wave speeds `∓√(σ'(u))` of the p-system.
* `Papers.arxiv_2301_00197.IsRankineHugoniot`: Rankine-Hugoniot jump conditions and algebraic
  identities (`rh_vel_eq`, `rh_sq_speed`, `rh_iff_vel_and_sq`).
* `Papers.arxiv_2301_00197.IsLaxOneShock`, `Papers.arxiv_2301_00197.IsLaxTwoShock`,
  `Papers.arxiv_2301_00197.IsWendroffETwoShock`,
  `Papers.arxiv_2301_00197.IsWendroffEOneShock`: Lax and Wendroff E-condition admissibility
  predicates, `IsWendroffETwoShock.weakLax`, and `isWendroffETwoShock_iff_nonneg_nonpos`.
* `Papers.arxiv_2301_00197.IsDiffusiveDispersiveElasticitySol`,
  `Papers.arxiv_2301_00197.IsDiffusiveDispersiveElasticitySolOn`,
  `Papers.arxiv_2301_00197.IsElasticityTravelingWave`,
  `Papers.arxiv_2301_00197.elShockWave`: classical diffusive-dispersive elasticity PDE,
  traveling-wave profiles, and limiting Heaviside shock wave.
* `Papers.arxiv_2301_00197.twForce`, `Papers.arxiv_2301_00197.twPotential`,
  `Papers.arxiv_2301_00197.twEnergy`: traveling-wave forcing, potential, mechanical energy,
  dissipation/conservation identities, and bidirectional ODE-to-PDE reductions
  (`isElasticityTravelingWave_of_ode`, `ode_of_isElasticityTravelingWave`).
* `Papers.arxiv_2301_00197.HasLaxTwoShockCond`,
  `Papers.arxiv_2301_00197.HasStrictWendroffE`,
  `Papers.arxiv_2301_00197.HasOuterPotentialBarrier`: structural hypotheses for 2-shocks,
  their implications from genuine nonlinearity (`shock_hypotheses_of_gn`), and the concrete witness
  `sqrtStress_witness`.

## Source correspondence

* Source: `mod-disp.tex` (Section 2, lines 304-570, and benchmark
  parameters at lines 714-780).
* `\eqref{EDD}`, `\eqref{EL}`: `IsDiffusiveDispersiveElasticitySol`, `elWaveSpeed1`,
  `elWaveSpeed2`.
* `\eqref{rh}`, `\eqref{shockspeed}`: `IsRankineHugoniot`, `rh_vel_eq`, `rh_sq_speed`,
  `rh_iff_vel_and_sq`.
* `\eqref{shockL1}`, `\eqref{shockL2}`, `\eqref{shockE}`: `IsLaxOneShock`, `IsLaxTwoShock`,
  `IsWendroffETwoShock`, `IsWendroffEOneShock`, `IsWendroffETwoShock.weakLax`.
* `\eqref{tws}`-`\eqref{eq:enerrel}`: `IsElasticityTravelingWave`, `twForce`, `twPotential`,
  `twEnergy`, `hasDerivAt_twEnergy_along_sol`, `twEnergy_const_of_zero_friction`,
  `sq_deriv_eq_of_zero_friction`, `isElasticityTravelingWave_of_ode`,
  `ode_of_isElasticityTravelingWave`.
* `\eqref{shockL}`, `\eqref{shocksE}`, `\eqref{shockoE}`, `\eqref{HypGN}`:
  `HasLaxTwoShockCond`, `HasStrictWendroffE`, `HasOuterPotentialBarrier`,
  `shock_hypotheses_of_gn`, `sqrtStress_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2301_00197

/-! ### 1. Hyperbolicity, Rankine-Hugoniot, and Shock Admissibility -/

section ShockAdmissibility

/-- First characteristic wave speed `-√(σ'(u))` of the 1D elasticity p-system. -/
def elWaveSpeed1 (σ : ℝ → ℝ) (u : ℝ) : ℝ := -Real.sqrt (deriv σ u)

/-- Defining equation for `elWaveSpeed1`. -/
theorem elWaveSpeed1_def (σ : ℝ → ℝ) :
    elWaveSpeed1 σ = fun u ↦ -Real.sqrt (deriv σ u) := rfl

@[simp, grind =]
theorem elWaveSpeed1_apply (σ : ℝ → ℝ) (u : ℝ) :
    elWaveSpeed1 σ u = -Real.sqrt (deriv σ u) := rfl

/-- Second characteristic wave speed `√(σ'(u))` of the 1D elasticity p-system. -/
def elWaveSpeed2 (σ : ℝ → ℝ) (u : ℝ) : ℝ := Real.sqrt (deriv σ u)

/-- Defining equation for `elWaveSpeed2`. -/
theorem elWaveSpeed2_def (σ : ℝ → ℝ) :
    elWaveSpeed2 σ = fun u ↦ Real.sqrt (deriv σ u) := rfl

@[simp, grind =]
theorem elWaveSpeed2_apply (σ : ℝ → ℝ) (u : ℝ) :
    elWaveSpeed2 σ u = Real.sqrt (deriv σ u) := rfl

/-- Under strict hyperbolicity `σ'(u) > 0`, the two characteristic speeds are strictly ordered. -/
theorem elWaveSpeed1_lt_elWaveSpeed2 {σ : ℝ → ℝ} {u : ℝ} (hσ : 0 < deriv σ u) :
    elWaveSpeed1 σ u < elWaveSpeed2 σ u := by
  have hpos : 0 < Real.sqrt (deriv σ u) := Real.sqrt_pos.mpr hσ
  simp only [elWaveSpeed1_apply, elWaveSpeed2_apply]
  linarith

theorem elWaveSpeed1_sq {σ : ℝ → ℝ} {u : ℝ} (hσ : 0 ≤ deriv σ u) :
    (elWaveSpeed1 σ u) ^ 2 = deriv σ u := by
  simp only [elWaveSpeed1_apply, neg_sq, Real.sq_sqrt hσ]

theorem elWaveSpeed2_sq {σ : ℝ → ℝ} {u : ℝ} (hσ : 0 ≤ deriv σ u) :
    (elWaveSpeed2 σ u) ^ 2 = deriv σ u := by
  simp only [elWaveSpeed2_apply, Real.sq_sqrt hσ]

/-- Rankine-Hugoniot jump relations connecting left state `(uₗ, vₗ)` and right state `(uᵣ, vᵣ)`
with shock speed `s` for the 1D elasticity p-system. -/
def IsRankineHugoniot (σ : ℝ → ℝ) (uₗ vₗ uᵣ vᵣ s : ℝ) : Prop :=
  -s * (uᵣ - uₗ) = vᵣ - vₗ ∧ -s * (vᵣ - vₗ) = σ uᵣ - σ uₗ

/-- Defining equation for `IsRankineHugoniot`. -/
theorem isRankineHugoniot_def (σ : ℝ → ℝ) (uₗ vₗ uᵣ vᵣ s : ℝ) :
    IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s =
      (-s * (uᵣ - uₗ) = vᵣ - vₗ ∧ -s * (vᵣ - vₗ) = σ uᵣ - σ uₗ) := rfl

@[simp, grind =]
theorem isRankineHugoniot_iff {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ s : ℝ} :
    IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s ↔
      -s * (uᵣ - uₗ) = vᵣ - vₗ ∧ -s * (vᵣ - vₗ) = σ uᵣ - σ uₗ := Iff.rfl

/-- Unconditional product form `s² (uᵣ - uₗ) = σ(uᵣ) - σ(uₗ)` of the Rankine-Hugoniot speed
relation. -/
theorem rh_sq_mul_sub {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ s : ℝ}
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) :
    s ^ 2 * (uᵣ - uₗ) = σ uᵣ - σ uₗ := by
  calc s ^ 2 * (uᵣ - uₗ) = -s * (-s * (uᵣ - uₗ)) := by ring
    _ = -s * (vᵣ - vₗ) := by rw [hrh.1]
    _ = σ uᵣ - σ uₗ := hrh.2

/-- Velocity jump relation `vᵣ = vₗ - s (uᵣ - uₗ)` implied by Rankine-Hugoniot. -/
theorem rh_vel_eq {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ s : ℝ}
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) : vᵣ = vₗ - s * (uᵣ - uₗ) := by
  linarith [hrh.1]

/-- Difference form `vᵣ - vₗ = -s (uᵣ - uₗ)` of the first Rankine-Hugoniot equation. -/
theorem rh_vel_sub_eq {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ s : ℝ}
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) : vᵣ - vₗ = -s * (uᵣ - uₗ) := hrh.1.symm

/-- Squared shock speed formula `s² = (σ(uᵣ) - σ(uₗ)) / (uᵣ - uₗ)` for distinct end states. -/
theorem rh_sq_speed {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ s : ℝ}
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hne : uᵣ ≠ uₗ) :
    s ^ 2 = (σ uᵣ - σ uₗ) / (uᵣ - uₗ) :=
  (eq_div_iff (sub_ne_zero.mpr hne)).mpr (rh_sq_mul_sub hrh)

/-- Characterization of Rankine-Hugoniot for distinct strains `uᵣ ≠ uₗ` by the velocity jump and
squared shock speed formula. -/
theorem rh_iff_vel_and_sq {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ s : ℝ} (hne : uᵣ ≠ uₗ) :
    IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s ↔
      vᵣ = vₗ - s * (uᵣ - uₗ) ∧ s ^ 2 = (σ uᵣ - σ uₗ) / (uᵣ - uₗ) := by
  refine ⟨fun h ↦ ⟨rh_vel_eq h, rh_sq_speed h hne⟩, fun ⟨hv, hs⟩ ↦ ?_⟩
  have h1 : -s * (uᵣ - uₗ) = vᵣ - vₗ := by linarith
  have h2 : s ^ 2 * (uᵣ - uₗ) = σ uᵣ - σ uₗ := (eq_div_iff (sub_ne_zero.mpr hne)).mp hs
  refine ⟨h1, ?_⟩
  calc -s * (vᵣ - vₗ) = -s * (-s * (uᵣ - uₗ)) := by rw [h1]
    _ = s ^ 2 * (uᵣ - uₗ) := by ring
    _ = σ uᵣ - σ uₗ := h2

theorem IsRankineHugoniot.symm {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ s : ℝ}
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) : IsRankineHugoniot σ uᵣ vᵣ uₗ vₗ s := by
  constructor <;> linarith [hrh.1, hrh.2]

theorem IsRankineHugoniot.neg_speed {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ s : ℝ}
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) : IsRankineHugoniot σ uₗ (-vₗ) uᵣ (-vᵣ) (-s) := by
  constructor <;> linarith [hrh.1, hrh.2]

/-- Lax admissibility condition for a backward-moving 1-shock (`s < 0`) under hyperbolicity
`σ'(uₗ) > 0`, `σ'(uᵣ) > 0`: `-√(σ'(uᵣ)) < s < -√(σ'(uₗ))`. -/
def IsLaxOneShock (σ : ℝ → ℝ) (uₗ uᵣ s : ℝ) : Prop :=
  s < 0 ∧ 0 < deriv σ uₗ ∧ 0 < deriv σ uᵣ ∧
    -Real.sqrt (deriv σ uᵣ) < s ∧ s < -Real.sqrt (deriv σ uₗ)

/-- Defining equation for `IsLaxOneShock`. -/
theorem isLaxOneShock_def (σ : ℝ → ℝ) (uₗ uᵣ s : ℝ) :
    IsLaxOneShock σ uₗ uᵣ s =
      (s < 0 ∧ 0 < deriv σ uₗ ∧ 0 < deriv σ uᵣ ∧
        -Real.sqrt (deriv σ uᵣ) < s ∧ s < -Real.sqrt (deriv σ uₗ)) := rfl

@[simp, grind =]
theorem isLaxOneShock_iff {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} :
    IsLaxOneShock σ uₗ uᵣ s ↔
      s < 0 ∧ 0 < deriv σ uₗ ∧ 0 < deriv σ uᵣ ∧
        -Real.sqrt (deriv σ uᵣ) < s ∧ s < -Real.sqrt (deriv σ uₗ) := Iff.rfl

theorem isLaxOneShock_iff_waveSpeed1 {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} :
    IsLaxOneShock σ uₗ uᵣ s ↔
      s < 0 ∧ 0 < deriv σ uₗ ∧ 0 < deriv σ uᵣ ∧
        elWaveSpeed1 σ uᵣ < s ∧ s < elWaveSpeed1 σ uₗ := Iff.rfl

/-- Lax admissibility condition for a forward-moving 2-shock (`s > 0`) under hyperbolicity
`σ'(uₗ) > 0`, `σ'(uᵣ) > 0`: `√(σ'(uᵣ)) < s < √(σ'(uₗ))`. -/
def IsLaxTwoShock (σ : ℝ → ℝ) (uₗ uᵣ s : ℝ) : Prop :=
  0 < s ∧ 0 < deriv σ uₗ ∧ 0 < deriv σ uᵣ ∧
    Real.sqrt (deriv σ uᵣ) < s ∧ s < Real.sqrt (deriv σ uₗ)

/-- Defining equation for `IsLaxTwoShock`. -/
theorem isLaxTwoShock_def (σ : ℝ → ℝ) (uₗ uᵣ s : ℝ) :
    IsLaxTwoShock σ uₗ uᵣ s =
      (0 < s ∧ 0 < deriv σ uₗ ∧ 0 < deriv σ uᵣ ∧
        Real.sqrt (deriv σ uᵣ) < s ∧ s < Real.sqrt (deriv σ uₗ)) := rfl

@[simp, grind =]
theorem isLaxTwoShock_iff {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} :
    IsLaxTwoShock σ uₗ uᵣ s ↔
      0 < s ∧ 0 < deriv σ uₗ ∧ 0 < deriv σ uᵣ ∧
        Real.sqrt (deriv σ uᵣ) < s ∧ s < Real.sqrt (deriv σ uₗ) := Iff.rfl

theorem isLaxTwoShock_iff_waveSpeed2 {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} :
    IsLaxTwoShock σ uₗ uᵣ s ↔
      0 < s ∧ 0 < deriv σ uₗ ∧ 0 < deriv σ uᵣ ∧
        elWaveSpeed2 σ uᵣ < s ∧ s < elWaveSpeed2 σ uₗ := Iff.rfl

/-- Symmetry between Lax 1-shocks and Lax 2-shocks under reversing endpoints and negating speed. -/
theorem isLaxOneShock_iff_twoShock_swap {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} :
    IsLaxOneShock σ uₗ uᵣ s ↔ IsLaxTwoShock σ uᵣ uₗ (-s) := by
  simp only [isLaxOneShock_iff, isLaxTwoShock_iff]
  exact ⟨fun ⟨hs, hₗ, hᵣ, h1, h2⟩ ↦ ⟨neg_pos.mpr hs, hᵣ, hₗ, by linarith, by linarith⟩,
    fun ⟨hs, hᵣ, hₗ, h1, h2⟩ ↦ ⟨neg_pos.mp hs, hₗ, hᵣ, by linarith, by linarith⟩⟩

/-- Wendroff E-condition for a forward-moving 2-shock (`s > 0`, `uₗ < uᵣ`): for every
`u ∈ [uₗ, uᵣ]`, the secant slope from `uₗ` is at least `s²` and the secant slope to `uᵣ` is at
most `s²`. -/
def IsWendroffETwoShock (σ : ℝ → ℝ) (uₗ uᵣ s : ℝ) : Prop :=
  0 < s ∧ uₗ < uᵣ ∧ ∀ u ∈ Set.Icc uₗ uᵣ,
    (u ≠ uₗ → s ^ 2 ≤ (σ u - σ uₗ) / (u - uₗ)) ∧ (u ≠ uᵣ → (σ u - σ uᵣ) / (u - uᵣ) ≤ s ^ 2)

/-- Defining equation for `IsWendroffETwoShock`. -/
theorem isWendroffETwoShock_def (σ : ℝ → ℝ) (uₗ uᵣ s : ℝ) :
    IsWendroffETwoShock σ uₗ uᵣ s =
      (0 < s ∧ uₗ < uᵣ ∧ ∀ u ∈ Set.Icc uₗ uᵣ,
        (u ≠ uₗ → s ^ 2 ≤ (σ u - σ uₗ) / (u - uₗ)) ∧
          (u ≠ uᵣ → (σ u - σ uᵣ) / (u - uᵣ) ≤ s ^ 2)) := rfl

@[simp, grind =]
theorem isWendroffETwoShock_iff {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} :
    IsWendroffETwoShock σ uₗ uᵣ s ↔
      0 < s ∧ uₗ < uᵣ ∧ ∀ u ∈ Set.Icc uₗ uᵣ,
        (u ≠ uₗ → s ^ 2 ≤ (σ u - σ uₗ) / (u - uₗ)) ∧
          (u ≠ uᵣ → (σ u - σ uᵣ) / (u - uᵣ) ≤ s ^ 2) := Iff.rfl

/-- Evaluating the Wendroff E-condition at the endpoints yields `s² = (σ(uᵣ) - σ(uₗ))/(uᵣ - uₗ)`.
-/
theorem IsWendroffETwoShock.sq_speed {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ}
    (hE : IsWendroffETwoShock σ uₗ uᵣ s) : s ^ 2 = (σ uᵣ - σ uₗ) / (uᵣ - uₗ) := by
  have h1 := (hE.2.2 uᵣ (right_mem_Icc.mpr hE.2.1.le)).1 hE.2.1.ne'
  have h2 := (hE.2.2 uₗ (left_mem_Icc.mpr hE.2.1.le)).2 hE.2.1.ne
  have hswap : (σ uₗ - σ uᵣ) / (uₗ - uᵣ) = (σ uᵣ - σ uₗ) / (uᵣ - uₗ) := by
    rw [← neg_div_neg_eq]; ring_nf
  exact le_antisymm h1 (hswap ▸ h2)

/-- The Wendroff E-condition for a 2-shock implies the weak Lax inequalities
`√(σ'(uᵣ)) ≤ s ≤ √(σ'(uₗ))` whenever `σ` is differentiable at `uₗ` and `uᵣ`. -/
theorem IsWendroffETwoShock.weakLax {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ}
    (hE : IsWendroffETwoShock σ uₗ uᵣ s)
    (hdₗ : DifferentiableAt ℝ σ uₗ) (hdᵣ : DifferentiableAt ℝ σ uᵣ) :
    Real.sqrt (deriv σ uᵣ) ≤ s ∧ s ≤ Real.sqrt (deriv σ uₗ) := by
  obtain ⟨hs, hlu, hsec⟩ := hE
  have hneBotₗ : (𝓝[Set.Ioo uₗ uᵣ] uₗ).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlu.ne]
    exact left_mem_Icc.mpr hlu.le
  have hneBotᵣ : (𝓝[Set.Ioo uₗ uᵣ] uᵣ).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlu.ne]
    exact right_mem_Icc.mpr hlu.le
  have hslₗ : Tendsto (slope σ uₗ) (𝓝[Set.Ioo uₗ uᵣ] uₗ) (𝓝 (deriv σ uₗ)) :=
    (hasDerivAt_iff_tendsto_slope.mp hdₗ.hasDerivAt).mono_left
      (nhdsWithin_mono uₗ fun _ hu ↦ hu.1.ne')
  have hslᵣ : Tendsto (slope σ uᵣ) (𝓝[Set.Ioo uₗ uᵣ] uᵣ) (𝓝 (deriv σ uᵣ)) :=
    (hasDerivAt_iff_tendsto_slope.mp hdᵣ.hasDerivAt).mono_left
      (nhdsWithin_mono uᵣ fun _ hu ↦ hu.2.ne)
  have hleₗ : s ^ 2 ≤ deriv σ uₗ := ge_of_tendsto hslₗ
    (eventually_of_mem self_mem_nhdsWithin fun u hu ↦ by
      rw [slope_def_field]; exact (hsec u (Ioo_subset_Icc_self hu)).1 hu.1.ne')
  have hleᵣ : deriv σ uᵣ ≤ s ^ 2 := le_of_tendsto hslᵣ
    (eventually_of_mem self_mem_nhdsWithin fun u hu ↦ by
      rw [slope_def_field]; exact (hsec u (Ioo_subset_Icc_self hu)).2 hu.2.ne)
  exact ⟨by simpa [Real.sqrt_sq hs.le] using Real.sqrt_le_sqrt hleᵣ,
    by simpa [Real.sqrt_sq hs.le] using Real.sqrt_le_sqrt hleₗ⟩

/-- Division-free form of `IsWendroffETwoShock` on `[uₗ, uᵣ]`. -/
theorem isWendroffETwoShock_iff_nonneg_nonpos (σ : ℝ → ℝ) (uₗ uᵣ s : ℝ) :
    IsWendroffETwoShock σ uₗ uᵣ s ↔
      0 < s ∧ uₗ < uᵣ ∧ ∀ u ∈ Set.Icc uₗ uᵣ,
        0 ≤ σ u - σ uₗ - s ^ 2 * (u - uₗ) ∧ σ uᵣ - σ u - s ^ 2 * (uᵣ - u) ≤ 0 := by
  have hswap : ∀ u, (σ u - σ uᵣ) / (u - uᵣ) = (σ uᵣ - σ u) / (uᵣ - u) := fun u ↦ by
    rw [← neg_div_neg_eq]; ring_nf
  refine ⟨fun ⟨hs, hlu, hsec⟩ ↦ ⟨hs, hlu, fun u hu ↦ ⟨?_, ?_⟩⟩,
    fun ⟨hs, hlu, hnn⟩ ↦ ⟨hs, hlu, fun u hu ↦ ⟨fun hne ↦ ?_, fun hne ↦ ?_⟩⟩⟩
  · rcases eq_or_lt_of_le hu.1 with rfl | hlt
    · simp
    · linarith [(le_div_iff₀ (sub_pos.mpr hlt)).mp ((hsec u hu).1 hlt.ne')]
  · rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · simp
    · have h2 := (hsec u hu).2 hlt.ne
      rw [hswap] at h2
      linarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp h2]
  · exact (le_div_iff₀ (sub_pos.mpr (lt_of_le_of_ne hu.1 hne.symm))).mpr
      (by linarith [(hnn u hu).1])
  · rw [hswap]
    exact (div_le_iff₀ (sub_pos.mpr (lt_of_le_of_ne hu.2 hne))).mpr
      (by linarith [(hnn u hu).2])

/-- Wendroff E-condition for a backward-moving 1-shock (`s < 0`, `uᵣ < uₗ`), obtained by reversing
the secant inequalities of `IsWendroffETwoShock` on `[uᵣ, uₗ]`. -/
def IsWendroffEOneShock (σ : ℝ → ℝ) (uₗ uᵣ s : ℝ) : Prop :=
  s < 0 ∧ uᵣ < uₗ ∧ ∀ u ∈ Set.Icc uᵣ uₗ,
    (u ≠ uₗ → (σ u - σ uₗ) / (u - uₗ) ≤ s ^ 2) ∧ (u ≠ uᵣ → s ^ 2 ≤ (σ u - σ uᵣ) / (u - uᵣ))

/-- Defining equation for `IsWendroffEOneShock`. -/
theorem isWendroffEOneShock_def (σ : ℝ → ℝ) (uₗ uᵣ s : ℝ) :
    IsWendroffEOneShock σ uₗ uᵣ s =
      (s < 0 ∧ uᵣ < uₗ ∧ ∀ u ∈ Set.Icc uᵣ uₗ,
        (u ≠ uₗ → (σ u - σ uₗ) / (u - uₗ) ≤ s ^ 2) ∧
          (u ≠ uᵣ → s ^ 2 ≤ (σ u - σ uᵣ) / (u - uᵣ))) := rfl

@[simp, grind =]
theorem isWendroffEOneShock_iff {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} :
    IsWendroffEOneShock σ uₗ uᵣ s ↔
      s < 0 ∧ uᵣ < uₗ ∧ ∀ u ∈ Set.Icc uᵣ uₗ,
        (u ≠ uₗ → (σ u - σ uₗ) / (u - uₗ) ≤ s ^ 2) ∧
          (u ≠ uᵣ → s ^ 2 ≤ (σ u - σ uᵣ) / (u - uᵣ)) := Iff.rfl

/-- Symmetry between Wendroff E 1-shocks and 2-shocks under swapping endpoints and negating speed.
-/
theorem isWendroffEOneShock_iff_twoShock_swap {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} :
    IsWendroffEOneShock σ uₗ uᵣ s ↔ IsWendroffETwoShock σ uᵣ uₗ (-s) := by
  simp only [isWendroffEOneShock_iff, isWendroffETwoShock_iff, neg_sq, neg_pos]
  exact ⟨fun ⟨hs, hul, h⟩ ↦ ⟨hs, hul, fun u hu ↦ ⟨(h u hu).2, (h u hu).1⟩⟩,
    fun ⟨hs, hul, h⟩ ↦ ⟨hs, hul, fun u hu ↦ ⟨(h u hu).2, (h u hu).1⟩⟩⟩

/-- The Wendroff E-condition for a 1-shock implies the weak Lax inequalities
`-√(σ'(uᵣ)) ≤ s ≤ -√(σ'(uₗ))` whenever `σ` is differentiable at `uₗ` and `uᵣ`. -/
theorem IsWendroffEOneShock.weakLax {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ}
    (hE : IsWendroffEOneShock σ uₗ uᵣ s)
    (hdₗ : DifferentiableAt ℝ σ uₗ) (hdᵣ : DifferentiableAt ℝ σ uᵣ) :
    -Real.sqrt (deriv σ uᵣ) ≤ s ∧ s ≤ -Real.sqrt (deriv σ uₗ) := by
  have h2 := (isWendroffEOneShock_iff_twoShock_swap.mp hE).weakLax hdᵣ hdₗ
  exact ⟨by linarith [h2.2], by linarith [h2.1]⟩

end ShockAdmissibility

/-! ### 2. Diffusive-Dispersive Elasticity PDE and Traveling Waves -/

section ElasticityPDE

/-- Pointwise classical solution predicate at `(t, x)` for the diffusive-dispersive elasticity
system `u_t = v_x`, `v_t = (σ ∘ u)_x + ε v_{xx} - δ u_{xxx}`. -/
def IsDiffusiveDispersiveElasticitySolAt (σ : ℝ → ℝ) (ε δ : ℝ)
    (u v : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  HasDerivAt (fun τ ↦ u τ x) (deriv (v t) x) t ∧
    HasDerivAt (v t) (deriv (v t) x) x ∧
    HasDerivAt (deriv (v t)) (deriv (deriv (v t)) x) x ∧
    HasDerivAt (u t) (deriv (u t) x) x ∧
    HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x ∧
    HasDerivAt (deriv (deriv (u t))) (deriv (deriv (deriv (u t))) x) x ∧
    HasDerivAt (fun y ↦ σ (u t y)) (deriv (fun y ↦ σ (u t y)) x) x ∧
    HasDerivAt (fun τ ↦ v τ x) (deriv (fun y ↦ σ (u t y)) x + ε * deriv (deriv (v t)) x -
      δ * deriv (deriv (deriv (u t))) x) t

/-- Defining equation for `IsDiffusiveDispersiveElasticitySolAt`. -/
theorem isDiffusiveDispersiveElasticitySolAt_def (σ : ℝ → ℝ) (ε δ : ℝ)
    (u v : ℝ → ℝ → ℝ) (t x : ℝ) :
    IsDiffusiveDispersiveElasticitySolAt σ ε δ u v t x =
      (HasDerivAt (fun τ ↦ u τ x) (deriv (v t) x) t ∧
        HasDerivAt (v t) (deriv (v t) x) x ∧
        HasDerivAt (deriv (v t)) (deriv (deriv (v t)) x) x ∧
        HasDerivAt (u t) (deriv (u t) x) x ∧
        HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x ∧
        HasDerivAt (deriv (deriv (u t))) (deriv (deriv (deriv (u t))) x) x ∧
        HasDerivAt (fun y ↦ σ (u t y)) (deriv (fun y ↦ σ (u t y)) x) x ∧
        HasDerivAt (fun τ ↦ v τ x) (deriv (fun y ↦ σ (u t y)) x + ε * deriv (deriv (v t)) x -
          δ * deriv (deriv (deriv (u t))) x) t) := rfl

@[simp, grind =]
theorem isDiffusiveDispersiveElasticitySolAt_iff {σ : ℝ → ℝ} {ε δ : ℝ}
    {u v : ℝ → ℝ → ℝ} {t x : ℝ} :
    IsDiffusiveDispersiveElasticitySolAt σ ε δ u v t x ↔
      HasDerivAt (fun τ ↦ u τ x) (deriv (v t) x) t ∧
        HasDerivAt (v t) (deriv (v t) x) x ∧
        HasDerivAt (deriv (v t)) (deriv (deriv (v t)) x) x ∧
        HasDerivAt (u t) (deriv (u t) x) x ∧
        HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x ∧
        HasDerivAt (deriv (deriv (u t))) (deriv (deriv (deriv (u t))) x) x ∧
        HasDerivAt (fun y ↦ σ (u t y)) (deriv (fun y ↦ σ (u t y)) x) x ∧
        HasDerivAt (fun τ ↦ v τ x) (deriv (fun y ↦ σ (u t y)) x + ε * deriv (deriv (v t)) x -
          δ * deriv (deriv (deriv (u t))) x) t := Iff.rfl

/-- Classical solution predicate for the diffusive-dispersive elasticity system on `ℝ × ℝ`. -/
def IsDiffusiveDispersiveElasticitySol (σ : ℝ → ℝ) (ε δ : ℝ)
    (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x : ℝ, IsDiffusiveDispersiveElasticitySolAt σ ε δ u v t x

/-- Defining equation for `IsDiffusiveDispersiveElasticitySol`. -/
theorem isDiffusiveDispersiveElasticitySol_def (σ : ℝ → ℝ) (ε δ : ℝ)
    (u v : ℝ → ℝ → ℝ) :
    IsDiffusiveDispersiveElasticitySol σ ε δ u v =
      (∀ t x : ℝ, IsDiffusiveDispersiveElasticitySolAt σ ε δ u v t x) := rfl

@[simp, grind =]
theorem isDiffusiveDispersiveElasticitySol_iff {σ : ℝ → ℝ} {ε δ : ℝ}
    {u v : ℝ → ℝ → ℝ} :
    IsDiffusiveDispersiveElasticitySol σ ε δ u v ↔
      ∀ t x : ℝ, IsDiffusiveDispersiveElasticitySolAt σ ε δ u v t x := Iff.rfl

/-- Classical solution predicate for the diffusive-dispersive elasticity system restricted to a
spacetime subset `S ⊆ ℝ × ℝ` (in particular `(0, ∞) × ℝ`). -/
def IsDiffusiveDispersiveElasticitySolOn (σ : ℝ → ℝ) (ε δ : ℝ)
    (u v : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, IsDiffusiveDispersiveElasticitySolAt σ ε δ u v p.1 p.2

/-- Defining equation for `IsDiffusiveDispersiveElasticitySolOn`. -/
theorem isDiffusiveDispersiveElasticitySolOn_def (σ : ℝ → ℝ) (ε δ : ℝ)
    (u v : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    IsDiffusiveDispersiveElasticitySolOn σ ε δ u v S =
      (∀ p ∈ S, IsDiffusiveDispersiveElasticitySolAt σ ε δ u v p.1 p.2) := rfl

@[simp, grind =]
theorem isDiffusiveDispersiveElasticitySolOn_iff {σ : ℝ → ℝ} {ε δ : ℝ}
    {u v : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} :
    IsDiffusiveDispersiveElasticitySolOn σ ε δ u v S ↔
      ∀ p ∈ S, IsDiffusiveDispersiveElasticitySolAt σ ε δ u v p.1 p.2 := Iff.rfl

theorem isDiffusiveDispersiveElasticitySolOn_univ_iff {σ : ℝ → ℝ} {ε δ : ℝ}
    {u v : ℝ → ℝ → ℝ} :
    IsDiffusiveDispersiveElasticitySolOn σ ε δ u v Set.univ ↔
      IsDiffusiveDispersiveElasticitySol σ ε δ u v := by
  simp [IsDiffusiveDispersiveElasticitySolOn, IsDiffusiveDispersiveElasticitySol]

theorem IsDiffusiveDispersiveElasticitySol.on {σ : ℝ → ℝ} {ε δ : ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffusiveDispersiveElasticitySol σ ε δ u v) (S : Set (ℝ × ℝ)) :
    IsDiffusiveDispersiveElasticitySolOn σ ε δ u v S := fun p _ ↦ h p.1 p.2

theorem IsDiffusiveDispersiveElasticitySol.on_Ioi {σ : ℝ → ℝ} {ε δ : ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffusiveDispersiveElasticitySol σ ε δ u v) :
    IsDiffusiveDispersiveElasticitySolOn σ ε δ u v (Set.Ioi 0 ×ˢ Set.univ) :=
  h.on (Set.Ioi 0 ×ˢ Set.univ)

theorem IsDiffusiveDispersiveElasticitySolOn.mono {σ : ℝ → ℝ} {ε δ : ℝ} {u v : ℝ → ℝ → ℝ}
    {S T : Set (ℝ × ℝ)} (h : IsDiffusiveDispersiveElasticitySolOn σ ε δ u v T) (hST : S ⊆ T) :
    IsDiffusiveDispersiveElasticitySolOn σ ε δ u v S := fun p hp ↦ h p (hST hp)

/-- Traveling-wave solution `(u(τ), v(τ))` in the dispersive coordinate `τ = (x - s t) / √δ`
connecting `(uₗ, vₗ)` at `-∞` to `(uᵣ, vᵣ)` at `+∞` with vanishing far-field derivatives. -/
def IsElasticityTravelingWave (σ : ℝ → ℝ) (ε δ s uₗ vₗ uᵣ vᵣ : ℝ) (u v : ℝ → ℝ) : Prop :=
  0 < ε ∧ 0 < δ ∧
    IsDiffusiveDispersiveElasticitySol σ ε δ
      (fun t x ↦ u ((x - s * t) / Real.sqrt δ))
      (fun t x ↦ v ((x - s * t) / Real.sqrt δ)) ∧
    Tendsto u atBot (𝓝 uₗ) ∧ Tendsto u atTop (𝓝 uᵣ) ∧
    Tendsto v atBot (𝓝 vₗ) ∧ Tendsto v atTop (𝓝 vᵣ) ∧
    Tendsto (deriv v) atBot (𝓝 0) ∧ Tendsto (deriv v) atTop (𝓝 0) ∧
    Tendsto (deriv (deriv u)) atBot (𝓝 0) ∧ Tendsto (deriv (deriv u)) atTop (𝓝 0)

/-- Defining equation for `IsElasticityTravelingWave`. -/
theorem isElasticityTravelingWave_def (σ : ℝ → ℝ) (ε δ s uₗ vₗ uᵣ vᵣ : ℝ) (u v : ℝ → ℝ) :
    IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u v =
      (0 < ε ∧ 0 < δ ∧
        IsDiffusiveDispersiveElasticitySol σ ε δ
          (fun t x ↦ u ((x - s * t) / Real.sqrt δ))
          (fun t x ↦ v ((x - s * t) / Real.sqrt δ)) ∧
        Tendsto u atBot (𝓝 uₗ) ∧ Tendsto u atTop (𝓝 uᵣ) ∧
        Tendsto v atBot (𝓝 vₗ) ∧ Tendsto v atTop (𝓝 vᵣ) ∧
        Tendsto (deriv v) atBot (𝓝 0) ∧ Tendsto (deriv v) atTop (𝓝 0) ∧
        Tendsto (deriv (deriv u)) atBot (𝓝 0) ∧ Tendsto (deriv (deriv u)) atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem isElasticityTravelingWave_iff {σ : ℝ → ℝ} {ε δ s uₗ vₗ uᵣ vᵣ : ℝ} {u v : ℝ → ℝ} :
    IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u v ↔
      0 < ε ∧ 0 < δ ∧
        IsDiffusiveDispersiveElasticitySol σ ε δ
          (fun t x ↦ u ((x - s * t) / Real.sqrt δ))
          (fun t x ↦ v ((x - s * t) / Real.sqrt δ)) ∧
        Tendsto u atBot (𝓝 uₗ) ∧ Tendsto u atTop (𝓝 uᵣ) ∧
        Tendsto v atBot (𝓝 vₗ) ∧ Tendsto v atTop (𝓝 vᵣ) ∧
        Tendsto (deriv v) atBot (𝓝 0) ∧ Tendsto (deriv v) atTop (𝓝 0) ∧
        Tendsto (deriv (deriv u)) atBot (𝓝 0) ∧ Tendsto (deriv (deriv u)) atTop (𝓝 0) := Iff.rfl

private lemma deriv_add_const_fn (f : ℝ → ℝ) (a : ℝ) :
    deriv (fun τ ↦ f (τ + a)) = fun τ ↦ deriv f (τ + a) :=
  funext fun τ ↦ _root_.deriv_comp_add_const f a τ

private lemma solAt_translate_x {σ : ℝ → ℝ} {ε δ : ℝ} {U V : ℝ → ℝ → ℝ} {a t x : ℝ}
    (h : IsDiffusiveDispersiveElasticitySolAt σ ε δ U V t (x + a)) :
    IsDiffusiveDispersiveElasticitySolAt σ ε δ
      (fun t' x' ↦ U t' (x' + a)) (fun t' x' ↦ V t' (x' + a)) t x := by
  rcases h with ⟨hUt, hVx, hVxx, hUx, hUxx, hUxxx, hσx, hVt⟩
  have hdV : deriv (fun y ↦ V t (y + a)) = fun y ↦ deriv (V t) (y + a) :=
    deriv_add_const_fn (V t) a
  have hdU : deriv (fun y ↦ U t (y + a)) = fun y ↦ deriv (U t) (y + a) :=
    deriv_add_const_fn (U t) a
  have hddV : deriv (fun y ↦ deriv (V t) (y + a)) = fun y ↦ deriv (deriv (V t)) (y + a) :=
    deriv_add_const_fn (deriv (V t)) a
  have hddU : deriv (fun y ↦ deriv (U t) (y + a)) = fun y ↦ deriv (deriv (U t)) (y + a) :=
    deriv_add_const_fn (deriv (U t)) a
  have hdddU :
      deriv (fun y ↦ deriv (deriv (U t)) (y + a)) = fun y ↦ deriv (deriv (deriv (U t))) (y + a) :=
    deriv_add_const_fn (deriv (deriv (U t))) a
  have hdσ : deriv (fun y ↦ σ (U t (y + a))) = fun y ↦ deriv (fun y ↦ σ (U t y)) (y + a) :=
    deriv_add_const_fn (fun y ↦ σ (U t y)) a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hdV] using hUt
  · rw [hdV]; exact (hVx.comp x ((hasDerivAt_id x).add_const a)).congr_deriv (by ring)
  · rw [hdV, hddV]
    exact (hVxx.comp x ((hasDerivAt_id x).add_const a)).congr_deriv (by ring)
  · rw [hdU]; exact (hUx.comp x ((hasDerivAt_id x).add_const a)).congr_deriv (by ring)
  · rw [hdU, hddU]
    exact (hUxx.comp x ((hasDerivAt_id x).add_const a)).congr_deriv (by ring)
  · rw [hdU, hddU, hdddU]
    exact (hUxxx.comp x ((hasDerivAt_id x).add_const a)).congr_deriv (by ring)
  · rw [hdσ]
    exact (hσx.comp x ((hasDerivAt_id x).add_const a)).congr_deriv (by ring)
  · simpa [hdσ, hdV, hddV, hdU, hddU, hdddU] using hVt

/-- Spatial translation invariance of traveling-wave profiles. -/
theorem IsElasticityTravelingWave.translate {σ : ℝ → ℝ} {ε δ s uₗ vₗ uᵣ vᵣ : ℝ}
    {u v : ℝ → ℝ} (htw : IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u v) (τ₀ : ℝ) :
    IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ
      (fun τ ↦ u (τ + τ₀)) (fun τ ↦ v (τ + τ₀)) := by
  rcases htw with ⟨hε, hδ, hsol, huₗ, huᵣ, hvₗ, hvᵣ, hdvₗ, hdvᵣ, hdduₗ, hdduᵣ⟩
  refine ⟨hε, hδ, fun t x ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have htr := solAt_translate_x (a := τ₀ * Real.sqrt δ) (hsol t (x + τ₀ * Real.sqrt δ))
    have hr : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
    simpa [add_sub_right_comm, add_div, mul_div_cancel_right₀ _ hr] using htr
  · exact huₗ.comp (tendsto_id.atBot_add tendsto_const_nhds)
  · exact huᵣ.comp (tendsto_id.atTop_add tendsto_const_nhds)
  · exact hvₗ.comp (tendsto_id.atBot_add tendsto_const_nhds)
  · exact hvᵣ.comp (tendsto_id.atTop_add tendsto_const_nhds)
  · rw [deriv_add_const_fn]; exact hdvₗ.comp (tendsto_id.atBot_add tendsto_const_nhds)
  · rw [deriv_add_const_fn]; exact hdvᵣ.comp (tendsto_id.atTop_add tendsto_const_nhds)
  · rw [deriv_add_const_fn, deriv_add_const_fn]
    exact hdduₗ.comp (tendsto_id.atBot_add tendsto_const_nhds)
  · rw [deriv_add_const_fn, deriv_add_const_fn]
    exact hdduᵣ.comp (tendsto_id.atTop_add tendsto_const_nhds)

/-- Shock-wave profile connecting `aₗ` for `x < s t` to `aᵣ` for `x ≥ s t`, defined via
`ConservationLaw.heavisideStep`. -/
def elShockWave (aₗ aᵣ s x t : ℝ) : ℝ :=
  ConservationLaw.heavisideStep aₗ aᵣ (x - s * t)

/-- Defining equation for `elShockWave`. -/
theorem elShockWave_def (aₗ aᵣ s x t : ℝ) :
    elShockWave aₗ aᵣ s x t = ConservationLaw.heavisideStep aₗ aᵣ (x - s * t) := rfl

@[simp, grind =]
theorem elShockWave_apply (aₗ aᵣ s x t : ℝ) :
    elShockWave aₗ aᵣ s x t = ConservationLaw.heavisideStep aₗ aᵣ (x - s * t) := rfl

theorem elShockWave_of_lt {aₗ aᵣ s x t : ℝ} (h : x < s * t) :
    elShockWave aₗ aᵣ s x t = aₗ := by
  simp [elShockWave_apply, sub_neg.mpr h]

theorem elShockWave_of_ge {aₗ aᵣ s x t : ℝ} (h : s * t ≤ x) :
    elShockWave aₗ aᵣ s x t = aᵣ := by
  simp [elShockWave_apply, sub_nonneg.mpr h]

/-- Self-similar scaling identity for `elShockWave` at positive times `t > 0`. -/
theorem elShockWave_scale {aₗ aᵣ s x t : ℝ} (ht : 0 < t) :
    elShockWave aₗ aᵣ s x t = ConservationLaw.heavisideStep aₗ aᵣ (x / t - s) :=
  ConservationLaw.heavisideStep_scale ht

theorem measurable_elShockWave (aₗ aᵣ s t : ℝ) :
    Measurable fun x : ℝ ↦ elShockWave aₗ aᵣ s x t :=
  (ConservationLaw.measurable_heavisideStep aₗ aᵣ).comp (measurable_id.sub_const (s * t))

theorem abs_elShockWave_le (aₗ aᵣ s x t : ℝ) :
    |elShockWave aₗ aᵣ s x t| ≤ max |aₗ| |aᵣ| :=
  ConservationLaw.abs_heavisideStep_le aₗ aᵣ (x - s * t)

end ElasticityPDE

/-! ### 3. Traveling-Wave ODE, Potential, Energy, and Reductions -/

section TravelingWaveODE

/-- Traveling-wave forcing `φ(u) = -(σ(u) - σ(uₗ) - s² (u - uₗ))`. -/
def twForce (σ : ℝ → ℝ) (uₗ s u : ℝ) : ℝ := -(σ u - σ uₗ - s ^ 2 * (u - uₗ))

/-- Function-level defining equation for `twForce`. -/
theorem twForce_def (σ : ℝ → ℝ) (uₗ s : ℝ) :
    twForce σ uₗ s = fun u ↦ -(σ u - σ uₗ - s ^ 2 * (u - uₗ)) := rfl

@[grind =]
theorem twForce_apply (σ : ℝ → ℝ) (uₗ s u : ℝ) :
    twForce σ uₗ s u = -(σ u - σ uₗ - s ^ 2 * (u - uₗ)) := rfl

/-- The forcing vanishes at the left state `uₗ`. -/
@[simp, grind =]
theorem twForce_left (σ : ℝ → ℝ) (uₗ s : ℝ) : twForce σ uₗ s uₗ = 0 := by
  simp [twForce_apply]

/-- Under Rankine-Hugoniot, the forcing also vanishes at the right state `uᵣ`. -/
theorem twForce_right_of_rh {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ s : ℝ}
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) : twForce σ uₗ s uᵣ = 0 := by
  simp only [twForce_apply]; linarith [rh_sq_mul_sub hrh]

/-- Under Rankine-Hugoniot, `twForce` can be centered symmetrically at `uᵣ`. -/
theorem twForce_eq_sub_right_of_rh {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ s : ℝ}
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (u : ℝ) :
    twForce σ uₗ s u = -(σ u - σ uᵣ - s ^ 2 * (u - uᵣ)) := by
  simp only [twForce_apply]; linarith [rh_sq_mul_sub hrh]

/-- Pointwise derivative of `twForce`. -/
theorem hasDerivAt_twForce {σ : ℝ → ℝ} {uₗ s u σ' : ℝ} (hσ : HasDerivAt σ σ' u) :
    HasDerivAt (twForce σ uₗ s) (s ^ 2 - σ') u :=
  (((hσ.sub_const (σ uₗ)).sub
    (((hasDerivAt_id u).sub_const uₗ).const_mul (s ^ 2))).neg).congr_deriv (by ring)

theorem deriv_twForce {σ : ℝ → ℝ} {uₗ s u : ℝ} (hσ : DifferentiableAt ℝ σ u) :
    deriv (twForce σ uₗ s) u = s ^ 2 - deriv σ u := (hasDerivAt_twForce hσ.hasDerivAt).deriv

theorem continuousOn_twForce {σ : ℝ → ℝ} {uₗ s : ℝ} {S : Set ℝ} (hσ : ContinuousOn σ S) :
    ContinuousOn (twForce σ uₗ s) S := by
  rw [twForce_def]
  exact ((hσ.sub continuousOn_const).sub
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).neg

theorem continuous_twForce {σ : ℝ → ℝ} {uₗ s : ℝ} (hσ : Continuous σ) :
    Continuous (twForce σ uₗ s) := by
  rw [← continuousOn_univ] at hσ ⊢; exact continuousOn_twForce hσ

/-- Traveling-wave potential `Φ(u) = ∫_u^{uᵣ} (σ(z) - σ(uₗ) - s² (z - uₗ)) dz` normalized by
`Φ(uᵣ) = 0` and `Φ'(u) = φ(u)`. -/
def twPotential (σ : ℝ → ℝ) (uₗ uᵣ s u : ℝ) : ℝ :=
  ∫ z in u..uᵣ, (σ z - σ uₗ - s ^ 2 * (z - uₗ))

/-- Function-level defining equation for `twPotential`. -/
theorem twPotential_def (σ : ℝ → ℝ) (uₗ uᵣ s : ℝ) :
    twPotential σ uₗ uᵣ s = fun u ↦ ∫ z in u..uᵣ, (σ z - σ uₗ - s ^ 2 * (z - uₗ)) := rfl

@[grind =]
theorem twPotential_apply (σ : ℝ → ℝ) (uₗ uᵣ s u : ℝ) :
    twPotential σ uₗ uᵣ s u = ∫ z in u..uᵣ, (σ z - σ uₗ - s ^ 2 * (z - uₗ)) := rfl

/-- The potential vanishes at the right state `uᵣ`. -/
@[simp, grind =]
theorem twPotential_right (σ : ℝ → ℝ) (uₗ uᵣ s : ℝ) : twPotential σ uₗ uᵣ s uᵣ = 0 := by
  simp [twPotential_apply]

/-- Reversed-orientation formula `Φ(u) = -∫_{uᵣ}^u (σ(z) - σ(uₗ) - s² (z - uₗ)) dz`. -/
theorem twPotential_eq_neg_integral (σ : ℝ → ℝ) (uₗ uᵣ s u : ℝ) :
    twPotential σ uₗ uᵣ s u = -∫ z in uᵣ..u, (σ z - σ uₗ - s ^ 2 * (z - uₗ)) :=
  intervalIntegral.integral_symm uᵣ u

/-- Integral of `twForce` representation `Φ(u) = ∫_{uᵣ}^u φ(z) dz`. -/
theorem twPotential_eq_integral_twForce (σ : ℝ → ℝ) (uₗ uᵣ s u : ℝ) :
    twPotential σ uₗ uᵣ s u = ∫ z in uᵣ..u, twForce σ uₗ s z := by
  rw [twPotential_eq_neg_integral, ← intervalIntegral.integral_neg]; rfl

private lemma continuousOn_integrand (σ : ℝ → ℝ) (uₗ s : ℝ) {S : Set ℝ}
    (hσ : ContinuousOn σ S) : ContinuousOn (fun z ↦ σ z - σ uₗ - s ^ 2 * (z - uₗ)) S :=
  (hσ.sub continuousOn_const).sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))

/-- Potential increment identity `Φ(u₂) - Φ(u₁) = ∫_{u₁}^{u₂} φ(z) dz` on a set where `σ` is
continuous across `uᵣ..u₁` and `u₁..u₂`. -/
theorem twPotential_sub_eq_of_continuousOn {σ : ℝ → ℝ} {uₗ uᵣ s u₁ u₂ : ℝ}
    (h1 : ContinuousOn σ (uIcc uᵣ u₁)) (h2 : ContinuousOn σ (uIcc u₁ u₂)) :
    twPotential σ uₗ uᵣ s u₂ - twPotential σ uₗ uᵣ s u₁ = ∫ z in u₁..u₂, twForce σ uₗ s z := by
  have hi1 : IntervalIntegrable (twForce σ uₗ s) volume uᵣ u₁ :=
    (continuousOn_twForce h1).intervalIntegrable
  have hi2 : IntervalIntegrable (twForce σ uₗ s) volume u₁ u₂ :=
    (continuousOn_twForce h2).intervalIntegrable
  rw [twPotential_eq_integral_twForce, twPotential_eq_integral_twForce,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  ring

/-- Fundamental Theorem of Calculus for `twPotential` under local continuity assumptions: `σ` is
continuous on `u..uᵣ` and on an open neighborhood `U` of `u`. -/
theorem hasDerivAt_twPotential_of_continuousOn {σ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ s u : ℝ}
    (hU_open : IsOpen U) (hu : u ∈ U) (hσU : ContinuousOn σ U)
    (hσ_int : ContinuousOn σ (uIcc u uᵣ)) :
    HasDerivAt (twPotential σ uₗ uᵣ s) (twForce σ uₗ s u) u := by
  have hf := continuousOn_integrand σ uₗ s hσ_int
  have hfU := continuousOn_integrand σ uₗ s hσU
  simpa [twPotential_def, twForce_apply] using
    intervalIntegral.integral_hasDerivAt_left hf.intervalIntegrable
      (hfU.stronglyMeasurableAtFilter hU_open u hu) (hfU.continuousAt (hU_open.mem_nhds hu))

/-- Fundamental Theorem of Calculus for `twPotential` for globally continuous `σ`. -/
theorem hasDerivAt_twPotential {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} (hσ : Continuous σ) (u : ℝ) :
    HasDerivAt (twPotential σ uₗ uᵣ s) (twForce σ uₗ s u) u :=
  hasDerivAt_twPotential_of_continuousOn isOpen_univ (mem_univ u) hσ.continuousOn hσ.continuousOn

/-- Continuity of `twPotential` on any convex set `S` containing `uᵣ` on which `σ` is continuous.
-/
theorem continuous_twPotential_of_continuousOn {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (huᵣ : uᵣ ∈ S) (hσ : ContinuousOn σ S) :
    ContinuousOn (twPotential σ uₗ uᵣ s) S := by
  let g : ℝ → ℝ := fun z ↦ σ z - σ uₗ - s ^ 2 * (z - uₗ)
  have hg : ContinuousOn g S := continuousOn_integrand σ uₗ s hσ
  have hint : ∀ a b : ℝ, a ∈ S → b ∈ S → IntervalIntegrable g volume a b := fun a b ha hb ↦
    (hg.mono (hS.ordConnected.uIcc_subset ha hb)).intervalIntegrable
  intro u₀ hu₀
  have hcongr : EqOn (twPotential σ uₗ uᵣ s)
      (fun u ↦ twPotential σ uₗ uᵣ s u₀ - ∫ z in u₀..u, g z) S := fun u hu ↦ by
    rw [twPotential_apply, twPotential_apply]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hint u₀ u hu₀ hu) (hint u uᵣ hu huᵣ)]
  refine ContinuousWithinAt.congr (continuousWithinAt_const.sub ?_) hcongr (hcongr hu₀)
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hg u₀ hu₀) 1 zero_lt_one
  let M : ℝ := |g u₀| + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨min δ (ε / M), lt_min hδ_pos (div_pos hε hM_pos), fun u hu hdist ↦ ?_⟩
  rw [Real.dist_eq, intervalIntegral.integral_same, sub_zero]
  have hbound : ∀ z ∈ uIoc u₀ u, ‖g z‖ ≤ M := fun z hz ↦ by
    have hz_uIcc := uIoc_subset_uIcc hz
    have hle : |z - u₀| ≤ |u - u₀| := by
      rcases le_total u₀ u with h | h
      · rw [uIcc_of_le h] at hz_uIcc
        rw [abs_of_nonneg (sub_nonneg.mpr hz_uIcc.1), abs_of_nonneg (sub_nonneg.mpr h)]
        linarith [hz_uIcc.2]
      · rw [uIcc_comm, uIcc_of_le h] at hz_uIcc
        rw [abs_of_nonpos (sub_nonpos.mpr hz_uIcc.2), abs_of_nonpos (sub_nonpos.mpr h)]
        linarith [hz_uIcc.1]
    have hgz := hδ (hS.ordConnected.uIcc_subset hu₀ hu hz_uIcc)
      (lt_of_le_of_lt hle (lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_left _ _)))
    rw [Real.dist_eq] at hgz; rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (g z) (g u₀)]
  have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at hle_int; rw [Real.dist_eq] at hdist
  calc |∫ z in u₀..u, g z| ≤ M * |u - u₀| := hle_int
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hdist (min_le_right _ _)) hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- Continuity of `twPotential` on `ℝ` for globally continuous `σ`. -/
theorem continuous_twPotential {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} (hσ : Continuous σ) :
    Continuous (twPotential σ uₗ uᵣ s) := by
  rw [← continuousOn_univ]
  exact continuous_twPotential_of_continuousOn convex_univ (mem_univ uᵣ) hσ.continuousOn

/-- Mechanical energy `E(u, w) = w² / 2 + Φ(u)` of the traveling-wave Hamiltonian system with
friction. -/
def twEnergy (σ : ℝ → ℝ) (uₗ uᵣ s u w : ℝ) : ℝ := w ^ 2 / 2 + twPotential σ uₗ uᵣ s u

/-- Defining equation for `twEnergy`. -/
theorem twEnergy_def (σ : ℝ → ℝ) (uₗ uᵣ s u w : ℝ) :
    twEnergy σ uₗ uᵣ s u w = w ^ 2 / 2 + twPotential σ uₗ uᵣ s u := rfl

@[grind =]
theorem twEnergy_apply (σ : ℝ → ℝ) (uₗ uᵣ s u w : ℝ) :
    twEnergy σ uₗ uᵣ s u w = w ^ 2 / 2 + twPotential σ uₗ uᵣ s u := rfl

@[simp, grind =]
theorem twEnergy_right (σ : ℝ → ℝ) (uₗ uᵣ s : ℝ) : twEnergy σ uₗ uᵣ s uᵣ 0 = 0 := by
  simp [twEnergy_apply]

/-- Energy dissipation derivative `d/dτ E(u(τ), u'(τ)) = -c (u'(τ))²` along a damped
second-order solution under local continuity of `σ`. -/
theorem hasDerivAt_twEnergy_along_sol_of_continuousOn {σ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ s c : ℝ}
    {u : ℝ → ℝ} {τ : ℝ} (hU_open : IsOpen U) (hu_mem : u τ ∈ U) (hσU : ContinuousOn σ U)
    (hσ_int : ContinuousOn σ (uIcc (u τ) uᵣ))
    (hu : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c u) :
    HasDerivAt (fun t ↦ twEnergy σ uₗ uᵣ s (u t) (deriv u t)) (-c * (deriv u τ) ^ 2) τ := by
  have hkin : HasDerivAt (fun t ↦ (deriv u t) ^ 2 / 2)
      (deriv u τ * (-c * deriv u τ - twForce σ uₗ s (u τ))) τ :=
    (((hu.hasDerivAt_deriv τ).pow 2).div_const 2).congr_deriv (by ring)
  have hpot : HasDerivAt (fun t ↦ twPotential σ uₗ uᵣ s (u t))
      (twForce σ uₗ s (u τ) * deriv u τ) τ :=
    (hasDerivAt_twPotential_of_continuousOn hU_open hu_mem hσU hσ_int).comp τ (hu.hasDerivAt τ)
  exact (hkin.add hpot).congr_deriv (by ring)

/-- Energy dissipation derivative `d/dτ E(u(τ), u'(τ)) = -c (u'(τ))²` along any damped
second-order solution for globally continuous `σ`. -/
theorem hasDerivAt_twEnergy_along_sol {σ : ℝ → ℝ} {uₗ uᵣ s c : ℝ} {u : ℝ → ℝ}
    (hσ : Continuous σ) (hu : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c u) (τ : ℝ) :
    HasDerivAt (fun t ↦ twEnergy σ uₗ uᵣ s (u t) (deriv u t)) (-c * (deriv u τ) ^ 2) τ :=
  hasDerivAt_twEnergy_along_sol_of_continuousOn isOpen_univ (mem_univ (u τ))
    hσ.continuousOn hσ.continuousOn hu

/-- Integrated energy dissipation identity
`E(u(τ₂), u'(τ₂)) - E(u(τ₁), u'(τ₁)) = -c ∫_{τ₁}^{τ₂} (u'(τ))² dτ` under local continuity on
an open convex domain. -/
theorem twEnergy_sub_eq_of_continuousOn {σ : ℝ → ℝ} {S : Set ℝ} {uₗ uᵣ s c : ℝ} {u : ℝ → ℝ}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (huᵣ : uᵣ ∈ S) (hσ : ContinuousOn σ S)
    (hu : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c u) (huS : ∀ t, u t ∈ S)
    (τ₁ τ₂ : ℝ) :
    twEnergy σ uₗ uᵣ s (u τ₂) (deriv u τ₂) - twEnergy σ uₗ uᵣ s (u τ₁) (deriv u τ₁) =
      -c * ∫ t in τ₁..τ₂, (deriv u t) ^ 2 := by
  have hd : ∀ t ∈ uIcc τ₁ τ₂, HasDerivAt (fun r ↦ twEnergy σ uₗ uᵣ s (u r) (deriv u r))
      (-c * (deriv u t) ^ 2) t := fun t _ ↦
    hasDerivAt_twEnergy_along_sol_of_continuousOn hS_open (huS t) hσ
      (hσ.mono (hS_conv.ordConnected.uIcc_subset (huS t) huᵣ)) hu
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (hu.continuous_deriv.pow 2)).intervalIntegrable τ₁ τ₂),
    intervalIntegral.integral_const_mul]

/-- Integrated energy dissipation identity
`E(u(τ₂), u'(τ₂)) - E(u(τ₁), u'(τ₁)) = -c ∫_{τ₁}^{τ₂} (u'(τ))² dτ`. -/
theorem twEnergy_sub_eq {σ : ℝ → ℝ} {uₗ uᵣ s c : ℝ} {u : ℝ → ℝ}
    (hσ : Continuous σ) (hu : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c u)
    (τ₁ τ₂ : ℝ) :
    twEnergy σ uₗ uᵣ s (u τ₂) (deriv u τ₂) - twEnergy σ uₗ uᵣ s (u τ₁) (deriv u τ₁) =
      -c * ∫ t in τ₁..τ₂, (deriv u t) ^ 2 :=
  twEnergy_sub_eq_of_continuousOn isOpen_univ convex_univ (mem_univ uᵣ) hσ.continuousOn hu
    (fun _ ↦ mem_univ _) τ₁ τ₂

/-- For nonnegative damping `c ≥ 0`, mechanical energy is antitone along any solution. -/
theorem twEnergy_antitone_of_nonneg {σ : ℝ → ℝ} {uₗ uᵣ s c : ℝ} {u : ℝ → ℝ}
    (hσ : Continuous σ) (hc : 0 ≤ c)
    (hu : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c u) :
    Antitone fun τ ↦ twEnergy σ uₗ uᵣ s (u τ) (deriv u τ) := fun τ₁ τ₂ hle ↦ by
  have hsub := twEnergy_sub_eq hσ hu τ₁ τ₂ (uᵣ := uᵣ)
  have hpos : 0 ≤ ∫ t in τ₁..τ₂, (deriv u t) ^ 2 :=
    intervalIntegral.integral_nonneg hle fun t _ ↦ sq_nonneg (deriv u t)
  nlinarith

theorem twEnergy_antitone_of_nonneg_of_continuousOn {σ : ℝ → ℝ} {S : Set ℝ} {uₗ uᵣ s c : ℝ}
    {u : ℝ → ℝ} (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (huᵣ : uᵣ ∈ S)
    (hσ : ContinuousOn σ S) (hc : 0 ≤ c)
    (hu : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c u) (huS : ∀ t, u t ∈ S) :
    Antitone fun τ ↦ twEnergy σ uₗ uᵣ s (u τ) (deriv u τ) := fun τ₁ τ₂ hle ↦ by
  have hsub := twEnergy_sub_eq_of_continuousOn hS_open hS_conv huᵣ hσ hu huS τ₁ τ₂
  have hpos : 0 ≤ ∫ t in τ₁..τ₂, (deriv u t) ^ 2 :=
    intervalIntegral.integral_nonneg hle fun t _ ↦ sq_nonneg (deriv u t)
  nlinarith

/-- Conservation of mechanical energy for zero friction `c = 0`. -/
theorem twEnergy_const_of_zero_friction {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} {u : ℝ → ℝ}
    (hσ : Continuous σ) (hu : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) 0 u)
    (τ₁ τ₂ : ℝ) :
    twEnergy σ uₗ uᵣ s (u τ₂) (deriv u τ₂) = twEnergy σ uₗ uᵣ s (u τ₁) (deriv u τ₁) := by
  have hsub := twEnergy_sub_eq hσ hu τ₁ τ₂ (uᵣ := uᵣ)
  linarith [zero_mul (∫ t in τ₁..τ₂, (deriv u t) ^ 2)]

theorem twEnergy_const_of_zero_friction_of_continuousOn {σ : ℝ → ℝ} {S : Set ℝ} {uₗ uᵣ s : ℝ}
    {u : ℝ → ℝ} (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (huᵣ : uᵣ ∈ S)
    (hσ : ContinuousOn σ S) (hu : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) 0 u)
    (huS : ∀ t, u t ∈ S) (τ₁ τ₂ : ℝ) :
    twEnergy σ uₗ uᵣ s (u τ₂) (deriv u τ₂) = twEnergy σ uₗ uᵣ s (u τ₁) (deriv u τ₁) := by
  have hsub := twEnergy_sub_eq_of_continuousOn hS_open hS_conv huᵣ hσ hu huS τ₁ τ₂
  linarith [zero_mul (∫ t in τ₁..τ₂, (deriv u t) ^ 2)]

/-- Orbital speed relation `(u'(τ))² = 2 (E - Φ(u(τ)))` for zero-friction trajectories. -/
theorem sq_deriv_eq_of_zero_friction {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} {u : ℝ → ℝ}
    (hσ : Continuous σ) (hu : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) 0 u)
    (τ τ₀ : ℝ) :
    (deriv u τ) ^ 2 =
      2 * (twEnergy σ uₗ uᵣ s (u τ₀) (deriv u τ₀) - twPotential σ uₗ uᵣ s (u τ)) := by
  have hcon := twEnergy_const_of_zero_friction hσ hu τ₀ τ (uᵣ := uᵣ)
  simp only [twEnergy_apply] at hcon ⊢; linarith

theorem sq_deriv_eq_of_zero_friction_of_continuousOn {σ : ℝ → ℝ} {S : Set ℝ} {uₗ uᵣ s : ℝ}
    {u : ℝ → ℝ} (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (huᵣ : uᵣ ∈ S)
    (hσ : ContinuousOn σ S) (hu : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) 0 u)
    (huS : ∀ t, u t ∈ S) (τ τ₀ : ℝ) :
    (deriv u τ) ^ 2 =
      2 * (twEnergy σ uₗ uᵣ s (u τ₀) (deriv u τ₀) - twPotential σ uₗ uᵣ s (u τ)) := by
  have hcon := twEnergy_const_of_zero_friction_of_continuousOn hS_open hS_conv huᵣ hσ hu huS τ₀ τ
  simp only [twEnergy_apply] at hcon ⊢; linarith

private lemma hasDerivAt_tw_x {f : ℝ → ℝ} {s t r : ℝ}
    (hf : ∀ τ, HasDerivAt f (deriv f τ) τ) (y : ℝ) :
    HasDerivAt (fun z ↦ f ((z - s * t) / r)) (deriv f ((y - s * t) / r) * r⁻¹) y := by
  have hlin : HasDerivAt (fun z ↦ (z - s * t) / r) r⁻¹ y := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id y).sub_const (s * t)).div_const r
  exact (hf ((y - s * t) / r)).comp y hlin

private lemma unscale_deriv {F G : ℝ → ℝ} {r k : ℝ} (hr : r ≠ 0) (hk : k ≠ 0)
    (hF : ∀ x, HasDerivAt F (deriv F x) x) (hFG : ∀ z, F (z * r) = G z / k) :
    (∀ τ, HasDerivAt G (deriv F (τ * r) * (r * k)) τ) ∧
      (∀ x, deriv F x = deriv G (x / r) / (r * k)) := by
  have hG : ∀ τ, HasDerivAt G (deriv F (τ * r) * (r * k)) τ := fun τ ↦ by
    have hcomp := ((hF (τ * r)).comp τ (by simpa using (hasDerivAt_id τ).mul_const r)).const_mul k
    change HasDerivAt (fun z ↦ k * F (z * r)) (k * (deriv F (τ * r) * r)) τ at hcomp
    have hfun : (fun z ↦ k * F (z * r)) = G := funext fun z ↦ by
      rw [hFG z, mul_div_cancel₀ _ hk]
    rw [hfun] at hcomp
    exact hcomp.congr_deriv (by ring)
  have hFeq : ∀ x, deriv F x = deriv G (x / r) / (r * k) := fun x ↦ by
    have h1 := (hG (x / r)).deriv
    rw [div_mul_cancel₀ x hr] at h1
    exact (eq_div_iff (mul_ne_zero hr hk)).mpr h1.symm
  exact ⟨hG, hFeq⟩

/-- Forward reduction: a classical solution `u` of the traveling-wave ODE
`u'' + c u' + φ(u) = 0` (`c = s ε / √δ`) with boundary limits `u(±∞) = u_{l,r}`,
`u'(±∞) = 0`, `u''(±∞) = 0`, Rankine-Hugoniot end states, and `v(τ) = vₗ - s (u(τ) - uₗ)` yields
a traveling wave of the diffusive-dispersive elasticity PDE when `σ` is `C¹` on an open set
containing `range u`. -/
theorem isElasticityTravelingWave_of_ode {σ : ℝ → ℝ} {U : Set ℝ} {ε δ s uₗ vₗ uᵣ vᵣ : ℝ}
    {u v : ℝ → ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hode : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) (s * ε / Real.sqrt δ) u)
    (hu_bot : Tendsto u atBot (𝓝 uₗ)) (hu_top : Tendsto u atTop (𝓝 uᵣ))
    (hdu_bot : Tendsto (deriv u) atBot (𝓝 0)) (hdu_top : Tendsto (deriv u) atTop (𝓝 0))
    (hddu_bot : Tendsto (deriv (deriv u)) atBot (𝓝 0))
    (hddu_top : Tendsto (deriv (deriv u)) atTop (𝓝 0))
    (hv : ∀ τ, v τ = vₗ - s * (u τ - uₗ)) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hU_open : IsOpen U) (hU_mem : Set.range u ⊆ U) (hσ : ContDiffOn ℝ 1 σ U) :
    IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u v := by
  let r : ℝ := Real.sqrt δ
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hδ
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_sq : r ^ 2 = δ := Real.sq_sqrt hδ.le
  let c : ℝ := s * ε / r
  have hσ_diff : ∀ τ, DifferentiableAt ℝ σ (u τ) := fun τ ↦
    (hσ.differentiableOn one_ne_zero _ (hU_mem ⟨τ, rfl⟩)).differentiableAt
      (hU_open.mem_nhds (hU_mem ⟨τ, rfl⟩))
  have hv_fun : v = fun τ ↦ vₗ - s * (u τ - uₗ) := funext hv
  have hdv_has : ∀ τ, HasDerivAt v (-s * deriv u τ) τ := fun τ ↦ by
    rw [hv_fun]
    exact ((hasDerivAt_const τ vₗ).sub (((hode.hasDerivAt τ).sub_const uₗ).const_mul s)).congr_deriv
      (by ring)
  have hdv_eq : deriv v = fun τ ↦ -s * deriv u τ := funext fun τ ↦ (hdv_has τ).deriv
  have hddv_has : ∀ τ, HasDerivAt (deriv v) (-s * deriv (deriv u) τ) τ := fun τ ↦ by
    rw [hdv_eq]
    have hdu := (hode.hasDerivAt_deriv τ).const_mul (-s)
    rwa [← hode.deriv_deriv_eq τ] at hdu
  have hddu_eq : deriv (deriv u) = fun τ ↦
      -c * deriv u τ + (σ (u τ) - σ uₗ - s ^ 2 * (u τ - uₗ)) := by
    ext τ; rw [hode.deriv_deriv_eq τ]; simp only [twForce_apply]; dsimp [c, r]; ring
  have hdddu_has : ∀ τ, HasDerivAt (deriv (deriv u))
      (-c * deriv (deriv u) τ + deriv σ (u τ) * deriv u τ - s ^ 2 * deriv u τ) τ := fun τ ↦ by
    have h1 : HasDerivAt (fun z ↦ -c * deriv u z) (-c * deriv (deriv u) τ) τ := by
      have hdu := (hode.hasDerivAt_deriv τ).const_mul (-c)
      rwa [← hode.deriv_deriv_eq τ] at hdu
    have h2 : HasDerivAt (fun z ↦ σ (u z) - σ uₗ - s ^ 2 * (u z - uₗ))
        (deriv σ (u τ) * deriv u τ - s ^ 2 * deriv u τ) τ :=
      (((hσ_diff τ).hasDerivAt.comp τ (hode.hasDerivAt τ)).sub_const (σ uₗ)).sub
        (((hode.hasDerivAt τ).sub_const uₗ).const_mul (s ^ 2))
    exact ((h1.add h2).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by dsimp; rw [hddu_eq])).congr_deriv (by ring)
  have hU_sol : IsDiffusiveDispersiveElasticitySol σ ε δ
      (fun t x ↦ u ((x - s * t) / r)) (fun t x ↦ v ((x - s * t) / r)) := fun t x ↦ by
    let τ : ℝ := (x - s * t) / r
    have hlin_t : HasDerivAt (fun t' ↦ (x - s * t') / r) (-s / r) t := by
      have h1 : HasDerivAt (fun t' ↦ x - s * t') (-s) t :=
        ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul s)).congr_deriv (by ring)
      exact (h1.div_const r).congr_deriv (by ring)
    have hUx_all : ∀ y, HasDerivAt (fun z ↦ u ((z - s * t) / r))
        (deriv u ((y - s * t) / r) * r⁻¹) y := hasDerivAt_tw_x hode.hasDerivAt
    have hUd_eq : deriv (fun z ↦ u ((z - s * t) / r)) =
        fun y ↦ deriv u ((y - s * t) / r) * r⁻¹ := funext fun y ↦ (hUx_all y).deriv
    have hUxx_all : ∀ y, HasDerivAt (deriv (fun z ↦ u ((z - s * t) / r)))
        (deriv (deriv u) ((y - s * t) / r) * r⁻¹ * r⁻¹) y := fun y ↦ by
      rw [hUd_eq]
      exact (hasDerivAt_tw_x (fun z ↦ by
        rw [hode.deriv_deriv_eq z]; exact hode.hasDerivAt_deriv z) y).mul_const r⁻¹
    have hUdd_eq : deriv (deriv (fun z ↦ u ((z - s * t) / r))) =
        fun y ↦ deriv (deriv u) ((y - s * t) / r) * (r⁻¹ * r⁻¹) := funext fun y ↦ by
      rw [(hUxx_all y).deriv]; ring
    have hUxxx : HasDerivAt (deriv (deriv (fun z ↦ u ((z - s * t) / r))))
        (deriv (deriv (deriv u)) τ * (r⁻¹ * r⁻¹) * r⁻¹) x := by
      rw [hUdd_eq]
      exact ((hasDerivAt_tw_x (fun z ↦ by
        rw [(hdddu_has z).deriv]; exact hdddu_has z) x).mul_const (r⁻¹ * r⁻¹)).congr_deriv
        (by ring)
    have hVx_all : ∀ y, HasDerivAt (fun z ↦ v ((z - s * t) / r))
        (deriv v ((y - s * t) / r) * r⁻¹) y := hasDerivAt_tw_x fun z ↦ by
      rw [(hdv_has z).deriv]; exact hdv_has z
    have hVd_eq : deriv (fun z ↦ v ((z - s * t) / r)) =
        fun y ↦ deriv v ((y - s * t) / r) * r⁻¹ := funext fun y ↦ (hVx_all y).deriv
    have hVxx : HasDerivAt (deriv (fun z ↦ v ((z - s * t) / r)))
        (deriv (deriv v) τ * r⁻¹ * r⁻¹) x := by
      rw [hVd_eq]
      exact (hasDerivAt_tw_x (fun z ↦ by
        rw [(hddv_has z).deriv]; exact hddv_has z) x).mul_const r⁻¹
    have hσx : HasDerivAt (fun y ↦ σ (u ((y - s * t) / r)))
        (deriv σ (u τ) * (deriv u τ * r⁻¹)) x := (hσ_diff τ).hasDerivAt.comp x (hUx_all x)
    have hUt : HasDerivAt (fun t' ↦ u ((x - s * t') / r)) (deriv u τ * (-s / r)) t :=
      (hode.hasDerivAt τ).comp t hlin_t
    have hVt : HasDerivAt (fun t' ↦ v ((x - s * t') / r)) (deriv v τ * (-s / r)) t :=
      ((hdv_has τ).comp t hlin_t).congr_deriv (by rw [← (hdv_has τ).deriv])
    refine ⟨hUt.congr_deriv (by dsimp only; rw [hVd_eq, hdv_eq]; dsimp [τ]; ring),
      (hVx_all x).congr_deriv (by rw [hVd_eq]),
      by dsimp only; rw [hVxx.deriv]; exact hVxx,
      (hUx_all x).congr_deriv (by rw [hUd_eq]),
      by dsimp only; rw [(hUxx_all x).deriv]; exact hUxx_all x,
      by dsimp only; rw [hUxxx.deriv]; exact hUxxx,
      hσx.congr_deriv hσx.deriv.symm, ?_⟩
    refine hVt.congr_deriv ?_
    dsimp only
    rw [hσx.deriv, hVxx.deriv, hUxxx.deriv, (hddv_has τ).deriv, (hdddu_has τ).deriv, hdv_eq]
    dsimp [τ, c]
    field_simp [hr_ne]
    rw [show r ^ 3 = r * r ^ 2 by ring, hr_sq]
    ring
  refine ⟨hε, hδ, hU_sol, hu_bot, hu_top, ?_, ?_, ?_, ?_, hddu_bot, hddu_top⟩
  · have hlim : Tendsto (fun τ ↦ vₗ - s * (u τ - uₗ)) atBot (𝓝 (vₗ - s * (uₗ - uₗ))) :=
      (tendsto_const_nhds (x := vₗ)).sub
        ((tendsto_const_nhds (x := s)).mul (hu_bot.sub (tendsto_const_nhds (x := uₗ))))
    rw [sub_self, mul_zero, sub_zero] at hlim
    rwa [hv_fun]
  · have hlim : Tendsto (fun τ ↦ vₗ - s * (u τ - uₗ)) atTop (𝓝 (vₗ - s * (uᵣ - uₗ))) :=
      (tendsto_const_nhds (x := vₗ)).sub
        ((tendsto_const_nhds (x := s)).mul (hu_top.sub (tendsto_const_nhds (x := uₗ))))
    rw [← rh_vel_eq hrh] at hlim
    rwa [hv_fun]
  · rw [hdv_eq]; simpa using tendsto_const_nhds.mul hdu_bot (a := -s)
  · rw [hdv_eq]; simpa using tendsto_const_nhds.mul hdu_top (a := -s)

/-- Converse reduction: any traveling wave of `\eqref{EDD}` satisfies `v(τ) = vₗ - s (u(τ) - uₗ)`,
the Rankine-Hugoniot jump conditions, and the traveling-wave ODE `u'' + c u' + φ(u) = 0`
(`c = s ε / √δ`). -/
theorem ode_of_isElasticityTravelingWave {σ : ℝ → ℝ} {ε δ s uₗ vₗ uᵣ vᵣ : ℝ}
    {u v : ℝ → ℝ} (htw : IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u v)
    (hσₗ : ContinuousAt σ uₗ) (hσᵣ : ContinuousAt σ uᵣ) :
    (∀ τ, v τ = vₗ - s * (u τ - uₗ)) ∧ IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s ∧
      ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) (s * ε / Real.sqrt δ) u := by
  rcases htw with
    ⟨_, hδ, hsol, hu_bot, hu_top, hv_bot, hv_top, hdv_bot, hdv_top, hddu_bot, hddu_top⟩
  let r : ℝ := Real.sqrt δ
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hδ
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_sq : r ^ 2 = δ := Real.sq_sqrt hδ.le
  let c : ℝ := s * ε / r
  let U : ℝ → ℝ → ℝ := fun t x ↦ u ((x - s * t) / r)
  let V : ℝ → ℝ → ℝ := fun t x ↦ v ((x - s * t) / r)
  obtain ⟨hu_has, hUd_eq⟩ := unscale_deriv (G := u) hr_ne one_ne_zero
    (fun x ↦ (hsol 0 x).2.2.2.1) fun z ↦ by
      dsimp [U]; rw [mul_zero, sub_zero, show Real.sqrt δ = r from rfl,
        mul_div_cancel_right₀ z hr_ne, div_one]
  have hu_diff : Differentiable ℝ u := fun τ ↦ (hu_has τ).differentiableAt
  obtain ⟨hdu_has, hUdd_eq⟩ := unscale_deriv (G := deriv u) hr_ne hr_ne
    (fun x ↦ (hsol 0 x).2.2.2.2.1) fun z ↦ by
      rw [hUd_eq, mul_div_cancel_right₀ z hr_ne, mul_one]
  have hdu_diff : Differentiable ℝ (deriv u) := fun τ ↦ (hdu_has τ).differentiableAt
  obtain ⟨hddu_has, hUddd_eq⟩ := unscale_deriv (G := deriv (deriv u)) hr_ne hδ.ne'
    (fun x ↦ (hsol 0 x).2.2.2.2.2.1) fun z ↦ by
      rw [hUdd_eq, mul_div_cancel_right₀ z hr_ne, ← sq, hr_sq]
  have hddu_diff : Differentiable ℝ (deriv (deriv u)) := fun τ ↦ (hddu_has τ).differentiableAt
  obtain ⟨hv_has, hVd_eq⟩ := unscale_deriv (G := v) hr_ne one_ne_zero
    (fun x ↦ (hsol 0 x).2.1) fun z ↦ by
      dsimp [V]; rw [mul_zero, sub_zero, show Real.sqrt δ = r from rfl,
        mul_div_cancel_right₀ z hr_ne, div_one]
  have hv_diff : Differentiable ℝ v := fun τ ↦ (hv_has τ).differentiableAt
  obtain ⟨hdv_has, hVdd_eq⟩ := unscale_deriv (G := deriv v) hr_ne hr_ne
    (fun x ↦ (hsol 0 x).2.2.1) fun z ↦ by
      rw [hVd_eq, mul_div_cancel_right₀ z hr_ne, mul_one]
  obtain ⟨hσu_has, hσd_eq⟩ := unscale_deriv (G := fun z ↦ σ (u z)) hr_ne one_ne_zero
    (fun x ↦ (hsol 0 x).2.2.2.2.2.2.1) fun z ↦ by
      dsimp [U]; rw [mul_zero, sub_zero, show Real.sqrt δ = r from rfl,
        mul_div_cancel_right₀ z hr_ne, div_one]
  have hσu_diff : Differentiable ℝ (fun z ↦ σ (u z)) := fun τ ↦ (hσu_has τ).differentiableAt
  have hlin_t : ∀ τ, HasDerivAt (fun t' ↦ (τ * r - s * t') / r) (-s / r) 0 := fun τ ↦
    (((hasDerivAt_const 0 (τ * r)).sub ((hasDerivAt_id 0).const_mul s)).div_const r).congr_deriv
      (by ring)
  have hdv_du : ∀ τ, deriv v τ = -s * deriv u τ := fun τ ↦ by
    have hUt : HasDerivAt (fun t' ↦ U t' (τ * r)) (deriv u τ * (-s / r)) 0 := by
      have h0 := (hu_diff ((τ * r - s * 0) / r)).hasDerivAt.comp 0 (hlin_t τ)
      rw [mul_zero, sub_zero, mul_div_cancel_right₀ τ hr_ne] at h0
      exact h0
    have heq := hUt.unique (hsol 0 (τ * r)).1
    rw [hVd_eq, mul_div_cancel_right₀ τ hr_ne, mul_one] at heq
    have hmul := congrArg (· * r) heq
    field_simp [hr_ne] at hmul; linarith
  have hv_rel : ∀ τ, v τ = vₗ - s * (u τ - uₗ) := by
    have hconst : ∀ τ₁ τ₂, v τ₁ + s * u τ₁ = v τ₂ + s * u τ₂ :=
      is_const_of_deriv_eq_zero (hv_diff.add (hu_diff.const_mul s)) fun τ ↦ by
        have hsum : HasDerivAt (fun z ↦ v z + s * u z) (deriv v τ + s * deriv u τ) τ :=
          (hv_diff τ).hasDerivAt.add ((hu_diff τ).hasDerivAt.const_mul s)
        rw [hsum.deriv, hdv_du τ]; ring
    intro τ
    have heq := tendsto_nhds_unique (tendsto_const_nhds.congr fun z ↦ hconst τ z)
      (hv_bot.add (tendsto_const_nhds.mul hu_bot))
    linarith
  have hrh1 : -s * (uᵣ - uₗ) = vᵣ - vₗ := by
    have hlim : Tendsto (fun z ↦ vₗ - s * (u z - uₗ)) atTop (𝓝 (vₗ - s * (uᵣ - uₗ))) :=
      (tendsto_const_nhds (x := vₗ)).sub ((hu_top.sub (tendsto_const_nhds (x := uₗ))).const_mul s)
    have hveq : vᵣ = vₗ - s * (uᵣ - uₗ) :=
      tendsto_nhds_unique (hv_top.congr fun z ↦ hv_rel z) hlim
    linarith
  have hddv_ddu : ∀ τ, deriv (deriv v) τ = -s * deriv (deriv u) τ := fun τ ↦ by
    rw [show deriv v = fun z ↦ -s * deriv u z from funext hdv_du]
    exact ((hdu_diff τ).hasDerivAt.const_mul (-s)).deriv
  let G : ℝ → ℝ := fun z ↦
    deriv (deriv u) z + c * deriv u z - (σ (u z) - σ uₗ - s ^ 2 * (u z - uₗ))
  have hG_diff : Differentiable ℝ G := fun z ↦
    ((hddu_diff z).add ((hdu_diff z).const_mul c)).sub
      (((hσu_diff z).sub_const (σ uₗ)).sub (((hu_diff z).sub_const uₗ).const_mul (s ^ 2)))
  have hG_deriv : ∀ τ, deriv G τ = 0 := fun τ ↦ by
    have hVt : HasDerivAt (fun t' ↦ V t' (τ * r)) (deriv v τ * (-s / r)) 0 := by
      have h0 := (hv_diff ((τ * r - s * 0) / r)).hasDerivAt.comp 0 (hlin_t τ)
      rw [mul_zero, sub_zero, mul_div_cancel_right₀ τ hr_ne] at h0
      exact h0
    have heq := hVt.unique (hsol 0 (τ * r)).2.2.2.2.2.2.2
    rw [hσd_eq, hVdd_eq, hUddd_eq] at heq
    simp only [mul_div_cancel_right₀ τ hr_ne, mul_one] at heq
    rw [hdv_du τ, hddv_ddu τ] at heq
    have heq2 : s ^ 2 * deriv u τ / r =
        (deriv (fun z ↦ σ (u z)) τ - c * deriv (deriv u) τ - deriv (deriv (deriv u)) τ) / r := by
      calc s ^ 2 * deriv u τ / r = -s * deriv u τ * (-s / r) := by ring
        _ = deriv (fun z ↦ σ (u z)) τ / r + ε * (-s * deriv (deriv u) τ / (r * r)) -
              δ * (deriv (deriv (deriv u)) τ / (r * δ)) := heq
        _ = _ := by dsimp [c]; field_simp [hr_ne, hδ.ne']; ring
    have heq3 : s ^ 2 * deriv u τ =
        deriv (fun z ↦ σ (u z)) τ - c * deriv (deriv u) τ - deriv (deriv (deriv u)) τ := by
      have hmul := congrArg (· * r) heq2
      field_simp [hr_ne] at hmul; exact hmul
    have hG1 : HasDerivAt G (deriv (deriv (deriv u)) τ + c * deriv (deriv u) τ -
        (deriv (fun z ↦ σ (u z)) τ - s ^ 2 * deriv u τ)) τ :=
      (((hddu_diff τ).hasDerivAt.add ((hdu_diff τ).hasDerivAt.const_mul c)).sub
        (((hσu_diff τ).hasDerivAt.sub_const (σ uₗ)).sub
          (((hu_diff τ).hasDerivAt.sub_const uₗ).const_mul (s ^ 2)))).congr_deriv (by ring)
    rw [hG1.deriv]; linarith
  have hG_const := is_const_of_deriv_eq_zero hG_diff hG_deriv
  have hcdv : ∀ z, c * deriv u z = -(ε / r) * deriv v z := fun z ↦ by
    rw [hdv_du z]; dsimp [c]; ring
  have hG_bot : Tendsto G atBot (𝓝 0) := by
    have h1 : Tendsto (fun z ↦ c * deriv u z) atBot (𝓝 0) := by
      rw [show (fun z ↦ c * deriv u z) = fun z ↦ -(ε / r) * deriv v z from funext hcdv]
      simpa using hdv_bot.const_mul (-(ε / r))
    have h2 : Tendsto (fun z ↦ σ (u z) - σ uₗ - s ^ 2 * (u z - uₗ)) atBot (𝓝 0) := by
      have h2' := ((hσₗ.tendsto.comp hu_bot).sub (tendsto_const_nhds (x := σ uₗ))).sub
        ((hu_bot.sub (tendsto_const_nhds (x := uₗ))).const_mul (s ^ 2))
      simpa using h2'
    simpa [G] using (hddu_bot.add h1).sub h2
  have hG_zero : ∀ τ, G τ = 0 := fun τ ↦
    tendsto_nhds_unique (tendsto_const_nhds.congr fun z ↦ hG_const τ z) hG_bot
  have hode : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) c u := fun τ ↦ by
    refine ⟨(hu_diff τ).hasDerivAt, ?_⟩
    have hGτ := hG_zero τ
    have heq : -c * deriv u τ - twForce σ uₗ s (u τ) = deriv (deriv u) τ := by
      dsimp [G] at hGτ; simp only [twForce_apply]; linarith
    rw [heq]; exact (hdu_diff τ).hasDerivAt
  have hrh2 : -s * (vᵣ - vₗ) = σ uᵣ - σ uₗ := by
    have h1 : Tendsto (fun z ↦ c * deriv u z) atTop (𝓝 0) := by
      rw [show (fun z ↦ c * deriv u z) = fun z ↦ -(ε / r) * deriv v z from funext hcdv]
      simpa using hdv_top.const_mul (-(ε / r))
    have h2 : Tendsto (fun z ↦ σ (u z) - σ uₗ - s ^ 2 * (u z - uₗ)) atTop
        (𝓝 (σ uᵣ - σ uₗ - s ^ 2 * (uᵣ - uₗ))) :=
      ((hσᵣ.tendsto.comp hu_top).sub (tendsto_const_nhds (x := σ uₗ))).sub
        ((hu_top.sub (tendsto_const_nhds (x := uₗ))).const_mul (s ^ 2))
    have hG_top : Tendsto G atTop (𝓝 (0 + 0 - (σ uᵣ - σ uₗ - s ^ 2 * (uᵣ - uₗ)))) :=
      (hddu_top.add h1).sub h2
    have h0 := tendsto_nhds_unique hG_top
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun z ↦ (hG_zero z).symm)
    calc -s * (vᵣ - vₗ) = -s * (-s * (uᵣ - uₗ)) := by rw [hrh1]
      _ = s ^ 2 * (uᵣ - uₗ) := by ring
      _ = σ uᵣ - σ uₗ := by linarith
  exact ⟨hv_rel, ⟨hrh1, hrh2⟩, hode⟩

end TravelingWaveODE

/-! ### 4. Structural Hypotheses, Genuine Nonlinearity, and Benchmark Witness -/

section Hypotheses

/-- Strict Lax 2-shock hypothesis `(H_L)`: `0 < s`, `0 < σ'(uᵣ)`, and `√(σ'(uᵣ)) < s < √(σ'(uₗ))`.
-/
def HasLaxTwoShockCond (σ : ℝ → ℝ) (uₗ uᵣ s : ℝ) : Prop :=
  0 < s ∧ 0 < deriv σ uᵣ ∧ Real.sqrt (deriv σ uᵣ) < s ∧ s < Real.sqrt (deriv σ uₗ)

/-- Defining equation for `HasLaxTwoShockCond`. -/
theorem hasLaxTwoShockCond_def (σ : ℝ → ℝ) (uₗ uᵣ s : ℝ) :
    HasLaxTwoShockCond σ uₗ uᵣ s =
      (0 < s ∧ 0 < deriv σ uᵣ ∧ Real.sqrt (deriv σ uᵣ) < s ∧ s < Real.sqrt (deriv σ uₗ)) := rfl

@[simp, grind =]
theorem hasLaxTwoShockCond_iff {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} :
    HasLaxTwoShockCond σ uₗ uᵣ s ↔
      0 < s ∧ 0 < deriv σ uᵣ ∧ Real.sqrt (deriv σ uᵣ) < s ∧ s < Real.sqrt (deriv σ uₗ) := Iff.rfl

theorem HasLaxTwoShockCond.deriv_left_pos {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ}
    (hL : HasLaxTwoShockCond σ uₗ uᵣ s) : 0 < deriv σ uₗ :=
  Real.sqrt_pos.mp (hL.1.trans hL.2.2.2)

theorem hasLaxTwoShockCond_iff_isLaxTwoShock (σ : ℝ → ℝ) (uₗ uᵣ s : ℝ) :
    HasLaxTwoShockCond σ uₗ uᵣ s ↔ IsLaxTwoShock σ uₗ uᵣ s :=
  ⟨fun h ↦ ⟨h.1, h.deriv_left_pos, h.2.1, h.2.2.1, h.2.2.2⟩,
    fun h ↦ ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

theorem HasLaxTwoShockCond.sq_lt_deriv_left {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ}
    (hL : HasLaxTwoShockCond σ uₗ uᵣ s) : s ^ 2 < deriv σ uₗ := by
  have h1 : s ^ 2 < (Real.sqrt (deriv σ uₗ)) ^ 2 :=
    sq_lt_sq' (by linarith [hL.1, Real.sqrt_nonneg (deriv σ uₗ)]) hL.2.2.2
  rwa [Real.sq_sqrt hL.deriv_left_pos.le] at h1

theorem HasLaxTwoShockCond.deriv_right_lt_sq {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ}
    (hL : HasLaxTwoShockCond σ uₗ uᵣ s) : deriv σ uᵣ < s ^ 2 := by
  have h1 : (Real.sqrt (deriv σ uᵣ)) ^ 2 < s ^ 2 :=
    sq_lt_sq' (by linarith [Real.sqrt_nonneg (deriv σ uᵣ), hL.1]) hL.2.2.1
  rwa [Real.sq_sqrt hL.2.1.le] at h1

/-- Under `(H_L)`, `φ'(uₗ) = s² - σ'(uₗ) < 0`. -/
theorem HasLaxTwoShockCond.deriv_twForce_left_neg {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ}
    (hL : HasLaxTwoShockCond σ uₗ uᵣ s) : deriv (twForce σ uₗ s) uₗ < 0 := by
  rw [deriv_twForce (differentiableAt_of_deriv_ne_zero hL.deriv_left_pos.ne')]
  linarith [hL.sq_lt_deriv_left]

/-- Under `(H_L)`, `φ'(uᵣ) = s² - σ'(uᵣ) > 0`. -/
theorem HasLaxTwoShockCond.deriv_twForce_right_pos {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ}
    (hL : HasLaxTwoShockCond σ uₗ uᵣ s) : 0 < deriv (twForce σ uₗ s) uᵣ := by
  rw [deriv_twForce (differentiableAt_of_deriv_ne_zero hL.2.1.ne')]
  linarith [hL.deriv_right_lt_sq]

/-- Strict Wendroff E-condition `(H_{sE})` on `(uₗ, uᵣ)`:
`σ(u) - σ(uₗ) - s² (u - uₗ) > 0` for all `u ∈ (uₗ, uᵣ)`. -/
def HasStrictWendroffE (σ : ℝ → ℝ) (uₗ uᵣ s : ℝ) : Prop :=
  ∀ u ∈ Set.Ioo uₗ uᵣ, 0 < σ u - σ uₗ - s ^ 2 * (u - uₗ)

/-- Defining equation for `HasStrictWendroffE`. -/
theorem hasStrictWendroffE_def (σ : ℝ → ℝ) (uₗ uᵣ s : ℝ) :
    HasStrictWendroffE σ uₗ uᵣ s =
      (∀ u ∈ Set.Ioo uₗ uᵣ, 0 < σ u - σ uₗ - s ^ 2 * (u - uₗ)) := rfl

@[simp, grind =]
theorem hasStrictWendroffE_iff {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} :
    HasStrictWendroffE σ uₗ uᵣ s ↔
      ∀ u ∈ Set.Ioo uₗ uᵣ, 0 < σ u - σ uₗ - s ^ 2 * (u - uₗ) := Iff.rfl

theorem HasStrictWendroffE.twForce_neg_of_mem_Ioo {σ : ℝ → ℝ} {uₗ uᵣ s u : ℝ}
    (hE : HasStrictWendroffE σ uₗ uᵣ s) (hu : u ∈ Set.Ioo uₗ uᵣ) : twForce σ uₗ s u < 0 := by
  simpa [twForce_apply] using hE u hu

/-- `(H_{sE})` implies the Wendroff E-condition `IsWendroffETwoShock` for a 2-shock with
Rankine-Hugoniot end states. -/
theorem HasStrictWendroffE.wendroffE {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ s : ℝ}
    (hE : HasStrictWendroffE σ uₗ uᵣ s) (hs : 0 < s) (hlu : uₗ < uᵣ)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) : IsWendroffETwoShock σ uₗ uᵣ s := by
  rw [isWendroffETwoShock_iff_nonneg_nonpos]
  refine ⟨hs, hlu, fun u hu ↦ ?_⟩
  have hrhm := rh_sq_mul_sub hrh
  rcases eq_or_lt_of_le hu.1 with rfl | h1
  · exact ⟨by simp, by linarith⟩
  · rcases eq_or_lt_of_le hu.2 with rfl | h2
    · exact ⟨by linarith, by simp⟩
    · have hpos := hE u ⟨h1, h2⟩; exact ⟨hpos.le, by linarith⟩

/-- Outer potential barrier hypothesis `(H_{oE})`: `uᵣ < u_s`, `Φ(u_s) = Φ(uₗ)`, and
`σ(u) - σ(uᵣ) - s² (u - uᵣ) < 0` for all `u ∈ (uᵣ, u_s)`. -/
def HasOuterPotentialBarrier (σ : ℝ → ℝ) (uₗ uᵣ u_s s : ℝ) : Prop :=
  uᵣ < u_s ∧ twPotential σ uₗ uᵣ s u_s = twPotential σ uₗ uᵣ s uₗ ∧
    ∀ u ∈ Set.Ioo uᵣ u_s, σ u - σ uᵣ - s ^ 2 * (u - uᵣ) < 0

/-- Defining equation for `HasOuterPotentialBarrier`. -/
theorem hasOuterPotentialBarrier_def (σ : ℝ → ℝ) (uₗ uᵣ u_s s : ℝ) :
    HasOuterPotentialBarrier σ uₗ uᵣ u_s s =
      (uᵣ < u_s ∧ twPotential σ uₗ uᵣ s u_s = twPotential σ uₗ uᵣ s uₗ ∧
        ∀ u ∈ Set.Ioo uᵣ u_s, σ u - σ uᵣ - s ^ 2 * (u - uᵣ) < 0) := rfl

@[simp, grind =]
theorem hasOuterPotentialBarrier_iff {σ : ℝ → ℝ} {uₗ uᵣ u_s s : ℝ} :
    HasOuterPotentialBarrier σ uₗ uᵣ u_s s ↔
      uᵣ < u_s ∧ twPotential σ uₗ uᵣ s u_s = twPotential σ uₗ uᵣ s uₗ ∧
        ∀ u ∈ Set.Ioo uᵣ u_s, σ u - σ uᵣ - s ^ 2 * (u - uᵣ) < 0 := Iff.rfl

/-- Under `(H_{oE})` and Rankine-Hugoniot, the forcing `φ(u)` is strictly positive on `(uᵣ, u_s)`.
-/
theorem HasOuterPotentialBarrier.twForce_pos_of_mem_Ioo {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s u : ℝ}
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hu : u ∈ Set.Ioo uᵣ u_s) :
    0 < twForce σ uₗ s u := by
  rw [twForce_eq_sub_right_of_rh hrh]; linarith [hO.2.2 u hu]

private lemma strictAntiOn_deriv_of_gn {σ : ℝ → ℝ} {uₗ : ℝ}
    (hσ : ContDiffOn ℝ 2 σ (Set.Ici uₗ)) (hσ'' : ∀ u ≥ uₗ, deriv (deriv σ) u < 0)
    (hσ' : ∀ u ≥ uₗ, 0 < deriv σ u) : StrictAntiOn (deriv σ) (Set.Ici uₗ) := by
  have hdw : EqOn (deriv σ) (derivWithin σ (Set.Ici uₗ)) (Set.Ici uₗ) := fun u hu ↦
    (((differentiableAt_of_deriv_ne_zero (hσ' u hu).ne').hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ici uₗ u hu)).symm
  have hcont := (hσ.continuousOn_derivWithin (uniqueDiffOn_Ici uₗ) (by norm_num)).congr hdw
  refine strictAntiOn_of_deriv_neg (convex_Ici uₗ) hcont fun x hx ↦ ?_
  rw [interior_Ici] at hx; exact hσ'' x hx.le

/-- Genuine nonlinearity `(H_{gn})` (`σ'' < 0`, `σ' > 0`, `uₗ < uᵣ`, `s > 0`, Rankine-Hugoniot)
implies `(H_L)`, `(H_{sE})`, `vₗ > vᵣ`, and the existence of an outer potential barrier `u_s > uᵣ`
with `φ(u_s) > 0`. -/
theorem shock_hypotheses_of_gn {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ s : ℝ}
    (hσ : ContDiffOn ℝ 2 σ (Set.Ici uₗ)) (hσ'' : ∀ u ≥ uₗ, deriv (deriv σ) u < 0)
    (hσ' : ∀ u ≥ uₗ, 0 < deriv σ u) (hlu : uₗ < uᵣ)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hs : 0 < s) :
    HasLaxTwoShockCond σ uₗ uᵣ s ∧ HasStrictWendroffE σ uₗ uᵣ s ∧ vᵣ < vₗ ∧
      ∃ u_s, HasOuterPotentialBarrier σ uₗ uᵣ u_s s ∧ 0 < twForce σ uₗ s u_s := by
  have hdiff : ∀ u ≥ uₗ, DifferentiableAt ℝ σ u := fun u hu ↦
    differentiableAt_of_deriv_ne_zero (hσ' u hu).ne'
  have hanti := strictAntiOn_deriv_of_gn hσ hσ'' hσ'
  have hLax : HasLaxTwoShockCond σ uₗ uᵣ s := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope σ hlu
      (hσ.continuousOn.mono Icc_subset_Ici_self)
      fun x hx ↦ (hdiff x hx.1.le).differentiableWithinAt
    have hξ_sq : deriv σ ξ = s ^ 2 := by rw [hslope, rh_sq_speed hrh hlu.ne']
    have hlt1 : deriv σ uᵣ < s ^ 2 := hξ_sq ▸ hanti hξ.1.le hlu.le hξ.2
    have hlt2 : s ^ 2 < deriv σ uₗ := hξ_sq ▸ hanti le_rfl hξ.1.le hξ.1
    exact ⟨hs, hσ' uᵣ hlu.le,
      by simpa [Real.sqrt_sq hs.le] using Real.sqrt_lt_sqrt (hσ' uᵣ hlu.le).le hlt1,
      by simpa [Real.sqrt_sq hs.le] using Real.sqrt_lt_sqrt (sq_nonneg s) hlt2⟩
  let g : ℝ → ℝ := fun u ↦ σ u - σ uₗ - s ^ 2 * (u - uₗ)
  have hg_cont := continuousOn_integrand σ uₗ s hσ.continuousOn
  have hg_deriv : ∀ u ≥ uₗ, HasDerivAt g (deriv σ u - s ^ 2) u := fun u hu ↦
    (((hdiff u hu).hasDerivAt.sub_const (σ uₗ)).sub
      (((hasDerivAt_id u).sub_const uₗ).const_mul (s ^ 2))).congr_deriv (by ring)
  have hg_left : g uₗ = 0 := by simp [g]
  have hg_right : g uᵣ = 0 := by simp only [g]; linarith [rh_sq_mul_sub hrh]
  have hsE : HasStrictWendroffE σ uₗ uᵣ s := fun u hu ↦ by
    obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_deriv_eq_slope g hu.1
      (hg_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr le_rfl)))
      fun x hx ↦ (hg_deriv x hx.1.le).differentiableAt.differentiableWithinAt
    obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_deriv_eq_slope g hu.2
      (hg_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hu.1.le)))
      fun x hx ↦ (hg_deriv x (hu.1.le.trans hx.1.le)).differentiableAt.differentiableWithinAt
    have hdg_lt : deriv g ξ₂ < deriv g ξ₁ := by
      rw [(hg_deriv ξ₁ hξ₁.1.le).deriv, (hg_deriv ξ₂ (hu.1.le.trans hξ₂.1.le)).deriv]
      linarith [hanti hξ₁.1.le (hu.1.le.trans hξ₂.1.le) (hξ₁.2.trans hξ₂.1)]
    by_contra hle
    have hnonpos := not_lt.mp hle
    have hq1 : g u / (u - uₗ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnonpos (sub_pos.mpr hu.1).le
    have hq2 : 0 ≤ -g u / (uᵣ - u) := div_nonneg (neg_nonneg.mpr hnonpos) (sub_pos.mpr hu.2).le
    rw [hg_left, sub_zero] at hslope₁; rw [hg_right, zero_sub] at hslope₂; linarith
  have hv_lt : vᵣ < vₗ := by
    have hv := rh_vel_eq hrh; have hmul := mul_pos hs (sub_pos.mpr hlu); linarith
  have hoE : ∃ u_s, HasOuterPotentialBarrier σ uₗ uᵣ u_s s ∧ 0 < twForce σ uₗ s u_s := by
    let αᵣ : ℝ := s ^ 2 - deriv σ uᵣ
    have hαᵣ : 0 < αᵣ := by linarith [hLax.deriv_right_lt_sq]
    have htw_lb : ∀ u > uᵣ, αᵣ * (u - uᵣ) < twForce σ uₗ s u := fun u hu ↦ by
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hu
        (hg_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hlu.le)))
        fun x hx ↦ (hg_deriv x (hlu.le.trans hx.1.le)).differentiableAt.differentiableWithinAt
      have hσ_lt := hanti hlu.le (hlu.le.trans hξ.1.le) hξ.1
      rw [hg_right, sub_zero, (hg_deriv ξ (hlu.le.trans hξ.1.le)).deriv] at hslope
      have hmul := (div_lt_iff₀ (sub_pos.mpr hu)).mp (by linarith : g u / (u - uᵣ) < -αᵣ)
      have htw_eq : twForce σ uₗ s u = -g u := rfl
      linarith
    let E₀ : ℝ := twPotential σ uₗ uᵣ s uₗ
    have hE₀_pos : 0 < E₀ := by
      have hm : (uₗ + uᵣ) / 2 ∈ Set.Ioo uₗ uᵣ := ⟨by linarith, by linarith⟩
      exact intervalIntegral.integral_pos hlu (hg_cont.mono Icc_subset_Ici_self) (fun z hz ↦ by
        rcases eq_or_lt_of_le hz.2 with rfl | h2
        · exact hg_right.ge
        · exact (hsE z ⟨hz.1, h2⟩).le) ⟨(uₗ + uᵣ) / 2, Ioo_subset_Icc_self hm, hsE _ hm⟩
    let B : ℝ := uᵣ + Real.sqrt (2 * E₀ / αᵣ) + 1
    have hB_gt : uᵣ < B := by have := Real.sqrt_nonneg (2 * E₀ / αᵣ); dsimp [B]; linarith
    have hΦ_B : E₀ < twPotential σ uₗ uᵣ s B := by
      rw [twPotential_eq_integral_twForce]
      have hint_lb : IntervalIntegrable (fun z ↦ αᵣ * (z - uᵣ)) volume uᵣ B :=
        (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable uᵣ B
      have hint_tw : IntervalIntegrable (twForce σ uₗ s) volume uᵣ B :=
        (continuousOn_twForce (hσ.continuousOn.mono (by
          rw [uIcc_of_le hB_gt.le]
          exact Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hlu.le)))).intervalIntegrable
      have hmono := intervalIntegral.integral_mono_on hB_gt.le hint_lb hint_tw fun z hz ↦ by
        rcases eq_or_lt_of_le hz.1 with rfl | hz_gt
        · rw [sub_self, mul_zero, twForce_right_of_rh hrh]
        · exact (htw_lb z hz_gt).le
      have hquad : ∫ z in uᵣ..B, αᵣ * (z - uᵣ) = αᵣ * (B - uᵣ) ^ 2 / 2 := by
        have hder : ∀ z ∈ uIcc uᵣ B,
            HasDerivAt (fun x ↦ αᵣ * (x - uᵣ) ^ 2 / 2) (αᵣ * (z - uᵣ)) z := fun z _ ↦
          ((((hasDerivAt_id z).sub_const uᵣ).pow 2).const_mul αᵣ |>.div_const 2).congr_deriv
            (by simp; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_lb]; ring
      have hB_sq : 2 * E₀ / αᵣ < (B - uᵣ) ^ 2 := by
        have h2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * E₀ / αᵣ)])
          (by dsimp [B]; linarith : Real.sqrt (2 * E₀ / αᵣ) < B - uᵣ)
        rwa [Real.sq_sqrt (by positivity)] at h2
      have hE_lt : E₀ < αᵣ * (B - uᵣ) ^ 2 / 2 := by linarith [(div_lt_iff₀' hαᵣ).mp hB_sq]
      linarith
    have hΦ_cont : ContinuousOn (twPotential σ uₗ uᵣ s) (Set.Icc uᵣ B) :=
      (continuous_twPotential_of_continuousOn (convex_Ici uₗ) hlu.le hσ.continuousOn).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hlu.le))
    obtain ⟨u_s, hu_s_mem, hu_s_eq⟩ := intermediate_value_Ioo hB_gt.le hΦ_cont
      (by rw [twPotential_right]; exact ⟨hE₀_pos, hΦ_B⟩)
    refine ⟨u_s, ⟨hu_s_mem.1, hu_s_eq, fun u hu ↦ ?_⟩,
      lt_trans (mul_pos hαᵣ (sub_pos.mpr hu_s_mem.1)) (htw_lb u_s hu_s_mem.1)⟩
    rw [← neg_neg (σ u - σ uᵣ - s ^ 2 * (u - uᵣ)), ← twForce_eq_sub_right_of_rh hrh u]
    linarith [lt_trans (mul_pos hαᵣ (sub_pos.mpr hu.1)) (htw_lb u hu.1)]
  exact ⟨hLax, hsE, hv_lt, hoE⟩

/-- Concrete non-vacuity witness for `σ(u) = √u`, `uₗ = 4`, `uᵣ = 5`, `s = √(√5 - 2)`, `vₗ = 1`,
and `vᵣ = 1 - s`, verifying `(H_{gn})`, `(H_L)`, `(H_{sE})`, `IsWendroffETwoShock`, and
`(H_{oE})`. -/
theorem sqrtStress_witness :
    let σ : ℝ → ℝ := Real.sqrt
    let uₗ : ℝ := 4
    let uᵣ : ℝ := 5
    let s : ℝ := Real.sqrt (Real.sqrt 5 - 2)
    let vₗ : ℝ := 1
    let vᵣ : ℝ := 1 - s
    ContDiffOn ℝ 2 σ (Set.Ici uₗ) ∧
      (∀ u ≥ uₗ, deriv (deriv σ) u < 0) ∧
      (∀ u ≥ uₗ, 0 < deriv σ u) ∧
      uₗ < uᵣ ∧
      0 < s ∧
      IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s ∧
      HasLaxTwoShockCond σ uₗ uᵣ s ∧
      HasStrictWendroffE σ uₗ uᵣ s ∧
      IsWendroffETwoShock σ uₗ uᵣ s ∧
      vᵣ < vₗ ∧
      ∃ u_s, HasOuterPotentialBarrier σ uₗ uᵣ u_s s ∧ 0 < twForce σ uₗ s u_s := by
  intro σ uₗ uᵣ s vₗ vᵣ
  have h5_gt : (2 : ℝ) < Real.sqrt 5 := by
    have hsq := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) < 5)
    simpa [show (4 : ℝ) = 2 ^ 2 by norm_num] using hsq
  have hs2_pos : 0 < Real.sqrt 5 - 2 := sub_pos.mpr h5_gt
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs2_pos
  have hs_sq : s ^ 2 = Real.sqrt 5 - 2 := Real.sq_sqrt hs2_pos.le
  have hσ_cd : ContDiffOn ℝ 2 σ (Set.Ici uₗ) := fun u hu ↦
    (Real.contDiffAt_sqrt (by linarith [Set.mem_Ici.mp hu] : u ≠ 0)).contDiffWithinAt
  have hσ' : ∀ u ≥ uₗ, 0 < deriv σ u := fun u hu ↦ by
    rw [(Real.hasDerivAt_sqrt (by linarith : u ≠ 0)).deriv]; positivity
  have hσ'' : ∀ u ≥ uₗ, deriv (deriv σ) u < 0 := fun u hu ↦ by
    have hu_pos : 0 < u := by linarith
    have heq : deriv σ =ᶠ[𝓝 u] fun x ↦ (2 * Real.sqrt x)⁻¹ :=
      eventually_of_mem (Ioi_mem_nhds hu_pos) fun x hx ↦ by
        rw [(Real.hasDerivAt_sqrt hx.ne').deriv, one_div]
    have h2 : HasDerivAt (fun x ↦ (2 * Real.sqrt x)⁻¹)
        (-(2 * (1 / (2 * Real.sqrt u))) / (2 * Real.sqrt u) ^ 2) u :=
      ((Real.hasDerivAt_sqrt hu_pos.ne').const_mul 2).inv (by positivity)
    rw [(h2.congr_of_eventuallyEq heq).deriv]
    have hrt : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    apply div_neg_of_neg_of_pos
    · linarith [one_div_pos.mpr (by positivity : 0 < 2 * Real.sqrt u)]
    · positivity
  have hlu : uₗ < uᵣ := by norm_num [uₗ, uᵣ]
  have hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s := by
    refine ⟨by dsimp [uₗ, uᵣ, vₗ, vᵣ]; ring, ?_⟩
    have hσ4 : σ uₗ = 2 := by
      dsimp [σ, uₗ]; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc -s * (vᵣ - vₗ) = s ^ 2 := by dsimp [vₗ, vᵣ]; ring
      _ = Real.sqrt 5 - 2 := hs_sq
      _ = σ uᵣ - σ uₗ := by rw [hσ4]
  obtain ⟨hLax, hsE, hv_lt, hoE⟩ :=
    shock_hypotheses_of_gn hσ_cd hσ'' hσ' hlu hrh hs_pos
  exact ⟨hσ_cd, hσ'', hσ', hlu, hs_pos, hrh, hLax, hsE, hsE.wendroffE hs_pos hlu hrh, hv_lt, hoE⟩

end Hypotheses

end Papers.arxiv_2301_00197
