/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Lorenzi, Fiona R. Macfarlane, Kevin
   J. Painter, "Derivation and travelling wave analysis of phenotype-structured haptotaxis
   models of cancer invasion", arXiv:2310.19933, https://arxiv.org/abs/2310.19933, DOI:
   https://doi.org/10.1017/S0956792524000056. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2310_19933.IndividualBased

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Simulation Set-Up, Rescaled IB Bridge, and Gaussian Initial Conditions

Formalizes the numerical simulation set-up, coupled individual-based to rescaled continuum
parameter scaling, quadratic benchmark trade-off functions, probability/CFL admissibility across
the tested asymptotic regime, and Gaussian-localized initial conditions under standard Lean axioms
from T. Lorenzi, F. R. Macfarlane, and K. J. Painter, *Derivation and travelling wave analysis of
phenotype-structured haptotaxis models of cancer invasion* (`arXiv:2310.19933v2`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2310_19933`:
* Rescaled IB–continuum bridge: `rescaledIbTime`, `rescaledIbPopDensity`,
  `rescaledIbCellDensity`, `rescaledRandProb`, `rescaledHaptoScale`, `rescaledPhenoProb`,
  `rescaledRandProb_bridge`, `rescaledHaptoScale_bridge`, `rescaledPhenoProb_bridge`, and
  `rescaledParameters_continuum_bridge`.
* Benchmark simulation parameters and trade-off functions: `simTimeHorizon`, `simSpaceBound`,
  `simPhenoBound`, `simDeltaX`, `simDeltaY`, `simPhenoGridMax`, `simTau`, `simAlpha`, `simZeta`,
  `simPMin`, `simKappaM`, `simKappaE`, `simEMax`, `simHaptoSensitivity`, `simGrowthShape`,
  `simMdeSecretion`, `simEpsilonSet`, structural assumption witnesses
  (`simHaptoSensitivity_isHaptotacticSensitivity`, `simGrowthShape_isPhenotypeGrowthShape`,
  `simMdeSecretion_isMdeSecretionRate`, `simGrowthRate_isGrowthRateAssumptions`), and
  `simParameters_admissible_for_all_eps`.
* Gaussian-localized initial conditions: `ibGaussianNormConst`, `ibGaussianNormConst_pos`,
  `ibGaussianNormConst_mul_integral`, `one_le_ibGaussianNormConst_one`, `ibInitialProfileF`,
  `ibInitialCellCount`, `ibInitialCellCount_coe_int`, `ibInitialCellCount_le_zero`,
  `ibInitialCellDensity_le_zero`, `isGreatest_ibInitialCellDensity`, `simYBar0`, `simA0`,
  `simInitialMde`, `simInitialEcm`, `simInitialCellDensity`, `simInitialRhoMax`,
  `two_thousand_le_simInitialRhoMax`, `simInitialRhoMax_pos`, `simInitialEcm_mem_Icc`,
  `simProlifRandWalk_density_le_simInitialRhoMax`,
  `simProlifRandWalk_unrescaled_density_le_simInitialRhoMax`, `simMde_nonneg_of_seq`, and
  `simMde_rescaled_cfl_fails`.

## Source correspondence

* `Arxiv_Final.tex` (`arXiv:2310.19933v2`):
  * Section 5.1.1 (rescaled lattice variables and coupled parameter schedule bridging
    Eq. (3.1) and Eq. (4.1)): `rescaledIbTime`,
    `rescaledIbPopDensity`, `rescaledIbCellDensity`, `rescaledRandProb`, `rescaledHaptoScale`,
    `rescaledPhenoProb`, `rescaledParameters_continuum_bridge`.
  * Section 5.1.1 (simulation grid constants, quadratic model choices, and discrete stability
    across `ε ∈ {10⁻², 5 × 10⁻³, 10⁻³}`): `simTimeHorizon`, `simSpaceBound`, `simPhenoBound`,
    `simDeltaX`, `simDeltaY`, `simPhenoGridMax`, `simTau`, `simAlpha`, `simZeta`, `simPMin`,
    `simKappaM`, `simKappaE`, `simEMax`, `simHaptoSensitivity`, `simGrowthShape`,
    `simMdeSecretion`, `simEpsilonSet`, `simParameters_admissible_for_all_eps`,
    `simMde_rescaled_cfl_fails`.
  * Section 5.1.2 (Eq. (5.4), Gaussian normalization, initial cell counts, spatial
    maximum at `i = 0`, and initial MDE/ECM profiles): `ibGaussianNormConst`,
    `ibGaussianNormConst_mul_integral`, `ibInitialProfileF`, `ibInitialCellCount`,
    `ibInitialCellDensity_le_zero`, `isGreatest_ibInitialCellDensity`, `simInitialRhoMax`,
    `simInitialRhoMax_pos`, `simInitialEcm_mem_Icc`.

## Formalization Notes

* Section 5.1.1 (`Arxiv_Final.tex`, lines 473–485, `arXiv:2310.19933v2`): the rescaled
  time-grid remark `t_k ↦ t_k / ε = k * τ / ε` (line 473) introduces a clock-step `τ / ε`
  in the unrescaled time variable, whereas the coupled parameter schedule
  `(θ, η, β) = ((2 τ / Δx²) ε², (2 EMax τ / Δx²) ε, (2 τ / Δy²) ε²)` (line 482) and the
  choice `τ = Δx² / 2` (line 485) satisfy Eq. (3.1)–(4.1)
  with unrescaled IB time-step `τ`. Both `simTau / ε`
  (`simProlifRandWalk_density_le_simInitialRhoMax`) and `simTau`
  (`simProlifRandWalk_unrescaled_density_le_simInitialRhoMax`) satisfy the
  cell-proliferation CFL condition `step * α ≤ 1` for `ε ∈ simEpsilonSet`, whereas for the
  explicit-Euler MDE step `ibMdeStep` with `D_M = ε`, the unrescaled step `simTau` satisfies the
  CFL bound `simTau * (2 * ε / Δx² + κ_M) ≤ 1` (`simMde_nonneg_of_seq`), while the rescaled
  step `simTau / ε` violates it for every `ε > 0` (`simMde_rescaled_cfl_fails`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_19933

open MeasureTheory
open scoped Interval

/-! ### 1. Rescaled Individual-Based to Continuum Bridge -/

section RescaledBridge

/-- Rescaled discrete time point `t_k / ε = k * τ / ε` matching the hyperbolic long-time scaling
of the asymptotic continuum system. -/
def rescaledIbTime (ε τ : ℝ) (k : ℕ) : ℝ := latticeTime τ k / ε
theorem rescaledIbTime_def (ε τ : ℝ) : rescaledIbTime ε τ = fun k : ℕ ↦ latticeTime τ k / ε := by
  rfl
@[simp, grind =] theorem rescaledIbTime_apply (ε τ : ℝ) (k : ℕ) :
    rescaledIbTime ε τ k = latticeTime τ k / ε := by rfl

/-- Explicit step representation `t_k / ε = k * (τ / ε)`. -/
theorem rescaledIbTime_eq_mul_div (ε τ : ℝ) (k : ℕ) :
    rescaledIbTime ε τ k = (k : ℝ) * (τ / ε) := by
  rw [rescaledIbTime_apply, latticeTime_apply, mul_div_assoc]

/-- Rescaled discrete cell population density `n_{ε,i,j}^k = N_{ε,i,j}^k / (Δx * Δy)` for time-
indexed integer cell counts `Nε`. -/
def rescaledIbPopDensity (Δx Δy : ℝ) (Nε : ℕ → ℤ → ℕ → ℕ) (k : ℕ) (i : ℤ) (j : ℕ) : ℝ :=
  ibCellPopDensity Δx Δy (Nε k) i j
theorem rescaledIbPopDensity_def (Δx Δy : ℝ) (Nε : ℕ → ℤ → ℕ → ℕ) :
    rescaledIbPopDensity Δx Δy Nε = fun k i j ↦ ibCellPopDensity Δx Δy (Nε k) i j := by rfl
@[simp, grind =]
theorem rescaledIbPopDensity_apply (Δx Δy : ℝ) (Nε : ℕ → ℤ → ℕ → ℕ) (k : ℕ) (i : ℤ) (j : ℕ) :
    rescaledIbPopDensity Δx Δy Nε k i j = ibCellPopDensity Δx Δy (Nε k) i j := by rfl

/-- Rescaled discrete total cell density `ρ_{ε,i}^k = Δy * ∑_{j=0}^J n_{ε,i,j}^k`. -/
def rescaledIbCellDensity (Δy : ℝ) (J : ℕ) (nε : ℕ → ℤ → ℕ → ℝ) (k : ℕ) (i : ℤ) : ℝ :=
  ibCellDensity Δy J (nε k) i
theorem rescaledIbCellDensity_def (Δy : ℝ) (J : ℕ) (nε : ℕ → ℤ → ℕ → ℝ) :
    rescaledIbCellDensity Δy J nε = fun k i ↦ ibCellDensity Δy J (nε k) i := by rfl
@[simp, grind =]
theorem rescaledIbCellDensity_apply (Δy : ℝ) (J : ℕ) (nε : ℕ → ℤ → ℕ → ℝ) (k : ℕ) (i : ℤ) :
    rescaledIbCellDensity Δy J nε k i = ibCellDensity Δy J (nε k) i := by rfl

/-- Cancellation of `Δy` in the rescaled total cell density associated with integer agent counts:
`ρ_{ε,i}^k = (∑_{j=0}^J N_{ε,i,j}^k) / Δx`. -/
theorem rescaledIbCellDensity_rescaledIbPopDensity {Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy)
    (J : ℕ) (Nε : ℕ → ℤ → ℕ → ℕ) (k : ℕ) (i : ℤ) :
    rescaledIbCellDensity Δy J (rescaledIbPopDensity Δx Δy Nε) k i =
      (∑ j ∈ Finset.range (J + 1), (Nε k i j : ℝ)) / Δx := by
  rw [rescaledIbCellDensity_apply, rescaledIbPopDensity_def]
  exact ibCellDensity_ibCellPopDensity hΔx hΔy J (Nε k) i

/-- Rescaled undirected spatial movement probability parameter `θ = (2 * τ / Δx^2) * ε^2`. -/
def rescaledRandProb (τ Δx ε : ℝ) : ℝ := (2 * τ / Δx ^ 2) * ε ^ 2
theorem rescaledRandProb_def (τ Δx : ℝ) :
    rescaledRandProb τ Δx = fun ε : ℝ ↦ (2 * τ / Δx ^ 2) * ε ^ 2 := by rfl
@[simp, grind =] theorem rescaledRandProb_apply (τ Δx ε : ℝ) :
    rescaledRandProb τ Δx ε = (2 * τ / Δx ^ 2) * ε ^ 2 := by rfl

/-- Rescaled haptotactic movement scaling parameter `η = (2 * EMax * τ / Δx^2) * ε`. -/
def rescaledHaptoScale (EMax τ Δx ε : ℝ) : ℝ := (2 * EMax * τ / Δx ^ 2) * ε
theorem rescaledHaptoScale_def (EMax τ Δx : ℝ) :
    rescaledHaptoScale EMax τ Δx = fun ε : ℝ ↦ (2 * EMax * τ / Δx ^ 2) * ε := by rfl
@[simp, grind =] theorem rescaledHaptoScale_apply (EMax τ Δx ε : ℝ) :
    rescaledHaptoScale EMax τ Δx ε = (2 * EMax * τ / Δx ^ 2) * ε := by rfl

/-- Rescaled spontaneous phenotypic change probability parameter `β = (2 * τ / Δy^2) * ε^2`. -/
def rescaledPhenoProb (τ Δy ε : ℝ) : ℝ := (2 * τ / Δy ^ 2) * ε ^ 2
theorem rescaledPhenoProb_def (τ Δy : ℝ) :
    rescaledPhenoProb τ Δy = fun ε : ℝ ↦ (2 * τ / Δy ^ 2) * ε ^ 2 := by rfl
@[simp, grind =] theorem rescaledPhenoProb_apply (τ Δy ε : ℝ) :
    rescaledPhenoProb τ Δy ε = (2 * τ / Δy ^ 2) * ε ^ 2 := by rfl

/-- Exact continuum diffusivity scaling identity `Δx^2 * θ / (2 * τ) = ε^2` (`D = ε^2`). -/
theorem rescaledRandProb_bridge {τ Δx : ℝ} (hτ : 0 < τ) (hΔx : 0 < Δx) (ε : ℝ) :
    Δx ^ 2 * rescaledRandProb τ Δx ε / (2 * τ) = ε ^ 2 := by
  rw [rescaledRandProb_apply]; have := hτ.ne'; have := hΔx.ne'; field_simp

/-- Exact continuum haptotactic sensitivity scaling identity `Δx^2 * η / (2 * EMax * τ) = ε`
(`ν = ε`). -/
theorem rescaledHaptoScale_bridge {EMax τ Δx : ℝ} (hEMax : 0 < EMax) (hτ : 0 < τ)
    (hΔx : 0 < Δx) (ε : ℝ) :
    Δx ^ 2 * rescaledHaptoScale EMax τ Δx ε / (2 * EMax * τ) = ε := by
  rw [rescaledHaptoScale_apply]; have := hEMax.ne'; have := hτ.ne'; have := hΔx.ne'; field_simp

/-- Exact continuum phenotypic diffusion scaling identity `Δy^2 * β / (2 * τ) = ε^2`
(`λ = ε^2`). -/
theorem rescaledPhenoProb_bridge {τ Δy : ℝ} (hτ : 0 < τ) (hΔy : 0 < Δy) (ε : ℝ) :
    Δy ^ 2 * rescaledPhenoProb τ Δy ε / (2 * τ) = ε ^ 2 := by
  rw [rescaledPhenoProb_apply]; have := hτ.ne'; have := hΔy.ne'; field_simp

/-- Simultaneous satisfaction of all three continuum-limit parameter relations with the asymptotic
diffusivity and haptotaxis scaling `(D, ν, λ) = (ε^2, ε, ε^2)`. -/
theorem rescaledParameters_continuum_bridge {EMax τ Δx Δy : ℝ} (hτ : 0 < τ) (hΔx : 0 < Δx)
    (hΔy : 0 < Δy) (hEMax : 0 < EMax) (ε : ℝ) :
    Δx ^ 2 * rescaledRandProb τ Δx ε / (2 * τ) = ε ^ 2 ∧
      Δx ^ 2 * rescaledHaptoScale EMax τ Δx ε / (2 * EMax * τ) = ε ∧
      Δy ^ 2 * rescaledPhenoProb τ Δy ε / (2 * τ) = ε ^ 2 :=
  ⟨rescaledRandProb_bridge hτ hΔx ε, rescaledHaptoScale_bridge hEMax hτ hΔx ε,
    rescaledPhenoProb_bridge hτ hΔy ε⟩

end RescaledBridge

/-! ### 2. Concrete Simulation Parameters, Trade-Off Functions, and Stability Bounds -/

section SimulationParameters

/-- Simulation final time horizon `T = 30`. -/
def simTimeHorizon : ℝ := 30
theorem simTimeHorizon_def : simTimeHorizon = 30 := by rfl
@[simp, grind =] theorem simTimeHorizon_eq : simTimeHorizon = 30 := by rfl

/-- Simulation spatial domain upper bound `X = 100`. -/
def simSpaceBound : ℝ := 100
theorem simSpaceBound_def : simSpaceBound = 100 := by rfl
@[simp, grind =] theorem simSpaceBound_eq : simSpaceBound = 100 := by rfl

/-- Simulation phenotype domain upper bound `Y = 1`. -/
def simPhenoBound : ℝ := 1
theorem simPhenoBound_def : simPhenoBound = 1 := by rfl
@[simp, grind =] theorem simPhenoBound_eq : simPhenoBound = 1 := by rfl

/-- Spatial lattice step `Δx = 5 / 100` (`5 × 10⁻²`). -/
def simDeltaX : ℝ := 5 / 100
theorem simDeltaX_def : simDeltaX = 5 / 100 := by rfl
@[simp, grind =] theorem simDeltaX_eq : simDeltaX = 5 / 100 := by rfl

/-- Phenotype lattice step `Δy = 2 / 100` (`2 × 10⁻²`). -/
def simDeltaY : ℝ := 2 / 100
theorem simDeltaY_def : simDeltaY = 2 / 100 := by rfl
@[simp, grind =] theorem simDeltaY_eq : simDeltaY = 2 / 100 := by rfl

/-- Top phenotype grid index `J = 50` spanning `[0, Y]` at step `Δy = 0.02`. -/
def simPhenoGridMax : ℕ := 50
theorem simPhenoGridMax_def : simPhenoGridMax = 50 := by rfl
@[simp, grind =] theorem simPhenoGridMax_eq : simPhenoGridMax = 50 := by rfl

/-- Exact phenotype grid partition identity `J * Δy = Y` (`50 * 0.02 = 1`). -/
theorem simPhenoGridMax_mul_simDeltaY : (simPhenoGridMax : ℝ) * simDeltaY = simPhenoBound := by
  simp only [simPhenoGridMax_eq, simDeltaY_eq, simPhenoBound_eq]; norm_num

/-- Diffusive time-step `τ = Δx^2 / 2` (`1.25 × 10⁻³`). -/
def simTau : ℝ := simDeltaX ^ 2 / 2
theorem simTau_def : simTau = simDeltaX ^ 2 / 2 := by rfl
@[simp, grind =] theorem simTau_eq : simTau = simDeltaX ^ 2 / 2 := by rfl

/-- Intrinsic proliferation rate scale `α = 1 / 10` (`0.1`). -/
def simAlpha : ℝ := 1 / 10
theorem simAlpha_def : simAlpha = 1 / 10 := by rfl
@[simp, grind =] theorem simAlpha_eq : simAlpha = 1 / 10 := by rfl

/-- Phenotype-dependent MDE secretion slope `ζ = 10⁻¹ ^ 5` (`10⁻⁵`). -/
def simZeta : ℝ := (10 : ℝ)⁻¹ ^ 5
theorem simZeta_def : simZeta = (10 : ℝ)⁻¹ ^ 5 := by rfl
@[simp, grind =] theorem simZeta_eq : simZeta = (10 : ℝ)⁻¹ ^ 5 := by rfl

/-- Baseline epithelial MDE secretion rate `pMin = 1 / 10000000` (`10⁻⁷`). -/
def simPMin : ℝ := (1 : ℝ) / 10000000
theorem simPMin_def : simPMin = (1 : ℝ) / 10000000 := by rfl
@[simp, grind =] theorem simPMin_eq : simPMin = (1 : ℝ) / 10000000 := by rfl

/-- Natural MDE decay rate `κ_M = 1`. -/
def simKappaM : ℝ := 1
theorem simKappaM_def : simKappaM = 1 := by rfl
@[simp, grind =] theorem simKappaM_eq : simKappaM = 1 := by rfl

/-- MDE-mediated ECM degradation rate `κ_E = 1`. -/
def simKappaE : ℝ := 1
theorem simKappaE_def : simKappaE = 1 := by rfl
@[simp, grind =] theorem simKappaE_eq : simKappaE = 1 := by rfl

/-- Pre-invasion carrying ECM density `EMax = 1`. -/
def simEMax : ℝ := 1
theorem simEMax_def : simEMax = 1 := by rfl
@[simp, grind =] theorem simEMax_eq : simEMax = 1 := by rfl

/-- Quadratic haptotactic sensitivity function `μ(y) = y^2`. -/
def simHaptoSensitivity (y : ℝ) : ℝ := y ^ 2
theorem simHaptoSensitivity_def : simHaptoSensitivity = fun y : ℝ ↦ y ^ 2 := by rfl
@[simp, grind =]
theorem simHaptoSensitivity_apply (y : ℝ) : simHaptoSensitivity y = y ^ 2 := by rfl

/-- Quadratic normalized phenotype growth-shape function `r(y) = 1 - y^2`. -/
def simGrowthShape (y : ℝ) : ℝ := 1 - y ^ 2
theorem simGrowthShape_def : simGrowthShape = fun y : ℝ ↦ 1 - y ^ 2 := by rfl
@[simp, grind =] theorem simGrowthShape_apply (y : ℝ) : simGrowthShape y = 1 - y ^ 2 := by rfl

/-- Quadratic phenotype-dependent MDE secretion rate `p(y) = pMin + ζ * y^2`. -/
def simMdeSecretion (y : ℝ) : ℝ := simPMin + simZeta * y ^ 2
theorem simMdeSecretion_def : simMdeSecretion = fun y : ℝ ↦ simPMin + simZeta * y ^ 2 := by rfl
@[simp, grind =]
theorem simMdeSecretion_apply (y : ℝ) : simMdeSecretion y = simPMin + simZeta * y ^ 2 := by rfl

/-- Tested asymptotic scaling parameter set `ε ∈ {10⁻², 5 × 10⁻³, 10⁻³}`. -/
def simEpsilonSet : Set ℝ := {1 / 100, 5 / 1000, 1 / 1000}
theorem simEpsilonSet_def : simEpsilonSet = {1 / 100, 5 / 1000, 1 / 1000} := by rfl
@[simp, grind =] theorem mem_simEpsilonSet_iff (ε : ℝ) :
    ε ∈ simEpsilonSet ↔ ε = 1 / 100 ∨ ε = 5 / 1000 ∨ ε = 1 / 1000 := by
  rw [simEpsilonSet_def]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Verification that `simHaptoSensitivity` satisfies `IsHaptotacticSensitivity simPhenoBound`. -/
theorem simHaptoSensitivity_isHaptotacticSensitivity :
    IsHaptotacticSensitivity simPhenoBound simHaptoSensitivity := by
  rw [simPhenoBound_eq, simHaptoSensitivity_def]; exact isHaptotacticSensitivity_sq_witness

/-- Verification that `simGrowthShape` satisfies `IsPhenotypeGrowthShape simPhenoBound`. -/
theorem simGrowthShape_isPhenotypeGrowthShape :
    IsPhenotypeGrowthShape simPhenoBound simGrowthShape := by
  rw [simPhenoBound_eq, simGrowthShape_def]; exact isPhenotypeGrowthShape_one_sub_sq_witness

/-- Verification that `simMdeSecretion` satisfies `IsMdeSecretionRate simPhenoBound simPMin`. -/
theorem simMdeSecretion_isMdeSecretionRate :
    IsMdeSecretionRate simPhenoBound simPMin simMdeSecretion := by
  rw [simPhenoBound_eq, simMdeSecretion_def]
  exact isMdeSecretionRate_quad_witness
    (by simp only [simPMin_eq]; norm_num) (by simp only [simZeta_eq]; norm_num)

/-- Verification that `phenotypeGrowthRate simAlpha ρMax simGrowthShape` satisfies
`IsGrowthRateAssumptions simPhenoBound ρMax` for every `0 < ρMax`. -/
theorem simGrowthRate_isGrowthRateAssumptions {ρMax : ℝ} (hρMax : 0 < ρMax) :
    IsGrowthRateAssumptions simPhenoBound ρMax
      (phenotypeGrowthRate simAlpha ρMax simGrowthShape) :=
  phenotypeGrowthRate_satisfies_assumptions
    (by simp only [simAlpha_eq]; norm_num) hρMax simGrowthShape_isPhenotypeGrowthShape

private lemma abs_simGrowthRate_le_tenth {ρMax y ρ : ℝ} (hρMax : 0 < ρMax)
    (hy : y ∈ Set.Icc 0 simPhenoBound) (hρ : ρ ∈ Set.Icc 0 ρMax) :
    |phenotypeGrowthRate simAlpha ρMax simGrowthShape y ρ| ≤ 1 / 10 := by
  rw [phenotypeGrowthRate_apply, simAlpha_eq, simGrowthShape_apply]
  rw [simPhenoBound_eq] at hy
  have hy_sq_nn : 0 ≤ y ^ 2 := sq_nonneg y
  have hy_sq_le : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
  have hdiv_nn : 0 ≤ ρ / ρMax := div_nonneg hρ.1 hρMax.le
  have hdiv_le : ρ / ρMax ≤ 1 := (div_le_one hρMax).mpr hρ.2
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
  have habs_diff : |1 - y ^ 2 - ρ / ρMax| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- Uniform admissibility of the simulation parameters across every `ε ∈ simEpsilonSet`:
positivity of `ε`, random-walk probability `θ ∈ (0, 1]`, phenotypic transition probability
`β ∈ (0, 1]`, haptotactic probability bound `η * μ(y) ≤ 1`, combined spatial-jump bound
`θ + η * μ(y) ≤ 1`, rescaled proliferation/death probability bound `(τ / ε) * |R(y, ρ)| ≤ 1` for
all `ρMax > 0` and `(y, ρ) ∈ [0, Y] × [0, ρMax]`, and the explicit-Euler MDE parabolic-decay CFL
condition `τ * (2 * ε / Δx^2 + κ_M) ≤ 1`. -/
theorem simParameters_admissible_for_all_eps {ε : ℝ} (hε : ε ∈ simEpsilonSet) :
    0 < ε ∧ rescaledRandProb simTau simDeltaX ε ∈ Set.Ioc 0 1 ∧
      rescaledPhenoProb simTau simDeltaY ε ∈ Set.Ioc 0 1 ∧
      (∀ y ∈ Set.Icc 0 simPhenoBound,
        rescaledHaptoScale simEMax simTau simDeltaX ε * simHaptoSensitivity y ≤ 1) ∧
      (∀ y ∈ Set.Icc 0 simPhenoBound, rescaledRandProb simTau simDeltaX ε +
        rescaledHaptoScale simEMax simTau simDeltaX ε * simHaptoSensitivity y ≤ 1) ∧
      (∀ ρMax > 0, ∀ y ∈ Set.Icc 0 simPhenoBound, ∀ ρ ∈ Set.Icc 0 ρMax,
        (simTau / ε) * |phenotypeGrowthRate simAlpha ρMax simGrowthShape y ρ| ≤ 1) ∧
      simTau * (2 * ε / simDeltaX ^ 2 + simKappaM) ≤ 1 := by
  rw [mem_simEpsilonSet_iff] at hε
  have hε_bounds : 1 / 1000 ≤ ε ∧ ε ≤ 1 / 100 := by
    rcases hε with rfl | rfl | rfl <;> constructor <;> norm_num
  have hε_pos : 0 < ε := by linarith [hε_bounds.1]
  refine ⟨hε_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rescaledRandProb_apply, simTau_eq, simDeltaX_eq, Set.mem_Ioc]
    exact ⟨by nlinarith [sq_pos_of_pos hε_pos], by nlinarith [hε_bounds.1, hε_bounds.2]⟩
  · simp only [rescaledPhenoProb_apply, simTau_eq, simDeltaX_eq, simDeltaY_eq, Set.mem_Ioc]
    exact ⟨by nlinarith [sq_pos_of_pos hε_pos], by nlinarith [hε_bounds.1, hε_bounds.2]⟩
  · intro y hy
    simp only [rescaledHaptoScale_apply, simEMax_eq, simTau_eq, simDeltaX_eq,
      simHaptoSensitivity_apply]
    rw [simPhenoBound_eq] at hy
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    nlinarith [hε_pos, hε_bounds.2, sq_nonneg y]
  · intro y hy
    simp only [rescaledRandProb_apply, rescaledHaptoScale_apply, simEMax_eq, simTau_eq,
      simDeltaX_eq, simHaptoSensitivity_apply]
    rw [simPhenoBound_eq] at hy
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    nlinarith [hε_pos, hε_bounds.2, sq_nonneg y]
  · intro ρMax hρMax y hy ρ hρ
    have htau_div : simTau / ε ≤ 5 / 4 := by
      rw [simTau_eq, simDeltaX_eq, div_le_iff₀ hε_pos]; linarith [hε_bounds.1]
    have htau_nn : 0 ≤ simTau / ε := by rw [simTau_eq, simDeltaX_eq]; positivity
    calc (simTau / ε) * |phenotypeGrowthRate simAlpha ρMax simGrowthShape y ρ|
        ≤ (simTau / ε) * (1 / 10) :=
          mul_le_mul_of_nonneg_left (abs_simGrowthRate_le_tenth hρMax hy hρ) htau_nn
      _ ≤ (5 / 4) * (1 / 10) := by linarith
      _ ≤ 1 := by norm_num
  · simp only [simTau_eq, simDeltaX_eq, simKappaM_eq]
    have hrew : ((5 : ℝ) / 100) ^ 2 / 2 * (2 * ε / ((5 : ℝ) / 100) ^ 2 + 1) = ε + 1 / 800 := by
      ring
    rw [hrew]; linarith [hε_bounds.2]

end SimulationParameters

/-! ### 3. Gaussian-Localized Initial Conditions and Carrying Density Maximum -/

section GaussianInitialConditions

/-- Phenotype-domain Gaussian normalization constant
`C = (∫_{0}^{Y} exp(-(y - yBar0)^2 / ε) dy)⁻¹`. -/
def ibGaussianNormConst (Y yBar0 ε : ℝ) : ℝ :=
  (∫ y in (0 : ℝ)..Y, Real.exp (-(y - yBar0) ^ 2 / ε))⁻¹
theorem ibGaussianNormConst_def (Y yBar0 ε : ℝ) :
    ibGaussianNormConst Y yBar0 ε =
      (∫ y in (0 : ℝ)..Y, Real.exp (-(y - yBar0) ^ 2 / ε))⁻¹ := by rfl
@[simp, grind =] theorem ibGaussianNormConst_apply (Y yBar0 ε : ℝ) :
    ibGaussianNormConst Y yBar0 ε =
      (∫ y in (0 : ℝ)..Y, Real.exp (-(y - yBar0) ^ 2 / ε))⁻¹ := by rfl

private lemma continuous_gaussianPhenoKernel (yBar0 ε : ℝ) :
    Continuous (fun y : ℝ ↦ Real.exp (-(y - yBar0) ^ 2 / ε)) :=
  Real.continuous_exp.comp (((continuous_id.sub continuous_const).pow 2).neg.div_const ε)

private lemma gaussianPhenoIntegral_pos {Y : ℝ} (hY : 0 < Y) (yBar0 ε : ℝ) :
    0 < ∫ y in (0 : ℝ)..Y, Real.exp (-(y - yBar0) ^ 2 / ε) :=
  intervalIntegral.integral_pos hY (continuous_gaussianPhenoKernel yBar0 ε).continuousOn
    (fun _ _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, hY.le⟩, Real.exp_pos _⟩

private lemma gaussianPhenoIntegral_le {Y yBar0 ε : ℝ} (hY : 0 < Y) (hε : 0 < ε) :
    (∫ y in (0 : ℝ)..Y, Real.exp (-(y - yBar0) ^ 2 / ε)) ≤ Y := by
  have hle : ∀ y ∈ Set.Icc (0 : ℝ) Y, Real.exp (-(y - yBar0) ^ 2 / ε) ≤ 1 := fun _ _ ↦
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hε.le)
  calc (∫ y in (0 : ℝ)..Y, Real.exp (-(y - yBar0) ^ 2 / ε)) ≤ ∫ _ in (0 : ℝ)..Y, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hY.le
        ((continuous_gaussianPhenoKernel yBar0 ε).intervalIntegrable 0 Y)
        intervalIntegrable_const hle
    _ = Y := by simp

/-- Lower bound `Y⁻¹ ≤ ibGaussianNormConst Y yBar0 ε` for `0 < Y` and `0 < ε`. -/
theorem inv_le_ibGaussianNormConst {Y yBar0 ε : ℝ} (hY : 0 < Y) (hε : 0 < ε) :
    Y⁻¹ ≤ ibGaussianNormConst Y yBar0 ε := by
  rw [ibGaussianNormConst_apply]
  exact inv_anti₀ (gaussianPhenoIntegral_pos hY yBar0 ε) (gaussianPhenoIntegral_le hY hε)

/-- Positivity of the Gaussian phenotype normalization constant `C` for `0 < Y` and `0 < ε`. -/
theorem ibGaussianNormConst_pos {Y yBar0 ε : ℝ} (hY : 0 < Y) (hε : 0 < ε) :
    0 < ibGaussianNormConst Y yBar0 ε :=
  (inv_pos.mpr hY).trans_le (inv_le_ibGaussianNormConst hY hε)

/-- Exact normalization identity `C * ∫_{0}^{Y} exp(-(y - yBar0)^2 / ε) dy = 1` for `0 < Y` and
`0 < ε`. -/
theorem ibGaussianNormConst_mul_integral {Y yBar0 ε : ℝ} (hY : 0 < Y) (hε : 0 < ε) :
    ibGaussianNormConst Y yBar0 ε *
      (∫ y in (0 : ℝ)..Y, Real.exp (-(y - yBar0) ^ 2 / ε)) = 1 := by
  have hpos : 0 < ibGaussianNormConst Y yBar0 ε := ibGaussianNormConst_pos hY hε
  rw [ibGaussianNormConst_apply] at hpos ⊢; exact inv_mul_cancel₀ (inv_pos.mp hpos).ne'

/-- Lower bound `1 ≤ ibGaussianNormConst 1 yBar0 ε` on `[0, 1]` for `0 < ε`. -/
theorem one_le_ibGaussianNormConst_one {yBar0 ε : ℝ} (hε : 0 < ε) :
    1 ≤ ibGaussianNormConst 1 yBar0 ε := by simpa using inv_le_ibGaussianNormConst one_pos hε

/-- Continuous Gaussian initial profile
`F(x, y) = A0 * C * exp(-x^2) * exp(-(y - yBar0)^2 / ε)`. -/
def ibInitialProfileF (Y A0 yBar0 ε x y : ℝ) : ℝ :=
  A0 * ibGaussianNormConst Y yBar0 ε * Real.exp (-x ^ 2) * Real.exp (-(y - yBar0) ^ 2 / ε)
theorem ibInitialProfileF_def (Y A0 yBar0 ε : ℝ) :
    ibInitialProfileF Y A0 yBar0 ε = fun x y : ℝ ↦
      A0 * ibGaussianNormConst Y yBar0 ε * Real.exp (-x ^ 2) *
        Real.exp (-(y - yBar0) ^ 2 / ε) := by rfl
@[simp, grind =] theorem ibInitialProfileF_apply (Y A0 yBar0 ε x y : ℝ) :
    ibInitialProfileF Y A0 yBar0 ε x y =
      A0 * ibGaussianNormConst Y yBar0 ε * Real.exp (-x ^ 2) *
        Real.exp (-(y - yBar0) ^ 2 / ε) := by rfl

/-- Nonnegativity of `ibInitialProfileF` whenever `0 < Y`, `0 ≤ A0`, and `0 < ε`. -/
theorem ibInitialProfileF_nonneg {Y A0 yBar0 ε : ℝ} (hY : 0 < Y) (hA0 : 0 ≤ A0) (hε : 0 < ε)
    (x y : ℝ) : 0 ≤ ibInitialProfileF Y A0 yBar0 ε x y := by
  rw [ibInitialProfileF_apply]
  exact mul_nonneg
    (mul_nonneg (mul_nonneg hA0 (ibGaussianNormConst_pos hY hε).le) (Real.exp_pos _).le)
    (Real.exp_pos _).le

/-- Phenotype integral of `ibInitialProfileF` over `[0, Y]` recovers `A0 * exp(-x^2)`. -/
theorem integral_ibInitialProfileF {Y A0 yBar0 ε : ℝ} (hY : 0 < Y) (hε : 0 < ε) (x : ℝ) :
    (∫ y in (0 : ℝ)..Y, ibInitialProfileF Y A0 yBar0 ε x y) = A0 * Real.exp (-x ^ 2) := by
  simp only [ibInitialProfileF_apply, intervalIntegral.integral_const_mul]
  calc A0 * ibGaussianNormConst Y yBar0 ε * Real.exp (-x ^ 2) *
        (∫ y in (0 : ℝ)..Y, Real.exp (-(y - yBar0) ^ 2 / ε))
      = A0 * Real.exp (-x ^ 2) * (ibGaussianNormConst Y yBar0 ε *
          (∫ y in (0 : ℝ)..Y, Real.exp (-(y - yBar0) ^ 2 / ε))) := by ring
    _ = A0 * Real.exp (-x ^ 2) := by rw [ibGaussianNormConst_mul_integral hY hε, mul_one]

/-- Pointwise spatial upper bound `F(x, y) ≤ F(0, y)` attained at the boundary `x = 0`. -/
theorem ibInitialProfileF_le_zero_space {Y A0 yBar0 ε : ℝ} (hY : 0 < Y) (hA0 : 0 ≤ A0)
    (hε : 0 < ε) (x y : ℝ) :
    ibInitialProfileF Y A0 yBar0 ε x y ≤ ibInitialProfileF Y A0 yBar0 ε 0 y := by
  simp only [ibInitialProfileF_apply]
  have hexp : Real.exp (-x ^ 2) ≤ Real.exp (-(0 : ℝ) ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp (mul_nonneg hA0 (ibGaussianNormConst_pos hY hε).le))
    (Real.exp_pos _).le

/-- Integer-part initial cell counts `N_{i,j}^0 = ⌊F(x_i, y_j)⌋₊` for the IB model. -/
def ibInitialCellCount (Y Δx Δy A0 yBar0 ε : ℝ) (i : ℤ) (j : ℕ) : ℕ :=
  ⌊ibInitialProfileF Y A0 yBar0 ε (latticeSpace Δx i) (latticePhenotype Δy j)⌋₊
theorem ibInitialCellCount_def (Y Δx Δy A0 yBar0 ε : ℝ) :
    ibInitialCellCount Y Δx Δy A0 yBar0 ε = fun i j ↦
      ⌊ibInitialProfileF Y A0 yBar0 ε (latticeSpace Δx i) (latticePhenotype Δy j)⌋₊ := by rfl
@[simp, grind =] theorem ibInitialCellCount_apply (Y Δx Δy A0 yBar0 ε : ℝ) (i : ℤ) (j : ℕ) :
    ibInitialCellCount Y Δx Δy A0 yBar0 ε i j =
      ⌊ibInitialProfileF Y A0 yBar0 ε (latticeSpace Δx i) (latticePhenotype Δy j)⌋₊ := by rfl

/-- Coercion bridge `(ibInitialCellCount ... i j : ℤ) = ⌊ibInitialProfileF ...⌋` showing agreement
between `ℕ`-floor and signed integer part `⌊·⌋` under `0 < Y`, `0 ≤ A0`, and `0 < ε`. -/
theorem ibInitialCellCount_coe_int {Y A0 yBar0 ε : ℝ} (hY : 0 < Y) (hA0 : 0 ≤ A0) (hε : 0 < ε)
    (Δx Δy : ℝ) (i : ℤ) (j : ℕ) :
    (ibInitialCellCount Y Δx Δy A0 yBar0 ε i j : ℤ) =
      ⌊ibInitialProfileF Y A0 yBar0 ε (latticeSpace Δx i) (latticePhenotype Δy j)⌋ := by
  rw [ibInitialCellCount_apply]
  exact Int.natCast_floor_eq_floor (ibInitialProfileF_nonneg hY hA0 hε _ _)

/-- Spatial maximum of the initial cell counts at `i = 0` for every phenotype index `j ∈ ℕ`. -/
theorem ibInitialCellCount_le_zero {Y A0 yBar0 ε : ℝ} (hY : 0 < Y) (hA0 : 0 ≤ A0) (hε : 0 < ε)
    (Δx Δy : ℝ) (i : ℤ) (j : ℕ) :
    ibInitialCellCount Y Δx Δy A0 yBar0 ε i j ≤ ibInitialCellCount Y Δx Δy A0 yBar0 ε 0 j := by
  simp only [ibInitialCellCount_apply, latticeSpace_apply, Int.cast_zero, zero_mul]
  exact Nat.floor_mono (ibInitialProfileF_le_zero_space hY hA0 hε _ _)

/-- Global spatial maximum of the initial discrete cell density `ρ_i^0` at `i = 0`: for every
`i ∈ ℤ`, `ρ_i^0 ≤ ρ_0^0`. -/
theorem ibInitialCellDensity_le_zero {Y Δx Δy A0 yBar0 ε : ℝ} (hY : 0 < Y) (hΔx : 0 < Δx)
    (hΔy : 0 < Δy) (hA0 : 0 ≤ A0) (hε : 0 < ε) (J : ℕ) (i : ℤ) :
    ibCellDensity Δy J (ibCellPopDensity Δx Δy (ibInitialCellCount Y Δx Δy A0 yBar0 ε)) i ≤
      ibCellDensity Δy J (ibCellPopDensity Δx Δy (ibInitialCellCount Y Δx Δy A0 yBar0 ε)) 0 := by
  rw [ibCellDensity_ibCellPopDensity hΔx hΔy, ibCellDensity_ibCellPopDensity hΔx hΔy]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) hΔx.le
  exact Nat.cast_le.mpr (ibInitialCellCount_le_zero hY hA0 hε Δx Δy i j)

/-- Attainment of the global maximum `max_{i ∈ ℤ} ρ_i^0 = ρ_0^0` of the initial discrete cell
density over the entire spatial lattice. -/
theorem isGreatest_ibInitialCellDensity {Y Δx Δy A0 yBar0 ε : ℝ} (hY : 0 < Y) (hΔx : 0 < Δx)
    (hΔy : 0 < Δy) (hA0 : 0 ≤ A0) (hε : 0 < ε) (J : ℕ) :
    IsGreatest
      (Set.range
        (ibCellDensity Δy J (ibCellPopDensity Δx Δy (ibInitialCellCount Y Δx Δy A0 yBar0 ε))))
      (ibCellDensity Δy J (ibCellPopDensity Δx Δy (ibInitialCellCount Y Δx Δy A0 yBar0 ε)) 0) :=
  ⟨⟨0, rfl⟩, by rintro _ ⟨i, rfl⟩; exact ibInitialCellDensity_le_zero hY hΔx hΔy hA0 hε J i⟩

/-- Benchmark initial mean phenotype `yBar0 = 2 / 10` (`0.2`). -/
def simYBar0 : ℝ := 2 / 10
theorem simYBar0_def : simYBar0 = 2 / 10 := by rfl
@[simp, grind =] theorem simYBar0_eq : simYBar0 = 2 / 10 := by rfl

/-- Benchmark initial cell count amplitude `A0 = 100`. -/
def simA0 : ℝ := 100
theorem simA0_def : simA0 = 100 := by rfl
@[simp, grind =] theorem simA0_eq : simA0 = 100 := by rfl

/-- Initially vanishing MDE profile `M_i^0 = 0` for all `i ∈ ℤ`. -/
def simInitialMde (_ : ℤ) : ℝ := 0
theorem simInitialMde_def : simInitialMde = fun _ : ℤ ↦ 0 := by rfl
@[simp, grind =] theorem simInitialMde_apply (i : ℤ) : simInitialMde i = 0 := by rfl

/-- Spatially uniform pre-invasion initial ECM profile `E_i^0 = EMax` for all `i ∈ ℤ`. -/
def simInitialEcm (_ : ℤ) : ℝ := simEMax
theorem simInitialEcm_def : simInitialEcm = fun _ : ℤ ↦ simEMax := by rfl
@[simp, grind =] theorem simInitialEcm_apply (i : ℤ) : simInitialEcm i = simEMax := by rfl

/-- Benchmark initial discrete total cell density `ρ_i^0`. -/
def simInitialCellDensity (ε : ℝ) (i : ℤ) : ℝ :=
  ibCellDensity simDeltaY simPhenoGridMax
    (ibCellPopDensity simDeltaX simDeltaY
      (ibInitialCellCount simPhenoBound simDeltaX simDeltaY simA0 simYBar0 ε)) i
theorem simInitialCellDensity_def (ε : ℝ) :
    simInitialCellDensity ε =
      ibCellDensity simDeltaY simPhenoGridMax
        (ibCellPopDensity simDeltaX simDeltaY
          (ibInitialCellCount simPhenoBound simDeltaX simDeltaY simA0 simYBar0 ε)) := by rfl
@[simp, grind =] theorem simInitialCellDensity_apply (ε : ℝ) (i : ℤ) :
    simInitialCellDensity ε i =
      ibCellDensity simDeltaY simPhenoGridMax
        (ibCellPopDensity simDeltaX simDeltaY
          (ibInitialCellCount simPhenoBound simDeltaX simDeltaY simA0 simYBar0 ε)) i := by rfl

/-- Maximum initial discrete cell density `ρMax = ρ_0^0` for the simulation parameters. -/
def simInitialRhoMax (ε : ℝ) : ℝ := simInitialCellDensity ε 0
theorem simInitialRhoMax_def : simInitialRhoMax = fun ε : ℝ ↦ simInitialCellDensity ε 0 := by rfl
@[simp, grind =]
theorem simInitialRhoMax_apply (ε : ℝ) : simInitialRhoMax ε = simInitialCellDensity ε 0 := by rfl

/-- Every spatial lattice site satisfies `ρ_i^0 ≤ simInitialRhoMax ε` for any `0 < ε`. -/
theorem simInitialCellDensity_le_simInitialRhoMax {ε : ℝ} (hε : 0 < ε) (i : ℤ) :
    simInitialCellDensity ε i ≤ simInitialRhoMax ε := by
  rw [simInitialCellDensity_apply, simInitialRhoMax_apply, simInitialCellDensity_apply]
  exact ibInitialCellDensity_le_zero
    (by simp only [simPhenoBound_eq]; norm_num) (by simp only [simDeltaX_eq]; norm_num)
    (by simp only [simDeltaY_eq]; norm_num) (by simp only [simA0_eq]; norm_num)
    hε simPhenoGridMax i

/-- At `(i, j) = (0, 10)`, `y_{10} = 0.2 = yBar0` and `N_{0, 10}^0 ≥ 100` for every `0 < ε`. -/
theorem hundred_le_simInitialCellCount_zero_ten {ε : ℝ} (hε : 0 < ε) :
    100 ≤ ibInitialCellCount simPhenoBound simDeltaX simDeltaY simA0 simYBar0 ε 0 10 := by
  rw [ibInitialCellCount_apply, ibInitialProfileF_apply, latticeSpace_apply,
    latticePhenotype_apply, simPhenoBound_eq, simDeltaY_eq, simA0_eq, simYBar0_eq]
  have hy10 : ((10 : ℕ) : ℝ) * (2 / 100) - 2 / 10 = 0 := by norm_num
  have hC : 1 ≤ ibGaussianNormConst 1 (2 / 10) ε := one_le_ibGaussianNormConst_one hε
  refine Nat.le_floor ?_
  have hval : (100 : ℝ) * ibGaussianNormConst 1 (2 / 10) ε *
      Real.exp (-(((0 : ℤ) : ℝ) * simDeltaX) ^ 2) *
      Real.exp (-(((10 : ℕ) : ℝ) * (2 / 100) - 2 / 10) ^ 2 / ε) =
      100 * ibGaussianNormConst 1 (2 / 10) ε := by rw [hy10]; simp
  rw [hval, Nat.cast_ofNat]; linarith

/-- Quantitative lower bound `2000 ≤ simInitialRhoMax ε` for every `0 < ε`. -/
theorem two_thousand_le_simInitialRhoMax {ε : ℝ} (hε : 0 < ε) :
    2000 ≤ simInitialRhoMax ε := by
  rw [simInitialRhoMax_apply, simInitialCellDensity_apply]
  have hΔx : (0 : ℝ) < simDeltaX := by simp only [simDeltaX_eq]; norm_num
  have hΔy : (0 : ℝ) < simDeltaY := by simp only [simDeltaY_eq]; norm_num
  rw [ibCellDensity_ibCellPopDensity hΔx hΔy]
  have h10_mem : (10 : ℕ) ∈ Finset.range (simPhenoGridMax + 1) := by
    simp only [simPhenoGridMax_eq, Finset.mem_range]; norm_num
  have hsum :
      (100 : ℝ) ≤
        ∑ j ∈ Finset.range (simPhenoGridMax + 1),
          (ibInitialCellCount simPhenoBound simDeltaX simDeltaY simA0 simYBar0 ε 0 j : ℝ) :=
    (Nat.ofNat_le_cast.mpr (hundred_le_simInitialCellCount_zero_ten hε)).trans
      (Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg _) h10_mem)
  rw [le_div_iff₀ hΔx]
  have hΔx_val : simDeltaX = 5 / 100 := simDeltaX_eq
  linarith

/-- Strict positivity `0 < simInitialRhoMax ε` of the benchmark carrying density for `0 < ε`. -/
theorem simInitialRhoMax_pos {ε : ℝ} (hε : 0 < ε) : 0 < simInitialRhoMax ε :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2000) (two_thousand_le_simInitialRhoMax hε)

/-- Membership `simInitialEcm i ∈ [0, simEMax]` of the uniform initial ECM profile for every
spatial lattice site `i ∈ ℤ`. -/
theorem simInitialEcm_mem_Icc (i : ℤ) : simInitialEcm i ∈ Set.Icc 0 simEMax := by
  simp only [simInitialEcm_apply, simEMax_eq, Set.mem_Icc]; exact ⟨zero_le_one, le_rfl⟩

/-- End-to-end discrete nonnegativity and carrying-capacity preservation on the benchmark
initial population density under spatially uniform ECM and rescaled time-step `simTau / ε` for
every `ε ∈ simEpsilonSet` and step `k ∈ ℕ`. -/
theorem simProlifRandWalk_density_le_simInitialRhoMax {ε : ℝ} (hε : ε ∈ simEpsilonSet) (k : ℕ) :
    let n0 := ibCellPopDensity simDeltaX simDeltaY
      (ibInitialCellCount simPhenoBound simDeltaX simDeltaY simA0 simYBar0 ε)
    let step := ibProlifRandWalkStep (simTau / ε) simDeltaY
      (rescaledRandProb simTau simDeltaX ε) (rescaledPhenoProb simTau simDeltaY ε)
      simPhenoGridMax (phenotypeGrowthRate simAlpha (simInitialRhoMax ε) simGrowthShape)
    (∀ i j, j ≤ simPhenoGridMax → 0 ≤ (step^[k] n0) i j) ∧
      (∀ i, ibCellDensity simDeltaY simPhenoGridMax (step^[k] n0) i ≤ simInitialRhoMax ε) := by
  have hadm := simParameters_admissible_for_all_eps hε
  have hε_pos : 0 < ε := hadm.1
  have hρMax : 0 < simInitialRhoMax ε := simInitialRhoMax_pos hε_pos
  have hΔx : 0 < simDeltaX := by simp only [simDeltaX_eq]; norm_num
  have hΔy : 0 < simDeltaY := by simp only [simDeltaY_eq]; norm_num
  have hτ : 0 < simTau / ε := by rw [simTau_eq, simDeltaX_eq]; positivity
  have hτα : (simTau / ε) * simAlpha ≤ 1 := by
    have h0 := hadm.2.2.2.2.2.1 (simInitialRhoMax ε) hρMax 0
      ⟨le_rfl, by simp only [simPhenoBound_eq]; norm_num⟩ 0 ⟨le_rfl, hρMax.le⟩
    simpa [phenotypeGrowthRate_apply, simGrowthShape_apply, simAlpha_eq, abs_of_pos] using h0
  exact ibProlifRandWalk_density_le_rhoMax simGrowthShape_isPhenotypeGrowthShape
    (by simp only [simAlpha_eq]; norm_num) hρMax hΔy simPhenoGridMax_mul_simDeltaY hτ hτα
    hadm.2.1 hadm.2.2.1 (fun i j _ ↦ ibCellPopDensity_nonneg hΔx hΔy _ i j)
    (fun i ↦ by
      rw [← simInitialCellDensity_apply]
      exact simInitialCellDensity_le_simInitialRhoMax hε_pos i)
    k

/-- Multi-step nonnegativity of the benchmark forward-Euler MDE trajectory starting from
`simInitialMde` with asymptotic diffusivity `D_M = ε` for every `ε ∈ simEpsilonSet`. -/
theorem simMde_nonneg_of_seq {ε : ℝ} (hε : ε ∈ simEpsilonSet)
    {n : ℕ → ℤ → ℕ → ℝ} {M : ℕ → ℤ → ℝ}
    (hn : ∀ k i j, j ≤ simPhenoGridMax → 0 ≤ n k i j) (hM0 : M 0 = simInitialMde)
    (hstep : ∀ k, M (k + 1) = ibMdeStep simTau simDeltaX simDeltaY ε simKappaM
      simPhenoGridMax simMdeSecretion (n k) (M k)) :
    ∀ k i, 0 ≤ M k i := by
  have hadm := simParameters_admissible_for_all_eps hε
  exact ibMde_nonneg_of_seq simMdeSecretion_isMdeSecretionRate
    (by rw [simTau_eq, simDeltaX_eq]; norm_num) hadm.1.le
    (by simp only [simDeltaX_eq]; norm_num) (by simp only [simDeltaY_eq]; norm_num)
    simPhenoGridMax_mul_simDeltaY.le hadm.2.2.2.2.2.2 hn
    (fun i ↦ by rw [hM0, simInitialMde_apply]) hstep

/-- End-to-end discrete nonnegativity and carrying-capacity preservation on the benchmark
initial population density under spatially uniform ECM using the unrescaled IB time-step `simTau`
(matching the clock of `simMde_nonneg_of_seq` and `rescaledParameters_continuum_bridge`) for
every `ε ∈ simEpsilonSet` and step `k ∈ ℕ`. -/
theorem simProlifRandWalk_unrescaled_density_le_simInitialRhoMax {ε : ℝ}
    (hε : ε ∈ simEpsilonSet) (k : ℕ) :
    let n0 := ibCellPopDensity simDeltaX simDeltaY
      (ibInitialCellCount simPhenoBound simDeltaX simDeltaY simA0 simYBar0 ε)
    let step := ibProlifRandWalkStep simTau simDeltaY
      (rescaledRandProb simTau simDeltaX ε) (rescaledPhenoProb simTau simDeltaY ε)
      simPhenoGridMax (phenotypeGrowthRate simAlpha (simInitialRhoMax ε) simGrowthShape)
    (∀ i j, j ≤ simPhenoGridMax → 0 ≤ (step^[k] n0) i j) ∧
      (∀ i, ibCellDensity simDeltaY simPhenoGridMax (step^[k] n0) i ≤ simInitialRhoMax ε) := by
  have hadm := simParameters_admissible_for_all_eps hε
  have hε_pos : 0 < ε := hadm.1
  have hρMax : 0 < simInitialRhoMax ε := simInitialRhoMax_pos hε_pos
  have hΔx : 0 < simDeltaX := by simp only [simDeltaX_eq]; norm_num
  have hΔy : 0 < simDeltaY := by simp only [simDeltaY_eq]; norm_num
  have hτ : 0 < simTau := by rw [simTau_eq, simDeltaX_eq]; norm_num
  have hτα : simTau * simAlpha ≤ 1 := by
    simp only [simTau_eq, simDeltaX_eq, simAlpha_eq]; norm_num
  exact ibProlifRandWalk_density_le_rhoMax simGrowthShape_isPhenotypeGrowthShape
    (by simp only [simAlpha_eq]; norm_num) hρMax hΔy simPhenoGridMax_mul_simDeltaY hτ hτα
    hadm.2.1 hadm.2.2.1 (fun i j _ ↦ ibCellPopDensity_nonneg hΔx hΔy _ i j)
    (fun i ↦ by
      rw [← simInitialCellDensity_apply]
      exact simInitialCellDensity_le_simInitialRhoMax hε_pos i)
    k

/-- Failure of the explicit-Euler MDE CFL bound under the rescaled step `simTau / ε` with
`D_M = ε` and `simTau = simDeltaX^2 / 2`: for every `ε > 0`,
`(simTau / ε) * (2 * ε / simDeltaX^2 + simKappaM) = 1 + simTau * simKappaM / ε > 1`, explaining
why `simMde_nonneg_of_seq` uses the unrescaled step `simTau`. -/
theorem simMde_rescaled_cfl_fails {ε : ℝ} (hε : 0 < ε) :
    1 < (simTau / ε) * (2 * ε / simDeltaX ^ 2 + simKappaM) := by
  have hΔx_ne : simDeltaX ≠ 0 := by simp only [simDeltaX_eq]; norm_num
  have hrew : (simTau / ε) * (2 * ε / simDeltaX ^ 2 + simKappaM) =
      1 + simTau * simKappaM / ε := by
    rw [simTau_eq]; field_simp [hε.ne', hΔx_ne]
  rw [hrew]
  have hpos : 0 < simTau * simKappaM / ε := by
    rw [simTau_eq, simDeltaX_eq, simKappaM_eq]; positivity
  linarith

end GaussianInitialConditions

end Papers.arxiv_2310_19933
