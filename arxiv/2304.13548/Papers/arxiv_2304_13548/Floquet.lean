module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahad Al Basir, Jahangir Chowdhury, Delfim
   F. M. Torres, "Dynamics of a Double-Impulsive Control Model of Integrated Pest Management
   Using Perturbation Methods and Floquet Theory", arXiv:2304.13548 (v1),
   https://arxiv.org/abs/2304.13548, DOI: https://doi.org/10.3390/axioms12040391. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Floquet
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2304_13548.Subsystems

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Nonlinear Perturbation System and Five-Dimensional Floquet Monodromy Theory

This module formalizes under standard Lean axioms the five-compartment nonlinear perturbation
equations around `IPMParams.pestFreeOrbit`, the periodic variational linearization, the Dyson
fundamental matrix and Floquet monodromy operator, the upper-triangular basis conjugation, and the
exact five-factor characteristic polynomial and spectral stability criterion for the integrated
pest management model of Al Basir, Chowdhury, and Torres (`arXiv:2304.13548v1`). Because
`IPMParams.bioResidual` and `IPMParams.chemResidual` absorb the additive pesticide impulses of
`vStar` and `sStar` and cancel the jumps across every impulse instant, `IPMParams.perturbation` is
continuous on `(0, ∞)`, justifying the smooth fundamental matrix ODE over the first common period.

## Main declarations

- `IPMParams.perturbation`, `IPMParams.perturbationDrift`,
  `IPMParams.perturbationDrift_eq_ipmDrift_sub`,
  `IPMParams.IsSolutionFrom.continuousAt_perturbation`,
  `IPMParams.IsSolutionFrom.tendsto_perturbation_zero_right`,
  `IPMParams.IsSolutionFrom.hasDerivAt_perturbation`,
  `IPMParams.IsSolutionFrom.hasDerivAt_crop_perturbation`: nonlinear perturbation trajectory,
  drift field, continuity across impulses, and differentiability (with global differentiability of
  the crop coordinate at all `t > 0`).
- `IPMParams.linearizedMatrix`, `IPMParams.linearizedBranchMatrix`,
  `IPMParams.perturbationDrift_eq_linearized_add_quad`,
  `IPMParams.linearizedMatrix_eq_linearizedBranchMatrix_of_mem_Ioc`,
  `IPMParams.continuous_linearizedBranchMatrix`: five-by-five variational matrix path, quadratic
  remainder decomposition, and smooth first-period branch matrix.
- `IPMParams.fundamentalMatrix`, `IPMParams.monodromyMatrix`,
  `IPMParams.floquetMultiplier₁`..`IPMParams.floquetMultiplier₅`,
  `IPMParams.floquetMultiplier₂_eq`, `IPMParams.floquetMultiplier₃_eq`,
  `IPMParams.floquetMultiplier₂_lt_one_iff`, `IPMParams.floquetMultiplier₃_lt_one_iff`: Dyson
  fundamental matrix, monodromy operator, and closed-form Floquet multipliers.
- `Papers.arxiv_2304_13548.upperTriangularEquiv`,
  `IPMParams.isUpperTriangular_reindex_linearizedBranchMatrix`,
  `IPMParams.isUpperTriangular_reindex_fundamentalMatrix`,
  `IPMParams.reindex_fundamentalMatrix_diag`, `IPMParams.charpoly_monodromyMatrix`,
  `IPMParams.isRoot_charpoly_monodromyMatrix_iff`,
  `IPMParams.exists_eigenvector_monodromyMatrix_iff_isRoot`,
  `IPMParams.forall_isRoot_charpoly_monodromyMatrix_abs_lt_one_iff`,
  `IPMParams.forall_eigenvalue_monodromyMatrix_abs_lt_one_iff`: upper-triangular permutation,
  monodromy characteristic polynomial factorization, and spectral stability criteria.
- `Papers.arxiv_2304_13548.benchmarkStabilizedParams`,
  `Papers.arxiv_2304_13548.benchmarkStabilizedParams_floquet_stable`: non-degenerate parameter
  regime witnessing impulsive Floquet stabilization against positive untreated pest growth.

## Source correspondence

- `\label{subsec3.3}`, `\label{LS0}`:
  `IPMParams.perturbation`, `IPMParams.perturbationDrift`,
  `IPMParams.IsSolutionFrom.continuousAt_perturbation`,
  `IPMParams.IsSolutionFrom.hasDerivAt_perturbation`,
  `IPMParams.IsSolutionFrom.hasDerivAt_crop_perturbation`,
  `IPMParams.linearizedMatrix`, `IPMParams.linearizedBranchMatrix`,
  `IPMParams.perturbationDrift_eq_linearized_add_quad`,
  `IPMParams.fundamentalMatrix`, `IPMParams.monodromyMatrix`,
  `IPMParams.floquetMultiplier₁`, `IPMParams.floquetMultiplier₂`, `IPMParams.floquetMultiplier₃`,
  `IPMParams.floquetMultiplier₄`, `IPMParams.floquetMultiplier₅`,
  `IPMParams.floquetMultiplier₂_eq`, `IPMParams.floquetMultiplier₃_eq`,
  `IPMParams.charpoly_monodromyMatrix`,
  `IPMParams.forall_isRoot_charpoly_monodromyMatrix_abs_lt_one_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Polynomial Real Set
open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2304_13548

/-! ## 1. Nonlinear Perturbation Trajectory and Linearized Variational Matrix -/

namespace IPMParams

/-- Small-amplitude perturbation trajectory `ε(t) = X(t) - E(t)` around `pestFreeOrbit`. -/
noncomputable def perturbation (p : IPMParams) (X : ℝ → State) (t : ℝ) : State :=
  X t - p.pestFreeOrbit t

theorem perturbation_def (p : IPMParams) (X : ℝ → State) (t : ℝ) :
    p.perturbation X t = X t - p.pestFreeOrbit t := rfl

@[simp, grind =] theorem crop_perturbation (p : IPMParams) (X : ℝ → State) (t : ℝ) :
    crop (p.perturbation X t) = crop (X t) - p.k := rfl

@[simp, grind =] theorem susceptiblePest_perturbation (p : IPMParams) (X : ℝ → State) (t : ℝ) :
    susceptiblePest (p.perturbation X t) = susceptiblePest (X t) := by
  rw [perturbation_def, susceptiblePest_sub, susceptiblePest_pestFreeOrbit, sub_zero]

@[simp, grind =] theorem infectedPest_perturbation (p : IPMParams) (X : ℝ → State) (t : ℝ) :
    infectedPest (p.perturbation X t) = infectedPest (X t) := by
  rw [perturbation_def, infectedPest_sub, infectedPest_pestFreeOrbit, sub_zero]

@[simp, grind =] theorem biopesticide_perturbation (p : IPMParams) (X : ℝ → State) (t : ℝ) :
    biopesticide (p.perturbation X t) = p.bioResidual X t := rfl

@[simp, grind =] theorem chemPesticide_perturbation (p : IPMParams) (X : ℝ → State) (t : ℝ) :
    chemPesticide (p.perturbation X t) = p.chemResidual X t := rfl

@[simp, grind =] theorem perturbation_pestFreeOrbit (p : IPMParams) (t : ℝ) :
    p.perturbation p.pestFreeOrbit t = 0 := sub_self _

/-- Exact nonlinear perturbation drift field governing `ε(t) = X(t) - pestFreeOrbit(t)` away from
impulses. -/
noncomputable def perturbationDrift (p : IPMParams) (t : ℝ) (E : State) : State :=
  mkState
    (p.r * (p.k + crop E) * (1 - (p.k + crop E) / p.k) -
      p.α * (p.k + crop E) * susceptiblePest E -
      p.φ * p.α * (p.k + crop E) * infectedPest E)
    (p.c₁ * p.α * (p.k + crop E) * susceptiblePest E -
      p.lmb * susceptiblePest E * (p.vStar t + biopesticide E) -
      p.d * susceptiblePest E -
      p.m₁ * (p.sStar t + chemPesticide E) * susceptiblePest E)
    (p.c₂ * p.φ * p.α * (p.k + crop E) * infectedPest E +
      p.lmb * susceptiblePest E * (p.vStar t + biopesticide E) -
      (p.d + p.δ) * infectedPest E -
      p.m₂ * (p.sStar t + chemPesticide E) * infectedPest E)
    (p.θ * (p.d + p.δ) * infectedPest E - p.γ * biopesticide E)
    (-p.μ * chemPesticide E)

theorem perturbationDrift_def (p : IPMParams) (t : ℝ) (E : State) :
    p.perturbationDrift t E = mkState
      (p.r * (p.k + crop E) * (1 - (p.k + crop E) / p.k) -
        p.α * (p.k + crop E) * susceptiblePest E -
        p.φ * p.α * (p.k + crop E) * infectedPest E)
      (p.c₁ * p.α * (p.k + crop E) * susceptiblePest E -
        p.lmb * susceptiblePest E * (p.vStar t + biopesticide E) -
        p.d * susceptiblePest E -
        p.m₁ * (p.sStar t + chemPesticide E) * susceptiblePest E)
      (p.c₂ * p.φ * p.α * (p.k + crop E) * infectedPest E +
        p.lmb * susceptiblePest E * (p.vStar t + biopesticide E) -
        (p.d + p.δ) * infectedPest E -
        p.m₂ * (p.sStar t + chemPesticide E) * infectedPest E)
      (p.θ * (p.d + p.δ) * infectedPest E - p.γ * biopesticide E)
      (-p.μ * chemPesticide E) := rfl

@[simp, grind =] theorem crop_perturbationDrift (p : IPMParams) (t : ℝ) (E : State) :
    crop (p.perturbationDrift t E) =
      p.r * (p.k + crop E) * (1 - (p.k + crop E) / p.k) -
        p.α * (p.k + crop E) * susceptiblePest E -
        p.φ * p.α * (p.k + crop E) * infectedPest E := rfl

@[simp, grind =] theorem susceptiblePest_perturbationDrift (p : IPMParams) (t : ℝ) (E : State) :
    susceptiblePest (p.perturbationDrift t E) =
      p.c₁ * p.α * (p.k + crop E) * susceptiblePest E -
        p.lmb * susceptiblePest E * (p.vStar t + biopesticide E) -
        p.d * susceptiblePest E -
        p.m₁ * (p.sStar t + chemPesticide E) * susceptiblePest E := rfl

@[simp, grind =] theorem infectedPest_perturbationDrift (p : IPMParams) (t : ℝ) (E : State) :
    infectedPest (p.perturbationDrift t E) =
      p.c₂ * p.φ * p.α * (p.k + crop E) * infectedPest E +
        p.lmb * susceptiblePest E * (p.vStar t + biopesticide E) -
        (p.d + p.δ) * infectedPest E -
        p.m₂ * (p.sStar t + chemPesticide E) * infectedPest E := rfl

@[simp, grind =] theorem biopesticide_perturbationDrift (p : IPMParams) (t : ℝ) (E : State) :
    biopesticide (p.perturbationDrift t E) =
      p.θ * (p.d + p.δ) * infectedPest E - p.γ * biopesticide E := rfl

@[simp, grind =] theorem chemPesticide_perturbationDrift (p : IPMParams) (t : ℝ) (E : State) :
    chemPesticide (p.perturbationDrift t E) = -p.μ * chemPesticide E := rfl

/-- Under standing assumptions, `perturbationDrift t E` equals the drift difference
`ipmDrift (pestFreeOrbit t + E) - ipmDrift (pestFreeOrbit t)`. -/
theorem perturbationDrift_eq_ipmDrift_sub {p : IPMParams} (hp : p.HasStandingAssumptions)
    (t : ℝ) (E : State) :
    p.perturbationDrift t E =
      p.ipmDrift (p.pestFreeOrbit t + E) - p.ipmDrift (p.pestFreeOrbit t) := by
  rw [state_ext_iff]
  simp only [crop_perturbationDrift, susceptiblePest_perturbationDrift,
    infectedPest_perturbationDrift, biopesticide_perturbationDrift, chemPesticide_perturbationDrift,
    crop_sub, susceptiblePest_sub, infectedPest_sub, biopesticide_sub, chemPesticide_sub,
    crop_ipmDrift, susceptiblePest_ipmDrift, infectedPest_ipmDrift, biopesticide_ipmDrift,
    chemPesticide_ipmDrift, crop_add, susceptiblePest_add, infectedPest_add, biopesticide_add,
    chemPesticide_add, crop_pestFreeOrbit, susceptiblePest_pestFreeOrbit,
    infectedPest_pestFreeOrbit, biopesticide_pestFreeOrbit, chemPesticide_pestFreeOrbit,
    div_self hp.k_ne_zero]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

namespace IsSolutionFrom

/-- All five coordinates of `perturbation X` have zero jump, so `perturbation X` is continuous at
every `t > 0`. -/
theorem continuousAt_perturbation {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (p.perturbation X) t := by
  rw [continuousAt_state_iff]
  simp only [crop_perturbation, susceptiblePest_perturbation, infectedPest_perturbation,
    biopesticide_perturbation, chemPesticide_perturbation]
  exact ⟨(hX.continuousAt_crop ht).sub continuousAt_const, hX.continuousAt_susceptiblePest ht,
    hX.continuousAt_infectedPest ht, hX.continuousAt_bioResidual hp ht,
    hX.continuousAt_chemResidual hp ht⟩

/-- Initial right-hand limit `perturbation X t → X₀ - pestFreeInitial` as `t → 0⁺`. -/
theorem tendsto_perturbation_zero_right {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) :
    Tendsto (p.perturbation X) (𝓝[>] 0) (𝓝 (X₀ - p.pestFreeInitial)) := by
  rw [funext (p.perturbation_def X)]
  exact hX.tendsto_zero_right.sub (p.isSolutionFrom_pestFreeOrbit hp).tendsto_zero_right

/-- Away from `impulseSet`, `perturbation X` satisfies the exact nonlinear perturbation ODE
`ε' = perturbationDrift t ε`. -/
theorem hasDerivAt_perturbation {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t)
    (himp : t ∉ p.impulseSet) :
    HasDerivAt (p.perturbation X) (p.perturbationDrift t (p.perturbation X t)) t := by
  rw [p.perturbationDrift_eq_ipmDrift_sub hp, p.perturbation_def X t, add_sub_cancel,
    funext (p.perturbation_def X)]
  exact (hX.hasDerivAt ht himp).sub ((p.isSolutionFrom_pestFreeOrbit hp).hasDerivAt ht himp)

/-- Because `crop` experiences zero jump and its drift depends only on continuous coordinates,
`crop (perturbation X s)` is differentiable at every `t > 0` (including impulse instants) with
derivative `crop (perturbationDrift t (perturbation X t))`. -/
theorem hasDerivAt_crop_perturbation {p : IPMParams} {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ crop (p.perturbation X s))
      (crop (p.perturbationDrift t (p.perturbation X t))) t := by
  refine ((hX.hasDerivAt_crop ht).sub_const p.k).congr_deriv ?_
  simp only [crop_ipmDrift, crop_perturbationDrift, crop_perturbation, susceptiblePest_perturbation,
    infectedPest_perturbation, add_sub_cancel]

end IsSolutionFrom

/-- Five-by-five linearized variational matrix around `pestFreeOrbit` with periodic coefficients
`vStar t` and `sStar t`. -/
noncomputable def linearizedMatrix (p : IPMParams) (t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then -p.r else if j = 1 then -p.α * p.k else if j = 2 then -p.φ * p.α * p.k else 0
    else if i = 1 then
      if j = 1 then p.c₁ * p.α * p.k - p.lmb * p.vStar t - p.d - p.m₁ * p.sStar t else 0
    else if i = 2 then
      if j = 1 then p.lmb * p.vStar t
      else if j = 2 then p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) - p.m₂ * p.sStar t
      else 0
    else if i = 3 then
      if j = 2 then p.θ * (p.d + p.δ) else if j = 3 then -p.γ else 0
    else
      if j = 4 then -p.μ else 0

/-- Smooth five-by-five linearized variational matrix on the first period using `vStarBranch` and
`sStarBranch`. -/
noncomputable def linearizedBranchMatrix (p : IPMParams) (t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then -p.r else if j = 1 then -p.α * p.k else if j = 2 then -p.φ * p.α * p.k else 0
    else if i = 1 then
      if j = 1 then p.c₁ * p.α * p.k - p.lmb * p.vStarBranch t - p.d - p.m₁ * p.sStarBranch t
      else 0
    else if i = 2 then
      if j = 1 then p.lmb * p.vStarBranch t
      else if j = 2 then p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) - p.m₂ * p.sStarBranch t
      else 0
    else if i = 3 then
      if j = 2 then p.θ * (p.d + p.δ) else if j = 3 then -p.γ else 0
    else
      if j = 4 then -p.μ else 0

theorem linearizedMatrix_def (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then -p.r
        else if j = 1 then -p.α * p.k else if j = 2 then -p.φ * p.α * p.k else 0
      else if i = 1 then
        if j = 1 then p.c₁ * p.α * p.k - p.lmb * p.vStar t - p.d - p.m₁ * p.sStar t else 0
      else if i = 2 then
        if j = 1 then p.lmb * p.vStar t
        else if j = 2 then p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) - p.m₂ * p.sStar t
        else 0
      else if i = 3 then
        if j = 2 then p.θ * (p.d + p.δ) else if j = 3 then -p.γ else 0
      else
        if j = 4 then -p.μ else 0 := rfl

theorem linearizedBranchMatrix_def (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then -p.r
        else if j = 1 then -p.α * p.k else if j = 2 then -p.φ * p.α * p.k else 0
      else if i = 1 then
        if j = 1 then p.c₁ * p.α * p.k - p.lmb * p.vStarBranch t - p.d - p.m₁ * p.sStarBranch t
        else 0
      else if i = 2 then
        if j = 1 then p.lmb * p.vStarBranch t
        else if j = 2 then p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) - p.m₂ * p.sStarBranch t
        else 0
      else if i = 3 then
        if j = 2 then p.θ * (p.d + p.δ) else if j = 3 then -p.γ else 0
      else
        if j = 4 then -p.μ else 0 := rfl

@[simp, grind =] theorem linearizedMatrix_zero_zero (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 0 0 = -p.r := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_zero_one (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 0 1 = -p.α * p.k := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_zero_two (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 0 2 = -p.φ * p.α * p.k := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_zero_three (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 0 3 = 0 := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_zero_four (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 0 4 = 0 := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_one_zero (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 1 0 = 0 := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_one_one (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 1 1 =
      p.c₁ * p.α * p.k - p.lmb * p.vStar t - p.d - p.m₁ * p.sStar t := by
  simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_one_two (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 1 2 = 0 := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_one_three (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 1 3 = 0 := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_one_four (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 1 4 = 0 := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_two_zero (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 2 0 = 0 := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_two_one (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 2 1 = p.lmb * p.vStar t := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_two_two (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 2 2 =
      p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) - p.m₂ * p.sStar t := by
  simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_two_three (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 2 3 = 0 := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_two_four (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 2 4 = 0 := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_three_zero (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 3 0 = 0 := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_three_one (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 3 1 = 0 := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_three_two (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 3 2 = p.θ * (p.d + p.δ) := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_three_three (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 3 3 = -p.γ := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_three_four (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 3 4 = 0 := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_four_zero (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 4 0 = 0 := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_four_one (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 4 1 = 0 := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_four_two (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 4 2 = 0 := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_four_three (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 4 3 = 0 := by simp [linearizedMatrix_def]
@[simp, grind =] theorem linearizedMatrix_four_four (p : IPMParams) (t : ℝ) :
    p.linearizedMatrix t 4 4 = -p.μ := by simp [linearizedMatrix_def]

@[simp, grind =] theorem linearizedBranchMatrix_zero_zero (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 0 0 = -p.r := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_zero_one (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 0 1 = -p.α * p.k := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_zero_two (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 0 2 = -p.φ * p.α * p.k := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_zero_three (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 0 3 = 0 := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_zero_four (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 0 4 = 0 := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_one_zero (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 1 0 = 0 := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_one_one (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 1 1 =
      p.c₁ * p.α * p.k - p.lmb * p.vStarBranch t - p.d - p.m₁ * p.sStarBranch t := by
  simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_one_two (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 1 2 = 0 := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_one_three (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 1 3 = 0 := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_one_four (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 1 4 = 0 := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_two_zero (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 2 0 = 0 := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_two_one (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 2 1 = p.lmb * p.vStarBranch t := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_two_two (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 2 2 =
      p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) - p.m₂ * p.sStarBranch t := by
  simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_two_three (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 2 3 = 0 := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_two_four (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 2 4 = 0 := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_three_zero (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 3 0 = 0 := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_three_one (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 3 1 = 0 := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_three_two (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 3 2 = p.θ * (p.d + p.δ) := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_three_three (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 3 3 = -p.γ := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_three_four (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 3 4 = 0 := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_four_zero (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 4 0 = 0 := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_four_one (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 4 1 = 0 := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_four_two (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 4 2 = 0 := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_four_three (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 4 3 = 0 := by simp [linearizedBranchMatrix_def]
@[simp, grind =] theorem linearizedBranchMatrix_four_four (p : IPMParams) (t : ℝ) :
    p.linearizedBranchMatrix t 4 4 = -p.μ := by simp [linearizedBranchMatrix_def]

/-- Exact quadratic decomposition `perturbationDrift t E = linearizedMatrix t *ᵥ E + R(E)` linking
the nonlinear perturbation field directly to `linearizedMatrix`. -/
theorem perturbationDrift_eq_linearized_add_quad {p : IPMParams} (hp : p.HasStandingAssumptions)
    (t : ℝ) (E : State) :
    p.perturbationDrift t E =
      WithLp.toLp 2 (p.linearizedMatrix t *ᵥ WithLp.ofLp E) +
        mkState
          (-(p.r / p.k) * crop E ^ 2 - p.α * crop E * susceptiblePest E -
            p.φ * p.α * crop E * infectedPest E)
          (p.c₁ * p.α * crop E * susceptiblePest E - p.lmb * susceptiblePest E * biopesticide E -
            p.m₁ * chemPesticide E * susceptiblePest E)
          (p.c₂ * p.φ * p.α * crop E * infectedPest E + p.lmb * susceptiblePest E * biopesticide E -
            p.m₂ * chemPesticide E * infectedPest E)
          0 0 := by
  ext i
  fin_cases i
  · change crop (p.perturbationDrift t E) =
      (p.linearizedMatrix t *ᵥ WithLp.ofLp E) 0 +
        (-(p.r / p.k) * crop E ^ 2 - p.α * crop E * susceptiblePest E -
          p.φ * p.α * crop E * infectedPest E)
    rw [crop_perturbationDrift, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    simp only [linearizedMatrix_zero_zero, linearizedMatrix_zero_one, linearizedMatrix_zero_two,
      linearizedMatrix_zero_three, linearizedMatrix_zero_four, zero_mul, add_zero, ← crop_def,
      ← susceptiblePest_def, ← infectedPest_def]
    field_simp [hp.k_ne_zero]; ring
  · change susceptiblePest (p.perturbationDrift t E) =
      (p.linearizedMatrix t *ᵥ WithLp.ofLp E) 1 +
        (p.c₁ * p.α * crop E * susceptiblePest E - p.lmb * susceptiblePest E * biopesticide E -
          p.m₁ * chemPesticide E * susceptiblePest E)
    rw [susceptiblePest_perturbationDrift, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    simp only [linearizedMatrix_one_zero, linearizedMatrix_one_one, linearizedMatrix_one_two,
      linearizedMatrix_one_three, linearizedMatrix_one_four, zero_mul, zero_add, add_zero,
      ← susceptiblePest_def]
    ring
  · change infectedPest (p.perturbationDrift t E) =
      (p.linearizedMatrix t *ᵥ WithLp.ofLp E) 2 +
        (p.c₂ * p.φ * p.α * crop E * infectedPest E + p.lmb * susceptiblePest E * biopesticide E -
          p.m₂ * chemPesticide E * infectedPest E)
    rw [infectedPest_perturbationDrift, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    simp only [linearizedMatrix_two_zero, linearizedMatrix_two_one, linearizedMatrix_two_two,
      linearizedMatrix_two_three, linearizedMatrix_two_four, zero_mul, zero_add, add_zero,
      ← susceptiblePest_def, ← infectedPest_def]
    ring
  · change biopesticide (p.perturbationDrift t E) =
      (p.linearizedMatrix t *ᵥ WithLp.ofLp E) 3 + 0
    rw [biopesticide_perturbationDrift, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    simp only [linearizedMatrix_three_zero, linearizedMatrix_three_one, linearizedMatrix_three_two,
      linearizedMatrix_three_three, linearizedMatrix_three_four, zero_mul, zero_add, add_zero,
      ← infectedPest_def, ← biopesticide_def]
    ring
  · change chemPesticide (p.perturbationDrift t E) =
      (p.linearizedMatrix t *ᵥ WithLp.ofLp E) 4 + 0
    rw [chemPesticide_perturbationDrift, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    simp only [linearizedMatrix_four_zero, linearizedMatrix_four_one, linearizedMatrix_four_two,
      linearizedMatrix_four_three, linearizedMatrix_four_four, zero_mul, zero_add, add_zero,
      ← chemPesticide_def]

/-- When `τ₁ = τ₂`, `linearizedMatrix` agrees with `linearizedBranchMatrix` on `(0, τ₁]`. -/
theorem linearizedMatrix_eq_linearizedBranchMatrix_of_mem_Ioc {p : IPMParams}
    (hp : p.HasStandingAssumptions) (hτ : p.τ₁ = p.τ₂) {t : ℝ} (ht : t ∈ Ioc 0 p.τ₁) :
    p.linearizedMatrix t = p.linearizedBranchMatrix t := by
  have hv := p.vStar_eq_vStarBranch_of_mem_Ioc hp ht
  have hs := p.sStar_eq_sStarBranch_of_mem_Ioc hp (hτ ▸ ht)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hv, hs]

/-- Continuity of `linearizedBranchMatrix` on `ℝ`. -/
@[fun_prop] theorem continuous_linearizedBranchMatrix (p : IPMParams) :
    Continuous p.linearizedBranchMatrix := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [linearizedBranchMatrix_def, Matrix.of_apply]
  split_ifs <;> fun_prop

/-! ## 2. Fundamental Matrix, Floquet Multipliers, and Monodromy Factorization -/

/-- Fundamental solution matrix `M(t) = dysonSeriesLeft linearizedBranchMatrix t` on the first
period. -/
noncomputable def fundamentalMatrix (p : IPMParams) (t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  TauCeti.dysonSeriesLeft p.linearizedBranchMatrix t

/-- Floquet monodromy matrix `M(τ₁) = monodromyOp linearizedBranchMatrix τ₁ 0` over one common
period `τ₁`. -/
noncomputable def monodromyMatrix (p : IPMParams) : Matrix (Fin 5) (Fin 5) ℝ :=
  TauCeti.monodromyOp p.linearizedBranchMatrix p.τ₁ 0

theorem fundamentalMatrix_def (p : IPMParams) (t : ℝ) :
    p.fundamentalMatrix t = TauCeti.dysonSeriesLeft p.linearizedBranchMatrix t := rfl

theorem monodromyMatrix_def (p : IPMParams) :
    p.monodromyMatrix = TauCeti.monodromyOp p.linearizedBranchMatrix p.τ₁ 0 := rfl

@[simp, grind =] theorem fundamentalMatrix_zero (p : IPMParams) :
    p.fundamentalMatrix 0 = 1 := by
  simp [fundamentalMatrix_def]

theorem monodromyMatrix_eq_fundamentalMatrix (p : IPMParams) :
    p.monodromyMatrix = p.fundamentalMatrix p.τ₁ := by
  rw [monodromyMatrix_def, TauCeti.monodromyOp_zero_right, fundamentalMatrix_def]

theorem hasDerivAt_fundamentalMatrix (p : IPMParams) (t : ℝ) :
    HasDerivAt p.fundamentalMatrix (p.linearizedBranchMatrix t * p.fundamentalMatrix t) t := by
  exact TauCeti.hasDerivAt_dysonSeriesLeft p.continuous_linearizedBranchMatrix t

theorem hasDerivAt_fundamentalMatrix_of_mem_Ioc {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hτ : p.τ₁ = p.τ₂) {t : ℝ} (ht : t ∈ Ioc 0 p.τ₁) :
    HasDerivAt p.fundamentalMatrix (p.linearizedMatrix t * p.fundamentalMatrix t) t := by
  rw [p.linearizedMatrix_eq_linearizedBranchMatrix_of_mem_Ioc hp hτ ht]
  exact p.hasDerivAt_fundamentalMatrix t

/-- First Floquet multiplier `λ₁ = exp(-r τ₁)` (crop biomass mode). -/
noncomputable def floquetMultiplier₁ (p : IPMParams) : ℝ := Real.exp (-p.r * p.τ₁)

/-- Second Floquet multiplier `λ₂ = exp(∫₀^{τ₁} (c₁ α k - λ v^*(t) - d - m₁ s^*(t)) dt)`
(susceptible pest mode). -/
noncomputable def floquetMultiplier₂ (p : IPMParams) : ℝ :=
  Real.exp (∫ t in (0 : ℝ)..p.τ₁, (p.c₁ * p.α * p.k - p.lmb * p.vStar t - p.d - p.m₁ * p.sStar t))

/-- Third Floquet multiplier `λ₃ = exp(∫₀^{τ₁} (c₂ φ k α - (d + δ) - m₂ s^*(t)) dt)`
(infected pest mode). -/
noncomputable def floquetMultiplier₃ (p : IPMParams) : ℝ :=
  Real.exp (∫ t in (0 : ℝ)..p.τ₁, (p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) - p.m₂ * p.sStar t))

/-- Fourth Floquet multiplier `λ₄ = exp(-γ τ₁)` (biopesticide mode). -/
noncomputable def floquetMultiplier₄ (p : IPMParams) : ℝ := Real.exp (-p.γ * p.τ₁)

/-- Fifth Floquet multiplier `λ₅ = exp(-μ τ₁)` (chemical pesticide mode). -/
noncomputable def floquetMultiplier₅ (p : IPMParams) : ℝ := Real.exp (-p.μ * p.τ₁)

theorem floquetMultiplier₁_def (p : IPMParams) :
    p.floquetMultiplier₁ = Real.exp (-p.r * p.τ₁) := rfl

theorem floquetMultiplier₂_def (p : IPMParams) :
    p.floquetMultiplier₂ = Real.exp
      (∫ t in (0 : ℝ)..p.τ₁, (p.c₁ * p.α * p.k - p.lmb * p.vStar t - p.d - p.m₁ * p.sStar t)) :=
  rfl

theorem floquetMultiplier₃_def (p : IPMParams) :
    p.floquetMultiplier₃ = Real.exp
      (∫ t in (0 : ℝ)..p.τ₁, (p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) - p.m₂ * p.sStar t)) := rfl

theorem floquetMultiplier₄_def (p : IPMParams) :
    p.floquetMultiplier₄ = Real.exp (-p.γ * p.τ₁) := rfl

theorem floquetMultiplier₅_def (p : IPMParams) :
    p.floquetMultiplier₅ = Real.exp (-p.μ * p.τ₁) := rfl

theorem floquetMultiplier₁_pos (p : IPMParams) : 0 < p.floquetMultiplier₁ := Real.exp_pos _
theorem floquetMultiplier₂_pos (p : IPMParams) : 0 < p.floquetMultiplier₂ := Real.exp_pos _
theorem floquetMultiplier₃_pos (p : IPMParams) : 0 < p.floquetMultiplier₃ := Real.exp_pos _
theorem floquetMultiplier₄_pos (p : IPMParams) : 0 < p.floquetMultiplier₄ := Real.exp_pos _
theorem floquetMultiplier₅_pos (p : IPMParams) : 0 < p.floquetMultiplier₅ := Real.exp_pos _

theorem floquetMultiplier₁_lt_one {p : IPMParams} (hp : p.HasStandingAssumptions) :
    p.floquetMultiplier₁ < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hp.r_pos) hp.τ₁_pos)

theorem floquetMultiplier₄_lt_one {p : IPMParams} (hp : p.HasStandingAssumptions) :
    p.floquetMultiplier₄ < 1 := hp.exp_neg_γ_τ₁_lt_one

theorem floquetMultiplier₅_lt_one {p : IPMParams} (hp : p.HasStandingAssumptions) :
    p.floquetMultiplier₅ < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hp.μ_pos) hp.τ₁_pos)

theorem floquetMultiplier₂_lt_one_iff_integral (p : IPMParams) :
    p.floquetMultiplier₂ < 1 ↔
      ∫ t in (0 : ℝ)..p.τ₁,
        (p.c₁ * p.α * p.k - p.lmb * p.vStar t - p.d - p.m₁ * p.sStar t) < 0 := by
  rw [floquetMultiplier₂_def, Real.exp_lt_one_iff]

theorem floquetMultiplier₃_lt_one_iff_integral (p : IPMParams) :
    p.floquetMultiplier₃ < 1 ↔
      ∫ t in (0 : ℝ)..p.τ₁,
        (p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) - p.m₂ * p.sStar t) < 0 := by
  rw [floquetMultiplier₃_def, Real.exp_lt_one_iff]

/-- Exact closed-form evaluation of `floquetMultiplier₂` when `τ₁ = τ₂`. -/
theorem floquetMultiplier₂_eq {p : IPMParams} (hp : p.HasStandingAssumptions) (hτ : p.τ₁ = p.τ₂) :
    p.floquetMultiplier₂ =
      Real.exp ((p.c₁ * p.α * p.k - p.d) * p.τ₁ - p.lmb * p.vᵢ / p.γ - p.m₁ * p.sᵢ / p.μ) := by
  rw [floquetMultiplier₂_def]
  congr 1
  have hint_v := (p.intervalIntegrable_vStar hp 0 p.τ₁).const_mul p.lmb
  have hint_s := (p.intervalIntegrable_sStar hp 0 p.τ₁).const_mul p.m₁
  have hrew : (fun t ↦ p.c₁ * p.α * p.k - p.lmb * p.vStar t - p.d - p.m₁ * p.sStar t) =
      fun t ↦ ((p.c₁ * p.α * p.k - p.d) - p.lmb * p.vStar t) - p.m₁ * p.sStar t := by
    ext t; ring
  have hs_int : ∫ t in (0 : ℝ)..p.τ₁, p.sStar t = p.sᵢ / p.μ := by
    rw [hτ]; exact p.integral_sStar_zero_τ₂ hp
  rw [hrew, integral_sub (intervalIntegrable_const.sub hint_v) hint_s,
    integral_sub intervalIntegrable_const hint_v, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    p.integral_vStar_zero_τ₁ hp, hs_int]
  ring

/-- Exact closed-form evaluation of `floquetMultiplier₃` when `τ₁ = τ₂`. -/
theorem floquetMultiplier₃_eq {p : IPMParams} (hp : p.HasStandingAssumptions) (hτ : p.τ₁ = p.τ₂) :
    p.floquetMultiplier₃ =
      Real.exp ((p.c₂ * p.φ * p.k * p.α - (p.d + p.δ)) * p.τ₁ - p.m₂ * p.sᵢ / p.μ) := by
  rw [floquetMultiplier₃_def]
  congr 1
  have hint_s := (p.intervalIntegrable_sStar hp 0 p.τ₁).const_mul p.m₂
  have hs_int : ∫ t in (0 : ℝ)..p.τ₁, p.sStar t = p.sᵢ / p.μ := by
    rw [hτ]; exact p.integral_sStar_zero_τ₂ hp
  rw [integral_sub intervalIntegrable_const hint_s, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, intervalIntegral.integral_const_mul, hs_int]
  ring

/-- Closed-form characterization of `floquetMultiplier₂ < 1` under `τ₁ = τ₂`. -/
theorem floquetMultiplier₂_lt_one_iff {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hτ : p.τ₁ = p.τ₂) :
    p.floquetMultiplier₂ < 1 ↔
      (p.c₁ * p.α * p.k - p.d) * p.τ₁ < p.lmb * p.vᵢ / p.γ + p.m₁ * p.sᵢ / p.μ := by
  rw [p.floquetMultiplier₂_eq hp hτ, Real.exp_lt_one_iff]
  constructor <;> intro h <;> linarith

/-- Closed-form characterization of `floquetMultiplier₃ < 1` under `τ₁ = τ₂`. -/
theorem floquetMultiplier₃_lt_one_iff {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hτ : p.τ₁ = p.τ₂) :
    p.floquetMultiplier₃ < 1 ↔
      (p.c₂ * p.φ * p.k * p.α - (p.d + p.δ)) * p.τ₁ < p.m₂ * p.sᵢ / p.μ := by
  rw [p.floquetMultiplier₃_eq hp hτ, Real.exp_lt_one_iff]
  constructor <;> intro h <;> linarith

/-! ### Upper-Triangular Basis Conjugation and Monodromy Characteristic Polynomial -/

/-- Coordinate permutation `(0, 1, 2, 3, 4) ↦ (0, 4, 3, 1, 2)` whose inverse orders the five
compartments as `(x, v, s, z, y)` so that `linearizedBranchMatrix` becomes upper triangular. -/
def upperTriangularEquiv : Fin 5 ≃ Fin 5 where
  toFun := ![0, 4, 3, 1, 2]
  invFun := ![0, 3, 4, 2, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp] theorem upperTriangularEquiv_symm_zero : upperTriangularEquiv.symm 0 = 0 := rfl
@[simp] theorem upperTriangularEquiv_symm_one : upperTriangularEquiv.symm 1 = 3 := rfl
@[simp] theorem upperTriangularEquiv_symm_two : upperTriangularEquiv.symm 2 = 4 := rfl
@[simp] theorem upperTriangularEquiv_symm_three : upperTriangularEquiv.symm 3 = 2 := rfl
@[simp] theorem upperTriangularEquiv_symm_four : upperTriangularEquiv.symm 4 = 1 := rfl

/-- Reindexing `linearizedBranchMatrix t` by `upperTriangularEquiv` produces an upper-triangular
matrix at every `t : ℝ`. -/
theorem isUpperTriangular_reindex_linearizedBranchMatrix (p : IPMParams) (t : ℝ) :
    ((p.linearizedBranchMatrix t).reindex upperTriangularEquiv upperTriangularEquiv)
      |>.IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

private theorem hasDerivAt_dysonSeriesLeft_entry {m : Type*} [Fintype m] [DecidableEq m]
    {B : ℝ → Matrix m m ℝ} (hB : Continuous B) (i j : m) (t : ℝ) :
    HasDerivAt (fun s ↦ TauCeti.dysonSeriesLeft B s i j)
      (∑ k : m, B t i k * TauCeti.dysonSeriesLeft B t k j) t := by
  have hcol := hasDerivAt_pi.mp (TauCeti.hasDerivAt_dysonSeriesLeft_mulVec hB (Pi.single j 1) t) i
  have heq : (fun s ↦ (TauCeti.dysonSeriesLeft B s *ᵥ Pi.single j 1) i) =
      fun s ↦ TauCeti.dysonSeriesLeft B s i j := by
    ext s; simp [Matrix.mulVec_single]
  rw [heq] at hcol
  refine hcol.congr_deriv ?_
  have hv : TauCeti.dysonSeriesLeft B t *ᵥ Pi.single j 1 =
      fun k ↦ TauCeti.dysonSeriesLeft B t k j := by
    ext k; simp [Matrix.mulVec_single]
  rw [hv]
  simp [Matrix.mulVec, dotProduct]

private theorem isUpperTriangular_dysonSeriesLeft {B : ℝ → Matrix (Fin 5) (Fin 5) ℝ}
    (hB : Continuous B) (htri : ∀ t, (B t).IsUpperTriangular) (t : ℝ) :
    (TauCeti.dysonSeriesLeft B t).IsUpperTriangular := by
  intro i j hij
  let S := {r : Fin 5 // j < r}
  let Bsub : ℝ → Matrix S S ℝ := fun s ↦ Matrix.of fun r k ↦ B s r.1 k.1
  have hBsub : Continuous Bsub :=
    continuous_matrix fun r k ↦ (continuous_apply k.1).comp ((continuous_apply r.1).comp hB)
  let w : ℝ → S → ℝ := fun s r ↦ TauCeti.dysonSeriesLeft B s r.1 j
  have hw_deriv : ∀ s, HasDerivAt w (Bsub s *ᵥ w s) s := fun s ↦ by
    rw [hasDerivAt_pi]
    rintro ⟨r, hr⟩
    refine (hasDerivAt_dysonSeriesLeft_entry hB r j s).congr_deriv ?_
    simp only [Bsub, w, Matrix.mulVec, dotProduct, Matrix.of_apply]
    let g : Fin 5 → ℝ := fun k ↦ B s r k * TauCeti.dysonSeriesLeft B s k j
    have hsub : (∑ k : S, g k.1) = ∑ k ∈ Finset.univ.filter (j < ·), g k :=
      (Finset.sum_subtype (Finset.univ.filter (j < ·)) (by simp) g).symm
    have hfull : (∑ k ∈ Finset.univ.filter (j < ·), g k) = ∑ k : Fin 5, g k := by
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      rw [Finset.mem_filter] at hk; push Not at hk
      have hkr : k < r := lt_of_le_of_lt (hk (Finset.mem_univ k)) hr
      dsimp only [g]
      rw [htri s hkr, zero_mul]
    exact hfull.symm.trans hsub.symm
  have hw0 : w 0 = 0 := by
    ext ⟨r, hr⟩
    simp [w, Matrix.one_apply_ne hr.ne']
  have hwt := congrFun (TauCeti.eq_dysonSeriesLeft_mulVec hBsub hw_deriv t) ⟨i, hij⟩
  simpa [w, hw0] using hwt

private theorem dysonSeriesLeft_diag_of_isUpperTriangular {B : ℝ → Matrix (Fin 5) (Fin 5) ℝ}
    (hB : Continuous B) (htri : ∀ t, (B t).IsUpperTriangular) (i : Fin 5) (t : ℝ) :
    TauCeti.dysonSeriesLeft B t i i = Real.exp (∫ s in (0 : ℝ)..t, B s i i) := by
  have htri_M := isUpperTriangular_dysonSeriesLeft hB htri
  have hdiag_deriv : ∀ s ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun u ↦ TauCeti.dysonSeriesLeft B u i i)
        (B s i i • TauCeti.dysonSeriesLeft B s i i) univ s := fun s _ ↦ by
    rw [hasDerivWithinAt_univ, smul_eq_mul]
    refine (hasDerivAt_dysonSeriesLeft_entry hB i i s).congr_deriv ?_
    rw [Finset.sum_eq_single i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [htri s hlt, zero_mul]
      · rw [htri_M s hgt, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hBi : ContinuousOn (fun s ↦ B s i i) univ :=
    ((continuous_apply i).comp ((continuous_apply i).comp hB)).continuousOn
  have heq := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_univ hBi
    hdiag_deriv (mem_univ (0 : ℝ)) (mem_univ t)
  simpa using heq

private theorem reindex_fundamentalMatrix_eq_dysonSeriesLeft (p : IPMParams) (t : ℝ) :
    (p.fundamentalMatrix t).reindex upperTriangularEquiv upperTriangularEquiv =
      TauCeti.dysonSeriesLeft
        (fun s ↦ (p.linearizedBranchMatrix s).reindex upperTriangularEquiv upperTriangularEquiv)
        t := by
  let B : ℝ → Matrix (Fin 5) (Fin 5) ℝ :=
    fun s ↦ (p.linearizedBranchMatrix s).reindex upperTriangularEquiv upperTriangularEquiv
  have hB : Continuous B :=
    continuous_matrix fun i j ↦
      (continuous_apply (upperTriangularEquiv.symm j)).comp
        ((continuous_apply (upperTriangularEquiv.symm i)).comp p.continuous_linearizedBranchMatrix)
  let Y : ℝ → Matrix (Fin 5) (Fin 5) ℝ :=
    fun s ↦ (p.fundamentalMatrix s).reindex upperTriangularEquiv upperTriangularEquiv
  have hY_col : ∀ j s, HasDerivAt (fun u ↦ Y u *ᵥ Pi.single j 1)
      (B s *ᵥ (Y s *ᵥ Pi.single j 1)) s := fun j s ↦ by
    rw [hasDerivAt_pi]
    intro i
    have hentry : HasDerivAt
        (fun u ↦ p.fundamentalMatrix u (upperTriangularEquiv.symm i)
          (upperTriangularEquiv.symm j))
        (∑ k : Fin 5, p.linearizedBranchMatrix s (upperTriangularEquiv.symm i) k *
          p.fundamentalMatrix s k (upperTriangularEquiv.symm j)) s := by
      simpa [← p.fundamentalMatrix_def] using
        hasDerivAt_dysonSeriesLeft_entry p.continuous_linearizedBranchMatrix
          (upperTriangularEquiv.symm i) (upperTriangularEquiv.symm j) s
    have hfun : (fun u ↦ (Y u *ᵥ Pi.single j 1) i) =
        fun u ↦ p.fundamentalMatrix u (upperTriangularEquiv.symm i)
          (upperTriangularEquiv.symm j) := by
      ext u; simp [Y, Matrix.mulVec_single]
    rw [hfun]
    refine hentry.congr_deriv ?_
    have hv : Y s *ᵥ Pi.single j 1 = fun r ↦ Y s r j := by
      ext r; simp [Matrix.mulVec_single]
    rw [hv]
    simp only [Matrix.mulVec, dotProduct, B, Y, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Equiv.sum_comp upperTriangularEquiv.symm fun k ↦
      p.linearizedBranchMatrix s (upperTriangularEquiv.symm i) k *
        p.fundamentalMatrix s k (upperTriangularEquiv.symm j)).symm
  ext i j
  have hcol := congrFun (TauCeti.eq_dysonSeriesLeft_mulVec hB (hY_col j) t) i
  have hY0 : Y 0 *ᵥ Pi.single j 1 = Pi.single j 1 := by
    ext r
    simp [Y, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hY0] at hcol
  simpa [Y, B, Matrix.mulVec_single] using hcol

/-- Reindexing `fundamentalMatrix t` by `upperTriangularEquiv` produces an upper-triangular matrix
at every `t : ℝ`. -/
theorem isUpperTriangular_reindex_fundamentalMatrix (p : IPMParams) (t : ℝ) :
    ((p.fundamentalMatrix t).reindex upperTriangularEquiv upperTriangularEquiv)
      |>.IsUpperTriangular := by
  rw [p.reindex_fundamentalMatrix_eq_dysonSeriesLeft t]
  refine isUpperTriangular_dysonSeriesLeft ?_ p.isUpperTriangular_reindex_linearizedBranchMatrix t
  exact continuous_matrix fun i j ↦
    (continuous_apply (upperTriangularEquiv.symm j)).comp
      ((continuous_apply (upperTriangularEquiv.symm i)).comp p.continuous_linearizedBranchMatrix)

/-- Exact diagonal entries of `(fundamentalMatrix t).reindex upperTriangularEquiv
upperTriangularEquiv` for all `t : ℝ`. -/
theorem reindex_fundamentalMatrix_diag (p : IPMParams) (i : Fin 5) (t : ℝ) :
    (p.fundamentalMatrix t).reindex upperTriangularEquiv upperTriangularEquiv i i =
      Real.exp (∫ s in (0 : ℝ)..t,
        p.linearizedBranchMatrix s (upperTriangularEquiv.symm i)
          (upperTriangularEquiv.symm i)) := by
  rw [p.reindex_fundamentalMatrix_eq_dysonSeriesLeft t]
  refine dysonSeriesLeft_diag_of_isUpperTriangular ?_
    p.isUpperTriangular_reindex_linearizedBranchMatrix i t
  exact continuous_matrix fun r c ↦
    (continuous_apply (upperTriangularEquiv.symm c)).comp
      ((continuous_apply (upperTriangularEquiv.symm r)).comp p.continuous_linearizedBranchMatrix)

/-- Exact factorization of the characteristic polynomial of `monodromyMatrix` into the five linear
factors corresponding to `floquetMultiplier₁` through `floquetMultiplier₅` when `τ₁ = τ₂`. -/
theorem charpoly_monodromyMatrix {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hτ : p.τ₁ = p.τ₂) :
    p.monodromyMatrix.charpoly =
      (X - C p.floquetMultiplier₁) * (X - C p.floquetMultiplier₂) *
        (X - C p.floquetMultiplier₃) * (X - C p.floquetMultiplier₄) *
        (X - C p.floquetMultiplier₅) := by
  rw [p.monodromyMatrix_eq_fundamentalMatrix,
    ← Matrix.charpoly_reindex upperTriangularEquiv (p.fundamentalMatrix p.τ₁),
    Matrix.charpoly_of_isUpperTriangular _ (p.isUpperTriangular_reindex_fundamentalMatrix p.τ₁),
    Fin.prod_univ_five]
  simp only [p.reindex_fundamentalMatrix_diag _ p.τ₁, upperTriangularEquiv_symm_zero,
    upperTriangularEquiv_symm_one, upperTriangularEquiv_symm_two, upperTriangularEquiv_symm_three,
    upperTriangularEquiv_symm_four, linearizedBranchMatrix_zero_zero,
    linearizedBranchMatrix_three_three, linearizedBranchMatrix_four_four,
    linearizedBranchMatrix_two_two, linearizedBranchMatrix_one_one,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hd0 : Real.exp (p.τ₁ * -p.r) = p.floquetMultiplier₁ := by
    rw [floquetMultiplier₁_def]; congr 1; ring
  have hd1 : Real.exp (p.τ₁ * -p.γ) = p.floquetMultiplier₄ := by
    rw [floquetMultiplier₄_def]; congr 1; ring
  have hd2 : Real.exp (p.τ₁ * -p.μ) = p.floquetMultiplier₅ := by
    rw [floquetMultiplier₅_def]; congr 1; ring
  have hd3 : Real.exp (∫ s in (0 : ℝ)..p.τ₁,
      (p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) - p.m₂ * p.sStarBranch s)) =
      p.floquetMultiplier₃ := by
    rw [floquetMultiplier₃_def]
    congr 1
    rw [integral_of_le hp.τ₁_nonneg, integral_of_le hp.τ₁_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [p.sStar_eq_sStarBranch_of_mem_Ioc hp (hτ ▸ hs)]
  have hd4 : Real.exp (∫ s in (0 : ℝ)..p.τ₁,
      (p.c₁ * p.α * p.k - p.lmb * p.vStarBranch s - p.d - p.m₁ * p.sStarBranch s)) =
      p.floquetMultiplier₂ := by
    rw [floquetMultiplier₂_def]
    congr 1
    rw [integral_of_le hp.τ₁_nonneg, integral_of_le hp.τ₁_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [p.vStar_eq_vStarBranch_of_mem_Ioc hp hs,
      p.sStar_eq_sStarBranch_of_mem_Ioc hp (hτ ▸ hs)]
  rw [hd0, hd1, hd2, hd3, hd4]
  ring

/-- The real roots of `monodromyMatrix.charpoly` are precisely the five Floquet multipliers. -/
theorem isRoot_charpoly_monodromyMatrix_iff {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hτ : p.τ₁ = p.τ₂) {μ : ℝ} :
    p.monodromyMatrix.charpoly.IsRoot μ ↔
      μ = p.floquetMultiplier₁ ∨ μ = p.floquetMultiplier₂ ∨ μ = p.floquetMultiplier₃ ∨
        μ = p.floquetMultiplier₄ ∨ μ = p.floquetMultiplier₅ := by
  rw [p.charpoly_monodromyMatrix hp hτ]
  simp only [Polynomial.IsRoot.def, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]
  tauto

/-- Every eigenvalue of `monodromyMatrix` is a root of `monodromyMatrix.charpoly` and conversely. -/
theorem exists_eigenvector_monodromyMatrix_iff_isRoot (p : IPMParams) (μ : ℝ) :
    (∃ v : Fin 5 → ℝ, v ≠ 0 ∧ p.monodromyMatrix *ᵥ v = μ • v) ↔
      p.monodromyMatrix.charpoly.IsRoot μ := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
  have hdet : (Matrix.diagonal (fun _ : Fin 5 ↦ μ) - p.monodromyMatrix).det = 0 ↔
      ∃ v : Fin 5 → ℝ, v ≠ 0 ∧ p.monodromyMatrix *ᵥ v = μ • v := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    have hdiag : Matrix.diagonal (fun _ : Fin 5 ↦ μ) *ᵥ v = μ • v := by
      ext i; simp [Matrix.mulVec_diagonal]
    rw [Matrix.sub_mulVec, hdiag, sub_eq_zero, eq_comm]
  exact hdet.symm

/-- Floquet spectral stability criterion: under standing assumptions and equal impulse periods
`τ₁ = τ₂`, all characteristic multipliers of `monodromyMatrix` have modulus strictly less than `1`
if and only if `floquetMultiplier₂ < 1` and `floquetMultiplier₃ < 1`. -/
theorem forall_isRoot_charpoly_monodromyMatrix_abs_lt_one_iff {p : IPMParams}
    (hp : p.HasStandingAssumptions) (hτ : p.τ₁ = p.τ₂) :
    (∀ μ : ℝ, p.monodromyMatrix.charpoly.IsRoot μ → |μ| < 1) ↔
      p.floquetMultiplier₂ < 1 ∧ p.floquetMultiplier₃ < 1 := by
  constructor
  · intro hall
    have h2 := hall p.floquetMultiplier₂
      ((p.isRoot_charpoly_monodromyMatrix_iff hp hτ).mpr (Or.inr (Or.inl rfl)))
    have h3 := hall p.floquetMultiplier₃
      ((p.isRoot_charpoly_monodromyMatrix_iff hp hτ).mpr (Or.inr (Or.inr (Or.inl rfl))))
    rw [abs_of_pos p.floquetMultiplier₂_pos] at h2
    rw [abs_of_pos p.floquetMultiplier₃_pos] at h3
    exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩ μ hroot
    rcases (p.isRoot_charpoly_monodromyMatrix_iff hp hτ).mp hroot with
      rfl | rfl | rfl | rfl | rfl
    · rw [abs_of_pos p.floquetMultiplier₁_pos]; exact p.floquetMultiplier₁_lt_one hp
    · rw [abs_of_pos p.floquetMultiplier₂_pos]; exact h2
    · rw [abs_of_pos p.floquetMultiplier₃_pos]; exact h3
    · rw [abs_of_pos p.floquetMultiplier₄_pos]; exact p.floquetMultiplier₄_lt_one hp
    · rw [abs_of_pos p.floquetMultiplier₅_pos]; exact p.floquetMultiplier₅_lt_one hp

/-- Eigenvector formulation of the Floquet spectral stability criterion when `τ₁ = τ₂`. -/
theorem forall_eigenvalue_monodromyMatrix_abs_lt_one_iff {p : IPMParams}
    (hp : p.HasStandingAssumptions) (hτ : p.τ₁ = p.τ₂) :
    (∀ μ : ℝ, (∃ v : Fin 5 → ℝ, v ≠ 0 ∧ p.monodromyMatrix *ᵥ v = μ • v) → |μ| < 1) ↔
      p.floquetMultiplier₂ < 1 ∧ p.floquetMultiplier₃ < 1 := by
  simp_rw [p.exists_eigenvector_monodromyMatrix_iff_isRoot]
  exact p.forall_isRoot_charpoly_monodromyMatrix_abs_lt_one_iff hp hτ

end IPMParams

/-! ## 3. Non-Degenerate Benchmark Regime Witnessing Impulsive Floquet Stabilization -/

/-- Non-degenerate strictly positive 18-parameter IPM configuration in which both susceptible and
infected pests have positive net untreated growth (`c₁ α k > d` and `c₂ φ k α > d + δ`), yet
synchronized double-impulsive applications stabilize all five Floquet multipliers below `1`. -/
noncomputable def benchmarkStabilizedParams : IPMParams where
  r := 1
  k := 2
  α := 1
  φ := 1
  lmb := 2
  m₁ := 2
  m₂ := 3
  c₁ := 1
  c₂ := 1
  d := 1
  δ := 1 / 2
  θ := 1 / 2
  γ := 1
  μ := 1
  vᵢ := 1
  sᵢ := 1
  τ₁ := 1
  τ₂ := 1

/-- Joint satisfiability witness: `benchmarkStabilizedParams` satisfies `HasStandingAssumptions`,
has equal periods `τ₁ = τ₂`, has positive untreated pest growth rates, and satisfies
`|μ| < 1` for every root of `monodromyMatrix.charpoly`. -/
theorem benchmarkStabilizedParams_floquet_stable :
    let p := benchmarkStabilizedParams
    p.HasStandingAssumptions ∧ p.τ₁ = p.τ₂ ∧
      0 < p.c₁ * p.α * p.k - p.d ∧ 0 < p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) ∧
      ∀ μ : ℝ, p.monodromyMatrix.charpoly.IsRoot μ → |μ| < 1 := by
  intro p
  have hp : p.HasStandingAssumptions := by
    rw [IPMParams.hasStandingAssumptions_iff]
    dsimp [p, benchmarkStabilizedParams]
    norm_num
  have hτ : p.τ₁ = p.τ₂ := rfl
  refine ⟨hp, hτ, ?_, ?_,
    (p.forall_isRoot_charpoly_monodromyMatrix_abs_lt_one_iff hp hτ).mpr ⟨?_, ?_⟩⟩
  · dsimp [p, benchmarkStabilizedParams]; norm_num
  · dsimp [p, benchmarkStabilizedParams]; norm_num
  · rw [p.floquetMultiplier₂_lt_one_iff hp hτ]; dsimp [p, benchmarkStabilizedParams]; norm_num
  · rw [p.floquetMultiplier₃_lt_one_iff hp hτ]; dsimp [p, benchmarkStabilizedParams]; norm_num

end Papers.arxiv_2304_13548
