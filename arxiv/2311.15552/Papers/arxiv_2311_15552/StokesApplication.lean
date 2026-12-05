module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Stan, "Role of partial functionals
   in the study of variational systems", arXiv:2311.15552 (v1),
   https://arxiv.org/abs/2311.15552v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15552.Nemytskii
public import Papers.arxiv_2311_15552.PartialCriticalPoints
public import Papers.arxiv_2311_15552.StokesPrelims
public import Papers.arxiv_2311_15552.VariationalPrelims

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Variational Coupled Stokes-Type System via Partial Functionals

This module formalizes, under standard Lean axioms, the coupled stationary Stokes-type PDE system
application from Subsection 3.2 of Andrei Stan, *"Role of partial functionals in the study of
variational systems"* (`arXiv:2311.15552v1`):

1. **Stokes Nemytskii potential and partial energy functionals**: defines
   `stokesNemytskiiFunctional`, `stokesCoupledEnergyFunctional`, `stokesCoupledPartialEnergy1`, and
   `stokesCoupledPartialEnergy2` on `StokesEnergySpace hb hμ × StokesEnergySpace hb hμ`, together
   with definitional, evaluation, and set-integral representations over `Ω'`.
2. **`C¹` regularity, Riesz partial gradients, and automatic linear gradient growth**: proves
   Fréchet differentiability `hasFDerivAt_stokesNemytskiiFunctional` and `C¹` regularity
   `contDiff_one_stokesNemytskiiFunctional` by composing the `L²(Ω'; ℝ^N)` Krasnoselskii–Nemytskii
   functional with the continuous linear product value projection, identifies `partialGradU` and
   `partialGradV` with the lifted `L²` superposition operators `stokesEnergyL2Lift` applied to
   `nemytskiiGrad₁` and `nemytskiiGrad₂`, and deduces linear growth of `(potentialGrad₁,
   potentialGrad₂)` automatically from two-sided quadratic potential bounds and one-sided
   monotonicity (`exists_linear_grad_bound_of_two_sided_and_monotone`).
3. **Equivalence between partial critical points, the pressure-free fixed-point system, and the
   weak coupled Stokes PDE system**: characterizes partial critical points via the Stokes Riesz
   solution operator `stokesSolutionOp`
   (`isPartialCriticalPoint_stokesNemytskiiFunctional_iff_stokesSolutionOp`), defines the full
   velocity-pressure weak formulation `IsWeakCoupledStokesSolution` on `H¹₀(Ω')^N`, and proves
   equivalence with partial critical points together with unique recovery of zero-mean pressures
   `(p₁, p₂) ∈ L²₀(Ω') × L²₀(Ω')` on connected bounded Lipschitz domains via De Rham / Bogovskii
   theory (`existsUnique_zeroMeanPressures_of_isPartialCriticalPoint`,
   `exists_zeroMeanPressures_isWeakCoupledStokesSolution_iff_isPartialCriticalPoint`).
4. **Existence of coupled Stokes solutions, Nash equilibria, and nontrivial `ℝ³` unit-ball
   witness**: proves existence of a partial critical point, critical point of the indefinite total
   energy, and Nash saddle-point equilibrium in `StokesEnergySpace`
   (`exists_coupled_stokes_criticalPoint_and_nash`), upgrades to weak velocity-pressure solutions
   with unique zero-mean pressures under both the `(h1)`-ordered growth bound
   (`exists_coupled_stokes_weakSolution_with_pressures`) and the printed `(H1)` variable ordering
   (`exists_coupled_stokes_weakSolution_with_pressures_printedH1`), and constructs an explicit
   nonlinear coupled `C¹` potential on the open unit ball `unitBall3 ⊆ ℝ³` whose coupled Stokes
   velocity-pressure solution satisfies `(u₁*, p₁*) ≠ 0` and `(u₂*, p₂*) ≠ 0`
   (`exists_nontrivial_coupled_stokes_solution_unitBall3`).

## Main declarations

* Coupled Stokes functionals: `stokesNemytskiiFunctional`, `stokesNemytskiiFunctional_def`,
  `stokesNemytskiiFunctional_apply`, `stokesNemytskiiFunctional_eq_setIntegral`,
  `stokesCoupledEnergyFunctional`, `stokesCoupledEnergyFunctional_def`,
  `stokesCoupledEnergyFunctional_apply`, `stokesCoupledPartialEnergy1`,
  `stokesCoupledPartialEnergy1_def`, `stokesCoupledPartialEnergy1_apply`,
  `stokesCoupledPartialEnergy2`, `stokesCoupledPartialEnergy2_def`,
  `stokesCoupledPartialEnergy2_apply`.
* `C¹` calculus and Riesz partial gradients: `hasFDerivAt_stokesNemytskiiFunctional`,
  `fderiv_stokesNemytskiiFunctional_apply`, `contDiff_one_stokesNemytskiiFunctional`,
  `partialGradU_stokesNemytskiiFunctional_eq`, `partialGradV_stokesNemytskiiFunctional_eq`,
  `exists_linear_grad_bound_of_two_sided_and_monotone`.
* Fixed-point and weak PDE equivalence:
  `fderiv_stokesCoupledEnergyFunctional_eq_zero_iff_isPartialCriticalPoint`,
  `isPartialCriticalPoint_stokesNemytskiiFunctional_iff_stokesSolutionOp`,
  `IsWeakCoupledStokesSolution`, `isWeakCoupledStokesSolution_def`,
  `isWeakCoupledStokesSolution_iff`, `isPartialCriticalPoint_of_isWeakCoupledStokesSolution`,
  `existsUnique_zeroMeanPressures_of_isPartialCriticalPoint`,
  `exists_zeroMeanPressures_isWeakCoupledStokesSolution_iff_isPartialCriticalPoint`.
* Main existence theorems and unit-ball witness:
  `exists_coupled_stokes_criticalPoint_and_nash`,
  `exists_coupled_stokes_weakSolution_with_pressures`,
  `exists_coupled_stokes_weakSolution_with_pressures_printedH1`,
  `exists_nontrivial_coupled_stokes_solution_unitBall3`.

## Source correspondence

Read against `elsarticle-template-harv.tex` (`arXiv:2311.15552v1`,
Subsection 3.2, lines 735–767):

* Coupled Stokes PDE system (, lines 739–750): `IsWeakCoupledStokesSolution`.
* Pressure-free fixed-point reformulation (, lines
  752–758) and Nemytskii functional `N(u₁, u₂) = ∫_{Ω'} F(u₁, u₂)` on `V × V` (lines 760–762):
  `stokesNemytskiiFunctional`, `stokesCoupledEnergyFunctional`, `stokesCoupledPartialEnergy1`,
  `stokesCoupledPartialEnergy2`, `hasFDerivAt_stokesNemytskiiFunctional`,
  `contDiff_one_stokesNemytskiiFunctional`, `partialGradU_stokesNemytskiiFunctional_eq`,
  `partialGradV_stokesNemytskiiFunctional_eq`,
  `isPartialCriticalPoint_stokesNemytskiiFunctional_iff_stokesSolutionOp`,
  `isPartialCriticalPoint_of_isWeakCoupledStokesSolution`,
  `existsUnique_zeroMeanPressures_of_isPartialCriticalPoint`,
  `exists_zeroMeanPressures_isWeakCoupledStokesSolution_iff_isPartialCriticalPoint`.
* Verification of `(h1)`–`(h3)` with `θ = 1 / (λ₁ + μ)` and existence of weak coupled Stokes
  solutions with De Rham pressures (lines 763–767):
  `exists_coupled_stokes_criticalPoint_and_nash`,
  `exists_coupled_stokes_weakSolution_with_pressures`,
  `exists_coupled_stokes_weakSolution_with_pressures_printedH1`,
  `exists_nontrivial_coupled_stokes_solution_unitBall3`.

## Formalization Notes

* Inherited from Subsection 3.1 (, line 667 of `arXiv:2311.15552v1`), the
  second inequality of `(H2)` pairs `F_{u₂}(x, y) - F_{u₂}(x', y')` with `y - y'` rather than
  `x - x'`; meanwhile, substituting `θ = 1 / (λ₁ + μ)` on line 763 makes both the `(H1)` threshold
  `1 / (4 θ) = (λ₁ + μ) / 4` and the `(H3)` matrix `M = (1 / (λ₁ + μ)) • M_bar` exact without
  modification because the squared `L²`–energy Poincaré factor on `V(Ω')` is `1 / (λ₁ + μ)`.
* Minor notation slips in lines 754–755 and line 766 of
  `arXiv:2311.15552v1`: since `S : V' → V` is the Riesz solution operator defined on line 308, the
  pressure-free system corresponding to  (line 743,
  `-Δ u₂ + μ u₂ + ∇ p₂ = -F_{u₂}(u₁, u₂)`) and Section 2 (`-v = N_v(u, v)`) is
  `(u₁ = S(F_{u₁}(u₁, u₂)), -u₂ = S(F_{u₂}(u₁, u₂)))` rather than
  `(u₁ = S⁻¹ F_{u₁}, u₂ = S⁻¹ F_{u₂})`, and the velocity-pressure solution pair on line 766 is
  `((u₁*, p₁), (u₂*, p₂))` rather than `((u₁*, p₂), (u₂*, p₂))`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_15552

open Bornology Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped Distributions ENNReal InnerProductSpace Matrix NNReal Topology

section CoupledStokes

attribute [local irreducible] MeasureTheory.Measure.restrict

/-! ### 1. Coupled Stokes Functionals on `StokesEnergySpace` -/

section Functionals

variable {N : ℕ} {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}

/-- Nemytskii potential functional `(u₁, u₂) ↦ ∫_{Ω'} F(u₁(z), u₂(z)) dz` on
`StokesEnergySpace hb hμ × StokesEnergySpace hb hμ`, obtained by pulling back the Bochner
`L²(Ω'; ℝ^N)` Krasnoselskii–Nemytskii functional along `stokesEnergyValueCLM hb hμ`. -/
@[expose] def stokesNemytskiiFunctional
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) :
    StokesEnergySpace hb hμ × StokesEnergySpace hb hμ → ℝ :=
  fun p ↦ nemytskiiFunctional (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
    (stokesEnergyValueCLM hb hμ p.1, stokesEnergyValueCLM hb hμ p.2)

/-- Definitional unfolding of `stokesNemytskiiFunctional`. -/
theorem stokesNemytskiiFunctional_def
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) :
    stokesNemytskiiFunctional hb hμ F =
      fun p ↦ nemytskiiFunctional (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
        (stokesEnergyValueCLM hb hμ p.1, stokesEnergyValueCLM hb hμ p.2) := rfl

/-- Evaluation of `stokesNemytskiiFunctional hb hμ F` on a pair `(u₁, u₂)`. -/
@[simp, grind =]
theorem stokesNemytskiiFunctional_apply
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u₁ u₂ : StokesEnergySpace hb hμ) :
    stokesNemytskiiFunctional hb hμ F (u₁, u₂) =
      nemytskiiFunctional (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
        (stokesEnergyValueCLM hb hμ u₁, stokesEnergyValueCLM hb hμ u₂) := rfl

/-- Set-integral representation `stokesNemytskiiFunctional hb hμ F (u₁, u₂) = ∫_{Ω'} F(u₁, u₂)`. -/
theorem stokesNemytskiiFunctional_eq_setIntegral
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u₁ u₂ : StokesEnergySpace hb hμ) :
    stokesNemytskiiFunctional hb hμ F (u₁, u₂) =
      ∫ z in (Ω' : Set (EuclideanSpace ℝ (Fin N))),
        F (stokesEnergyValueCLM hb hμ u₁ z, stokesEnergyValueCLM hb hμ u₂ z) := by
  rw [stokesNemytskiiFunctional_apply, nemytskiiFunctional_apply]

/-- Indefinite total variational energy functional
`E(u₁, u₂) = (1 / 2) |u₁|_V² - (1 / 2) |u₂|_V² - ∫_{Ω'} F(u₁, u₂)` associated with the coupled
Stokes-type system on `StokesEnergySpace hb hμ × StokesEnergySpace hb hμ`. -/
@[expose] def stokesCoupledEnergyFunctional
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) :
    StokesEnergySpace hb hμ × StokesEnergySpace hb hμ → ℝ :=
  energyFunctional (stokesNemytskiiFunctional hb hμ F)

/-- Definitional unfolding of `stokesCoupledEnergyFunctional`. -/
theorem stokesCoupledEnergyFunctional_def
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) :
    stokesCoupledEnergyFunctional hb hμ F = energyFunctional (stokesNemytskiiFunctional hb hμ F) :=
  rfl

/-- Evaluation of `stokesCoupledEnergyFunctional hb hμ F` on `(u₁, u₂)`. -/
@[simp, grind =]
theorem stokesCoupledEnergyFunctional_apply
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u₁ u₂ : StokesEnergySpace hb hμ) :
    stokesCoupledEnergyFunctional hb hμ F (u₁, u₂) =
      (1 / 2 : ℝ) * ‖u₁‖ ^ 2 - (1 / 2 : ℝ) * ‖u₂‖ ^ 2 -
        stokesNemytskiiFunctional hb hμ F (u₁, u₂) := rfl

/-- First partial energy functional `E₁(u₁, u₂) = (1 / 2) |u₁|_V² - ∫_{Ω'} F(u₁, u₂)` on
`StokesEnergySpace hb hμ`. -/
@[expose] def stokesCoupledPartialEnergy1
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) :
    StokesEnergySpace hb hμ → StokesEnergySpace hb hμ → ℝ :=
  partialEnergy1 (stokesNemytskiiFunctional hb hμ F)

/-- Definitional unfolding of `stokesCoupledPartialEnergy1`. -/
theorem stokesCoupledPartialEnergy1_def
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) :
    stokesCoupledPartialEnergy1 hb hμ F = partialEnergy1 (stokesNemytskiiFunctional hb hμ F) := rfl

/-- Evaluation of `stokesCoupledPartialEnergy1 hb hμ F u₁ u₂`. -/
@[simp, grind =]
theorem stokesCoupledPartialEnergy1_apply
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u₁ u₂ : StokesEnergySpace hb hμ) :
    stokesCoupledPartialEnergy1 hb hμ F u₁ u₂ =
      (1 / 2 : ℝ) * ‖u₁‖ ^ 2 - stokesNemytskiiFunctional hb hμ F (u₁, u₂) := rfl

/-- Second partial energy functional `E₂(u₁, u₂) = -(1 / 2) |u₂|_V² - ∫_{Ω'} F(u₁, u₂)` on
`StokesEnergySpace hb hμ`. -/
@[expose] def stokesCoupledPartialEnergy2
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) :
    StokesEnergySpace hb hμ → StokesEnergySpace hb hμ → ℝ :=
  partialEnergy2 (stokesNemytskiiFunctional hb hμ F)

/-- Definitional unfolding of `stokesCoupledPartialEnergy2`. -/
theorem stokesCoupledPartialEnergy2_def
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) :
    stokesCoupledPartialEnergy2 hb hμ F = partialEnergy2 (stokesNemytskiiFunctional hb hμ F) := rfl

/-- Evaluation of `stokesCoupledPartialEnergy2 hb hμ F u₁ u₂`. -/
@[simp, grind =]
theorem stokesCoupledPartialEnergy2_apply
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u₁ u₂ : StokesEnergySpace hb hμ) :
    stokesCoupledPartialEnergy2 hb hμ F u₁ u₂ =
      -(1 / 2 : ℝ) * ‖u₂‖ ^ 2 - stokesNemytskiiFunctional hb hμ F (u₁, u₂) := rfl

end Functionals

/-! ### 2. `C¹` Regularity, Riesz Partial Gradients, and Automatic Linear Growth -/

section RegularityAndGradients

variable {N : ℕ} {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}

private lemma isFiniteMeasure_restrict_of_isBounded
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) :
    IsFiniteMeasure (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩

/-- Pointwise Fréchet differentiability of `stokesNemytskiiFunctional hb hμ F` on
`StokesEnergySpace hb hμ × StokesEnergySpace hb hμ` under `C¹` regularity and linear growth of
`(potentialGrad₁ F, potentialGrad₂ F)`. -/
theorem hasFDerivAt_stokesNemytskiiFunctional
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin N),
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (p : StokesEnergySpace hb hμ × StokesEnergySpace hb hμ) :
    HasFDerivAt (stokesNemytskiiFunctional hb hμ F)
      ((nemytskiiFDerivCLM (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
          (stokesEnergyValueCLM hb hμ p.1, stokesEnergyValueCLM hb hμ p.2)).comp
        ((stokesEnergyValueCLM hb hμ).prodMap (stokesEnergyValueCLM hb hμ))) p := by
  have : IsFiniteMeasure (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict_of_isBounded hb
  let J := (stokesEnergyValueCLM hb hμ).prodMap (stokesEnergyValueCLM hb hμ)
  exact (hasFDerivAt_nemytskiiFunctional hF hlin (J p)).comp p J.hasFDerivAt

/-- Explicit directional evaluation of `fderiv ℝ (stokesNemytskiiFunctional hb hμ F) (u₁, u₂)` on a
pair `(h₁, h₂)`. -/
theorem fderiv_stokesNemytskiiFunctional_apply
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin N),
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (u₁ u₂ h₁ h₂ : StokesEnergySpace hb hμ) :
    fderiv ℝ (stokesNemytskiiFunctional hb hμ F) (u₁, u₂) (h₁, h₂) =
      ⟪nemytskiiGrad₁ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
          (stokesEnergyValueCLM hb hμ u₁) (stokesEnergyValueCLM hb hμ u₂),
        stokesEnergyValueCLM hb hμ h₁⟫_ℝ +
      ⟪nemytskiiGrad₂ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
          (stokesEnergyValueCLM hb hμ u₁) (stokesEnergyValueCLM hb hμ u₂),
        stokesEnergyValueCLM hb hμ h₂⟫_ℝ := by
  rw [(hasFDerivAt_stokesNemytskiiFunctional hb hμ hF hlin (u₁, u₂)).fderiv,
    ContinuousLinearMap.comp_apply]
  exact nemytskiiFDerivCLM_apply _ _ _ _ _ _

/-- **`C¹` Fréchet regularity** of `stokesNemytskiiFunctional hb hμ F` on
`StokesEnergySpace hb hμ × StokesEnergySpace hb hμ` under `C¹` regularity and linear partial
gradient growth of `F`. -/
theorem contDiff_one_stokesNemytskiiFunctional
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin N),
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖)) :
    ContDiff ℝ 1 (stokesNemytskiiFunctional hb hμ F) := by
  have : IsFiniteMeasure (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict_of_isBounded hb
  exact (contDiff_one_nemytskiiFunctional hF hlin).comp
    ((stokesEnergyValueCLM hb hμ).prodMap (stokesEnergyValueCLM hb hμ)).contDiff

/-- **First Riesz partial gradient representation**: on `StokesEnergySpace hb hμ`, the first
partial gradient `partialGradU` of `stokesNemytskiiFunctional hb hμ F` coincides with the lifted
`L²(Ω'; ℝ^N)` superposition operator `stokesEnergyL2Lift hb hμ ∘ nemytskiiGrad₁`. -/
theorem partialGradU_stokesNemytskiiFunctional_eq
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin N),
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (u₁ u₂ : StokesEnergySpace hb hμ) :
    partialGradU (stokesNemytskiiFunctional hb hμ F) u₁ u₂ =
      stokesEnergyL2Lift hb hμ
        (nemytskiiGrad₁ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
          (stokesEnergyValueCLM hb hμ u₁) (stokesEnergyValueCLM hb hμ u₂)) := by
  apply ext_inner_right ℝ; intro h
  rw [inner_partialGradU, fderiv_stokesNemytskiiFunctional_apply hb hμ hF hlin,
    map_zero, inner_zero_right, add_zero, inner_stokesEnergyL2Lift_left]

/-- **Second Riesz partial gradient representation**: on `StokesEnergySpace hb hμ`, the second
partial gradient `partialGradV` of `stokesNemytskiiFunctional hb hμ F` coincides with the lifted
`L²(Ω'; ℝ^N)` superposition operator `stokesEnergyL2Lift hb hμ ∘ nemytskiiGrad₂`. -/
theorem partialGradV_stokesNemytskiiFunctional_eq
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin N),
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (u₁ u₂ : StokesEnergySpace hb hμ) :
    partialGradV (stokesNemytskiiFunctional hb hμ F) u₁ u₂ =
      stokesEnergyL2Lift hb hμ
        (nemytskiiGrad₂ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
          (stokesEnergyValueCLM hb hμ u₁) (stokesEnergyValueCLM hb hμ u₂)) := by
  apply ext_inner_right ℝ; intro h
  rw [inner_partialGradV, fderiv_stokesNemytskiiFunctional_apply hb hμ hF hlin,
    map_zero, inner_zero_right, zero_add, inner_stokesEnergyL2Lift_left]

/-- **Automatic linear gradient growth** for `F : ℝ^N × ℝ^N → ℝ`: any `C¹` potential satisfying a
two-sided asymmetric quadratic bound (in either variable ordering) together with componentwise
matrix monotonicity controlled by an entrywise nonnegative `2 × 2` matrix `M_bar` automatically
satisfies linear growth of both `potentialGrad₁ F` and `potentialGrad₂ F`. -/
theorem exists_linear_grad_bound_of_two_sided_and_monotone
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 1 F)
    {τ₁ τ₂ C : ℝ} (hC : 0 ≤ C)
    (hquad_two :
      (∀ x y : EuclideanSpace ℝ (Fin N),
        -τ₁ * ‖y‖ ^ 2 - C ≤ F (x, y) ∧ F (x, y) ≤ τ₂ * ‖x‖ ^ 2 + C) ∨
      (∀ x y : EuclideanSpace ℝ (Fin N),
        -τ₁ * ‖x‖ ^ 2 - C ≤ F (x, y) ∧ F (x, y) ≤ τ₂ * ‖y‖ ^ 2 + C))
    {M_bar : Matrix (Fin 2) (Fin 2) ℝ} (hM_bar : M_bar.IsEntrywiseNonneg)
    (hmono : ∀ x y x' y' : EuclideanSpace ℝ (Fin N),
      ⟪potentialGrad₁ F x y - potentialGrad₁ F x' y', x - x'⟫_ℝ ≤
        M_bar 0 0 * ‖x - x'‖ ^ 2 + M_bar 0 1 * ‖x - x'‖ * ‖y - y'‖ ∧
      ⟪potentialGrad₂ F x y - potentialGrad₂ F x' y', y - y'⟫_ℝ ≥
        -(M_bar 1 1 * ‖y - y'‖ ^ 2 + M_bar 1 0 * ‖x - x'‖ * ‖y - y'‖)) :
    ∃ L ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin N),
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) := by
  have hK : 0 ≤ max (max τ₁ τ₂) C := hC.trans (le_max_right _ C)
  have hmono₁ : ∀ x x' y : EuclideanSpace ℝ (Fin N),
      ⟪potentialGrad₁ F x y - potentialGrad₁ F x' y, x - x'⟫_ℝ ≤ M_bar 0 0 * ‖x - x'‖ ^ 2 := by
    intro x x' y
    simpa only [sub_self, norm_zero, mul_zero, add_zero] using (hmono x y x' y).1
  have hmono₂ : ∀ x y y' : EuclideanSpace ℝ (Fin N),
      -(M_bar 1 1 * ‖y - y'‖ ^ 2) ≤ ⟪potentialGrad₂ F x y - potentialGrad₂ F x y', y - y'⟫_ℝ := by
    intro x y y'
    simpa only [sub_self, norm_zero, mul_zero, zero_mul, add_zero] using (hmono x y x y').2
  obtain ⟨L, hL_pos, hL⟩ := exists_linear_bound_potentialGrad_of_quad_and_monotone hF hK
    (hM_bar 0 0) (hM_bar 1 1) (abs_le_quad_of_two_sided_bound hC hquad_two) hmono₁ hmono₂
  exact ⟨L, hL_pos.le, hL⟩

end RegularityAndGradients

/-! ### 3. Solenoidal Fixed-Point System and Weak Coupled Stokes PDE Equivalence -/

section FixedPointAndWeakPDE

variable {N : ℕ} {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}

/-- Critical points of `stokesCoupledEnergyFunctional hb hμ F` coincide with partial critical
points of `(stokesCoupledPartialEnergy1 hb hμ F, stokesCoupledPartialEnergy2 hb hμ F)`. -/
theorem fderiv_stokesCoupledEnergyFunctional_eq_zero_iff_isPartialCriticalPoint
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin N),
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (u₁ u₂ : StokesEnergySpace hb hμ) :
    fderiv ℝ (stokesCoupledEnergyFunctional hb hμ F) (u₁, u₂) = 0 ↔
      IsPartialCriticalPoint (stokesNemytskiiFunctional hb hμ F) u₁ u₂ := by
  rw [stokesCoupledEnergyFunctional_def]
  exact fderiv_energyFunctional_eq_zero_iff_isPartialCriticalPoint
    (hasFDerivAt_stokesNemytskiiFunctional hb hμ hF hlin (u₁, u₂)).differentiableAt

/-- **Equivalence between partial critical points and the solenoidal Riesz fixed-point system**:
under `C¹` regularity and linear partial gradient growth, `(u₁, u₂)` is a partial critical point of
`stokesNemytskiiFunctional hb hμ F` if and only if `(u₁.val, u₂.val) ∈ V(Ω') × V(Ω')` solves
`u₁ = S(F_{u₁}(u₁, u₂)|_{V(Ω')})` and `-u₂ = S(F_{u₂}(u₁, u₂)|_{V(Ω')})`. -/
theorem isPartialCriticalPoint_stokesNemytskiiFunctional_iff_stokesSolutionOp
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin N),
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (u₁ u₂ : StokesEnergySpace hb hμ) :
    IsPartialCriticalPoint (stokesNemytskiiFunctional hb hμ F) u₁ u₂ ↔
      u₁.val = stokesSolutionOp hb hμ
        ((l2VecToSobolevDual Ω'
          (nemytskiiGrad₁ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
            (stokesEnergyValueCLM hb hμ u₁) (stokesEnergyValueCLM hb hμ u₂))).comp
          (TauCeti.PDE.solenoidalH10Submodule Ω').subtypeL) ∧
      -u₂.val = stokesSolutionOp hb hμ
        ((l2VecToSobolevDual Ω'
          (nemytskiiGrad₂ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
            (stokesEnergyValueCLM hb hμ u₁) (stokesEnergyValueCLM hb hμ u₂))).comp
          (TauCeti.PDE.solenoidalH10Submodule Ω').subtypeL) := by
  refine (isPartialCriticalPoint_iff_eq_partialGrad
    (H := StokesEnergySpace hb hμ) (N := stokesNemytskiiFunctional hb hμ F)
    (u := u₁) (v := u₂)).trans ?_
  refine and_congr ?_ ?_
  · exact (congrArg (u₁ = ·)
      (partialGradU_stokesNemytskiiFunctional_eq hb hμ hF hlin u₁ u₂)).to_iff.trans
      (StokesEnergySpace.ext_iff.trans
        (congrArg (u₁.val = ·) (val_stokesEnergyL2Lift hb hμ _)).to_iff)
  · exact (congrArg (-u₂ = ·)
      (partialGradV_stokesNemytskiiFunctional_eq hb hμ hF hlin u₁ u₂)).to_iff.trans
      (StokesEnergySpace.ext_iff.trans
        ((congrArg (· = _) (StokesEnergySpace.val_neg u₂)).to_iff.trans
          (congrArg (-u₂.val = ·) (val_stokesEnergyL2Lift hb hμ _)).to_iff))

/-- **Weak coupled Stokes-type PDE solution predicate** on `V(Ω') × L²(Ω') × V(Ω') × L²(Ω')` for
`-Δ u₁ + μ u₁ + ∇ p₁ = F_{u₁}(u₁, u₂)` and `-Δ u₂ + μ u₂ + ∇ p₂ = -F_{u₂}(u₁, u₂)` in `Ω'` with
`\mathrm{div} u_i = 0` in `Ω'` and `u_i = 0` on `∂Ω'`, tested against all `w ∈ H¹₀(Ω')^N`. -/
@[expose] def IsWeakCoupledStokesSolution (Ω' : Opens (EuclideanSpace ℝ (Fin N))) (μ : ℝ)
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u₁ : TauCeti.PDE.solenoidalH10Submodule Ω')
    (p₁ : Lp ℝ 2 (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))))
    (u₂ : TauCeti.PDE.solenoidalH10Submodule Ω')
    (p₂ : Lp ℝ 2 (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))) : Prop :=
  ∀ w : TauCeti.PDE.SobolevH10Vec Ω',
    TauCeti.PDE.velocityGradForm Ω' u₁.1 w + μ * TauCeti.PDE.velocityL2Form Ω' u₁.1 w -
      ⟪p₁, TauCeti.PDE.sobolevDivH10L w⟫_ℝ =
      l2VecToSobolevDual Ω'
        (nemytskiiGrad₁ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
          (piLp2LpEquivLpEuclidean
            (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
            (TauCeti.PDE.sobolevH10VecValueL u₁.1))
          (piLp2LpEquivLpEuclidean
            (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
            (TauCeti.PDE.sobolevH10VecValueL u₂.1))) w ∧
    TauCeti.PDE.velocityGradForm Ω' u₂.1 w + μ * TauCeti.PDE.velocityL2Form Ω' u₂.1 w -
      ⟪p₂, TauCeti.PDE.sobolevDivH10L w⟫_ℝ =
      -l2VecToSobolevDual Ω'
        (nemytskiiGrad₂ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
          (piLp2LpEquivLpEuclidean
            (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
            (TauCeti.PDE.sobolevH10VecValueL u₁.1))
          (piLp2LpEquivLpEuclidean
            (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
            (TauCeti.PDE.sobolevH10VecValueL u₂.1))) w

/-- Definitional unfolding of `IsWeakCoupledStokesSolution`. -/
theorem isWeakCoupledStokesSolution_def (Ω' : Opens (EuclideanSpace ℝ (Fin N))) (μ : ℝ)
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u₁ : TauCeti.PDE.solenoidalH10Submodule Ω')
    (p₁ : Lp ℝ 2 (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))))
    (u₂ : TauCeti.PDE.solenoidalH10Submodule Ω')
    (p₂ : Lp ℝ 2 (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))) :
    IsWeakCoupledStokesSolution Ω' μ F u₁ p₁ u₂ p₂ =
      ∀ w : TauCeti.PDE.SobolevH10Vec Ω',
        TauCeti.PDE.velocityGradForm Ω' u₁.1 w + μ * TauCeti.PDE.velocityL2Form Ω' u₁.1 w -
          ⟪p₁, TauCeti.PDE.sobolevDivH10L w⟫_ℝ =
          l2VecToSobolevDual Ω'
            (nemytskiiGrad₁ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
              (piLp2LpEquivLpEuclidean
                (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
                (TauCeti.PDE.sobolevH10VecValueL u₁.1))
              (piLp2LpEquivLpEuclidean
                (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
                (TauCeti.PDE.sobolevH10VecValueL u₂.1))) w ∧
        TauCeti.PDE.velocityGradForm Ω' u₂.1 w + μ * TauCeti.PDE.velocityL2Form Ω' u₂.1 w -
          ⟪p₂, TauCeti.PDE.sobolevDivH10L w⟫_ℝ =
          -l2VecToSobolevDual Ω'
            (nemytskiiGrad₂ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
              (piLp2LpEquivLpEuclidean
                (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
                (TauCeti.PDE.sobolevH10VecValueL u₁.1))
              (piLp2LpEquivLpEuclidean
                (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
                (TauCeti.PDE.sobolevH10VecValueL u₂.1))) w := by
  rfl

/-- Logical equivalence unfolding `IsWeakCoupledStokesSolution`. -/
@[simp, grind =]
theorem isWeakCoupledStokesSolution_iff {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {u₁ : TauCeti.PDE.solenoidalH10Submodule Ω'}
    {p₁ : Lp ℝ 2 (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))}
    {u₂ : TauCeti.PDE.solenoidalH10Submodule Ω'}
    {p₂ : Lp ℝ 2 (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))} :
    IsWeakCoupledStokesSolution Ω' μ F u₁ p₁ u₂ p₂ ↔
      ∀ w : TauCeti.PDE.SobolevH10Vec Ω',
        TauCeti.PDE.velocityGradForm Ω' u₁.1 w + μ * TauCeti.PDE.velocityL2Form Ω' u₁.1 w -
          ⟪p₁, TauCeti.PDE.sobolevDivH10L w⟫_ℝ =
          l2VecToSobolevDual Ω'
            (nemytskiiGrad₁ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
              (piLp2LpEquivLpEuclidean
                (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
                (TauCeti.PDE.sobolevH10VecValueL u₁.1))
              (piLp2LpEquivLpEuclidean
                (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
                (TauCeti.PDE.sobolevH10VecValueL u₂.1))) w ∧
        TauCeti.PDE.velocityGradForm Ω' u₂.1 w + μ * TauCeti.PDE.velocityL2Form Ω' u₂.1 w -
          ⟪p₂, TauCeti.PDE.sobolevDivH10L w⟫_ℝ =
          -l2VecToSobolevDual Ω'
            (nemytskiiGrad₂ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
              (piLp2LpEquivLpEuclidean
                (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
                (TauCeti.PDE.sobolevH10VecValueL u₁.1))
              (piLp2LpEquivLpEuclidean
                (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
                (TauCeti.PDE.sobolevH10VecValueL u₂.1))) w :=
  Iff.rfl

/-- Testing a weak coupled Stokes solution `(u₁.val, p₁, u₂.val, p₂)` against divergence-free
velocity fields eliminates the pressure terms and shows that `(u₁, u₂)` is a partial critical point
of `stokesNemytskiiFunctional hb hμ F`. -/
theorem isPartialCriticalPoint_of_isWeakCoupledStokesSolution
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin N),
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    {u₁ u₂ : StokesEnergySpace hb hμ}
    {p₁ p₂ : Lp ℝ 2 (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))}
    (hsol : IsWeakCoupledStokesSolution Ω' μ F u₁.val p₁ u₂.val p₂) :
    IsPartialCriticalPoint (stokesNemytskiiFunctional hb hμ F) u₁ u₂ := by
  rw [isPartialCriticalPoint_stokesNemytskiiFunctional_iff_stokesSolutionOp hb hμ hF hlin]
  let g₁ := nemytskiiGrad₁ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
    (stokesEnergyValueCLM hb hμ u₁) (stokesEnergyValueCLM hb hμ u₂)
  let g₂ := nemytskiiGrad₂ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
    (stokesEnergyValueCLM hb hμ u₁) (stokesEnergyValueCLM hb hμ u₂)
  let f₁ := (l2VecToSobolevDual Ω' g₁).comp (TauCeti.PDE.solenoidalH10Submodule Ω').subtypeL
  let f₂ := (l2VecToSobolevDual Ω' g₂).comp (TauCeti.PDE.solenoidalH10Submodule Ω').subtypeL
  constructor
  · refine (existsUnique_stokesInner_eq hb hμ f₁).unique (fun w ↦ ?_)
      (stokesInner_stokesSolutionOp hb hμ f₁)
    have hw := (isWeakCoupledStokesSolution_iff.mp hsol w.1).1
    have hdiv0 : TauCeti.PDE.sobolevDivH10L w.1 = 0 :=
      (TauCeti.PDE.mem_solenoidalH10Submodule_iff w.1).mp w.2
    have hp0 : ⟪p₁, TauCeti.PDE.sobolevDivH10L w.1⟫_ℝ = 0 := by
      rw [hdiv0, inner_zero_right]
    have hlhs : stokesInner Ω' μ u₁.val w =
        TauCeti.PDE.velocityGradForm Ω' u₁.val.1 w.1 +
          μ * TauCeti.PDE.velocityL2Form Ω' u₁.val.1 w.1 :=
      congrFun (congrFun (stokesInner_def Ω' μ) u₁.val) w
    have hrhs : f₁ w =
        l2VecToSobolevDual Ω'
          (nemytskiiGrad₁ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
            (piLp2LpEquivLpEuclidean
              (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
              (TauCeti.PDE.sobolevH10VecValueL u₁.val.1))
            (piLp2LpEquivLpEuclidean
              (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
              (TauCeti.PDE.sobolevH10VecValueL u₂.val.1))) w.1 := by
      simp only [f₁, g₁, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
        Submodule.coe_subtype, stokesEnergyValueCLM_apply]
    have hw0 : TauCeti.PDE.velocityGradForm Ω' u₁.val.1 w.1 +
        μ * TauCeti.PDE.velocityL2Form Ω' u₁.val.1 w.1 =
        l2VecToSobolevDual Ω'
          (nemytskiiGrad₁ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
            (piLp2LpEquivLpEuclidean
              (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
              (TauCeti.PDE.sobolevH10VecValueL u₁.val.1))
            (piLp2LpEquivLpEuclidean
              (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
              (TauCeti.PDE.sobolevH10VecValueL u₂.val.1))) w.1 :=
      (sub_zero _).symm.trans ((congrArg (_ - ·) hp0).symm.trans hw)
    exact hlhs.trans (hw0.trans hrhs.symm)
  · refine (existsUnique_stokesInner_eq hb hμ f₂).unique (fun w ↦ ?_)
      (stokesInner_stokesSolutionOp hb hμ f₂)
    have hw := (isWeakCoupledStokesSolution_iff.mp hsol w.1).2
    have hdiv0 : TauCeti.PDE.sobolevDivH10L w.1 = 0 :=
      (TauCeti.PDE.mem_solenoidalH10Submodule_iff w.1).mp w.2
    have hp0 : ⟪p₂, TauCeti.PDE.sobolevDivH10L w.1⟫_ℝ = 0 := by
      rw [hdiv0, inner_zero_right]
    have hneg : stokesInner Ω' μ (-u₂.val) w = -stokesInner Ω' μ u₂.val w := by
      rw [← neg_one_smul ℝ u₂.val, stokesInner_smul_left, neg_one_mul]
    have hlhs : stokesInner Ω' μ u₂.val w =
        TauCeti.PDE.velocityGradForm Ω' u₂.val.1 w.1 +
          μ * TauCeti.PDE.velocityL2Form Ω' u₂.val.1 w.1 :=
      congrFun (congrFun (stokesInner_def Ω' μ) u₂.val) w
    have hrhs : f₂ w =
        l2VecToSobolevDual Ω'
          (nemytskiiGrad₂ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
            (piLp2LpEquivLpEuclidean
              (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
              (TauCeti.PDE.sobolevH10VecValueL u₁.val.1))
            (piLp2LpEquivLpEuclidean
              (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
              (TauCeti.PDE.sobolevH10VecValueL u₂.val.1))) w.1 := by
      simp only [f₂, g₂, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
        Submodule.coe_subtype, stokesEnergyValueCLM_apply]
    have hw0 : TauCeti.PDE.velocityGradForm Ω' u₂.val.1 w.1 +
        μ * TauCeti.PDE.velocityL2Form Ω' u₂.val.1 w.1 = -f₂ w :=
      ((sub_zero _).symm.trans ((congrArg (_ - ·) hp0).symm.trans hw)).trans
        (congrArg Neg.neg hrhs.symm)
    exact (congrArg (fun v ↦ stokesInner Ω' μ v w) (StokesEnergySpace.val_neg u₂)).trans
      (hneg.trans ((congrArg Neg.neg hlhs).trans (neg_eq_iff_eq_neg.mpr hw0)))

/-- **Unique zero-mean pressure recovery for partial critical points**: on a connected bounded
Lipschitz domain `Ω' ⊆ ℝ^N` (`0 < N`), every partial critical point `(u₁, u₂)` of
`stokesNemytskiiFunctional hb hμ F` admits a unique pair of zero-mean pressures
`(p₁, p₂) ∈ L²₀(Ω') × L²₀(Ω')` solving `IsWeakCoupledStokesSolution Ω' μ F u₁.val p₁.1 u₂.val p₂.1`.
-/
theorem existsUnique_zeroMeanPressures_of_isPartialCriticalPoint (hN : 0 < N)
    (hΩ' : IsBoundedLipschitzDomain (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsConnected (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    {hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))} (hμ : 0 ≤ μ)
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin N),
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    {u₁ u₂ : StokesEnergySpace hb hμ}
    (hpcp : IsPartialCriticalPoint (stokesNemytskiiFunctional hb hμ F) u₁ u₂) :
    ∃! p : TauCeti.PDE.l2ZeroMeanSubmodule Ω' × TauCeti.PDE.l2ZeroMeanSubmodule Ω',
      IsWeakCoupledStokesSolution Ω' μ F u₁.val p.1.1 u₂.val p.2.1 := by
  obtain ⟨hu₁_eq0, hu₂_eq0⟩ := isPartialCriticalPoint_iff_eq_partialGrad.mp hpcp
  have hu₁_eq := hu₁_eq0.trans (partialGradU_stokesNemytskiiFunctional_eq hb hμ hF hlin u₁ u₂)
  have hu₂_eq := hu₂_eq0.trans (partialGradV_stokesNemytskiiFunctional_eq hb hμ hF hlin u₁ u₂)
  let g₁ := nemytskiiGrad₁ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
    (stokesEnergyValueCLM hb hμ u₁) (stokesEnergyValueCLM hb hμ u₂)
  let g₂ := nemytskiiGrad₂ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
    (stokesEnergyValueCLM hb hμ u₁) (stokesEnergyValueCLM hb hμ u₂)
  have hneg_dual (w : TauCeti.PDE.SobolevH10Vec Ω') :
      l2VecToSobolevDual Ω' (-g₂) w = -l2VecToSobolevDual Ω' g₂ w :=
    congrArg (fun f ↦ f w) (map_neg (l2VecToSobolevDual Ω') g₂)
  have hu₂_neg : u₂ = stokesEnergyL2Lift hb hμ (-g₂) := by
    apply StokesEnergySpace.ext
    have hval1 : -u₂.val = stokesSolutionOp hb hμ
        ((l2VecToSobolevDual Ω' g₂).comp (TauCeti.PDE.solenoidalH10Submodule Ω').subtypeL) :=
      (StokesEnergySpace.val_neg u₂).symm.trans
        ((congrArg StokesEnergySpace.val hu₂_eq).trans (val_stokesEnergyL2Lift hb hμ g₂))
    have hdual_neg :
        ((l2VecToSobolevDual Ω' (-g₂)).comp (TauCeti.PDE.solenoidalH10Submodule Ω').subtypeL) =
          -((l2VecToSobolevDual Ω' g₂).comp (TauCeti.PDE.solenoidalH10Submodule Ω').subtypeL) :=
      ContinuousLinearMap.ext fun w ↦ hneg_dual w.1
    have hval2 : (stokesEnergyL2Lift hb hμ (-g₂)).val = -stokesSolutionOp hb hμ
        ((l2VecToSobolevDual Ω' g₂).comp (TauCeti.PDE.solenoidalH10Submodule Ω').subtypeL) :=
      (val_stokesEnergyL2Lift hb hμ (-g₂)).trans
        ((congrArg (stokesSolutionOp hb hμ) hdual_neg).trans (map_neg (stokesSolutionOp hb hμ) _))
    exact (neg_neg u₂.val).symm.trans ((congrArg Neg.neg hval1).trans hval2.symm)
  obtain ⟨p₁, hp₁, hp₁_uniq⟩ :=
    existsUnique_stokes_pressure_of_stokesEnergyL2Lift hN hΩ' hconn hμ g₁ u₁ hu₁_eq
  obtain ⟨p₂, hp₂, hp₂_uniq⟩ :=
    existsUnique_stokes_pressure_of_stokesEnergyL2Lift hN hΩ' hconn hμ (-g₂) u₂ hu₂_neg
  have hg₁_eq : g₁ = nemytskiiGrad₁ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
      (piLp2LpEquivLpEuclidean (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
        (TauCeti.PDE.sobolevH10VecValueL u₁.val.1))
      (piLp2LpEquivLpEuclidean (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
        (TauCeti.PDE.sobolevH10VecValueL u₂.val.1)) :=
    congrArg₂ (nemytskiiGrad₁ (E := EuclideanSpace ℝ (Fin N))
      (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F)
      (stokesEnergyValueCLM_apply hb hμ u₁) (stokesEnergyValueCLM_apply hb hμ u₂)
  have hg₂_eq : g₂ = nemytskiiGrad₂ (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F
      (piLp2LpEquivLpEuclidean (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
        (TauCeti.PDE.sobolevH10VecValueL u₁.val.1))
      (piLp2LpEquivLpEuclidean (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
        (TauCeti.PDE.sobolevH10VecValueL u₂.val.1)) :=
    congrArg₂ (nemytskiiGrad₂ (E := EuclideanSpace ℝ (Fin N))
      (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) F)
      (stokesEnergyValueCLM_apply hb hμ u₁) (stokesEnergyValueCLM_apply hb hμ u₂)
  refine ⟨(p₁, p₂), isWeakCoupledStokesSolution_iff.mpr fun w ↦
    ⟨(hp₁ w).trans (congrArg (fun g ↦ l2VecToSobolevDual Ω' g w) hg₁_eq),
     ((hp₂ w).trans (hneg_dual w)).trans
       (congrArg (fun g ↦ -l2VecToSobolevDual Ω' g w) hg₂_eq)⟩, fun q hq ↦ ?_⟩
  have hq' := isWeakCoupledStokesSolution_iff.mp hq
  refine Prod.ext
    (hp₁_uniq q.1 fun w ↦
      ((hq' w).1).trans (congrArg (fun g ↦ l2VecToSobolevDual Ω' g w) hg₁_eq.symm))
    (hp₂_uniq q.2 fun w ↦
      (((hq' w).2).trans (congrArg (fun g ↦ -l2VecToSobolevDual Ω' g w) hg₂_eq.symm)).trans
        (hneg_dual w).symm)

/-- **Full variational-PDE equivalence**: on a connected bounded Lipschitz domain `Ω' ⊆ ℝ^N`
(`0 < N`), `(u₁, u₂)` is a partial critical point of `stokesNemytskiiFunctional hb hμ F` if and
only if there exist zero-mean pressures `(p₁, p₂) ∈ L²₀(Ω') × L²₀(Ω')` such that
`IsWeakCoupledStokesSolution Ω' μ F u₁.val p₁.1 u₂.val p₂.1` holds. -/
theorem exists_zeroMeanPressures_isWeakCoupledStokesSolution_iff_isPartialCriticalPoint
    (hN : 0 < N)
    (hΩ' : IsBoundedLipschitzDomain (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsConnected (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    {hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))} (hμ : 0 ≤ μ)
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin N),
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (u₁ u₂ : StokesEnergySpace hb hμ) :
    (∃ p₁ p₂ : TauCeti.PDE.l2ZeroMeanSubmodule Ω',
      IsWeakCoupledStokesSolution Ω' μ F u₁.val p₁.1 u₂.val p₂.1) ↔
      IsPartialCriticalPoint (stokesNemytskiiFunctional hb hμ F) u₁ u₂ := by
  refine ⟨fun ⟨p₁, p₂, hsol⟩ ↦
    isPartialCriticalPoint_of_isWeakCoupledStokesSolution hb hμ hF hlin hsol, fun hpcp ↦ ?_⟩
  obtain ⟨p, hp, -⟩ :=
    existsUnique_zeroMeanPressures_of_isPartialCriticalPoint hN hΩ' hconn hμ hF hlin hpcp
  exact ⟨p.1, p.2, hp⟩

end FixedPointAndWeakPDE

/-! ### 4. Main Coupled Stokes Existence, Nash Equilibrium, and Pressure Recovery -/

section MainTheorems

variable {N : ℕ}

/-- Private monotonicity transfer from `(H2)` on `ℝ^N` to `(h2)` on `StokesEnergySpace hb hμ` with
scaled matrix `((1 / (dirichletFirstEigenvalue Ω' + μ)) • M_bar)`. -/
private lemma stokes_partialGrad_monotone (hN : 0 < N)
    {Ω' : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ'_ne : (Ω' : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    {μ : ℝ} (hμ : 0 ≤ μ)
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin N),
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    {M_bar : Matrix (Fin 2) (Fin 2) ℝ} (hM_bar : M_bar.IsEntrywiseNonneg)
    (hH2 : ∀ x y x' y' : EuclideanSpace ℝ (Fin N),
      ⟪potentialGrad₁ F x y - potentialGrad₁ F x' y', x - x'⟫_ℝ ≤
        M_bar 0 0 * ‖x - x'‖ ^ 2 + M_bar 0 1 * ‖x - x'‖ * ‖y - y'‖ ∧
      ⟪potentialGrad₂ F x y - potentialGrad₂ F x' y', y - y'⟫_ℝ ≥
        -(M_bar 1 1 * ‖y - y'‖ ^ 2 + M_bar 1 0 * ‖x - x'‖ * ‖y - y'‖))
    (u₁ u₂ u₁' u₂' : StokesEnergySpace hb hμ) :
    let M := (1 / (dirichletFirstEigenvalue Ω' + μ)) • M_bar
    ⟪partialGradU (stokesNemytskiiFunctional hb hμ F) u₁ u₂ -
        partialGradU (stokesNemytskiiFunctional hb hμ F) u₁' u₂', u₁ - u₁'⟫_ℝ ≤
      M 0 0 * ‖u₁ - u₁'‖ ^ 2 + M 0 1 * ‖u₁ - u₁'‖ * ‖u₂ - u₂'‖ ∧
    ⟪partialGradV (stokesNemytskiiFunctional hb hμ F) u₁ u₂ -
        partialGradV (stokesNemytskiiFunctional hb hμ F) u₁' u₂', u₂ - u₂'⟫_ℝ ≥
      -(M 1 1 * ‖u₂ - u₂'‖ ^ 2 + M 1 0 * ‖u₁ - u₁'‖ * ‖u₂ - u₂'‖) := by
  intro M
  have : IsFiniteMeasure (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict_of_isBounded hb
  have hden_pos : 0 < dirichletFirstEigenvalue Ω' + μ :=
    add_pos_of_pos_of_nonneg (dirichletFirstEigenvalue_pos hN hΩ'_ne hb) hμ
  let U₁ := stokesEnergyValueCLM hb hμ u₁; let U₂ := stokesEnergyValueCLM hb hμ u₂
  let U₁' := stokesEnergyValueCLM hb hμ u₁'; let U₂' := stokesEnergyValueCLM hb hμ u₂'
  have hsub (a b : StokesEnergySpace hb hμ) :
      stokesEnergyValueCLM hb hμ a - stokesEnergyValueCLM hb hμ b =
        stokesEnergyValueCLM hb hμ (a - b) := (map_sub _ a b).symm
  have hdu₁_sq : ‖U₁ - U₁'‖ ^ 2 ≤ (1 / (dirichletFirstEigenvalue Ω' + μ)) * ‖u₁ - u₁'‖ ^ 2 :=
    hsub u₁ u₁' ▸ norm_stokesEnergyValueCLM_sq_le hN hΩ'_ne hb hμ (u₁ - u₁')
  have hdu₂_sq : ‖U₂ - U₂'‖ ^ 2 ≤ (1 / (dirichletFirstEigenvalue Ω' + μ)) * ‖u₂ - u₂'‖ ^ 2 :=
    hsub u₂ u₂' ▸ norm_stokesEnergyValueCLM_sq_le hN hΩ'_ne hb hμ (u₂ - u₂')
  have hdu₁ : ‖U₁ - U₁'‖ ≤ (1 / Real.sqrt (dirichletFirstEigenvalue Ω' + μ)) * ‖u₁ - u₁'‖ :=
    hsub u₁ u₁' ▸ norm_stokesEnergyValueCLM_le hN hΩ'_ne hb hμ (u₁ - u₁')
  have hdu₂ : ‖U₂ - U₂'‖ ≤ (1 / Real.sqrt (dirichletFirstEigenvalue Ω' + μ)) * ‖u₂ - u₂'‖ :=
    hsub u₂ u₂' ▸ norm_stokesEnergyValueCLM_le hN hΩ'_ne hb hμ (u₂ - u₂')
  have hprod : ‖U₁ - U₁'‖ * ‖U₂ - U₂'‖ ≤
      (1 / (dirichletFirstEigenvalue Ω' + μ)) * (‖u₁ - u₁'‖ * ‖u₂ - u₂'‖) := by
    calc ‖U₁ - U₁'‖ * ‖U₂ - U₂'‖
        ≤ ((1 / Real.sqrt (dirichletFirstEigenvalue Ω' + μ)) * ‖u₁ - u₁'‖) *
            ((1 / Real.sqrt (dirichletFirstEigenvalue Ω' + μ)) * ‖u₂ - u₂'‖) :=
          mul_le_mul hdu₁ hdu₂ (norm_nonneg _) (by positivity)
      _ = (1 / Real.sqrt (dirichletFirstEigenvalue Ω' + μ)) ^ 2 * (‖u₁ - u₁'‖ * ‖u₂ - u₂'‖) := by
          ring
      _ = (1 / (dirichletFirstEigenvalue Ω' + μ)) * (‖u₁ - u₁'‖ * ‖u₂ - u₂'‖) := by
          rw [div_pow, one_pow, Real.sq_sqrt hden_pos.le]
  constructor
  · rw [partialGradU_stokesNemytskiiFunctional_eq hb hμ hF hlin,
      partialGradU_stokesNemytskiiFunctional_eq hb hμ hF hlin,
      ← map_sub (stokesEnergyL2Lift hb hμ), inner_stokesEnergyL2Lift_left,
      map_sub (stokesEnergyValueCLM hb hμ)]
    have hl2 := inner_nemytskiiGrad₁_sub_le hF hlin (hM_bar 0 1)
      (fun x y x' y' ↦ (hH2 x y x' y').1) U₁ U₂ U₁' U₂'
    have h1 := mul_le_mul_of_nonneg_left hdu₁_sq (hM_bar 0 0)
    have h2 := mul_le_mul_of_nonneg_left hprod (hM_bar 0 1)
    simp only [M, Matrix.smul_apply, smul_eq_mul]; linarith
  · rw [partialGradV_stokesNemytskiiFunctional_eq hb hμ hF hlin,
      partialGradV_stokesNemytskiiFunctional_eq hb hμ hF hlin,
      ← map_sub (stokesEnergyL2Lift hb hμ), inner_stokesEnergyL2Lift_left,
      map_sub (stokesEnergyValueCLM hb hμ)]
    have hl2 := inner_nemytskiiGrad₂_sub_ge hF hlin (hM_bar 1 0)
      (fun x y x' y' ↦ (hH2 x y x' y').2) U₁ U₂ U₁' U₂'
    have h1 := mul_le_mul_of_nonneg_left hdu₂_sq (hM_bar 1 1)
    have h2 := mul_le_mul_of_nonneg_left hprod (hM_bar 1 0)
    simp only [M, Matrix.smul_apply, smul_eq_mul]; linarith

private lemma stokesNemytskiiFunctional_le_quad
    {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin N),
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    {α β C : ℝ}
    (hpt : ∀ x y : EuclideanSpace ℝ (Fin N), F (x, y) ≤ α * ‖x‖ ^ 2 + β * ‖y‖ ^ 2 + C)
    (u v : StokesEnergySpace hb hμ) :
    stokesNemytskiiFunctional hb hμ F (u, v) ≤
      α * ‖stokesEnergyValueCLM hb hμ u‖ ^ 2 + β * ‖stokesEnergyValueCLM hb hμ v‖ ^ 2 +
        ((volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))).real Set.univ) * C := by
  let μΩ' := volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))
  have : IsFiniteMeasure μΩ' := isFiniteMeasure_restrict_of_isBounded hb
  let U := stokesEnergyValueCLM hb hμ u; let V := stokesEnergyValueCLM hb hμ v
  have hintU : Integrable (fun z ↦ ‖U z‖ ^ 2) μΩ' := (Lp.memLp U).norm.integrable_sq
  have hintV : Integrable (fun z ↦ ‖V z‖ ^ 2) μΩ' := (Lp.memLp V).norm.integrable_sq
  have hintUV : Integrable (fun z ↦ α * ‖U z‖ ^ 2 + β * ‖V z‖ ^ 2) μΩ' :=
    (hintU.const_mul α).add (hintV.const_mul β)
  have hint_le := integral_mono (integrable_comp_lp2 hF hlin U V)
    (hintUV.add (integrable_const C)) fun z ↦ hpt (U z) (V z)
  simp only [Pi.add_apply] at hint_le
  rw [integral_add hintUV (integrable_const C),
    integral_add (hintU.const_mul α) (hintV.const_mul β), integral_const_mul,
    integral_const_mul, Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq,
    integral_const, smul_eq_mul, ← nemytskiiFunctional_apply,
    ← stokesNemytskiiFunctional_apply] at hint_le
  exact hint_le

private lemma quad_le_stokesNemytskiiFunctional
    {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin N),
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    {α β C : ℝ}
    (hpt : ∀ x y : EuclideanSpace ℝ (Fin N), -α * ‖x‖ ^ 2 - β * ‖y‖ ^ 2 - C ≤ F (x, y))
    (u v : StokesEnergySpace hb hμ) :
    -α * ‖stokesEnergyValueCLM hb hμ u‖ ^ 2 - β * ‖stokesEnergyValueCLM hb hμ v‖ ^ 2 -
        ((volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))).real Set.univ) * C ≤
      stokesNemytskiiFunctional hb hμ F (u, v) := by
  let μΩ' := volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))
  have : IsFiniteMeasure μΩ' := isFiniteMeasure_restrict_of_isBounded hb
  let U := stokesEnergyValueCLM hb hμ u; let V := stokesEnergyValueCLM hb hμ v
  have hintU : Integrable (fun z ↦ ‖U z‖ ^ 2) μΩ' := (Lp.memLp U).norm.integrable_sq
  have hintV : Integrable (fun z ↦ ‖V z‖ ^ 2) μΩ' := (Lp.memLp V).norm.integrable_sq
  have hintUV : Integrable (fun z ↦ -α * ‖U z‖ ^ 2 - β * ‖V z‖ ^ 2) μΩ' :=
    (hintU.const_mul (-α)).sub (hintV.const_mul β)
  have hint_ge := integral_mono
    (hintUV.sub (integrable_const C)) (integrable_comp_lp2 hF hlin U V) fun z ↦ hpt (U z) (V z)
  simp only [Pi.sub_apply] at hint_ge
  rw [integral_sub hintUV (integrable_const C),
    integral_sub (hintU.const_mul (-α)) (hintV.const_mul β), integral_const_mul,
    integral_const_mul, Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq,
    integral_const, smul_eq_mul, ← nemytskiiFunctional_apply,
    ← stokesNemytskiiFunctional_apply] at hint_ge
  exact hint_ge

/-- **Existence of a coupled Stokes partial critical point and Nash equilibrium** on any nonempty
bounded open domain `Ω' ⊆ ℝ^N` (`0 < N`) with shift `0 ≤ μ`: if `F : ℝ^N × ℝ^N → ℝ` is `C¹` and
satisfies
* `(H1)` `-τ₁ ‖y‖² - C ≤ F(x, y) ≤ τ₂ ‖x‖² + C` with `0 ≤ τ₁, τ₂ ≤ (λ₁ + μ) / 4` and `0 < C`,
* `(H2)` componentwise monotonicity controlled by an entrywise nonnegative `2 × 2` matrix `M_bar`,
  and
* `(H3)` `IsConvergentToZero ((1 / (dirichletFirstEigenvalue Ω' + μ)) • M_bar)`,
then there exists `(u₁*, u₂*) ∈ StokesEnergySpace hb hμ × StokesEnergySpace hb hμ` which is a
partial critical point, a critical point of `stokesCoupledEnergyFunctional hb hμ F`, a global
minimizer of `u₁ ↦ E₁(u₁, u₂*)`, and a global maximizer of `u₂ ↦ E₂(u₁*, u₂)`. -/
theorem exists_coupled_stokes_criticalPoint_and_nash (hN : 0 < N)
    {Ω' : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ'_ne : (Ω' : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    {μ : ℝ} (hμ : 0 ≤ μ)
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 1 F)
    {τ₁ τ₂ C : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hτ₁_le : τ₁ ≤ (dirichletFirstEigenvalue Ω' + μ) / 4)
    (hτ₂_le : τ₂ ≤ (dirichletFirstEigenvalue Ω' + μ) / 4)
    (hC : 0 < C)
    (hH1 : ∀ x y : EuclideanSpace ℝ (Fin N),
      -τ₁ * ‖y‖ ^ 2 - C ≤ F (x, y) ∧ F (x, y) ≤ τ₂ * ‖x‖ ^ 2 + C)
    {M_bar : Matrix (Fin 2) (Fin 2) ℝ} (hM_bar : M_bar.IsEntrywiseNonneg)
    (hH2 : ∀ x y x' y' : EuclideanSpace ℝ (Fin N),
      ⟪potentialGrad₁ F x y - potentialGrad₁ F x' y', x - x'⟫_ℝ ≤
        M_bar 0 0 * ‖x - x'‖ ^ 2 + M_bar 0 1 * ‖x - x'‖ * ‖y - y'‖ ∧
      ⟪potentialGrad₂ F x y - potentialGrad₂ F x' y', y - y'⟫_ℝ ≥
        -(M_bar 1 1 * ‖y - y'‖ ^ 2 + M_bar 1 0 * ‖x - x'‖ * ‖y - y'‖))
    (hH3 : IsConvergentToZero ((1 / (dirichletFirstEigenvalue Ω' + μ)) • M_bar)) :
    ∃ u : StokesEnergySpace hb hμ × StokesEnergySpace hb hμ,
      IsPartialCriticalPoint (stokesNemytskiiFunctional hb hμ F) u.1 u.2 ∧
      fderiv ℝ (stokesCoupledEnergyFunctional hb hμ F) u = 0 ∧
      stokesCoupledPartialEnergy1 hb hμ F u.1 u.2 =
        (⨅ w : StokesEnergySpace hb hμ, stokesCoupledPartialEnergy1 hb hμ F w u.2) ∧
      IsMinOn (fun w : StokesEnergySpace hb hμ ↦ stokesCoupledPartialEnergy1 hb hμ F w u.2)
        Set.univ u.1 ∧
      stokesCoupledPartialEnergy2 hb hμ F u.1 u.2 =
        (⨆ w : StokesEnergySpace hb hμ, stokesCoupledPartialEnergy2 hb hμ F u.1 w) ∧
      IsMaxOn (fun w : StokesEnergySpace hb hμ ↦ stokesCoupledPartialEnergy2 hb hμ F u.1 w)
        Set.univ u.2 := by
  let μΩ' := volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))
  have hden_pos : 0 < dirichletFirstEigenvalue Ω' + μ :=
    add_pos_of_pos_of_nonneg (dirichletFirstEigenvalue_pos hN hΩ'_ne hb) hμ
  have hlin := exists_linear_grad_bound_of_two_sided_and_monotone hF hC.le (Or.inl hH1) hM_bar hH2
  have hN_contDiff := contDiff_one_stokesNemytskiiFunctional hb hμ hF hlin
  set θ : ℝ := 1 / (dirichletFirstEigenvalue Ω' + μ)
  have hθ_pos : 0 < θ := one_div_pos.mpr hden_pos
  have hα_over : τ₂ * θ < 1 / 2 := by
    have hle : τ₂ * θ ≤ 1 / 4 := by dsimp only [θ]; rw [mul_one_div, div_le_iff₀ hden_pos]; linarith
    linarith
  have hα_under : τ₁ * θ < 1 / 2 := by
    have hle : τ₁ * θ ≤ 1 / 4 := by dsimp only [θ]; rw [mul_one_div, div_le_iff₀ hden_pos]; linarith
    linarith
  let C₁ : ℝ := (μΩ'.real Set.univ) * C
  have hcoerc : ∃ α_over < (1 / 2 : ℝ), ∃ α_under < (1 / 2 : ℝ),
      (∀ v : StokesEnergySpace hb hμ, ∃ C_v : ℝ, ∀ u : StokesEnergySpace hb hμ,
        stokesNemytskiiFunctional hb hμ F (u, v) ≤ α_over * ‖u‖ ^ 2 + C_v) ∧
      (∀ u : StokesEnergySpace hb hμ, ∃ C_u : ℝ, ∀ v : StokesEnergySpace hb hμ,
        -α_under * ‖v‖ ^ 2 - C_u ≤ stokesNemytskiiFunctional hb hμ F (u, v)) := by
    refine ⟨τ₂ * θ, hα_over, τ₁ * θ, hα_under, fun v ↦ ⟨C₁, fun u ↦ ?_⟩,
      fun u ↦ ⟨C₁, fun v ↦ ?_⟩⟩
    · have hle := stokesNemytskiiFunctional_le_quad hb hμ hF hlin (α := τ₂) (β := 0) (C := C)
        (fun x y ↦ by simpa using (hH1 x y).2) u v
      have hp := mul_le_mul_of_nonneg_left (norm_stokesEnergyValueCLM_sq_le hN hΩ'_ne hb hμ u) hτ₂
      dsimp only [C₁, μΩ', θ] at hle hp ⊢; linarith
    · have hge := quad_le_stokesNemytskiiFunctional hb hμ hF hlin (α := 0) (β := τ₁) (C := C)
        (fun x y ↦ by simpa using (hH1 x y).1) u v
      have hp := mul_le_mul_of_nonneg_left (norm_stokesEnergyValueCLM_sq_le hN hΩ'_ne hb hμ v) hτ₁
      dsimp only [C₁, μΩ', θ] at hge hp ⊢; linarith
  have hM_nn : (θ • M_bar).IsEntrywiseNonneg := fun i j ↦ mul_nonneg hθ_pos.le (hM_bar i j)
  have h2 := stokes_partialGrad_monotone hN hΩ'_ne hb hμ hF hlin hM_bar hH2
  simpa only [stokesCoupledEnergyFunctional_def, stokesCoupledPartialEnergy1_def,
    stokesCoupledPartialEnergy2_def] using
    exists_isPartialCriticalPoint_of_partial_coercive hN_contDiff hcoerc hM_nn h2 hH3

/-- **Main coupled Stokes existence, Nash equilibrium, and De Rham pressure recovery theorem**:
on a connected bounded Lipschitz domain `Ω' ⊆ ℝ^N` (`0 < N`) with `0 ≤ μ`, if `F : ℝ^N × ℝ^N → ℝ`
is `C¹` and satisfies `(H1)` (`-τ₁ ‖y‖² - C ≤ F(x, y) ≤ τ₂ ‖x‖² + C` with
`0 ≤ τ₁, τ₂ ≤ (λ₁ + μ) / 4`, `0 < C`), `(H2)` (monotonicity with entrywise nonnegative `M_bar`),
and `(H3)` (`IsConvergentToZero ((1 / (λ₁ + μ)) • M_bar)`), then there exist a velocity pair
`(u₁*, u₂*)` in `StokesEnergySpace` — simultaneously a partial critical point, a critical point of
`stokesCoupledEnergyFunctional`, and a Nash saddle point — and a unique zero-mean pressure pair
`(p₁*, p₂*) ∈ L²₀(Ω') × L²₀(Ω')` solving `IsWeakCoupledStokesSolution Ω' μ F u₁*.val p₁*.1 u₂*.val
p₂*.1`. -/
theorem exists_coupled_stokes_weakSolution_with_pressures (hN : 0 < N)
    {Ω' : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ' : IsBoundedLipschitzDomain (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsConnected (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    {μ : ℝ} (hμ : 0 ≤ μ)
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 1 F)
    {τ₁ τ₂ C : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hτ₁_le : τ₁ ≤ (dirichletFirstEigenvalue Ω' + μ) / 4)
    (hτ₂_le : τ₂ ≤ (dirichletFirstEigenvalue Ω' + μ) / 4)
    (hC : 0 < C)
    (hH1 : ∀ x y : EuclideanSpace ℝ (Fin N),
      -τ₁ * ‖y‖ ^ 2 - C ≤ F (x, y) ∧ F (x, y) ≤ τ₂ * ‖x‖ ^ 2 + C)
    {M_bar : Matrix (Fin 2) (Fin 2) ℝ} (hM_bar : M_bar.IsEntrywiseNonneg)
    (hH2 : ∀ x y x' y' : EuclideanSpace ℝ (Fin N),
      ⟪potentialGrad₁ F x y - potentialGrad₁ F x' y', x - x'⟫_ℝ ≤
        M_bar 0 0 * ‖x - x'‖ ^ 2 + M_bar 0 1 * ‖x - x'‖ * ‖y - y'‖ ∧
      ⟪potentialGrad₂ F x y - potentialGrad₂ F x' y', y - y'⟫_ℝ ≥
        -(M_bar 1 1 * ‖y - y'‖ ^ 2 + M_bar 1 0 * ‖x - x'‖ * ‖y - y'‖))
    (hH3 : IsConvergentToZero ((1 / (dirichletFirstEigenvalue Ω' + μ)) • M_bar)) :
    ∃ u : StokesEnergySpace (isBoundedLipschitzDomain_iff.mp hΩ').1 hμ ×
        StokesEnergySpace (isBoundedLipschitzDomain_iff.mp hΩ').1 hμ,
      IsPartialCriticalPoint
        (stokesNemytskiiFunctional (isBoundedLipschitzDomain_iff.mp hΩ').1 hμ F) u.1 u.2 ∧
      fderiv ℝ (stokesCoupledEnergyFunctional (isBoundedLipschitzDomain_iff.mp hΩ').1 hμ F) u = 0 ∧
      stokesCoupledPartialEnergy1 (isBoundedLipschitzDomain_iff.mp hΩ').1 hμ F u.1 u.2 =
        (⨅ w, stokesCoupledPartialEnergy1 (isBoundedLipschitzDomain_iff.mp hΩ').1 hμ F w u.2) ∧
      IsMinOn (fun w ↦
        stokesCoupledPartialEnergy1 (isBoundedLipschitzDomain_iff.mp hΩ').1 hμ F w u.2)
        Set.univ u.1 ∧
      stokesCoupledPartialEnergy2 (isBoundedLipschitzDomain_iff.mp hΩ').1 hμ F u.1 u.2 =
        (⨆ w, stokesCoupledPartialEnergy2 (isBoundedLipschitzDomain_iff.mp hΩ').1 hμ F u.1 w) ∧
      IsMaxOn (fun w ↦
        stokesCoupledPartialEnergy2 (isBoundedLipschitzDomain_iff.mp hΩ').1 hμ F u.1 w)
        Set.univ u.2 ∧
      ∃! p : TauCeti.PDE.l2ZeroMeanSubmodule Ω' × TauCeti.PDE.l2ZeroMeanSubmodule Ω',
        IsWeakCoupledStokesSolution Ω' μ F u.1.val p.1.1 u.2.val p.2.1 := by
  let hb := (isBoundedLipschitzDomain_iff.mp hΩ').1
  have hlin := exists_linear_grad_bound_of_two_sided_and_monotone hF hC.le (Or.inl hH1) hM_bar hH2
  obtain ⟨u, hpcp, hfderiv, hinf, hmin, hsup, hmax⟩ :=
    exists_coupled_stokes_criticalPoint_and_nash hN hconn.nonempty hb hμ hF
      hτ₁ hτ₂ hτ₁_le hτ₂_le hC hH1 hM_bar hH2 hH3
  exact ⟨u, hpcp, hfderiv, hinf, hmin, hsup, hmax,
    existsUnique_zeroMeanPressures_of_isPartialCriticalPoint hN hΩ' hconn hμ hF hlin hpcp⟩

/-- **Coupled Stokes existence and pressure recovery under the printed `(H1)` variable ordering**:
on a connected bounded Lipschitz domain `Ω' ⊆ ℝ^N` (`0 < N`) with `0 ≤ μ`, if `F : ℝ^N × ℝ^N → ℝ`
is `C¹` and satisfies `-τ₁ ‖x‖² - C ≤ F(x, y) ≤ τ₂ ‖y‖² + C` for arbitrary `τ₁, τ₂ : ℝ` and `0 < C`
(in particular for any `0 ≤ τ₁, τ₂ ≤ (λ₁ + μ) / 4`), together with `(H2)` and `(H3)`, then
`E₁(·, u₂)` and `-E₂(u₁, ·)` are coercive with quadratic growth factor `0 < 1 / 2`, yielding a
coupled Stokes partial critical point, Nash equilibrium, and unique zero-mean pressure pair. -/
theorem exists_coupled_stokes_weakSolution_with_pressures_printedH1 (hN : 0 < N)
    {Ω' : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ' : IsBoundedLipschitzDomain (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsConnected (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    {μ : ℝ} (hμ : 0 ≤ μ)
    {F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 1 F)
    {τ₁ τ₂ C : ℝ} (hC : 0 < C)
    (hH1 : ∀ x y : EuclideanSpace ℝ (Fin N),
      -τ₁ * ‖x‖ ^ 2 - C ≤ F (x, y) ∧ F (x, y) ≤ τ₂ * ‖y‖ ^ 2 + C)
    {M_bar : Matrix (Fin 2) (Fin 2) ℝ} (hM_bar : M_bar.IsEntrywiseNonneg)
    (hH2 : ∀ x y x' y' : EuclideanSpace ℝ (Fin N),
      ⟪potentialGrad₁ F x y - potentialGrad₁ F x' y', x - x'⟫_ℝ ≤
        M_bar 0 0 * ‖x - x'‖ ^ 2 + M_bar 0 1 * ‖x - x'‖ * ‖y - y'‖ ∧
      ⟪potentialGrad₂ F x y - potentialGrad₂ F x' y', y - y'⟫_ℝ ≥
        -(M_bar 1 1 * ‖y - y'‖ ^ 2 + M_bar 1 0 * ‖x - x'‖ * ‖y - y'‖))
    (hH3 : IsConvergentToZero ((1 / (dirichletFirstEigenvalue Ω' + μ)) • M_bar)) :
    ∃ u : StokesEnergySpace (isBoundedLipschitzDomain_iff.mp hΩ').1 hμ ×
        StokesEnergySpace (isBoundedLipschitzDomain_iff.mp hΩ').1 hμ,
      IsPartialCriticalPoint
        (stokesNemytskiiFunctional (isBoundedLipschitzDomain_iff.mp hΩ').1 hμ F) u.1 u.2 ∧
      fderiv ℝ (stokesCoupledEnergyFunctional (isBoundedLipschitzDomain_iff.mp hΩ').1 hμ F) u = 0 ∧
      stokesCoupledPartialEnergy1 (isBoundedLipschitzDomain_iff.mp hΩ').1 hμ F u.1 u.2 =
        (⨅ w, stokesCoupledPartialEnergy1 (isBoundedLipschitzDomain_iff.mp hΩ').1 hμ F w u.2) ∧
      IsMinOn (fun w ↦
        stokesCoupledPartialEnergy1 (isBoundedLipschitzDomain_iff.mp hΩ').1 hμ F w u.2)
        Set.univ u.1 ∧
      stokesCoupledPartialEnergy2 (isBoundedLipschitzDomain_iff.mp hΩ').1 hμ F u.1 u.2 =
        (⨆ w, stokesCoupledPartialEnergy2 (isBoundedLipschitzDomain_iff.mp hΩ').1 hμ F u.1 w) ∧
      IsMaxOn (fun w ↦
        stokesCoupledPartialEnergy2 (isBoundedLipschitzDomain_iff.mp hΩ').1 hμ F u.1 w)
        Set.univ u.2 ∧
      ∃! p : TauCeti.PDE.l2ZeroMeanSubmodule Ω' × TauCeti.PDE.l2ZeroMeanSubmodule Ω',
        IsWeakCoupledStokesSolution Ω' μ F u.1.val p.1.1 u.2.val p.2.1 := by
  let hb := (isBoundedLipschitzDomain_iff.mp hΩ').1
  let μΩ' := volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))
  have hden_pos : 0 < dirichletFirstEigenvalue Ω' + μ :=
    add_pos_of_pos_of_nonneg (dirichletFirstEigenvalue_pos hN hconn.nonempty hb) hμ
  have hlin := exists_linear_grad_bound_of_two_sided_and_monotone hF hC.le (Or.inr hH1) hM_bar hH2
  have hN_contDiff := contDiff_one_stokesNemytskiiFunctional hb hμ hF hlin
  let C₁ : ℝ := (μΩ'.real Set.univ) * C
  have hcoerc : ∃ α_over < (1 / 2 : ℝ), ∃ α_under < (1 / 2 : ℝ),
      (∀ v : StokesEnergySpace hb hμ, ∃ C_v : ℝ, ∀ u : StokesEnergySpace hb hμ,
        stokesNemytskiiFunctional hb hμ F (u, v) ≤ α_over * ‖u‖ ^ 2 + C_v) ∧
      (∀ u : StokesEnergySpace hb hμ, ∃ C_u : ℝ, ∀ v : StokesEnergySpace hb hμ,
        -α_under * ‖v‖ ^ 2 - C_u ≤ stokesNemytskiiFunctional hb hμ F (u, v)) := by
    refine ⟨0, by norm_num, 0, by norm_num,
      fun v ↦ ⟨τ₂ * ‖stokesEnergyValueCLM hb hμ v‖ ^ 2 + C₁, fun u ↦ ?_⟩,
      fun u ↦ ⟨τ₁ * ‖stokesEnergyValueCLM hb hμ u‖ ^ 2 + C₁, fun v ↦ ?_⟩⟩
    · have hle := stokesNemytskiiFunctional_le_quad hb hμ hF hlin (α := 0) (β := τ₂) (C := C)
        (fun x y ↦ by simpa using (hH1 x y).2) u v
      dsimp only [C₁, μΩ'] at hle ⊢; linarith
    · have hge := quad_le_stokesNemytskiiFunctional hb hμ hF hlin (α := τ₁) (β := 0) (C := C)
        (fun x y ↦ by simpa using (hH1 x y).1) u v
      dsimp only [C₁, μΩ'] at hge ⊢; linarith
  have hM_nn : (((1 / (dirichletFirstEigenvalue Ω' + μ)) • M_bar)).IsEntrywiseNonneg :=
    fun i j ↦ mul_nonneg (one_div_nonneg.mpr hden_pos.le) (hM_bar i j)
  have h2 := stokes_partialGrad_monotone hN hconn.nonempty hb hμ hF hlin hM_bar hH2
  obtain ⟨u, hpcp, hfderiv, hinf, hmin, hsup, hmax⟩ :=
    exists_isPartialCriticalPoint_of_partial_coercive hN_contDiff hcoerc hM_nn h2 hH3
  exact ⟨u, hpcp, hfderiv, hinf, hmin, hsup, hmax,
    existsUnique_zeroMeanPressures_of_isPartialCriticalPoint hN hΩ' hconn hμ hF hlin hpcp⟩

end MainTheorems

/-! ### 5. Intended-Domain Non-Vacuity Witness on the Open Unit Ball in `ℝ³` -/

section UnitBall3Witness

private def unitBall3E0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
private lemma norm_unitBall3E0 : ‖unitBall3E0‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
private lemma inner_unitBall3E0_self : ⟪unitBall3E0, unitBall3E0⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitBall3E0, one_pow]
private lemma abs_inner_unitBall3E0_le (x : EuclideanSpace ℝ (Fin 3)) :
    |⟪unitBall3E0, x⟫_ℝ| ≤ ‖x‖ := by
  simpa only [norm_unitBall3E0, one_mul] using abs_real_inner_le_norm unitBall3E0 x
private def unitBall3Potential (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 10 : ℝ) * Real.sin ⟪unitBall3E0, p.1⟫_ℝ + (1 / 10 : ℝ) * Real.sin ⟪unitBall3E0, p.2⟫_ℝ +
    (1 / 20 : ℝ) * Real.cos (⟪unitBall3E0, p.1⟫_ℝ - ⟪unitBall3E0, p.2⟫_ℝ)
private def unitBall3Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(3 / 20 : ℝ), 1 / 20], ![1 / 20, 3 / 20]]

private lemma contDiff_unitBall3Potential : ContDiff ℝ 1 unitBall3Potential := by
  let l₁ : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
    (innerSL ℝ unitBall3E0).comp (ContinuousLinearMap.fst ℝ _ _)
  let l₂ : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
    (innerSL ℝ unitBall3E0).comp (ContinuousLinearMap.snd ℝ _ _)
  exact ((contDiff_const.mul (Real.contDiff_sin.comp l₁.contDiff)).add
    (contDiff_const.mul (Real.contDiff_sin.comp l₂.contDiff))).add
    (contDiff_const.mul (Real.contDiff_cos.comp (l₁.contDiff.sub l₂.contDiff)))

private lemma hasFDerivAt_unitBall3Potential (x y : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt unitBall3Potential
      ((((1 / 10 : ℝ) * Real.cos ⟪unitBall3E0, x⟫_ℝ -
          (1 / 20 : ℝ) * Real.sin (⟪unitBall3E0, x⟫_ℝ - ⟪unitBall3E0, y⟫_ℝ)) •
          ((innerSL ℝ unitBall3E0).comp (ContinuousLinearMap.fst ℝ _ _))) +
        (((1 / 10 : ℝ) * Real.cos ⟪unitBall3E0, y⟫_ℝ +
          (1 / 20 : ℝ) * Real.sin (⟪unitBall3E0, x⟫_ℝ - ⟪unitBall3E0, y⟫_ℝ)) •
          ((innerSL ℝ unitBall3E0).comp (ContinuousLinearMap.snd ℝ _ _)))) (x, y) := by
  let l₁ : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
    (innerSL ℝ unitBall3E0).comp (ContinuousLinearMap.fst ℝ _ _)
  let l₂ : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
    (innerSL ℝ unitBall3E0).comp (ContinuousLinearMap.snd ℝ _ _)
  have hd₁ : HasFDerivAt (fun p ↦ (1 / 10 : ℝ) * Real.sin (l₁ p))
      (((1 / 10 : ℝ) * Real.cos ⟪unitBall3E0, x⟫_ℝ) • l₁) (x, y) :=
    (((Real.hasDerivAt_sin (l₁ (x, y))).comp_hasFDerivAt (x, y) l₁.hasFDerivAt).const_mul
      (1 / 10 : ℝ)).congr_fderiv (by rw [smul_smul]; rfl)
  have hd₂ : HasFDerivAt (fun p ↦ (1 / 10 : ℝ) * Real.sin (l₂ p))
      (((1 / 10 : ℝ) * Real.cos ⟪unitBall3E0, y⟫_ℝ) • l₂) (x, y) :=
    (((Real.hasDerivAt_sin (l₂ (x, y))).comp_hasFDerivAt (x, y) l₂.hasFDerivAt).const_mul
      (1 / 10 : ℝ)).congr_fderiv (by rw [smul_smul]; rfl)
  have hd₃ : HasFDerivAt (fun p ↦ (1 / 20 : ℝ) * Real.cos (l₁ p - l₂ p))
      ((-(1 / 20 : ℝ) * Real.sin (⟪unitBall3E0, x⟫_ℝ - ⟪unitBall3E0, y⟫_ℝ)) • (l₁ - l₂))
      (x, y) := by
    have h := ((Real.hasDerivAt_cos (l₁ (x, y) - l₂ (x, y))).comp_hasFDerivAt (x, y)
      (l₁.hasFDerivAt.sub l₂.hasFDerivAt)).const_mul (1 / 20 : ℝ)
    refine h.congr_fderiv ?_
    rw [smul_smul]
    congr 1
    simp only [l₁, l₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', innerSL_apply_apply]
    ring
  refine ((hd₁.add hd₂).add hd₃).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [l₁, l₂, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul]
  ring

private lemma potentialGrad₁_unitBall3Potential (x y : EuclideanSpace ℝ (Fin 3)) :
    potentialGrad₁ unitBall3Potential x y =
      ((1 / 10 : ℝ) * Real.cos ⟪unitBall3E0, x⟫_ℝ -
        (1 / 20 : ℝ) * Real.sin (⟪unitBall3E0, x⟫_ℝ - ⟪unitBall3E0, y⟫_ℝ)) • unitBall3E0 := by
  apply ext_inner_right ℝ; intro w
  rw [inner_potentialGrad₁, (hasFDerivAt_unitBall3Potential x y).fderiv]; simp [inner_smul_left]

private lemma potentialGrad₂_unitBall3Potential (x y : EuclideanSpace ℝ (Fin 3)) :
    potentialGrad₂ unitBall3Potential x y =
      ((1 / 10 : ℝ) * Real.cos ⟪unitBall3E0, y⟫_ℝ +
        (1 / 20 : ℝ) * Real.sin (⟪unitBall3E0, x⟫_ℝ - ⟪unitBall3E0, y⟫_ℝ)) • unitBall3E0 := by
  apply ext_inner_right ℝ; intro w
  rw [inner_potentialGrad₂, (hasFDerivAt_unitBall3Potential x y).fderiv]; simp [inner_smul_left]

private lemma abs_sin_sub_le (s t : ℝ) : |Real.sin s - Real.sin t| ≤ |s - t| := by
  simpa only [Real.norm_eq_abs, one_mul] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (f := Real.sin) (C := 1)
      (fun x _ ↦ (Real.hasDerivAt_sin x).differentiableAt)
      (fun x _ ↦ by rw [Real.deriv_sin, Real.norm_eq_abs]; exact Real.abs_cos_le_one x)
      (Set.mem_univ t) (Set.mem_univ s)

private lemma abs_cos_sub_le (s t : ℝ) : |Real.cos s - Real.cos t| ≤ |s - t| := by
  simpa only [Real.norm_eq_abs, one_mul] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (f := Real.cos) (C := 1)
      (fun x _ ↦ (Real.hasDerivAt_cos x).differentiableAt)
      (fun x _ ↦ by rw [Real.deriv_cos, Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one x)
      (Set.mem_univ t) (Set.mem_univ s)

private lemma abs_unitBall3Potential_le_one (x y : EuclideanSpace ℝ (Fin 3)) :
    |unitBall3Potential (x, y)| ≤ 1 := by
  dsimp only [unitBall3Potential]
  have hsx := Real.abs_sin_le_one ⟪unitBall3E0, x⟫_ℝ
  have hsy := Real.abs_sin_le_one ⟪unitBall3E0, y⟫_ℝ
  have hxy := Real.abs_cos_le_one (⟪unitBall3E0, x⟫_ℝ - ⟪unitBall3E0, y⟫_ℝ)
  have htri := (abs_add_le
    ((1 / 10 : ℝ) * Real.sin ⟪unitBall3E0, x⟫_ℝ + (1 / 10 : ℝ) * Real.sin ⟪unitBall3E0, y⟫_ℝ)
    ((1 / 20 : ℝ) * Real.cos (⟪unitBall3E0, x⟫_ℝ - ⟪unitBall3E0, y⟫_ℝ))).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)] at htri
  linarith

private lemma monotone_unitBall3Potential (x y x' y' : EuclideanSpace ℝ (Fin 3)) :
    ⟪potentialGrad₁ unitBall3Potential x y - potentialGrad₁ unitBall3Potential x' y', x - x'⟫_ℝ ≤
      unitBall3Matrix 0 0 * ‖x - x'‖ ^ 2 + unitBall3Matrix 0 1 * ‖x - x'‖ * ‖y - y'‖ ∧
    ⟪potentialGrad₂ unitBall3Potential x y - potentialGrad₂ unitBall3Potential x' y', y - y'⟫_ℝ ≥
      -(unitBall3Matrix 1 1 * ‖y - y'‖ ^ 2 + unitBall3Matrix 1 0 * ‖x - x'‖ * ‖y - y'‖) := by
  let a := ⟪unitBall3E0, x⟫_ℝ; let a' := ⟪unitBall3E0, x'⟫_ℝ
  let b := ⟪unitBall3E0, y⟫_ℝ; let b' := ⟪unitBall3E0, y'⟫_ℝ
  have ha : |a - a'| ≤ ‖x - x'‖ := by
    rw [show a - a' = ⟪unitBall3E0, x - x'⟫_ℝ from (inner_sub_right unitBall3E0 x x').symm]
    exact abs_inner_unitBall3E0_le (x - x')
  have hb : |b - b'| ≤ ‖y - y'‖ := by
    rw [show b - b' = ⟪unitBall3E0, y - y'⟫_ℝ from (inner_sub_right unitBall3E0 y y').symm]
    exact abs_inner_unitBall3E0_le (y - y')
  have hab : |(a - b) - (a' - b')| ≤ ‖x - x'‖ + ‖y - y'‖ := by
    rw [show (a - b) - (a' - b') = (a - a') - (b - b') by ring]
    exact (abs_sub _ _).trans (add_le_add ha hb)
  have hcos_a := (abs_cos_sub_le a a').trans ha
  have hcos_b := (abs_cos_sub_le b b').trans hb
  have hsin_ab := (abs_sin_sub_le (a - b) (a' - b')).trans hab
  constructor
  · rw [potentialGrad₁_unitBall3Potential, potentialGrad₁_unitBall3Potential, ← sub_smul,
      inner_smul_left, RCLike.conj_to_real, inner_sub_right]
    change (((1 / 10 : ℝ) * Real.cos a - (1 / 20 : ℝ) * Real.sin (a - b)) -
        ((1 / 10 : ℝ) * Real.cos a' - (1 / 20 : ℝ) * Real.sin (a' - b'))) * (a - a') ≤ _
    set c₁ : ℝ := (1 / 10 : ℝ) * (Real.cos a - Real.cos a') -
      (1 / 20 : ℝ) * (Real.sin (a - b) - Real.sin (a' - b'))
    have hc₁_abs : |c₁| ≤ (3 / 20 : ℝ) * ‖x - x'‖ + (1 / 20 : ℝ) * ‖y - y'‖ := by
      calc |c₁| ≤ |(1 / 10 : ℝ) * (Real.cos a - Real.cos a')| +
            |(1 / 20 : ℝ) * (Real.sin (a - b) - Real.sin (a' - b'))| := abs_sub _ _
        _ = (1 / 10 : ℝ) * |Real.cos a - Real.cos a'| +
            (1 / 20 : ℝ) * |Real.sin (a - b) - Real.sin (a' - b')| := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)]
        _ ≤ (1 / 10 : ℝ) * ‖x - x'‖ + (1 / 20 : ℝ) * (‖x - x'‖ + ‖y - y'‖) := by linarith
        _ = (3 / 20 : ℝ) * ‖x - x'‖ + (1 / 20 : ℝ) * ‖y - y'‖ := by ring
    have hprod : c₁ * (a - a') ≤ |c₁| * |a - a'| := (le_abs_self _).trans_eq (abs_mul c₁ (a - a'))
    have hmul := mul_le_mul hc₁_abs ha (abs_nonneg _) (by positivity)
    simp only [unitBall3Matrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have heq : (((1 / 10 : ℝ) * Real.cos a - (1 / 20 : ℝ) * Real.sin (a - b)) -
        ((1 / 10 : ℝ) * Real.cos a' - (1 / 20 : ℝ) * Real.sin (a' - b'))) * (a - a') =
        c₁ * (a - a') := by dsimp only [c₁]; ring
    rw [heq]; nlinarith [sq ‖x - x'‖]
  · rw [potentialGrad₂_unitBall3Potential, potentialGrad₂_unitBall3Potential, ← sub_smul,
      inner_smul_left, RCLike.conj_to_real, inner_sub_right]
    change _ ≤ (((1 / 10 : ℝ) * Real.cos b + (1 / 20 : ℝ) * Real.sin (a - b)) -
        ((1 / 10 : ℝ) * Real.cos b' + (1 / 20 : ℝ) * Real.sin (a' - b'))) * (b - b')
    set c₂ : ℝ := (1 / 10 : ℝ) * (Real.cos b - Real.cos b') +
      (1 / 20 : ℝ) * (Real.sin (a - b) - Real.sin (a' - b'))
    have hc₂_abs : |c₂| ≤ (3 / 20 : ℝ) * ‖y - y'‖ + (1 / 20 : ℝ) * ‖x - x'‖ := by
      calc |c₂| ≤ |(1 / 10 : ℝ) * (Real.cos b - Real.cos b')| +
            |(1 / 20 : ℝ) * (Real.sin (a - b) - Real.sin (a' - b'))| := abs_add_le _ _
        _ = (1 / 10 : ℝ) * |Real.cos b - Real.cos b'| +
            (1 / 20 : ℝ) * |Real.sin (a - b) - Real.sin (a' - b')| := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)]
        _ ≤ (1 / 10 : ℝ) * ‖y - y'‖ + (1 / 20 : ℝ) * (‖x - x'‖ + ‖y - y'‖) := by linarith
        _ = (3 / 20 : ℝ) * ‖y - y'‖ + (1 / 20 : ℝ) * ‖x - x'‖ := by ring
    have hprod : -(c₂ * (b - b')) ≤ |c₂| * |b - b'| := (neg_le_abs _).trans_eq (abs_mul c₂ (b - b'))
    have hmul := mul_le_mul hc₂_abs hb (abs_nonneg _) (by positivity)
    simp only [unitBall3Matrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have heq : (((1 / 10 : ℝ) * Real.cos b + (1 / 20 : ℝ) * Real.sin (a - b)) -
        ((1 / 10 : ℝ) * Real.cos b' + (1 / 20 : ℝ) * Real.sin (a' - b'))) * (b - b') =
        c₂ * (b - b') := by dsimp only [c₂]; ring
    rw [heq]; nlinarith [sq ‖y - y'‖]

attribute [local instance]
  TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace in
private lemma exists_bump_sobolevH10Vec_unitBall3 :
    ∃ (w : TauCeti.PDE.SobolevH10Vec unitBall3) (g : EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ z, 0 ≤ g z) ∧
      Integrable g (volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      0 < ∫ z in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))), g z ∧
      ∀ᵐ z ∂volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
        piLp2LpEquivLpEuclidean
          (volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))))
          (TauCeti.PDE.sobolevH10VecValueL w) z = g z • unitBall3E0 := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈
      (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [coe_unitBall3]; exact Metric.mem_ball_self zero_lt_one
  obtain ⟨g, hgs, hgc, hg, hg_range, hg0⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (unitBall3.isOpen.mem_nhds h0_mem)
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ (hg_range ⟨z, rfl⟩).1
  have hg_int : Integrable g (volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3)))) :=
    (hg.continuous.integrable_of_hasCompactSupport hgc).restrict
  have hg_pos : 0 < ∫ z in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))), g z := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae (.of_forall hg_nn) hg_int]
    exact ((isOpen_ne.preimage hg.continuous).inter unitBall3.isOpen).measure_pos volume
      ⟨0, by simp [hg0], h0_mem⟩
  let phi : 𝓓(unitBall3, ℝ) := ⟨g, hg, hgc, hgs⟩
  let w₀ : W1p0 volume unitBall3 2 := ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
  let w : TauCeti.PDE.SobolevH10Vec unitBall3 :=
    WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then w₀ else 0)
  refine ⟨w, g, hg_nn, hg_int, hg_pos, ?_⟩
  filter_upwards [piLp2LpEquivLpEuclidean_coeFn
      (μ := volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))))
      (TauCeti.PDE.sobolevH10VecValueL w),
    W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) phi,
    Lp.coeFn_zero ℝ 2 (volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))))]
    with z hpi hphi hz0
  refine PiLp.ext fun i ↦ ?_
  rw [hpi i, TauCeti.PDE.sobolevH10VecValueL_apply, PiLp.smul_apply, smul_eq_mul]
  have he0 : unitBall3E0 i = if i = 0 then 1 else 0 := by fin_cases i <;> simp [unitBall3E0]
  rw [he0]
  by_cases hi : i = 0
  · subst hi; simp only [↓reduceIte, mul_one]; exact hphi
  · have hwi : w.ofLp i = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hi
    rw [hwi]; simp only [hi, ↓reduceIte, mul_zero]
    rw [show W1p.value ((0 : W1p0 volume unitBall3 2) : W1p volume unitBall3 2) = 0 by
      rw [← W1p0.valueL_apply, map_zero]]
    exact hz0

private lemma linear_grad_bound_unitBall3Potential :
    ∃ L ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin 3),
      ‖potentialGrad₁ unitBall3Potential x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ unitBall3Potential x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) :=
  exists_linear_grad_bound_of_two_sided_and_monotone (τ₁ := 1 / 8) (τ₂ := 1 / 8)
    contDiff_unitBall3Potential zero_le_one
    (Or.inl fun x y ↦ by
      obtain ⟨hlo, hhi⟩ := abs_le.mp (abs_unitBall3Potential_le_one x y)
      exact ⟨by nlinarith [sq_nonneg ‖y‖], by nlinarith [sq_nonneg ‖x‖]⟩)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [unitBall3Matrix])
    monotone_unitBall3Potential

private lemma unitBall3_weakTest_lhs_zero
    {u : TauCeti.PDE.SobolevH10Vec unitBall3}
    {p : Lp ℝ 2 (volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))))}
    (hu : u = 0) (hp : p = 0) (w : TauCeti.PDE.SobolevH10Vec unitBall3) :
    TauCeti.PDE.velocityGradForm unitBall3 u w + 1 * TauCeti.PDE.velocityL2Form unitBall3 u w -
      ⟪p, TauCeti.PDE.sobolevDivH10L w⟫_ℝ = 0 := by
  have hl := congrArg (fun x : TauCeti.PDE.SobolevH10Vec unitBall3 ↦
    TauCeti.PDE.velocityGradForm unitBall3 x w + 1 * TauCeti.PDE.velocityL2Form unitBall3 x w -
      ⟪p, TauCeti.PDE.sobolevDivH10L w⟫_ℝ) hu
  have hlp := congrArg
    (fun q : Lp ℝ 2 (volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3)))) ↦
      TauCeti.PDE.velocityGradForm unitBall3 0 w + 1 * TauCeti.PDE.velocityL2Form unitBall3 0 w -
        ⟪q, TauCeti.PDE.sobolevDivH10L w⟫_ℝ) hp
  have h0 := hl.trans hlp
  simp only [map_zero, LinearMap.zero_apply, mul_zero, add_zero, inner_zero_left, sub_zero] at h0
  exact h0

private lemma unitBall3_weakSolution_fst_ne_zero
    {u₁ u₂ : TauCeti.PDE.solenoidalH10Submodule unitBall3}
    {p₁ p₂ : Lp ℝ 2 (volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))))}
    (hsol : IsWeakCoupledStokesSolution unitBall3 1 unitBall3Potential u₁ p₁ u₂ p₂) :
    u₁.1 ≠ 0 ∨ p₁ ≠ 0 := by
  by_contra hboth; push Not at hboth; obtain ⟨hu1, hp1⟩ := hboth
  let μB := volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3)))
  have : IsFiniteMeasure μB := isFiniteMeasure_restrict_of_isBounded isBounded_unitBall3
  obtain ⟨w, g, hg_nn, hg_int, hg_pos, hw_ae⟩ := exists_bump_sobolevH10Vec_unitBall3
  let W := piLp2LpEquivLpEuclidean μB (TauCeti.PDE.sobolevH10VecValueL w)
  let U₂ := piLp2LpEquivLpEuclidean μB (TauCeti.PDE.sobolevH10VecValueL u₂.1)
  let G₁ := nemytskiiGrad₁ (E := EuclideanSpace ℝ (Fin 3)) μB unitBall3Potential
    (0 : Lp (EuclideanSpace ℝ (Fin 3)) 2 μB) U₂
  have hrhs_zero : ⟪G₁, W⟫_ℝ = 0 := by
    have hr := congrArg (fun x : TauCeti.PDE.SobolevH10Vec unitBall3 ↦
      l2VecToSobolevDual unitBall3
        (nemytskiiGrad₁ (E := EuclideanSpace ℝ (Fin 3)) μB unitBall3Potential
          (piLp2LpEquivLpEuclidean μB (TauCeti.PDE.sobolevH10VecValueL x)) U₂) w) hu1
    have h0 := (unitBall3_weakTest_lhs_zero hu1 hp1 w).symm.trans
      ((isWeakCoupledStokesSolution_iff.mp hsol w).1.trans hr)
    simp only [map_zero] at h0
    exact (l2VecToSobolevDual_apply G₁ w).symm.trans h0.symm
  have hint_zero :=
    (inner_nemytskiiGrad₁ (E := EuclideanSpace ℝ (Fin 3)) contDiff_unitBall3Potential
      linear_grad_bound_unitBall3Potential
      (0 : Lp (EuclideanSpace ℝ (Fin 3)) 2 μB) U₂ W).symm.trans hrhs_zero
  have hae_ge : ∀ᵐ z ∂μB, (1 / 20 : ℝ) * g z ≤
      ⟪potentialGrad₁ unitBall3Potential
        ((0 : Lp (EuclideanSpace ℝ (Fin 3)) 2 μB) z) (U₂ z), W z⟫_ℝ := by
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) 2 μB, hw_ae] with z hz0 hwz
    rw [hz0, Pi.zero_apply, hwz, potentialGrad₁_unitBall3Potential,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_unitBall3E0_self,
      inner_zero_right, Real.cos_zero, zero_sub]
    have hsin := Real.sin_le_one (-⟪unitBall3E0, U₂ z⟫_ℝ)
    have hcoeff : (1 / 20 : ℝ) ≤
        (1 / 10 : ℝ) * 1 - (1 / 20 : ℝ) * Real.sin (-⟪unitBall3E0, U₂ z⟫_ℝ) := by linarith
    simpa only [mul_one] using mul_le_mul_of_nonneg_right hcoeff (hg_nn z)
  have hint_le := integral_mono_ae (hg_int.const_mul (1 / 20 : ℝ))
    ((L2.integrable_inner G₁ W).congr <|
      (coeFn_nemytskiiGrad₁ (E := EuclideanSpace ℝ (Fin 3)) contDiff_unitBall3Potential
        linear_grad_bound_unitBall3Potential
        (0 : Lp (EuclideanSpace ℝ (Fin 3)) 2 μB) U₂).mono fun z hz ↦ by dsimp only; rw [hz]) hae_ge
  rw [integral_const_mul, hint_zero] at hint_le
  exact not_le_of_gt (mul_pos (by norm_num) hg_pos) hint_le

private lemma unitBall3_weakSolution_snd_ne_zero
    {u₁ u₂ : TauCeti.PDE.solenoidalH10Submodule unitBall3}
    {p₁ p₂ : Lp ℝ 2 (volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))))}
    (hsol : IsWeakCoupledStokesSolution unitBall3 1 unitBall3Potential u₁ p₁ u₂ p₂) :
    u₂.1 ≠ 0 ∨ p₂ ≠ 0 := by
  by_contra hboth; push Not at hboth; obtain ⟨hu2, hp2⟩ := hboth
  let μB := volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3)))
  have : IsFiniteMeasure μB := isFiniteMeasure_restrict_of_isBounded isBounded_unitBall3
  obtain ⟨w, g, hg_nn, hg_int, hg_pos, hw_ae⟩ := exists_bump_sobolevH10Vec_unitBall3
  let W := piLp2LpEquivLpEuclidean μB (TauCeti.PDE.sobolevH10VecValueL w)
  let U₁ := piLp2LpEquivLpEuclidean μB (TauCeti.PDE.sobolevH10VecValueL u₁.1)
  let G₂ := nemytskiiGrad₂ (E := EuclideanSpace ℝ (Fin 3)) μB unitBall3Potential U₁
    (0 : Lp (EuclideanSpace ℝ (Fin 3)) 2 μB)
  have hrhs_zero : ⟪G₂, W⟫_ℝ = 0 := by
    have hr := congrArg (fun x : TauCeti.PDE.SobolevH10Vec unitBall3 ↦
      -l2VecToSobolevDual unitBall3
        (nemytskiiGrad₂ (E := EuclideanSpace ℝ (Fin 3)) μB unitBall3Potential U₁
          (piLp2LpEquivLpEuclidean μB (TauCeti.PDE.sobolevH10VecValueL x))) w) hu2
    have h0 := (unitBall3_weakTest_lhs_zero hu2 hp2 w).symm.trans
      ((isWeakCoupledStokesSolution_iff.mp hsol w).2.trans hr)
    simp only [map_zero] at h0
    exact (l2VecToSobolevDual_apply G₂ w).symm.trans (neg_eq_zero.mp h0.symm)
  have hint_zero :=
    (inner_nemytskiiGrad₂ (E := EuclideanSpace ℝ (Fin 3)) contDiff_unitBall3Potential
      linear_grad_bound_unitBall3Potential U₁
      (0 : Lp (EuclideanSpace ℝ (Fin 3)) 2 μB) W).symm.trans hrhs_zero
  have hae_ge : ∀ᵐ z ∂μB, (1 / 20 : ℝ) * g z ≤
      ⟪potentialGrad₂ unitBall3Potential (U₁ z)
        ((0 : Lp (EuclideanSpace ℝ (Fin 3)) 2 μB) z), W z⟫_ℝ := by
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) 2 μB, hw_ae] with z hz0 hwz
    rw [hz0, Pi.zero_apply, hwz, potentialGrad₂_unitBall3Potential,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_unitBall3E0_self,
      inner_zero_right, Real.cos_zero, sub_zero]
    have hsin := Real.neg_one_le_sin ⟪unitBall3E0, U₁ z⟫_ℝ
    have hcoeff : (1 / 20 : ℝ) ≤
        (1 / 10 : ℝ) * 1 + (1 / 20 : ℝ) * Real.sin ⟪unitBall3E0, U₁ z⟫_ℝ := by linarith
    simpa only [mul_one] using mul_le_mul_of_nonneg_right hcoeff (hg_nn z)
  have hint_le := integral_mono_ae (hg_int.const_mul (1 / 20 : ℝ))
    ((L2.integrable_inner G₂ W).congr <|
      (coeFn_nemytskiiGrad₂ (E := EuclideanSpace ℝ (Fin 3)) contDiff_unitBall3Potential
        linear_grad_bound_unitBall3Potential U₁
        (0 : Lp (EuclideanSpace ℝ (Fin 3)) 2 μB)).mono fun z hz ↦ by dsimp only; rw [hz]) hae_ge
  rw [integral_const_mul, hint_zero] at hint_le
  exact not_le_of_gt (mul_pos (by norm_num) hg_pos) hint_le

/-- **Concrete intended-domain non-vacuity witness on `B(0, 1) ⊆ ℝ³`**: on `unitBall3` (`N = 3`)
with shift `μ = 1`, the explicit nonlinear coupled `C¹` potential
`F(x, y) = (1 / 10) sin ⟪e₀, x⟫ + (1 / 10) sin ⟪e₀, y⟫ + (1 / 20) cos(⟪e₀, x⟫ - ⟪e₀, y⟫)`
(`e₀ = EuclideanSpace.single 0 1`) and `M_bar = ![![3 / 20, 1 / 20], ![1 / 20, 3 / 20]]` satisfy
all hypotheses of both `exists_coupled_stokes_weakSolution_with_pressures` and
`exists_coupled_stokes_weakSolution_with_pressures_printedH1` (with `τ₁ = τ₂ = 1 / 8 ≤ (λ₁ + 1) / 4`
and `C = 1`), and produce a weak coupled Stokes solution `((u₁*, p₁*), (u₂*, p₂*))` with
`(u₁*, p₁*) ≠ 0` and `(u₂*, p₂*) ≠ 0`. -/
theorem exists_nontrivial_coupled_stokes_solution_unitBall3 :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let F : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦
      (1 / 10 : ℝ) * Real.sin ⟪e₀, p.1⟫_ℝ +
        (1 / 10 : ℝ) * Real.sin ⟪e₀, p.2⟫_ℝ +
        (1 / 20 : ℝ) * Real.cos (⟪e₀, p.1⟫_ℝ - ⟪e₀, p.2⟫_ℝ)
    let M_bar : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![(3 / 20 : ℝ), 1 / 20], ![1 / 20, 3 / 20]]
    have hμ1 : (0 : ℝ) ≤ 1 := zero_le_one
    ContDiff ℝ 1 F ∧
    (1 / 8 : ℝ) ≤ (dirichletFirstEigenvalue unitBall3 + 1) / 4 ∧
    (∀ x y : EuclideanSpace ℝ (Fin 3),
      -(1 / 8 : ℝ) * ‖y‖ ^ 2 - 1 ≤ F (x, y) ∧ F (x, y) ≤ (1 / 8 : ℝ) * ‖x‖ ^ 2 + 1) ∧
    (∀ x y : EuclideanSpace ℝ (Fin 3),
      -(1 / 8 : ℝ) * ‖x‖ ^ 2 - 1 ≤ F (x, y) ∧ F (x, y) ≤ (1 / 8 : ℝ) * ‖y‖ ^ 2 + 1) ∧
    M_bar.IsEntrywiseNonneg ∧
    (∀ x y x' y' : EuclideanSpace ℝ (Fin 3),
      ⟪potentialGrad₁ F x y - potentialGrad₁ F x' y', x - x'⟫_ℝ ≤
        M_bar 0 0 * ‖x - x'‖ ^ 2 + M_bar 0 1 * ‖x - x'‖ * ‖y - y'‖ ∧
      ⟪potentialGrad₂ F x y - potentialGrad₂ F x' y', y - y'⟫_ℝ ≥
        -(M_bar 1 1 * ‖y - y'‖ ^ 2 + M_bar 1 0 * ‖x - x'‖ * ‖y - y'‖)) ∧
    IsConvergentToZero ((1 / (dirichletFirstEigenvalue unitBall3 + 1)) • M_bar) ∧
    ∃ (u : StokesEnergySpace isBounded_unitBall3 hμ1 × StokesEnergySpace isBounded_unitBall3 hμ1)
      (p : TauCeti.PDE.l2ZeroMeanSubmodule unitBall3 × TauCeti.PDE.l2ZeroMeanSubmodule unitBall3),
      IsPartialCriticalPoint (stokesNemytskiiFunctional isBounded_unitBall3 hμ1 F) u.1 u.2 ∧
      fderiv ℝ (stokesCoupledEnergyFunctional isBounded_unitBall3 hμ1 F) u = 0 ∧
      IsWeakCoupledStokesSolution unitBall3 1 F u.1.val p.1.1 u.2.val p.2.1 ∧
      (u.1, p.1) ≠ 0 ∧ (u.2, p.2) ≠ 0 := by
  intro e₀ F M_bar hμ1
  have h1_le : (1 : ℝ) ≤ dirichletFirstEigenvalue unitBall3 + 1 :=
    le_add_of_nonneg_left (dirichletFirstEigenvalue_nonneg unitBall3)
  have hτ_le : (1 / 8 : ℝ) ≤ (dirichletFirstEigenvalue unitBall3 + 1) / 4 :=
    (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4).trans (div_le_div_of_nonneg_right h1_le (by norm_num))
  have hH1_ord : ∀ x y : EuclideanSpace ℝ (Fin 3),
      -(1 / 8 : ℝ) * ‖y‖ ^ 2 - 1 ≤ F (x, y) ∧ F (x, y) ≤ (1 / 8 : ℝ) * ‖x‖ ^ 2 + 1 := by
    intro x y; obtain ⟨hlo, hhi⟩ := abs_le.mp (abs_unitBall3Potential_le_one x y)
    change _ ≤ unitBall3Potential (x, y) ∧ unitBall3Potential (x, y) ≤ _
    exact ⟨by nlinarith [sq_nonneg ‖y‖], by nlinarith [sq_nonneg ‖x‖]⟩
  have hH1_pr : ∀ x y : EuclideanSpace ℝ (Fin 3),
      -(1 / 8 : ℝ) * ‖x‖ ^ 2 - 1 ≤ F (x, y) ∧ F (x, y) ≤ (1 / 8 : ℝ) * ‖y‖ ^ 2 + 1 := by
    intro x y; obtain ⟨hlo, hhi⟩ := abs_le.mp (abs_unitBall3Potential_le_one x y)
    change _ ≤ unitBall3Potential (x, y) ∧ unitBall3Potential (x, y) ≤ _
    exact ⟨by nlinarith [sq_nonneg ‖x‖], by nlinarith [sq_nonneg ‖y‖]⟩
  have hM_nn : M_bar.IsEntrywiseNonneg := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [M_bar]
  have hM_conv : IsConvergentToZero M_bar := by
    rw [isConvergentToZero_fin_two_iff hM_nn]; norm_num [M_bar]
  have hθ_le := div_le_one_of_le₀ h1_le (zero_le_one.trans h1_le)
  have hθ_nn : 0 ≤ 1 / (dirichletFirstEigenvalue unitBall3 + 1) :=
    one_div_nonneg.mpr (zero_le_one.trans h1_le)
  have hH3 : IsConvergentToZero ((1 / (dirichletFirstEigenvalue unitBall3 + 1)) • M_bar) :=
    hM_conv.mono (fun i j ↦ mul_nonneg hθ_nn (hM_nn i j)) fun i j ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul]; exact mul_le_of_le_one_left (hM_nn i j) hθ_le
  obtain ⟨u, hpcp, hfderiv, -, -, -, -, p, hp_sol, -⟩ :=
    exists_coupled_stokes_weakSolution_with_pressures (by omega : 0 < 3)
      isBoundedLipschitzDomain_unitBall3 isConnected_unitBall3 hμ1 contDiff_unitBall3Potential
      (by norm_num) (by norm_num) hτ_le hτ_le zero_lt_one hH1_ord hM_nn
      monotone_unitBall3Potential hH3
  refine ⟨contDiff_unitBall3Potential, hτ_le, hH1_ord, hH1_pr, hM_nn,
    monotone_unitBall3Potential, hH3, u, p, hpcp, hfderiv, hp_sol,
    fun hup1 ↦ (unitBall3_weakSolution_fst_ne_zero hp_sol).elim
      (· (congrArg (fun x : StokesEnergySpace isBounded_unitBall3 hμ1 ↦ x.val.1)
        (congrArg Prod.fst hup1)))
      (· (congrArg Subtype.val (congrArg Prod.snd hup1))),
    fun hup2 ↦ (unitBall3_weakSolution_snd_ne_zero hp_sol).elim
      (· (congrArg (fun x : StokesEnergySpace isBounded_unitBall3 hμ1 ↦ x.val.1)
        (congrArg Prod.fst hup2)))
      (· (congrArg Subtype.val (congrArg Prod.snd hup2)))⟩

end UnitBall3Witness
end CoupledStokes
end Papers.arxiv_2311_15552
