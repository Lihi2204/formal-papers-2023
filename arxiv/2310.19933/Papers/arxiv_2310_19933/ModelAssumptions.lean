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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Phenotype-Structured Haptotaxis Model Assumptions and Macroscopic PDE–ODE Systems

Formalizes the phenotype trade-off assumptions, homogeneous and phenotype-structured macroscopic
PDE–ODE systems, zero-flux boundary and initial bounds, and the time-rescaled asymptotic system
under standard Lean axioms from T. Lorenzi, F. R. Macfarlane, and K. J. Painter, *Derivation and
travelling wave analysis of phenotype-structured haptotaxis models of cancer invasion*
(`arXiv:2310.19933v3`, `arXiv:2310.19933`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2310_19933`:
* Phenotype trade-off assumptions: `IsHaptotacticSensitivity`, `IsPhenotypeGrowthShape`,
  `phenotypeGrowthRate`, `IsGrowthRateAssumptions`, `IsMdeSecretionRate`,
  `haptotaxisSensitivityCoeff`, and `phenotypeGrowthRate_satisfies_assumptions`.
* Macroscopic PDE–ODE systems: `IsHomogHaptotaxisSolution`, `IsContinuumHaptotaxisSolution`,
  `IsContinuumZeroFluxBC`, `IsContinuumInitialBounds`, `IsRescaledHaptotaxisSolution`.
* Structural theorems and intended-domain witnesses:
  `isContinuumHaptotaxisSolution_iff_isRescaledHaptotaxisSolution`,
  `homog_reduction_of_isContinuumHaptotaxisSolution`,
  `exists_rescaled_and_homog_solution_witness`, plus quadratic trade-off witnesses
  (`isHaptotacticSensitivity_sq_witness`, `isPhenotypeGrowthShape_one_sub_sq_witness`,
  `isMdeSecretionRate_quad_witness`, `isGrowthRateAssumptions_quad_witness`).

## Source correspondence

* `Arxiv_Final.tex`:
  * Section 1.2–1.3: `IsHomogHaptotaxisSolution`,
    `IsContinuumHaptotaxisSolution`, `homog_reduction_of_isContinuumHaptotaxisSolution`.
  * Section 2.1.2: `IsHaptotacticSensitivity`.
  * Section 2.1.4:
    `IsGrowthRateAssumptions`, `phenotypeGrowthRate`, `IsPhenotypeGrowthShape`,
    `phenotypeGrowthRate_satisfies_assumptions`.
  * Section 2.2.1: `IsMdeSecretionRate`.
  * Section 3:
    `haptotaxisSensitivityCoeff`, `IsContinuumZeroFluxBC`, `IsContinuumInitialBounds`.
  * Section 4.1:
    `IsRescaledHaptotaxisSolution`,
    `isContinuumHaptotaxisSolution_iff_isRescaledHaptotaxisSolution`,
    `exists_rescaled_and_homog_solution_witness`.
  * Section 5.1.1 (quadratic model choices): `isHaptotacticSensitivity_sq_witness`,
    `isPhenotypeGrowthShape_one_sub_sq_witness`, `isMdeSecretionRate_quad_witness`,
    `isGrowthRateAssumptions_quad_witness`.

## Formalization Notes

None for the predicates and reductions in this module.

-/

public section

noncomputable section

open MeasureTheory
open scoped Interval

namespace Papers.arxiv_2310_19933

/-! ### 1. Phenotype Trade-Off Assumptions -/

section TradeOffAssumptions

/-- Haptotactic sensitivity assumption on `[0, Y]`: `0 < Y`, `μ` is continuous on `[0, Y]`,
`μ 0 = 0`, and `μ` has a strictly positive derivative within `[0, Y]` on `(0, Y]`. -/
def IsHaptotacticSensitivity (Y : ℝ) (μ : ℝ → ℝ) : Prop :=
  0 < Y ∧ ContinuousOn μ (Set.Icc 0 Y) ∧ μ 0 = 0 ∧
    ∀ y ∈ Set.Ioc 0 Y, DifferentiableWithinAt ℝ μ (Set.Icc 0 Y) y ∧
      0 < derivWithin μ (Set.Icc 0 Y) y

/-- Definitional unfolding of `IsHaptotacticSensitivity`. -/
theorem isHaptotacticSensitivity_def (Y : ℝ) (μ : ℝ → ℝ) :
    IsHaptotacticSensitivity Y μ ↔
      0 < Y ∧ ContinuousOn μ (Set.Icc 0 Y) ∧ μ 0 = 0 ∧
        ∀ y ∈ Set.Ioc 0 Y, DifferentiableWithinAt ℝ μ (Set.Icc 0 Y) y ∧
          0 < derivWithin μ (Set.Icc 0 Y) y :=
  Iff.rfl

/-- Characterization of `IsHaptotacticSensitivity` for simplification and grinding. -/
@[simp, grind =]
theorem isHaptotacticSensitivity_iff (Y : ℝ) (μ : ℝ → ℝ) :
    IsHaptotacticSensitivity Y μ ↔
      0 < Y ∧ ContinuousOn μ (Set.Icc 0 Y) ∧ μ 0 = 0 ∧
        ∀ y ∈ Set.Ioc 0 Y, DifferentiableWithinAt ℝ μ (Set.Icc 0 Y) y ∧
          0 < derivWithin μ (Set.Icc 0 Y) y :=
  Iff.rfl

namespace IsHaptotacticSensitivity

/-- Positivity of the phenotype interval upper endpoint `Y`. -/
theorem pos_Y {Y : ℝ} {μ : ℝ → ℝ} (h : IsHaptotacticSensitivity Y μ) : 0 < Y :=
  h.1

/-- Continuity of `μ` on `[0, Y]`. -/
theorem continuousOn {Y : ℝ} {μ : ℝ → ℝ} (h : IsHaptotacticSensitivity Y μ) :
    ContinuousOn μ (Set.Icc 0 Y) :=
  h.2.1

/-- Vanishing of haptotactic sensitivity at the fully epithelial phenotype `y = 0`. -/
theorem zero {Y : ℝ} {μ : ℝ → ℝ} (h : IsHaptotacticSensitivity Y μ) : μ 0 = 0 :=
  h.2.2.1

/-- Differentiability of `μ` within `[0, Y]` at any `y ∈ (0, Y]`. -/
theorem differentiableWithinAt {Y : ℝ} {μ : ℝ → ℝ} (h : IsHaptotacticSensitivity Y μ)
    {y : ℝ} (hy : y ∈ Set.Ioc 0 Y) : DifferentiableWithinAt ℝ μ (Set.Icc 0 Y) y :=
  (h.2.2.2 y hy).1

/-- Strict positivity of the derivative of `μ` within `[0, Y]` on `(0, Y]`. -/
theorem derivWithin_pos {Y : ℝ} {μ : ℝ → ℝ} (h : IsHaptotacticSensitivity Y μ)
    {y : ℝ} (hy : y ∈ Set.Ioc 0 Y) : 0 < derivWithin μ (Set.Icc 0 Y) y :=
  (h.2.2.2 y hy).2

/-- Differentiability of `μ` on the interior `(0, Y)`. -/
theorem differentiableAt {Y : ℝ} {μ : ℝ → ℝ} (h : IsHaptotacticSensitivity Y μ)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 Y) : DifferentiableAt ℝ μ y :=
  (h.differentiableWithinAt ⟨hy.1, hy.2.le⟩).differentiableAt (Icc_mem_nhds hy.1 hy.2)

/-- Strict positivity of the ordinary derivative of `μ` on the interior `(0, Y)`. -/
theorem deriv_pos {Y : ℝ} {μ : ℝ → ℝ} (h : IsHaptotacticSensitivity Y μ)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 Y) : 0 < deriv μ y := by
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]
  exact h.derivWithin_pos ⟨hy.1, hy.2.le⟩

/-- Strict monotonicity of `μ` on `[0, Y]`. -/
theorem strictMonoOn {Y : ℝ} {μ : ℝ → ℝ} (h : IsHaptotacticSensitivity Y μ) :
    StrictMonoOn μ (Set.Icc 0 Y) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 Y) h.continuousOn fun y hy ↦
    h.deriv_pos (by simpa [interior_Icc] using hy)

/-- Nonnegativity of `μ` on `[0, Y]`. -/
theorem nonneg_of_mem_Icc {Y : ℝ} {μ : ℝ → ℝ} (h : IsHaptotacticSensitivity Y μ)
    {y : ℝ} (hy : y ∈ Set.Icc 0 Y) : 0 ≤ μ y := by
  simpa [h.zero] using h.strictMonoOn.monotoneOn ⟨le_rfl, h.pos_Y.le⟩ hy hy.1

/-- Strict positivity of `μ` on `(0, Y]`. -/
theorem pos_of_mem_Ioc {Y : ℝ} {μ : ℝ → ℝ} (h : IsHaptotacticSensitivity Y μ)
    {y : ℝ} (hy : y ∈ Set.Ioc 0 Y) : 0 < μ y := by
  simpa [h.zero] using h.strictMonoOn ⟨le_rfl, h.pos_Y.le⟩ ⟨hy.1.le, hy.2⟩ hy.1

/-- Upper bound `μ y ≤ μ Y` on `[0, Y]`. -/
theorem le_top {Y : ℝ} {μ : ℝ → ℝ} (h : IsHaptotacticSensitivity Y μ)
    {y : ℝ} (hy : y ∈ Set.Icc 0 Y) : μ y ≤ μ Y :=
  h.strictMonoOn.monotoneOn hy ⟨h.pos_Y.le, le_rfl⟩ hy.2

end IsHaptotacticSensitivity

/-- Normalized phenotype growth-shape assumption on `[0, Y]`: `0 < Y`, `r` is continuous on
`[0, Y]`, `r Y = 0`, `r 0 = 1`, and `r` is differentiable with strictly negative derivative on
`(0, Y)`. -/
def IsPhenotypeGrowthShape (Y : ℝ) (r : ℝ → ℝ) : Prop :=
  0 < Y ∧ ContinuousOn r (Set.Icc 0 Y) ∧ r Y = 0 ∧ r 0 = 1 ∧
    ∀ y ∈ Set.Ioo 0 Y, DifferentiableAt ℝ r y ∧ deriv r y < 0

/-- Definitional unfolding of `IsPhenotypeGrowthShape`. -/
theorem isPhenotypeGrowthShape_def (Y : ℝ) (r : ℝ → ℝ) :
    IsPhenotypeGrowthShape Y r ↔
      0 < Y ∧ ContinuousOn r (Set.Icc 0 Y) ∧ r Y = 0 ∧ r 0 = 1 ∧
        ∀ y ∈ Set.Ioo 0 Y, DifferentiableAt ℝ r y ∧ deriv r y < 0 :=
  Iff.rfl

/-- Characterization of `IsPhenotypeGrowthShape` for simplification and grinding. -/
@[simp, grind =]
theorem isPhenotypeGrowthShape_iff (Y : ℝ) (r : ℝ → ℝ) :
    IsPhenotypeGrowthShape Y r ↔
      0 < Y ∧ ContinuousOn r (Set.Icc 0 Y) ∧ r Y = 0 ∧ r 0 = 1 ∧
        ∀ y ∈ Set.Ioo 0 Y, DifferentiableAt ℝ r y ∧ deriv r y < 0 :=
  Iff.rfl

namespace IsPhenotypeGrowthShape

/-- Positivity of the phenotype interval upper endpoint `Y`. -/
theorem pos_Y {Y : ℝ} {r : ℝ → ℝ} (h : IsPhenotypeGrowthShape Y r) : 0 < Y :=
  h.1

/-- Continuity of `r` on `[0, Y]`. -/
theorem continuousOn {Y : ℝ} {r : ℝ → ℝ} (h : IsPhenotypeGrowthShape Y r) :
    ContinuousOn r (Set.Icc 0 Y) :=
  h.2.1

/-- Vanishing of `r` at the fully mesenchymal phenotype `y = Y`. -/
theorem at_end {Y : ℝ} {r : ℝ → ℝ} (h : IsPhenotypeGrowthShape Y r) : r Y = 0 :=
  h.2.2.1

/-- Normalization `r 0 = 1` at the fully epithelial phenotype `y = 0`. -/
theorem at_zero {Y : ℝ} {r : ℝ → ℝ} (h : IsPhenotypeGrowthShape Y r) : r 0 = 1 :=
  h.2.2.2.1

/-- Differentiability of `r` on the open interval `(0, Y)`. -/
theorem differentiableAt {Y : ℝ} {r : ℝ → ℝ} (h : IsPhenotypeGrowthShape Y r)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 Y) : DifferentiableAt ℝ r y :=
  (h.2.2.2.2 y hy).1

/-- Strict negativity of the derivative of `r` on `(0, Y)`. -/
theorem deriv_neg {Y : ℝ} {r : ℝ → ℝ} (h : IsPhenotypeGrowthShape Y r)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 Y) : deriv r y < 0 :=
  (h.2.2.2.2 y hy).2

/-- Strict antitonicity of `r` on `[0, Y]`. -/
theorem strictAntiOn {Y : ℝ} {r : ℝ → ℝ} (h : IsPhenotypeGrowthShape Y r) :
    StrictAntiOn r (Set.Icc 0 Y) :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 Y) h.continuousOn fun y hy ↦
    h.deriv_neg (by simpa [interior_Icc] using hy)

/-- Injectivity of `r` on `[0, Y]`. -/
theorem injOn {Y : ℝ} {r : ℝ → ℝ} (h : IsPhenotypeGrowthShape Y r) :
    Set.InjOn r (Set.Icc 0 Y) :=
  h.strictAntiOn.injOn

/-- Nonnegativity of `r` on `[0, Y]`. -/
theorem nonneg_of_mem_Icc {Y : ℝ} {r : ℝ → ℝ} (h : IsPhenotypeGrowthShape Y r)
    {y : ℝ} (hy : y ∈ Set.Icc 0 Y) : 0 ≤ r y := by
  simpa [h.at_end] using h.strictAntiOn.antitoneOn hy ⟨h.pos_Y.le, le_rfl⟩ hy.2

/-- Strict positivity of `r` on `[0, Y)`. -/
theorem pos_of_mem_Ico {Y : ℝ} {r : ℝ → ℝ} (h : IsPhenotypeGrowthShape Y r)
    {y : ℝ} (hy : y ∈ Set.Ico 0 Y) : 0 < r y := by
  simpa [h.at_end] using h.strictAntiOn ⟨hy.1, hy.2.le⟩ ⟨h.pos_Y.le, le_rfl⟩ hy.2

/-- Upper bound `r y ≤ 1` on `[0, Y]`. -/
theorem le_one_of_mem_Icc {Y : ℝ} {r : ℝ → ℝ} (h : IsPhenotypeGrowthShape Y r)
    {y : ℝ} (hy : y ∈ Set.Icc 0 Y) : r y ≤ 1 := by
  simpa [h.at_zero] using h.strictAntiOn.antitoneOn ⟨le_rfl, h.pos_Y.le⟩ hy hy.1

/-- Strict upper bound `r y < 1` on `(0, Y]`. -/
theorem lt_one_of_mem_Ioc {Y : ℝ} {r : ℝ → ℝ} (h : IsPhenotypeGrowthShape Y r)
    {y : ℝ} (hy : y ∈ Set.Ioc 0 Y) : r y < 1 := by
  simpa [h.at_zero] using h.strictAntiOn ⟨le_rfl, h.pos_Y.le⟩ ⟨hy.1.le, hy.2⟩ hy.1

/-- Characterization of `r y = 0` on `[0, Y]` as `y = Y`. -/
theorem eq_end_iff {Y : ℝ} {r : ℝ → ℝ} (h : IsPhenotypeGrowthShape Y r)
    {y : ℝ} (hy : y ∈ Set.Icc 0 Y) : r y = 0 ↔ y = Y := by
  rw [← h.at_end]
  exact h.injOn.eq_iff hy ⟨h.pos_Y.le, le_rfl⟩

/-- Characterization of `r y = 1` on `[0, Y]` as `y = 0`. -/
theorem eq_zero_iff {Y : ℝ} {r : ℝ → ℝ} (h : IsPhenotypeGrowthShape Y r)
    {y : ℝ} (hy : y ∈ Set.Icc 0 Y) : r y = 1 ↔ y = 0 := by
  rw [← h.at_zero]
  exact h.injOn.eq_iff hy ⟨le_rfl, h.pos_Y.le⟩

/-- Mapping property `r '' [0, Y] ⊆ [0, 1]`. -/
theorem mapsTo_Icc {Y : ℝ} {r : ℝ → ℝ} (h : IsPhenotypeGrowthShape Y r) :
    Set.MapsTo r (Set.Icc 0 Y) (Set.Icc 0 1) := fun _ hy ↦
  ⟨h.nonneg_of_mem_Icc hy, h.le_one_of_mem_Icc hy⟩

end IsPhenotypeGrowthShape

/-- Separable phenotype-density growth rate `R(y, ρ) = α (r(y) - ρ / ρMax)`. -/
def phenotypeGrowthRate (α ρMax : ℝ) (r : ℝ → ℝ) (y ρ : ℝ) : ℝ :=
  α * (r y - ρ / ρMax)

/-- Definitional unfolding of `phenotypeGrowthRate`. -/
theorem phenotypeGrowthRate_def (α ρMax : ℝ) (r : ℝ → ℝ) :
    phenotypeGrowthRate α ρMax r = fun y ρ ↦ α * (r y - ρ / ρMax) := by
  rfl

/-- Pointwise evaluation formula for `phenotypeGrowthRate`. -/
@[simp, grind =]
theorem phenotypeGrowthRate_apply (α ρMax : ℝ) (r : ℝ → ℝ) (y ρ : ℝ) :
    phenotypeGrowthRate α ρMax r y ρ = α * (r y - ρ / ρMax) := by
  rfl

/-- Derivative of `phenotypeGrowthRate` in the phenotype variable `y`. -/
theorem hasDerivAt_phenotypeGrowthRate_fst (α ρMax : ℝ) {r : ℝ → ℝ} {r' y : ℝ} (ρ : ℝ)
    (hr : HasDerivAt r r' y) :
    HasDerivAt (fun y' ↦ phenotypeGrowthRate α ρMax r y' ρ) (α * r') y := by
  simpa [phenotypeGrowthRate_apply] using (hr.sub_const (ρ / ρMax)).const_mul α

/-- Derivative of `phenotypeGrowthRate` in the cell density variable `ρ`. -/
theorem hasDerivAt_phenotypeGrowthRate_snd (α ρMax : ℝ) (r : ℝ → ℝ) (y ρ : ℝ) :
    HasDerivAt (fun ρ' ↦ phenotypeGrowthRate α ρMax r y ρ') (-(α / ρMax)) ρ := by
  have h : HasDerivAt (fun ρ' ↦ α * (r y - ρ' / ρMax)) (α * (0 - 1 / ρMax)) ρ :=
    ((hasDerivAt_const ρ (r y)).sub ((hasDerivAt_id ρ).div_const ρMax)).const_mul α
  refine h.congr_deriv ?_
  ring

/-- Ordinary derivative of `phenotypeGrowthRate` in the phenotype variable `y`. -/
theorem deriv_phenotypeGrowthRate_fst (α ρMax : ℝ) (r : ℝ → ℝ) (y ρ : ℝ) :
    deriv (fun y' ↦ phenotypeGrowthRate α ρMax r y' ρ) y = α * deriv r y := by
  simp [phenotypeGrowthRate_apply, deriv_const_mul_field, deriv_sub_const]

/-- Ordinary derivative of `phenotypeGrowthRate` in the cell density variable `ρ`. -/
theorem deriv_phenotypeGrowthRate_snd (α ρMax : ℝ) (r : ℝ → ℝ) (y ρ : ℝ) :
    deriv (fun ρ' ↦ phenotypeGrowthRate α ρMax r y ρ') ρ = -(α / ρMax) :=
  (hasDerivAt_phenotypeGrowthRate_snd α ρMax r y ρ).deriv

/-- Structural assumptions on the phenotype-density net growth rate `R(y, ρ)` on
`[0, Y] × [0, ∞)`: `0 < Y`, `0 < ρMax`, `R Y 0 = 0`, `R 0 ρMax = 0`, continuity in each
argument, and strictly negative partial derivatives on `(0, Y) × [0, ∞)`. -/
def IsGrowthRateAssumptions (Y ρMax : ℝ) (R : ℝ → ℝ → ℝ) : Prop :=
  0 < Y ∧ 0 < ρMax ∧ R Y 0 = 0 ∧ R 0 ρMax = 0 ∧
    (∀ ρ ∈ Set.Ici (0 : ℝ), ContinuousOn (fun y ↦ R y ρ) (Set.Icc 0 Y)) ∧
    (∀ y ∈ Set.Icc 0 Y, ContinuousOn (fun ρ ↦ R y ρ) (Set.Ici 0)) ∧
    ∀ y ∈ Set.Ioo 0 Y, ∀ ρ ∈ Set.Ici (0 : ℝ),
      DifferentiableWithinAt ℝ (fun ρ' ↦ R y ρ') (Set.Ici 0) ρ ∧
      derivWithin (fun ρ' ↦ R y ρ') (Set.Ici 0) ρ < 0 ∧
      DifferentiableAt ℝ (fun y' ↦ R y' ρ) y ∧
      deriv (fun y' ↦ R y' ρ) y < 0

/-- Definitional unfolding of `IsGrowthRateAssumptions`. -/
theorem isGrowthRateAssumptions_def (Y ρMax : ℝ) (R : ℝ → ℝ → ℝ) :
    IsGrowthRateAssumptions Y ρMax R ↔
      0 < Y ∧ 0 < ρMax ∧ R Y 0 = 0 ∧ R 0 ρMax = 0 ∧
        (∀ ρ ∈ Set.Ici (0 : ℝ), ContinuousOn (fun y ↦ R y ρ) (Set.Icc 0 Y)) ∧
        (∀ y ∈ Set.Icc 0 Y, ContinuousOn (fun ρ ↦ R y ρ) (Set.Ici 0)) ∧
        ∀ y ∈ Set.Ioo 0 Y, ∀ ρ ∈ Set.Ici (0 : ℝ),
          DifferentiableWithinAt ℝ (fun ρ' ↦ R y ρ') (Set.Ici 0) ρ ∧
          derivWithin (fun ρ' ↦ R y ρ') (Set.Ici 0) ρ < 0 ∧
          DifferentiableAt ℝ (fun y' ↦ R y' ρ) y ∧
          deriv (fun y' ↦ R y' ρ) y < 0 :=
  Iff.rfl

/-- Characterization of `IsGrowthRateAssumptions` for simplification and grinding. -/
@[simp, grind =]
theorem isGrowthRateAssumptions_iff (Y ρMax : ℝ) (R : ℝ → ℝ → ℝ) :
    IsGrowthRateAssumptions Y ρMax R ↔
      0 < Y ∧ 0 < ρMax ∧ R Y 0 = 0 ∧ R 0 ρMax = 0 ∧
        (∀ ρ ∈ Set.Ici (0 : ℝ), ContinuousOn (fun y ↦ R y ρ) (Set.Icc 0 Y)) ∧
        (∀ y ∈ Set.Icc 0 Y, ContinuousOn (fun ρ ↦ R y ρ) (Set.Ici 0)) ∧
        ∀ y ∈ Set.Ioo 0 Y, ∀ ρ ∈ Set.Ici (0 : ℝ),
          DifferentiableWithinAt ℝ (fun ρ' ↦ R y ρ') (Set.Ici 0) ρ ∧
          derivWithin (fun ρ' ↦ R y ρ') (Set.Ici 0) ρ < 0 ∧
          DifferentiableAt ℝ (fun y' ↦ R y' ρ) y ∧
          deriv (fun y' ↦ R y' ρ) y < 0 :=
  Iff.rfl

namespace IsGrowthRateAssumptions

/-- Positivity of the phenotype interval upper endpoint `Y`. -/
theorem pos_Y {Y ρMax : ℝ} {R : ℝ → ℝ → ℝ} (h : IsGrowthRateAssumptions Y ρMax R) : 0 < Y :=
  h.1

/-- Positivity of the critical carrying density `ρMax`. -/
theorem pos_rhoMax {Y ρMax : ℝ} {R : ℝ → ℝ → ℝ} (h : IsGrowthRateAssumptions Y ρMax R) :
    0 < ρMax :=
  h.2.1

/-- Boundary identity `R Y 0 = 0`. -/
theorem at_end_zero {Y ρMax : ℝ} {R : ℝ → ℝ → ℝ} (h : IsGrowthRateAssumptions Y ρMax R) :
    R Y 0 = 0 :=
  h.2.2.1

/-- Boundary identity `R 0 ρMax = 0`. -/
theorem at_zero_rhoMax {Y ρMax : ℝ} {R : ℝ → ℝ → ℝ} (h : IsGrowthRateAssumptions Y ρMax R) :
    R 0 ρMax = 0 :=
  h.2.2.2.1

/-- Continuity of `y ↦ R y ρ` on `[0, Y]` for each `ρ ≥ 0`. -/
theorem continuousOn_fst {Y ρMax : ℝ} {R : ℝ → ℝ → ℝ} (h : IsGrowthRateAssumptions Y ρMax R)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ici (0 : ℝ)) : ContinuousOn (fun y ↦ R y ρ) (Set.Icc 0 Y) :=
  h.2.2.2.2.1 ρ hρ

/-- Continuity of `ρ ↦ R y ρ` on `[0, ∞)` for each `y ∈ [0, Y]`. -/
theorem continuousOn_snd {Y ρMax : ℝ} {R : ℝ → ℝ → ℝ} (h : IsGrowthRateAssumptions Y ρMax R)
    {y : ℝ} (hy : y ∈ Set.Icc 0 Y) : ContinuousOn (fun ρ ↦ R y ρ) (Set.Ici 0) :=
  h.2.2.2.2.2.1 y hy

/-- Strict antitonicity of `y ↦ R y ρ` on `[0, Y]` for every `ρ ≥ 0`. -/
theorem strictAntiOn_fst {Y ρMax : ℝ} {R : ℝ → ℝ → ℝ} (h : IsGrowthRateAssumptions Y ρMax R)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ici (0 : ℝ)) : StrictAntiOn (fun y ↦ R y ρ) (Set.Icc 0 Y) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 Y) (h.continuousOn_fst hρ) fun y hy ↦ ?_
  rw [interior_Icc] at hy
  exact (h.2.2.2.2.2.2 y hy ρ hρ).2.2.2

/-- Strict antitonicity of `ρ ↦ R y ρ` on `[0, ∞)` for interior phenotypes `y ∈ (0, Y)`. -/
theorem strictAntiOn_snd_interior {Y ρMax : ℝ} {R : ℝ → ℝ → ℝ}
    (h : IsGrowthRateAssumptions Y ρMax R) {y : ℝ} (hy : y ∈ Set.Ioo 0 Y) :
    StrictAntiOn (fun ρ ↦ R y ρ) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (h.continuousOn_snd ⟨hy.1.le, hy.2.le⟩) fun ρ hρ ↦ ?_
  rw [interior_Ici] at hρ
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hρ)]
  exact (h.2.2.2.2.2.2 y hy ρ hρ.le).2.1

/-- Antitonicity of `ρ ↦ R y ρ` on `[0, ∞)` for all `y ∈ [0, Y]`, extended to the endpoints
`0` and `Y` by continuity in `y`. -/
theorem antitoneOn_snd {Y ρMax : ℝ} {R : ℝ → ℝ → ℝ} (h : IsGrowthRateAssumptions Y ρMax R)
    {y : ℝ} (hy : y ∈ Set.Icc 0 Y) : AntitoneOn (fun ρ ↦ R y ρ) (Set.Ici 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ h₁₂
  have hcl : y ∈ closure (Set.Ioo 0 Y) := by
    rw [closure_Ioo h.pos_Y.ne]
    exact hy
  have hne : (nhdsWithin y (Set.Ioo 0 Y)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hlim₁ : Filter.Tendsto (fun z ↦ R z ρ₁) (nhdsWithin y (Set.Ioo 0 Y)) (nhds (R y ρ₁)) :=
    ((h.continuousOn_fst hρ₁ y hy).mono Set.Ioo_subset_Icc_self).tendsto
  have hlim₂ : Filter.Tendsto (fun z ↦ R z ρ₂) (nhdsWithin y (Set.Ioo 0 Y)) (nhds (R y ρ₂)) :=
    ((h.continuousOn_fst hρ₂ y hy).mono Set.Ioo_subset_Icc_self).tendsto
  have hev : ∀ᶠ z in nhdsWithin y (Set.Ioo 0 Y), R z ρ₂ ≤ R z ρ₁ := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (h.strictAntiOn_snd_interior hz).antitoneOn hρ₁ hρ₂ h₁₂
  exact le_of_tendsto_of_tendsto hlim₂ hlim₁ hev

/-- Nonpositivity of `R y ρ` whenever `y ∈ [0, Y]` and `ρMax ≤ ρ` (growth inhibition above the
critical carrying capacity `ρMax`). -/
theorem nonpos_of_ge_rhoMax {Y ρMax : ℝ} {R : ℝ → ℝ → ℝ} (h : IsGrowthRateAssumptions Y ρMax R)
    {y ρ : ℝ} (hy : y ∈ Set.Icc 0 Y) (hρ : ρMax ≤ ρ) : R y ρ ≤ 0 := by
  have h1 : R y ρ ≤ R y ρMax :=
    h.antitoneOn_snd hy h.pos_rhoMax.le (h.pos_rhoMax.le.trans hρ) hρ
  have h2 : R y ρMax ≤ R 0 ρMax :=
    (h.strictAntiOn_fst h.pos_rhoMax.le).antitoneOn ⟨le_rfl, h.pos_Y.le⟩ hy hy.1
  exact h1.trans (h2.trans_eq h.at_zero_rhoMax)

end IsGrowthRateAssumptions

/-- Verifies that the separable growth rate `phenotypeGrowthRate α ρMax r` satisfies
`IsGrowthRateAssumptions Y ρMax` whenever `0 < α`, `0 < ρMax`, and `r` satisfies
`IsPhenotypeGrowthShape Y r`. -/
theorem phenotypeGrowthRate_satisfies_assumptions {Y α ρMax : ℝ} (hα : 0 < α) (hρMax : 0 < ρMax)
    {r : ℝ → ℝ} (hr : IsPhenotypeGrowthShape Y r) :
    IsGrowthRateAssumptions Y ρMax (phenotypeGrowthRate α ρMax r) := by
  refine ⟨hr.pos_Y, hρMax, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hr.at_end]
  · simp [hr.at_zero, hρMax.ne']
  · intro ρ _
    exact continuousOn_const.mul (hr.continuousOn.sub continuousOn_const)
  · intro y _
    exact continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.div_const ρMax))
  · intro y hy ρ hρ
    have hd_snd : HasDerivAt (fun ρ' ↦ phenotypeGrowthRate α ρMax r y ρ') (-(α / ρMax)) ρ :=
      hasDerivAt_phenotypeGrowthRate_snd α ρMax r y ρ
    have hu : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) ρ := uniqueDiffOn_Ici 0 ρ hρ
    have hd_fst : HasDerivAt (fun y' ↦ phenotypeGrowthRate α ρMax r y' ρ) (α * deriv r y) y :=
      hasDerivAt_phenotypeGrowthRate_fst α ρMax ρ (hr.differentiableAt hy).hasDerivAt
    refine ⟨hd_snd.hasDerivWithinAt.differentiableWithinAt, ?_, hd_fst.differentiableAt, ?_⟩
    · rw [hd_snd.hasDerivWithinAt.derivWithin hu]
      exact neg_lt_zero.mpr (div_pos hα hρMax)
    · rw [hd_fst.deriv]
      exact mul_neg_of_pos_of_neg hα (hr.deriv_neg hy)

/-- Matrix-degrading enzyme secretion rate assumption on `[0, Y]`: `0 < Y`, `0 < pMin`, `p` is
continuous on `[0, Y]`, `p 0 = pMin`, and `p` has a strictly positive derivative on `(0, Y)`. -/
def IsMdeSecretionRate (Y pMin : ℝ) (p : ℝ → ℝ) : Prop :=
  0 < Y ∧ 0 < pMin ∧ ContinuousOn p (Set.Icc 0 Y) ∧ p 0 = pMin ∧
    ∀ y ∈ Set.Ioo 0 Y, DifferentiableAt ℝ p y ∧ 0 < deriv p y

/-- Definitional unfolding of `IsMdeSecretionRate`. -/
theorem isMdeSecretionRate_def (Y pMin : ℝ) (p : ℝ → ℝ) :
    IsMdeSecretionRate Y pMin p ↔
      0 < Y ∧ 0 < pMin ∧ ContinuousOn p (Set.Icc 0 Y) ∧ p 0 = pMin ∧
        ∀ y ∈ Set.Ioo 0 Y, DifferentiableAt ℝ p y ∧ 0 < deriv p y :=
  Iff.rfl

/-- Characterization of `IsMdeSecretionRate` for simplification and grinding. -/
@[simp, grind =]
theorem isMdeSecretionRate_iff (Y pMin : ℝ) (p : ℝ → ℝ) :
    IsMdeSecretionRate Y pMin p ↔
      0 < Y ∧ 0 < pMin ∧ ContinuousOn p (Set.Icc 0 Y) ∧ p 0 = pMin ∧
        ∀ y ∈ Set.Ioo 0 Y, DifferentiableAt ℝ p y ∧ 0 < deriv p y :=
  Iff.rfl

namespace IsMdeSecretionRate

/-- Positivity of the phenotype interval upper endpoint `Y`. -/
theorem pos_Y {Y pMin : ℝ} {p : ℝ → ℝ} (h : IsMdeSecretionRate Y pMin p) : 0 < Y :=
  h.1

/-- Positivity of the minimal secretion rate `pMin`. -/
theorem pos_pMin {Y pMin : ℝ} {p : ℝ → ℝ} (h : IsMdeSecretionRate Y pMin p) : 0 < pMin :=
  h.2.1

/-- Continuity of `p` on `[0, Y]`. -/
theorem continuousOn {Y pMin : ℝ} {p : ℝ → ℝ} (h : IsMdeSecretionRate Y pMin p) :
    ContinuousOn p (Set.Icc 0 Y) :=
  h.2.2.1

/-- Boundary value `p 0 = pMin` at the fully epithelial phenotype. -/
theorem at_zero {Y pMin : ℝ} {p : ℝ → ℝ} (h : IsMdeSecretionRate Y pMin p) : p 0 = pMin :=
  h.2.2.2.1

/-- Differentiability of `p` on the open interval `(0, Y)`. -/
theorem differentiableAt {Y pMin : ℝ} {p : ℝ → ℝ} (h : IsMdeSecretionRate Y pMin p)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 Y) : DifferentiableAt ℝ p y :=
  (h.2.2.2.2 y hy).1

/-- Strict positivity of the derivative of `p` on `(0, Y)`. -/
theorem deriv_pos {Y pMin : ℝ} {p : ℝ → ℝ} (h : IsMdeSecretionRate Y pMin p)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 Y) : 0 < deriv p y :=
  (h.2.2.2.2 y hy).2

/-- Strict monotonicity of `p` on `[0, Y]`. -/
theorem strictMonoOn {Y pMin : ℝ} {p : ℝ → ℝ} (h : IsMdeSecretionRate Y pMin p) :
    StrictMonoOn p (Set.Icc 0 Y) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 Y) h.continuousOn fun y hy ↦
    h.deriv_pos (by simpa [interior_Icc] using hy)

/-- Strict positivity of `p` throughout `[0, Y]`. -/
theorem pos_of_mem_Icc {Y pMin : ℝ} {p : ℝ → ℝ} (h : IsMdeSecretionRate Y pMin p)
    {y : ℝ} (hy : y ∈ Set.Icc 0 Y) : 0 < p y := by
  have hle : p 0 ≤ p y := h.strictMonoOn.monotoneOn ⟨le_rfl, h.pos_Y.le⟩ hy hy.1
  rw [h.at_zero] at hle
  exact h.pos_pMin.trans_le hle

end IsMdeSecretionRate

/-- Continuum haptotaxis sensitivity coefficient `χ(y) = ν * μ(y)`. -/
def haptotaxisSensitivityCoeff (ν : ℝ) (μ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ν * μ y

/-- Definitional unfolding of `haptotaxisSensitivityCoeff`. -/
theorem haptotaxisSensitivityCoeff_def (ν : ℝ) (μ : ℝ → ℝ) :
    haptotaxisSensitivityCoeff ν μ = fun y ↦ ν * μ y := by
  rfl

/-- Pointwise evaluation formula for `haptotaxisSensitivityCoeff`. -/
@[simp, grind =]
theorem haptotaxisSensitivityCoeff_apply (ν : ℝ) (μ : ℝ → ℝ) (y : ℝ) :
    haptotaxisSensitivityCoeff ν μ y = ν * μ y := by
  rfl

/-- Positive scalar rescaling preserves `IsHaptotacticSensitivity`. -/
theorem IsHaptotacticSensitivity.smul_pos {Y ν : ℝ} {μ : ℝ → ℝ}
    (hμ : IsHaptotacticSensitivity Y μ) (hν : 0 < ν) :
    IsHaptotacticSensitivity Y (haptotaxisSensitivityCoeff ν μ) := by
  refine ⟨hμ.pos_Y, continuousOn_const.mul hμ.continuousOn, ?_, ?_⟩
  · simp [hμ.zero]
  · intro y hy
    have hy_mem : y ∈ Set.Icc 0 Y := ⟨hy.1.le, hy.2⟩
    have hu : UniqueDiffWithinAt ℝ (Set.Icc 0 Y) y := uniqueDiffOn_Icc hμ.pos_Y y hy_mem
    have hmul : HasDerivWithinAt (fun z ↦ haptotaxisSensitivityCoeff ν μ z)
        (ν * derivWithin μ (Set.Icc 0 Y) y) (Set.Icc 0 Y) y := by
      simpa [haptotaxisSensitivityCoeff_apply] using
        (hμ.differentiableWithinAt hy).hasDerivWithinAt.const_mul ν
    refine ⟨hmul.differentiableWithinAt, ?_⟩
    rw [hmul.derivWithin hu]
    exact mul_pos hν (hμ.derivWithin_pos hy)

end TradeOffAssumptions

/-! ### 2. Macroscopic PDE–ODE Systems -/

section MacroscopicSystems

/-- Classical solution predicate on `(0, ∞) × ℝ` for the homogeneous haptotaxis PDE–ODE system
in `(ρ, M, E)` with diffusion coefficients `D, D_M`, constant haptotaxis sensitivity `μ`, growth
rate `R_fn`, MDE secretion rate `γ`, MDE decay rate `κ_M`, and ECM degradation rate `κ_E`. Every
derivative in the system is guarded by `DifferentiableAt`. -/
def IsHomogHaptotaxisSolution (D μ D_M γ κ_M κ_E : ℝ) (R_fn : ℝ → ℝ)
    (ρ M E : ℝ → ℝ → ℝ) : Prop :=
  ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
    DifferentiableAt ℝ (fun s ↦ ρ s p.2) p.1 ∧
    DifferentiableAt ℝ (fun z ↦ ρ p.1 z) p.2 ∧
    DifferentiableAt ℝ (fun z ↦ E p.1 z) p.2 ∧
    DifferentiableAt ℝ (fun z ↦
      D * deriv (fun w ↦ ρ p.1 w) z - ρ p.1 z * μ * deriv (fun w ↦ E p.1 w) z) p.2 ∧
    DifferentiableAt ℝ (fun s ↦ M s p.2) p.1 ∧
    DifferentiableAt ℝ (fun z ↦ M p.1 z) p.2 ∧
    DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ M p.1 w) z) p.2 ∧
    DifferentiableAt ℝ (fun s ↦ E s p.2) p.1 ∧
    deriv (fun s ↦ ρ s p.2) p.1 -
      deriv (fun z ↦
        D * deriv (fun w ↦ ρ p.1 w) z - ρ p.1 z * μ * deriv (fun w ↦ E p.1 w) z) p.2 =
      R_fn (ρ p.1 p.2) * ρ p.1 p.2 ∧
    deriv (fun s ↦ M s p.2) p.1 -
      D_M * deriv (fun z ↦ deriv (fun w ↦ M p.1 w) z) p.2 =
      γ * ρ p.1 p.2 - κ_M * M p.1 p.2 ∧
    deriv (fun s ↦ E s p.2) p.1 = -κ_E * E p.1 p.2 * M p.1 p.2

/-- Definitional unfolding of `IsHomogHaptotaxisSolution`. -/
theorem isHomogHaptotaxisSolution_def (D μ D_M γ κ_M κ_E : ℝ) (R_fn : ℝ → ℝ)
    (ρ M E : ℝ → ℝ → ℝ) :
    IsHomogHaptotaxisSolution D μ D_M γ κ_M κ_E R_fn ρ M E ↔
      ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
        DifferentiableAt ℝ (fun s ↦ ρ s p.2) p.1 ∧
        DifferentiableAt ℝ (fun z ↦ ρ p.1 z) p.2 ∧
        DifferentiableAt ℝ (fun z ↦ E p.1 z) p.2 ∧
        DifferentiableAt ℝ (fun z ↦
          D * deriv (fun w ↦ ρ p.1 w) z - ρ p.1 z * μ * deriv (fun w ↦ E p.1 w) z) p.2 ∧
        DifferentiableAt ℝ (fun s ↦ M s p.2) p.1 ∧
        DifferentiableAt ℝ (fun z ↦ M p.1 z) p.2 ∧
        DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ M p.1 w) z) p.2 ∧
        DifferentiableAt ℝ (fun s ↦ E s p.2) p.1 ∧
        deriv (fun s ↦ ρ s p.2) p.1 -
          deriv (fun z ↦
            D * deriv (fun w ↦ ρ p.1 w) z - ρ p.1 z * μ * deriv (fun w ↦ E p.1 w) z) p.2 =
          R_fn (ρ p.1 p.2) * ρ p.1 p.2 ∧
        deriv (fun s ↦ M s p.2) p.1 -
          D_M * deriv (fun z ↦ deriv (fun w ↦ M p.1 w) z) p.2 =
          γ * ρ p.1 p.2 - κ_M * M p.1 p.2 ∧
        deriv (fun s ↦ E s p.2) p.1 = -κ_E * E p.1 p.2 * M p.1 p.2 :=
  Iff.rfl

/-- Characterization of `IsHomogHaptotaxisSolution`. -/
theorem isHomogHaptotaxisSolution_iff (D μ D_M γ κ_M κ_E : ℝ) (R_fn : ℝ → ℝ)
    (ρ M E : ℝ → ℝ → ℝ) :
    IsHomogHaptotaxisSolution D μ D_M γ κ_M κ_E R_fn ρ M E ↔
      ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
        DifferentiableAt ℝ (fun s ↦ ρ s p.2) p.1 ∧
        DifferentiableAt ℝ (fun z ↦ ρ p.1 z) p.2 ∧
        DifferentiableAt ℝ (fun z ↦ E p.1 z) p.2 ∧
        DifferentiableAt ℝ (fun z ↦
          D * deriv (fun w ↦ ρ p.1 w) z - ρ p.1 z * μ * deriv (fun w ↦ E p.1 w) z) p.2 ∧
        DifferentiableAt ℝ (fun s ↦ M s p.2) p.1 ∧
        DifferentiableAt ℝ (fun z ↦ M p.1 z) p.2 ∧
        DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ M p.1 w) z) p.2 ∧
        DifferentiableAt ℝ (fun s ↦ E s p.2) p.1 ∧
        deriv (fun s ↦ ρ s p.2) p.1 -
          deriv (fun z ↦
            D * deriv (fun w ↦ ρ p.1 w) z - ρ p.1 z * μ * deriv (fun w ↦ E p.1 w) z) p.2 =
          R_fn (ρ p.1 p.2) * ρ p.1 p.2 ∧
        deriv (fun s ↦ M s p.2) p.1 -
          D_M * deriv (fun z ↦ deriv (fun w ↦ M p.1 w) z) p.2 =
          γ * ρ p.1 p.2 - κ_M * M p.1 p.2 ∧
        deriv (fun s ↦ E s p.2) p.1 = -κ_E * E p.1 p.2 * M p.1 p.2 :=
  Iff.rfl

/-- Classical solution predicate on `(0, ∞) × ℝ × (0, Y)` for the phenotype-structured continuum
haptotaxis PIDE–ODE system in `(n, ρ, M, E)` with phenotype bound `Y > 0`, spatial motility `D`,
phenotypic diffusion rate `lam`, MDE diffusivity `D_M`, MDE decay rate `κ_M`, ECM degradation rate
`κ_E`, haptotaxis sensitivity `χ`, MDE secretion rate `p`, and net growth rate `R`. Guards `0 < Y`,
interval integrability on `[0, Y]`, and `DifferentiableAt` for every derivative. -/
def IsContinuumHaptotaxisSolution (Y D lam D_M κ_M κ_E : ℝ) (χ p : ℝ → ℝ)
    (R : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ → ℝ) (ρ M E : ℝ → ℝ → ℝ) : Prop :=
  0 < Y ∧
    (∀ t > 0, ∀ x : ℝ,
      IntervalIntegrable (fun y ↦ n t x y) volume 0 Y ∧
      IntervalIntegrable (fun y ↦ p y * n t x y) volume 0 Y ∧
      ρ t x = (∫ y in (0 : ℝ)..Y, n t x y) ∧
      DifferentiableAt ℝ (fun s ↦ M s x) t ∧
      DifferentiableAt ℝ (fun z ↦ M t z) x ∧
      DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ M t w) z) x ∧
      DifferentiableAt ℝ (fun s ↦ E s x) t ∧
      DifferentiableAt ℝ (fun z ↦ E t z) x ∧
      deriv (fun s ↦ M s x) t -
        D_M * deriv (fun z ↦ deriv (fun w ↦ M t w) z) x =
        (∫ y in (0 : ℝ)..Y, p y * n t x y) - κ_M * M t x ∧
      deriv (fun s ↦ E s x) t = -κ_E * E t x * M t x) ∧
    (∀ t > 0, ∀ x : ℝ, ∀ y ∈ Set.Ioo 0 Y,
      DifferentiableAt ℝ (fun s ↦ n s x y) t ∧
      DifferentiableAt ℝ (fun z ↦ n t z y) x ∧
      DifferentiableAt ℝ (fun z ↦
        D * deriv (fun w ↦ n t w y) z - n t z y * χ y * deriv (fun w ↦ E t w) z) x ∧
      DifferentiableAt ℝ (fun v ↦ n t x v) y ∧
      DifferentiableAt ℝ (fun v ↦ deriv (fun u ↦ n t x u) v) y ∧
      deriv (fun s ↦ n s x y) t -
        deriv (fun z ↦
          D * deriv (fun w ↦ n t w y) z - n t z y * χ y * deriv (fun w ↦ E t w) z) x =
        R y (ρ t x) * n t x y + lam * deriv (fun v ↦ deriv (fun u ↦ n t x u) v) y)

/-- Definitional unfolding of `IsContinuumHaptotaxisSolution`. -/
theorem isContinuumHaptotaxisSolution_def (Y D lam D_M κ_M κ_E : ℝ) (χ p : ℝ → ℝ)
    (R : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ → ℝ) (ρ M E : ℝ → ℝ → ℝ) :
    IsContinuumHaptotaxisSolution Y D lam D_M κ_M κ_E χ p R n ρ M E ↔
      0 < Y ∧
        (∀ t > 0, ∀ x : ℝ,
          IntervalIntegrable (fun y ↦ n t x y) volume 0 Y ∧
          IntervalIntegrable (fun y ↦ p y * n t x y) volume 0 Y ∧
          ρ t x = (∫ y in (0 : ℝ)..Y, n t x y) ∧
          DifferentiableAt ℝ (fun s ↦ M s x) t ∧
          DifferentiableAt ℝ (fun z ↦ M t z) x ∧
          DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ M t w) z) x ∧
          DifferentiableAt ℝ (fun s ↦ E s x) t ∧
          DifferentiableAt ℝ (fun z ↦ E t z) x ∧
          deriv (fun s ↦ M s x) t -
            D_M * deriv (fun z ↦ deriv (fun w ↦ M t w) z) x =
            (∫ y in (0 : ℝ)..Y, p y * n t x y) - κ_M * M t x ∧
          deriv (fun s ↦ E s x) t = -κ_E * E t x * M t x) ∧
        (∀ t > 0, ∀ x : ℝ, ∀ y ∈ Set.Ioo 0 Y,
          DifferentiableAt ℝ (fun s ↦ n s x y) t ∧
          DifferentiableAt ℝ (fun z ↦ n t z y) x ∧
          DifferentiableAt ℝ (fun z ↦
            D * deriv (fun w ↦ n t w y) z - n t z y * χ y * deriv (fun w ↦ E t w) z) x ∧
          DifferentiableAt ℝ (fun v ↦ n t x v) y ∧
          DifferentiableAt ℝ (fun v ↦ deriv (fun u ↦ n t x u) v) y ∧
          deriv (fun s ↦ n s x y) t -
            deriv (fun z ↦
              D * deriv (fun w ↦ n t w y) z - n t z y * χ y * deriv (fun w ↦ E t w) z) x =
            R y (ρ t x) * n t x y + lam * deriv (fun v ↦ deriv (fun u ↦ n t x u) v) y) :=
  Iff.rfl

/-- Characterization of `IsContinuumHaptotaxisSolution`. -/
theorem isContinuumHaptotaxisSolution_iff (Y D lam D_M κ_M κ_E : ℝ) (χ p : ℝ → ℝ)
    (R : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ → ℝ) (ρ M E : ℝ → ℝ → ℝ) :
    IsContinuumHaptotaxisSolution Y D lam D_M κ_M κ_E χ p R n ρ M E ↔
      0 < Y ∧
        (∀ t > 0, ∀ x : ℝ,
          IntervalIntegrable (fun y ↦ n t x y) volume 0 Y ∧
          IntervalIntegrable (fun y ↦ p y * n t x y) volume 0 Y ∧
          ρ t x = (∫ y in (0 : ℝ)..Y, n t x y) ∧
          DifferentiableAt ℝ (fun s ↦ M s x) t ∧
          DifferentiableAt ℝ (fun z ↦ M t z) x ∧
          DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ M t w) z) x ∧
          DifferentiableAt ℝ (fun s ↦ E s x) t ∧
          DifferentiableAt ℝ (fun z ↦ E t z) x ∧
          deriv (fun s ↦ M s x) t -
            D_M * deriv (fun z ↦ deriv (fun w ↦ M t w) z) x =
            (∫ y in (0 : ℝ)..Y, p y * n t x y) - κ_M * M t x ∧
          deriv (fun s ↦ E s x) t = -κ_E * E t x * M t x) ∧
        (∀ t > 0, ∀ x : ℝ, ∀ y ∈ Set.Ioo 0 Y,
          DifferentiableAt ℝ (fun s ↦ n s x y) t ∧
          DifferentiableAt ℝ (fun z ↦ n t z y) x ∧
          DifferentiableAt ℝ (fun z ↦
            D * deriv (fun w ↦ n t w y) z - n t z y * χ y * deriv (fun w ↦ E t w) z) x ∧
          DifferentiableAt ℝ (fun v ↦ n t x v) y ∧
          DifferentiableAt ℝ (fun v ↦ deriv (fun u ↦ n t x u) v) y ∧
          deriv (fun s ↦ n s x y) t -
            deriv (fun z ↦
              D * deriv (fun w ↦ n t w y) z - n t z y * χ y * deriv (fun w ↦ E t w) z) x =
            R y (ρ t x) * n t x y + lam * deriv (fun v ↦ deriv (fun u ↦ n t x u) v) y) :=
  Iff.rfl

/-- Zero-flux (homogeneous Neumann) boundary conditions in the phenotype variable at `y = 0` and
`y = Y` within `[0, Y]` for all `t > 0` and `x ∈ ℝ`. -/
def IsContinuumZeroFluxBC (Y : ℝ) (n : ℝ → ℝ → ℝ → ℝ) : Prop :=
  0 < Y ∧ ∀ t > 0, ∀ x : ℝ,
    HasDerivWithinAt (fun y ↦ n t x y) 0 (Set.Icc 0 Y) 0 ∧
    HasDerivWithinAt (fun y ↦ n t x y) 0 (Set.Icc 0 Y) Y

/-- Definitional unfolding of `IsContinuumZeroFluxBC`. -/
theorem isContinuumZeroFluxBC_def (Y : ℝ) (n : ℝ → ℝ → ℝ → ℝ) :
    IsContinuumZeroFluxBC Y n ↔
      0 < Y ∧ ∀ t > 0, ∀ x : ℝ,
        HasDerivWithinAt (fun y ↦ n t x y) 0 (Set.Icc 0 Y) 0 ∧
        HasDerivWithinAt (fun y ↦ n t x y) 0 (Set.Icc 0 Y) Y :=
  Iff.rfl

/-- Characterization of `IsContinuumZeroFluxBC`. -/
theorem isContinuumZeroFluxBC_iff (Y : ℝ) (n : ℝ → ℝ → ℝ → ℝ) :
    IsContinuumZeroFluxBC Y n ↔
      0 < Y ∧ ∀ t > 0, ∀ x : ℝ,
        HasDerivWithinAt (fun y ↦ n t x y) 0 (Set.Icc 0 Y) 0 ∧
        HasDerivWithinAt (fun y ↦ n t x y) 0 (Set.Icc 0 Y) Y :=
  Iff.rfl

/-- Initial density and ECM upper bounds at `t = 0`: `0 < Y`, `0 < ρMax`, `0 < EMax`,
`∫ y in 0..Y, n 0 x y ≤ ρMax`, and `E 0 x ≤ EMax` for all `x ∈ ℝ`. -/
def IsContinuumInitialBounds (Y ρMax EMax : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ) : Prop :=
  0 < Y ∧ 0 < ρMax ∧ 0 < EMax ∧
    (∀ x : ℝ, IntervalIntegrable (fun y ↦ n 0 x y) volume 0 Y ∧
      (∫ y in (0 : ℝ)..Y, n 0 x y) ≤ ρMax) ∧
    ∀ x : ℝ, E 0 x ≤ EMax

/-- Definitional unfolding of `IsContinuumInitialBounds`. -/
theorem isContinuumInitialBounds_def (Y ρMax EMax : ℝ) (n : ℝ → ℝ → ℝ → ℝ)
    (E : ℝ → ℝ → ℝ) :
    IsContinuumInitialBounds Y ρMax EMax n E ↔
      0 < Y ∧ 0 < ρMax ∧ 0 < EMax ∧
        (∀ x : ℝ, IntervalIntegrable (fun y ↦ n 0 x y) volume 0 Y ∧
          (∫ y in (0 : ℝ)..Y, n 0 x y) ≤ ρMax) ∧
        ∀ x : ℝ, E 0 x ≤ EMax :=
  Iff.rfl

/-- Characterization of `IsContinuumInitialBounds`. -/
theorem isContinuumInitialBounds_iff (Y ρMax EMax : ℝ) (n : ℝ → ℝ → ℝ → ℝ)
    (E : ℝ → ℝ → ℝ) :
    IsContinuumInitialBounds Y ρMax EMax n E ↔
      0 < Y ∧ 0 < ρMax ∧ 0 < EMax ∧
        (∀ x : ℝ, IntervalIntegrable (fun y ↦ n 0 x y) volume 0 Y ∧
          (∫ y in (0 : ℝ)..Y, n 0 x y) ≤ ρMax) ∧
        ∀ x : ℝ, E 0 x ≤ EMax :=
  Iff.rfl

/-- Classical solution predicate on `(0, ∞) × ℝ × (0, Y)` for the `ε`-rescaled phenotype-structured
continuum haptotaxis PIDE–ODE system in `(nε, ρε, Mε, Eε)`. Guards `0 < ε`, `0 < Y`, interval
integrability on `[0, Y]`, and `DifferentiableAt` for every derivative. -/
def IsRescaledHaptotaxisSolution (ε Y κ_M κ_E : ℝ) (μ p : ℝ → ℝ) (R : ℝ → ℝ → ℝ)
    (nε : ℝ → ℝ → ℝ → ℝ) (ρε Mε Eε : ℝ → ℝ → ℝ) : Prop :=
  0 < ε ∧ 0 < Y ∧
    (∀ t > 0, ∀ x : ℝ,
      IntervalIntegrable (fun y ↦ nε t x y) volume 0 Y ∧
      IntervalIntegrable (fun y ↦ p y * nε t x y) volume 0 Y ∧
      ρε t x = (∫ y in (0 : ℝ)..Y, nε t x y) ∧
      DifferentiableAt ℝ (fun s ↦ Mε s x) t ∧
      DifferentiableAt ℝ (fun z ↦ Mε t z) x ∧
      DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ Mε t w) z) x ∧
      DifferentiableAt ℝ (fun s ↦ Eε s x) t ∧
      DifferentiableAt ℝ (fun z ↦ Eε t z) x ∧
      ε * deriv (fun s ↦ Mε s x) t -
        ε * deriv (fun z ↦ deriv (fun w ↦ Mε t w) z) x =
        (∫ y in (0 : ℝ)..Y, p y * nε t x y) - κ_M * Mε t x ∧
      ε * deriv (fun s ↦ Eε s x) t = -κ_E * Eε t x * Mε t x) ∧
    (∀ t > 0, ∀ x : ℝ, ∀ y ∈ Set.Ioo 0 Y,
      DifferentiableAt ℝ (fun s ↦ nε s x y) t ∧
      DifferentiableAt ℝ (fun z ↦ nε t z y) x ∧
      DifferentiableAt ℝ (fun z ↦
        ε * deriv (fun w ↦ nε t w y) z - nε t z y * μ y * deriv (fun w ↦ Eε t w) z) x ∧
      DifferentiableAt ℝ (fun v ↦ nε t x v) y ∧
      DifferentiableAt ℝ (fun v ↦ deriv (fun u ↦ nε t x u) v) y ∧
      ε * deriv (fun s ↦ nε s x y) t -
        ε * deriv (fun z ↦
          ε * deriv (fun w ↦ nε t w y) z - nε t z y * μ y * deriv (fun w ↦ Eε t w) z) x =
        R y (ρε t x) * nε t x y + ε ^ 2 * deriv (fun v ↦ deriv (fun u ↦ nε t x u) v) y)

/-- Definitional unfolding of `IsRescaledHaptotaxisSolution`. -/
theorem isRescaledHaptotaxisSolution_def (ε Y κ_M κ_E : ℝ) (μ p : ℝ → ℝ) (R : ℝ → ℝ → ℝ)
    (nε : ℝ → ℝ → ℝ → ℝ) (ρε Mε Eε : ℝ → ℝ → ℝ) :
    IsRescaledHaptotaxisSolution ε Y κ_M κ_E μ p R nε ρε Mε Eε ↔
      0 < ε ∧ 0 < Y ∧
        (∀ t > 0, ∀ x : ℝ,
          IntervalIntegrable (fun y ↦ nε t x y) volume 0 Y ∧
          IntervalIntegrable (fun y ↦ p y * nε t x y) volume 0 Y ∧
          ρε t x = (∫ y in (0 : ℝ)..Y, nε t x y) ∧
          DifferentiableAt ℝ (fun s ↦ Mε s x) t ∧
          DifferentiableAt ℝ (fun z ↦ Mε t z) x ∧
          DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ Mε t w) z) x ∧
          DifferentiableAt ℝ (fun s ↦ Eε s x) t ∧
          DifferentiableAt ℝ (fun z ↦ Eε t z) x ∧
          ε * deriv (fun s ↦ Mε s x) t -
            ε * deriv (fun z ↦ deriv (fun w ↦ Mε t w) z) x =
            (∫ y in (0 : ℝ)..Y, p y * nε t x y) - κ_M * Mε t x ∧
          ε * deriv (fun s ↦ Eε s x) t = -κ_E * Eε t x * Mε t x) ∧
        (∀ t > 0, ∀ x : ℝ, ∀ y ∈ Set.Ioo 0 Y,
          DifferentiableAt ℝ (fun s ↦ nε s x y) t ∧
          DifferentiableAt ℝ (fun z ↦ nε t z y) x ∧
          DifferentiableAt ℝ (fun z ↦
            ε * deriv (fun w ↦ nε t w y) z - nε t z y * μ y * deriv (fun w ↦ Eε t w) z) x ∧
          DifferentiableAt ℝ (fun v ↦ nε t x v) y ∧
          DifferentiableAt ℝ (fun v ↦ deriv (fun u ↦ nε t x u) v) y ∧
          ε * deriv (fun s ↦ nε s x y) t -
            ε * deriv (fun z ↦
              ε * deriv (fun w ↦ nε t w y) z - nε t z y * μ y * deriv (fun w ↦ Eε t w) z) x =
            R y (ρε t x) * nε t x y + ε ^ 2 * deriv (fun v ↦ deriv (fun u ↦ nε t x u) v) y) :=
  Iff.rfl

/-- Characterization of `IsRescaledHaptotaxisSolution`. -/
theorem isRescaledHaptotaxisSolution_iff (ε Y κ_M κ_E : ℝ) (μ p : ℝ → ℝ) (R : ℝ → ℝ → ℝ)
    (nε : ℝ → ℝ → ℝ → ℝ) (ρε Mε Eε : ℝ → ℝ → ℝ) :
    IsRescaledHaptotaxisSolution ε Y κ_M κ_E μ p R nε ρε Mε Eε ↔
      0 < ε ∧ 0 < Y ∧
        (∀ t > 0, ∀ x : ℝ,
          IntervalIntegrable (fun y ↦ nε t x y) volume 0 Y ∧
          IntervalIntegrable (fun y ↦ p y * nε t x y) volume 0 Y ∧
          ρε t x = (∫ y in (0 : ℝ)..Y, nε t x y) ∧
          DifferentiableAt ℝ (fun s ↦ Mε s x) t ∧
          DifferentiableAt ℝ (fun z ↦ Mε t z) x ∧
          DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ Mε t w) z) x ∧
          DifferentiableAt ℝ (fun s ↦ Eε s x) t ∧
          DifferentiableAt ℝ (fun z ↦ Eε t z) x ∧
          ε * deriv (fun s ↦ Mε s x) t -
            ε * deriv (fun z ↦ deriv (fun w ↦ Mε t w) z) x =
            (∫ y in (0 : ℝ)..Y, p y * nε t x y) - κ_M * Mε t x ∧
          ε * deriv (fun s ↦ Eε s x) t = -κ_E * Eε t x * Mε t x) ∧
        (∀ t > 0, ∀ x : ℝ, ∀ y ∈ Set.Ioo 0 Y,
          DifferentiableAt ℝ (fun s ↦ nε s x y) t ∧
          DifferentiableAt ℝ (fun z ↦ nε t z y) x ∧
          DifferentiableAt ℝ (fun z ↦
            ε * deriv (fun w ↦ nε t w y) z - nε t z y * μ y * deriv (fun w ↦ Eε t w) z) x ∧
          DifferentiableAt ℝ (fun v ↦ nε t x v) y ∧
          DifferentiableAt ℝ (fun v ↦ deriv (fun u ↦ nε t x u) v) y ∧
          ε * deriv (fun s ↦ nε s x y) t -
            ε * deriv (fun z ↦
              ε * deriv (fun w ↦ nε t w y) z - nε t z y * μ y * deriv (fun w ↦ Eε t w) z) x =
            R y (ρε t x) * nε t x y + ε ^ 2 * deriv (fun v ↦ deriv (fun u ↦ nε t x u) v) y) :=
  Iff.rfl

end MacroscopicSystems

/-! ### 3. Structural Theorems and Intended-Domain Witnesses -/

section StructuralTheorems

private lemma differentiableAt_comp_div_const_iff {ε t : ℝ} (hε : 0 < ε) {f : ℝ → ℝ} :
    DifferentiableAt ℝ (fun s ↦ f (s / ε)) t ↔ DifferentiableAt ℝ f (t / ε) := by
  constructor
  · intro h
    rw [show t = ε * (t / ε) from (mul_div_cancel₀ t hε.ne').symm] at h
    have hcomp : DifferentiableAt ℝ (fun u ↦ f ((ε * u) / ε)) (t / ε) :=
      h.comp (t / ε) ((differentiableAt_id).const_mul ε)
    simpa [mul_div_cancel_left₀ _ hε.ne'] using hcomp
  · intro h
    exact h.comp t ((differentiableAt_id).div_const ε)

private lemma mul_deriv_comp_div_const {ε t : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (t / ε)) :
    ε * deriv (fun s ↦ f (s / ε)) t = deriv f (t / ε) := by
  have hd : HasDerivAt (fun s ↦ f (s / ε)) (deriv f (t / ε) * (1 / ε)) t :=
    hf.hasDerivAt.comp t ((hasDerivAt_id t).div_const ε)
  rw [hd.deriv]
  field_simp [hε.ne']

private lemma differentiableAt_const_mul_iff {ε x : ℝ} (hε : 0 < ε) {g : ℝ → ℝ} :
    DifferentiableAt ℝ (fun z ↦ ε * g z) x ↔ DifferentiableAt ℝ g x := by
  constructor
  · intro h
    simpa [inv_mul_cancel_left₀ hε.ne'] using h.const_mul ε⁻¹
  · intro h
    exact h.const_mul ε

/-- Exact equivalence between the continuum haptotaxis model with asymptotic parameter scaling
`D = ε^2`, `lam = ε^2`, `D_M = ε`, `χ = haptotaxisSensitivityCoeff ε μ` and the time-rescaled
system `(n(t/ε, x, y), ρ(t/ε, x), M(t/ε, x), E(t/ε, x))` solving
`IsRescaledHaptotaxisSolution` for `0 < ε`. -/
theorem isContinuumHaptotaxisSolution_iff_isRescaledHaptotaxisSolution
    {ε Y κ_M κ_E : ℝ} (hε : 0 < ε) {μ p : ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    {n : ℝ → ℝ → ℝ → ℝ} {ρ M E : ℝ → ℝ → ℝ} :
    IsContinuumHaptotaxisSolution Y (ε ^ 2) (ε ^ 2) ε κ_M κ_E
        (haptotaxisSensitivityCoeff ε μ) p R n ρ M E ↔
      IsRescaledHaptotaxisSolution ε Y κ_M κ_E μ p R
        (fun t x y ↦ n (t / ε) x y) (fun t x ↦ ρ (t / ε) x)
        (fun t x ↦ M (t / ε) x) (fun t x ↦ E (t / ε) x) := by
  have hflux_eq : ∀ s y,
      (fun z ↦ ε ^ 2 * deriv (fun w ↦ n s w y) z -
        n s z y * haptotaxisSensitivityCoeff ε μ y * deriv (fun w ↦ E s w) z) =
      (fun z ↦ ε * (ε * deriv (fun w ↦ n s w y) z -
        n s z y * μ y * deriv (fun w ↦ E s w) z)) := fun s y ↦ by
    funext z
    simp [haptotaxisSensitivityCoeff_apply]
    ring
  constructor
  · rintro ⟨hY, hME, hn⟩
    refine ⟨hε, hY, ?_, ?_⟩
    · intro t ht x
      obtain ⟨hnI, hpnI, hρ_eq, hMt, hMx, hMxx, hEt, hEx, hM_pde, hE_ode⟩ :=
        hME (t / ε) (div_pos ht hε) x
      refine ⟨hnI, hpnI, hρ_eq,
        (differentiableAt_comp_div_const_iff hε).2 hMt, hMx, hMxx,
        (differentiableAt_comp_div_const_iff hε).2 hEt, hEx, ?_, ?_⟩
      · rw [mul_deriv_comp_div_const hε hMt]
        exact hM_pde
      · rw [mul_deriv_comp_div_const hε hEt]
        exact hE_ode
    · intro t ht x y hy
      obtain ⟨hnt, hnx, hflux, hny, hnyy, hn_pde⟩ := hn (t / ε) (div_pos ht hε) x y hy
      rw [hflux_eq (t / ε) y] at hflux hn_pde
      have hflux' : DifferentiableAt ℝ
          (fun z ↦ ε * deriv (fun w ↦ n (t / ε) w y) z -
            n (t / ε) z y * μ y * deriv (fun w ↦ E (t / ε) w) z) x :=
        (differentiableAt_const_mul_iff hε).1 hflux
      refine ⟨(differentiableAt_comp_div_const_iff hε).2 hnt, hnx, hflux', hny, hnyy, ?_⟩
      rw [mul_deriv_comp_div_const hε hnt]
      simpa [deriv_const_mul_field] using hn_pde
  · rintro ⟨_, hY, hME, hn⟩
    refine ⟨hY, ?_, ?_⟩
    · intro s hs x
      have hs_eq : (ε * s) / ε = s := mul_div_cancel_left₀ s hε.ne'
      obtain ⟨hnI, hpnI, hρ_eq, hMt, hMx, hMxx, hEt, hEx, hM_pde, hE_ode⟩ :=
        hME (ε * s) (mul_pos hε hs) x
      dsimp only at hMt hEt
      have hMt' : DifferentiableAt ℝ (fun u ↦ M u x) s := by
        simpa [hs_eq] using
          (differentiableAt_comp_div_const_iff (f := fun u ↦ M u x) hε).1 hMt
      have hEt' : DifferentiableAt ℝ (fun u ↦ E u x) s := by
        simpa [hs_eq] using
          (differentiableAt_comp_div_const_iff (f := fun u ↦ E u x) hε).1 hEt
      have hM_eq : ε * deriv (fun u ↦ M (u / ε) x) (ε * s) = deriv (fun u ↦ M u x) s := by
        simpa [hs_eq] using
          mul_deriv_comp_div_const hε (t := ε * s) (by simpa [hs_eq] using hMt')
      have hE_eq : ε * deriv (fun u ↦ E (u / ε) x) (ε * s) = deriv (fun u ↦ E u x) s := by
        simpa [hs_eq] using
          mul_deriv_comp_div_const hε (t := ε * s) (by simpa [hs_eq] using hEt')
      simp only [hs_eq] at hnI hpnI hρ_eq hMx hMxx hEx hM_pde hE_ode
      rw [hM_eq] at hM_pde
      rw [hE_eq] at hE_ode
      exact ⟨hnI, hpnI, hρ_eq, hMt', hMx, hMxx, hEt', hEx, hM_pde, hE_ode⟩
    · intro s hs x y hy
      have hs_eq : (ε * s) / ε = s := mul_div_cancel_left₀ s hε.ne'
      obtain ⟨hnt, hnx, hflux, hny, hnyy, hn_pde⟩ := hn (ε * s) (mul_pos hε hs) x y hy
      dsimp only at hnt
      have hnt' : DifferentiableAt ℝ (fun u ↦ n u x y) s := by
        simpa [hs_eq] using
          (differentiableAt_comp_div_const_iff (f := fun u ↦ n u x y) hε).1 hnt
      have hn_eq : ε * deriv (fun u ↦ n (u / ε) x y) (ε * s) = deriv (fun u ↦ n u x y) s := by
        simpa [hs_eq] using
          mul_deriv_comp_div_const hε (t := ε * s) (by simpa [hs_eq] using hnt')
      simp only [hs_eq] at hnx hflux hny hnyy hn_pde
      rw [hn_eq] at hn_pde
      refine ⟨hnt', hnx, ?_, hny, hnyy, ?_⟩
      · rw [hflux_eq s y]
        exact (differentiableAt_const_mul_iff hε).2 hflux
      · rw [hflux_eq s y]
        simpa [deriv_const_mul_field] using hn_pde

private lemma slice_fst_fderiv_eq_deriv {G : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 G U) {x₀ y : ℝ} (hmem : (x₀, y) ∈ U) :
    fderiv ℝ G (x₀, y) (1, 0) = deriv (fun z ↦ G (z, y)) x₀ := by
  have hd : HasFDerivAt G (fderiv ℝ G (x₀, y)) (x₀, y) :=
    ((hG.differentiableOn one_ne_zero (x₀, y) hmem).differentiableAt
      (hU.mem_nhds hmem)).hasFDerivAt
  have hcurve : HasDerivAt (fun z ↦ G (z, y)) (fderiv ℝ G (x₀, y) (1, 0)) x₀ :=
    hd.comp_hasDerivAt x₀ ((hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ y))
  exact hcurve.deriv.symm

/-- Homogenization reduction from the phenotype-structured continuum model
`IsContinuumHaptotaxisSolution` with `y`-independent coefficients (`χ _ = μ₀`, `p _ = γ`,
`R _ ρVal = R_fn ρVal`) and zero-flux phenotype boundary conditions `IsContinuumZeroFluxBC` to
the homogeneous macroscopic system `IsHomogHaptotaxisSolution`, assuming joint `C¹` regularity in
`(t, y)`, joint `C²` regularity in `(x, y)` on an open strip containing `ℝ × [0, Y]`, and `C²`
spatial regularity in `E`. -/
theorem homog_reduction_of_isContinuumHaptotaxisSolution
    {Y D lam D_M κ_M κ_E μ₀ γ : ℝ} {χ p : ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    {R_fn : ℝ → ℝ} {n : ℝ → ℝ → ℝ → ℝ} {ρ M E : ℝ → ℝ → ℝ}
    (hsol : IsContinuumHaptotaxisSolution Y D lam D_M κ_M κ_E χ p R n ρ M E)
    (hbc : IsContinuumZeroFluxBC Y n)
    (hχ : ∀ y, χ y = μ₀)
    (hp : ∀ y, p y = γ)
    (hR : ∀ y ρVal, R y ρVal = R_fn ρVal)
    (hn_ty : ∀ x : ℝ, ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      Set.Ioi (0 : ℝ) ×ˢ Set.Icc 0 Y ⊆ U ∧
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ n q.1 x q.2) U)
    (hn_xy : ∀ t > 0, ∃ V : Set (ℝ × ℝ), IsOpen V ∧
      Set.univ ×ˢ Set.Icc 0 Y ⊆ V ∧
      ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ n t q.1 q.2) V)
    (hE_x : ∀ t > 0, ContDiff ℝ 2 (E t)) :
    IsHomogHaptotaxisSolution D μ₀ D_M γ κ_M κ_E R_fn ρ M E := by
  rcases hsol with ⟨hY, hME, hn_eq⟩
  rcases hbc with ⟨_, hbc⟩
  intro q hq
  rcases q with ⟨t, x⟩
  have ht : 0 < t := hq.1
  obtain ⟨hnI, _, hρ_eq, hMt, hMx, hMxx, hEt, hEx, hM_pde, hE_ode⟩ := hME t ht x
  -- Time derivative of `ρ` via `TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn`
  obtain ⟨U, hU, hUsub, hG⟩ := hn_ty x
  set G : ℝ × ℝ → ℝ := fun q ↦ n q.1 x q.2
  have hsub_t : {t} ×ˢ Set.uIcc (0 : ℝ) Y ⊆ U := by
    intro w hw
    rw [Set.uIcc_of_le hY.le] at hw
    have hwt : w.1 = t := Set.mem_singleton_iff.mp hw.1
    exact hUsub ⟨hwt ▸ ht, hw.2⟩
  obtain ⟨hGt_int, hGt_deriv⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU hG hsub_t
  have hρ_ev_t : (fun s ↦ ρ s x) =ᶠ[nhds t] fun s ↦ ∫ y in (0 : ℝ)..Y, G (s, y) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hME s hs x).2.2.1
  have hρt_hasDeriv : HasDerivAt (fun s ↦ ρ s x)
      (∫ y in (0 : ℝ)..Y, fderiv ℝ G (t, y) (1, 0)) t :=
    hGt_deriv.congr_of_eventuallyEq hρ_ev_t
  -- Spatial derivative of `ρ` and macroscopic flux via joint `(x, y)` `C²` regularity
  obtain ⟨V, hV, hVsub, hF⟩ := hn_xy t ht
  set F : ℝ × ℝ → ℝ := fun q ↦ n t q.1 q.2
  have hF1 : ContDiffOn ℝ 1 F V := hF.of_le (by norm_num)
  have hsub_z : ∀ z : ℝ, {z} ×ˢ Set.uIcc (0 : ℝ) Y ⊆ V := fun z w hw ↦ by
    rw [Set.uIcc_of_le hY.le] at hw
    exact hVsub ⟨Set.mem_univ _, hw.2⟩
  have hρz_deriv : ∀ z : ℝ,
      DifferentiableAt ℝ (fun w ↦ ρ t w) z ∧
        deriv (fun w ↦ ρ t w) z = ∫ y in (0 : ℝ)..Y, fderiv ℝ F (z, y) (1, 0) := by
    intro z
    obtain ⟨_, hz_deriv⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hV hF1 (hsub_z z)
    have hρ_eq_z : (fun w ↦ ρ t w) = fun w ↦ ∫ y in (0 : ℝ)..Y, F (w, y) := by
      funext w
      exact (hME t ht w).2.2.1
    have hz_deriv' : HasDerivAt (fun w ↦ ρ t w)
        (∫ y in (0 : ℝ)..Y, fderiv ℝ F (z, y) (1, 0)) z := by
      simpa only [← hρ_eq_z] using hz_deriv
    exact ⟨hz_deriv'.differentiableAt, hz_deriv'.deriv⟩
  set Gflux : ℝ × ℝ → ℝ :=
    fun q ↦ D * fderiv ℝ F q (1, 0) - F q * μ₀ * deriv (E t) q.1
  have hF_fderiv : ContDiffOn ℝ 1 (fun q ↦ fderiv ℝ F q (1, 0)) V :=
    ((hF.fderiv_of_isOpen hV (by norm_num)).clm_apply contDiffOn_const)
  have hE_deriv_cd : ContDiffOn ℝ 1 (fun z ↦ deriv (E t) z) Set.univ := by
    have hEd : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ (E t) z 1) Set.univ :=
      ((hE_x t ht).contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num)).clm_apply
        contDiffOn_const
    simpa [fderiv_apply_one_eq_deriv] using hEd
  have hGflux_cd : ContDiffOn ℝ 1 Gflux V := by
    have h1 : ContDiffOn ℝ 1 (fun q ↦ D * fderiv ℝ F q (1, 0)) V :=
      contDiffOn_const.mul hF_fderiv
    have h2 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ F q * μ₀ * deriv (E t) q.1) V :=
      ((hF1.mul contDiffOn_const).mul
        (hE_deriv_cd.comp contDiffOn_fst fun _ _ ↦ Set.mem_univ _))
    exact h1.sub h2
  obtain ⟨hGflux_int, hGflux_deriv⟩ :=
    TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hV hGflux_cd (hsub_z x)
  have hflux_int_eq : ∀ z : ℝ,
      (∫ y in (0 : ℝ)..Y, Gflux (z, y)) =
        D * deriv (fun w ↦ ρ t w) z - ρ t z * μ₀ * deriv (fun w ↦ E t w) z := by
    intro z
    obtain ⟨hFz_int, _⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hV hF1 (hsub_z z)
    have hFz_slice : IntervalIntegrable (fun y ↦ F (z, y)) volume 0 Y := (hME t ht z).1
    have h_mul1 : IntervalIntegrable (fun y ↦ D * fderiv ℝ F (z, y) (1, 0)) volume 0 Y :=
      hFz_int.const_mul D
    have h_mul2 : IntervalIntegrable (fun y ↦ F (z, y) * μ₀ * deriv (E t) z) volume 0 Y :=
      (hFz_slice.mul_const μ₀).mul_const (deriv (E t) z)
    rw [intervalIntegral.integral_sub h_mul1 h_mul2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    rw [← (hρz_deriv z).2, ← (hME t ht z).2.2.1]
  have hmacro_flux_deriv : HasDerivAt
      (fun z ↦ D * deriv (fun w ↦ ρ t w) z - ρ t z * μ₀ * deriv (fun w ↦ E t w) z)
      (∫ y in (0 : ℝ)..Y, fderiv ℝ Gflux (x, y) (1, 0)) x := by
    simpa only [hflux_int_eq] using hGflux_deriv
  -- Second `y`-derivative integral vanishes by zero-flux boundary conditions and FTC
  let g : ℝ → ℝ := fun y ↦ n t x y
  let J : Set ℝ := {y : ℝ | (x, y) ∈ V}
  have hJ_open : IsOpen J := hV.preimage (continuous_const.prodMk continuous_id)
  have hJ_sub : Set.Icc 0 Y ⊆ J := fun y hy ↦ hVsub ⟨Set.mem_univ x, hy⟩
  have hg_cd : ContDiffOn ℝ 2 g J :=
    hF.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy ↦ hy
  have hg'_cd : ContDiffOn ℝ 1 (deriv g) J := by
    have hd : ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ g y 1) J :=
      ((hg_cd.fderiv_of_isOpen hJ_open (by norm_num)).clm_apply contDiffOn_const)
    simpa [fderiv_apply_one_eq_deriv] using hd
  have hg''_cont : ContinuousOn (deriv (deriv g)) (Set.Icc 0 Y) := by
    have hd : ContDiffOn ℝ 0 (fun y ↦ fderiv ℝ (deriv g) y 1) J :=
      ((hg'_cd.fderiv_of_isOpen hJ_open (by norm_num)).clm_apply contDiffOn_const)
    exact ((by simpa [fderiv_apply_one_eq_deriv] using hd :
      ContDiffOn ℝ 0 (deriv (deriv g)) J).continuousOn).mono hJ_sub
  have hg''_int : IntervalIntegrable (fun y ↦ deriv (fun v ↦ deriv (fun u ↦ n t x u) v) y)
      volume 0 Y :=
    hg''_cont.intervalIntegrable_of_Icc hY.le
  have hg'_zero : deriv g 0 = 0 := by
    have hdiff0 : HasDerivWithinAt g (deriv g 0) (Set.Icc 0 Y) 0 :=
      ((hg_cd.differentiableOn (by norm_num) 0 (hJ_sub ⟨le_rfl, hY.le⟩)).differentiableAt
        (hJ_open.mem_nhds (hJ_sub ⟨le_rfl, hY.le⟩))).hasDerivAt.hasDerivWithinAt
    have hu0 : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) Y) 0 :=
      uniqueDiffOn_Icc hY 0 ⟨le_rfl, hY.le⟩
    exact (hdiff0.derivWithin hu0).symm.trans ((hbc t ht x).1.derivWithin hu0)
  have hg'_top : deriv g Y = 0 := by
    have hdiffY : HasDerivWithinAt g (deriv g Y) (Set.Icc 0 Y) Y :=
      ((hg_cd.differentiableOn (by norm_num) Y (hJ_sub ⟨hY.le, le_rfl⟩)).differentiableAt
        (hJ_open.mem_nhds (hJ_sub ⟨hY.le, le_rfl⟩))).hasDerivAt.hasDerivWithinAt
    have huY : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) Y) Y :=
      uniqueDiffOn_Icc hY Y ⟨hY.le, le_rfl⟩
    exact (hdiffY.derivWithin huY).symm.trans ((hbc t ht x).2.derivWithin huY)
  have hg''_integral : (∫ y in (0 : ℝ)..Y, deriv (fun v ↦ deriv (fun u ↦ n t x u) v) y) = 0 := by
    have hg'_uIcc : ContDiffOn ℝ 1 (deriv g) (Set.uIcc 0 Y) :=
      hg'_cd.mono (by simpa [Set.uIcc_of_le hY.le] using hJ_sub)
    rw [show (fun y ↦ deriv (fun v ↦ deriv (fun u ↦ n t x u) v) y) = deriv (deriv g) from rfl]
    rw [intervalIntegral.integral_deriv_of_contDiffOn_uIcc hg'_uIcc, hg'_top, hg'_zero, sub_zero]
  -- Assemble the integrated PIDE for `ρ`
  have hρ_pde : deriv (fun s ↦ ρ s x) t -
      deriv (fun z ↦ D * deriv (fun w ↦ ρ t w) z - ρ t z * μ₀ * deriv (fun w ↦ E t w) z) x =
      R_fn (ρ t x) * ρ t x := by
    have hae_ne : ∀ᵐ y ∂volume, y ≠ Y := mem_ae_iff.mpr (by simp)
    have h_ae : ∀ᵐ y ∂volume, y ∈ Ι (0 : ℝ) Y →
        fderiv ℝ G (t, y) (1, 0) - fderiv ℝ Gflux (x, y) (1, 0) =
          R_fn (ρ t x) * n t x y + lam * deriv (fun v ↦ deriv (fun u ↦ n t x u) v) y := by
      filter_upwards [hae_ne] with y hy_ne hy_mem
      rw [Set.uIoc_of_le hY.le] at hy_mem
      have hy_oo : y ∈ Set.Ioo 0 Y := ⟨hy_mem.1, lt_of_le_of_ne hy_mem.2 hy_ne⟩
      have hy_cc : y ∈ Set.Icc 0 Y := ⟨hy_mem.1.le, hy_mem.2⟩
      have h1 : fderiv ℝ G (t, y) (1, 0) = deriv (fun s ↦ n s x y) t :=
        slice_fst_fderiv_eq_deriv hU hG (hUsub ⟨ht, hy_cc⟩)
      have h2 : fderiv ℝ Gflux (x, y) (1, 0) =
          deriv (fun z ↦ D * deriv (fun w ↦ n t w y) z -
            n t z y * χ y * deriv (fun w ↦ E t w) z) x := by
        have h_base : fderiv ℝ Gflux (x, y) (1, 0) = deriv (fun z ↦ Gflux (z, y)) x :=
          slice_fst_fderiv_eq_deriv hV hGflux_cd (hVsub ⟨Set.mem_univ _, hy_cc⟩)
        have h_ev : (fun z ↦ Gflux (z, y)) =ᶠ[nhds x]
            fun z ↦ D * deriv (fun w ↦ n t w y) z - n t z y * χ y * deriv (fun w ↦ E t w) z := by
          have hmem : {z : ℝ | (z, y) ∈ V} ∈ nhds x :=
            (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
              (hV.mem_nhds (hVsub ⟨Set.mem_univ x, hy_cc⟩))
          filter_upwards [hmem] with z hz
          have hf_eq : fderiv ℝ F (z, y) (1, 0) = deriv (fun w ↦ n t w y) z :=
            slice_fst_fderiv_eq_deriv hV hF1 hz
          simp only [Gflux, F, hf_eq, hχ y]
        rw [h_base, h_ev.deriv_eq]
      rw [h1, h2]
      have h_pt := (hn_eq t ht x y hy_oo).2.2.2.2.2
      rwa [hR y (ρ t x)] at h_pt
    have h_int_eq := intervalIntegral.integral_congr_ae h_ae
    have h_rhs_int : IntervalIntegrable (fun y ↦ R_fn (ρ t x) * n t x y) volume 0 Y :=
      hnI.const_mul (R_fn (ρ t x))
    rw [intervalIntegral.integral_sub hGt_int hGflux_int,
      intervalIntegral.integral_add h_rhs_int (hg''_int.const_mul lam),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← hρ_eq, hg''_integral, mul_zero, add_zero] at h_int_eq
    rw [hρt_hasDeriv.deriv, hmacro_flux_deriv.deriv]
    exact h_int_eq
  -- Assemble the `M` equation using `p _ = γ`
  have hM_pde' : deriv (fun s ↦ M s x) t -
      D_M * deriv (fun z ↦ deriv (fun w ↦ M t w) z) x = γ * ρ t x - κ_M * M t x := by
    have h_p_int : (∫ y in (0 : ℝ)..Y, p y * n t x y) = γ * ρ t x := by
      calc
        (∫ y in (0 : ℝ)..Y, p y * n t x y) = ∫ y in (0 : ℝ)..Y, γ * n t x y := by
          refine intervalIntegral.integral_congr fun y _ ↦ ?_
          rw [hp y]
        _ = γ * ∫ y in (0 : ℝ)..Y, n t x y := intervalIntegral.integral_const_mul γ _
        _ = γ * ρ t x := by rw [← hρ_eq]
    rwa [h_p_int] at hM_pde
  exact ⟨hρt_hasDeriv.differentiableAt, (hρz_deriv x).1, hEx, hmacro_flux_deriv.differentiableAt,
    hMt, hMx, hMxx, hEt, hρ_pde, hM_pde', hE_ode⟩

/-- Non-constant, strictly positive, time-varying concrete witness simultaneously satisfying the
continuum PDE–ODE system, zero-flux phenotype boundary conditions, initial bounds, homogenized
system, and `ε`-rescaled system (`ε = 1/2`, `Y = 1`, `κ_M = 2`, `κ_E = 1`, `μ₀ = 1`, `γ = 1`). -/
theorem exists_rescaled_and_homog_solution_witness :
    ∃ (ε Y κ_M κ_E ρMax EMax μ₀ γ : ℝ) (μ p : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (R_fn : ℝ → ℝ)
      (n : ℝ → ℝ → ℝ → ℝ) (ρ M E : ℝ → ℝ → ℝ),
      0 < ε ∧ 0 < Y ∧ 0 < κ_M ∧ 0 < κ_E ∧ 0 < ρMax ∧ 0 < EMax ∧ 0 < μ₀ ∧ 0 < γ ∧
      IsContinuumHaptotaxisSolution Y (ε ^ 2) (ε ^ 2) ε κ_M κ_E
        (haptotaxisSensitivityCoeff ε μ) p R n ρ M E ∧
      IsContinuumZeroFluxBC Y n ∧
      IsContinuumInitialBounds Y ρMax EMax n E ∧
      IsHomogHaptotaxisSolution (ε ^ 2) (ε * μ₀) ε γ κ_M κ_E R_fn ρ M E ∧
      IsRescaledHaptotaxisSolution ε Y κ_M κ_E μ p R
        (fun t x y ↦ n (t / ε) x y) (fun t x ↦ ρ (t / ε) x)
        (fun t x ↦ M (t / ε) x) (fun t x ↦ E (t / ε) x) ∧
      (∀ t ≥ 0, ∀ x : ℝ, ∀ y ∈ Set.Icc 0 Y, 0 < n t x y) ∧
      (∀ t ≥ 0, ∀ x : ℝ, 0 < ρ t x ∧ 0 < M t x ∧ 0 < E t x) ∧
      (∃ t₁ t₂ : ℝ, 0 < t₁ ∧ 0 < t₂ ∧ ρ t₁ 0 ≠ ρ t₂ 0 ∧ M t₁ 0 ≠ M t₂ 0 ∧ E t₁ 0 ≠ E t₂ 0) ∧
      (∃ y₁ ∈ Set.Icc 0 Y, ∃ y₂ ∈ Set.Icc 0 Y, n 1 0 y₁ ≠ n 1 0 y₂) := by
  let ε : ℝ := 1 / 2
  let Y : ℝ := 1
  let κ_M : ℝ := 2
  let κ_E : ℝ := 1
  let ρMax : ℝ := 1
  let EMax : ℝ := 1
  let μ₀ : ℝ := 1
  let γ : ℝ := 1
  let μ : ℝ → ℝ := fun _ ↦ μ₀
  let p : ℝ → ℝ := fun _ ↦ γ
  let R : ℝ → ℝ → ℝ := fun _ _ ↦ -1
  let R_fn : ℝ → ℝ := fun _ ↦ -1
  let c : ℝ := 1 + (1 / 4 : ℝ) * Real.pi ^ 2
  let n : ℝ → ℝ → ℝ → ℝ :=
    fun t _ y ↦ Real.exp (-t) + (1 / 2 : ℝ) * Real.exp (-c * t) * Real.cos (Real.pi * y)
  let ρ : ℝ → ℝ → ℝ := fun t _ ↦ Real.exp (-t)
  let M : ℝ → ℝ → ℝ := fun t _ ↦ Real.exp (-t)
  let E : ℝ → ℝ → ℝ := fun t _ ↦ Real.exp (Real.exp (-t) - 1)
  have hcos_int : (∫ y in (0 : ℝ)..1, Real.cos (Real.pi * y)) = 0 := by
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun v ↦ Real.sin (Real.pi * v) / Real.pi) (Real.cos (Real.pi * y)) y := by
      intro y _
      have h1 : HasDerivAt (fun v ↦ Real.sin (Real.pi * v))
          (Real.cos (Real.pi * y) * (1 * Real.pi)) y :=
        (Real.hasDerivAt_sin (Real.pi * y)).comp y
          (by simpa using (hasDerivAt_id y).const_mul Real.pi)
      have h2 := h1.div_const Real.pi
      refine h2.congr_deriv ?_
      field_simp [Real.pi_ne_zero]
    have hint : IntervalIntegrable (fun y ↦ Real.cos (Real.pi * y)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp
  have hn_int_val : ∀ t x : ℝ, (∫ y in (0 : ℝ)..1, n t x y) = Real.exp (-t) := by
    intro t x
    have hc1 : IntervalIntegrable (fun _ : ℝ ↦ Real.exp (-t)) volume 0 1 :=
      intervalIntegrable_const
    have hc2 : IntervalIntegrable
        (fun y ↦ (1 / 2 : ℝ) * Real.exp (-c * t) * Real.cos (Real.pi * y)) volume 0 1 :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable
        0 1).const_mul _
    rw [show (fun y ↦ n t x y) = (fun y ↦ Real.exp (-t) +
        (1 / 2 : ℝ) * Real.exp (-c * t) * Real.cos (Real.pi * y)) from rfl]
    rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, hcos_int, mul_zero, add_zero]
    simp
  have hny_deriv : ∀ t x y : ℝ,
      HasDerivAt (fun v ↦ n t x v)
        (-((1 / 2 : ℝ) * Real.exp (-c * t) * Real.pi * Real.sin (Real.pi * y))) y := by
    intro t x y
    have hcos : HasDerivAt (fun v ↦ Real.cos (Real.pi * v))
        (-Real.sin (Real.pi * y) * (Real.pi * 1)) y :=
      (Real.hasDerivAt_cos (Real.pi * y)).comp y ((hasDerivAt_id y).const_mul Real.pi)
    have hmul : HasDerivAt (fun v ↦ (1 / 2 : ℝ) * Real.exp (-c * t) * Real.cos (Real.pi * v))
        ((1 / 2 : ℝ) * Real.exp (-c * t) * (-Real.sin (Real.pi * y) * (Real.pi * 1))) y :=
      hcos.const_mul _
    have hadd := (hasDerivAt_const y (Real.exp (-t))).add hmul
    refine hadd.congr_deriv ?_
    ring
  have hsol : IsContinuumHaptotaxisSolution Y (ε ^ 2) (ε ^ 2) ε κ_M κ_E
      (haptotaxisSensitivityCoeff ε μ) p R n ρ M E := by
    refine ⟨one_pos, ?_, ?_⟩
    · intro t _ x
      have hnI : IntervalIntegrable (fun y ↦ n t x y) volume 0 1 :=
        (continuous_const.add (continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
      have hpnI : IntervalIntegrable (fun y ↦ p y * n t x y) volume 0 1 := by
        simpa [p, γ] using hnI
      have hMt : HasDerivAt (fun s ↦ M s x) (-Real.exp (-t)) t := by
        simpa [M] using (hasDerivAt_neg t).exp
      have hMx : ∀ z, HasDerivAt (fun w ↦ M t w) 0 z := fun z ↦ hasDerivAt_const z (Real.exp (-t))
      have hMxx : HasDerivAt (fun z ↦ deriv (fun w ↦ M t w) z) 0 x := by
        have hz : (fun z ↦ deriv (fun w ↦ M t w) z) = fun _ ↦ 0 := funext fun z ↦ (hMx z).deriv
        rw [hz]
        exact hasDerivAt_const x 0
      have hEt : HasDerivAt (fun s ↦ E s x)
          ((-Real.exp (-t)) * Real.exp (Real.exp (-t) - 1)) t := by
        have h_exp : HasDerivAt (fun s ↦ Real.exp (-s) - 1) (-Real.exp (-t)) t := by
          simpa using ((hasDerivAt_neg t).exp).sub_const 1
        simpa [E, mul_comm] using h_exp.exp
      have hEx : HasDerivAt (fun z ↦ E t z) 0 x := hasDerivAt_const x _
      refine ⟨hnI, hpnI, (hn_int_val t x).symm, hMt.differentiableAt, (hMx x).differentiableAt,
        hMxx.differentiableAt, hEt.differentiableAt, hEx.differentiableAt, ?_, ?_⟩
      · rw [hMt.deriv, hMxx.deriv]
        have hp_int : (∫ y in (0 : ℝ)..1, p y * n t x y) = Real.exp (-t) := by
          simpa [p, γ] using hn_int_val t x
        rw [hp_int]
        simp [M, κ_M]
        ring
      · rw [hEt.deriv]
        simp [κ_E, E, M]
        ring
    · intro t _ x y _
      have hnt : HasDerivAt (fun s ↦ n s x y)
          (-Real.exp (-t) - c * ((1 / 2 : ℝ) * Real.exp (-c * t) * Real.cos (Real.pi * y))) t := by
        have h1 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_neg t).exp
        have h2 : HasDerivAt (fun s ↦ Real.exp (-c * s)) (-c * Real.exp (-c * t)) t := by
          have hlin : HasDerivAt (fun s ↦ -c * s) (-c) t := by
            simpa using (hasDerivAt_id t).const_mul (-c)
          simpa [mul_comm] using hlin.exp
        have h3 := h1.add ((h2.const_mul (1 / 2 : ℝ)).mul_const (Real.cos (Real.pi * y)))
        refine h3.congr_deriv ?_
        ring
      have hnx : ∀ z, HasDerivAt (fun w ↦ n t w y) 0 z := fun z ↦ hasDerivAt_const z _
      have hflux_zero : (fun z ↦ ε ^ 2 * deriv (fun w ↦ n t w y) z -
          n t z y * haptotaxisSensitivityCoeff ε μ y * deriv (fun w ↦ E t w) z) = fun _ ↦ 0 := by
        funext z
        have hEx : HasDerivAt (fun w ↦ E t w) 0 z := hasDerivAt_const z _
        rw [(hnx z).deriv, hEx.deriv]
        ring
      have hflux : HasDerivAt
          (fun z ↦ ε ^ 2 * deriv (fun w ↦ n t w y) z -
            n t z y * haptotaxisSensitivityCoeff ε μ y * deriv (fun w ↦ E t w) z) 0 x := by
        rw [hflux_zero]
        exact hasDerivAt_const x 0
      have hnyy : HasDerivAt (fun v ↦ deriv (fun u ↦ n t x u) v)
          (-((1 / 2 : ℝ) * Real.exp (-c * t) * Real.pi ^ 2 * Real.cos (Real.pi * y))) y := by
        have hderiv_fn : (fun v ↦ deriv (fun u ↦ n t x u) v) =
            fun v ↦ -((1 / 2 : ℝ) * Real.exp (-c * t) * Real.pi * Real.sin (Real.pi * v)) :=
          funext fun v ↦ (hny_deriv t x v).deriv
        rw [hderiv_fn]
        have hsin : HasDerivAt (fun v ↦ Real.sin (Real.pi * v))
            (Real.cos (Real.pi * y) * (Real.pi * 1)) y :=
          (Real.hasDerivAt_sin (Real.pi * y)).comp y ((hasDerivAt_id y).const_mul Real.pi)
        have hneg := (hsin.const_mul ((1 / 2 : ℝ) * Real.exp (-c * t) * Real.pi)).neg
        refine hneg.congr_deriv ?_
        ring
      refine ⟨hnt.differentiableAt, (hnx x).differentiableAt, hflux.differentiableAt,
        (hny_deriv t x y).differentiableAt, hnyy.differentiableAt, ?_⟩
      rw [hnt.deriv, hflux.deriv, hnyy.deriv]
      simp only [R, n, ε, c]
      ring
  have hbc : IsContinuumZeroFluxBC Y n := by
    refine ⟨one_pos, fun t _ x ↦ ⟨?_, ?_⟩⟩
    · simpa using (hny_deriv t x 0).hasDerivWithinAt
    · simpa using (hny_deriv t x 1).hasDerivWithinAt
  have hic : IsContinuumInitialBounds Y ρMax EMax n E := by
    refine ⟨one_pos, one_pos, one_pos, ?_, ?_⟩
    · intro x
      have hnI : IntervalIntegrable (fun y ↦ n 0 x y) volume 0 1 :=
        (continuous_const.add (continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
      refine ⟨hnI, ?_⟩
      rw [hn_int_val 0 x]
      simp [ρMax]
    · intro x
      simp [E, EMax]
  have hhomog : IsHomogHaptotaxisSolution (ε ^ 2) (ε * μ₀) ε γ κ_M κ_E R_fn ρ M E := by
    refine homog_reduction_of_isContinuumHaptotaxisSolution hsol hbc (fun _ ↦ by simp [μ])
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) ?_ ?_ ?_
    · intro x
      refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩
      have hc : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ n q.1 x q.2) :=
        ((contDiff_fst.neg.exp).add
          ((contDiff_const.mul ((contDiff_const.mul contDiff_fst).exp)).mul
            ((contDiff_const.mul contDiff_snd).cos)))
      exact hc.contDiffOn
    · intro t _
      refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩
      have hc : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ n t q.1 q.2) :=
        (contDiff_const.add
          (contDiff_const.mul ((contDiff_const.mul contDiff_snd).cos)))
      exact hc.contDiffOn
    · intro t _
      exact contDiff_const
  have hresc : IsRescaledHaptotaxisSolution ε Y κ_M κ_E μ p R
      (fun t x y ↦ n (t / ε) x y) (fun t x ↦ ρ (t / ε) x)
      (fun t x ↦ M (t / ε) x) (fun t x ↦ E (t / ε) x) :=
    (isContinuumHaptotaxisSolution_iff_isRescaledHaptotaxisSolution (by norm_num [ε])).mp hsol
  refine ⟨ε, Y, κ_M, κ_E, ρMax, EMax, μ₀, γ, μ, p, R, R_fn, n, ρ, M, E,
    by norm_num [ε], one_pos, by norm_num [κ_M], one_pos, one_pos, one_pos, one_pos, one_pos,
    hsol, hbc, hic, ?_, hresc, ?_, ?_, ?_, ?_⟩
  · simpa [ε, μ₀] using hhomog
  · intro t ht x y _
    have hc_ge : 1 ≤ c := by
      have : 0 ≤ (1 / 4 : ℝ) * Real.pi ^ 2 := by positivity
      linarith [show c = 1 + (1 / 4 : ℝ) * Real.pi ^ 2 from rfl]
    have hexp_le : Real.exp (-c * t) ≤ Real.exp (-t) := by
      rw [Real.exp_le_exp]
      nlinarith
    have hcos_ge : -(1 : ℝ) ≤ Real.cos (Real.pi * y) := Real.neg_one_le_cos _
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
    have h2 : -(1 / 2 : ℝ) * Real.exp (-t) ≤
        (1 / 2 : ℝ) * Real.exp (-c * t) * Real.cos (Real.pi * y) := by
      have h_mul : -(1 : ℝ) * Real.exp (-c * t) ≤ Real.exp (-c * t) * Real.cos (Real.pi * y) :=
        mul_le_mul_of_nonneg_left hcos_ge (Real.exp_pos _).le |>.trans_eq' (by ring)
      nlinarith
    dsimp only [n]
    linarith
  · intro t _ x
    exact ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩
  · refine ⟨1, 2, one_pos, two_pos, ?_, ?_, ?_⟩
    · intro h
      have := Real.exp_injective h
      linarith
    · intro h
      have := Real.exp_injective h
      linarith
    · intro h
      have h1 := Real.exp_injective h
      have h2 : Real.exp (-1 : ℝ) = Real.exp (-2 : ℝ) := by linarith
      have := Real.exp_injective h2
      linarith
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    intro h
    have hcos0 : Real.cos (Real.pi * 0) = 1 := by simp
    have hcos1 : Real.cos (Real.pi * 1) = -1 := by simp
    dsimp only [n] at h
    rw [hcos0, hcos1] at h
    have hexp_pos : 0 < Real.exp (-c * 1) := Real.exp_pos _
    linarith

/-- Concrete quadratic haptotactic sensitivity witness `μ(y) = y^2` on `[0, 1]`. -/
theorem isHaptotacticSensitivity_sq_witness :
    IsHaptotacticSensitivity 1 (fun y : ℝ ↦ y ^ 2) := by
  refine ⟨one_pos, (continuous_pow 2).continuousOn, by norm_num, fun y hy ↦ ?_⟩
  have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by
    simpa using hasDerivAt_pow 2 y
  have hu : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) y :=
    uniqueDiffOn_Icc one_pos y ⟨hy.1.le, hy.2⟩
  refine ⟨hd.hasDerivWithinAt.differentiableWithinAt, ?_⟩
  rw [hd.hasDerivWithinAt.derivWithin hu]
  linarith [hy.1]

/-- Concrete quadratic phenotype growth-shape witness `r(y) = 1 - y^2` on `[0, 1]`. -/
theorem isPhenotypeGrowthShape_one_sub_sq_witness :
    IsPhenotypeGrowthShape 1 (fun y : ℝ ↦ 1 - y ^ 2) := by
  refine ⟨one_pos, (continuous_const.sub (continuous_pow 2)).continuousOn,
    by norm_num, by norm_num, fun y hy ↦ ?_⟩
  have hd : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) (0 - 2 * y ^ 1) y :=
    (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_pow 2 y)
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv]
  linarith [hy.1]

/-- Concrete quadratic MDE secretion rate witness `p(y) = pMin + ζ * y^2` on `[0, 1]` for
`0 < pMin` and `0 < ζ`. -/
theorem isMdeSecretionRate_quad_witness {pMin ζ : ℝ} (hpMin : 0 < pMin) (hζ : 0 < ζ) :
    IsMdeSecretionRate 1 pMin (fun y : ℝ ↦ pMin + ζ * y ^ 2) := by
  refine ⟨one_pos, hpMin,
    (continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousOn,
    by norm_num, fun y hy ↦ ?_⟩
  have hd : HasDerivAt (fun z : ℝ ↦ pMin + ζ * z ^ 2) (0 + ζ * (2 * y ^ 1)) y :=
    (hasDerivAt_const y pMin).fun_add ((hasDerivAt_pow 2 y).const_mul ζ)
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv]
  have hy_pos : 0 < y := hy.1
  nlinarith

/-- Concrete quadratic growth-rate witness satisfying `IsGrowthRateAssumptions 1 ρMax` for
`0 < α` and `0 < ρMax`. -/
theorem isGrowthRateAssumptions_quad_witness {α ρMax : ℝ} (hα : 0 < α) (hρMax : 0 < ρMax) :
    IsGrowthRateAssumptions 1 ρMax (phenotypeGrowthRate α ρMax (fun y : ℝ ↦ 1 - y ^ 2)) :=
  phenotypeGrowthRate_satisfies_assumptions hα hρMax isPhenotypeGrowthShape_one_sub_sq_witness

end StructuralTheorems

end Papers.arxiv_2310_19933
