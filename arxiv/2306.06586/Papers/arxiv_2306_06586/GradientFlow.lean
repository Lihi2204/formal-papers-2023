module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukun Yue, "Two novel numerical methods for
   gradient flows: generalizations of the Invariant Energy Quadratization method",
   arXiv:2306.06586 (v1), https://arxiv.org/abs/2306.06586. Original paper copyright (c) 2023
   Yukun Yue, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Analysis.PDE.PeriodicBoxGreen

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Gradient Flows, Invariant Energy Quadratization, and 1D `L`-Smoothness

This module formalizes the foundational continuous and semi-discrete gradient-flow framework of
Yukun Yue, *"Two novel numerical methods for gradient flows: generalizations of the Invariant
Energy Quadratization method"* (`arXiv:2306.06586v1`), covering Section 1 (free energy functionals,
chemical potentials, continuous and semi-discrete Invariant Energy Quadratization), Section 2.1's
one-dimensional `L`-smoothness quadratic upper bound, and Section 4's Allen–Cahn and Cahn–Hilliard
models with the quartic double-well potential on periodic boxes.

## Main declarations

- `freeEnergyDensity`, `unitFreeEnergyDensity`, `freeEnergy`, `unitFreeEnergy`,
  `freeEnergy_one_eq_unitFreeEnergy`: Ginzburg–Landau free-energy densities and box integrals on
  `TauCeti.PDE.euclideanBox a b`.
- `chemicalPotential`, `unitChemicalPotential`, `doubleWellPotential`, `doubleWellDeriv`,
  `hasDerivAt_doubleWellPotential`: variational chemical potential `-ε² Δ φ + f(φ)` and the quartic
  double-well potential `F(φ) = (1 / 4) * (φ² - 1)²` with derivative `f(φ) = φ * (φ² - 1)`.
- `IsDissipativeBoxOp`, `l2FlowOp`, `allenCahnFlowOp`, `hMinusOneFlowOp`, `cahnHilliardFlowOp`,
  `isDissipativeBoxOp_l2FlowOp`, `isDissipativeBoxOp_allenCahnFlowOp`,
  `isDissipativeBoxOp_hMinusOneFlowOp`, `isDissipativeBoxOp_cahnHilliardFlowOp`,
  `integral_l2FlowOp_mul_self`, `integral_hMinusOneFlowOp_mul_self`: dissipative periodic box
  operators and concrete `L²` / `H⁻¹` / Allen–Cahn / Cahn–Hilliard dissipation identities.
- `IsGradientFlowSolution`, `IsUnitGradientFlowSolution`, `IsAllenCahnSolution`,
  `IsCahnHilliardSolution`, `hasDerivAt_freeEnergy_of_isGradientFlowSolution`,
  `deriv_freeEnergy_nonpos_of_isGradientFlowSolution`,
  `hasDerivAt_unitFreeEnergy_of_isUnitGradientFlowSolution`,
  `deriv_unitFreeEnergy_nonpos_of_isUnitGradientFlowSolution`,
  `hasDerivAt_mass_cahnHilliardFlowOp_eq_zero`: continuous gradient-flow energy dissipation and
  Cahn–Hilliard mass conservation.
- `ieqAux`, `ieqWeight`, `IsIEQFlowSolution`, `isIEQFlowSolution_iff_isUnitGradientFlowSolution`,
  `IsIEQStepWithWeight`, `IsIEQStep`, `ieqModifiedEnergy`, `ieqModifiedEnergy_le_of_isIEQStep`:
  continuous IEQ equivalence and unconditional semi-discrete IEQ modified-energy stability.
- `IsLSmooth1D`, `IsLSmoothOn1D`, `isLSmooth1D_iff_hasLipschitzGrad`,
  `IsLSmooth1D.apply_le_add_deriv_add_half_sq`, `IsLSmoothOn1D.apply_le_add_deriv_add_half_sq`,
  `isLSmooth1D_sq`: global and convex-set one-dimensional `L`-smoothness, equivalence with
  `TauCeti.HasLipschitzGrad` on `ℝ`, the quadratic upper bound, and the `L = 2` quadratic instance.

## Source correspondence

- `arXiv:2306.06586v1`, Section 1, eqs. (1.1a)–(1.1b) (`main.tex:143–154`): `unitFreeEnergyDensity`,
  `unitFreeEnergy`, `unitChemicalPotential`, `IsDissipativeBoxOp`, `l2FlowOp`, `hMinusOneFlowOp`,
  `IsUnitGradientFlowSolution`, `hasDerivAt_unitFreeEnergy_of_isUnitGradientFlowSolution`.
- `arXiv:2306.06586v1`, Section 1, eqs. (1.2a)–(1.2d) & (1.3a)–(1.3d) (`main.tex:158–201`):
  `ieqAux`, `ieqWeight`, `IsIEQFlowSolution`, `isIEQFlowSolution_iff_isUnitGradientFlowSolution`,
  `IsIEQStepWithWeight`, `IsIEQStep`, `ieqModifiedEnergy`, `ieqModifiedEnergy_le_of_isIEQStep`.
- `arXiv:2306.06586v1`, Section 2.1, eq. (2.1) & Section 2.3 (`main.tex:219–228, 347`):
  `IsLSmooth1D`, `IsLSmoothOn1D`, `isLSmooth1D_iff_hasLipschitzGrad`,
  `IsLSmooth1D.apply_le_add_deriv_add_half_sq`, `IsLSmoothOn1D.apply_le_add_deriv_add_half_sq`,
  `isLSmooth1D_sq`.
- `arXiv:2306.06586v1`, Section 4, eqs. (4.1), (4.2a)–(4.2b), (4.3a)–(4.3b) (`main.tex:604–636`):
  `freeEnergyDensity`, `freeEnergy`, `chemicalPotential`, `doubleWellPotential`, `doubleWellDeriv`,
  `allenCahnFlowOp`, `cahnHilliardFlowOp`, `IsAllenCahnSolution`, `IsCahnHilliardSolution`,
  `hasDerivAt_freeEnergy_of_isGradientFlowSolution`, `hasDerivAt_mass_cahnHilliardFlowOp_eq_zero`.

## Formalization Notes

- Formalization note on `arXiv:2306.06586v1`, Section 1 (`main.tex:153`): in the introductory prose
  following eq. (1.1), the `L²` gradient-flow operator is written informally as `𝒢 = I`, whereas in
  Section 2.1 (`main.tex:251`), Corollary 2.4 (`main.tex:337`), Section 3.1 (`main.tex:434`),
  Corollary 3.2 (`main.tex:525`), and the Allen–Cahn system eq. (4.2a) (`main.tex:618`), the
  dissipative operator is `𝒢 = -I` (and `-M I` with `M ≥ 0`). Indeed, `𝒢 = +I` violates
  dissipativity `(𝒢 μ, μ) ≤ 0` on nonzero constant potentials (`not_isDissipativeBoxOp_id`), while
  `l2FlowOp μ = -μ` satisfies `(𝒢 μ, μ) = -‖μ‖² ≤ 0` (`isDissipativeBoxOp_l2FlowOp`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_06586

open Filter InnerProductSpace Laplacian MeasureTheory Metric PaperLib.Analysis.PDE
  PeriodicBoxGreen Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. Free Energy Functional, Chemical Potential, and Dissipative Box Operators -/

section FreeEnergyAndOperators

variable {d : ℕ}

/-- Ginzburg–Landau free-energy density `(ε² / 2) * ‖spatialGrad φ x‖² + F(φ x)` with interfacial
stiffness parameter `ε` and bulk potential `F`. -/
@[expose]
def freeEnergyDensity (ε : ℝ) (F : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ε ^ 2 / 2) * ‖spatialGrad φ x‖ ^ 2 + F (φ x)
theorem freeEnergyDensity_def (ε : ℝ) (F : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    freeEnergyDensity ε F φ = fun x ↦ (ε ^ 2 / 2) * ‖spatialGrad φ x‖ ^ 2 + F (φ x) := rfl
@[simp, grind =] theorem freeEnergyDensity_apply (ε : ℝ) (F : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    freeEnergyDensity ε F φ x = (ε ^ 2 / 2) * ‖spatialGrad φ x‖ ^ 2 + F (φ x) := rfl

/-- Unit-stiffness (`ε = 1`) free-energy density `(1 / 2) * ‖spatialGrad φ x‖² + F(φ x)`. -/
@[expose]
def unitFreeEnergyDensity (F : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := freeEnergyDensity 1 F φ x
theorem unitFreeEnergyDensity_def (F : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    unitFreeEnergyDensity F φ = freeEnergyDensity 1 F φ := rfl
@[simp, grind =] theorem unitFreeEnergyDensity_apply (F : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    unitFreeEnergyDensity F φ x = (1 / 2) * ‖spatialGrad φ x‖ ^ 2 + F (φ x) := by
  simp [unitFreeEnergyDensity_def]

/-- Total Ginzburg–Landau free energy `∫ x in euclideanBox a b, freeEnergyDensity ε F φ x` on the
rectangular box `euclideanBox a b`. -/
@[expose]
def freeEnergy (a b : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (F : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in euclideanBox a b, freeEnergyDensity ε F φ x
theorem freeEnergy_def (a b : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (F : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    freeEnergy a b ε F φ = ∫ x in euclideanBox a b, freeEnergyDensity ε F φ x := rfl

/-- Unit-stiffness (`ε = 1`) split free-energy functional
`(1 / 2) * ∫ ‖spatialGrad φ x‖² + ∫ F(φ x)` on `euclideanBox a b`. -/
@[expose]
def unitFreeEnergy (a b : EuclideanSpace ℝ (Fin d)) (F : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ x‖ ^ 2) + ∫ x in euclideanBox a b, F (φ x)
theorem unitFreeEnergy_def (a b : EuclideanSpace ℝ (Fin d)) (F : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    unitFreeEnergy a b F φ =
      (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ x‖ ^ 2) +
        ∫ x in euclideanBox a b, F (φ x) := rfl

private lemma continuous_spatialGrad_of_contDiff_one {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) : Continuous (spatialGrad φ) := by
  rw [show spatialGrad φ =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap) ∘
        fderiv ℝ φ from funext (spatialGrad_eq_gradient φ)]
  exact ((InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.continuous).comp
      (hφ.fderiv_right (m := 0) le_rfl).continuous

/-- For continuous `F` and `C¹` `φ`, `freeEnergy` splits into the weighted Dirichlet energy plus
the integrated bulk potential. -/
theorem freeEnergy_eq_add (a b : EuclideanSpace ℝ (Fin d)) (ε : ℝ) {F : ℝ → ℝ}
    (hF : Continuous F) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    freeEnergy a b ε F φ =
      (ε ^ 2 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ x‖ ^ 2) +
        ∫ x in euclideanBox a b, F (φ x) := by
  have hint1 : IntegrableOn (fun x ↦ (ε ^ 2 / 2) * ‖spatialGrad φ x‖ ^ 2)
      (euclideanBox a b) volume :=
    (((continuous_spatialGrad_of_contDiff_one hφ).norm.pow 2).const_mul _
      ).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  have hint2 : IntegrableOn (fun x ↦ F (φ x)) (euclideanBox a b) volume :=
    (hF.comp hφ.continuous).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  rw [freeEnergy_def]; simp_rw [freeEnergyDensity_apply]; rw [integral_add hint1 hint2,
    integral_const_mul]

/-- At unit stiffness `ε = 1`, `freeEnergy a b 1 F φ` coincides with `unitFreeEnergy a b F φ` for
every continuous bulk potential `F` and `C¹` phase field `φ`. -/
theorem freeEnergy_one_eq_unitFreeEnergy (a b : EuclideanSpace ℝ (Fin d)) {F : ℝ → ℝ}
    (hF : Continuous F) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    freeEnergy a b 1 F φ = unitFreeEnergy a b F φ := by
  rw [freeEnergy_eq_add a b 1 hF hφ, unitFreeEnergy_def]; norm_num

/-- Variational chemical potential `-ε² * Δ φ x + f(φ x)` associated with the free energy. -/
@[expose]
def chemicalPotential (ε : ℝ) (f : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := -ε ^ 2 * Δ φ x + f (φ x)
theorem chemicalPotential_def (ε : ℝ) (f : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    chemicalPotential ε f φ = fun x ↦ -ε ^ 2 * Δ φ x + f (φ x) := rfl
@[simp, grind =] theorem chemicalPotential_apply (ε : ℝ) (f : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    chemicalPotential ε f φ x = -ε ^ 2 * Δ φ x + f (φ x) := rfl

/-- Unit-stiffness (`ε = 1`) chemical potential `-Δ φ x + f(φ x)`. -/
@[expose]
def unitChemicalPotential (f : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := -Δ φ x + f (φ x)
theorem unitChemicalPotential_def (f : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    unitChemicalPotential f φ = fun x ↦ -Δ φ x + f (φ x) := rfl
@[simp, grind =] theorem unitChemicalPotential_apply (f : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    unitChemicalPotential f φ x = -Δ φ x + f (φ x) := rfl

/-- `chemicalPotential` at `ε = 1` equals `unitChemicalPotential`. -/
theorem chemicalPotential_one (f : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    chemicalPotential 1 f φ = unitChemicalPotential f φ := by ext x; simp

/-- The quartic Ginzburg–Landau double-well bulk potential `F(φ) = (1 / 4) * (φ² - 1)²`. -/
@[expose]
def doubleWellPotential (φ : ℝ) : ℝ := (1 / 4 : ℝ) * (φ ^ 2 - 1) ^ 2
theorem doubleWellPotential_def :
    doubleWellPotential = fun φ : ℝ ↦ (1 / 4 : ℝ) * (φ ^ 2 - 1) ^ 2 := rfl
@[simp, grind =] theorem doubleWellPotential_apply (φ : ℝ) :
    doubleWellPotential φ = (1 / 4 : ℝ) * (φ ^ 2 - 1) ^ 2 := rfl

/-- Derivative `f(φ) = φ * (φ² - 1)` of `doubleWellPotential`. -/
@[expose]
def doubleWellDeriv (φ : ℝ) : ℝ := φ * (φ ^ 2 - 1)
theorem doubleWellDeriv_def : doubleWellDeriv = fun φ : ℝ ↦ φ * (φ ^ 2 - 1) := rfl
@[simp, grind =] theorem doubleWellDeriv_apply (φ : ℝ) : doubleWellDeriv φ = φ * (φ ^ 2 - 1) := rfl

/-- `doubleWellPotential` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_doubleWellPotential : ContDiff ℝ (⊤ : ℕ∞) doubleWellPotential := by
  rw [doubleWellPotential_def]; fun_prop

/-- `doubleWellPotential` is nonnegative everywhere on `ℝ`. -/
theorem doubleWellPotential_nonneg (φ : ℝ) : 0 ≤ doubleWellPotential φ := by
  rw [doubleWellPotential_apply]; positivity

/-- `doubleWellPotential` has derivative `doubleWellDeriv φ = φ * (φ² - 1)` at every `φ : ℝ`. -/
theorem hasDerivAt_doubleWellPotential (φ : ℝ) :
    HasDerivAt doubleWellPotential (doubleWellDeriv φ) φ := by
  rw [doubleWellPotential_def, doubleWellDeriv_apply]
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1) (2 * φ) φ := by
    have hm := ((hasDerivAt_id φ).fun_mul (hasDerivAt_id φ)).sub_const (1 : ℝ)
    simpa only [id_eq, ← sq] using hm.congr_deriv (by dsimp only [id_eq]; ring)
  have hquad := (hsq.fun_mul hsq).const_mul (1 / 4 : ℝ)
  simpa only [← sq] using hquad.congr_deriv (by ring)

/-- Pointwise `deriv` formula `deriv doubleWellPotential φ = doubleWellDeriv φ`. -/
@[simp, grind =] theorem deriv_doubleWellPotential (φ : ℝ) :
    deriv doubleWellPotential φ = doubleWellDeriv φ := (hasDerivAt_doubleWellPotential φ).deriv

/-- Predicate expressing that a spatial operator `G` on scalar fields is dissipative on
`euclideanBox a b` for `C²` box-periodic chemical potentials: `G μ` is continuous on the box and
`∫ x in euclideanBox a b, G μ x * μ x ≤ 0`. -/
@[expose]
def IsDissipativeBoxOp (a b : EuclideanSpace ℝ (Fin d))
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)) : Prop :=
  ∀ μ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 μ → IsBoxPeriodic a b μ →
    ContinuousOn (G μ) (euclideanBox a b) ∧ ∫ x in euclideanBox a b, G μ x * μ x ≤ 0
theorem isDissipativeBoxOp_def (a b : EuclideanSpace ℝ (Fin d))
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)) :
    IsDissipativeBoxOp a b G =
      ∀ μ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 μ → IsBoxPeriodic a b μ →
        ContinuousOn (G μ) (euclideanBox a b) ∧ ∫ x in euclideanBox a b, G μ x * μ x ≤ 0 := rfl
@[simp, grind =] theorem isDissipativeBoxOp_iff {a b : EuclideanSpace ℝ (Fin d)}
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)} :
    IsDissipativeBoxOp a b G ↔
      ∀ μ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 μ → IsBoxPeriodic a b μ →
        ContinuousOn (G μ) (euclideanBox a b) ∧ ∫ x in euclideanBox a b, G μ x * μ x ≤ 0 := Iff.rfl

/-- `G μ` is continuous on `euclideanBox a b` for any `C²` box-periodic `μ`. -/
theorem IsDissipativeBoxOp.continuousOn {a b : EuclideanSpace ℝ (Fin d)}
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G) {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ : ContDiff ℝ 2 μ) (hper : IsBoxPeriodic a b μ) :
    ContinuousOn (G μ) (euclideanBox a b) := (hG μ hμ hper).1

/-- `x ↦ G μ x * μ x` is integrable on `euclideanBox a b` for any `C²` box-periodic `μ`. -/
theorem IsDissipativeBoxOp.integrableOn_mul_self {a b : EuclideanSpace ℝ (Fin d)}
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G) {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ : ContDiff ℝ 2 μ) (hper : IsBoxPeriodic a b μ) :
    IntegrableOn (fun x ↦ G μ x * μ x) (euclideanBox a b) volume :=
  ((hG.continuousOn hμ hper).mul hμ.continuous.continuousOn).integrableOn_compact
    (isCompact_euclideanBox a b)

/-- Dissipativity inequality `∫ x in euclideanBox a b, G μ x * μ x ≤ 0` for `C²` box-periodic
`μ`. -/
theorem IsDissipativeBoxOp.integral_mul_self_nonpos {a b : EuclideanSpace ℝ (Fin d)}
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G) {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ : ContDiff ℝ 2 μ) (hper : IsBoxPeriodic a b μ) :
    ∫ x in euclideanBox a b, G μ x * μ x ≤ 0 := (hG μ hμ hper).2

/-- Unit-mobility `L²` gradient-flow operator `l2FlowOp μ x = -μ x` (`𝒢 = -I`). -/
@[expose]
def l2FlowOp (μ : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -μ x
theorem l2FlowOp_def (μ : EuclideanSpace ℝ (Fin d) → ℝ) : l2FlowOp μ = fun x ↦ -μ x := rfl
@[simp, grind =] theorem l2FlowOp_apply (μ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : l2FlowOp μ x = -μ x := rfl

/-- Allen–Cahn `L²` mobility operator `allenCahnFlowOp M μ x = -M * μ x` (`𝒢 = -M I`). -/
@[expose]
def allenCahnFlowOp (M : ℝ) (μ : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -M * μ x
theorem allenCahnFlowOp_def (M : ℝ) (μ : EuclideanSpace ℝ (Fin d) → ℝ) :
    allenCahnFlowOp M μ = fun x ↦ -M * μ x := rfl
@[simp, grind =] theorem allenCahnFlowOp_apply (M : ℝ) (μ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : allenCahnFlowOp M μ x = -M * μ x := rfl

/-- Unit-mobility `H⁻¹` gradient-flow operator `hMinusOneFlowOp μ = Δ μ` (`𝒢 = Δ`). -/
@[expose]
def hMinusOneFlowOp (μ : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ := Δ μ
theorem hMinusOneFlowOp_def (μ : EuclideanSpace ℝ (Fin d) → ℝ) : hMinusOneFlowOp μ = Δ μ := rfl
@[simp, grind =] theorem hMinusOneFlowOp_apply (μ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hMinusOneFlowOp μ x = Δ μ x := rfl

/-- Cahn–Hilliard `H⁻¹` mobility operator `cahnHilliardFlowOp M μ x = M * Δ μ x` (`𝒢 = M Δ`). -/
@[expose]
def cahnHilliardFlowOp (M : ℝ) (μ : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ M * Δ μ x
theorem cahnHilliardFlowOp_def (M : ℝ) (μ : EuclideanSpace ℝ (Fin d) → ℝ) :
    cahnHilliardFlowOp M μ = fun x ↦ M * Δ μ x := rfl
@[simp, grind =] theorem cahnHilliardFlowOp_apply (M : ℝ) (μ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : cahnHilliardFlowOp M μ x = M * Δ μ x := rfl

/-- Exact `L²` dissipation identity:
`∫ x in euclideanBox a b, l2FlowOp μ x * μ x = -∫ x in euclideanBox a b, (μ x) ^ 2`. -/
theorem integral_l2FlowOp_mul_self (a b : EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in euclideanBox a b, l2FlowOp μ x * μ x = -∫ x in euclideanBox a b, (μ x) ^ 2 := by
  simp_rw [l2FlowOp_apply, neg_mul, ← sq, integral_neg]

private lemma euclideanBox_eq_empty_of_not_forall_le {a b : EuclideanSpace ℝ (Fin d)}
    (h : ¬ ∀ i, a i ≤ b i) : euclideanBox a b = ∅ := by
  push Not at h; obtain ⟨i, hi⟩ := h; ext x
  simp only [mem_euclideanBox_iff, mem_empty_iff_false, iff_false, not_forall]
  exact ⟨i, fun hxi ↦ not_le_of_gt hi (hxi.1.trans hxi.2)⟩

/-- Exact `H⁻¹` dissipation identity for `C²` box-periodic `μ`:
`∫ x in euclideanBox a b, hMinusOneFlowOp μ x * μ x =
  -∫ x in euclideanBox a b, ‖spatialGrad μ x‖ ^ 2`. -/
theorem integral_hMinusOneFlowOp_mul_self {a b : EuclideanSpace ℝ (Fin d)}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ} (hμ : ContDiff ℝ 2 μ) (hμ_per : IsBoxPeriodic a b μ) :
    ∫ x in euclideanBox a b, hMinusOneFlowOp μ x * μ x =
      -∫ x in euclideanBox a b, ‖spatialGrad μ x‖ ^ 2 := by
  by_cases hab : ∀ i, a i ≤ b i
  · simp_rw [hMinusOneFlowOp_apply, mul_comm (Δ μ _) (μ _)]
    exact integral_mul_laplacian_self_euclideanBox_of_isBoxPeriodic hab hμ hμ_per
  · rw [euclideanBox_eq_empty_of_not_forall_le hab]; simp

/-- `l2FlowOp` (`𝒢 = -I`) is a dissipative box operator on every `euclideanBox a b`. -/
theorem isDissipativeBoxOp_l2FlowOp (a b : EuclideanSpace ℝ (Fin d)) :
    IsDissipativeBoxOp a b l2FlowOp := fun μ hμ _ ↦
  ⟨hμ.continuous.neg.continuousOn, by
    rw [integral_l2FlowOp_mul_self]; exact neg_nonpos.mpr (integral_nonneg fun _ ↦ sq_nonneg _)⟩

/-- `allenCahnFlowOp M` (`𝒢 = -M I`) is a dissipative box operator whenever `0 ≤ M`. -/
theorem isDissipativeBoxOp_allenCahnFlowOp (a b : EuclideanSpace ℝ (Fin d)) {M : ℝ}
    (hM : 0 ≤ M) : IsDissipativeBoxOp a b (allenCahnFlowOp M) := by
  intro μ hμ _; refine ⟨(continuous_const.mul hμ.continuous).continuousOn, ?_⟩
  simp_rw [show ∀ x, allenCahnFlowOp M μ x * μ x = -(M * (μ x) ^ 2) from fun x ↦ by
    rw [allenCahnFlowOp_apply]; ring, integral_neg, integral_const_mul]
  exact neg_nonpos.mpr (mul_nonneg hM (integral_nonneg fun _ ↦ sq_nonneg _))

/-- `hMinusOneFlowOp` (`𝒢 = Δ`) is a dissipative box operator on every `euclideanBox a b`. -/
theorem isDissipativeBoxOp_hMinusOneFlowOp (a b : EuclideanSpace ℝ (Fin d)) :
    IsDissipativeBoxOp a b hMinusOneFlowOp := fun μ hμ hμ_per ↦
  ⟨(hμ.laplacian (m := 0) (by norm_num)).continuous.continuousOn, by
    rw [integral_hMinusOneFlowOp_mul_self hμ hμ_per]
    exact neg_nonpos.mpr (integral_nonneg fun _ ↦ sq_nonneg _)⟩

/-- `cahnHilliardFlowOp M` (`𝒢 = M Δ`) is a dissipative box operator whenever `0 ≤ M`. -/
theorem isDissipativeBoxOp_cahnHilliardFlowOp (a b : EuclideanSpace ℝ (Fin d)) {M : ℝ}
    (hM : 0 ≤ M) : IsDissipativeBoxOp a b (cahnHilliardFlowOp M) := by
  intro μ hμ hμ_per
  have hcont : Continuous (Δ μ) := (hμ.laplacian (m := 0) (by norm_num)).continuous
  refine ⟨(continuous_const.mul hcont).continuousOn, ?_⟩
  simp_rw [show ∀ x, cahnHilliardFlowOp M μ x * μ x = M * (hMinusOneFlowOp μ x * μ x) from
    fun x ↦ by rw [cahnHilliardFlowOp_apply, hMinusOneFlowOp_apply, mul_assoc]]
  rw [integral_const_mul, integral_hMinusOneFlowOp_mul_self hμ hμ_per, mul_neg]
  exact neg_nonpos.mpr (mul_nonneg hM (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Counterexample confirming the sign convention `𝒢 = -I` rather than `𝒢 = +I`: on `[0, 2π]ᵈ`,
the positive identity operator `μ ↦ μ` is not dissipative. -/
theorem not_isDissipativeBoxOp_id (d : ℕ) :
    ¬ IsDissipativeBoxOp (0 : EuclideanSpace ℝ (Fin d)) (twoPiVec d) id := by
  intro hid
  have hle := (hid (fun _ ↦ 1) contDiff_const (IsBoxPeriodic.const _ _ 1)).2
  simp only [id_eq, mul_one, setIntegral_const, smul_eq_mul] at hle
  linarith [volume_real_euclideanBox_zero_twoPiVec_pos d]

end FreeEnergyAndOperators

/-! ### 2. Continuous Gradient Flow System, Energy Dissipation, and Mass Conservation -/

section ContinuousGradientFlow

variable {d : ℕ}

/-- Pointwise continuous gradient-flow system at time `t`:
`∂_t φ(t, x) = G(μ t)(x)` with `μ(t, x) = -ε² Δ φ(t, x) + f(φ(t, x))`. -/
@[expose]
def IsGradientFlowSolution
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (ε : ℝ) (f : ℝ → ℝ) (φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) : Prop :=
  ∀ x, deriv (fun s ↦ φ s x) t = G (μ t) x ∧ μ t x = chemicalPotential ε f (φ t) x
theorem isGradientFlowSolution_def
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (ε : ℝ) (f : ℝ → ℝ) (φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    IsGradientFlowSolution G ε f φ μ t =
      ∀ x, deriv (fun s ↦ φ s x) t = G (μ t) x ∧ μ t x = chemicalPotential ε f (φ t) x := rfl
@[simp, grind =] theorem isGradientFlowSolution_iff
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {ε : ℝ} {f : ℝ → ℝ} {φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} :
    IsGradientFlowSolution G ε f φ μ t ↔
      ∀ x, deriv (fun s ↦ φ s x) t = G (μ t) x ∧ μ t x = chemicalPotential ε f (φ t) x := Iff.rfl

/-- Unit-stiffness (`ε = 1`) continuous gradient-flow system:
`∂_t φ(t, x) = G(μ t)(x)` and `μ(t, x) = -Δ φ(t, x) + f(φ(t, x))`. -/
@[expose]
def IsUnitGradientFlowSolution
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : ℝ → ℝ) (φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) : Prop :=
  ∀ x, deriv (fun s ↦ φ s x) t = G (μ t) x ∧ μ t x = -Δ (φ t) x + f (φ t x)
theorem isUnitGradientFlowSolution_def
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : ℝ → ℝ) (φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    IsUnitGradientFlowSolution G f φ μ t =
      ∀ x, deriv (fun s ↦ φ s x) t = G (μ t) x ∧ μ t x = -Δ (φ t) x + f (φ t x) := rfl
@[simp, grind =] theorem isUnitGradientFlowSolution_iff
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {f : ℝ → ℝ} {φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} :
    IsUnitGradientFlowSolution G f φ μ t ↔
      ∀ x, deriv (fun s ↦ φ s x) t = G (μ t) x ∧ μ t x = -Δ (φ t) x + f (φ t x) := Iff.rfl

/-- At `ε = 1`, `IsGradientFlowSolution` coincides with `IsUnitGradientFlowSolution`. -/
theorem isGradientFlowSolution_one_iff_isUnitGradientFlowSolution
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {f : ℝ → ℝ} {φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} :
    IsGradientFlowSolution G 1 f φ μ t ↔ IsUnitGradientFlowSolution G f φ μ t := by simp

/-- Continuous Allen–Cahn phase-field equation `∂_t φ = -M μ`, `μ = -ε² Δ φ + f(φ)`. -/
@[expose]
def IsAllenCahnSolution (M ε : ℝ) (f : ℝ → ℝ)
    (φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) : Prop :=
  IsGradientFlowSolution (allenCahnFlowOp M) ε f φ μ t
theorem isAllenCahnSolution_def (M ε : ℝ) (f : ℝ → ℝ)
    (φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    IsAllenCahnSolution M ε f φ μ t = IsGradientFlowSolution (allenCahnFlowOp M) ε f φ μ t := rfl
@[simp, grind =] theorem isAllenCahnSolution_iff {M ε : ℝ} {f : ℝ → ℝ}
    {φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} :
    IsAllenCahnSolution M ε f φ μ t ↔
      ∀ x, deriv (fun s ↦ φ s x) t = -M * μ t x ∧
        μ t x = -ε ^ 2 * Δ (φ t) x + f (φ t x) := by simp [IsAllenCahnSolution]

/-- Continuous Cahn–Hilliard phase-field equation `∂_t φ = M Δ μ`, `μ = -ε² Δ φ + f(φ)`. -/
@[expose]
def IsCahnHilliardSolution (M ε : ℝ) (f : ℝ → ℝ)
    (φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) : Prop :=
  IsGradientFlowSolution (cahnHilliardFlowOp M) ε f φ μ t
theorem isCahnHilliardSolution_def (M ε : ℝ) (f : ℝ → ℝ)
    (φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    IsCahnHilliardSolution M ε f φ μ t =
      IsGradientFlowSolution (cahnHilliardFlowOp M) ε f φ μ t := rfl
@[simp, grind =] theorem isCahnHilliardSolution_iff {M ε : ℝ} {f : ℝ → ℝ}
    {φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} :
    IsCahnHilliardSolution M ε f φ μ t ↔
      ∀ x, deriv (fun s ↦ φ s x) t = M * Δ (μ t) x ∧
        μ t x = -ε ^ 2 * Δ (φ t) x + f (φ t x) := by simp [IsCahnHilliardSolution]

private lemma continuous_deriv_time_of_contDiff_one
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (t₀ : ℝ) :
    Continuous (fun x ↦ deriv (fun s ↦ φ s x) t₀) := by
  have hEq : (fun x ↦ deriv (fun s ↦ φ s x) t₀) = fun x ↦
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))))
        (fderiv ℝ (Function.uncurry φ) (t₀, x)) := funext fun x ↦ by
    have hd : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x) :=
      hφ.differentiable one_ne_zero (t₀, x)
    have hinl : HasFDerivAt (fun s : ℝ ↦ (s, x)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) t₀ :=
      (hasFDerivAt_id t₀).prodMk (hasFDerivAt_const x t₀)
    have hc : HasDerivAt (fun s ↦ φ s x)
        (fderiv ℝ (Function.uncurry φ) (t₀, x) (1, 0)) t₀ := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] using
        (hd.hasFDerivAt.comp t₀ hinl).hasDerivAt
    exact hc.deriv
  rw [hEq]
  exact (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp
    ((hφ.fderiv_right (m := 0) le_rfl).continuous.comp (continuous_const.prodMk continuous_id))

/-- **Continuous free-energy rate identity**: along a `C²` space-time box-periodic trajectory `φ`
solving `IsGradientFlowSolution G ε f φ μ t₀` with `F` of class `C¹` and `deriv F = f`,
`t ↦ freeEnergy a b ε F (φ t)` has derivative `∫ x in euclideanBox a b, G (μ t₀) x * μ t₀ x` at
`t₀`. -/
theorem hasDerivAt_freeEnergy_of_isGradientFlowSolution
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {ε : ℝ} {F f : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hf : ∀ s, deriv F s = f s)
    {φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hφ_per : ∀ t, IsBoxPeriodic a b (φ t)) {t₀ : ℝ}
    (hsol : IsGradientFlowSolution G ε f φ μ t₀) :
    HasDerivAt (fun t ↦ freeEnergy a b ε F (φ t))
      (∫ x in euclideanBox a b, G (μ t₀) x * μ t₀ x) t₀ := by
  have hsplit : (fun t ↦ freeEnergy a b ε F (φ t)) = fun t ↦
      ε ^ 2 * ((1 / 2) * ∫ x in euclideanBox a b, ‖spatialGrad (φ t) x‖ ^ 2) +
        ∫ x in euclideanBox a b, F (φ t x) := funext fun t ↦ by
    have hφt : ContDiff ℝ 1 (φ t) :=
      (hφ.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
    rw [freeEnergy_eq_add a b ε hF.continuous hφt]; ring
  have hd_dir := (hasDerivAt_half_integral_norm_spatialGrad_sq_euclideanBox
    hab hφ hφ_per t₀).const_mul (ε ^ 2)
  have hd_pot := hasDerivAt_integral_comp_euclideanBox hab hF (hφ.of_le (by norm_num)) t₀
  have hd_sum := hd_dir.fun_add hd_pot
  rw [← hsplit] at hd_sum
  have hdt_cont : Continuous (fun x ↦ deriv (fun s ↦ φ s x) t₀) :=
    continuous_deriv_time_of_contDiff_one (hφ.of_le (by norm_num)) t₀
  have hφt₀_cd : ContDiff ℝ 2 (φ t₀) := hφ.comp (contDiff_const.prodMk contDiff_id)
  have hint1 : IntegrableOn
      (fun x ↦ ε ^ 2 * (deriv (fun s ↦ φ s x) t₀ * (-Δ (φ t₀) x)))
      (euclideanBox a b) volume :=
    ((hdt_cont.mul (hφt₀_cd.laplacian (m := 0) (by norm_num)).continuous.neg).const_mul _
      ).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  have hint2 : IntegrableOn
      (fun x ↦ deriv F (φ t₀ x) * deriv (fun s ↦ φ s x) t₀)
      (euclideanBox a b) volume :=
    (((hF.continuous_deriv le_rfl).comp hφt₀_cd.continuous).mul hdt_cont
      ).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  refine hd_sum.congr_deriv ?_
  rw [← integral_const_mul, ← integral_add hint1 hint2]
  refine setIntegral_congr_fun (isClosed_euclideanBox a b).measurableSet fun x _ ↦ ?_
  obtain ⟨hdt_x, hμ_x⟩ := hsol x
  rw [hf (φ t₀ x), hdt_x, hμ_x, chemicalPotential_apply]; ring

/-- **Continuous free-energy dissipation inequality**: when `G` satisfies `IsDissipativeBoxOp a b G`
and `μ t₀` is `C²` box-periodic, the time derivative of `freeEnergy a b ε F (φ t)` at `t₀` is
nonpositive. -/
theorem deriv_freeEnergy_nonpos_of_isGradientFlowSolution
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G) {ε : ℝ} {F f : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hf : ∀ s, deriv F s = f s)
    {φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hφ_per : ∀ t, IsBoxPeriodic a b (φ t)) {t₀ : ℝ}
    (hμ : ContDiff ℝ 2 (μ t₀)) (hμ_per : IsBoxPeriodic a b (μ t₀))
    (hsol : IsGradientFlowSolution G ε f φ μ t₀) :
    deriv (fun t ↦ freeEnergy a b ε F (φ t)) t₀ ≤ 0 := by
  rw [(hasDerivAt_freeEnergy_of_isGradientFlowSolution hab hF hf hφ hφ_per hsol).deriv]
  exact hG.integral_mul_self_nonpos hμ hμ_per

/-- **Unit-stiffness continuous free-energy rate identity**: along a `C²` space-time box-periodic
solution of `IsUnitGradientFlowSolution G f φ μ t₀`, `t ↦ unitFreeEnergy a b F (φ t)` has
derivative `∫ x in euclideanBox a b, G (μ t₀) x * μ t₀ x` at `t₀`. -/
theorem hasDerivAt_unitFreeEnergy_of_isUnitGradientFlowSolution
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {F f : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hf : ∀ s, deriv F s = f s)
    {φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hφ_per : ∀ t, IsBoxPeriodic a b (φ t)) {t₀ : ℝ}
    (hsol : IsUnitGradientFlowSolution G f φ μ t₀) :
    HasDerivAt (fun t ↦ unitFreeEnergy a b F (φ t))
      (∫ x in euclideanBox a b, G (μ t₀) x * μ t₀ x) t₀ := by
  rw [show (fun t ↦ unitFreeEnergy a b F (φ t)) = fun t ↦ freeEnergy a b 1 F (φ t) from
    funext fun t ↦ (freeEnergy_one_eq_unitFreeEnergy a b hF.continuous
      ((hφ.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id))).symm]
  exact hasDerivAt_freeEnergy_of_isGradientFlowSolution hab hF hf hφ hφ_per
    (isGradientFlowSolution_one_iff_isUnitGradientFlowSolution.mpr hsol)

/-- **Unit-stiffness continuous free-energy dissipation inequality**: when
`IsDissipativeBoxOp a b G` holds and `μ t₀` is `C²` box-periodic,
`deriv (fun t ↦ unitFreeEnergy a b F (φ t)) t₀ ≤ 0`. -/
theorem deriv_unitFreeEnergy_nonpos_of_isUnitGradientFlowSolution
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G) {F f : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hf : ∀ s, deriv F s = f s)
    {φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hφ_per : ∀ t, IsBoxPeriodic a b (φ t)) {t₀ : ℝ}
    (hμ : ContDiff ℝ 2 (μ t₀)) (hμ_per : IsBoxPeriodic a b (μ t₀))
    (hsol : IsUnitGradientFlowSolution G f φ μ t₀) :
    deriv (fun t ↦ unitFreeEnergy a b F (φ t)) t₀ ≤ 0 := by
  rw [(hasDerivAt_unitFreeEnergy_of_isUnitGradientFlowSolution hab hF hf hφ hφ_per hsol).deriv]
  exact hG.integral_mul_self_nonpos hμ hμ_per

/-- **Continuous Cahn–Hilliard mass conservation**: for a `C¹` space-time field `φ` solving
`IsGradientFlowSolution (cahnHilliardFlowOp M) ε f φ μ t₀` with `μ t₀` of class `C²` and
box-periodic on `euclideanBox a b` (`∀ i, a i ≤ b i`), the total mass
`t ↦ ∫ x in euclideanBox a b, φ t x` has zero derivative at `t₀`. -/
theorem hasDerivAt_mass_cahnHilliardFlowOp_eq_zero
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {M ε : ℝ} {f : ℝ → ℝ} {φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t₀ : ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hμ : ContDiff ℝ 2 (μ t₀)) (hμ_per : IsBoxPeriodic a b (μ t₀))
    (hsol : IsGradientFlowSolution (cahnHilliardFlowOp M) ε f φ μ t₀) :
    HasDerivAt (fun t ↦ ∫ x in euclideanBox a b, φ t x) 0 t₀ := by
  refine (hasDerivAt_integral_comp_euclideanBox hab contDiff_id hφ t₀).congr_deriv ?_
  have hpw : ∀ x, deriv (id : ℝ → ℝ) (φ t₀ x) * deriv (fun t ↦ φ t x) t₀ =
      M * Δ (μ t₀) x := fun x ↦ by
    rw [deriv_id, one_mul, (hsol x).1, cahnHilliardFlowOp_apply]
  simp_rw [hpw]
  rw [integral_const_mul, integral_laplacian_euclideanBox_eq_zero_of_isBoxPeriodic hab hμ hμ_per,
    mul_zero]

end ContinuousGradientFlow

/-! ### 3. Continuous and Semi-Discrete Invariant Energy Quadratization (IEQ) -/

section IEQ

variable {d : ℕ}

/-- IEQ scalar auxiliary transformation `r(φ) = √(F(φ) + A₁)`. -/
@[expose]
def ieqAux (F : ℝ → ℝ) (A₁ φ : ℝ) : ℝ := Real.sqrt (F φ + A₁)
theorem ieqAux_def (F : ℝ → ℝ) (A₁ : ℝ) : ieqAux F A₁ = fun φ ↦ Real.sqrt (F φ + A₁) := rfl
@[simp, grind =] theorem ieqAux_apply (F : ℝ → ℝ) (A₁ φ : ℝ) :
    ieqAux F A₁ φ = Real.sqrt (F φ + A₁) := rfl

/-- IEQ chain-rule weight `P(φ) = f(φ) / (2 * √(F(φ) + A₁))`. -/
@[expose]
def ieqWeight (F f : ℝ → ℝ) (A₁ φ : ℝ) : ℝ := f φ / (2 * Real.sqrt (F φ + A₁))
theorem ieqWeight_def (F f : ℝ → ℝ) (A₁ : ℝ) :
    ieqWeight F f A₁ = fun φ ↦ f φ / (2 * Real.sqrt (F φ + A₁)) := rfl
@[simp, grind =] theorem ieqWeight_apply (F f : ℝ → ℝ) (A₁ φ : ℝ) :
    ieqWeight F f A₁ φ = f φ / (2 * Real.sqrt (F φ + A₁)) := rfl

/-- Quadratization identity `(ieqAux F A₁ φ)² = F φ + A₁` when `0 ≤ F φ + A₁`. -/
theorem ieqAux_sq_of_nonneg {F : ℝ → ℝ} {A₁ φ : ℝ} (hnn : 0 ≤ F φ + A₁) :
    (ieqAux F A₁ φ) ^ 2 = F φ + A₁ := Real.sq_sqrt hnn

/-- Quadratization identity `(ieqAux F A₁ φ)² = F φ + A₁` when `0 < F φ + A₁`. -/
theorem ieqAux_sq {F : ℝ → ℝ} {A₁ φ : ℝ} (hpos : 0 < F φ + A₁) :
    (ieqAux F A₁ φ) ^ 2 = F φ + A₁ := ieqAux_sq_of_nonneg hpos.le

/-- Nonlinear factorization identity `2 * ieqAux F A₁ φ * ieqWeight F f A₁ φ = f φ` under strict
positivity `0 < F φ + A₁`. -/
theorem two_mul_ieqAux_mul_ieqWeight {F f : ℝ → ℝ} {A₁ φ : ℝ} (hpos : 0 < F φ + A₁) :
    2 * ieqAux F A₁ φ * ieqWeight F f A₁ φ = f φ := by
  rw [ieqAux_apply, ieqWeight_apply,
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hpos).ne')]

/-- Chain-rule derivative `HasDerivAt (ieqAux F A₁) (ieqWeight F f A₁ φ) φ` when `F` has derivative
`f φ` at `φ` and `0 < F φ + A₁`. -/
theorem hasDerivAt_ieqAux {F f : ℝ → ℝ} {A₁ φ : ℝ} (hF : HasDerivAt F (f φ) φ)
    (hpos : 0 < F φ + A₁) : HasDerivAt (ieqAux F A₁) (ieqWeight F f A₁ φ) φ := by
  simpa only [Function.comp_def, ieqAux_def, ieqWeight_apply, one_div_mul_eq_div] using
    (Real.hasDerivAt_sqrt hpos.ne').comp φ (hF.add_const A₁)

/-- Continuous IEQ reformulated gradient-flow system at time `t`:
`∂_t φ = G μ`, `μ = -Δ φ + 2 r P`, `∂_t r = P * ∂_t φ`, and `P = ieqWeight F f A₁ φ`. -/
@[expose]
def IsIEQFlowSolution
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (F f : ℝ → ℝ) (A₁ : ℝ) (φ μ r P : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) : Prop :=
  ∀ x, deriv (fun s ↦ φ s x) t = G (μ t) x ∧
    μ t x = -Δ (φ t) x + 2 * r t x * P t x ∧
    deriv (fun s ↦ r s x) t = P t x * deriv (fun s ↦ φ s x) t ∧
    P t x = ieqWeight F f A₁ (φ t x)
theorem isIEQFlowSolution_def
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (F f : ℝ → ℝ) (A₁ : ℝ) (φ μ r P : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    IsIEQFlowSolution G F f A₁ φ μ r P t =
      ∀ x, deriv (fun s ↦ φ s x) t = G (μ t) x ∧
        μ t x = -Δ (φ t) x + 2 * r t x * P t x ∧
        deriv (fun s ↦ r s x) t = P t x * deriv (fun s ↦ φ s x) t ∧
        P t x = ieqWeight F f A₁ (φ t x) := rfl
@[simp, grind =] theorem isIEQFlowSolution_iff
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {F f : ℝ → ℝ} {A₁ : ℝ} {φ μ r P : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} :
    IsIEQFlowSolution G F f A₁ φ μ r P t ↔
      ∀ x, deriv (fun s ↦ φ s x) t = G (μ t) x ∧
        μ t x = -Δ (φ t) x + 2 * r t x * P t x ∧
        deriv (fun s ↦ r s x) t = P t x * deriv (fun s ↦ φ s x) t ∧
        P t x = ieqWeight F f A₁ (φ t x) := Iff.rfl

/-- Every continuous IEQ solution with `r t x = ieqAux F A₁ (φ t x)` and `0 < F (φ t x) + A₁`
solves the original unit-stiffness gradient-flow system `IsUnitGradientFlowSolution`. -/
theorem IsIEQFlowSolution.isUnitGradientFlowSolution
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {F f : ℝ → ℝ} {A₁ : ℝ} {φ μ r P : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    (hieq : IsIEQFlowSolution G F f A₁ φ μ r P t)
    (hr : ∀ x, r t x = ieqAux F A₁ (φ t x)) (hpos : ∀ x, 0 < F (φ t x) + A₁) :
    IsUnitGradientFlowSolution G f φ μ t := fun x ↦ by
  obtain ⟨hφ_t, hμ_t, _, hP_t⟩ := hieq x
  exact ⟨hφ_t, by rw [hμ_t, hr x, hP_t, two_mul_ieqAux_mul_ieqWeight (hpos x)]⟩

/-- **Exact equivalence between the continuous IEQ system and the unit gradient-flow system** when
`r(s, x) = ieqAux F A₁ (φ(s, x))`, `P(t, x) = ieqWeight F f A₁ (φ(t, x))`, `0 < F(φ(t, x)) + A₁`,
`HasDerivAt F (f(φ(t, x))) (φ(t, x))`, and `s ↦ φ s x` is differentiable at `t`. -/
theorem isIEQFlowSolution_iff_isUnitGradientFlowSolution
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {F f : ℝ → ℝ} {A₁ : ℝ} {φ μ r P : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    (hF : ∀ x, HasDerivAt F (f (φ t x)) (φ t x)) (hpos : ∀ x, 0 < F (φ t x) + A₁)
    (hφ_diff : ∀ x, DifferentiableAt ℝ (fun s ↦ φ s x) t)
    (hr : ∀ s x, r s x = ieqAux F A₁ (φ s x)) (hP : ∀ x, P t x = ieqWeight F f A₁ (φ t x)) :
    IsIEQFlowSolution G F f A₁ φ μ r P t ↔ IsUnitGradientFlowSolution G f φ μ t := by
  refine ⟨fun hieq ↦ hieq.isUnitGradientFlowSolution (hr t) hpos, fun hgf x ↦ ?_⟩
  obtain ⟨hφ_t, hμ_t⟩ := hgf x
  refine ⟨hφ_t, ?_, ?_, hP x⟩
  · rw [hμ_t, hr t x, hP x, two_mul_ieqAux_mul_ieqWeight (hpos x)]
  · have hr_fun : (fun s ↦ r s x) = (ieqAux F A₁) ∘ (fun s ↦ φ s x) := funext fun s ↦ hr s x
    rw [hr_fun, ((hasDerivAt_ieqAux (hF x) (hpos x)).comp t (hφ_diff x).hasDerivAt).deriv, hP x]

/-- Weight-parametric first-order semi-discrete IEQ step:
`(φ_new - φ_old) / Δt = G μ_new`, `μ_new = -Δ φ_new + 2 r_new P_old`, and
`r_new - r_old = P_old * (φ_new - φ_old)`. -/
@[expose]
def IsIEQStepWithWeight (Δt : ℝ)
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (P_old φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x, (φ_new x - φ_old x) / Δt = G μ_new x ∧
    μ_new x = -Δ φ_new x + 2 * r_new x * P_old x ∧
    r_new x - r_old x = P_old x * (φ_new x - φ_old x)
theorem isIEQStepWithWeight_def (Δt : ℝ)
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (P_old φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsIEQStepWithWeight Δt G P_old φ_old r_old φ_new μ_new r_new =
      ∀ x, (φ_new x - φ_old x) / Δt = G μ_new x ∧
        μ_new x = -Δ φ_new x + 2 * r_new x * P_old x ∧
        r_new x - r_old x = P_old x * (φ_new x - φ_old x) := rfl
@[simp, grind =] theorem isIEQStepWithWeight_iff {Δt : ℝ}
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {P_old φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsIEQStepWithWeight Δt G P_old φ_old r_old φ_new μ_new r_new ↔
      ∀ x, (φ_new x - φ_old x) / Δt = G μ_new x ∧
        μ_new x = -Δ φ_new x + 2 * r_new x * P_old x ∧
        r_new x - r_old x = P_old x * (φ_new x - φ_old x) := Iff.rfl

/-- First-order semi-discrete IEQ scheme step with explicit weight
`P_old x = ieqWeight F f A₁ (φ_old x)`. -/
@[expose]
def IsIEQStep (Δt : ℝ)
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (F f : ℝ → ℝ) (A₁ : ℝ)
    (φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsIEQStepWithWeight Δt G (fun x ↦ ieqWeight F f A₁ (φ_old x)) φ_old r_old φ_new μ_new r_new
theorem isIEQStep_def (Δt : ℝ)
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (F f : ℝ → ℝ) (A₁ : ℝ)
    (φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsIEQStep Δt G F f A₁ φ_old r_old φ_new μ_new r_new =
      IsIEQStepWithWeight Δt G (fun x ↦ ieqWeight F f A₁ (φ_old x))
        φ_old r_old φ_new μ_new r_new := rfl

/-- Characterization of `IsIEQStep` as `IsIEQStepWithWeight` at `ieqWeight F f A₁ ∘ φ_old`. -/
theorem isIEQStep_iff_isIEQStepWithWeight {Δt : ℝ}
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {F f : ℝ → ℝ} {A₁ : ℝ}
    {φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsIEQStep Δt G F f A₁ φ_old r_old φ_new μ_new r_new ↔
      IsIEQStepWithWeight Δt G (fun x ↦ ieqWeight F f A₁ (φ_old x))
        φ_old r_old φ_new μ_new r_new := Iff.rfl

@[simp, grind =] theorem isIEQStep_iff {Δt : ℝ}
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {F f : ℝ → ℝ} {A₁ : ℝ}
    {φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsIEQStep Δt G F f A₁ φ_old r_old φ_new μ_new r_new ↔
      ∀ x, (φ_new x - φ_old x) / Δt = G μ_new x ∧
        μ_new x = -Δ φ_new x +
          2 * r_new x * (f (φ_old x) / (2 * Real.sqrt (F (φ_old x) + A₁))) ∧
        r_new x - r_old x =
          (f (φ_old x) / (2 * Real.sqrt (F (φ_old x) + A₁))) * (φ_new x - φ_old x) := by
  simp [isIEQStep_def]

/-- IEQ modified energy `(1 / 2) * ∫ ‖spatialGrad φ x‖² + ∫ (r x)²` on `euclideanBox a b`. -/
@[expose]
def ieqModifiedEnergy (a b : EuclideanSpace ℝ (Fin d))
    (φ r : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ x‖ ^ 2) + ∫ x in euclideanBox a b, (r x) ^ 2
theorem ieqModifiedEnergy_def (a b : EuclideanSpace ℝ (Fin d))
    (φ r : EuclideanSpace ℝ (Fin d) → ℝ) :
    ieqModifiedEnergy a b φ r =
      (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ x‖ ^ 2) +
        ∫ x in euclideanBox a b, (r x) ^ 2 := rfl

/-- Exact consistency of `ieqModifiedEnergy` with `unitFreeEnergy` when `r x = ieqAux F A₁ (φ x)`
and `0 ≤ F (φ x) + A₁`: `ieqModifiedEnergy a b φ r` equals `unitFreeEnergy a b F φ` shifted by the
constant `A₁ * volume.real (euclideanBox a b)`. -/
theorem ieqModifiedEnergy_eq_unitFreeEnergy_add (a b : EuclideanSpace ℝ (Fin d))
    {F : ℝ → ℝ} (hF : Continuous F) {A₁ : ℝ} {φ r : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hr : ∀ x ∈ euclideanBox a b, r x = ieqAux F A₁ (φ x))
    (hnn : ∀ x ∈ euclideanBox a b, 0 ≤ F (φ x) + A₁) :
    ieqModifiedEnergy a b φ r =
      unitFreeEnergy a b F φ + A₁ * volume.real (euclideanBox a b) := by
  have hintF : IntegrableOn (fun x ↦ F (φ x)) (euclideanBox a b) volume :=
    (hF.comp hφ.continuous).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  have hintA : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ A₁) (euclideanBox a b) volume :=
    integrableOn_const (isCompact_euclideanBox a b).measure_lt_top.ne
  have hsq_eq : ∫ x in euclideanBox a b, (r x) ^ 2 = ∫ x in euclideanBox a b, (F (φ x) + A₁) :=
    setIntegral_congr_fun (isClosed_euclideanBox a b).measurableSet fun x hx ↦ by
      rw [hr x hx, ieqAux_sq_of_nonneg (hnn x hx)]
  rw [ieqModifiedEnergy_def, unitFreeEnergy_def, hsq_eq, integral_add hintF hintA,
    setIntegral_const, smul_eq_mul, mul_comm (volume.real _), add_assoc]

/-- **Exact discrete energy-dissipation identity for a weight-parametric IEQ step**:
`(ieqModifiedEnergy a b φ_new r_new - ieqModifiedEnergy a b φ_old r_old)` plus the numerical
dissipation `(1 / 2) * ∫ ‖∇φ_new - ∇φ_old‖² + ∫ (r_new - r_old)²` equals
`Δt * ∫ G μ_new x * μ_new x`. -/
theorem ieqModifiedEnergy_sub_eq_of_isIEQStepWithWeight
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt : ℝ} (hΔt : Δt ≠ 0)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {P_old φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_old : ContDiff ℝ 2 φ_old) (hφ_new : ContDiff ℝ 2 φ_new)
    (hφ_old_per : IsBoxPeriodic a b φ_old) (hφ_new_per : IsBoxPeriodic a b φ_new)
    (hr_old : ContinuousOn r_old (euclideanBox a b))
    (hr_new : ContinuousOn r_new (euclideanBox a b))
    (hstep : IsIEQStepWithWeight Δt G P_old φ_old r_old φ_new μ_new r_new) :
    ieqModifiedEnergy a b φ_new r_new - ieqModifiedEnergy a b φ_old r_old +
        (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ_new x - spatialGrad φ_old x‖ ^ 2) +
        (∫ x in euclideanBox a b, (r_new x - r_old x) ^ 2) =
      Δt * ∫ x in euclideanBox a b, G μ_new x * μ_new x := by
  have hpw : ∀ x, Δt * (G μ_new x * μ_new x) =
      (φ_new x - φ_old x) * (-Δ φ_new x) +
        ((r_new x) ^ 2 - (r_old x) ^ 2 + (r_new x - r_old x) ^ 2) := fun x ↦ by
    obtain ⟨h1, h2, h3⟩ := hstep x
    have hdiff : φ_new x - φ_old x = Δt * G μ_new x := by rw [← h1, mul_div_cancel₀ _ hΔt]
    calc Δt * (G μ_new x * μ_new x)
        = (φ_new x - φ_old x) * μ_new x := by rw [hdiff]; ring
      _ = (φ_new x - φ_old x) * (-Δ φ_new x) +
            2 * r_new x * (P_old x * (φ_new x - φ_old x)) := by rw [h2]; ring
      _ = (φ_new x - φ_old x) * (-Δ φ_new x) +
            ((r_new x) ^ 2 - (r_old x) ^ 2 + (r_new x - r_old x) ^ 2) := by rw [← h3]; ring
  have hint_lap : IntegrableOn (fun x ↦ (φ_new x - φ_old x) * (-Δ φ_new x))
      (euclideanBox a b) volume :=
    ((hφ_new.continuous.sub hφ_old.continuous).mul
      (hφ_new.laplacian (m := 0) (by norm_num)).continuous.neg).continuousOn.integrableOn_compact
      (isCompact_euclideanBox a b)
  have hint_rn : IntegrableOn (fun x ↦ (r_new x) ^ 2) (euclideanBox a b) volume :=
    (hr_new.pow 2).integrableOn_compact (isCompact_euclideanBox a b)
  have hint_ro : IntegrableOn (fun x ↦ (r_old x) ^ 2) (euclideanBox a b) volume :=
    (hr_old.pow 2).integrableOn_compact (isCompact_euclideanBox a b)
  have hint_rd : IntegrableOn (fun x ↦ (r_new x - r_old x) ^ 2) (euclideanBox a b) volume :=
    ((hr_new.sub hr_old).pow 2).integrableOn_compact (isCompact_euclideanBox a b)
  rw [← integral_const_mul Δt]; simp_rw [hpw]
  have hs1 := integral_add hint_lap ((hint_rn.sub hint_ro).add hint_rd)
  have hs2 := integral_add (hint_rn.sub hint_ro) hint_rd
  have hs3 := integral_sub hint_rn hint_ro
  dsimp only [Pi.add_apply, Pi.sub_apply] at hs1 hs2 hs3
  rw [hs1, hs2, hs3, integral_sub_mul_neg_laplacian_euclideanBox_of_isBoxPeriodic
    hab hφ_new hφ_old hφ_new_per hφ_old_per, ieqModifiedEnergy_def, ieqModifiedEnergy_def]; ring

/-- **Unconditional discrete energy dissipation for `IsIEQStepWithWeight`**: for any `0 < Δt` and
dissipative box operator `G`,
`ieqModifiedEnergy a b φ_new r_new ≤ ieqModifiedEnergy a b φ_old r_old`. -/
theorem ieqModifiedEnergy_le_of_isIEQStepWithWeight
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt : ℝ} (hΔt : 0 < Δt)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G)
    {P_old φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_old : ContDiff ℝ 2 φ_old) (hφ_new : ContDiff ℝ 2 φ_new)
    (hφ_old_per : IsBoxPeriodic a b φ_old) (hφ_new_per : IsBoxPeriodic a b φ_new)
    (hr_old : ContinuousOn r_old (euclideanBox a b))
    (hr_new : ContinuousOn r_new (euclideanBox a b))
    (hμ_new : ContDiff ℝ 2 μ_new) (hμ_new_per : IsBoxPeriodic a b μ_new)
    (hstep : IsIEQStepWithWeight Δt G P_old φ_old r_old φ_new μ_new r_new) :
    ieqModifiedEnergy a b φ_new r_new ≤ ieqModifiedEnergy a b φ_old r_old := by
  have hid := ieqModifiedEnergy_sub_eq_of_isIEQStepWithWeight hab hΔt.ne'
    hφ_old hφ_new hφ_old_per hφ_new_per hr_old hr_new hstep
  have hdiss : Δt * (∫ x in euclideanBox a b, G μ_new x * μ_new x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hΔt.le (hG.integral_mul_self_nonpos hμ_new hμ_new_per)
  have hnn1 : 0 ≤ ∫ x in euclideanBox a b, ‖spatialGrad φ_new x - spatialGrad φ_old x‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∫ x in euclideanBox a b, (r_new x - r_old x) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- **Unconditional discrete energy dissipation for the semi-discrete IEQ scheme (`IsIEQStep`)**:
`ieqModifiedEnergy a b φ_new r_new ≤ ieqModifiedEnergy a b φ_old r_old` for every `0 < Δt`. -/
theorem ieqModifiedEnergy_le_of_isIEQStep
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt : ℝ} (hΔt : 0 < Δt)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G) {F f : ℝ → ℝ} {A₁ : ℝ}
    {φ_old r_old φ_new μ_new r_new : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_old : ContDiff ℝ 2 φ_old) (hφ_new : ContDiff ℝ 2 φ_new)
    (hφ_old_per : IsBoxPeriodic a b φ_old) (hφ_new_per : IsBoxPeriodic a b φ_new)
    (hr_old : ContinuousOn r_old (euclideanBox a b))
    (hr_new : ContinuousOn r_new (euclideanBox a b))
    (hμ_new : ContDiff ℝ 2 μ_new) (hμ_new_per : IsBoxPeriodic a b μ_new)
    (hstep : IsIEQStep Δt G F f A₁ φ_old r_old φ_new μ_new r_new) :
    ieqModifiedEnergy a b φ_new r_new ≤ ieqModifiedEnergy a b φ_old r_old :=
  ieqModifiedEnergy_le_of_isIEQStepWithWeight hab hΔt hG
    hφ_old hφ_new hφ_old_per hφ_new_per hr_old hr_new hμ_new hμ_new_per hstep

end IEQ

/-! ### 4. One-Dimensional `L`-Smoothness and Quadratic Upper Bounds -/

section LSmooth1D

/-- Global one-dimensional `L`-smoothness of `c : ℝ → ℝ`: `0 ≤ L`, `c` is differentiable on `ℝ`,
and `|deriv c x - deriv c y| ≤ L * |x - y|` for all `x, y : ℝ`. -/
@[expose]
def IsLSmooth1D (L : ℝ) (c : ℝ → ℝ) : Prop :=
  0 ≤ L ∧ Differentiable ℝ c ∧ ∀ x y : ℝ, |deriv c x - deriv c y| ≤ L * |x - y|
theorem isLSmooth1D_def (L : ℝ) (c : ℝ → ℝ) :
    IsLSmooth1D L c =
      (0 ≤ L ∧ Differentiable ℝ c ∧ ∀ x y : ℝ, |deriv c x - deriv c y| ≤ L * |x - y|) := rfl
@[simp, grind =] theorem isLSmooth1D_iff {L : ℝ} {c : ℝ → ℝ} :
    IsLSmooth1D L c ↔
      0 ≤ L ∧ Differentiable ℝ c ∧ ∀ x y : ℝ, |deriv c x - deriv c y| ≤ L * |x - y| := Iff.rfl

/-- Subset-restricted one-dimensional `L`-smoothness of `c : ℝ → ℝ` on `K : Set ℝ`. -/
@[expose]
def IsLSmoothOn1D (L : ℝ) (K : Set ℝ) (c : ℝ → ℝ) : Prop :=
  0 ≤ L ∧ Differentiable ℝ c ∧ ∀ x ∈ K, ∀ y ∈ K, |deriv c x - deriv c y| ≤ L * |x - y|
theorem isLSmoothOn1D_def (L : ℝ) (K : Set ℝ) (c : ℝ → ℝ) :
    IsLSmoothOn1D L K c =
      (0 ≤ L ∧ Differentiable ℝ c ∧ ∀ x ∈ K, ∀ y ∈ K, |deriv c x - deriv c y| ≤ L * |x - y|) := rfl
@[simp, grind =] theorem isLSmoothOn1D_iff {L : ℝ} {K : Set ℝ} {c : ℝ → ℝ} :
    IsLSmoothOn1D L K c ↔
      0 ≤ L ∧ Differentiable ℝ c ∧ ∀ x ∈ K, ∀ y ∈ K, |deriv c x - deriv c y| ≤ L * |x - y| :=
  Iff.rfl

/-- Nonnegativity `0 ≤ L` of the smoothness constant. -/
theorem IsLSmooth1D.nonneg {L : ℝ} {c : ℝ → ℝ} (h : IsLSmooth1D L c) : 0 ≤ L := h.1
/-- Global differentiability of an `IsLSmooth1D` function. -/
theorem IsLSmooth1D.differentiable {L : ℝ} {c : ℝ → ℝ} (h : IsLSmooth1D L c) :
    Differentiable ℝ c := h.2.1
/-- Global continuity of an `IsLSmooth1D` function. -/
theorem IsLSmooth1D.continuous {L : ℝ} {c : ℝ → ℝ} (h : IsLSmooth1D L c) : Continuous c :=
  h.differentiable.continuous
/-- Global `L`-Lipschitz bound on `deriv c`. -/
theorem IsLSmooth1D.abs_deriv_sub_le {L : ℝ} {c : ℝ → ℝ} (h : IsLSmooth1D L c) (x y : ℝ) :
    |deriv c x - deriv c y| ≤ L * |x - y| := h.2.2 x y
/-- Monotonicity of `IsLSmooth1D` in the smoothness parameter `L ≤ L'`. -/
theorem IsLSmooth1D.mono {L L' : ℝ} {c : ℝ → ℝ} (h : IsLSmooth1D L c) (hLL' : L ≤ L') :
    IsLSmooth1D L' c :=
  ⟨h.nonneg.trans hLL', h.differentiable, fun x y ↦
    (h.abs_deriv_sub_le x y).trans (mul_le_mul_of_nonneg_right hLL' (abs_nonneg _))⟩
/-- Every globally `L`-smooth function is `L`-smooth on any subset `K : Set ℝ`. -/
theorem IsLSmooth1D.isLSmoothOn1D {L : ℝ} {c : ℝ → ℝ} (h : IsLSmooth1D L c) (K : Set ℝ) :
    IsLSmoothOn1D L K c := ⟨h.nonneg, h.differentiable, fun x _ y _ ↦ h.abs_deriv_sub_le x y⟩
/-- `IsLSmoothOn1D` on `Set.univ` coincides with `IsLSmooth1D`. -/
theorem isLSmoothOn1D_univ_iff {L : ℝ} {c : ℝ → ℝ} :
    IsLSmoothOn1D L univ c ↔ IsLSmooth1D L c := by simp

/-- Equivalence between `IsLSmooth1D L c` and coordinate-free
`TauCeti.HasLipschitzGrad L c (deriv c)` on `ℝ`. -/
theorem isLSmooth1D_iff_hasLipschitzGrad {L : ℝ} {c : ℝ → ℝ} :
    IsLSmooth1D L c ↔ TauCeti.HasLipschitzGrad L c (deriv c) := by
  have hclm : ∀ a : ℝ, innerSL ℝ a = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a := fun a ↦
    ContinuousLinearMap.ext fun v ↦ by simp
  constructor
  · rintro ⟨hL, hc, hlip⟩
    exact ⟨hL, fun x ↦ by rw [hclm]; exact (hc x).hasDerivAt.hasFDerivAt, fun x y ↦ by
      simpa only [Real.norm_eq_abs] using hlip x y⟩
  · rintro ⟨hL, hfderiv, hlip⟩
    exact ⟨hL, fun x ↦ (hfderiv x).differentiableAt, fun x y ↦ by
      simpa only [Real.norm_eq_abs] using hlip x y⟩

/-- Every `IsLSmooth1D` function has continuous derivative `deriv c`. -/
theorem IsLSmooth1D.continuous_deriv {L : ℝ} {c : ℝ → ℝ} (h : IsLSmooth1D L c) :
    Continuous (deriv c) := (isLSmooth1D_iff_hasLipschitzGrad.mp h).continuous_grad

/-- Every `IsLSmooth1D` function is of class `C¹` (`ContDiff ℝ 1 c`). -/
theorem IsLSmooth1D.contDiff_one {L : ℝ} {c : ℝ → ℝ} (h : IsLSmooth1D L c) : ContDiff ℝ 1 c :=
  contDiff_one_iff_deriv.mpr ⟨h.differentiable, h.continuous_deriv⟩

/-- **Quadratic upper bound (`Descent Lemma`) for `IsLSmooth1D`**:
`c y ≤ c x + deriv c x * (y - x) + (L / 2) * (y - x) ^ 2` for all `x, y : ℝ`. -/
theorem IsLSmooth1D.apply_le_add_deriv_add_half_sq {L : ℝ} {c : ℝ → ℝ}
    (h : IsLSmooth1D L c) (x y : ℝ) :
    c y ≤ c x + deriv c x * (y - x) + (L / 2) * (y - x) ^ 2 := by
  have hlg := (isLSmooth1D_iff_hasLipschitzGrad.mp h).apply_le_add_inner_add_div_norm_sq x y
  have hinn : ⟪deriv c x, y - x⟫_ℝ = deriv c x * (y - x) := by rw [real_inner_comm]; simp
  rwa [hinn, Real.norm_eq_abs, sq_abs] at hlg

/-- Relaxed `α ≥ 1 / 2` quadratic upper bound for `IsLSmooth1D`:
`c y - c x ≤ deriv c x * (y - x) + α * L * (y - x) ^ 2`. -/
theorem IsLSmooth1D.sub_le_deriv_add_mul_sq {L α : ℝ} {c : ℝ → ℝ}
    (h : IsLSmooth1D L c) (hα : 1 / 2 ≤ α) (x y : ℝ) :
    c y - c x ≤ deriv c x * (y - x) + α * L * (y - x) ^ 2 := by
  have hbase := h.apply_le_add_deriv_add_half_sq x y
  have hnn : 0 ≤ L * (y - x) ^ 2 := mul_nonneg h.nonneg (sq_nonneg _)
  nlinarith

/-- **Quadratic upper bound on a convex set `K ⊆ ℝ` for `IsLSmoothOn1D`**: for any `x, y ∈ K`,
`c y ≤ c x + deriv c x * (y - x) + (L / 2) * (y - x) ^ 2`. -/
theorem IsLSmoothOn1D.apply_le_add_deriv_add_half_sq {L : ℝ} {K : Set ℝ} {c : ℝ → ℝ}
    (hK : Convex ℝ K) (h : IsLSmoothOn1D L K c) {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) :
    c y ≤ c x + deriv c x * (y - x) + (L / 2) * (y - x) ^ 2 := by
  obtain ⟨_, hc_diff, hlip⟩ := h
  let d := y - x
  let ψ : ℝ → ℝ := fun t ↦ c (x + t * d) - c x - t * (deriv c x * d) - (L / 2) * d ^ 2 * t ^ 2
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ
      ((deriv c (x + t * d) - deriv c x) * d - L * t * d ^ 2) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ x + s * d) d t := by
      simpa only [id_eq, one_mul, zero_add] using ((hasDerivAt_id t).mul_const d).const_add x
    have hc_t : HasDerivAt (fun s : ℝ ↦ c (x + s * d)) (deriv c (x + t * d) * d) t := by
      simpa only [Function.comp_def] using (hc_diff (x + t * d)).hasDerivAt.comp t hlin
    have ht1 : HasDerivAt (fun s : ℝ ↦ s * (deriv c x * d)) (deriv c x * d) t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const (deriv c x * d)
    have ht2 : HasDerivAt (fun s : ℝ ↦ (L / 2) * d ^ 2 * s ^ 2) (L * t * d ^ 2) t := by
      have hm := ((hasDerivAt_id t).fun_mul (hasDerivAt_id t)).const_mul ((L / 2) * d ^ 2)
      simpa only [id_eq, ← sq] using hm.congr_deriv (by dsimp only [id_eq]; ring)
    exact (((hc_t.sub_const (c x)).fun_sub ht1).fun_sub ht2).congr_deriv (by ring)
  have hψ_anti : AntitoneOn ψ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hψ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hψ_deriv t).deriv]
    have hmem : x + t * d ∈ K := by
      have hconv := hK hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      simpa only [smul_eq_mul, d, show (1 - t) * x + t * y = x + t * (y - x) by ring] using hconv
    have habs : (deriv c (x + t * d) - deriv c x) * d ≤
        |(deriv c (x + t * d) - deriv c x) * d| := le_abs_self _
    have hbound : |(deriv c (x + t * d) - deriv c x) * d| ≤ L * t * d ^ 2 := by
      rw [abs_mul]
      calc |deriv c (x + t * d) - deriv c x| * |d|
          ≤ (L * |(x + t * d) - x|) * |d| :=
            mul_le_mul_of_nonneg_right (hlip (x + t * d) hmem x hx) (abs_nonneg d)
        _ = L * |t * d| * |d| := by rw [add_sub_cancel_left]
        _ = L * (t * |d|) * |d| := by rw [abs_mul, abs_of_pos ht.1]
        _ = L * t * |d| ^ 2 := by ring
        _ = L * t * d ^ 2 := by rw [sq_abs]
    linarith
  have h10 : ψ 1 ≤ ψ 0 := hψ_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [ψ, zero_mul, add_zero, sub_self, one_mul, one_pow, d, add_sub_cancel] at h10
  linarith

/-- Relaxed `α ≥ 1 / 2` quadratic upper bound on a convex set `K ⊆ ℝ` for `IsLSmoothOn1D`. -/
theorem IsLSmoothOn1D.sub_le_deriv_add_mul_sq {L α : ℝ} {K : Set ℝ} {c : ℝ → ℝ}
    (hK : Convex ℝ K) (h : IsLSmoothOn1D L K c) (hα : 1 / 2 ≤ α) {x y : ℝ}
    (hx : x ∈ K) (hy : y ∈ K) :
    c y - c x ≤ deriv c x * (y - x) + α * L * (y - x) ^ 2 := by
  have hbase := h.apply_le_add_deriv_add_half_sq hK hx hy
  have hnn : 0 ≤ L * (y - x) ^ 2 := mul_nonneg h.1 (sq_nonneg _)
  nlinarith

/-- The quadratic function `r ↦ r²` is globally `2`-smooth on `ℝ` (`IsLSmooth1D 2 (fun r ↦ r²)`). -/
theorem isLSmooth1D_sq : IsLSmooth1D 2 (fun r : ℝ ↦ r ^ 2) := by
  have hd : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := fun r ↦ by
    simpa only [id_eq, ← sq] using ((hasDerivAt_id r).fun_mul
      (hasDerivAt_id r)).congr_deriv (by dsimp only [id_eq]; ring)
  refine ⟨by norm_num, fun r ↦ (hd r).differentiableAt, fun x y ↦ ?_⟩
  rw [(hd x).deriv, (hd y).deriv, show 2 * x - 2 * y = (2 : ℝ) * (x - y) by ring, abs_mul]
  norm_num

end LSmooth1D

end Papers.arxiv_2306_06586
