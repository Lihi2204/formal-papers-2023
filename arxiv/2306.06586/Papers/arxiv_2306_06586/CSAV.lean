module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukun Yue, "Two novel numerical methods for
   gradient flows: generalizations of the Invariant Energy Quadratization method",
   arXiv:2306.06586 (v1), https://arxiv.org/abs/2306.06586. Original paper copyright (c) 2023
   Yukun Yue, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/
public import Papers.arxiv_2306_06586.Convexification

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Convex Scalar Auxiliary Variable (C-SAV) Method and `[0, 2π]²` Phase-Field Instantiations

This module formalizes Section 5 (the classical Scalar Auxiliary Variable method and its Convex
Scalar Auxiliary Variable generalization C-SAV) and Section 4's `[0, 2π]²` Allen–Cahn /
Cahn–Hilliard double-well benchmark instantiations from Yukun Yue, *"Two novel numerical methods
for gradient flows: generalizations of the Invariant Energy Quadratization method"*
(`arXiv:2306.06586v1`).

## Main declarations

- `bulkEnergy`, `unitFreeEnergy_eq_add_bulkEnergy`, `savScalarAux`, `savScalarAux_sq`,
  `savScalarAux_pos`, `IsSAVStep`, `savModifiedEnergy`, `savModifiedEnergy_sub_eq_of_isSAVStep`,
  `savModifiedEnergy_le_of_isSAVStep`: bulk potential integral `E₁(φ)`, classical SAV scalar
  auxiliary variable `√(E₁(φ) + A₂)`, and unconditional discrete SAV energy dissipation.
- `csavScalarAux`, `IsCSAVFlowSolution`, `isCSAVFlowSolution_iff_isUnitGradientFlowSolution`,
  `csavModifiedEnergy`, `hasDerivAt_csavModifiedEnergy_of_isCSAVFlowSolution`,
  `deriv_csavModifiedEnergy_nonpos_of_isCSAVFlowSolution`: continuous C-SAV system, two-way
  equivalence with `IsUnitGradientFlowSolution` via Leibniz differentiation of `bulkEnergy`, and
  continuous C-SAV modified-energy dissipation.
- `IsCSAVStep`, `csavModifiedEnergy_sub_le_of_isCSAVStep`, `csavModifiedEnergy_le_of_isCSAVStep`,
  `csavModifiedEnergy_le_of_isCSAVStep_on`, `csavModifiedEnergy_le_of_isCSAVStep_deriv`,
  `csavModifiedEnergy_le_of_isCSAVStep_potential`, `isCSAVStep_sq_iff_isSAVStep`,
  `sum_dissipation_le_of_isCSAVStep`, `sum_norm_spatialGrad_sq_le_of_isCSAVStep_hMinusOneFlowOp`,
  `sum_sq_le_of_isCSAVStep_l2FlowOp`: semi-discrete C-SAV scheme, unconditional modified-energy
  stability, quadratic recovery of classical SAV at `c(r) = r²`, `L = 2`, `α = 1`, and cumulative
  `N`-step dissipation bounds.
- `isLSmooth1D_softplus`, `deriv_softplus_pos`, `softplusInv`, `softplus_softplusInv`,
  `softplusInv_softplus`, `deriv_allenCahn_doubleWell_twoPi_nonpos`,
  `deriv_cahnHilliard_doubleWell_twoPi_nonpos`,
  `hasDerivAt_mass_cahnHilliard_doubleWell_twoPi_eq_zero`,
  `exists_nontrivial_softplus_doubleWell_csavStep_twoPi`: `(1 / 4)`-smoothness, derivative
  positivity, and explicit inverse `r ↦ log(exp r - 1)` of `Real.softplus`, `[0, 2π]²`
  double-well Allen–Cahn / Cahn–Hilliard energy dissipation and mass conservation, and a concrete
  non-constant `[0, 2π]²` Softplus C-SAV step starting from `sinCosMode2D`.

## Source correspondence

- `arXiv:2306.06586v1`, Section 5.1, eqs. (5.1a)–(5.1c) (`main.tex:981–1002`):
  `bulkEnergy`, `unitFreeEnergy_eq_add_bulkEnergy`, `savScalarAux`, `savScalarAux_sq`,
  `savScalarAux_pos`, `IsSAVStep`, `savModifiedEnergy`, `savModifiedEnergy_sub_eq_of_isSAVStep`,
  `savModifiedEnergy_le_of_isSAVStep`.
- `arXiv:2306.06586v1`, Section 5.2, eqs. (5.2a)–(5.2c) (`main.tex:1003–1025`):
  `csavScalarAux`, `IsCSAVFlowSolution`, `isCSAVFlowSolution_iff_isUnitGradientFlowSolution`,
  `csavModifiedEnergy`, `hasDerivAt_csavModifiedEnergy_of_isCSAVFlowSolution`,
  `deriv_csavModifiedEnergy_nonpos_of_isCSAVFlowSolution`.
- `arXiv:2306.06586v1`, Section 5.2, eqs. (5.3a)–(5.3c) (`main.tex:1027–1043`):
  `IsCSAVStep`, `csavModifiedEnergy_sub_le_of_isCSAVStep`, `csavModifiedEnergy_le_of_isCSAVStep`,
  `csavModifiedEnergy_le_of_isCSAVStep_on`, `csavModifiedEnergy_le_of_isCSAVStep_deriv`,
  `csavModifiedEnergy_le_of_isCSAVStep_potential`, `isCSAVStep_sq_iff_isSAVStep`,
  `sum_dissipation_le_of_isCSAVStep`, `sum_norm_spatialGrad_sq_le_of_isCSAVStep_hMinusOneFlowOp`,
  `sum_sq_le_of_isCSAVStep_l2FlowOp`.
- `arXiv:2306.06586v1`, Section 2.3 & Section 4, eqs. (4.1)–(4.3), (4.5)
  (`main.tex:349–353, 604–638, 748–751`):
  `isLSmooth1D_softplus`, `softplusInv`, `deriv_allenCahn_doubleWell_twoPi_nonpos`,
  `deriv_cahnHilliard_doubleWell_twoPi_nonpos`,
  `hasDerivAt_mass_cahnHilliard_doubleWell_twoPi_eq_zero`,
  `exists_nontrivial_softplus_doubleWell_csavStep_twoPi`.

## Formalization Notes

- Formalization notes on `arXiv:2306.06586v1`, Section 5 (`main.tex:993, 997, 1000, 1043`):
  1. In eq. (5.1b) (`main.tex:993`), the denominator is printed as `\sqrt{E_1(\phi^n)} + A_2`
     rather than `\sqrt{E_1(\phi^n) + A_2}` (compare `r = \sqrt{E_1(\phi) + A_2}` on line 983), and
     in eq. (5.1c) (`main.tex:997`), the denominator is written with the C-SAV template expression
     `c'(r(\phi))` rather than `2\sqrt{E_1(\phi^n) + A_2}` for `c(r) = r^2`. `IsSAVStep` uses the
     consistent Shen–Xu–Yang denominator `\sqrt{E_1(\phi^n) + A_2}` (and `2\sqrt{E_1(\phi^n) + A_2}`
     in the scalar update), so that `c(r) = r^2` with `L = 2, \alpha = 1` in `IsCSAVStep` recovers
     `IsSAVStep` identically (`isCSAVStep_sq_iff_isSAVStep`).
  2. On line 1000 (`main.tex:1000`), `F^n` is written as `F(\phi^n)`, whereas in the continuous
     C-SAV system eqs. (5.2b)–(5.2c) (`main.tex:1018, 1022`) the factor is the variational
     derivative `f(\phi) = \delta F / \delta \phi`. Because discrete energy stability cancels `F^n`
     algebraically between the chemical potential and the scalar update, `IsCSAVStep` is
     parameterized by a general field `F_n`, with explicit corollaries for both `F_n = f ∘ φ_old`
     and `F_n = F ∘ φ_old`.
  3. On line 1043 (`main.tex:1043`), `E_{CS}^n = \frac{1}{2}|\nabla\phi^n|^2 + c(r^n)` uses
     `|\nabla\phi^n|^2` for the squared `L^2(\Omega)` norm `\int_\Omega \|\nabla\phi^n\|^2\,dx`
     (matching eq. (2.6) on line 304); `csavModifiedEnergy` formalizes this box integral plus `c`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_06586

open Filter InnerProductSpace Laplacian MeasureTheory Metric PaperLib.Analysis.PDE
  PeriodicBoxGreen Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. Bulk Potential Integral and Classical SAV Scheme -/

section ClassicalSAV

variable {d : ℕ}

/-- Integrated bulk free-energy potential `E₁(φ) = ∫ x in euclideanBox a b, F(φ x)`. -/
@[expose]
def bulkEnergy (a b : EuclideanSpace ℝ (Fin d)) (F : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := ∫ x in euclideanBox a b, F (φ x)
theorem bulkEnergy_def (a b : EuclideanSpace ℝ (Fin d)) (F : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    bulkEnergy a b F φ = ∫ x in euclideanBox a b, F (φ x) := rfl

/-- Decomposition `unitFreeEnergy a b F φ = (1 / 2) * ∫ ‖spatialGrad φ x‖² + bulkEnergy a b F φ`. -/
theorem unitFreeEnergy_eq_add_bulkEnergy (a b : EuclideanSpace ℝ (Fin d)) (F : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    unitFreeEnergy a b F φ =
      (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ x‖ ^ 2) + bulkEnergy a b F φ := rfl

/-- Nonnegativity of `bulkEnergy` when `F` is pointwise nonnegative on `euclideanBox a b`. -/
theorem bulkEnergy_nonneg {a b : EuclideanSpace ℝ (Fin d)} {F : ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ∀ x ∈ euclideanBox a b, 0 ≤ F (φ x)) :
    0 ≤ bulkEnergy a b F φ :=
  setIntegral_nonneg (isClosed_euclideanBox a b).measurableSet hF

/-- Classical Shen–Xu–Yang SAV scalar auxiliary variable
`savScalarAux a b F A₂ φ = √(bulkEnergy a b F φ + A₂)`. -/
@[expose]
def savScalarAux (a b : EuclideanSpace ℝ (Fin d)) (F : ℝ → ℝ) (A₂ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := Real.sqrt (bulkEnergy a b F φ + A₂)
theorem savScalarAux_def (a b : EuclideanSpace ℝ (Fin d)) (F : ℝ → ℝ) (A₂ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    savScalarAux a b F A₂ φ = Real.sqrt (bulkEnergy a b F φ + A₂) := rfl
@[simp, grind =] theorem savScalarAux_apply (a b : EuclideanSpace ℝ (Fin d)) (F : ℝ → ℝ) (A₂ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    savScalarAux a b F A₂ φ = Real.sqrt (bulkEnergy a b F φ + A₂) := rfl

/-- Quadratization identity `(savScalarAux a b F A₂ φ)² = bulkEnergy a b F φ + A₂` when
`0 ≤ bulkEnergy a b F φ + A₂`. -/
theorem savScalarAux_sq {a b : EuclideanSpace ℝ (Fin d)} {F : ℝ → ℝ} {A₂ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hnn : 0 ≤ bulkEnergy a b F φ + A₂) :
    (savScalarAux a b F A₂ φ) ^ 2 = bulkEnergy a b F φ + A₂ := Real.sq_sqrt hnn

/-- Strict positivity `0 < savScalarAux a b F A₂ φ` when `0 < bulkEnergy a b F φ + A₂`. -/
theorem savScalarAux_pos {a b : EuclideanSpace ℝ (Fin d)} {F : ℝ → ℝ} {A₂ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hpos : 0 < bulkEnergy a b F φ + A₂) :
    0 < savScalarAux a b F A₂ φ := Real.sqrt_pos.mpr hpos

/-- First-order semi-discrete SAV scheme step on `euclideanBox a b`:
`(φ_new - φ_old) / Δt = G μ_new`,
`μ_new = -Δ φ_new + (r_new / savScalarAux a b F A₂ φ_old) * F_old`, and
`r_new - r_old = (1 / (2 * savScalarAux a b F A₂ φ_old)) * ∫ F_old * (φ_new - φ_old)`. -/
@[expose]
def IsSAVStep (a b : EuclideanSpace ℝ (Fin d)) (Δt : ℝ)
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (F : ℝ → ℝ) (A₂ : ℝ) (F_old φ_old : EuclideanSpace ℝ (Fin d) → ℝ) (r_old : ℝ)
    (φ_new μ_new : EuclideanSpace ℝ (Fin d) → ℝ) (r_new : ℝ) : Prop :=
  (∀ x, (φ_new x - φ_old x) / Δt = G μ_new x) ∧
  (∀ x, μ_new x = -Δ φ_new x + (r_new / savScalarAux a b F A₂ φ_old) * F_old x) ∧
  r_new - r_old = (1 / (2 * savScalarAux a b F A₂ φ_old)) *
    ∫ x in euclideanBox a b, F_old x * (φ_new x - φ_old x)
theorem isSAVStep_def (a b : EuclideanSpace ℝ (Fin d)) (Δt : ℝ)
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (F : ℝ → ℝ) (A₂ : ℝ) (F_old φ_old : EuclideanSpace ℝ (Fin d) → ℝ) (r_old : ℝ)
    (φ_new μ_new : EuclideanSpace ℝ (Fin d) → ℝ) (r_new : ℝ) :
    IsSAVStep a b Δt G F A₂ F_old φ_old r_old φ_new μ_new r_new =
      ((∀ x, (φ_new x - φ_old x) / Δt = G μ_new x) ∧
       (∀ x, μ_new x = -Δ φ_new x + (r_new / savScalarAux a b F A₂ φ_old) * F_old x) ∧
       r_new - r_old = (1 / (2 * savScalarAux a b F A₂ φ_old)) *
         ∫ x in euclideanBox a b, F_old x * (φ_new x - φ_old x)) := rfl
@[simp, grind =] theorem isSAVStep_iff {a b : EuclideanSpace ℝ (Fin d)} {Δt : ℝ}
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {F : ℝ → ℝ} {A₂ : ℝ} {F_old φ_old : EuclideanSpace ℝ (Fin d) → ℝ} {r_old : ℝ}
    {φ_new μ_new : EuclideanSpace ℝ (Fin d) → ℝ} {r_new : ℝ} :
    IsSAVStep a b Δt G F A₂ F_old φ_old r_old φ_new μ_new r_new ↔
      (∀ x, (φ_new x - φ_old x) / Δt = G μ_new x) ∧
      (∀ x, μ_new x = -Δ φ_new x + (r_new / savScalarAux a b F A₂ φ_old) * F_old x) ∧
      r_new - r_old = (1 / (2 * savScalarAux a b F A₂ φ_old)) *
        ∫ x in euclideanBox a b, F_old x * (φ_new x - φ_old x) := Iff.rfl

/-- Classical SAV modified energy `(1 / 2) * ∫ ‖spatialGrad φ x‖² + r²` on `euclideanBox a b`. -/
@[expose]
def savModifiedEnergy (a b : EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) : ℝ :=
  (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ x‖ ^ 2) + r ^ 2
theorem savModifiedEnergy_def (a b : EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    savModifiedEnergy a b φ r =
      (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ x‖ ^ 2) + r ^ 2 := rfl

/-- Exact consistency `savModifiedEnergy a b φ (savScalarAux a b F A₂ φ) =
unitFreeEnergy a b F φ + A₂` when `0 ≤ bulkEnergy a b F φ + A₂`. -/
theorem savModifiedEnergy_eq_unitFreeEnergy_add {a b : EuclideanSpace ℝ (Fin d)}
    {F : ℝ → ℝ} {A₂ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hnn : 0 ≤ bulkEnergy a b F φ + A₂) :
    savModifiedEnergy a b φ (savScalarAux a b F A₂ φ) = unitFreeEnergy a b F φ + A₂ := by
  rw [savModifiedEnergy_def, savScalarAux_sq hnn, unitFreeEnergy_eq_add_bulkEnergy, add_assoc]

/-- **Exact discrete energy-dissipation identity for the classical SAV scheme**: when
`0 < bulkEnergy a b F φ_old + A₂`, the SAV modified-energy increment plus numerical dissipation
`(1 / 2) * ∫ ‖∇φ_new - ∇φ_old‖² + (r_new - r_old)²` equals `Δt * ∫ G μ_new x * μ_new x`. -/
theorem savModifiedEnergy_sub_eq_of_isSAVStep
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt : ℝ} (hΔt : Δt ≠ 0)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {F : ℝ → ℝ} {A₂ : ℝ} {F_old φ_old : EuclideanSpace ℝ (Fin d) → ℝ} {r_old : ℝ}
    {φ_new μ_new : EuclideanSpace ℝ (Fin d) → ℝ} {r_new : ℝ}
    (hpos : 0 < bulkEnergy a b F φ_old + A₂)
    (hφ_old : ContDiff ℝ 2 φ_old) (hφ_new : ContDiff ℝ 2 φ_new)
    (hφ_old_per : IsBoxPeriodic a b φ_old) (hφ_new_per : IsBoxPeriodic a b φ_new)
    (hF_int : IntegrableOn (fun x ↦ F_old x * (φ_new x - φ_old x)) (euclideanBox a b) volume)
    (hstep : IsSAVStep a b Δt G F A₂ F_old φ_old r_old φ_new μ_new r_new) :
    savModifiedEnergy a b φ_new r_new - savModifiedEnergy a b φ_old r_old +
        (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ_new x - spatialGrad φ_old x‖ ^ 2) +
        (r_new - r_old) ^ 2 =
      Δt * ∫ x in euclideanBox a b, G μ_new x * μ_new x := by
  obtain ⟨h1, h2, h3⟩ := hstep
  set S := savScalarAux a b F A₂ φ_old
  have hS : S ≠ 0 := (savScalarAux_pos hpos).ne'
  have hpw : ∀ x, Δt * (G μ_new x * μ_new x) =
      (φ_new x - φ_old x) * (-Δ φ_new x) +
        (r_new / S) * (F_old x * (φ_new x - φ_old x)) := fun x ↦ by
    have hdiff : φ_new x - φ_old x = Δt * G μ_new x := by rw [← h1 x, mul_div_cancel₀ _ hΔt]
    rw [show Δt * (G μ_new x * μ_new x) = (φ_new x - φ_old x) * μ_new x by rw [hdiff]; ring, h2 x]
    ring
  have hint_lap : IntegrableOn (fun x ↦ (φ_new x - φ_old x) * (-Δ φ_new x))
      (euclideanBox a b) volume :=
    ((hφ_new.continuous.sub hφ_old.continuous).mul
      (hφ_new.laplacian (m := 0) (by norm_num)).continuous.neg).continuousOn.integrableOn_compact
      (isCompact_euclideanBox a b)
  have hscalar : (r_new / S) * (∫ x in euclideanBox a b, F_old x * (φ_new x - φ_old x)) =
      2 * r_new * (r_new - r_old) := by
    have hint_eq : ∫ x in euclideanBox a b, F_old x * (φ_new x - φ_old x) =
        2 * S * (r_new - r_old) := by rw [h3]; field_simp [hS]
    rw [hint_eq]; field_simp [hS]
  rw [← integral_const_mul Δt]; simp_rw [hpw]
  rw [integral_add hint_lap (hF_int.const_mul (r_new / S)), integral_const_mul, hscalar,
    integral_sub_mul_neg_laplacian_euclideanBox_of_isBoxPeriodic
      hab hφ_new hφ_old hφ_new_per hφ_old_per, savModifiedEnergy_def, savModifiedEnergy_def]; ring

/-- **Unconditional discrete energy stability of the classical SAV scheme**: for any `0 < Δt`,
dissipative operator `G`, and `F_old` with `0 < bulkEnergy a b F φ_old + A₂`,
`savModifiedEnergy a b φ_new r_new ≤ savModifiedEnergy a b φ_old r_old`. -/
theorem savModifiedEnergy_le_of_isSAVStep
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt : ℝ} (hΔt : 0 < Δt)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G) {F : ℝ → ℝ} {A₂ : ℝ}
    {F_old φ_old : EuclideanSpace ℝ (Fin d) → ℝ} {r_old : ℝ}
    {φ_new μ_new : EuclideanSpace ℝ (Fin d) → ℝ} {r_new : ℝ}
    (hpos : 0 < bulkEnergy a b F φ_old + A₂)
    (hφ_old : ContDiff ℝ 2 φ_old) (hφ_new : ContDiff ℝ 2 φ_new)
    (hφ_old_per : IsBoxPeriodic a b φ_old) (hφ_new_per : IsBoxPeriodic a b φ_new)
    (hμ_new : ContDiff ℝ 2 μ_new) (hμ_new_per : IsBoxPeriodic a b μ_new)
    (hF_int : IntegrableOn (fun x ↦ F_old x * (φ_new x - φ_old x)) (euclideanBox a b) volume)
    (hstep : IsSAVStep a b Δt G F A₂ F_old φ_old r_old φ_new μ_new r_new) :
    savModifiedEnergy a b φ_new r_new ≤ savModifiedEnergy a b φ_old r_old := by
  have hid := savModifiedEnergy_sub_eq_of_isSAVStep hab hΔt.ne' hpos
    hφ_old hφ_new hφ_old_per hφ_new_per hF_int hstep
  have hdiss : Δt * (∫ x in euclideanBox a b, G μ_new x * μ_new x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hΔt.le (hG.integral_mul_self_nonpos hμ_new hμ_new_per)
  have hnn1 : 0 ≤ ∫ x in euclideanBox a b, ‖spatialGrad φ_new x - spatialGrad φ_old x‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ (r_new - r_old) ^ 2 := sq_nonneg _
  linarith

end ClassicalSAV

/-! ### 2. Convex Scalar Auxiliary Variable (C-SAV) Continuous Reformulation -/

section ContinuousCSAV

variable {d : ℕ}

/-- C-SAV scalar auxiliary functional `csavScalarAux a b c_inv F A₂ φ = c_inv (E₁(φ) + A₂)`. -/
@[expose]
def csavScalarAux (a b : EuclideanSpace ℝ (Fin d)) (c_inv F : ℝ → ℝ) (A₂ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := c_inv (bulkEnergy a b F φ + A₂)
theorem csavScalarAux_def (a b : EuclideanSpace ℝ (Fin d)) (c_inv F : ℝ → ℝ) (A₂ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    csavScalarAux a b c_inv F A₂ φ = c_inv (bulkEnergy a b F φ + A₂) := rfl
@[simp, grind =] theorem csavScalarAux_apply (a b : EuclideanSpace ℝ (Fin d)) (c_inv F : ℝ → ℝ)
    (A₂ : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    csavScalarAux a b c_inv F A₂ φ = c_inv (bulkEnergy a b F φ + A₂) := rfl

/-- Invariance identity `c (csavScalarAux a b c_inv F A₂ φ) = bulkEnergy a b F φ + A₂` when `c_inv`
is a right inverse of `c` on `(0, ∞)` and `0 < bulkEnergy a b F φ + A₂`. -/
theorem apply_csavScalarAux {a b : EuclideanSpace ℝ (Fin d)} {c c_inv F : ℝ → ℝ} {A₂ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hinv : ∀ y > 0, c (c_inv y) = y)
    (hpos : 0 < bulkEnergy a b F φ + A₂) :
    c (csavScalarAux a b c_inv F A₂ φ) = bulkEnergy a b F φ + A₂ := hinv _ hpos

/-- Continuous C-SAV reformulated gradient-flow system at time `t`:
`∂_t φ(t, x) = G(μ t)(x)`,
`μ(t, x) = -Δ φ(t, x) + (c'(r(t)) / c'(c⁻¹(E₁(φ(t)) + A₂))) * f(φ(t, x))`, and
`r'(t) = (1 / c'(c⁻¹(E₁(φ(t)) + A₂))) * ∫ f(φ(t, x)) * ∂_t φ(t, x)`. -/
@[expose]
def IsCSAVFlowSolution (a b : EuclideanSpace ℝ (Fin d))
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (c c_inv F f : ℝ → ℝ) (A₂ : ℝ)
    (φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ x, deriv (fun s ↦ φ s x) t = G (μ t) x) ∧
  (∀ x, μ t x = -Δ (φ t) x +
    (deriv c (r t) / deriv c (c_inv (bulkEnergy a b F (φ t) + A₂))) * f (φ t x)) ∧
  deriv r t = (1 / deriv c (c_inv (bulkEnergy a b F (φ t) + A₂))) *
    ∫ x in euclideanBox a b, f (φ t x) * deriv (fun s ↦ φ s x) t
theorem isCSAVFlowSolution_def (a b : EuclideanSpace ℝ (Fin d))
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (c c_inv F f : ℝ → ℝ) (A₂ : ℝ)
    (φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ → ℝ) (t : ℝ) :
    IsCSAVFlowSolution a b G c c_inv F f A₂ φ μ r t =
      ((∀ x, deriv (fun s ↦ φ s x) t = G (μ t) x) ∧
       (∀ x, μ t x = -Δ (φ t) x +
         (deriv c (r t) / deriv c (c_inv (bulkEnergy a b F (φ t) + A₂))) * f (φ t x)) ∧
       deriv r t = (1 / deriv c (c_inv (bulkEnergy a b F (φ t) + A₂))) *
         ∫ x in euclideanBox a b, f (φ t x) * deriv (fun s ↦ φ s x) t) := rfl
@[simp, grind =] theorem isCSAVFlowSolution_iff {a b : EuclideanSpace ℝ (Fin d)}
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {c c_inv F f : ℝ → ℝ} {A₂ : ℝ}
    {φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {r : ℝ → ℝ} {t : ℝ} :
    IsCSAVFlowSolution a b G c c_inv F f A₂ φ μ r t ↔
      (∀ x, deriv (fun s ↦ φ s x) t = G (μ t) x) ∧
      (∀ x, μ t x = -Δ (φ t) x +
        (deriv c (r t) / deriv c (c_inv (bulkEnergy a b F (φ t) + A₂))) * f (φ t x)) ∧
      deriv r t = (1 / deriv c (c_inv (bulkEnergy a b F (φ t) + A₂))) *
        ∫ x in euclideanBox a b, f (φ t x) * deriv (fun s ↦ φ s x) t := Iff.rfl

/-- Every continuous C-SAV solution with `r t = csavScalarAux a b c_inv F A₂ (φ t)` and
`deriv c (r t) ≠ 0` solves `IsUnitGradientFlowSolution G f φ μ t`. -/
theorem IsCSAVFlowSolution.isUnitGradientFlowSolution
    {a b : EuclideanSpace ℝ (Fin d)}
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {c c_inv F f : ℝ → ℝ} {A₂ : ℝ}
    {φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {r : ℝ → ℝ} {t : ℝ}
    (hcsav : IsCSAVFlowSolution a b G c c_inv F f A₂ φ μ r t)
    (hrt : r t = csavScalarAux a b c_inv F A₂ (φ t)) (hc' : deriv c (r t) ≠ 0) :
    IsUnitGradientFlowSolution G f φ μ t := fun x ↦ by
  obtain ⟨h1, h2, _⟩ := hcsav
  have hrt' : c_inv (bulkEnergy a b F (φ t) + A₂) = r t := hrt.symm
  exact ⟨h1 x, by rw [h2 x, hrt', div_self hc', one_mul]⟩

/-- **Two-way equivalence between the continuous C-SAV system and `IsUnitGradientFlowSolution`**
along `r s = csavScalarAux a b c_inv F A₂ (φ s)` when `c (c_inv y) = y` on `(0, ∞)`, `c_inv` is
continuous at `y₀ = bulkEnergy a b F (φ t) + A₂ > 0`, `c` is differentiable at `r t` with
`deriv c (r t) ≠ 0`, `F` is `C¹` with `deriv F = f`, and `Function.uncurry φ` is `C¹`. -/
theorem isCSAVFlowSolution_iff_isUnitGradientFlowSolution
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {c c_inv F f : ℝ → ℝ} {A₂ : ℝ}
    {φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {r : ℝ → ℝ} {t : ℝ}
    (hc_diff : DifferentiableAt ℝ c (r t)) (hc' : deriv c (r t) ≠ 0)
    (hinv : ∀ y > 0, c (c_inv y) = y)
    (hcinv_cont : ContinuousAt c_inv (bulkEnergy a b F (φ t) + A₂))
    (hpos : 0 < bulkEnergy a b F (φ t) + A₂)
    (hF : ContDiff ℝ 1 F) (hf : ∀ s, deriv F s = f s)
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hr : ∀ s, r s = csavScalarAux a b c_inv F A₂ (φ s)) :
    IsCSAVFlowSolution a b G c c_inv F f A₂ φ μ r t ↔
      IsUnitGradientFlowSolution G f φ μ t := by
  refine ⟨fun hcsav ↦ hcsav.isUnitGradientFlowSolution (hr t) hc', fun hgf ↦ ?_⟩
  have hrt' : c_inv (bulkEnergy a b F (φ t) + A₂) = r t := (hr t).symm
  refine ⟨fun x ↦ (hgf x).1, fun x ↦ ?_, ?_⟩
  · rw [(hgf x).2, hrt', div_self hc', one_mul]
  · set y₀ := bulkEnergy a b F (φ t) + A₂
    have hbulk : HasDerivAt (fun s ↦ bulkEnergy a b F (φ s) + A₂)
        (∫ x in euclideanBox a b, f (φ t x) * deriv (fun s ↦ φ s x) t) t := by
      simpa only [bulkEnergy_def, hf] using
        (hasDerivAt_integral_comp_euclideanBox hab hF hφ t).add_const A₂
    have hc_at : HasDerivAt c (deriv c (c_inv y₀)) (c_inv y₀) := by
      simpa only [hr t, csavScalarAux_apply] using hc_diff.hasDerivAt
    have hc'_y₀ : deriv c (c_inv y₀) ≠ 0 := by simpa only [hr t, csavScalarAux_apply] using hc'
    have hev : ∀ᶠ y in 𝓝 y₀, c (c_inv y) = y :=
      Filter.mem_of_superset (Ioi_mem_nhds hpos) fun y hy ↦ hinv y hy
    have hcinv_deriv : HasDerivAt c_inv (deriv c (c_inv y₀))⁻¹ y₀ :=
      hc_at.of_local_left_inverse hcinv_cont hc'_y₀ hev
    have hr_fun : r = c_inv ∘ fun s ↦ bulkEnergy a b F (φ s) + A₂ := funext hr
    rw [hr_fun, (hcinv_deriv.comp t hbulk).deriv, one_div]

/-- C-SAV modified energy `E_{CS}(φ, r) = (1 / 2) * ∫ ‖spatialGrad φ x‖² + c(r)` on
`euclideanBox a b`. -/
@[expose]
def csavModifiedEnergy (a b : EuclideanSpace ℝ (Fin d)) (c : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) : ℝ :=
  (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ x‖ ^ 2) + c r
theorem csavModifiedEnergy_def (a b : EuclideanSpace ℝ (Fin d)) (c : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    csavModifiedEnergy a b c φ r =
      (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ x‖ ^ 2) + c r := rfl

/-- Exact consistency `csavModifiedEnergy a b c φ (csavScalarAux a b c_inv F A₂ φ) =
unitFreeEnergy a b F φ + A₂` when `c (c_inv y) = y` for `y > 0` and
`0 < bulkEnergy a b F φ + A₂`. -/
theorem csavModifiedEnergy_eq_unitFreeEnergy_add {a b : EuclideanSpace ℝ (Fin d)}
    {c c_inv F : ℝ → ℝ} {A₂ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hinv : ∀ y > 0, c (c_inv y) = y) (hpos : 0 < bulkEnergy a b F φ + A₂) :
    csavModifiedEnergy a b c φ (csavScalarAux a b c_inv F A₂ φ) =
      unitFreeEnergy a b F φ + A₂ := by
  rw [csavModifiedEnergy_def, apply_csavScalarAux hinv hpos,
    unitFreeEnergy_eq_add_bulkEnergy, add_assoc]

/-- At `c = (· ^ 2)`, `csavModifiedEnergy` reduces to `savModifiedEnergy`. -/
@[simp, grind =] theorem csavModifiedEnergy_sq (a b : EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    csavModifiedEnergy a b (fun s ↦ s ^ 2) φ r = savModifiedEnergy a b φ r := rfl

private lemma continuous_deriv_time_csav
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

/-- **Continuous C-SAV modified-energy rate identity**: along any `C²` box-periodic trajectory `φ`
and differentiable scalar trajectory `r` solving `IsCSAVFlowSolution` at `t₀`,
`d/dt csavModifiedEnergy a b c (φ t) (r t) |_{t=t₀} = ∫ G(μ t₀) x * μ t₀ x`. -/
theorem hasDerivAt_csavModifiedEnergy_of_isCSAVFlowSolution
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {c c_inv F f : ℝ → ℝ} {A₂ : ℝ}
    {φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {r : ℝ → ℝ} {t₀ : ℝ}
    (hc : DifferentiableAt ℝ c (r t₀))
    (hc'_denom : deriv c (c_inv (bulkEnergy a b F (φ t₀) + A₂)) ≠ 0)
    (hf_cont : Continuous f)
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hφ_per : ∀ t, IsBoxPeriodic a b (φ t))
    (hr : DifferentiableAt ℝ r t₀)
    (hsol : IsCSAVFlowSolution a b G c c_inv F f A₂ φ μ r t₀) :
    HasDerivAt (fun t ↦ csavModifiedEnergy a b c (φ t) (r t))
      (∫ x in euclideanBox a b, G (μ t₀) x * μ t₀ x) t₀ := by
  obtain ⟨h1, h2, h3⟩ := hsol
  have hd_dir := hasDerivAt_half_integral_norm_spatialGrad_sq_euclideanBox hab hφ hφ_per t₀
  have hd_cr : HasDerivAt (fun t ↦ c (r t)) (deriv c (r t₀) * deriv r t₀) t₀ :=
    hc.hasDerivAt.comp t₀ hr.hasDerivAt
  have hd_sum := hd_dir.fun_add hd_cr
  have hdt_cont : Continuous (fun x ↦ deriv (fun s ↦ φ s x) t₀) :=
    continuous_deriv_time_csav (hφ.of_le (by norm_num)) t₀
  have hφt₀_cd : ContDiff ℝ 2 (φ t₀) := hφ.comp (contDiff_const.prodMk contDiff_id)
  have hint1 : IntegrableOn (fun x ↦ deriv (fun s ↦ φ s x) t₀ * (-Δ (φ t₀) x))
      (euclideanBox a b) volume :=
    (hdt_cont.mul (hφt₀_cd.laplacian (m := 0) (by norm_num)).continuous.neg
      ).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  set D := deriv c (c_inv (bulkEnergy a b F (φ t₀) + A₂))
  have hint2 : IntegrableOn
      (fun x ↦ (deriv c (r t₀) / D) * (f (φ t₀ x) * deriv (fun s ↦ φ s x) t₀))
      (euclideanBox a b) volume :=
    (((hf_cont.comp hφt₀_cd.continuous).mul hdt_cont).const_mul _
      ).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  have hcr_eq : deriv c (r t₀) * deriv r t₀ =
      ∫ x in euclideanBox a b,
        (deriv c (r t₀) / D) * (f (φ t₀ x) * deriv (fun s ↦ φ s x) t₀) := by
    rw [h3, integral_const_mul]; field_simp [hc'_denom]
  refine (show HasDerivAt (fun t ↦ csavModifiedEnergy a b c (φ t) (r t)) _ t₀ from hd_sum
    ).congr_deriv ?_
  rw [hcr_eq, ← integral_add hint1 hint2]
  refine setIntegral_congr_fun (isClosed_euclideanBox a b).measurableSet fun x _ ↦ ?_
  rw [h1 x, h2 x]; ring

/-- **Continuous C-SAV modified-energy dissipation inequality**: when `IsDissipativeBoxOp a b G`
holds and `μ t₀` is `C²` box-periodic,
`deriv (fun t ↦ csavModifiedEnergy a b c (φ t) (r t)) t₀ ≤ 0`. -/
theorem deriv_csavModifiedEnergy_nonpos_of_isCSAVFlowSolution
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G) {c c_inv F f : ℝ → ℝ} {A₂ : ℝ}
    {φ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {r : ℝ → ℝ} {t₀ : ℝ}
    (hc : DifferentiableAt ℝ c (r t₀))
    (hc'_denom : deriv c (c_inv (bulkEnergy a b F (φ t₀) + A₂)) ≠ 0)
    (hf_cont : Continuous f)
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hφ_per : ∀ t, IsBoxPeriodic a b (φ t))
    (hr : DifferentiableAt ℝ r t₀)
    (hμ : ContDiff ℝ 2 (μ t₀)) (hμ_per : IsBoxPeriodic a b (μ t₀))
    (hsol : IsCSAVFlowSolution a b G c c_inv F f A₂ φ μ r t₀) :
    deriv (fun t ↦ csavModifiedEnergy a b c (φ t) (r t)) t₀ ≤ 0 := by
  rw [(hasDerivAt_csavModifiedEnergy_of_isCSAVFlowSolution hab hc hc'_denom hf_cont
    hφ hφ_per hr hsol).deriv]
  exact hG.integral_mul_self_nonpos hμ hμ_per

end ContinuousCSAV

/-! ### 3. Semi-Discrete C-SAV Scheme, Unconditional Stability, and Cumulative Bounds -/

section SemiDiscreteCSAV

variable {d : ℕ}

/-- First-order semi-discrete C-SAV numerical scheme step on `euclideanBox a b`:
`(φ_new - φ_old) / Δt = G μ_new`,
`μ_new = -Δ φ_new + ((c'(r_old) + α * L * (r_new - r_old)) / c'(r_phi_old)) * F_n`, and
`r_new - r_old = (1 / c'(r_phi_old)) * ∫ F_n * (φ_new - φ_old)`. -/
@[expose]
def IsCSAVStep (a b : EuclideanSpace ℝ (Fin d)) (Δt α L : ℝ)
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (c : ℝ → ℝ) (r_phi_old : ℝ)
    (F_n φ_old φ_new μ_new : EuclideanSpace ℝ (Fin d) → ℝ) (r_old r_new : ℝ) : Prop :=
  (∀ x, (φ_new x - φ_old x) / Δt = G μ_new x) ∧
  (∀ x, μ_new x = -Δ φ_new x +
    ((deriv c r_old + α * L * (r_new - r_old)) / deriv c r_phi_old) * F_n x) ∧
  r_new - r_old = (1 / deriv c r_phi_old) *
    ∫ x in euclideanBox a b, F_n x * (φ_new x - φ_old x)
theorem isCSAVStep_def (a b : EuclideanSpace ℝ (Fin d)) (Δt α L : ℝ)
    (G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (c : ℝ → ℝ) (r_phi_old : ℝ)
    (F_n φ_old φ_new μ_new : EuclideanSpace ℝ (Fin d) → ℝ) (r_old r_new : ℝ) :
    IsCSAVStep a b Δt α L G c r_phi_old F_n φ_old φ_new μ_new r_old r_new =
      ((∀ x, (φ_new x - φ_old x) / Δt = G μ_new x) ∧
       (∀ x, μ_new x = -Δ φ_new x +
         ((deriv c r_old + α * L * (r_new - r_old)) / deriv c r_phi_old) * F_n x) ∧
       r_new - r_old = (1 / deriv c r_phi_old) *
         ∫ x in euclideanBox a b, F_n x * (φ_new x - φ_old x)) := rfl
@[simp, grind =] theorem isCSAVStep_iff {a b : EuclideanSpace ℝ (Fin d)} {Δt α L : ℝ}
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {c : ℝ → ℝ} {r_phi_old : ℝ}
    {F_n φ_old φ_new μ_new : EuclideanSpace ℝ (Fin d) → ℝ} {r_old r_new : ℝ} :
    IsCSAVStep a b Δt α L G c r_phi_old F_n φ_old φ_new μ_new r_old r_new ↔
      (∀ x, (φ_new x - φ_old x) / Δt = G μ_new x) ∧
      (∀ x, μ_new x = -Δ φ_new x +
        ((deriv c r_old + α * L * (r_new - r_old)) / deriv c r_phi_old) * F_n x) ∧
      r_new - r_old = (1 / deriv c r_phi_old) *
        ∫ x in euclideanBox a b, F_n x * (φ_new x - φ_old x) := Iff.rfl

/-- **Quadratic recovery of the classical SAV step from C-SAV**: choosing `c(r) = r²`, `L = 2`,
`α = 1`, and `r_phi_old = savScalarAux a b F A₂ φ_old` with `0 < bulkEnergy a b F φ_old + A₂` makes
`IsCSAVStep` coincide identically with `IsSAVStep`. -/
theorem isCSAVStep_sq_iff_isSAVStep
    {a b : EuclideanSpace ℝ (Fin d)} {Δt : ℝ}
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {F : ℝ → ℝ} {A₂ : ℝ} {F_n φ_old φ_new μ_new : EuclideanSpace ℝ (Fin d) → ℝ}
    {r_old r_new : ℝ} (hpos : 0 < bulkEnergy a b F φ_old + A₂) :
    IsCSAVStep a b Δt 1 2 G (fun r : ℝ ↦ r ^ 2) (savScalarAux a b F A₂ φ_old)
        F_n φ_old φ_new μ_new r_old r_new ↔
      IsSAVStep a b Δt G F A₂ F_n φ_old r_old φ_new μ_new r_new := by
  have hd : ∀ s : ℝ, deriv (fun r : ℝ ↦ r ^ 2) s = 2 * s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
      simpa only [id_eq, ← sq] using ((hasDerivAt_id s).fun_mul
        (hasDerivAt_id s)).congr_deriv (by dsimp only [id_eq]; ring)
    exact h1.deriv
  have hS : savScalarAux a b F A₂ φ_old ≠ 0 := (savScalarAux_pos hpos).ne'
  rw [isCSAVStep_iff, isSAVStep_iff, hd r_old, hd (savScalarAux a b F A₂ φ_old)]
  rw [show (2 * r_old + 1 * 2 * (r_new - r_old)) / (2 * savScalarAux a b F A₂ φ_old) =
      r_new / savScalarAux a b F A₂ φ_old by field_simp [hS]; ring]

/-- **Exact algebraic pairing identity for a C-SAV step**: when `Δt ≠ 0` and
`deriv c r_phi_old ≠ 0`, `Δt * ∫ G μ_new x * μ_new x` equals the three-point Dirichlet polarization
terms plus `(deriv c r_old + α * L * (r_new - r_old)) * (r_new - r_old)`. -/
theorem csav_pairing_eq_of_isCSAVStep
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ} (hΔt : Δt ≠ 0)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {c : ℝ → ℝ} {r_phi_old : ℝ} (hc' : deriv c r_phi_old ≠ 0)
    {F_n φ_old φ_new μ_new : EuclideanSpace ℝ (Fin d) → ℝ} {r_old r_new : ℝ}
    (hφ_old : ContDiff ℝ 2 φ_old) (hφ_new : ContDiff ℝ 2 φ_new)
    (hφ_old_per : IsBoxPeriodic a b φ_old) (hφ_new_per : IsBoxPeriodic a b φ_new)
    (hF_int : IntegrableOn (fun x ↦ F_n x * (φ_new x - φ_old x)) (euclideanBox a b) volume)
    (hstep : IsCSAVStep a b Δt α L G c r_phi_old F_n φ_old φ_new μ_new r_old r_new) :
    Δt * (∫ x in euclideanBox a b, G μ_new x * μ_new x) =
      (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ_new x‖ ^ 2) -
        (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ_old x‖ ^ 2) +
        (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ_new x - spatialGrad φ_old x‖ ^ 2) +
        (deriv c r_old * (r_new - r_old) + α * L * (r_new - r_old) ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := hstep
  set K := (deriv c r_old + α * L * (r_new - r_old)) / deriv c r_phi_old
  have hpw : ∀ x, Δt * (G μ_new x * μ_new x) =
      (φ_new x - φ_old x) * (-Δ φ_new x) + K * (F_n x * (φ_new x - φ_old x)) := fun x ↦ by
    have hdiff : φ_new x - φ_old x = Δt * G μ_new x := by rw [← h1 x, mul_div_cancel₀ _ hΔt]
    rw [show Δt * (G μ_new x * μ_new x) = (φ_new x - φ_old x) * μ_new x by rw [hdiff]; ring, h2 x]
    ring
  have hint_lap : IntegrableOn (fun x ↦ (φ_new x - φ_old x) * (-Δ φ_new x))
      (euclideanBox a b) volume :=
    ((hφ_new.continuous.sub hφ_old.continuous).mul
      (hφ_new.laplacian (m := 0) (by norm_num)).continuous.neg).continuousOn.integrableOn_compact
      (isCompact_euclideanBox a b)
  have hscalar : K * (∫ x in euclideanBox a b, F_n x * (φ_new x - φ_old x)) =
      deriv c r_old * (r_new - r_old) + α * L * (r_new - r_old) ^ 2 := by
    have hint_eq : ∫ x in euclideanBox a b, F_n x * (φ_new x - φ_old x) =
        deriv c r_phi_old * (r_new - r_old) := by rw [h3]; field_simp [hc']
    rw [hint_eq]; dsimp only [K]; field_simp [hc']
  rw [← integral_const_mul Δt]; simp_rw [hpw]
  rw [integral_add hint_lap (hF_int.const_mul K), integral_const_mul, hscalar,
    integral_sub_mul_neg_laplacian_euclideanBox_of_isBoxPeriodic
      hab hφ_new hφ_old hφ_new_per hφ_old_per]

/-- **Quantitative C-SAV discrete dissipation bound on a convex set `K ⊆ ℝ`** (`IsLSmoothOn1D`). -/
theorem csavModifiedEnergy_sub_le_of_isCSAVStep_on
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ}
    (hΔt : Δt ≠ 0) (hα : 1 / 2 ≤ α)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {K : Set ℝ} (hK : Convex ℝ K) {c : ℝ → ℝ} (hc : IsLSmoothOn1D L K c)
    {r_phi_old : ℝ} (hc' : deriv c r_phi_old ≠ 0)
    {F_n φ_old φ_new μ_new : EuclideanSpace ℝ (Fin d) → ℝ} {r_old r_new : ℝ}
    (hr_old : r_old ∈ K) (hr_new : r_new ∈ K)
    (hφ_old : ContDiff ℝ 2 φ_old) (hφ_new : ContDiff ℝ 2 φ_new)
    (hφ_old_per : IsBoxPeriodic a b φ_old) (hφ_new_per : IsBoxPeriodic a b φ_new)
    (hF_int : IntegrableOn (fun x ↦ F_n x * (φ_new x - φ_old x)) (euclideanBox a b) volume)
    (hstep : IsCSAVStep a b Δt α L G c r_phi_old F_n φ_old φ_new μ_new r_old r_new) :
    csavModifiedEnergy a b c φ_new r_new - csavModifiedEnergy a b c φ_old r_old +
        (1 / 2) * (∫ x in euclideanBox a b, ‖spatialGrad φ_new x - spatialGrad φ_old x‖ ^ 2) ≤
      Δt * ∫ x in euclideanBox a b, G μ_new x * μ_new x := by
  have hpair := csav_pairing_eq_of_isCSAVStep hab hΔt hc'
    hφ_old hφ_new hφ_old_per hφ_new_per hF_int hstep
  have hquad := hc.sub_le_deriv_add_mul_sq hK hα hr_old hr_new
  rw [csavModifiedEnergy_def, csavModifiedEnergy_def]; linarith

/-- **Quantitative C-SAV discrete dissipation bound** (`IsLSmooth1D`). -/
theorem csavModifiedEnergy_sub_le_of_isCSAVStep
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ}
    (hΔt : Δt ≠ 0) (hα : 1 / 2 ≤ α)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {c : ℝ → ℝ} (hc : IsLSmooth1D L c) {r_phi_old : ℝ} (hc' : deriv c r_phi_old ≠ 0)
    {F_n φ_old φ_new μ_new : EuclideanSpace ℝ (Fin d) → ℝ} {r_old r_new : ℝ}
    (hφ_old : ContDiff ℝ 2 φ_old) (hφ_new : ContDiff ℝ 2 φ_new)
    (hφ_old_per : IsBoxPeriodic a b φ_old) (hφ_new_per : IsBoxPeriodic a b φ_new)
    (hF_int : IntegrableOn (fun x ↦ F_n x * (φ_new x - φ_old x)) (euclideanBox a b) volume)
    (hstep : IsCSAVStep a b Δt α L G c r_phi_old F_n φ_old φ_new μ_new r_old r_new) :
    csavModifiedEnergy a b c φ_new r_new - csavModifiedEnergy a b c φ_old r_old ≤
      Δt * ∫ x in euclideanBox a b, G μ_new x * μ_new x := by
  have h := csavModifiedEnergy_sub_le_of_isCSAVStep_on hab hΔt hα convex_univ
    (hc.isLSmoothOn1D univ) hc' (mem_univ r_old) (mem_univ r_new)
    hφ_old hφ_new hφ_old_per hφ_new_per hF_int hstep
  have hnn : 0 ≤ ∫ x in euclideanBox a b, ‖spatialGrad φ_new x - spatialGrad φ_old x‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- **Unconditional C-SAV modified-energy stability on a convex set `K ⊆ ℝ`** (`IsLSmoothOn1D`). -/
theorem csavModifiedEnergy_le_of_isCSAVStep_on
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ}
    (hΔt : 0 < Δt) (hα : 1 / 2 ≤ α)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G) {K : Set ℝ} (hK : Convex ℝ K) {c : ℝ → ℝ}
    (hc : IsLSmoothOn1D L K c) {r_phi_old : ℝ} (hc' : deriv c r_phi_old ≠ 0)
    {F_n φ_old φ_new μ_new : EuclideanSpace ℝ (Fin d) → ℝ} {r_old r_new : ℝ}
    (hr_old : r_old ∈ K) (hr_new : r_new ∈ K)
    (hφ_old : ContDiff ℝ 2 φ_old) (hφ_new : ContDiff ℝ 2 φ_new)
    (hφ_old_per : IsBoxPeriodic a b φ_old) (hφ_new_per : IsBoxPeriodic a b φ_new)
    (hμ_new : ContDiff ℝ 2 μ_new) (hμ_new_per : IsBoxPeriodic a b μ_new)
    (hF_int : IntegrableOn (fun x ↦ F_n x * (φ_new x - φ_old x)) (euclideanBox a b) volume)
    (hstep : IsCSAVStep a b Δt α L G c r_phi_old F_n φ_old φ_new μ_new r_old r_new) :
    csavModifiedEnergy a b c φ_new r_new ≤ csavModifiedEnergy a b c φ_old r_old := by
  have hsub := csavModifiedEnergy_sub_le_of_isCSAVStep_on hab hΔt.ne' hα hK hc hc'
    hr_old hr_new hφ_old hφ_new hφ_old_per hφ_new_per hF_int hstep
  have hdiss :=
    mul_nonpos_of_nonneg_of_nonpos hΔt.le (hG.integral_mul_self_nonpos hμ_new hμ_new_per)
  have hnn : 0 ≤ ∫ x in euclideanBox a b, ‖spatialGrad φ_new x - spatialGrad φ_old x‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- **Unconditional C-SAV modified-energy stability** (`IsLSmooth1D`): for any `0 < Δt`,
`1 / 2 ≤ α`, globally `L`-smooth `c`, `deriv c r_phi_old ≠ 0`, and dissipative box operator `G`,
`csavModifiedEnergy a b c φ_new r_new ≤ csavModifiedEnergy a b c φ_old r_old`. -/
theorem csavModifiedEnergy_le_of_isCSAVStep
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ}
    (hΔt : 0 < Δt) (hα : 1 / 2 ≤ α)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G) {c : ℝ → ℝ} (hc : IsLSmooth1D L c)
    {r_phi_old : ℝ} (hc' : deriv c r_phi_old ≠ 0)
    {F_n φ_old φ_new μ_new : EuclideanSpace ℝ (Fin d) → ℝ} {r_old r_new : ℝ}
    (hφ_old : ContDiff ℝ 2 φ_old) (hφ_new : ContDiff ℝ 2 φ_new)
    (hφ_old_per : IsBoxPeriodic a b φ_old) (hφ_new_per : IsBoxPeriodic a b φ_new)
    (hμ_new : ContDiff ℝ 2 μ_new) (hμ_new_per : IsBoxPeriodic a b μ_new)
    (hF_int : IntegrableOn (fun x ↦ F_n x * (φ_new x - φ_old x)) (euclideanBox a b) volume)
    (hstep : IsCSAVStep a b Δt α L G c r_phi_old F_n φ_old φ_new μ_new r_old r_new) :
    csavModifiedEnergy a b c φ_new r_new ≤ csavModifiedEnergy a b c φ_old r_old :=
  csavModifiedEnergy_le_of_isCSAVStep_on hab hΔt hα hG convex_univ (hc.isLSmoothOn1D univ) hc'
    (mem_univ r_old) (mem_univ r_new) hφ_old hφ_new hφ_old_per hφ_new_per hμ_new hμ_new_per
    hF_int hstep

/-- Specialization of `csavModifiedEnergy_le_of_isCSAVStep` to `F_n = fun x ↦ f (φ_old x)`. -/
theorem csavModifiedEnergy_le_of_isCSAVStep_deriv
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ}
    (hΔt : 0 < Δt) (hα : 1 / 2 ≤ α)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G) {c f : ℝ → ℝ} (hc : IsLSmooth1D L c) (hf : Continuous f)
    {r_phi_old : ℝ} (hc' : deriv c r_phi_old ≠ 0)
    {φ_old φ_new μ_new : EuclideanSpace ℝ (Fin d) → ℝ} {r_old r_new : ℝ}
    (hφ_old : ContDiff ℝ 2 φ_old) (hφ_new : ContDiff ℝ 2 φ_new)
    (hφ_old_per : IsBoxPeriodic a b φ_old) (hφ_new_per : IsBoxPeriodic a b φ_new)
    (hμ_new : ContDiff ℝ 2 μ_new) (hμ_new_per : IsBoxPeriodic a b μ_new)
    (hstep : IsCSAVStep a b Δt α L G c r_phi_old (fun x ↦ f (φ_old x))
      φ_old φ_new μ_new r_old r_new) :
    csavModifiedEnergy a b c φ_new r_new ≤ csavModifiedEnergy a b c φ_old r_old :=
  csavModifiedEnergy_le_of_isCSAVStep hab hΔt hα hG hc hc'
    hφ_old hφ_new hφ_old_per hφ_new_per hμ_new hμ_new_per
    (((hf.comp hφ_old.continuous).mul (hφ_new.continuous.sub hφ_old.continuous)
      ).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)) hstep

/-- Specialization of `csavModifiedEnergy_le_of_isCSAVStep` to `F_n = fun x ↦ F (φ_old x)`. -/
theorem csavModifiedEnergy_le_of_isCSAVStep_potential
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ}
    (hΔt : 0 < Δt) (hα : 1 / 2 ≤ α)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G) {c F : ℝ → ℝ} (hc : IsLSmooth1D L c) (hF : Continuous F)
    {r_phi_old : ℝ} (hc' : deriv c r_phi_old ≠ 0)
    {φ_old φ_new μ_new : EuclideanSpace ℝ (Fin d) → ℝ} {r_old r_new : ℝ}
    (hφ_old : ContDiff ℝ 2 φ_old) (hφ_new : ContDiff ℝ 2 φ_new)
    (hφ_old_per : IsBoxPeriodic a b φ_old) (hφ_new_per : IsBoxPeriodic a b φ_new)
    (hμ_new : ContDiff ℝ 2 μ_new) (hμ_new_per : IsBoxPeriodic a b μ_new)
    (hstep : IsCSAVStep a b Δt α L G c r_phi_old (fun x ↦ F (φ_old x))
      φ_old φ_new μ_new r_old r_new) :
    csavModifiedEnergy a b c φ_new r_new ≤ csavModifiedEnergy a b c φ_old r_old :=
  csavModifiedEnergy_le_of_isCSAVStep_deriv hab hΔt hα hG hc hF hc'
    hφ_old hφ_new hφ_old_per hφ_new_per hμ_new hμ_new_per hstep

/-- **Cumulative telescoping dissipation estimate over `N` C-SAV steps**:
`0 ≤ -∑ n ∈ Finset.range N, Δt * ∫ G(μ(n+1)) * μ(n+1) ≤ E_{CS}^0 - E_{CS}^N`. -/
theorem sum_dissipation_le_of_isCSAVStep
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ}
    (hΔt : 0 < Δt) (hα : 1 / 2 ≤ α)
    {G : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hG : IsDissipativeBoxOp a b G) {c : ℝ → ℝ} (hc : IsLSmooth1D L c)
    {r_phi : ℕ → ℝ} {F_seq φ μ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {r : ℕ → ℝ} (N : ℕ)
    (hc' : ∀ n < N, deriv c (r_phi n) ≠ 0)
    (hφ : ∀ n ≤ N, ContDiff ℝ 2 (φ n) ∧ IsBoxPeriodic a b (φ n))
    (hμ : ∀ n < N, ContDiff ℝ 2 (μ (n + 1)) ∧ IsBoxPeriodic a b (μ (n + 1)))
    (hF_int : ∀ n < N,
      IntegrableOn (fun x ↦ F_seq n x * (φ (n + 1) x - φ n x)) (euclideanBox a b) volume)
    (hsteps : ∀ n < N,
      IsCSAVStep a b Δt α L G c (r_phi n) (F_seq n) (φ n) (φ (n + 1)) (μ (n + 1))
        (r n) (r (n + 1))) :
    0 ≤ -∑ n ∈ Finset.range N, Δt * (∫ x in euclideanBox a b, G (μ (n + 1)) x * μ (n + 1) x) ∧
      -∑ n ∈ Finset.range N, Δt * (∫ x in euclideanBox a b, G (μ (n + 1)) x * μ (n + 1) x) ≤
        csavModifiedEnergy a b c (φ 0) (r 0) - csavModifiedEnergy a b c (φ N) (r N) := by
  refine ⟨neg_nonneg.mpr <| Finset.sum_nonpos fun n hn ↦ ?_, ?_⟩
  · have hn' := Finset.mem_range.mp hn
    exact mul_nonpos_of_nonneg_of_nonpos hΔt.le
      (hG.integral_mul_self_nonpos (hμ n hn').1 (hμ n hn').2)
  · have hterm : ∀ n ∈ Finset.range N,
        -(Δt * ∫ x in euclideanBox a b, G (μ (n + 1)) x * μ (n + 1) x) ≤
          csavModifiedEnergy a b c (φ n) (r n) -
            csavModifiedEnergy a b c (φ (n + 1)) (r (n + 1)) := fun n hn ↦ by
      have hn' := Finset.mem_range.mp hn
      linarith [csavModifiedEnergy_sub_le_of_isCSAVStep hab hΔt.ne' hα hc (hc' n hn')
        (hφ n hn'.le).1 (hφ (n + 1) (Nat.succ_le_of_lt hn')).1
        (hφ n hn'.le).2 (hφ (n + 1) (Nat.succ_le_of_lt hn')).2
        (hF_int n hn') (hsteps n hn')]
    rw [← Finset.sum_neg_distrib]
    exact (Finset.sum_le_sum hterm).trans_eq
      (Finset.sum_range_sub' (fun k ↦ csavModifiedEnergy a b c (φ k) (r k)) N)

/-- Cumulative `H⁻¹` (`𝒢 = Δ`) gradient bound over `N` C-SAV steps when `0 ≤ c (r N)`. -/
theorem sum_norm_spatialGrad_sq_le_of_isCSAVStep_hMinusOneFlowOp
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ}
    (hΔt : 0 < Δt) (hα : 1 / 2 ≤ α) {c : ℝ → ℝ} (hc : IsLSmooth1D L c)
    {r_phi : ℕ → ℝ} {F_seq φ μ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {r : ℕ → ℝ} (N : ℕ)
    (hc_nn : 0 ≤ c (r N)) (hc' : ∀ n < N, deriv c (r_phi n) ≠ 0)
    (hφ : ∀ n ≤ N, ContDiff ℝ 2 (φ n) ∧ IsBoxPeriodic a b (φ n))
    (hμ : ∀ n < N, ContDiff ℝ 2 (μ (n + 1)) ∧ IsBoxPeriodic a b (μ (n + 1)))
    (hF_int : ∀ n < N,
      IntegrableOn (fun x ↦ F_seq n x * (φ (n + 1) x - φ n x)) (euclideanBox a b) volume)
    (hsteps : ∀ n < N,
      IsCSAVStep a b Δt α L hMinusOneFlowOp c (r_phi n) (F_seq n) (φ n) (φ (n + 1)) (μ (n + 1))
        (r n) (r (n + 1))) :
    ∑ n ∈ Finset.range N,
        Δt * (∫ x in euclideanBox a b, ‖spatialGrad (μ (n + 1)) x‖ ^ 2) ≤
      csavModifiedEnergy a b c (φ 0) (r 0) := by
  have hcum := (sum_dissipation_le_of_isCSAVStep hab hΔt hα
    (isDissipativeBoxOp_hMinusOneFlowOp a b) hc N hc' hφ hμ hF_int hsteps).2
  have hlhs : ∑ n ∈ Finset.range N,
      Δt * (∫ x in euclideanBox a b, ‖spatialGrad (μ (n + 1)) x‖ ^ 2) =
      -∑ n ∈ Finset.range N,
        Δt * (∫ x in euclideanBox a b, hMinusOneFlowOp (μ (n + 1)) x * μ (n + 1) x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' := Finset.mem_range.mp hn
    rw [integral_hMinusOneFlowOp_mul_self (hμ n hn').1 (hμ n hn').2, mul_neg, neg_neg]
  have hEN_nn : 0 ≤ csavModifiedEnergy a b c (φ N) (r N) :=
    add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)) hc_nn
  linarith

/-- Cumulative `L²` (`𝒢 = -I`) potential bound over `N` C-SAV steps when `0 ≤ c (r N)`. -/
theorem sum_sq_le_of_isCSAVStep_l2FlowOp
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {Δt α L : ℝ}
    (hΔt : 0 < Δt) (hα : 1 / 2 ≤ α) {c : ℝ → ℝ} (hc : IsLSmooth1D L c)
    {r_phi : ℕ → ℝ} {F_seq φ μ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {r : ℕ → ℝ} (N : ℕ)
    (hc_nn : 0 ≤ c (r N)) (hc' : ∀ n < N, deriv c (r_phi n) ≠ 0)
    (hφ : ∀ n ≤ N, ContDiff ℝ 2 (φ n) ∧ IsBoxPeriodic a b (φ n))
    (hμ : ∀ n < N, ContDiff ℝ 2 (μ (n + 1)) ∧ IsBoxPeriodic a b (μ (n + 1)))
    (hF_int : ∀ n < N,
      IntegrableOn (fun x ↦ F_seq n x * (φ (n + 1) x - φ n x)) (euclideanBox a b) volume)
    (hsteps : ∀ n < N,
      IsCSAVStep a b Δt α L l2FlowOp c (r_phi n) (F_seq n) (φ n) (φ (n + 1)) (μ (n + 1))
        (r n) (r (n + 1))) :
    ∑ n ∈ Finset.range N, Δt * (∫ x in euclideanBox a b, (μ (n + 1) x) ^ 2) ≤
      csavModifiedEnergy a b c (φ 0) (r 0) := by
  have hcum := (sum_dissipation_le_of_isCSAVStep hab hΔt hα
    (isDissipativeBoxOp_l2FlowOp a b) hc N hc' hφ hμ hF_int hsteps).2
  have hlhs : ∑ n ∈ Finset.range N, Δt * (∫ x in euclideanBox a b, (μ (n + 1) x) ^ 2) =
      -∑ n ∈ Finset.range N,
        Δt * (∫ x in euclideanBox a b, l2FlowOp (μ (n + 1)) x * μ (n + 1) x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [integral_l2FlowOp_mul_self, mul_neg, neg_neg]
  have hEN_nn : 0 ≤ csavModifiedEnergy a b c (φ N) (r N) :=
    add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)) hc_nn
  linarith

end SemiDiscreteCSAV

/-! ### 4. Softplus Convexifier, Section 4 `[0, 2π]²` PDEs, and Non-Degenerate C-SAV Witness -/

section SoftplusAndTwoPiBenchmarks

/-- Strict positivity `0 < deriv Real.softplus r` for every `r : ℝ`. -/
theorem deriv_softplus_pos (r : ℝ) : 0 < deriv Real.softplus r := by
  rw [Real.deriv_softplus]; positivity

/-- Inverse `softplusInv y = log (exp y - 1)` of `Real.softplus` on `(0, ∞)`. -/
@[expose]
def softplusInv (y : ℝ) : ℝ := Real.log (Real.exp y - 1)
theorem softplusInv_def (y : ℝ) : softplusInv y = Real.log (Real.exp y - 1) := rfl
@[simp, grind =] theorem softplusInv_apply (y : ℝ) :
    softplusInv y = Real.log (Real.exp y - 1) := rfl

/-- Right-inverse identity `Real.softplus (softplusInv y) = y` for all `y > 0`. -/
theorem softplus_softplusInv {y : ℝ} (hy : 0 < y) : Real.softplus (softplusInv y) = y := by
  have hgt : 1 < Real.exp y := Real.one_lt_exp_iff.mpr hy
  rw [Real.softplus_def, softplusInv_apply, Real.exp_log (by linarith), add_sub_cancel,
    Real.log_exp]

/-- Left-inverse identity `softplusInv (Real.softplus r) = r` for all `r : ℝ`. -/
theorem softplusInv_softplus (r : ℝ) : softplusInv (Real.softplus r) = r := by
  rw [softplusInv_apply, Real.exp_softplus, add_sub_cancel_left, Real.log_exp]

/-- Continuity of `softplusInv` at every `y > 0`. -/
theorem continuousAt_softplusInv {y : ℝ} (hy : 0 < y) : ContinuousAt softplusInv y := by
  have hne : Real.exp y - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hy).ne'
  have hsub : ContinuousAt (fun z : ℝ ↦ Real.exp z - 1) y :=
    Real.continuous_exp.continuousAt.sub continuousAt_const
  exact ContinuousAt.comp (Real.continuousAt_log hne) hsub

private lemma twoPi_zero_le (d : ℕ) (i : Fin d) :
    (0 : EuclideanSpace ℝ (Fin d)) i ≤ twoPiVec d i := by simp [Real.two_pi_pos.le]

/-- **Section 4 Allen–Cahn double-well energy dissipation on `[0, 2π]²`**. -/
theorem deriv_allenCahn_doubleWell_twoPi_nonpos {M ε : ℝ} (hM : 0 ≤ M)
    {φ μ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hφ_per : ∀ t, IsBoxPeriodic 0 (twoPiVec 2) (φ t)) {t₀ : ℝ}
    (hμ : ContDiff ℝ 2 (μ t₀)) (hμ_per : IsBoxPeriodic 0 (twoPiVec 2) (μ t₀))
    (hsol : IsAllenCahnSolution M ε doubleWellDeriv φ μ t₀) :
    deriv (fun t ↦ freeEnergy 0 (twoPiVec 2) ε doubleWellPotential (φ t)) t₀ ≤ 0 :=
  deriv_freeEnergy_nonpos_of_isGradientFlowSolution (twoPi_zero_le 2)
    (isDissipativeBoxOp_allenCahnFlowOp _ _ hM)
    (contDiff_doubleWellPotential.of_le (by simp)) deriv_doubleWellPotential
    hφ hφ_per hμ hμ_per hsol

/-- **Section 4 Cahn–Hilliard double-well energy dissipation on `[0, 2π]²`**. -/
theorem deriv_cahnHilliard_doubleWell_twoPi_nonpos {M ε : ℝ} (hM : 0 ≤ M)
    {φ μ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hφ_per : ∀ t, IsBoxPeriodic 0 (twoPiVec 2) (φ t)) {t₀ : ℝ}
    (hμ : ContDiff ℝ 2 (μ t₀)) (hμ_per : IsBoxPeriodic 0 (twoPiVec 2) (μ t₀))
    (hsol : IsCahnHilliardSolution M ε doubleWellDeriv φ μ t₀) :
    deriv (fun t ↦ freeEnergy 0 (twoPiVec 2) ε doubleWellPotential (φ t)) t₀ ≤ 0 :=
  deriv_freeEnergy_nonpos_of_isGradientFlowSolution (twoPi_zero_le 2)
    (isDissipativeBoxOp_cahnHilliardFlowOp _ _ hM)
    (contDiff_doubleWellPotential.of_le (by simp)) deriv_doubleWellPotential
    hφ hφ_per hμ hμ_per hsol

/-- **Section 4 Cahn–Hilliard double-well mass conservation on `[0, 2π]²`**. -/
theorem hasDerivAt_mass_cahnHilliard_doubleWell_twoPi_eq_zero
    {M ε : ℝ} {φ μ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t₀ : ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hμ : ContDiff ℝ 2 (μ t₀)) (hμ_per : IsBoxPeriodic 0 (twoPiVec 2) (μ t₀))
    (hsol : IsCahnHilliardSolution M ε doubleWellDeriv φ μ t₀) :
    HasDerivAt (fun t ↦ ∫ x in euclideanBox 0 (twoPiVec 2), φ t x) 0 t₀ :=
  hasDerivAt_mass_cahnHilliardFlowOp_eq_zero (twoPi_zero_le 2) hφ hμ hμ_per hsol

private def mode31 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.sin (3 * x 0) * Real.cos (x 1)
private def mode13 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.sin (x 0) * Real.cos (3 * x 1)
private def mode33 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.sin (3 * x 0) * Real.cos (3 * x 1)

private lemma hasFDerivAt_comp_coord_csav {d : ℕ} {g : ℝ → ℝ} {g' : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (j : Fin d) (hg : HasDerivAt g g' (x j)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ g (y j))
      (g' • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
        (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap)) x :=
  hg.comp_hasFDerivAt x
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap).hasFDerivAt

private lemma partialDeriv_comp_coord_csav {d : ℕ} {g : ℝ → ℝ} {g' : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (i j : Fin d) (hg : HasDerivAt g g' (x j)) :
    partialDeriv i (fun y : EuclideanSpace ℝ (Fin d) ↦ g (y j)) x =
      if j = i then g' else 0 := by
  classical
  rw [partialDeriv_apply, (hasFDerivAt_comp_coord_csav j hg).fderiv, smul_apply, smul_eq_mul]
  change g' * (EuclideanSpace.single i (1 : ℝ)) j = _; rw [PiLp.single_apply]
  by_cases hji : j = i <;> simp [hji]

private lemma contDiff_sin_mul_cos_twoPi (k₁ k₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (k₁ * x 0) * Real.cos (k₂ * x 1)) :=
  (Real.contDiff_sin.comp (contDiff_const.mul
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).mul
    (Real.contDiff_cos.comp (contDiff_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))

private lemma isBoxPeriodic_sin_mul_cos_twoPi (k₁ k₂ : ℤ) :
    IsBoxPeriodic 0 (twoPiVec 2) (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin ((k₁ : ℝ) * x 0) * Real.cos ((k₂ : ℝ) * x 1)) := by
  have hs := isBoxPeriodic_sin_mode (a := (0 : EuclideanSpace ℝ (Fin 2))) (b := twoPiVec 2)
    (i := 0) (by simp [Real.pi_pos]) k₁
  have hc := isBoxPeriodic_cos_mode (a := (0 : EuclideanSpace ℝ (Fin 2))) (b := twoPiVec 2)
    (i := 1) (by simp [Real.pi_pos]) k₂
  rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (2 * Real.pi * (k₁ : ℝ) * (x 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0) /
        (twoPiVec 2 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0))) = fun x ↦ Real.sin ((k₁ : ℝ) * x 0) from
    funext fun x ↦ by
      congr 1; simp only [twoPiVec_apply, PiLp.zero_apply, sub_zero]
      field_simp [Real.two_pi_pos.ne']] at hs
  rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.cos (2 * Real.pi * (k₂ : ℝ) * (x 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1) /
        (twoPiVec 2 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1))) = fun x ↦ Real.cos ((k₂ : ℝ) * x 1) from
    funext fun x ↦ by
      congr 1; simp only [twoPiVec_apply, PiLp.zero_apply, sub_zero]
      field_simp [Real.two_pi_pos.ne']] at hc
  exact hs.mul hc

private lemma laplacian_sin_mul_cos_twoPi (k₁ k₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (k₁ * y 0) * Real.cos (k₂ * y 1)) x =
      -(k₁ ^ 2 + k₂ ^ 2) * (Real.sin (k₁ * x 0) * Real.cos (k₂ * x 1)) := by
  let m : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.sin (k₁ * y 0) * Real.cos (k₂ * y 1)
  have hm_cd : ContDiff ℝ 2 m := (contDiff_sin_mul_cos_twoPi k₁ k₂).of_le (by simp)
  change Δ m x = -(k₁ ^ 2 + k₂ ^ 2) * m x
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hm_cd.contDiffAt, Fin.sum_univ_two]
  have hds_1d : ∀ z : ℝ, HasDerivAt (fun t ↦ Real.sin (k₁ * t)) (k₁ * Real.cos (k₁ * z)) z :=
    fun z ↦ by
      have hl : HasDerivAt (fun t ↦ k₁ * t) k₁ z := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul k₁
      simpa only [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (k₁ * z)).comp z hl
  have hdc_1d : ∀ z : ℝ, HasDerivAt (fun t ↦ Real.cos (k₂ * t)) (-k₂ * Real.sin (k₂ * z)) z :=
    fun z ↦ by
      have hl : HasDerivAt (fun t ↦ k₂ * t) k₂ z := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul k₂
      simpa only [Function.comp_def] using
        ((Real.hasDerivAt_cos (k₂ * z)).comp z hl).congr_deriv (by ring)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hp0 : partialDeriv 0 m = fun y ↦ (k₁ * Real.cos (k₁ * y 0)) * Real.cos (k₂ * y 1) := by
    funext y
    change partialDeriv 0 (fun z ↦ Real.sin (k₁ * z 0) * Real.cos (k₂ * z 1)) y = _
    rw [partialDeriv_fun_mul 0 (hasFDerivAt_comp_coord_csav 0 (hds_1d (y 0))).differentiableAt
      (hasFDerivAt_comp_coord_csav 1 (hdc_1d (y 1))).differentiableAt,
      partialDeriv_comp_coord_csav 0 0 (hds_1d (y 0)),
      partialDeriv_comp_coord_csav 0 1 (hdc_1d (y 1))]
    simp only [h10, ↓reduceIte]; ring
  have hp1 : partialDeriv 1 m = fun y ↦ Real.sin (k₁ * y 0) * (-k₂ * Real.sin (k₂ * y 1)) := by
    funext y
    change partialDeriv 1 (fun z ↦ Real.sin (k₁ * z 0) * Real.cos (k₂ * z 1)) y = _
    rw [partialDeriv_fun_mul 1 (hasFDerivAt_comp_coord_csav 0 (hds_1d (y 0))).differentiableAt
      (hasFDerivAt_comp_coord_csav 1 (hdc_1d (y 1))).differentiableAt,
      partialDeriv_comp_coord_csav 1 0 (hds_1d (y 0)),
      partialDeriv_comp_coord_csav 1 1 (hdc_1d (y 1))]
    simp only [h01, ↓reduceIte]; ring
  have hds2 : HasDerivAt (fun t ↦ k₁ * Real.cos (k₁ * t)) (-(k₁ ^ 2) * Real.sin (k₁ * x 0))
      (x 0) := by
    have hl : HasDerivAt (fun t ↦ k₁ * t) k₁ (x 0) := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id (x 0)).const_mul k₁
    simpa only [Function.comp_def] using
      (((Real.hasDerivAt_cos (k₁ * x 0)).comp (x 0) hl).const_mul k₁).congr_deriv (by ring)
  have hdc2 : HasDerivAt (fun t ↦ -k₂ * Real.sin (k₂ * t)) (-(k₂ ^ 2) * Real.cos (k₂ * x 1))
      (x 1) := by
    have hl : HasDerivAt (fun t ↦ k₂ * t) k₂ (x 1) := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id (x 1)).const_mul k₂
    simpa only [Function.comp_def] using
      (((Real.hasDerivAt_sin (k₂ * x 1)).comp (x 1) hl).const_mul (-k₂)).congr_deriv (by ring)
  have h00 : partialDeriv 0 (partialDeriv 0 m) x = -(k₁ ^ 2) * m x := by
    rw [hp0, partialDeriv_fun_mul 0 (hasFDerivAt_comp_coord_csav 0 hds2).differentiableAt
      (hasFDerivAt_comp_coord_csav 1 (hdc_1d (x 1))).differentiableAt,
      partialDeriv_comp_coord_csav 0 0 hds2, partialDeriv_comp_coord_csav 0 1 (hdc_1d (x 1))]
    simp only [h10, ↓reduceIte, m]; ring
  have h11 : partialDeriv 1 (partialDeriv 1 m) x = -(k₂ ^ 2) * m x := by
    rw [hp1, partialDeriv_fun_mul 1 (hasFDerivAt_comp_coord_csav 0 (hds_1d (x 0))).differentiableAt
      (hasFDerivAt_comp_coord_csav 1 hdc2).differentiableAt,
      partialDeriv_comp_coord_csav 1 0 (hds_1d (x 0)), partialDeriv_comp_coord_csav 1 1 hdc2]
    simp only [h01, ↓reduceIte, m]; ring
  rw [h00, h11]; ring

private lemma doubleWellDeriv_sinCosMode2D (x : EuclideanSpace ℝ (Fin 2)) :
    doubleWellDeriv (sinCosMode2D x) =
      (-7 / 16 : ℝ) * sinCosMode2D x + (-3 / 16 : ℝ) * mode31 x +
        (3 / 16 : ℝ) * mode13 x + (-1 / 16 : ℝ) * mode33 x := by
  rw [doubleWellDeriv_apply, sinCosMode2D_apply, mode31, mode13, mode33,
    Real.sin_three_mul, Real.cos_three_mul]; ring

/-- **Concrete non-degenerate `[0, 2π]²` Softplus + double-well C-SAV witness**: starting from
Section 4's non-constant smooth periodic benchmark initial condition `φ_old = sinCosMode2D`
(`φ(x, y) = sin x cos y`, with strictly positive Dirichlet energy) and exact C-SAV auxiliary value
`r_old = csavScalarAux 0 (twoPiVec 2) softplusInv doubleWellPotential 1 sinCosMode2D`, there exist
distinct `C^∞` box-periodic `φ_new ≠ φ_old`, `C^∞` box-periodic `μ_new ≠ 0`, and `r_new : ℝ`
solving the linear C-SAV step `IsCSAVStep` for `l2FlowOp` with `c = Real.softplus`, `L = 1 / 4`,
`α = 1 / 2`, `Δt = 1`, and `F_n = doubleWellDeriv ∘ φ_old`, with strictly decreased modified energy
`csavModifiedEnergy 0 (twoPiVec 2) Real.softplus φ_new r_new <
  csavModifiedEnergy 0 (twoPiVec 2) Real.softplus φ_old r_old`. -/
theorem exists_nontrivial_softplus_doubleWell_csavStep_twoPi :
    let a : EuclideanSpace ℝ (Fin 2) := 0
    let b : EuclideanSpace ℝ (Fin 2) := twoPiVec 2
    let φ_old : EuclideanSpace ℝ (Fin 2) → ℝ := sinCosMode2D
    let r_old : ℝ := csavScalarAux a b softplusInv doubleWellPotential 1 φ_old
    0 < bulkEnergy a b doubleWellPotential φ_old + 1 ∧
    Real.softplus r_old = bulkEnergy a b doubleWellPotential φ_old + 1 ∧
    0 < ∫ x in euclideanBox a b, ‖spatialGrad φ_old x‖ ^ 2 ∧
    ∃ (φ_new μ_new : EuclideanSpace ℝ (Fin 2) → ℝ) (r_new : ℝ),
      φ_new ≠ φ_old ∧ μ_new ≠ 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) φ_new ∧ IsBoxPeriodic a b φ_new ∧
      ContDiff ℝ (⊤ : ℕ∞) μ_new ∧ IsBoxPeriodic a b μ_new ∧
      IsCSAVStep a b 1 (1 / 2) (1 / 4) l2FlowOp Real.softplus r_old
        (fun x ↦ doubleWellDeriv (φ_old x)) φ_old φ_new μ_new r_old r_new ∧
      csavModifiedEnergy a b Real.softplus φ_new r_new <
        csavModifiedEnergy a b Real.softplus φ_old r_old := by
  intro a b φ_old r_old
  have hab : ∀ i, a i ≤ b i := twoPi_zero_le 2
  have hbulk_nn : 0 ≤ bulkEnergy a b doubleWellPotential φ_old :=
    bulkEnergy_nonneg fun x _ ↦ doubleWellPotential_nonneg (φ_old x)
  have hpos : 0 < bulkEnergy a b doubleWellPotential φ_old + 1 := by linarith
  have hsp_rold : Real.softplus r_old = bulkEnergy a b doubleWellPotential φ_old + 1 :=
    apply_csavScalarAux (fun _ hy ↦ softplus_softplusInv hy) hpos
  refine ⟨hpos, hsp_rold, integral_norm_spatialGrad_sinCosMode2D_sq_pos, ?_⟩
  let F_n : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ doubleWellDeriv (φ_old x)
  let ψ_base : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 3 : ℝ) * φ_old x
  let ψ_nl : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (-7 / 48 : ℝ) * φ_old x + (-3 / 176 : ℝ) * mode31 x +
      (3 / 176 : ℝ) * mode13 x + (-1 / 304 : ℝ) * mode33 x
  have hm11_cd : ContDiff ℝ (⊤ : ℕ∞) φ_old := contDiff_sinCosMode2D
  have hm31_cd : ContDiff ℝ (⊤ : ℕ∞) mode31 := by
    rw [show mode31 = fun x ↦ Real.sin (3 * x 0) * Real.cos (1 * x 1) from
      funext fun x ↦ by simp [mode31]]; exact contDiff_sin_mul_cos_twoPi 3 1
  have hm13_cd : ContDiff ℝ (⊤ : ℕ∞) mode13 := by
    rw [show mode13 = fun x ↦ Real.sin (1 * x 0) * Real.cos (3 * x 1) from
      funext fun x ↦ by simp [mode13]]; exact contDiff_sin_mul_cos_twoPi 1 3
  have hm33_cd : ContDiff ℝ (⊤ : ℕ∞) mode33 := contDiff_sin_mul_cos_twoPi 3 3
  have hψ_base_cd : ContDiff ℝ (⊤ : ℕ∞) ψ_base := contDiff_const.mul hm11_cd
  have hψ_nl_cd : ContDiff ℝ (⊤ : ℕ∞) ψ_nl :=
    (((contDiff_const.mul hm11_cd).add (contDiff_const.mul hm31_cd)).add
      (contDiff_const.mul hm13_cd)).add (contDiff_const.mul hm33_cd)
  have hlap_smul : ∀ (c₀ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      Δ (fun y ↦ c₀ * u y) x = c₀ * Δ u x := fun c₀ u x ↦ by
    change Δ (c₀ • u) x = c₀ * Δ u x
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
      fderiv_const_smul_field c₀, fderiv_const_smul_field c₀,
      Pi.smul_apply, map_smul, smul_eq_mul]
  have hlap_add : ∀ {u v : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
      (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin 2)),
      Δ (fun y ↦ u y + v y) x = Δ u x + Δ v x := fun {u v} hu hv x ↦ by
    change Δ (u + v) x = Δ u x + Δ v x
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL]
    have hf1 : fderiv ℝ (u + v) = fderiv ℝ u + fderiv ℝ v := funext fun y ↦
      fderiv_add (hu.differentiable two_ne_zero y) (hv.differentiable two_ne_zero y)
    have hf2 : fderiv ℝ (fderiv ℝ u + fderiv ℝ v) x =
        fderiv ℝ (fderiv ℝ u) x + fderiv ℝ (fderiv ℝ v) x :=
      fderiv_add ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
        ((hv.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
    rw [hf1, hf2, map_add]
  have hm31_per : IsBoxPeriodic a b mode31 := by
    rw [show mode31 = fun x ↦ Real.sin (((3 : ℤ) : ℝ) * x 0) * Real.cos (((1 : ℤ) : ℝ) * x 1) from
      funext fun x ↦ by simp [mode31]]
    exact isBoxPeriodic_sin_mul_cos_twoPi 3 1
  have hm13_per : IsBoxPeriodic a b mode13 := by
    rw [show mode13 = fun x ↦ Real.sin (((1 : ℤ) : ℝ) * x 0) * Real.cos (((3 : ℤ) : ℝ) * x 1) from
      funext fun x ↦ by simp [mode13]]
    exact isBoxPeriodic_sin_mul_cos_twoPi 1 3
  have hm33_per : IsBoxPeriodic a b mode33 := by
    rw [show mode33 = fun x ↦ Real.sin (((3 : ℤ) : ℝ) * x 0) * Real.cos (((3 : ℤ) : ℝ) * x 1) from
      funext fun x ↦ by simp [mode33]]
    exact isBoxPeriodic_sin_mul_cos_twoPi 3 3
  have hψ_base_per : IsBoxPeriodic a b ψ_base := isBoxPeriodic_sinCosMode2D.smul (1 / 3 : ℝ)
  have hψ_nl_per : IsBoxPeriodic a b ψ_nl :=
    (((isBoxPeriodic_sinCosMode2D.smul (-7 / 48 : ℝ)).add (hm31_per.smul (-3 / 176 : ℝ))).add
      (hm13_per.smul (3 / 176 : ℝ))).add (hm33_per.smul (-1 / 304 : ℝ))
  have hΔ_base : ∀ x, ψ_base x - Δ ψ_base x = φ_old x := fun x ↦ by
    rw [hlap_smul (1 / 3) φ_old x, laplacian_sinCosMode2D]; dsimp only [ψ_base, φ_old]; ring
  have hΔ_nl : ∀ x, ψ_nl x - Δ ψ_nl x = F_n x := fun x ↦ by
    let u1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (-7 / 48 : ℝ) * φ_old y
    let u2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (-3 / 176 : ℝ) * mode31 y
    let u3 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (3 / 176 : ℝ) * mode13 y
    let u4 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (-1 / 304 : ℝ) * mode33 y
    have hu1 : ContDiff ℝ 2 u1 := (contDiff_const.mul hm11_cd).of_le (by simp)
    have hu2 : ContDiff ℝ 2 u2 := (contDiff_const.mul hm31_cd).of_le (by simp)
    have hu3 : ContDiff ℝ 2 u3 := (contDiff_const.mul hm13_cd).of_le (by simp)
    have hu4 : ContDiff ℝ 2 u4 := (contDiff_const.mul hm33_cd).of_le (by simp)
    have hlap : Δ ψ_nl x = Δ u1 x + Δ u2 x + Δ u3 x + Δ u4 x := by
      change Δ (fun y ↦ ((u1 y + u2 y) + u3 y) + u4 y) x = _
      rw [hlap_add ((hu1.add hu2).add hu3) hu4 x, hlap_add (hu1.add hu2) hu3 x,
        hlap_add hu1 hu2 x]
    have hl1 : Δ u1 x = (-7 / 48 : ℝ) * (-2 * φ_old x) := by
      rw [hlap_smul (-7 / 48) φ_old x, laplacian_sinCosMode2D]
    have hl2 : Δ u2 x = (-3 / 176 : ℝ) * (-10 * mode31 x) := by
      rw [hlap_smul (-3 / 176) mode31 x]
      have hm := laplacian_sin_mul_cos_twoPi 3 1 x
      simp only [one_mul] at hm
      change (-3 / 176 : ℝ) *
        Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (3 * y 0) * Real.cos (y 1)) x = _
      rw [hm]; dsimp only [mode31]; ring
    have hl3 : Δ u3 x = (3 / 176 : ℝ) * (-10 * mode13 x) := by
      rw [hlap_smul (3 / 176) mode13 x]
      have hm := laplacian_sin_mul_cos_twoPi 1 3 x
      simp only [one_mul] at hm
      change (3 / 176 : ℝ) *
        Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y 0) * Real.cos (3 * y 1)) x = _
      rw [hm]; dsimp only [mode13]; ring
    have hl4 : Δ u4 x = (-1 / 304 : ℝ) * (-18 * mode33 x) := by
      rw [hlap_smul (-1 / 304) mode33 x]
      have hm := laplacian_sin_mul_cos_twoPi 3 3 x
      change (-1 / 304 : ℝ) *
        Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (3 * y 0) * Real.cos (3 * y 1)) x = _
      rw [hm]; dsimp only [mode33]; ring
    rw [hlap, hl1, hl2, hl3, hl4]; dsimp only [ψ_nl, F_n, φ_old]
    rw [doubleWellDeriv_sinCosMode2D x]; ring
  have hFn_cd : ContDiff ℝ (⊤ : ℕ∞) F_n :=
    contDiff_sinCosMode2D.mul ((contDiff_sinCosMode2D.pow 2).sub contDiff_const)
  let I₀ : ℝ := ∫ x in euclideanBox a b, F_n x * (ψ_base x - φ_old x)
  let I₁ : ℝ := ∫ x in euclideanBox a b, F_n x * ψ_nl x
  have hI₁_nn : 0 ≤ I₁ := by
    have hpw : ∀ x, F_n x * ψ_nl x = (ψ_nl x) ^ 2 + ψ_nl x * (-Δ ψ_nl x) := fun x ↦ by
      rw [← hΔ_nl x]; ring
    have hint1 : IntegrableOn (fun x ↦ (ψ_nl x) ^ 2) (euclideanBox a b) volume :=
      (hψ_nl_cd.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
    have hint2 : IntegrableOn (fun x ↦ ψ_nl x * (-Δ ψ_nl x)) (euclideanBox a b) volume :=
      (hψ_nl_cd.continuous.mul ((hψ_nl_cd.of_le (by simp) : ContDiff ℝ 2 ψ_nl).laplacian
        (m := 0) (by norm_num)).continuous.neg).continuousOn.integrableOn_compact
        (isCompact_euclideanBox a b)
    dsimp only [I₁]; simp_rw [hpw]
    rw [integral_add hint1 hint2, integral_mul_neg_laplacian_euclideanBox_of_isBoxPeriodic hab
      (hψ_nl_cd.of_le (by simp)) (hψ_nl_cd.of_le (by simp)) hψ_nl_per hψ_nl_per]
    simp_rw [real_inner_self_eq_norm_sq]
    exact add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  set D := deriv Real.softplus r_old
  have hD_pos : 0 < D := deriv_softplus_pos r_old
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hdenom_pos : 0 < 8 * D ^ 2 + I₁ := by positivity
  let γ : ℝ := -(8 * D ^ 2 + I₀) / (8 * D ^ 2 + I₁)
  let φ_new : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ψ_base x + γ * ψ_nl x
  let μ_new : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ φ_old x - φ_new x
  let r_new : ℝ := r_old + (1 / D) * ∫ x in euclideanBox a b, F_n x * (φ_new x - φ_old x)
  have hφ_new_cd : ContDiff ℝ (⊤ : ℕ∞) φ_new := hψ_base_cd.add (contDiff_const.mul hψ_nl_cd)
  have hφ_new_per : IsBoxPeriodic a b φ_new := hψ_base_per.add (hψ_nl_per.smul γ)
  have hμ_new_cd : ContDiff ℝ (⊤ : ℕ∞) μ_new := hm11_cd.sub hφ_new_cd
  have hμ_new_per : IsBoxPeriodic a b μ_new := isBoxPeriodic_sinCosMode2D.sub hφ_new_per
  have hint_diff : ∫ x in euclideanBox a b, F_n x * (φ_new x - φ_old x) = I₀ + γ * I₁ := by
    have hint0 : IntegrableOn (fun x ↦ F_n x * (ψ_base x - φ_old x)) (euclideanBox a b) volume :=
      (hFn_cd.continuous.mul (hψ_base_cd.continuous.sub hm11_cd.continuous)
        ).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
    have hint1 : IntegrableOn (fun x ↦ γ * (F_n x * ψ_nl x)) (euclideanBox a b) volume :=
      ((hFn_cd.continuous.mul hψ_nl_cd.continuous).const_mul γ
        ).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
    simp_rw [show ∀ x, F_n x * (φ_new x - φ_old x) =
      F_n x * (ψ_base x - φ_old x) + γ * (F_n x * ψ_nl x) from fun x ↦ by dsimp only [φ_new]; ring]
    rw [integral_add hint0 hint1, integral_const_mul]
  have hγ_eq : (D + (1 / 2) * (1 / 4) * (r_new - r_old)) / D = -γ := by
    have hdr : r_new - r_old = (I₀ + γ * I₁) / D := by dsimp only [r_new]; rw [hint_diff]; ring
    rw [hdr]; dsimp only [γ]; field_simp [hD_ne, hdenom_pos.ne']; ring
  have hstep : IsCSAVStep a b 1 (1 / 2) (1 / 4) l2FlowOp Real.softplus r_old
      F_n φ_old φ_new μ_new r_old r_new := by
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_⟩
    · dsimp only [μ_new]; rw [div_one, l2FlowOp_apply]; ring
    · rw [hγ_eq]
      have hlap : Δ φ_new x = Δ ψ_base x + γ * Δ ψ_nl x := by
        rw [hlap_add (hψ_base_cd.of_le (by simp)) ((contDiff_const.mul hψ_nl_cd).of_le (by simp)) x,
          hlap_smul γ ψ_nl x]
      have hb := hΔ_base x; have hn := hΔ_nl x
      dsimp only [μ_new, φ_new]; rw [hlap]
      linear_combination -hb - γ * hn
    · dsimp only [r_new]; ring
  let q₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2, Real.pi]
  let q₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 6, Real.pi]
  have hq₁_int : q₁ ∈ interior (euclideanBox a b) := by
    rw [interior_euclideanBox, Set.mem_ofPred_eq]; intro i; fin_cases i
    · change (0 : ℝ) < Real.pi / 2 ∧ Real.pi / 2 < 2 * Real.pi
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · change (0 : ℝ) < Real.pi ∧ Real.pi < 2 * Real.pi
      exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hq₂_int : q₂ ∈ interior (euclideanBox a b) := by
    rw [interior_euclideanBox, Set.mem_ofPred_eq]; intro i; fin_cases i
    · change (0 : ℝ) < Real.pi / 6 ∧ Real.pi / 6 < 2 * Real.pi
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · change (0 : ℝ) < Real.pi ∧ Real.pi < 2 * Real.pi
      exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hsin_3pi_div_2 : Real.sin (3 * (Real.pi / 2)) = -1 := by
    rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  have hcos_3pi : Real.cos (3 * Real.pi) = -1 := by
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
  have hsin_3pi_div_6 : Real.sin (3 * (Real.pi / 6)) = 1 := by
    rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hq₁_vals : φ_old q₁ = -1 ∧ mode31 q₁ = 1 ∧ mode13 q₁ = -1 ∧ mode33 q₁ = 1 :=
    ⟨by change Real.sin (Real.pi / 2) * Real.cos Real.pi = -1; simp,
     by change Real.sin (3 * (Real.pi / 2)) * Real.cos Real.pi = 1; rw [hsin_3pi_div_2]; simp,
     by change Real.sin (Real.pi / 2) * Real.cos (3 * Real.pi) = -1; rw [hcos_3pi]; simp,
     by change Real.sin (3 * (Real.pi / 2)) * Real.cos (3 * Real.pi) = 1
        rw [hsin_3pi_div_2, hcos_3pi]; norm_num⟩
  have hq₂_vals : φ_old q₂ = -1 / 2 ∧ mode31 q₂ = -1 ∧ mode13 q₂ = -1 / 2 ∧ mode33 q₂ = -1 :=
    ⟨by change Real.sin (Real.pi / 6) * Real.cos Real.pi = -1 / 2
        rw [Real.sin_pi_div_six, Real.cos_pi]; norm_num,
     by change Real.sin (3 * (Real.pi / 6)) * Real.cos Real.pi = -1; rw [hsin_3pi_div_6]; simp,
     by change Real.sin (Real.pi / 6) * Real.cos (3 * Real.pi) = -1 / 2
        rw [Real.sin_pi_div_six, hcos_3pi]; norm_num,
     by change Real.sin (3 * (Real.pi / 6)) * Real.cos (3 * Real.pi) = -1
        rw [hsin_3pi_div_6, hcos_3pi]; norm_num⟩
  have hnot_both_zero : μ_new q₁ ≠ 0 ∨ μ_new q₂ ≠ 0 := by
    by_contra hboth; push Not at hboth
    have he1 : μ_new q₁ = 0 := hboth.1; have he2 : μ_new q₂ = 0 := hboth.2
    dsimp only [μ_new, φ_new, ψ_base, ψ_nl] at he1 he2
    rw [hq₁_vals.1, hq₁_vals.2.1, hq₁_vals.2.2.1, hq₁_vals.2.2.2] at he1
    rw [hq₂_vals.1, hq₂_vals.2.1, hq₂_vals.2.2.1, hq₂_vals.2.2.2] at he2
    linarith
  obtain ⟨q₀, hq₀_int, hq₀_ne⟩ : ∃ q₀ ∈ interior (euclideanBox a b), μ_new q₀ ≠ 0 := by
    rcases hnot_both_zero with h1 | h2
    · exact ⟨q₁, hq₁_int, h1⟩
    · exact ⟨q₂, hq₂_int, h2⟩
  have hμ_ne_zero : μ_new ≠ 0 := fun h0 ↦ hq₀_ne (congrFun h0 q₀)
  have hφ_ne : φ_new ≠ φ_old := fun heq ↦ hμ_ne_zero (by funext x; simp [μ_new, heq])
  have hint_Fn : IntegrableOn (fun x ↦ F_n x * (φ_new x - φ_old x)) (euclideanBox a b) volume :=
    (hFn_cd.continuous.mul (hφ_new_cd.continuous.sub hm11_cd.continuous)
      ).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  have hsub_le := csavModifiedEnergy_sub_le_of_isCSAVStep hab one_ne_zero le_rfl
    isLSmooth1D_softplus hD_ne (hm11_cd.of_le (by simp)) (hφ_new_cd.of_le (by simp))
    isBoxPeriodic_sinCosMode2D hφ_new_per hint_Fn hstep
  have hsq_pos : 0 < ∫ x in euclideanBox a b, (μ_new x) ^ 2 := by
    have hμsq_cont : Continuous (fun x ↦ (μ_new x) ^ 2) := hμ_new_cd.continuous.pow 2
    have hμsq_int : IntegrableOn (fun x ↦ (μ_new x) ^ 2) (euclideanBox a b) volume :=
      hμsq_cont.continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hμsq_int]
    obtain ⟨rad, hrad, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
      (hμsq_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (sq_pos_of_ne_zero hq₀_ne)))
      (isOpen_interior.mem_nhds hq₀_int)
    exact (measure_ball_pos volume q₀ hrad).trans_le <|
      measure_mono fun z hz ↦ ⟨(hball hz).1.ne', interior_subset (hball hz).2⟩
  have hrhs_neg : (1 : ℝ) * (∫ x in euclideanBox a b, l2FlowOp μ_new x * μ_new x) < 0 := by
    rw [one_mul, integral_l2FlowOp_mul_self]; linarith
  exact ⟨φ_new, μ_new, r_new, hφ_ne, hμ_ne_zero, hφ_new_cd, hφ_new_per, hμ_new_cd, hμ_new_per,
    hstep, by linarith⟩

end SoftplusAndTwoPiBenchmarks

end Papers.arxiv_2306_06586
