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

public import Papers.arxiv_2311_15552.EllipticPrelims
public import Papers.arxiv_2311_15552.Nemytskii
public import Papers.arxiv_2311_15552.PartialCriticalPoints

import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Coupled Dirichlet Elliptic Systems on `H¹₀(Ω)` via Partial Functionals

This module formalizes, under standard Lean axioms, Subsection 3.1 of Andrei Stan, *"Role of
partial functionals in the study of variational systems"* (`arXiv:2311.15552v1`), applying the
abstract Hilbert-space partial-functional theory to coupled nonlinear Dirichlet elliptic systems on
`H¹₀(Ω)` equipped with the operator-induced energy Hilbert space `EnergyH10`:

1. **Elliptic Nemytskii potential, system energies, Riesz partial gradients, and weak solutions**:
   defines `ellipticNemytskiiFunctional`, `ellipticEnergyFunctional`, `ellipticPartialEnergy1`, and
   `ellipticPartialEnergy2` on `EnergyH10 hA hsym`, establishes `C¹` Fréchet regularity and exact
   Riesz partial gradient formulas `N_u(u, v) = A⁻¹ f₁(u, v)` and `N_v(u, v) = A⁻¹ f₂(u, v)`, and
   proves the equivalence between critical points of `E`, partial critical points of `(E₁, E₂)`,
   and weak solutions `IsWeakEllipticSystemSolution` of the coupled Dirichlet PDE system
   `A u = F_u(u, v)`, `-A v = F_v(u, v)` in `H⁻¹(Ω)`.
2. **Existence of critical points, weak PDE solutions, and Nash saddle-point equilibria**: proves
   both `exists_criticalPoint_and_nash_energyH10` (under the repaired growth, monotonicity, and
   `θ⁻¹ • M_bar` matrix convergence hypotheses, deriving linear gradient growth automatically from
   `(H1)` and `(H2)`) and `exists_criticalPoint_and_nash_energyH10_printedH1` (under the printed
   variable ordering in `(H1)` for arbitrary `τ₁, τ₂ ≥ 0`).

Unit-ball counterexamples and concrete non-vacuity witnesses on `B(0, 1) ⊆ ℝ³` are formalized in
`Papers.arxiv_2311_15552.EllipticCounterexamples`.

## Main declarations

* Functionals, `C¹` regularity, Riesz partial gradients, and weak solutions:
  `ellipticNemytskiiFunctional`, `ellipticNemytskiiFunctional_def`,
  `ellipticNemytskiiFunctional_apply`, `ellipticEnergyFunctional`, `ellipticEnergyFunctional_def`,
  `ellipticEnergyFunctional_apply`, `ellipticPartialEnergy1`, `ellipticPartialEnergy1_def`,
  `ellipticPartialEnergy1_apply`, `ellipticPartialEnergy2`, `ellipticPartialEnergy2_def`,
  `ellipticPartialEnergy2_apply`, `hasFDerivAt_ellipticNemytskiiFunctional`,
  `contDiff_one_ellipticNemytskiiFunctional`, `partialGradU_ellipticNemytskiiFunctional_eq`,
  `partialGradV_ellipticNemytskiiFunctional_eq`, `IsWeakEllipticSystemSolution`,
  `isWeakEllipticSystemSolution_def`, `isWeakEllipticSystemSolution_iff`,
  `isPartialCriticalPoint_elliptic_iff_isWeakEllipticSystemSolution`,
  `fderiv_ellipticEnergyFunctional_eq_zero_iff_isWeakEllipticSystemSolution`.
* Main existence and Nash saddle-point theorems:
  `exists_criticalPoint_and_nash_energyH10`,
  `exists_criticalPoint_and_nash_energyH10_printedH1`.

## Source correspondence

Read against `elsarticle-template-harv.tex` (`arXiv:2311.15552v1`,
Subsection 3.1, lines 616--734):

* Coupled Dirichlet system (, lines 620--655):
  `ellipticNemytskiiFunctional`, `ellipticEnergyFunctional`, `ellipticPartialEnergy1`,
  `ellipticPartialEnergy2`, `hasFDerivAt_ellipticNemytskiiFunctional`,
  `contDiff_one_ellipticNemytskiiFunctional`, `partialGradU_ellipticNemytskiiFunctional_eq`,
  `partialGradV_ellipticNemytskiiFunctional_eq`, `IsWeakEllipticSystemSolution`,
  `isPartialCriticalPoint_elliptic_iff_isWeakEllipticSystemSolution`,
  `fderiv_ellipticEnergyFunctional_eq_zero_iff_isWeakEllipticSystemSolution`.
* Conditions `(H1)`--`(H3)` and main elliptic existence theorem (lines 656--733):
  `exists_criticalPoint_and_nash_energyH10`,
  `exists_criticalPoint_and_nash_energyH10_printedH1`.

## Formalization Notes

* Subsection 3.1, Condition `(H2)`, second inequality (line 667 of `arXiv:2311.15552v1`, echoed on
  lines 720--721): the second monotonicity inequality pairs `f₂(x, y) - f₂(x', y')` with `x - x'`
  instead of `y - y'`, whereas the abstract condition `(h2)` requires pairing `N_v(u, v) -
  N_v(u', v')` with `v - v'`. The repaired hypothesis pairs `f₂(x, y) - f₂(x', y')` with `y - y'`
  in `exists_criticalPoint_and_nash_energyH10`.
* Subsection 3.1, Condition `(H3)` and `(H1)` scaling (lines 657--659, 674--680, 701, 706, 717,
  723--725 of `arXiv:2311.15552v1`): propagating the inverted Poincaré constant `√θ` from line 234
  causes `(H3)` to assume convergence to zero of `θ • M_bar` rather than `θ⁻¹ • M_bar` (and `(H1)`
  to write `τ_i ≤ 1 / (4 θ)` with reversed `x, y` roles relative to lines 700 and 705). The
  repaired theorem `exists_criticalPoint_and_nash_energyH10` uses `θ⁻¹ • M_bar` and `τ_i ≤ θ / 4`,
  while `exists_criticalPoint_and_nash_energyH10_printedH1` handles the printed `(H1)` variable
  ordering.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_15552

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

section EllipticSystem

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Functionals, `C¹` Regularity, Riesz Partial Gradients, and Weak Solutions -/

section FunctionalsAndWeakSolutions

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
variable {θ : ℝ} {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}

private lemma isFiniteMeasure_restrict_of_isBounded
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩

/-- Elliptic Nemytskii integral functional `N(u, v) = ∫_{x ∈ Ω} F(u(x), v(x)) dx` on
`EnergyH10 hA hsym × EnergyH10 hA hsym`. -/
def ellipticNemytskiiFunctional (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    (F : ℝ × ℝ → ℝ) : EnergyH10 hA hsym × EnergyH10 hA hsym → ℝ :=
  nemytskiiFunctional (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) F ∘
    Prod.map (energyH10ValueCLM hA hsym) (energyH10ValueCLM hA hsym)

/-- Definitional unfolding of `ellipticNemytskiiFunctional`. -/
theorem ellipticNemytskiiFunctional_def (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    (F : ℝ × ℝ → ℝ) :
    ellipticNemytskiiFunctional hA hsym F =
      nemytskiiFunctional (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) F ∘
        Prod.map (energyH10ValueCLM hA hsym) (energyH10ValueCLM hA hsym) := by
  rfl

/-- Evaluation of `ellipticNemytskiiFunctional` as a set integral over `Ω`. -/
@[simp, grind =]
theorem ellipticNemytskiiFunctional_apply (hA : IsStronglyMonotoneWith θ A)
    (hsym : IsSymmetricOp A) (F : ℝ × ℝ → ℝ) (u v : EnergyH10 hA hsym) :
    ellipticNemytskiiFunctional hA hsym F (u, v) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        F (W1p.value (u.val : W1p volume Ω 2) x, W1p.value (v.val : W1p volume Ω 2) x) := by
  simp [ellipticNemytskiiFunctional_def]

/-- Indefinite elliptic energy functional
`E(u, v) = (1 / 2) |u|_A² - (1 / 2) |v|_A² - ∫_Ω F(u, v)` on
`EnergyH10 hA hsym × EnergyH10 hA hsym`. -/
def ellipticEnergyFunctional (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    (F : ℝ × ℝ → ℝ) : EnergyH10 hA hsym × EnergyH10 hA hsym → ℝ :=
  energyFunctional (ellipticNemytskiiFunctional hA hsym F)

/-- Definitional unfolding of `ellipticEnergyFunctional`. -/
theorem ellipticEnergyFunctional_def (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    (F : ℝ × ℝ → ℝ) :
    ellipticEnergyFunctional hA hsym F =
      energyFunctional (ellipticNemytskiiFunctional hA hsym F) := by
  rfl

/-- Evaluation of `ellipticEnergyFunctional` in terms of `operatorNorm A` and `∫_Ω F(u, v)`. -/
@[simp, grind =]
theorem ellipticEnergyFunctional_apply (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    (F : ℝ × ℝ → ℝ) (u v : EnergyH10 hA hsym) :
    ellipticEnergyFunctional hA hsym F (u, v) =
      (1 / 2 : ℝ) * operatorNorm A u.val ^ 2 - (1 / 2 : ℝ) * operatorNorm A v.val ^ 2 -
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          F (W1p.value (u.val : W1p volume Ω 2) x, W1p.value (v.val : W1p volume Ω 2) x) := by
  rw [ellipticEnergyFunctional_def, energyFunctional_apply, energyH10_norm, energyH10_norm,
    ellipticNemytskiiFunctional_apply]

/-- First partial elliptic energy functional `E₁(u, v) = (1 / 2) |u|_A² - ∫_Ω F(u, v)` on
`EnergyH10 hA hsym`. -/
def ellipticPartialEnergy1 (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    (F : ℝ × ℝ → ℝ) : EnergyH10 hA hsym → EnergyH10 hA hsym → ℝ :=
  partialEnergy1 (ellipticNemytskiiFunctional hA hsym F)

/-- Definitional unfolding of `ellipticPartialEnergy1`. -/
theorem ellipticPartialEnergy1_def (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    (F : ℝ × ℝ → ℝ) :
    ellipticPartialEnergy1 hA hsym F =
      partialEnergy1 (ellipticNemytskiiFunctional hA hsym F) := by
  rfl

/-- Evaluation of `ellipticPartialEnergy1` in terms of `operatorNorm A` and `∫_Ω F(u, v)`. -/
@[simp, grind =]
theorem ellipticPartialEnergy1_apply (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    (F : ℝ × ℝ → ℝ) (u v : EnergyH10 hA hsym) :
    ellipticPartialEnergy1 hA hsym F u v =
      (1 / 2 : ℝ) * operatorNorm A u.val ^ 2 -
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          F (W1p.value (u.val : W1p volume Ω 2) x, W1p.value (v.val : W1p volume Ω 2) x) := by
  rw [ellipticPartialEnergy1_def, partialEnergy1_apply, energyH10_norm,
    ellipticNemytskiiFunctional_apply]

/-- Second partial elliptic energy functional `E₂(u, v) = -(1 / 2) |v|_A² - ∫_Ω F(u, v)` on
`EnergyH10 hA hsym`. -/
def ellipticPartialEnergy2 (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    (F : ℝ × ℝ → ℝ) : EnergyH10 hA hsym → EnergyH10 hA hsym → ℝ :=
  partialEnergy2 (ellipticNemytskiiFunctional hA hsym F)

/-- Definitional unfolding of `ellipticPartialEnergy2`. -/
theorem ellipticPartialEnergy2_def (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    (F : ℝ × ℝ → ℝ) :
    ellipticPartialEnergy2 hA hsym F =
      partialEnergy2 (ellipticNemytskiiFunctional hA hsym F) := by
  rfl

/-- Evaluation of `ellipticPartialEnergy2` in terms of `operatorNorm A` and `∫_Ω F(u, v)`. -/
@[simp, grind =]
theorem ellipticPartialEnergy2_apply (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    (F : ℝ × ℝ → ℝ) (u v : EnergyH10 hA hsym) :
    ellipticPartialEnergy2 hA hsym F u v =
      -(1 / 2 : ℝ) * operatorNorm A v.val ^ 2 -
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          F (W1p.value (u.val : W1p volume Ω 2) x, W1p.value (v.val : W1p volume Ω 2) x) := by
  rw [ellipticPartialEnergy2_def, partialEnergy2_apply, energyH10_norm,
    ellipticNemytskiiFunctional_apply]

/-- Fréchet differentiability of `ellipticNemytskiiFunctional` on a bounded open set `Ω` when
`F : ℝ × ℝ → ℝ` is `C¹` with linearly bounded partial gradients. -/
theorem hasFDerivAt_ellipticNemytskiiFunctional
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : ℝ,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (p : EnergyH10 hA hsym × EnergyH10 hA hsym) :
    HasFDerivAt (ellipticNemytskiiFunctional hA hsym F)
      ((nemytskiiFDerivCLM (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) F
          (energyH10ValueCLM hA hsym p.1, energyH10ValueCLM hA hsym p.2)).comp
        ((energyH10ValueCLM hA hsym).prodMap (energyH10ValueCLM hA hsym))) p := by
  have _ := isFiniteMeasure_restrict_of_isBounded hb
  let valProd := (energyH10ValueCLM hA hsym).prodMap (energyH10ValueCLM hA hsym)
  exact (hasFDerivAt_nemytskiiFunctional hF hlin (valProd p)).comp p valProd.hasFDerivAt

/-- `C¹` Fréchet regularity of `ellipticNemytskiiFunctional` on a bounded open set `Ω` when
`F : ℝ × ℝ → ℝ` is `C¹` with linearly bounded partial gradients. -/
theorem contDiff_one_ellipticNemytskiiFunctional
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : ℝ,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖)) :
    ContDiff ℝ 1 (ellipticNemytskiiFunctional hA hsym F) := by
  have _ := isFiniteMeasure_restrict_of_isBounded hb
  let valProd := (energyH10ValueCLM hA hsym).prodMap (energyH10ValueCLM hA hsym)
  exact (contDiff_one_nemytskiiFunctional hF hlin).comp valProd.contDiff

/-- First Riesz partial gradient identity `N_u(u, v) = A⁻¹ f₁(u, v)` in `EnergyH10 hA hsym`. -/
theorem partialGradU_ellipticNemytskiiFunctional_eq
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : ℝ,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (u v : EnergyH10 hA hsym) :
    partialGradU (ellipticNemytskiiFunctional hA hsym F) u v =
      energyH10L2Lift hA hsym
        (nemytskiiGrad₁ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) F
          (energyH10ValueCLM hA hsym u) (energyH10ValueCLM hA hsym v)) := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_partialGradU,
    (hasFDerivAt_ellipticNemytskiiFunctional hb hA hsym hF hlin (u, v)).fderiv,
    ContinuousLinearMap.comp_apply]
  change nemytskiiFDerivCLM (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) F
      (energyH10ValueCLM hA hsym u, energyH10ValueCLM hA hsym v)
      (energyH10ValueCLM hA hsym w, energyH10ValueCLM hA hsym 0) = _
  rw [map_zero, nemytskiiFDerivCLM_apply, inner_zero_right, add_zero, inner_energyH10L2Lift_left]

/-- Second Riesz partial gradient identity `N_v(u, v) = A⁻¹ f₂(u, v)` in `EnergyH10 hA hsym`. -/
theorem partialGradV_ellipticNemytskiiFunctional_eq
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : ℝ,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (u v : EnergyH10 hA hsym) :
    partialGradV (ellipticNemytskiiFunctional hA hsym F) u v =
      energyH10L2Lift hA hsym
        (nemytskiiGrad₂ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) F
          (energyH10ValueCLM hA hsym u) (energyH10ValueCLM hA hsym v)) := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_partialGradV,
    (hasFDerivAt_ellipticNemytskiiFunctional hb hA hsym hF hlin (u, v)).fderiv,
    ContinuousLinearMap.comp_apply]
  change nemytskiiFDerivCLM (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) F
      (energyH10ValueCLM hA hsym u, energyH10ValueCLM hA hsym v)
      (energyH10ValueCLM hA hsym 0, energyH10ValueCLM hA hsym w) = _
  rw [map_zero, nemytskiiFDerivCLM_apply, inner_zero_right, zero_add, inner_energyH10L2Lift_left]

/-- Weak solution predicate for the coupled Dirichlet elliptic system
`A u = F_u(u, v)` and `-A v = F_v(u, v)` in `H⁻¹(Ω)` with `u, v ∈ H¹₀(Ω)`. -/
def IsWeakEllipticSystemSolution (hA : IsStronglyMonotoneWith θ A) (F : ℝ × ℝ → ℝ)
    (u v : W1p0 volume Ω 2) : Prop :=
  operatorEquiv hA u = l2ToStrongDual Ω
      (nemytskiiGrad₁ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) F
        (W1p.value (u : W1p volume Ω 2)) (W1p.value (v : W1p volume Ω 2))) ∧
    -operatorEquiv hA v = l2ToStrongDual Ω
      (nemytskiiGrad₂ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) F
        (W1p.value (u : W1p volume Ω 2)) (W1p.value (v : W1p volume Ω 2)))

/-- Definitional unfolding of `IsWeakEllipticSystemSolution`. -/
theorem isWeakEllipticSystemSolution_def (hA : IsStronglyMonotoneWith θ A) (F : ℝ × ℝ → ℝ)
    (u v : W1p0 volume Ω 2) :
    IsWeakEllipticSystemSolution hA F u v =
      (operatorEquiv hA u = l2ToStrongDual Ω
          (nemytskiiGrad₁ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) F
            (W1p.value (u : W1p volume Ω 2)) (W1p.value (v : W1p volume Ω 2))) ∧
        -operatorEquiv hA v = l2ToStrongDual Ω
          (nemytskiiGrad₂ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) F
            (W1p.value (u : W1p volume Ω 2)) (W1p.value (v : W1p volume Ω 2)))) := by
  rfl

private lemma operatorEquiv_eq_iff (hA : IsStronglyMonotoneWith θ A) (u : W1p0 volume Ω 2)
    (f : StrongDual ℝ (W1p0 volume Ω 2)) :
    operatorEquiv hA u = f ↔ A u = f :=
  Iff.of_eq (congrArg (· = f) (operatorEquiv_apply hA u))

private lemma neg_operatorEquiv_eq_iff (hA : IsStronglyMonotoneWith θ A) (v : W1p0 volume Ω 2)
    (f : StrongDual ℝ (W1p0 volume Ω 2)) :
    -operatorEquiv hA v = f ↔ -A v = f :=
  Iff.of_eq (congrArg (fun g ↦ -g = f) (operatorEquiv_apply hA v))

/-- Simp characterization of `IsWeakEllipticSystemSolution` in terms of `A u` and `-A v`. -/
@[simp, grind =]
theorem isWeakEllipticSystemSolution_iff {hA : IsStronglyMonotoneWith θ A} {F : ℝ × ℝ → ℝ}
    {u v : W1p0 volume Ω 2} :
    IsWeakEllipticSystemSolution hA F u v ↔
      A u = l2ToStrongDual Ω
          (nemytskiiGrad₁ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) F
            (W1p.value (u : W1p volume Ω 2)) (W1p.value (v : W1p volume Ω 2))) ∧
        -A v = l2ToStrongDual Ω
          (nemytskiiGrad₂ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) F
            (W1p.value (u : W1p volume Ω 2)) (W1p.value (v : W1p volume Ω 2))) := by
  exact and_congr (operatorEquiv_eq_iff hA u _) (neg_operatorEquiv_eq_iff hA v _)

private lemma eq_energyH10L2Lift_iff (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    (u : EnergyH10 hA hsym)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    u = energyH10L2Lift hA hsym g ↔ operatorEquiv hA u.val = l2ToStrongDual Ω g :=
  ⟨fun hu ↦
    (congrArg (operatorEquiv hA)
      ((congrArg EnergyH10.val hu).trans (val_energyH10L2Lift hA hsym g))).trans
      ((operatorEquiv hA).apply_symm_apply (l2ToStrongDual Ω g)),
   fun hu ↦ EnergyH10.ext
    (((operatorEquiv hA).symm_apply_apply u.val).symm.trans
      ((congrArg (operatorEquiv hA).symm hu).trans (val_energyH10L2Lift hA hsym g).symm))⟩

private lemma neg_eq_energyH10L2Lift_iff (hA : IsStronglyMonotoneWith θ A)
    (hsym : IsSymmetricOp A) (v : EnergyH10 hA hsym)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    -v = energyH10L2Lift hA hsym g ↔ -operatorEquiv hA v.val = l2ToStrongDual Ω g :=
  ⟨fun hv ↦
    ((map_neg (operatorEquiv hA) v.val).symm.trans
      (congrArg (operatorEquiv hA)
        ((congrArg EnergyH10.val hv).trans (val_energyH10L2Lift hA hsym g)))).trans
      ((operatorEquiv hA).apply_symm_apply (l2ToStrongDual Ω g)),
   fun hv ↦ EnergyH10.ext
    (((operatorEquiv hA).symm_apply_apply (-v.val)).symm.trans
      ((congrArg (operatorEquiv hA).symm ((map_neg (operatorEquiv hA) v.val).trans hv)).trans
        (val_energyH10L2Lift hA hsym g).symm))⟩

/-- Equivalence between partial critical points of `(E₁, E₂)` on `EnergyH10 hA hsym` and weak
solutions of the coupled Dirichlet elliptic system `A u = F_u(u, v)`, `-A v = F_v(u, v)`. -/
theorem isPartialCriticalPoint_elliptic_iff_isWeakEllipticSystemSolution
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : ℝ,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (u v : EnergyH10 hA hsym) :
    IsPartialCriticalPoint (ellipticNemytskiiFunctional hA hsym F) u v ↔
      IsWeakEllipticSystemSolution hA F u.val v.val := by
  refine isPartialCriticalPoint_iff_eq_partialGrad.trans ?_
  have h1 := partialGradU_ellipticNemytskiiFunctional_eq hb hA hsym hF hlin u v
  have h2 := partialGradV_ellipticNemytskiiFunctional_eq hb hA hsym hF hlin u v
  rw [energyH10ValueCLM_apply hA hsym u, energyH10ValueCLM_apply hA hsym v] at h1 h2
  exact and_congr
    ((Iff.of_eq (congrArg (u = ·) h1)).trans (eq_energyH10L2Lift_iff hA hsym u _))
    ((Iff.of_eq (congrArg (-v = ·) h2)).trans (neg_eq_energyH10L2Lift_iff hA hsym v _))

/-- Equivalence between critical points of `ellipticEnergyFunctional` on `EnergyH10 hA hsym` and
weak solutions of the coupled Dirichlet elliptic system `A u = F_u(u, v)`, `-A v = F_v(u, v)`. -/
theorem fderiv_ellipticEnergyFunctional_eq_zero_iff_isWeakEllipticSystemSolution
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : ℝ,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (u v : EnergyH10 hA hsym) :
    fderiv ℝ (ellipticEnergyFunctional hA hsym F) (u, v) = 0 ↔
      IsWeakEllipticSystemSolution hA F u.val v.val := by
  have hdiff :=
    (hasFDerivAt_ellipticNemytskiiFunctional hb hA hsym hF hlin (u, v)).differentiableAt
  rw [ellipticEnergyFunctional_def,
    fderiv_energyFunctional_eq_zero_iff_isPartialCriticalPoint hdiff,
    isPartialCriticalPoint_elliptic_iff_isWeakEllipticSystemSolution hb hA hsym hF hlin u v]

end FunctionalsAndWeakSolutions

/-! ### 2. Main Repaired Existence and Nash Saddle-Point Theorems -/

section MainExistence

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
variable {θ : ℝ} {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}

private lemma potentialGrad_linear_growth_of_quad_and_h2 {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {K : ℝ} (hK : 0 ≤ K)
    (hquad : ∀ x y : ℝ, |F (x, y)| ≤ K * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2))
    {M_bar : Matrix (Fin 2) (Fin 2) ℝ} (hM_nn : M_bar.IsEntrywiseNonneg)
    (hH2 : ∀ x y x' y' : ℝ,
      (deriv (fun s ↦ F (s, y)) x - deriv (fun s ↦ F (s, y')) x') * (x - x') ≤
          M_bar 0 0 * (x - x') ^ 2 + M_bar 0 1 * |x - x'| * |y - y'| ∧
        (deriv (fun s ↦ F (x, s)) y - deriv (fun s ↦ F (x', s)) y') * (y - y') ≥
          -(M_bar 1 1 * (y - y') ^ 2 + M_bar 1 0 * |x - x'| * |y - y'|)) :
    ∃ L ≥ 0, ∀ x y : ℝ,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) := by
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hm₁ : ∀ x x' y : ℝ,
      ⟪potentialGrad₁ F x y - potentialGrad₁ F x' y, x - x'⟫_ℝ ≤ M_bar 0 0 * ‖x - x'‖ ^ 2 := by
    intro x x' y
    have h := (hH2 x y x' y).1
    rw [sub_self, abs_zero, mul_zero] at h
    rw [potentialGrad₁_real_eq_deriv hdiff, potentialGrad₁_real_eq_deriv hdiff,
      real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      Real.norm_eq_abs, sq_abs]; linarith
  have hm₂ : ∀ x y y' : ℝ,
      -(M_bar 1 1 * ‖y - y'‖ ^ 2) ≤ ⟪potentialGrad₂ F x y - potentialGrad₂ F x y', y - y'⟫_ℝ := by
    intro x y y'
    have h := (hH2 x y x y').2
    rw [sub_self, abs_zero, mul_zero, zero_mul] at h
    rw [potentialGrad₂_real_eq_deriv hdiff, potentialGrad₂_real_eq_deriv hdiff,
      real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      Real.norm_eq_abs, sq_abs]; linarith
  obtain ⟨L, hL_pos, hL⟩ := exists_linear_bound_potentialGrad_of_quad_and_monotone hF hK
    (hM_nn 0 0) (hM_nn 1 1) hquad hm₁ hm₂
  exact ⟨L, hL_pos.le, hL⟩

private lemma elliptic_h2_transfer
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : ℝ,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    {M_bar : Matrix (Fin 2) (Fin 2) ℝ} (hM_nn : M_bar.IsEntrywiseNonneg)
    (hH2 : ∀ x y x' y' : ℝ,
      (deriv (fun s ↦ F (s, y)) x - deriv (fun s ↦ F (s, y')) x') * (x - x') ≤
          M_bar 0 0 * (x - x') ^ 2 + M_bar 0 1 * |x - x'| * |y - y'| ∧
        (deriv (fun s ↦ F (x, s)) y - deriv (fun s ↦ F (x', s)) y') * (y - y') ≥
          -(M_bar 1 1 * (y - y') ^ 2 + M_bar 1 0 * |x - x'| * |y - y'|))
    (u v u' v' : EnergyH10 hA hsym) :
    ⟪partialGradU (ellipticNemytskiiFunctional hA hsym F) u v -
        partialGradU (ellipticNemytskiiFunctional hA hsym F) u' v', u - u'⟫_ℝ ≤
        (θ⁻¹ • M_bar) 0 0 * ‖u - u'‖ ^ 2 + (θ⁻¹ • M_bar) 0 1 * ‖u - u'‖ * ‖v - v'‖ ∧
      ⟪partialGradV (ellipticNemytskiiFunctional hA hsym F) u v -
        partialGradV (ellipticNemytskiiFunctional hA hsym F) u' v', v - v'⟫_ℝ ≥
        -((θ⁻¹ • M_bar) 1 1 * ‖v - v'‖ ^ 2 + (θ⁻¹ • M_bar) 1 0 * ‖u - u'‖ * ‖v - v'‖) := by
  have _ := isFiniteMeasure_restrict_of_isBounded hb
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hm₁ : ∀ x y x' y' : ℝ,
      ⟪potentialGrad₁ F x y - potentialGrad₁ F x' y', x - x'⟫_ℝ ≤
        M_bar 0 0 * ‖x - x'‖ ^ 2 + M_bar 0 1 * ‖x - x'‖ * ‖y - y'‖ := fun x y x' y' ↦ by
    have h := (hH2 x y x' y').1
    rw [potentialGrad₁_real_eq_deriv hdiff, potentialGrad₁_real_eq_deriv hdiff,
      real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]; linarith
  have hm₂ : ∀ x y x' y' : ℝ,
      -(M_bar 1 1 * ‖y - y'‖ ^ 2 + M_bar 1 0 * ‖x - x'‖ * ‖y - y'‖) ≤
        ⟪potentialGrad₂ F x y - potentialGrad₂ F x' y', y - y'⟫_ℝ := fun x y x' y' ↦ by
    have h := (hH2 x y x' y').2
    rw [potentialGrad₂_real_eq_deriv hdiff, potentialGrad₂_real_eq_deriv hdiff,
      real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]; linarith
  let val := energyH10ValueCLM hA hsym
  have hdu_sq : ‖val u - val u'‖ ^ 2 ≤ θ⁻¹ * ‖u - u'‖ ^ 2 := by
    rw [← map_sub]; exact norm_energyH10ValueCLM_sq_le hA hsym (u - u')
  have hdv_sq : ‖val v - val v'‖ ^ 2 ≤ θ⁻¹ * ‖v - v'‖ ^ 2 := by
    rw [← map_sub]; exact norm_energyH10ValueCLM_sq_le hA hsym (v - v')
  have hdu_le : ‖val u - val u'‖ ≤ (1 / Real.sqrt θ) * ‖u - u'‖ := by
    rw [← map_sub]; exact norm_energyH10ValueCLM_le hA hsym (u - u')
  have hdv_le : ‖val v - val v'‖ ≤ (1 / Real.sqrt θ) * ‖v - v'‖ := by
    rw [← map_sub]; exact norm_energyH10ValueCLM_le hA hsym (v - v')
  have hprod_le : ‖val u - val u'‖ * ‖val v - val v'‖ ≤ θ⁻¹ * (‖u - u'‖ * ‖v - v'‖) := by
    have hsq_pos : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hA.pos
    calc ‖val u - val u'‖ * ‖val v - val v'‖
        ≤ ((1 / Real.sqrt θ) * ‖u - u'‖) * ((1 / Real.sqrt θ) * ‖v - v'‖) :=
          mul_le_mul hdu_le hdv_le (norm_nonneg _) (by positivity)
      _ = (1 / Real.sqrt θ ^ 2) * (‖u - u'‖ * ‖v - v'‖) := by ring
      _ = θ⁻¹ * (‖u - u'‖ * ‖v - v'‖) := by rw [Real.sq_sqrt hA.pos.le, one_div]
  constructor
  · rw [partialGradU_ellipticNemytskiiFunctional_eq hb hA hsym hF hlin u v,
      partialGradU_ellipticNemytskiiFunctional_eq hb hA hsym hF hlin u' v',
      ← map_sub, inner_energyH10L2Lift_left, map_sub]
    have hl2 := inner_nemytskiiGrad₁_sub_le hF hlin (hM_nn 0 1) hm₁ (val u) (val v)
      (val u') (val v')
    have h1 := mul_le_mul_of_nonneg_left hdu_sq (hM_nn 0 0)
    have h2 := mul_le_mul_of_nonneg_left hprod_le (hM_nn 0 1)
    simp only [Matrix.smul_apply, smul_eq_mul]; linarith
  · rw [partialGradV_ellipticNemytskiiFunctional_eq hb hA hsym hF hlin u v,
      partialGradV_ellipticNemytskiiFunctional_eq hb hA hsym hF hlin u' v',
      ← map_sub, inner_energyH10L2Lift_left, map_sub]
    have hl2 := inner_nemytskiiGrad₂_sub_ge hF hlin (hM_nn 1 0) hm₂ (val u) (val v)
      (val u') (val v')
    have h1 := mul_le_mul_of_nonneg_left hdv_sq (hM_nn 1 1)
    have h2 := mul_le_mul_of_nonneg_left hprod_le (hM_nn 1 0)
    simp only [Matrix.smul_apply, smul_eq_mul]; linarith

private lemma ellipticNemytskii_quad_bounds
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    {F : ℝ × ℝ → ℝ} (hF : Continuous F) {K : ℝ}
    (hquad : ∀ x y : ℝ, |F (x, y)| ≤ K * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2))
    {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (hlo : ∀ x y : ℝ, -(a₁ * x ^ 2 + b₁ * y ^ 2 + c₁) ≤ F (x, y))
    (hhi : ∀ x y : ℝ, F (x, y) ≤ a₂ * x ^ 2 + b₂ * y ^ 2 + c₂)
    (u v : EnergyH10 hA hsym) :
    -(a₁ * ‖energyH10ValueCLM hA hsym u‖ ^ 2 + b₁ * ‖energyH10ValueCLM hA hsym v‖ ^ 2 +
        c₁ * (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).real Set.univ) ≤
        ellipticNemytskiiFunctional hA hsym F (u, v) ∧
      ellipticNemytskiiFunctional hA hsym F (u, v) ≤
        a₂ * ‖energyH10ValueCLM hA hsym u‖ ^ 2 + b₂ * ‖energyH10ValueCLM hA hsym v‖ ^ 2 +
          c₂ * (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).real Set.univ := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have _ : IsFiniteMeasure μ := isFiniteMeasure_restrict_of_isBounded hb
  let uL2 := energyH10ValueCLM hA hsym u
  let vL2 := energyH10ValueCLM hA hsym v
  have hint_F : Integrable (fun x ↦ F (uL2 x, vL2 x)) μ :=
    integrable_comp_lp2_of_quad hF hquad uL2 vL2
  have hu2 : Integrable (fun x ↦ ‖uL2 x‖ ^ 2) μ := (Lp.memLp uL2).norm.integrable_sq
  have hv2 : Integrable (fun x ↦ ‖vL2 x‖ ^ 2) μ := (Lp.memLp vL2).norm.integrable_sq
  rw [ellipticNemytskiiFunctional_def, Function.comp_apply, Prod.map_apply,
    nemytskiiFunctional_apply]
  constructor
  · have hlhs := (((hu2.const_mul a₁).add (hv2.const_mul b₁)).add (integrable_const c₁)).neg
    have hm := integral_mono_ae hlhs hint_F (.of_forall fun x ↦ by
      simp only [Pi.neg_apply, Pi.add_apply]
      simpa only [Real.norm_eq_abs, sq_abs] using hlo (uL2 x) (vL2 x))
    simp only [Pi.neg_apply, Pi.add_apply] at hm
    have hu2v2 : Integrable (fun x ↦ a₁ * ‖uL2 x‖ ^ 2 + b₁ * ‖vL2 x‖ ^ 2) μ :=
      (funext fun x ↦ Pi.add_apply (fun y ↦ a₁ * ‖uL2 y‖ ^ 2) (fun y ↦ b₁ * ‖vL2 y‖ ^ 2) x) ▸
        (hu2.const_mul a₁).add (hv2.const_mul b₁)
    rw [integral_neg, integral_add hu2v2 (integrable_const c₁),
      integral_add (hu2.const_mul a₁) (hv2.const_mul b₁),
      integral_const_mul, integral_const_mul, Lp.integral_norm_sq_eq_norm_sq,
      Lp.integral_norm_sq_eq_norm_sq, integral_const, smul_eq_mul, mul_comm (μ.real Set.univ) c₁]
      at hm
    exact hm
  · have hrhs := ((hu2.const_mul a₂).add (hv2.const_mul b₂)).add (integrable_const c₂)
    have hm := integral_mono_ae hint_F hrhs (.of_forall fun x ↦ by
      simp only [Pi.add_apply]
      simpa only [Real.norm_eq_abs, sq_abs] using hhi (uL2 x) (vL2 x))
    simp only [Pi.add_apply] at hm
    have hu2v2 : Integrable (fun x ↦ a₂ * ‖uL2 x‖ ^ 2 + b₂ * ‖vL2 x‖ ^ 2) μ :=
      (funext fun x ↦ Pi.add_apply (fun y ↦ a₂ * ‖uL2 y‖ ^ 2) (fun y ↦ b₂ * ‖vL2 y‖ ^ 2) x) ▸
        (hu2.const_mul a₂).add (hv2.const_mul b₂)
    rw [integral_add hu2v2 (integrable_const c₂),
      integral_add (hu2.const_mul a₂) (hv2.const_mul b₂), integral_const_mul, integral_const_mul,
      Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq, integral_const,
      smul_eq_mul, mul_comm (μ.real Set.univ) c₂] at hm
    exact hm

private lemma exists_criticalPoint_and_nash_of_quad_coerc
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) {K : ℝ} (hK : 0 ≤ K)
    (hquad : ∀ x y : ℝ, |F (x, y)| ≤ K * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2))
    (hcoerc : ∃ α_over < (1 / 2 : ℝ), ∃ α_under < (1 / 2 : ℝ),
      (∀ v : EnergyH10 hA hsym, ∃ C_v : ℝ, ∀ u : EnergyH10 hA hsym,
        ellipticNemytskiiFunctional hA hsym F (u, v) ≤ α_over * ‖u‖ ^ 2 + C_v) ∧
      (∀ u : EnergyH10 hA hsym, ∃ C_u : ℝ, ∀ v : EnergyH10 hA hsym,
        -α_under * ‖v‖ ^ 2 - C_u ≤ ellipticNemytskiiFunctional hA hsym F (u, v)))
    {M_bar : Matrix (Fin 2) (Fin 2) ℝ} (hM_nn : M_bar.IsEntrywiseNonneg)
    (hH2 : ∀ x y x' y' : ℝ,
      (deriv (fun s ↦ F (s, y)) x - deriv (fun s ↦ F (s, y')) x') * (x - x') ≤
          M_bar 0 0 * (x - x') ^ 2 + M_bar 0 1 * |x - x'| * |y - y'| ∧
        (deriv (fun s ↦ F (x, s)) y - deriv (fun s ↦ F (x', s)) y') * (y - y') ≥
          -(M_bar 1 1 * (y - y') ^ 2 + M_bar 1 0 * |x - x'| * |y - y'|))
    (hH3 : IsConvergentToZero (θ⁻¹ • M_bar)) :
    ∃ p : EnergyH10 hA hsym × EnergyH10 hA hsym,
      fderiv ℝ (ellipticEnergyFunctional hA hsym F) p = 0 ∧
      IsPartialCriticalPoint (ellipticNemytskiiFunctional hA hsym F) p.1 p.2 ∧
      IsWeakEllipticSystemSolution hA F p.1.val p.2.val ∧
      ellipticPartialEnergy1 hA hsym F p.1 p.2 =
        (⨅ u : EnergyH10 hA hsym, ellipticPartialEnergy1 hA hsym F u p.2) ∧
      ellipticPartialEnergy2 hA hsym F p.1 p.2 =
        (⨆ v : EnergyH10 hA hsym, ellipticPartialEnergy2 hA hsym F p.1 v) := by
  have hlin := potentialGrad_linear_growth_of_quad_and_h2 hF hK hquad hM_nn hH2
  have hM_scaled_nn : (θ⁻¹ • M_bar).IsEntrywiseNonneg := fun i j ↦
    mul_nonneg (inv_nonneg.mpr hA.pos.le) (hM_nn i j)
  obtain ⟨p, hp_part, hp_crit, hp_min, -, hp_max, -⟩ :=
    exists_isPartialCriticalPoint_of_partial_coercive
      (contDiff_one_ellipticNemytskiiFunctional hb hA hsym hF hlin) hcoerc hM_scaled_nn
      (elliptic_h2_transfer hb hA hsym hF hlin hM_nn hH2) hH3
  exact ⟨p, hp_crit, hp_part,
    (isPartialCriticalPoint_elliptic_iff_isWeakEllipticSystemSolution hb hA hsym hF hlin
      p.1 p.2).mp hp_part,
    hp_min, hp_max⟩

/-- **Existence of a critical point, weak PDE solution, and Nash saddle-point equilibrium for the
coupled Dirichlet elliptic system on `EnergyH10`.** Assume `Ω ⊆ ℝ^n` is bounded and open, `A` is
symmetric and `θ`-strongly monotone on `H¹₀(Ω)`, `F : ℝ × ℝ → ℝ` is `C¹` satisfying `-τ₁ y² - C ≤
F(x, y) ≤ τ₂ x² + C` with `0 ≤ τ₁, τ₂ ≤ θ / 4` and `C > 0`, the partial derivatives of `F` satisfy
the matrix monotonicity condition `(H2)` with entrywise nonnegative `M_bar`, and `θ⁻¹ • M_bar` is
convergent to zero. Then there exists `p = (u*, v*)` in `EnergyH10 hA hsym × EnergyH10 hA hsym`
which is a critical point of `E`, a partial critical point of `(E₁, E₂)`, a weak solution of
`A u* = F_u(u*, v*)` and `-A v* = F_v(u*, v*)`, a global minimizer of `u ↦ E₁(u, v*)`, and a global
maximizer of `v ↦ E₂(u*, v)`. -/
theorem exists_criticalPoint_and_nash_energyH10
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {τ₁ τ₂ C : ℝ} (hτ₁_nn : 0 ≤ τ₁) (hτ₂_nn : 0 ≤ τ₂)
    (hτ₁_le : τ₁ ≤ θ / 4) (hτ₂_le : τ₂ ≤ θ / 4) (hC : 0 < C)
    (hH1 : ∀ x y : ℝ, -τ₁ * y ^ 2 - C ≤ F (x, y) ∧ F (x, y) ≤ τ₂ * x ^ 2 + C)
    {M_bar : Matrix (Fin 2) (Fin 2) ℝ} (hM_nn : M_bar.IsEntrywiseNonneg)
    (hH2 : ∀ x y x' y' : ℝ,
      (deriv (fun s ↦ F (s, y)) x - deriv (fun s ↦ F (s, y')) x') * (x - x') ≤
          M_bar 0 0 * (x - x') ^ 2 + M_bar 0 1 * |x - x'| * |y - y'| ∧
        (deriv (fun s ↦ F (x, s)) y - deriv (fun s ↦ F (x', s)) y') * (y - y') ≥
          -(M_bar 1 1 * (y - y') ^ 2 + M_bar 1 0 * |x - x'| * |y - y'|))
    (hH3 : IsConvergentToZero (θ⁻¹ • M_bar)) :
    ∃ p : EnergyH10 hA hsym × EnergyH10 hA hsym,
      fderiv ℝ (ellipticEnergyFunctional hA hsym F) p = 0 ∧
      IsPartialCriticalPoint (ellipticNemytskiiFunctional hA hsym F) p.1 p.2 ∧
      IsWeakEllipticSystemSolution hA F p.1.val p.2.val ∧
      ellipticPartialEnergy1 hA hsym F p.1 p.2 =
        (⨅ u : EnergyH10 hA hsym, ellipticPartialEnergy1 hA hsym F u p.2) ∧
      ellipticPartialEnergy2 hA hsym F p.1 p.2 =
        (⨆ v : EnergyH10 hA hsym, ellipticPartialEnergy2 hA hsym F p.1 v) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hquad : ∀ x y : ℝ, |F (x, y)| ≤ max (max τ₁ τ₂) C * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) :=
    abs_le_quad_of_two_sided_bound hC.le (Or.inl fun x y ↦ by
      simpa only [Real.norm_eq_abs, sq_abs] using hH1 x y)
  have hθ_pos : 0 < θ := hA.pos
  have hα₂ : τ₂ * θ⁻¹ < 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hτ₂_le (inv_nonneg.mpr hθ_pos.le)
    have h2 : (θ / 4) * θ⁻¹ = 1 / 4 := by field_simp [hθ_pos.ne']
    linarith
  have hα₁ : τ₁ * θ⁻¹ < 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hτ₁_le (inv_nonneg.mpr hθ_pos.le)
    have h2 : (θ / 4) * θ⁻¹ = 1 / 4 := by field_simp [hθ_pos.ne']
    linarith
  have hqb (u v : EnergyH10 hA hsym) :=
    ellipticNemytskii_quad_bounds hb hA hsym hF.continuous hquad
      (a₁ := 0) (b₁ := τ₁) (c₁ := C) (a₂ := τ₂) (b₂ := 0) (c₂ := C)
      (fun x y ↦ by linarith [(hH1 x y).1]) (fun x y ↦ by linarith [(hH1 x y).2]) u v
  refine exists_criticalPoint_and_nash_of_quad_coerc hb hA hsym hF
    (hC.le.trans (le_max_right _ C)) hquad
    ⟨τ₂ * θ⁻¹, hα₂, τ₁ * θ⁻¹, hα₁, fun v ↦ ⟨C * μ.real Set.univ, fun u ↦ ?_⟩,
      fun u ↦ ⟨C * μ.real Set.univ, fun v ↦ ?_⟩⟩ hM_nn hH2 hH3
  · linarith [(hqb u v).2,
      mul_le_mul_of_nonneg_left (norm_energyH10ValueCLM_sq_le hA hsym u) hτ₂_nn]
  · linarith [(hqb u v).1,
      mul_le_mul_of_nonneg_left (norm_energyH10ValueCLM_sq_le hA hsym v) hτ₁_nn]

/-- **Existence of a critical point, weak PDE solution, and Nash saddle-point equilibrium under the
printed `(H1)` variable ordering.** When `F : ℝ × ℝ → ℝ` satisfies
`-τ₁ x² - C ≤ F(x, y) ≤ τ₂ y² + C` for any `τ₁, τ₂ ≥ 0` and `C > 0`, `u ↦ ∫_Ω F(u, v)` is bounded
above for each fixed `v` and `v ↦ ∫_Ω F(u, v)` is bounded below for each fixed `u` (corresponding
to `α_over = α_under = 0 < 1/2` with no upper restriction on `τ₁, τ₂`). -/
theorem exists_criticalPoint_and_nash_energyH10_printedH1
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {τ₁ τ₂ C : ℝ} (hτ₁_nn : 0 ≤ τ₁) (hτ₂_nn : 0 ≤ τ₂) (hC : 0 < C)
    (hH1 : ∀ x y : ℝ, -τ₁ * x ^ 2 - C ≤ F (x, y) ∧ F (x, y) ≤ τ₂ * y ^ 2 + C)
    {M_bar : Matrix (Fin 2) (Fin 2) ℝ} (hM_nn : M_bar.IsEntrywiseNonneg)
    (hH2 : ∀ x y x' y' : ℝ,
      (deriv (fun s ↦ F (s, y)) x - deriv (fun s ↦ F (s, y')) x') * (x - x') ≤
          M_bar 0 0 * (x - x') ^ 2 + M_bar 0 1 * |x - x'| * |y - y'| ∧
        (deriv (fun s ↦ F (x, s)) y - deriv (fun s ↦ F (x', s)) y') * (y - y') ≥
          -(M_bar 1 1 * (y - y') ^ 2 + M_bar 1 0 * |x - x'| * |y - y'|))
    (hH3 : IsConvergentToZero (θ⁻¹ • M_bar)) :
    ∃ p : EnergyH10 hA hsym × EnergyH10 hA hsym,
      fderiv ℝ (ellipticEnergyFunctional hA hsym F) p = 0 ∧
      IsPartialCriticalPoint (ellipticNemytskiiFunctional hA hsym F) p.1 p.2 ∧
      IsWeakEllipticSystemSolution hA F p.1.val p.2.val ∧
      ellipticPartialEnergy1 hA hsym F p.1 p.2 =
        (⨅ u : EnergyH10 hA hsym, ellipticPartialEnergy1 hA hsym F u p.2) ∧
      ellipticPartialEnergy2 hA hsym F p.1 p.2 =
        (⨆ v : EnergyH10 hA hsym, ellipticPartialEnergy2 hA hsym F p.1 v) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hquad : ∀ x y : ℝ, |F (x, y)| ≤ max (max τ₁ τ₂) C * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) :=
    abs_le_quad_of_two_sided_bound hC.le (Or.inr fun x y ↦ by
      simpa only [Real.norm_eq_abs, sq_abs] using hH1 x y)
  have hqb (u v : EnergyH10 hA hsym) :=
    ellipticNemytskii_quad_bounds hb hA hsym hF.continuous hquad
      (a₁ := τ₁) (b₁ := 0) (c₁ := C) (a₂ := 0) (b₂ := τ₂) (c₂ := C)
      (fun x y ↦ by linarith [(hH1 x y).1]) (fun x y ↦ by linarith [(hH1 x y).2]) u v
  refine exists_criticalPoint_and_nash_of_quad_coerc hb hA hsym hF
    (hC.le.trans (le_max_right _ C)) hquad
    ⟨0, by norm_num, 0, by norm_num,
      fun v ↦ ⟨τ₂ * (θ⁻¹ * ‖v‖ ^ 2) + C * μ.real Set.univ, fun u ↦ ?_⟩,
      fun u ↦ ⟨τ₁ * (θ⁻¹ * ‖u‖ ^ 2) + C * μ.real Set.univ, fun v ↦ ?_⟩⟩ hM_nn hH2 hH3
  · linarith [(hqb u v).2,
      mul_le_mul_of_nonneg_left (norm_energyH10ValueCLM_sq_le hA hsym v) hτ₂_nn]
  · linarith [(hqb u v).1,
      mul_le_mul_of_nonneg_left (norm_energyH10ValueCLM_sq_le hA hsym u) hτ₁_nn]

end MainExistence

end EllipticSystem

end Papers.arxiv_2311_15552
