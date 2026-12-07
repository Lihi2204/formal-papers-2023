module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. W. Nijhoff, D. J. Zhang, "On the
   Lagrangian multiform structure of the extended lattice Boussinesq system", arXiv:2312.12684
   (v3), https://arxiv.org/abs/2312.12684v3, DOI: https://doi.org/10.46298/ocnmp.12759. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.DifferenceForm.Basic
public import PaperLib.Dynamics.Hamiltonian.DifferenceForm.Multiform
public import Papers.arxiv_2312_12684.Defs
public import Papers.arxiv_2312_12684.Lagrangians

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-!
# Discrete Lagrangian 2-Forms, Elementary 3-Cube Actions, and Fréchet Derivatives

This module formalizes the multidimensional discrete 2-form structure, elementary 3-cube action
expansions, lattice Kadomtsev--Petviashvili (lKP) cube coupling, and Fréchet differentiability of
component and cube Lagrangians from Section 3 (`\label{eq:LBSQmulti}`--`\label{eq:boxL}`) and
Section 4 of Nijhoff and Zhang (`arXiv:2312.12684v3`) under standard Lean axioms.

## Main declarations

- **Skew-symmetry & surface actions (`(3.1)`--`(3.2)`)**: `lagrangianTriv_skew`,
  `lagrangianKdV_skew`, `lagrangianBSQ_skew`, `lagrangianExtBSQ_skew`,
  `extBSQSurfaceAction_add`, `extBSQSurfaceAction_sub`, `extBSQSurfaceAction_single`,
  `extBSQSurfaceAction3D_eq_of_cubeFlip`.
- **Elementary 3-cube action expansions (`(3.3)`, Section 4)**: `cubeActionExtBSQ_eq_linear_comb`,
  `cubeActionHierarchy_eq_sum`, `cubeActionHierarchy_eq_zero_of_closed`,
  `cubeActionHierarchy_three`, `cubeExteriorDeriv_extBSQTwoForm3D`, `cubeActionKdV_eq`,
  `cubeActionBSQCompiled`, `cubeActionBSQ_eq`, `cubeActionBSQ_sub_cubeActionBSQCompiled`.
- **Lattice KP cube relation (`Section 3`)**: `lkpCube_eq_shifted`,
  `lkpCube_eq_zero_of_extBoussinesq3D`.
- **Fréchet differentiability (`Section 3`)**: `hasFDerivAt_lagrangianTriv`,
  `hasFDerivAt_lagrangianKdV`, `hasFDerivAt_lagrangianBSQ`, `extBSQQuadFDeriv`,
  `hasFDerivAt_lagrangianExtBSQ`, `hasFDerivAt_cubeActionExtBSQ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.12684v3`):
- Section 3 (`\label{eq:LBSQmulti}`--`\label{eq:boxL}` and lKP coupling).
- Section 4 (multi-level linear combination of hierarchy Lagrangians on elementary 3-cubes).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_12684

open PaperLib

/-! ### Skew-symmetry, discrete 2-form surface actions, and elementary 3-cube actions -/

section MultiformTwoForm

/-- Antisymmetry of `lagrangianTriv` under exchanging `(p, x₁₀)` with `(q, x₀₁)`. -/
theorem lagrangianTriv_skew (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    lagrangianTriv q p x₀₀ x₀₁ x₁₀ x₁₁ = -lagrangianTriv p q x₀₀ x₁₀ x₀₁ x₁₁ := by
  rw [lagrangianTriv_def, lagrangianTriv_def]
  have hlog : Real.log (q - p + x₁₀ - x₀₁) = Real.log (p - q + x₀₁ - x₁₀) := by
    rw [← Real.log_neg_eq_log]; ring_nf
  rw [hlog]; ring

/-- Antisymmetry of `lagrangianKdV` under exchanging `(p, x₁₀)` with `(q, x₀₁)`. -/
theorem lagrangianKdV_skew (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    lagrangianKdV q p x₀₀ x₀₁ x₁₀ x₁₁ = -lagrangianKdV p q x₀₀ x₁₀ x₀₁ x₁₁ := by
  rw [lagrangianKdV_def, lagrangianKdV_def]
  have hlog : Real.log (q - p + x₁₀ - x₀₁) = Real.log (p - q + x₀₁ - x₁₀) := by
    rw [← Real.log_neg_eq_log]; ring_nf
  rw [hlog]; ring

/-- Antisymmetry of `lagrangianBSQ` under exchanging `(p, x₁₀)` with `(q, x₀₁)`. -/
theorem lagrangianBSQ_skew (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    lagrangianBSQ q p x₀₀ x₀₁ x₁₀ x₁₁ = -lagrangianBSQ p q x₀₀ x₁₀ x₀₁ x₁₁ := by
  rw [lagrangianBSQ_def, lagrangianBSQ_def]
  have hlog : Real.log (q - p + x₁₀ - x₀₁) = Real.log (p - q + x₀₁ - x₁₀) := by
    rw [← Real.log_neg_eq_log]; ring_nf
  rw [hlog]; ring

/-- Antisymmetry of `lagrangianExtBSQ` under exchanging `(p, x₁₀)` with `(q, x₀₁)`. -/
theorem lagrangianExtBSQ_skew (c : BoussinesqCoeffs ℝ) (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    lagrangianExtBSQ c q p x₀₀ x₀₁ x₁₀ x₁₁ = -lagrangianExtBSQ c p q x₀₀ x₁₀ x₀₁ x₁₁ := by
  rw [lagrangianExtBSQ_def, lagrangianExtBSQ_def,
    lagrangianTriv_skew, lagrangianKdV_skew, lagrangianBSQ_skew]
  ring

/-- Additivity of `extBSQSurfaceAction` under addition of finitely supported 2-chains. -/
theorem extBSQSurfaceAction_add (d : ℕ) (c : BoussinesqCoeffs ℝ) (p : Fin d → ℝ)
    (u : (Fin d → ℤ) → ℝ) (σ₁ σ₂ : ((Fin d → ℤ) × Fin d × Fin d) →₀ ℤ) :
    extBSQSurfaceAction d c p u (σ₁ + σ₂) =
      extBSQSurfaceAction d c p u σ₁ + extBSQSurfaceAction d c p u σ₂ := by
  simp only [extBSQSurfaceAction_def]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ k₁ k₂ ↦ ?_)
  push_cast; ring

/-- Subtracting two finitely supported 2-chains in `extBSQSurfaceAction`. -/
theorem extBSQSurfaceAction_sub (d : ℕ) (c : BoussinesqCoeffs ℝ) (p : Fin d → ℝ)
    (u : (Fin d → ℤ) → ℝ) (σ₁ σ₂ : ((Fin d → ℤ) × Fin d × Fin d) →₀ ℤ) :
    extBSQSurfaceAction d c p u (σ₁ - σ₂) =
      extBSQSurfaceAction d c p u σ₁ - extBSQSurfaceAction d c p u σ₂ := by
  simp only [extBSQSurfaceAction_def]
  refine Finsupp.sum_sub_index (fun _ k₁ k₂ ↦ ?_)
  push_cast; ring

/-- Evaluation of `extBSQSurfaceAction` on a single weighted coordinate plaquette. -/
theorem extBSQSurfaceAction_single (d : ℕ) (c : BoussinesqCoeffs ℝ) (p : Fin d → ℝ)
    (u : (Fin d → ℤ) → ℝ) (cell : (Fin d → ℤ) × Fin d × Fin d) (k : ℤ) :
    extBSQSurfaceAction d c p u (Finsupp.single cell k) =
      (k : ℝ) * (extBSQTwoForm d c p u).coeff cell.2.1 cell.2.2 cell.1 := by
  rw [extBSQSurfaceAction_def, Finsupp.sum_single_index (by simp)]

/-- Surface deformation invariance of `extBSQSurfaceAction3D` across a closed elementary 3-cube.
-/
theorem extBSQSurfaceAction3D_eq_of_cubeFlip (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) {S S' : (ℤ × ℤ × ℤ × Fin 3) →₀ ℤ}
    (hflip : S' - S = Dynamics.cubeBoundaryChain3D n m l)
    (hclosed : cubeActionExtBSQ c p q r u n m l = 0) :
    extBSQSurfaceAction3D c p q r u S' = extBSQSurfaceAction3D c p q r u S :=
  Dynamics.surfaceAction3D_eq_of_cubeFlip _ _ _ u n m l hflip hclosed

/-- Linearity of the elementary 3-cube action with respect to `(α₁, α₂, α₃)`. -/
theorem cubeActionExtBSQ_eq_linear_comb (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cubeActionExtBSQ c p q r u n m l =
      c.α₁ * cubeActionTriv p q r u n m l +
        c.α₂ * cubeActionKdV p q r u n m l +
        c.α₃ * cubeActionBSQ p q r u n m l := by
  simp only [cubeActionExtBSQ_def, cubeActionTriv_def, cubeActionKdV_def, cubeActionBSQ_def,
    Dynamics.cubeBoxAction3D_eq_cubeEval3D, Dynamics.cubeEval3D_apply,
    Dynamics.cubeActionFn_apply, lagrangianExtBSQ_def]
  ring

/-- Linearity of the `M`-level hierarchy elementary 3-cube action `cubeActionHierarchy`. -/
theorem cubeActionHierarchy_eq_sum {M : ℕ} (α : Fin M → ℝ)
    (L : Fin M → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cubeActionHierarchy α L p q r u n m l =
      ∑ k : Fin M, α k * Dynamics.cubeBoxAction3D (L k q r) (L k r p) (L k p q) u n m l := by
  simp only [cubeActionHierarchy_def, Dynamics.cubeBoxAction3D_eq_cubeEval3D,
    Dynamics.cubeEval3D_apply, Dynamics.cubeActionFn_apply, lagrangianHierarchy_apply,
    mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- Closure of an `M`-level hierarchy linear combination whenever each component Lagrangian has
vanishing elementary 3-cube action. -/
theorem cubeActionHierarchy_eq_zero_of_closed {M : ℕ} (α : Fin M → ℝ)
    (L : Fin M → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hclosed : ∀ k : Fin M, Dynamics.cubeBoxAction3D (L k q r) (L k r p) (L k p q) u n m l = 0) :
    cubeActionHierarchy α L p q r u n m l = 0 := by
  rw [cubeActionHierarchy_eq_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [hclosed k, mul_zero]

/-- Three-level specialization of `cubeActionHierarchy` matching `cubeActionExtBSQ`. -/
theorem cubeActionHierarchy_three (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cubeActionHierarchy ![c.α₁, c.α₂, c.α₃]
      ![lagrangianTriv, lagrangianKdV, lagrangianBSQ] p q r u n m l =
      cubeActionExtBSQ c p q r u n m l := by
  simp only [cubeActionHierarchy_def, cubeActionExtBSQ_def,
    Dynamics.cubeBoxAction3D_eq_cubeEval3D, Dynamics.cubeEval3D_apply,
    Dynamics.cubeActionFn_apply, lagrangianHierarchy_three]

/-- Identification of `cubeExteriorDeriv (extBSQTwoForm3D c p q r u)` with `cubeActionExtBSQ`.
-/
theorem cubeExteriorDeriv_extBSQTwoForm3D (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    Dynamics.cubeExteriorDeriv (extBSQTwoForm3D c p q r u) 0 1 2 ![n, m, l] =
      cubeActionExtBSQ c p q r u n m l :=
  Dynamics.cubeExteriorDeriv_multiformTwoForm3D _ _ _ u n m l

/-- Expanded elementary 3-cube action identity for the lattice potential KdV (`N = 2`) component
when all six quad denominators are nonzero. -/
theorem cubeActionKdV_eq (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0) :
    cubeActionKdV p q r u n m l =
      (q ^ 2 - p ^ 2) * Real.log
          ((p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1)) /
            (p - q + u n (m + 1) l - u (n + 1) m l)) +
        (r ^ 2 - q ^ 2) * Real.log
          ((q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l) /
            (q - r + u n m (l + 1) - u n (m + 1) l)) +
        (p ^ 2 - r ^ 2) * Real.log
          ((r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1)) /
            (r - p + u (n + 1) m l - u n m (l + 1))) +
        u n m (l + 1) * (u n (m + 1) (l + 1) - u (n + 1) m (l + 1)) +
        (p - q) * (u n m (l + 1) + u (n + 1) (m + 1) l) +
        u (n + 1) m l * (u (n + 1) m (l + 1) - u (n + 1) (m + 1) l) +
        (q - r) * (u (n + 1) m l + u n (m + 1) (l + 1)) +
        u n (m + 1) l * (u (n + 1) (m + 1) l - u n (m + 1) (l + 1)) +
        (r - p) * (u n (m + 1) l + u (n + 1) m (l + 1)) := by
  simp only [cubeActionKdV_def, Dynamics.cubeBoxAction3D_eq_cubeEval3D,
    Dynamics.cubeEval3D_apply, Dynamics.cubeActionFn_apply, lagrangianKdV_def]
  rw [Real.log_div hpq1 hpq0, Real.log_div hqr1 hqr0, Real.log_div hrp1 hrp0]
  ring

/-- Compiled display formula for the pure lattice Boussinesq elementary 3-cube action, omitting
the cyclic sum `u₁₁₁ * (q * u₁₀₁ - p * u₀₁₁) + cycl.` whose total vanishes identically. -/
noncomputable def cubeActionBSQCompiled (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : ℝ :=
  (p ^ 3 - q ^ 3) * Real.log
      ((p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1)) /
        (p - q + u n (m + 1) l - u (n + 1) m l)) +
    (q ^ 3 - r ^ 3) * Real.log
      ((q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l) /
        (q - r + u n m (l + 1) - u n (m + 1) l)) +
    (r ^ 3 - p ^ 3) * Real.log
      ((r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1)) /
        (r - p + u (n + 1) m l - u n m (l + 1))) -
    u (n + 1) (m + 1) l * (q * u (n + 1) m l - p * u n (m + 1) l) -
    u n (m + 1) (l + 1) * (r * u n (m + 1) l - q * u n m (l + 1)) -
    u (n + 1) m (l + 1) * (p * u n m (l + 1) - r * u (n + 1) m l) -
    (p ^ 2 + p * q + q ^ 2) * (u n (m + 1) l - u (n + 1) m l) -
    (p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1)) *
      (p + q + u n m (l + 1)) * (p + q - u (n + 1) (m + 1) (l + 1)) -
    (q ^ 2 + q * r + r ^ 2) * (u n m (l + 1) - u n (m + 1) l) -
    (q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l) *
      (q + r + u (n + 1) m l) * (q + r - u (n + 1) (m + 1) (l + 1)) -
    (r ^ 2 + r * p + p ^ 2) * (u (n + 1) m l - u n m (l + 1)) -
    (r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1)) *
      (r + p + u n (m + 1) l) * (r + p - u (n + 1) (m + 1) (l + 1)) +
    (p ^ 2 + p * q + q ^ 2) * (u n (m + 1) (l + 1) - u (n + 1) m (l + 1)) +
    (p - q + u n (m + 1) l - u (n + 1) m l) *
      (p + q + u n m l) * (p + q - u (n + 1) (m + 1) l) +
    (q ^ 2 + q * r + r ^ 2) * (u (n + 1) m (l + 1) - u (n + 1) (m + 1) l) +
    (q - r + u n m (l + 1) - u n (m + 1) l) *
      (q + r + u n m l) * (q + r - u n (m + 1) (l + 1)) +
    (r ^ 2 + r * p + p ^ 2) * (u (n + 1) (m + 1) l - u n (m + 1) (l + 1)) +
    (r - p + u (n + 1) m l - u n m (l + 1)) *
      (r + p + u n m l) * (r + p - u (n + 1) m (l + 1))

theorem cubeActionBSQCompiled_def (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cubeActionBSQCompiled p q r u n m l =
      (p ^ 3 - q ^ 3) * Real.log
          ((p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1)) /
            (p - q + u n (m + 1) l - u (n + 1) m l)) +
        (q ^ 3 - r ^ 3) * Real.log
          ((q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l) /
            (q - r + u n m (l + 1) - u n (m + 1) l)) +
        (r ^ 3 - p ^ 3) * Real.log
          ((r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1)) /
            (r - p + u (n + 1) m l - u n m (l + 1))) -
        u (n + 1) (m + 1) l * (q * u (n + 1) m l - p * u n (m + 1) l) -
        u n (m + 1) (l + 1) * (r * u n (m + 1) l - q * u n m (l + 1)) -
        u (n + 1) m (l + 1) * (p * u n m (l + 1) - r * u (n + 1) m l) -
        (p ^ 2 + p * q + q ^ 2) * (u n (m + 1) l - u (n + 1) m l) -
        (p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1)) *
          (p + q + u n m (l + 1)) * (p + q - u (n + 1) (m + 1) (l + 1)) -
        (q ^ 2 + q * r + r ^ 2) * (u n m (l + 1) - u n (m + 1) l) -
        (q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l) *
          (q + r + u (n + 1) m l) * (q + r - u (n + 1) (m + 1) (l + 1)) -
        (r ^ 2 + r * p + p ^ 2) * (u (n + 1) m l - u n m (l + 1)) -
        (r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1)) *
          (r + p + u n (m + 1) l) * (r + p - u (n + 1) (m + 1) (l + 1)) +
        (p ^ 2 + p * q + q ^ 2) * (u n (m + 1) (l + 1) - u (n + 1) m (l + 1)) +
        (p - q + u n (m + 1) l - u (n + 1) m l) *
          (p + q + u n m l) * (p + q - u (n + 1) (m + 1) l) +
        (q ^ 2 + q * r + r ^ 2) * (u (n + 1) m (l + 1) - u (n + 1) (m + 1) l) +
        (q - r + u n m (l + 1) - u n (m + 1) l) *
          (q + r + u n m l) * (q + r - u n (m + 1) (l + 1)) +
        (r ^ 2 + r * p + p ^ 2) * (u (n + 1) (m + 1) l - u n (m + 1) (l + 1)) +
        (r - p + u (n + 1) m l - u n m (l + 1)) *
          (r + p + u n m l) * (r + p - u (n + 1) m (l + 1)) := rfl

/-- Exact expanded elementary 3-cube action identity for `cubeActionBSQ` including the explicit
`u₁₁₁ * (q * u₁₀₁ - p * u₀₁₁) + cycl.` terms when all six quad denominators are nonzero. -/
theorem cubeActionBSQ_eq (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0) :
    cubeActionBSQ p q r u n m l =
      cubeActionBSQCompiled p q r u n m l +
        u (n + 1) (m + 1) (l + 1) * (q * u (n + 1) m (l + 1) - p * u n (m + 1) (l + 1)) +
        u (n + 1) (m + 1) (l + 1) * (r * u (n + 1) (m + 1) l - q * u (n + 1) m (l + 1)) +
        u (n + 1) (m + 1) (l + 1) * (p * u n (m + 1) (l + 1) - r * u (n + 1) (m + 1) l) := by
  simp only [cubeActionBSQ_def, cubeActionBSQCompiled_def,
    Dynamics.cubeBoxAction3D_eq_cubeEval3D, Dynamics.cubeEval3D_apply,
    Dynamics.cubeActionFn_apply, lagrangianBSQ_def]
  rw [Real.log_div hpq1 hpq0, Real.log_div hqr1 hqr0, Real.log_div hrp1 hrp0]
  ring

/-- Vanishing of `cubeActionBSQ - cubeActionBSQCompiled` by cyclic cancellation of
`u₁₁₁ * (q * u₁₀₁ - p * u₀₁₁) + cycl.` when all six quad denominators are nonzero. -/
theorem cubeActionBSQ_sub_cubeActionBSQCompiled (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0) :
    cubeActionBSQ p q r u n m l - cubeActionBSQCompiled p q r u n m l = 0 := by
  rw [cubeActionBSQ_eq p q r u n m l hpq0 hpq1 hqr0 hqr1 hrp0 hrp1]
  ring

end MultiformTwoForm

/-! ### Lattice KP cube identities and 3D coupling -/

section LatticeKPAnd3D

/-- Equivalent shifted-quad representation of `lkpCube`. -/
theorem lkpCube_eq_shifted {K : Type*} [CommRing K] (p q r : K)
    (u : ℤ → ℤ → ℤ → K) (n m l : ℤ) :
    lkpCube p q r u n m l =
      quadDiff p q (u (n + 1) m (l + 1)) (u n (m + 1) (l + 1)) * (u n m (l + 1) - r) +
        quadDiff q r (u (n + 1) (m + 1) l) (u (n + 1) m (l + 1)) * (u (n + 1) m l - p) +
        quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l) * (u n (m + 1) l - q) := by
  simp only [lkpCube_apply, quadDiff_apply]
  ring

/-- Every solution of the 3D coupled extended lBSQ system satisfies the lKP equation `Γ_{pqr} = 0`.
-/
theorem lkpCube_eq_zero_of_extBoussinesq3D {K : Type*} [Field K] {c : BoussinesqCoeffs K}
    {p q r : K} {u v w : ℤ → ℤ → ℤ → K} {n m l : ℤ}
    (h : ExtBoussinesq3D c p q r u v w n m l) :
    lkpCube p q r u n m l = 0 := by
  have h1 := h.planePQ.eqB
  have h2 := h.planeQR.eqB
  have h3 := h.planeRP.eqB
  simp only [lkpCube_apply, quadDiff_apply]
  linear_combination -(h1 + h2 + h3)

end LatticeKPAnd3D

/-! ### Fréchet differentiability of component Lagrangians and elementary cube actions -/

section CubeFDeriv

private theorem hasFDerivAt_q0 (x : ℝ × ℝ × ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ w.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) x :=
  hasFDerivAt_fst

private theorem hasFDerivAt_q1 (x : ℝ × ℝ × ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ w.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) x :=
  hasFDerivAt_snd.fst

private theorem hasFDerivAt_q2 (x : ℝ × ℝ × ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ w.2.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))) x :=
  hasFDerivAt_snd.snd.fst

private theorem hasFDerivAt_q3 (x : ℝ × ℝ × ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ w.2.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))) x :=
  hasFDerivAt_snd.snd.snd

/-- Fréchet derivative of `lagrangianTriv p q` on `p - q + x₀₁ - x₁₀ ≠ 0`. -/
theorem hasFDerivAt_lagrangianTriv (p q : ℝ) {x₀₀ x₁₀ x₀₁ x₁₁ : ℝ}
    (hD : p - q + x₀₁ - x₁₀ ≠ 0) :
    HasFDerivAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ lagrangianTriv p q w.1 w.2.1 w.2.2.1 w.2.2.2)
      (Dynamics.quadFDerivLinear 0 (-(p - q) / (p - q + x₀₁ - x₁₀))
        ((p - q) / (p - q + x₀₁ - x₁₀)) 0)
      (x₀₀, x₁₀, x₀₁, x₁₁) := by
  simp_rw [lagrangianTriv_def]
  let x : ℝ × ℝ × ℝ × ℝ := (x₀₀, x₁₀, x₀₁, x₁₁)
  have harg : HasFDerivAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ p - q + w.2.2.1 - w.2.1) _ x :=
    ((hasFDerivAt_const (p - q) x).add (hasFDerivAt_q2 x)).sub (hasFDerivAt_q1 x)
  refine ((harg.log hD).const_mul (p - q)).congr_fderiv ?_
  ext <;> simp <;> ring

/-- Fréchet derivative of `lagrangianKdV p q` on `p - q + x₀₁ - x₁₀ ≠ 0`. -/
theorem hasFDerivAt_lagrangianKdV (p q : ℝ) {x₀₀ x₁₀ x₀₁ x₁₁ : ℝ}
    (hD : p - q + x₀₁ - x₁₀ ≠ 0) :
    HasFDerivAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ lagrangianKdV p q w.1 w.2.1 w.2.2.1 w.2.2.2)
      (Dynamics.quadFDerivLinear (p - q + x₀₁ - x₁₀)
        ((p ^ 2 - q ^ 2) / (p - q + x₀₁ - x₁₀) - x₀₀)
        (-(p ^ 2 - q ^ 2) / (p - q + x₀₁ - x₁₀) + x₀₀) (q - p))
      (x₀₀, x₁₀, x₀₁, x₁₁) := by
  simp_rw [lagrangianKdV_def]
  let x : ℝ × ℝ × ℝ × ℝ := (x₀₀, x₁₀, x₀₁, x₁₁)
  have harg : HasFDerivAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ p - q + w.2.2.1 - w.2.1) _ x :=
    ((hasFDerivAt_const (p - q) x).add (hasFDerivAt_q2 x)).sub (hasFDerivAt_q1 x)
  refine ((((harg.log hD).const_mul (q ^ 2 - p ^ 2)).add
    ((hasFDerivAt_q0 x).mul ((hasFDerivAt_q2 x).sub (hasFDerivAt_q1 x)))).add
    (((hasFDerivAt_q0 x).sub (hasFDerivAt_q3 x)).const_mul (p - q))).congr_fderiv ?_
  ext <;> simp <;> ring

/-- Fréchet derivative of `lagrangianBSQ p q` on `p - q + x₀₁ - x₁₀ ≠ 0`. -/
theorem hasFDerivAt_lagrangianBSQ (p q : ℝ) {x₀₀ x₁₀ x₀₁ x₁₁ : ℝ}
    (hD : p - q + x₀₁ - x₁₀ ≠ 0) :
    HasFDerivAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ lagrangianBSQ p q w.1 w.2.1 w.2.2.1 w.2.2.2)
      (Dynamics.quadFDerivLinear
        (-(p + q - x₁₁) * (p - q + x₀₁ - x₁₀))
        (-(p ^ 3 - q ^ 3) / (p - q + x₀₁ - x₁₀) - (p ^ 2 + p * q + q ^ 2) +
          (p + q + x₀₀) * (p + q - x₁₁) + q * x₁₁)
        ((p ^ 3 - q ^ 3) / (p - q + x₀₁ - x₁₀) + (p ^ 2 + p * q + q ^ 2) -
          (p + q + x₀₀) * (p + q - x₁₁) - p * x₁₁)
        ((p + q + x₀₀) * (p - q + x₀₁ - x₁₀) + q * x₁₀ - p * x₀₁))
      (x₀₀, x₁₀, x₀₁, x₁₁) := by
  simp_rw [lagrangianBSQ_def]
  let x : ℝ × ℝ × ℝ × ℝ := (x₀₀, x₁₀, x₀₁, x₁₁)
  have harg : HasFDerivAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ p - q + w.2.2.1 - w.2.1) _ x :=
    ((hasFDerivAt_const (p - q) x).add (hasFDerivAt_q2 x)).sub (hasFDerivAt_q1 x)
  have ht1 := (harg.log hD).const_mul (p ^ 3 - q ^ 3)
  have ht2 := ((hasFDerivAt_q2 x).sub (hasFDerivAt_q1 x)).const_mul (p ^ 2 + p * q + q ^ 2)
  have ht3 := (((hasFDerivAt_const (p + q) x).add (hasFDerivAt_q0 x)).mul
    ((hasFDerivAt_const (p + q) x).sub (hasFDerivAt_q3 x))).mul harg
  have ht4 := (hasFDerivAt_q3 x).mul
    (((hasFDerivAt_q1 x).const_mul q).sub ((hasFDerivAt_q2 x).const_mul p))
  refine (((ht1.add ht2).sub ht3).add ht4).congr_fderiv ?_
  ext <;> simp <;> ring

/-- Continuous linear functional representing the Fréchet derivative of `lagrangianExtBSQ c p q`
at `(x₀₀, x₁₀, x₀₁, x₁₁)`. -/
noncomputable def extBSQQuadFDeriv (c : BoussinesqCoeffs ℝ) (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  c.α₁ • Dynamics.quadFDerivLinear 0 (-(p - q) / (p - q + x₀₁ - x₁₀))
      ((p - q) / (p - q + x₀₁ - x₁₀)) 0 +
    c.α₂ • Dynamics.quadFDerivLinear (p - q + x₀₁ - x₁₀)
      ((p ^ 2 - q ^ 2) / (p - q + x₀₁ - x₁₀) - x₀₀)
      (-(p ^ 2 - q ^ 2) / (p - q + x₀₁ - x₁₀) + x₀₀) (q - p) +
    c.α₃ • Dynamics.quadFDerivLinear
      (-(p + q - x₁₁) * (p - q + x₀₁ - x₁₀))
      (-(p ^ 3 - q ^ 3) / (p - q + x₀₁ - x₁₀) - (p ^ 2 + p * q + q ^ 2) +
        (p + q + x₀₀) * (p + q - x₁₁) + q * x₁₁)
      ((p ^ 3 - q ^ 3) / (p - q + x₀₁ - x₁₀) + (p ^ 2 + p * q + q ^ 2) -
        (p + q + x₀₀) * (p + q - x₁₁) - p * x₁₁)
      ((p + q + x₀₀) * (p - q + x₀₁ - x₁₀) + q * x₁₀ - p * x₀₁)

theorem extBSQQuadFDeriv_def (c : BoussinesqCoeffs ℝ) (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    extBSQQuadFDeriv c p q x₀₀ x₁₀ x₀₁ x₁₁ =
      c.α₁ • Dynamics.quadFDerivLinear 0 (-(p - q) / (p - q + x₀₁ - x₁₀))
          ((p - q) / (p - q + x₀₁ - x₁₀)) 0 +
        c.α₂ • Dynamics.quadFDerivLinear (p - q + x₀₁ - x₁₀)
          ((p ^ 2 - q ^ 2) / (p - q + x₀₁ - x₁₀) - x₀₀)
          (-(p ^ 2 - q ^ 2) / (p - q + x₀₁ - x₁₀) + x₀₀) (q - p) +
        c.α₃ • Dynamics.quadFDerivLinear
          (-(p + q - x₁₁) * (p - q + x₀₁ - x₁₀))
          (-(p ^ 3 - q ^ 3) / (p - q + x₀₁ - x₁₀) - (p ^ 2 + p * q + q ^ 2) +
            (p + q + x₀₀) * (p + q - x₁₁) + q * x₁₁)
          ((p ^ 3 - q ^ 3) / (p - q + x₀₁ - x₁₀) + (p ^ 2 + p * q + q ^ 2) -
            (p + q + x₀₀) * (p + q - x₁₁) - p * x₁₁)
          ((p + q + x₀₀) * (p - q + x₀₁ - x₁₀) + q * x₁₀ - p * x₀₁) := rfl

theorem extBSQQuadFDeriv_apply (c : BoussinesqCoeffs ℝ)
    (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) (w : ℝ × ℝ × ℝ × ℝ) :
    extBSQQuadFDeriv c p q x₀₀ x₁₀ x₀₁ x₁₁ w =
      c.α₁ * ((-(p - q) / (p - q + x₀₁ - x₁₀)) * w.2.1 +
          ((p - q) / (p - q + x₀₁ - x₁₀)) * w.2.2.1) +
        c.α₂ * ((p - q + x₀₁ - x₁₀) * w.1 +
          ((p ^ 2 - q ^ 2) / (p - q + x₀₁ - x₁₀) - x₀₀) * w.2.1 +
          (-(p ^ 2 - q ^ 2) / (p - q + x₀₁ - x₁₀) + x₀₀) * w.2.2.1 +
          (q - p) * w.2.2.2) +
        c.α₃ * ((-(p + q - x₁₁) * (p - q + x₀₁ - x₁₀)) * w.1 +
          (-(p ^ 3 - q ^ 3) / (p - q + x₀₁ - x₁₀) - (p ^ 2 + p * q + q ^ 2) +
            (p + q + x₀₀) * (p + q - x₁₁) + q * x₁₁) * w.2.1 +
          ((p ^ 3 - q ^ 3) / (p - q + x₀₁ - x₁₀) + (p ^ 2 + p * q + q ^ 2) -
            (p + q + x₀₀) * (p + q - x₁₁) - p * x₁₁) * w.2.2.1 +
          ((p + q + x₀₀) * (p - q + x₀₁ - x₁₀) + q * x₁₀ - p * x₀₁) * w.2.2.2) := by
  simp only [extBSQQuadFDeriv_def, add_apply, smul_apply,
    Dynamics.quadFDerivLinear_apply, smul_eq_mul]
  ring

/-- Fréchet derivative of `lagrangianExtBSQ c p q` on `p - q + x₀₁ - x₁₀ ≠ 0`. -/
theorem hasFDerivAt_lagrangianExtBSQ (c : BoussinesqCoeffs ℝ) (p q : ℝ)
    {x₀₀ x₁₀ x₀₁ x₁₁ : ℝ} (hD : p - q + x₀₁ - x₁₀ ≠ 0) :
    HasFDerivAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ lagrangianExtBSQ c p q w.1 w.2.1 w.2.2.1 w.2.2.2)
      (extBSQQuadFDeriv c p q x₀₀ x₁₀ x₀₁ x₁₁) (x₀₀, x₁₀, x₀₁, x₁₁) := by
  simp_rw [lagrangianExtBSQ_def, extBSQQuadFDeriv_def]
  exact (((hasFDerivAt_lagrangianTriv p q hD).const_smul c.α₁).add
    ((hasFDerivAt_lagrangianKdV p q hD).const_smul c.α₂)).add
    ((hasFDerivAt_lagrangianBSQ p q hD).const_smul c.α₃)

/-- Fréchet derivative of `ofCubeVec8 (cubeActionFn ...)` for `cubeActionExtBSQ` at
`cubeVec3D u n m l` when all six face quad denominators are nonzero. -/
theorem hasFDerivAt_cubeActionExtBSQ (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ)
    (hpq0 : p - q + u n (m + 1) l - u (n + 1) m l ≠ 0)
    (hpq1 : p - q + u n (m + 1) (l + 1) - u (n + 1) m (l + 1) ≠ 0)
    (hqr0 : q - r + u n m (l + 1) - u n (m + 1) l ≠ 0)
    (hqr1 : q - r + u (n + 1) m (l + 1) - u (n + 1) (m + 1) l ≠ 0)
    (hrp0 : r - p + u (n + 1) m l - u n m (l + 1) ≠ 0)
    (hrp1 : r - p + u (n + 1) (m + 1) l - u n (m + 1) (l + 1) ≠ 0) :
    HasFDerivAt
      (Dynamics.ofCubeVec8 (Dynamics.cubeActionFn
        (lagrangianExtBSQ c q r) (lagrangianExtBSQ c r p) (lagrangianExtBSQ c p q)))
      (((extBSQQuadFDeriv c q r (u (n + 1) m l) (u (n + 1) (m + 1) l)
            (u (n + 1) m (l + 1)) (u (n + 1) (m + 1) (l + 1))).comp
          (Dynamics.quadProj3D 1 4 6 7) -
        (extBSQQuadFDeriv c q r (u n m l) (u n (m + 1) l)
            (u n m (l + 1)) (u n (m + 1) (l + 1))).comp
          (Dynamics.quadProj3D 0 2 3 5)) +
       ((extBSQQuadFDeriv c r p (u n (m + 1) l) (u n (m + 1) (l + 1))
            (u (n + 1) (m + 1) l) (u (n + 1) (m + 1) (l + 1))).comp
          (Dynamics.quadProj3D 2 5 4 7) -
        (extBSQQuadFDeriv c r p (u n m l) (u n m (l + 1))
            (u (n + 1) m l) (u (n + 1) m (l + 1))).comp
          (Dynamics.quadProj3D 0 3 1 6)) +
       ((extBSQQuadFDeriv c p q (u n m (l + 1)) (u (n + 1) m (l + 1))
            (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) (l + 1))).comp
          (Dynamics.quadProj3D 3 6 5 7) -
        (extBSQQuadFDeriv c p q (u n m l) (u (n + 1) m l)
            (u n (m + 1) l) (u (n + 1) (m + 1) l)).comp
          (Dynamics.quadProj3D 0 1 2 4)))
      (Dynamics.cubeVec3D u n m l) :=
  Dynamics.hasFDerivAt_cubeActionFn
    (by simpa only [Dynamics.cubeVec3D_zero, Dynamics.cubeVec3D_two, Dynamics.cubeVec3D_three,
      Dynamics.cubeVec3D_five] using hasFDerivAt_lagrangianExtBSQ c q r hqr0)
    (by simpa only [Dynamics.cubeVec3D_one, Dynamics.cubeVec3D_four, Dynamics.cubeVec3D_six,
      Dynamics.cubeVec3D_seven] using hasFDerivAt_lagrangianExtBSQ c q r hqr1)
    (by simpa only [Dynamics.cubeVec3D_zero, Dynamics.cubeVec3D_three, Dynamics.cubeVec3D_one,
      Dynamics.cubeVec3D_six] using hasFDerivAt_lagrangianExtBSQ c r p hrp0)
    (by simpa only [Dynamics.cubeVec3D_two, Dynamics.cubeVec3D_five, Dynamics.cubeVec3D_four,
      Dynamics.cubeVec3D_seven] using hasFDerivAt_lagrangianExtBSQ c r p hrp1)
    (by simpa only [Dynamics.cubeVec3D_zero, Dynamics.cubeVec3D_one, Dynamics.cubeVec3D_two,
      Dynamics.cubeVec3D_four] using hasFDerivAt_lagrangianExtBSQ c p q hpq0)
    (by simpa only [Dynamics.cubeVec3D_three, Dynamics.cubeVec3D_six, Dynamics.cubeVec3D_five,
      Dynamics.cubeVec3D_seven] using hasFDerivAt_lagrangianExtBSQ c p q hpq1)

end CubeFDeriv

end Papers.arxiv_2312_12684
