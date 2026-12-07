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
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Extended Lattice Boussinesq Multiform System

This module defines the algebraic and variational objects of Nijhoff and Zhang
(`arXiv:2312.12684v3`) on canonical `PaperLib.Dynamics.DifferenceForm` carriers in Lean with
standard axioms.

## Main declarations

- **Parameters and 2D lattice equations (`Section 1`--`Section 2`)**: `BoussinesqCoeffs`,
  `dispPoly`, `ExtBoussinesq2D`, `PureBoussinesq2D`, `LatticePotentialKdV2D`, `DiscreteWave2D`,
  `FullBoussinesq2D`.
- **Component Lagrangians and discrete Euler--Lagrange expressions (`Section 2`, `Section 4`)**:
  `lagrangianTriv`, `lagrangianKdV`, `lagrangianBSQ`, `lagrangianExtBSQ`, `lagrangianHierarchy`,
  `lagrangianTrivC`, `lagrangianKdVC`, `lagrangianBSQC`, `lagrangianExtBSQC`, `discreteELTriv`,
  `discreteELKdV`, `discreteELBSQ`, `discreteELExtBSQ`.
- **3D multiform structures, cube actions, and double-zero equations (`Section 3`, `Section 4`)**:
  `quadDiff`, `lkpCube`, `ExtBoussinesq3D`, `extBSQTwoForm`, `extBSQSurfaceAction`,
  `extBSQTwoForm3D`, `extBSQSurfaceAction3D`, `cubeActionTriv`, `cubeActionKdV`, `cubeActionBSQ`,
  `cubeActionExtBSQ`, `cubeActionHierarchy`, `DoubleZeroDualBSQ`, `gammaP`, `gammaQ`,
  `NonPotentialExtBSQ2D`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.12684v3`):
- Section 1 (`\label{eq:extBSQ}`, `\label{eq:extBSQa}`--`\label{eq:extBSQc}`).
- Section 2 (`\label{eq:LBSQLagr}`--`\label{eq:fullBSQ}`).
- Section 3 (`\label{eq:LBSQmulti}`--`\label{eq:boxL}`, and the non-potential
  coupled system).
- Section 4 (multi-level linear combination of hierarchy Lagrangians).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_12684

open PaperLib

/-! ### Parameters and 2D lattice Boussinesq equations -/

section PlanarEquations

/-- Parameter triple `(α₁, α₂, α₃)` unfolding the dispersion curve of the extended lattice
Boussinesq system. -/
@[ext]
structure BoussinesqCoeffs (K : Type*) where
  /-- Linear dispersion coefficient `α₁`. -/
  α₁ : K
  /-- Quadratic (lattice potential KdV) dispersion coefficient `α₂`. -/
  α₂ : K
  /-- Cubic (pure lattice Boussinesq) dispersion coefficient `α₃`. -/
  α₃ : K

namespace BoussinesqCoeffs

variable {K : Type*}

@[simp] theorem mk_α₁ (a b c : K) : (⟨a, b, c⟩ : BoussinesqCoeffs K).α₁ = a := rfl
@[simp] theorem mk_α₂ (a b c : K) : (⟨a, b, c⟩ : BoussinesqCoeffs K).α₂ = b := rfl
@[simp] theorem mk_α₃ (a b c : K) : (⟨a, b, c⟩ : BoussinesqCoeffs K).α₃ = c := rfl

end BoussinesqCoeffs

/-- Dispersion polynomial `P(p) = α₁ p - α₂ p² + α₃ p³` associated with parameters `c`. -/
def dispPoly {K : Type*} [Ring K] (c : BoussinesqCoeffs K) (p : K) : K :=
  c.α₁ * p - c.α₂ * p ^ 2 + c.α₃ * p ^ 3

theorem dispPoly_def {K : Type*} [Ring K] (c : BoussinesqCoeffs K) (p : K) :
    dispPoly c p = c.α₁ * p - c.α₂ * p ^ 2 + c.α₃ * p ^ 3 := rfl

@[simp, grind =] theorem dispPoly_apply {K : Type*} [Ring K] (c : BoussinesqCoeffs K) (p : K) :
    dispPoly c p = c.α₁ * p - c.α₂ * p ^ 2 + c.α₃ * p ^ 3 := rfl

/-- Three-component extended lattice Boussinesq system on an elementary quad `(n, m)` with
lattice parameters `p, q` and fields `u, v, w : ℤ → ℤ → K`. -/
structure ExtBoussinesq2D {K : Type*} [Field K] (c : BoussinesqCoeffs K) (p q : K)
    (u v w : ℤ → ℤ → K) (n m : ℤ) : Prop where
  /-- First quad relation coupling `u`, `v(n+1, m+1)`, and `w(n, m)`. -/
  eqA : (dispPoly c p - dispPoly c q) / (p - q + u n (m + 1) - u (n + 1) m) =
    c.α₁ - c.α₂ * (p + q + u n m - u (n + 1) (m + 1)) +
      c.α₃ * (v (n + 1) (m + 1) - w n m +
        (p + q + u n m) * (p + q - u (n + 1) (m + 1)) - p * q)
  /-- Second quad relation governing the difference `v(n, m+1) - v(n+1, m)`. -/
  eqB : v n (m + 1) - v (n + 1) m =
    (p - q + u n (m + 1) - u (n + 1) m) * u (n + 1) (m + 1) +
      q * u (n + 1) m - p * u n (m + 1)
  /-- Third quad relation governing the difference `w(n, m+1) - w(n+1, m)`. -/
  eqC : w n (m + 1) - w (n + 1) m =
    -(p - q + u n (m + 1) - u (n + 1) m) * u n m +
      p * u (n + 1) m - q * u n (m + 1)

theorem extBoussinesq2D_iff {K : Type*} [Field K] (c : BoussinesqCoeffs K) (p q : K)
    (u v w : ℤ → ℤ → K) (n m : ℤ) :
    ExtBoussinesq2D c p q u v w n m ↔
      ((dispPoly c p - dispPoly c q) / (p - q + u n (m + 1) - u (n + 1) m) =
        c.α₁ - c.α₂ * (p + q + u n m - u (n + 1) (m + 1)) +
          c.α₃ * (v (n + 1) (m + 1) - w n m +
            (p + q + u n m) * (p + q - u (n + 1) (m + 1)) - p * q)) ∧
      (v n (m + 1) - v (n + 1) m =
        (p - q + u n (m + 1) - u (n + 1) m) * u (n + 1) (m + 1) +
          q * u (n + 1) m - p * u n (m + 1)) ∧
      (w n (m + 1) - w (n + 1) m =
        -(p - q + u n (m + 1) - u (n + 1) m) * u n m +
          p * u (n + 1) m - q * u n (m + 1)) :=
  ⟨fun h ↦ ⟨h.eqA, h.eqB, h.eqC⟩, fun ⟨hA, hB, hC⟩ ↦ ⟨hA, hB, hC⟩⟩

/-- Pure lattice Boussinesq specialization `α₁ = α₂ = 0`. -/
def PureBoussinesq2D {K : Type*} [Field K] (α₃ p q : K)
    (u v w : ℤ → ℤ → K) (n m : ℤ) : Prop :=
  ExtBoussinesq2D ⟨0, 0, α₃⟩ p q u v w n m

theorem pureBoussinesq2D_def {K : Type*} [Field K] (α₃ p q : K)
    (u v w : ℤ → ℤ → K) (n m : ℤ) :
    PureBoussinesq2D α₃ p q u v w n m = ExtBoussinesq2D ⟨0, 0, α₃⟩ p q u v w n m := rfl

/-- Lattice potential KdV (lpKdV) quad equation `(p - q + u_{01} - u_{10})(p + q + u_{00} - u_{11})
= p² - q²`. -/
def LatticePotentialKdV2D {K : Type*} [CommRing K] (p q : K)
    (u : ℤ → ℤ → K) (n m : ℤ) : Prop :=
  (p - q + u n (m + 1) - u (n + 1) m) * (p + q + u n m - u (n + 1) (m + 1)) = p ^ 2 - q ^ 2

theorem latticePotentialKdV2D_def {K : Type*} [CommRing K] (p q : K)
    (u : ℤ → ℤ → K) (n m : ℤ) :
    LatticePotentialKdV2D p q u n m =
      ((p - q + u n (m + 1) - u (n + 1) m) * (p + q + u n m - u (n + 1) (m + 1)) =
        p ^ 2 - q ^ 2) := rfl

/-- Linear discrete wave equation `u(n - 1, m + 1) + u(n + 1, m - 1) - 2 u(n, m) = 0`. -/
def DiscreteWave2D {K : Type*} [Ring K] (u : ℤ → ℤ → K) (n m : ℤ) : Prop :=
  u (n - 1) (m + 1) + u (n + 1) (m - 1) - 2 * u n m = 0

theorem discreteWave2D_def {K : Type*} [Ring K] (u : ℤ → ℤ → K) (n m : ℤ) :
    DiscreteWave2D u n m = (u (n - 1) (m + 1) + u (n + 1) (m - 1) - 2 * u n m = 0) := rfl

/-- 9-point scalar extended lattice Boussinesq equation at `(n, m)`. -/
def FullBoussinesq2D {K : Type*} [Field K] (c : BoussinesqCoeffs K) (p q : K)
    (u : ℤ → ℤ → K) (n m : ℤ) : Prop :=
  (dispPoly c p - dispPoly c q) / (p - q + u n m - u (n + 1) (m - 1)) -
    (dispPoly c p - dispPoly c q) / (p - q + u (n - 1) (m + 1) - u n m) =
  (c.α₃ * (p + q) - c.α₂) *
      (u n (m + 1) + u n (m - 1) - u (n + 1) m - u (n - 1) m) +
    c.α₃ * (u (n - 1) m * u n (m + 1) - u n (m - 1) * u (n + 1) m +
      p * (u n (m + 1) + u n (m - 1)) - q * (u (n + 1) m + u (n - 1) m) -
      (p - q + u n (m + 1) - u (n + 1) m) * u (n + 1) (m + 1) -
      (p - q + u (n - 1) m - u n (m - 1)) * u (n - 1) (m - 1))

theorem fullBoussinesq2D_def {K : Type*} [Field K] (c : BoussinesqCoeffs K) (p q : K)
    (u : ℤ → ℤ → K) (n m : ℤ) :
    FullBoussinesq2D c p q u n m =
      ((dispPoly c p - dispPoly c q) / (p - q + u n m - u (n + 1) (m - 1)) -
        (dispPoly c p - dispPoly c q) / (p - q + u (n - 1) (m + 1) - u n m) =
      (c.α₃ * (p + q) - c.α₂) *
          (u n (m + 1) + u n (m - 1) - u (n + 1) m - u (n - 1) m) +
        c.α₃ * (u (n - 1) m * u n (m + 1) - u n (m - 1) * u (n + 1) m +
          p * (u n (m + 1) + u n (m - 1)) - q * (u (n + 1) m + u (n - 1) m) -
          (p - q + u n (m + 1) - u (n + 1) m) * u (n + 1) (m + 1) -
          (p - q + u (n - 1) m - u n (m - 1)) * u (n - 1) (m - 1))) := rfl

end PlanarEquations

/-! ### Component Lagrangians and discrete Euler--Lagrange expressions -/

section ComponentLagrangians

/-- Real trivial (`N = 1`) quad Lagrangian `(p - q) log(p - q + x₀₁ - x₁₀)`. -/
noncomputable def lagrangianTriv (p q _x₀₀ x₁₀ x₀₁ _x₁₁ : ℝ) : ℝ :=
  (p - q) * Real.log (p - q + x₀₁ - x₁₀)

theorem lagrangianTriv_def (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    lagrangianTriv p q x₀₀ x₁₀ x₀₁ x₁₁ = (p - q) * Real.log (p - q + x₀₁ - x₁₀) := rfl

@[simp, grind =] theorem lagrangianTriv_apply (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    lagrangianTriv p q x₀₀ x₁₀ x₀₁ x₁₁ = (p - q) * Real.log (p - q + x₀₁ - x₁₀) := rfl

/-- Real lattice potential KdV (`N = 2`) quad Lagrangian with linear corner terms. -/
noncomputable def lagrangianKdV (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) : ℝ :=
  (q ^ 2 - p ^ 2) * Real.log (p - q + x₀₁ - x₁₀) +
    x₀₀ * (x₀₁ - x₁₀) + (p - q) * (x₀₀ - x₁₁)

theorem lagrangianKdV_def (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    lagrangianKdV p q x₀₀ x₁₀ x₀₁ x₁₁ =
      (q ^ 2 - p ^ 2) * Real.log (p - q + x₀₁ - x₁₀) +
        x₀₀ * (x₀₁ - x₁₀) + (p - q) * (x₀₀ - x₁₁) := rfl

@[simp, grind =] theorem lagrangianKdV_apply (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    lagrangianKdV p q x₀₀ x₁₀ x₀₁ x₁₁ =
      (q ^ 2 - p ^ 2) * Real.log (p - q + x₀₁ - x₁₀) +
        x₀₀ * (x₀₁ - x₁₀) + (p - q) * (x₀₀ - x₁₁) := rfl

/-- Exact equality between `lagrangianKdV` and `Dynamics.lpKdVQuadLagrangian`. -/
theorem lagrangianKdV_eq_lpKdVQuadLagrangian (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    lagrangianKdV p q x₀₀ x₁₀ x₀₁ x₁₁ =
      Dynamics.lpKdVQuadLagrangian p q x₀₀ x₁₀ x₀₁ x₁₁ := rfl

/-- Real pure lattice Boussinesq (`N = 3`) quad Lagrangian with linear corner terms. -/
noncomputable def lagrangianBSQ (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) : ℝ :=
  (p ^ 3 - q ^ 3) * Real.log (p - q + x₀₁ - x₁₀) +
    (p ^ 2 + p * q + q ^ 2) * (x₀₁ - x₁₀) -
    (p + q + x₀₀) * (p + q - x₁₁) * (p - q + x₀₁ - x₁₀) +
    x₁₁ * (q * x₁₀ - p * x₀₁)

theorem lagrangianBSQ_def (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    lagrangianBSQ p q x₀₀ x₁₀ x₀₁ x₁₁ =
      (p ^ 3 - q ^ 3) * Real.log (p - q + x₀₁ - x₁₀) +
        (p ^ 2 + p * q + q ^ 2) * (x₀₁ - x₁₀) -
        (p + q + x₀₀) * (p + q - x₁₁) * (p - q + x₀₁ - x₁₀) +
        x₁₁ * (q * x₁₀ - p * x₀₁) := rfl

@[simp, grind =] theorem lagrangianBSQ_apply (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    lagrangianBSQ p q x₀₀ x₁₀ x₀₁ x₁₁ =
      (p ^ 3 - q ^ 3) * Real.log (p - q + x₀₁ - x₁₀) +
        (p ^ 2 + p * q + q ^ 2) * (x₀₁ - x₁₀) -
        (p + q + x₀₀) * (p + q - x₁₁) * (p - q + x₀₁ - x₁₀) +
        x₁₁ * (q * x₁₀ - p * x₀₁) := rfl

/-- Real extended lattice Boussinesq quad Lagrangian `α₁ L⁽¹⁾ + α₂ L⁽²⁾ + α₃ L⁽³⁾`. -/
noncomputable def lagrangianExtBSQ (c : BoussinesqCoeffs ℝ) (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) : ℝ :=
  c.α₁ * lagrangianTriv p q x₀₀ x₁₀ x₀₁ x₁₁ +
    c.α₂ * lagrangianKdV p q x₀₀ x₁₀ x₀₁ x₁₁ +
    c.α₃ * lagrangianBSQ p q x₀₀ x₁₀ x₀₁ x₁₁

theorem lagrangianExtBSQ_def (c : BoussinesqCoeffs ℝ) (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    lagrangianExtBSQ c p q x₀₀ x₁₀ x₀₁ x₁₁ =
      c.α₁ * lagrangianTriv p q x₀₀ x₁₀ x₀₁ x₁₁ +
        c.α₂ * lagrangianKdV p q x₀₀ x₁₀ x₀₁ x₁₁ +
        c.α₃ * lagrangianBSQ p q x₀₀ x₁₀ x₀₁ x₁₁ := rfl

@[simp, grind =] theorem lagrangianExtBSQ_apply (c : BoussinesqCoeffs ℝ)
    (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    lagrangianExtBSQ c p q x₀₀ x₁₀ x₀₁ x₁₁ =
      c.α₁ * lagrangianTriv p q x₀₀ x₁₀ x₀₁ x₁₁ +
        c.α₂ * lagrangianKdV p q x₀₀ x₁₀ x₀₁ x₁₁ +
        c.α₃ * lagrangianBSQ p q x₀₀ x₁₀ x₀₁ x₁₁ := rfl

/-- General `M`-level lattice Gel'fand--Dikii hierarchy linear combination Lagrangian. -/
def lagrangianHierarchy {M : ℕ} (α : Fin M → ℝ)
    (L : Fin M → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) : ℝ :=
  ∑ k : Fin M, α k * L k p q x₀₀ x₁₀ x₀₁ x₁₁

theorem lagrangianHierarchy_def {M : ℕ} (α : Fin M → ℝ)
    (L : Fin M → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    lagrangianHierarchy α L p q x₀₀ x₁₀ x₀₁ x₁₁ =
      ∑ k : Fin M, α k * L k p q x₀₀ x₁₀ x₀₁ x₁₁ := rfl

@[simp, grind =] theorem lagrangianHierarchy_apply {M : ℕ} (α : Fin M → ℝ)
    (L : Fin M → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    lagrangianHierarchy α L p q x₀₀ x₁₀ x₀₁ x₁₁ =
      ∑ k : Fin M, α k * L k p q x₀₀ x₁₀ x₀₁ x₁₁ := rfl

/-- Complex trivial (`N = 1`) quad Lagrangian `(p - q) log(p - q + x₀₁ - x₁₀)`. -/
noncomputable def lagrangianTrivC (p q _x₀₀ x₁₀ x₀₁ _x₁₁ : ℂ) : ℂ :=
  (p - q) * Complex.log (p - q + x₀₁ - x₁₀)

theorem lagrangianTrivC_def (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℂ) :
    lagrangianTrivC p q x₀₀ x₁₀ x₀₁ x₁₁ =
      (p - q) * Complex.log (p - q + x₀₁ - x₁₀) := rfl

/-- Complex lattice potential KdV (`N = 2`) quad Lagrangian with linear corner terms. -/
noncomputable def lagrangianKdVC (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℂ) : ℂ :=
  (q ^ 2 - p ^ 2) * Complex.log (p - q + x₀₁ - x₁₀) +
    x₀₀ * (x₀₁ - x₁₀) + (p - q) * (x₀₀ - x₁₁)

theorem lagrangianKdVC_def (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℂ) :
    lagrangianKdVC p q x₀₀ x₁₀ x₀₁ x₁₁ =
      (q ^ 2 - p ^ 2) * Complex.log (p - q + x₀₁ - x₁₀) +
        x₀₀ * (x₀₁ - x₁₀) + (p - q) * (x₀₀ - x₁₁) := rfl

/-- Complex pure lattice Boussinesq (`N = 3`) quad Lagrangian with linear corner terms. -/
noncomputable def lagrangianBSQC (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℂ) : ℂ :=
  (p ^ 3 - q ^ 3) * Complex.log (p - q + x₀₁ - x₁₀) +
    (p ^ 2 + p * q + q ^ 2) * (x₀₁ - x₁₀) -
    (p + q + x₀₀) * (p + q - x₁₁) * (p - q + x₀₁ - x₁₀) +
    x₁₁ * (q * x₁₀ - p * x₀₁)

theorem lagrangianBSQC_def (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℂ) :
    lagrangianBSQC p q x₀₀ x₁₀ x₀₁ x₁₁ =
      (p ^ 3 - q ^ 3) * Complex.log (p - q + x₀₁ - x₁₀) +
        (p ^ 2 + p * q + q ^ 2) * (x₀₁ - x₁₀) -
        (p + q + x₀₀) * (p + q - x₁₁) * (p - q + x₀₁ - x₁₀) +
        x₁₁ * (q * x₁₀ - p * x₀₁) := rfl

/-- Complex extended lattice Boussinesq quad Lagrangian `α₁ L⁽¹⁾ + α₂ L⁽²⁾ + α₃ L⁽³⁾`. -/
noncomputable def lagrangianExtBSQC (c : BoussinesqCoeffs ℂ) (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℂ) : ℂ :=
  c.α₁ * lagrangianTrivC p q x₀₀ x₁₀ x₀₁ x₁₁ +
    c.α₂ * lagrangianKdVC p q x₀₀ x₁₀ x₀₁ x₁₁ +
    c.α₃ * lagrangianBSQC p q x₀₀ x₁₀ x₀₁ x₁₁

theorem lagrangianExtBSQC_def (c : BoussinesqCoeffs ℂ) (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℂ) :
    lagrangianExtBSQC c p q x₀₀ x₁₀ x₀₁ x₁₁ =
      c.α₁ * lagrangianTrivC p q x₀₀ x₁₀ x₀₁ x₁₁ +
        c.α₂ * lagrangianKdVC p q x₀₀ x₁₀ x₀₁ x₁₁ +
        c.α₃ * lagrangianBSQC p q x₀₀ x₁₀ x₀₁ x₁₁ := rfl

/-- Discrete Euler--Lagrange expression for the trivial (`N = 1`) Lagrangian at `(n, m)`. -/
noncomputable def discreteELTriv (p q : ℝ) (u : ℤ → ℤ → ℝ) (n m : ℤ) : ℝ :=
  (p - q) / (p - q + u n m - u (n + 1) (m - 1)) -
    (p - q) / (p - q + u (n - 1) (m + 1) - u n m)

theorem discreteELTriv_def (p q : ℝ) (u : ℤ → ℤ → ℝ) (n m : ℤ) :
    discreteELTriv p q u n m =
      (p - q) / (p - q + u n m - u (n + 1) (m - 1)) -
        (p - q) / (p - q + u (n - 1) (m + 1) - u n m) := rfl

@[simp, grind =] theorem discreteELTriv_apply (p q : ℝ) (u : ℤ → ℤ → ℝ) (n m : ℤ) :
    discreteELTriv p q u n m =
      (p - q) / (p - q + u n m - u (n + 1) (m - 1)) -
        (p - q) / (p - q + u (n - 1) (m + 1) - u n m) := rfl

/-- Discrete Euler--Lagrange expression for the lattice potential KdV (`N = 2`) Lagrangian
at `(n, m)`. -/
noncomputable def discreteELKdV (p q : ℝ) (u : ℤ → ℤ → ℝ) (n m : ℤ) : ℝ :=
  (p ^ 2 - q ^ 2) / (p - q + u (n - 1) (m + 1) - u n m) -
    (p ^ 2 - q ^ 2) / (p - q + u n m - u (n + 1) (m - 1)) +
    (u n (m + 1) + u n (m - 1) - u (n + 1) m - u (n - 1) m)

theorem discreteELKdV_def (p q : ℝ) (u : ℤ → ℤ → ℝ) (n m : ℤ) :
    discreteELKdV p q u n m =
      (p ^ 2 - q ^ 2) / (p - q + u (n - 1) (m + 1) - u n m) -
        (p ^ 2 - q ^ 2) / (p - q + u n m - u (n + 1) (m - 1)) +
        (u n (m + 1) + u n (m - 1) - u (n + 1) m - u (n - 1) m) := rfl

@[simp, grind =] theorem discreteELKdV_apply (p q : ℝ) (u : ℤ → ℤ → ℝ) (n m : ℤ) :
    discreteELKdV p q u n m =
      (p ^ 2 - q ^ 2) / (p - q + u (n - 1) (m + 1) - u n m) -
        (p ^ 2 - q ^ 2) / (p - q + u n m - u (n + 1) (m - 1)) +
        (u n (m + 1) + u n (m - 1) - u (n + 1) m - u (n - 1) m) := rfl

/-- Discrete Euler--Lagrange expression for the pure lattice Boussinesq (`N = 3`) Lagrangian
at `(n, m)`. -/
noncomputable def discreteELBSQ (p q : ℝ) (u : ℤ → ℤ → ℝ) (n m : ℤ) : ℝ :=
  (p ^ 3 - q ^ 3) / (p - q + u n m - u (n + 1) (m - 1)) -
    (p ^ 3 - q ^ 3) / (p - q + u (n - 1) (m + 1) - u n m) -
    (p + q) * (u n (m + 1) + u n (m - 1) - u (n + 1) m - u (n - 1) m) -
    (u (n - 1) m * u n (m + 1) - u n (m - 1) * u (n + 1) m +
      p * (u n (m + 1) + u n (m - 1)) - q * (u (n + 1) m + u (n - 1) m) -
      (p - q + u n (m + 1) - u (n + 1) m) * u (n + 1) (m + 1) -
      (p - q + u (n - 1) m - u n (m - 1)) * u (n - 1) (m - 1))

theorem discreteELBSQ_def (p q : ℝ) (u : ℤ → ℤ → ℝ) (n m : ℤ) :
    discreteELBSQ p q u n m =
      (p ^ 3 - q ^ 3) / (p - q + u n m - u (n + 1) (m - 1)) -
        (p ^ 3 - q ^ 3) / (p - q + u (n - 1) (m + 1) - u n m) -
        (p + q) * (u n (m + 1) + u n (m - 1) - u (n + 1) m - u (n - 1) m) -
        (u (n - 1) m * u n (m + 1) - u n (m - 1) * u (n + 1) m +
          p * (u n (m + 1) + u n (m - 1)) - q * (u (n + 1) m + u (n - 1) m) -
          (p - q + u n (m + 1) - u (n + 1) m) * u (n + 1) (m + 1) -
          (p - q + u (n - 1) m - u n (m - 1)) * u (n - 1) (m - 1)) := rfl

@[simp, grind =] theorem discreteELBSQ_apply (p q : ℝ) (u : ℤ → ℤ → ℝ) (n m : ℤ) :
    discreteELBSQ p q u n m =
      (p ^ 3 - q ^ 3) / (p - q + u n m - u (n + 1) (m - 1)) -
        (p ^ 3 - q ^ 3) / (p - q + u (n - 1) (m + 1) - u n m) -
        (p + q) * (u n (m + 1) + u n (m - 1) - u (n + 1) m - u (n - 1) m) -
        (u (n - 1) m * u n (m + 1) - u n (m - 1) * u (n + 1) m +
          p * (u n (m + 1) + u n (m - 1)) - q * (u (n + 1) m + u (n - 1) m) -
          (p - q + u n (m + 1) - u (n + 1) m) * u (n + 1) (m + 1) -
          (p - q + u (n - 1) m - u n (m - 1)) * u (n - 1) (m - 1)) := rfl

/-- Discrete Euler--Lagrange expression for the extended lattice Boussinesq Lagrangian
at `(n, m)`. -/
noncomputable def discreteELExtBSQ (c : BoussinesqCoeffs ℝ) (p q : ℝ)
    (u : ℤ → ℤ → ℝ) (n m : ℤ) : ℝ :=
  c.α₁ * discreteELTriv p q u n m +
    c.α₂ * discreteELKdV p q u n m +
    c.α₃ * discreteELBSQ p q u n m

theorem discreteELExtBSQ_def (c : BoussinesqCoeffs ℝ) (p q : ℝ)
    (u : ℤ → ℤ → ℝ) (n m : ℤ) :
    discreteELExtBSQ c p q u n m =
      c.α₁ * discreteELTriv p q u n m +
        c.α₂ * discreteELKdV p q u n m +
        c.α₃ * discreteELBSQ p q u n m := rfl

@[simp, grind =] theorem discreteELExtBSQ_apply (c : BoussinesqCoeffs ℝ) (p q : ℝ)
    (u : ℤ → ℤ → ℝ) (n m : ℤ) :
    discreteELExtBSQ c p q u n m =
      c.α₁ * discreteELTriv p q u n m +
        c.α₂ * discreteELKdV p q u n m +
        c.α₃ * discreteELBSQ p q u n m := rfl

end ComponentLagrangians

/-! ### Multidimensional discrete 2-forms, 3D cube actions, and double-zero structures -/

section MultiformStructures

/-- Quad difference expression `Γ_{pq} = p - q + x₀₁ - x₁₀`. -/
def quadDiff {K : Type*} [Ring K] (p q x₁₀ x₀₁ : K) : K :=
  p - q + x₀₁ - x₁₀

theorem quadDiff_def {K : Type*} [Ring K] (p q x₁₀ x₀₁ : K) :
    quadDiff p q x₁₀ x₀₁ = p - q + x₀₁ - x₁₀ := rfl

@[simp, grind =] theorem quadDiff_apply {K : Type*} [Ring K] (p q x₁₀ x₀₁ : K) :
    quadDiff p q x₁₀ x₀₁ = p - q + x₀₁ - x₁₀ := rfl

/-- Lattice Kadomtsev--Petviashvili (lKP) cube expression `Γ_{pqr}` on `(n, m, l)`. -/
def lkpCube {K : Type*} [Ring K] (p q r : K) (u : ℤ → ℤ → ℤ → K) (n m l : ℤ) : K :=
  quadDiff p q (u (n + 1) m l) (u n (m + 1) l) * (r + u (n + 1) (m + 1) l) +
    quadDiff q r (u n (m + 1) l) (u n m (l + 1)) * (p + u n (m + 1) (l + 1)) +
    quadDiff r p (u n m (l + 1)) (u (n + 1) m l) * (q + u (n + 1) m (l + 1))

theorem lkpCube_def {K : Type*} [Ring K] (p q r : K) (u : ℤ → ℤ → ℤ → K) (n m l : ℤ) :
    lkpCube p q r u n m l =
      quadDiff p q (u (n + 1) m l) (u n (m + 1) l) * (r + u (n + 1) (m + 1) l) +
        quadDiff q r (u n (m + 1) l) (u n m (l + 1)) * (p + u n (m + 1) (l + 1)) +
        quadDiff r p (u n m (l + 1)) (u (n + 1) m l) * (q + u (n + 1) m (l + 1)) := rfl

@[simp, grind =] theorem lkpCube_apply {K : Type*} [Ring K] (p q r : K)
    (u : ℤ → ℤ → ℤ → K) (n m l : ℤ) :
    lkpCube p q r u n m l =
      quadDiff p q (u (n + 1) m l) (u n (m + 1) l) * (r + u (n + 1) (m + 1) l) +
        quadDiff q r (u n (m + 1) l) (u n m (l + 1)) * (p + u n (m + 1) (l + 1)) +
        quadDiff r p (u n m (l + 1)) (u (n + 1) m l) * (q + u (n + 1) m (l + 1)) := rfl

/-- Three-dimensional coupled extended lattice Boussinesq system on an elementary 3-cube
`(n, m, l)` coupling `ExtBoussinesq2D` across the `(p, q)`, `(q, r)`, and `(r, p)` planes. -/
structure ExtBoussinesq3D {K : Type*} [Field K] (c : BoussinesqCoeffs K) (p q r : K)
    (u v w : ℤ → ℤ → ℤ → K) (n m l : ℤ) : Prop where
  /-- Coupled extended lBSQ equations on the `(p, q)` coordinate plane at `l`. -/
  planePQ : ExtBoussinesq2D c p q (fun n' m' ↦ u n' m' l)
    (fun n' m' ↦ v n' m' l) (fun n' m' ↦ w n' m' l) n m
  /-- Coupled extended lBSQ equations on the `(q, r)` coordinate plane at `n`. -/
  planeQR : ExtBoussinesq2D c q r (fun m' l' ↦ u n m' l')
    (fun m' l' ↦ v n m' l') (fun m' l' ↦ w n m' l') m l
  /-- Coupled extended lBSQ equations on the `(r, p)` coordinate plane at `m`. -/
  planeRP : ExtBoussinesq2D c r p (fun l' n' ↦ u n' m l')
    (fun l' n' ↦ v n' m l') (fun l' n' ↦ w n' m l') l n

theorem extBoussinesq3D_iff {K : Type*} [Field K] (c : BoussinesqCoeffs K) (p q r : K)
    (u v w : ℤ → ℤ → ℤ → K) (n m l : ℤ) :
    ExtBoussinesq3D c p q r u v w n m l ↔
      ExtBoussinesq2D c p q (fun n' m' ↦ u n' m' l)
        (fun n' m' ↦ v n' m' l) (fun n' m' ↦ w n' m' l) n m ∧
      ExtBoussinesq2D c q r (fun m' l' ↦ u n m' l')
        (fun m' l' ↦ v n m' l') (fun m' l' ↦ w n m' l') m l ∧
      ExtBoussinesq2D c r p (fun l' n' ↦ u n' m l')
        (fun l' n' ↦ v n' m l') (fun l' n' ↦ w n' m l') l n :=
  ⟨fun h ↦ ⟨h.planePQ, h.planeQR, h.planeRP⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

private theorem lagrangianExtBSQ_skew_aux (c : BoussinesqCoeffs ℝ)
    (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    lagrangianExtBSQ c q p x₀₀ x₀₁ x₁₀ x₁₁ = -lagrangianExtBSQ c p q x₀₀ x₁₀ x₀₁ x₁₁ := by
  have hlog : Real.log (q - p + x₁₀ - x₀₁) = Real.log (p - q + x₀₁ - x₁₀) := by
    rw [← Real.log_neg_eq_log]; ring_nf
  simp only [lagrangianExtBSQ_apply, lagrangianTriv_apply, lagrangianKdV_apply,
    lagrangianBSQ_apply, hlog]
  ring

/-- Multidimensional discrete Lagrangian 2-form on `ℤ^d` associated with `lagrangianExtBSQ`. -/
noncomputable def extBSQTwoForm (d : ℕ) (c : BoussinesqCoeffs ℝ) (p : Fin d → ℝ)
    (u : (Fin d → ℤ) → ℝ) : Dynamics.DiscreteTwoForm d ℝ where
  coeff i j n :=
    lagrangianExtBSQ c (p i) (p j) (u n)
      (Dynamics.shiftFwd i u n) (Dynamics.shiftFwd j u n)
      (Dynamics.shiftFwd i (Dynamics.shiftFwd j u) n)
  skew i j n := by
    rw [congrFun (Dynamics.shiftFwd_comm i j u) n, lagrangianExtBSQ_skew_aux c (p j) (p i)]

@[simp, grind =] theorem extBSQTwoForm_apply (d : ℕ) (c : BoussinesqCoeffs ℝ) (p : Fin d → ℝ)
    (u : (Fin d → ℤ) → ℝ) (i j : Fin d) (n : Fin d → ℤ) :
    (extBSQTwoForm d c p u).coeff i j n =
      lagrangianExtBSQ c (p i) (p j) (u n)
        (Dynamics.shiftFwd i u n) (Dynamics.shiftFwd j u n)
        (Dynamics.shiftFwd i (Dynamics.shiftFwd j u) n) := rfl

/-- Discrete 2-form action functional `S[u; σ] = ∑_{(n, i, j)} σ(n, i, j) L_{p_i p_j}[u](n)`
on a finitely supported integer-weighted 2-chain `σ` in `ℤ^d`. -/
noncomputable def extBSQSurfaceAction (d : ℕ) (c : BoussinesqCoeffs ℝ) (p : Fin d → ℝ)
    (u : (Fin d → ℤ) → ℝ) (σ : ((Fin d → ℤ) × Fin d × Fin d) →₀ ℤ) : ℝ :=
  σ.sum fun cell k ↦ (k : ℝ) * (extBSQTwoForm d c p u).coeff cell.2.1 cell.2.2 cell.1

theorem extBSQSurfaceAction_def (d : ℕ) (c : BoussinesqCoeffs ℝ) (p : Fin d → ℝ)
    (u : (Fin d → ℤ) → ℝ) (σ : ((Fin d → ℤ) × Fin d × Fin d) →₀ ℤ) :
    extBSQSurfaceAction d c p u σ =
      σ.sum fun cell k ↦ (k : ℝ) * (extBSQTwoForm d c p u).coeff cell.2.1 cell.2.2 cell.1 :=
  rfl

/-- Three-dimensional discrete Lagrangian 2-form for `lagrangianExtBSQ`. -/
noncomputable def extBSQTwoForm3D (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) : Dynamics.DiscreteTwoForm 3 ℝ :=
  Dynamics.multiformTwoForm3D (lagrangianExtBSQ c q r) (lagrangianExtBSQ c r p)
    (lagrangianExtBSQ c p q) u

theorem extBSQTwoForm3D_def (c : BoussinesqCoeffs ℝ) (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) :
    extBSQTwoForm3D c p q r u =
      Dynamics.multiformTwoForm3D (lagrangianExtBSQ c q r) (lagrangianExtBSQ c r p)
        (lagrangianExtBSQ c p q) u := rfl

/-- Discrete 2-form surface action on a finitely supported integer-weighted 2-chain in `ℤ^3`. -/
noncomputable def extBSQSurfaceAction3D (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (S : (ℤ × ℤ × ℤ × Fin 3) →₀ ℤ) : ℝ :=
  Dynamics.surfaceAction3D (lagrangianExtBSQ c q r) (lagrangianExtBSQ c r p)
    (lagrangianExtBSQ c p q) u S

theorem extBSQSurfaceAction3D_def (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (S : (ℤ × ℤ × ℤ × Fin 3) →₀ ℤ) :
    extBSQSurfaceAction3D c p q r u S =
      Dynamics.surfaceAction3D (lagrangianExtBSQ c q r) (lagrangianExtBSQ c r p)
        (lagrangianExtBSQ c p q) u S := rfl

/-- Elementary 3-cube action for the trivial (`N = 1`) Lagrangian. -/
noncomputable def cubeActionTriv (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : ℝ :=
  Dynamics.cubeBoxAction3D (lagrangianTriv q r) (lagrangianTriv r p)
    (lagrangianTriv p q) u n m l

theorem cubeActionTriv_def (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cubeActionTriv p q r u n m l =
      Dynamics.cubeBoxAction3D (lagrangianTriv q r) (lagrangianTriv r p)
        (lagrangianTriv p q) u n m l := rfl

/-- Elementary 3-cube action for the lattice potential KdV (`N = 2`) Lagrangian. -/
noncomputable def cubeActionKdV (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : ℝ :=
  Dynamics.cubeBoxAction3D (lagrangianKdV q r) (lagrangianKdV r p)
    (lagrangianKdV p q) u n m l

theorem cubeActionKdV_def (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cubeActionKdV p q r u n m l =
      Dynamics.cubeBoxAction3D (lagrangianKdV q r) (lagrangianKdV r p)
        (lagrangianKdV p q) u n m l := rfl

/-- Elementary 3-cube action for the pure lattice Boussinesq (`N = 3`) Lagrangian. -/
noncomputable def cubeActionBSQ (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : ℝ :=
  Dynamics.cubeBoxAction3D (lagrangianBSQ q r) (lagrangianBSQ r p)
    (lagrangianBSQ p q) u n m l

theorem cubeActionBSQ_def (p q r : ℝ) (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cubeActionBSQ p q r u n m l =
      Dynamics.cubeBoxAction3D (lagrangianBSQ q r) (lagrangianBSQ r p)
        (lagrangianBSQ p q) u n m l := rfl

/-- Elementary 3-cube action for the extended lattice Boussinesq Lagrangian. -/
noncomputable def cubeActionExtBSQ (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : ℝ :=
  Dynamics.cubeBoxAction3D (lagrangianExtBSQ c q r) (lagrangianExtBSQ c r p)
    (lagrangianExtBSQ c p q) u n m l

theorem cubeActionExtBSQ_def (c : BoussinesqCoeffs ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cubeActionExtBSQ c p q r u n m l =
      Dynamics.cubeBoxAction3D (lagrangianExtBSQ c q r) (lagrangianExtBSQ c r p)
        (lagrangianExtBSQ c p q) u n m l := rfl

/-- Elementary 3-cube action for a general `M`-level hierarchy linear combination Lagrangian. -/
def cubeActionHierarchy {M : ℕ} (α : Fin M → ℝ)
    (L : Fin M → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) : ℝ :=
  Dynamics.cubeBoxAction3D (lagrangianHierarchy α L q r) (lagrangianHierarchy α L r p)
    (lagrangianHierarchy α L p q) u n m l

theorem cubeActionHierarchy_def {M : ℕ} (α : Fin M → ℝ)
    (L : Fin M → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (n m l : ℤ) :
    cubeActionHierarchy α L p q r u n m l =
      Dynamics.cubeBoxAction3D (lagrangianHierarchy α L q r) (lagrangianHierarchy α L r p)
        (lagrangianHierarchy α L p q) u n m l := rfl

/-- Second multiform variational equation (BSQ dual relation) arising from the double-zero
factorization of `(□L)_{pqr}`. -/
def DoubleZeroDualBSQ {K : Type*} [Field K] (c : BoussinesqCoeffs K) (p q r : K)
    (u : ℤ → ℤ → ℤ → K) (n m l : ℤ) : Prop :=
  let gPQ := quadDiff p q (u (n + 1) m l) (u n (m + 1) l)
  let gQR := quadDiff q r (u n (m + 1) l) (u n m (l + 1))
  let gRP := quadDiff r p (u n m (l + 1)) (u (n + 1) m l)
  let gRP_q := quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l)
  c.α₂ + c.α₃ * u (n + 1) (m + 1) (l + 1) =
    c.α₃ * (p + q + r + u n m l) +
      (gRP / gRP_q) *
        (dispPoly c p / (gPQ * gRP) + dispPoly c q / (gQR * gPQ) + dispPoly c r / (gRP * gQR))

theorem doubleZeroDualBSQ_def {K : Type*} [Field K] (c : BoussinesqCoeffs K) (p q r : K)
    (u : ℤ → ℤ → ℤ → K) (n m l : ℤ) :
    DoubleZeroDualBSQ c p q r u n m l =
      (c.α₂ + c.α₃ * u (n + 1) (m + 1) (l + 1) =
        c.α₃ * (p + q + r + u n m l) +
          (quadDiff r p (u n m (l + 1)) (u (n + 1) m l) /
            quadDiff r p (u n (m + 1) (l + 1)) (u (n + 1) (m + 1) l)) *
            (dispPoly c p /
                (quadDiff p q (u (n + 1) m l) (u n (m + 1) l) *
                  quadDiff r p (u n m (l + 1)) (u (n + 1) m l)) +
              dispPoly c q /
                (quadDiff q r (u n (m + 1) l) (u n m (l + 1)) *
                  quadDiff p q (u (n + 1) m l) (u n (m + 1) l)) +
              dispPoly c r /
                (quadDiff r p (u n m (l + 1)) (u (n + 1) m l) *
                  quadDiff q r (u n (m + 1) l) (u n m (l + 1))))) := rfl

/-- Non-potential variable `Γ_p := Γ_{pr} = p - r + \ol{u} - \wt{u}`. -/
def gammaP {K : Type*} [Ring K] (p r : K) (u : ℤ → ℤ → ℤ → K) (n m l : ℤ) : K :=
  quadDiff p r (u (n + 1) m l) (u n m (l + 1))

theorem gammaP_def {K : Type*} [Ring K] (p r : K) (u : ℤ → ℤ → ℤ → K) (n m l : ℤ) :
    gammaP p r u n m l = p - r + u n m (l + 1) - u (n + 1) m l := rfl

@[simp, grind =] theorem gammaP_apply {K : Type*} [Ring K] (p r : K) (u : ℤ → ℤ → ℤ → K)
    (n m l : ℤ) :
    gammaP p r u n m l = p - r + u n m (l + 1) - u (n + 1) m l := rfl

/-- Non-potential variable `Γ_q := Γ_{qr} = q - r + \ol{u} - \wh{u}`. -/
def gammaQ {K : Type*} [Ring K] (q r : K) (u : ℤ → ℤ → ℤ → K) (n m l : ℤ) : K :=
  quadDiff q r (u n (m + 1) l) (u n m (l + 1))

theorem gammaQ_def {K : Type*} [Ring K] (q r : K) (u : ℤ → ℤ → ℤ → K) (n m l : ℤ) :
    gammaQ q r u n m l = q - r + u n m (l + 1) - u n (m + 1) l := rfl

@[simp, grind =] theorem gammaQ_apply {K : Type*} [Ring K] (q r : K) (u : ℤ → ℤ → ℤ → K)
    (n m l : ℤ) :
    gammaQ q r u n m l = q - r + u n m (l + 1) - u n (m + 1) l := rfl

/-- Coupled two-dimensional non-potential extended lattice Boussinesq system for
`(Γ_p, Γ_q)` at fixed `(r, l)`. -/
structure NonPotentialExtBSQ2D {K : Type*} [Field K] (c : BoussinesqCoeffs K) (p q r : K)
    (Gp Gq : ℤ → ℤ → ℤ → K) (n m l : ℤ) : Prop where
  /-- Ratio relation `\wh{Γ}_p / Γ_p = \wt{Γ}_q / Γ_q`. -/
  ratioEq : Gp n (m + 1) l / Gp n m l = Gq (n + 1) m l / Gq n m l
  /-- Difference-rational relation for `α₃ (\wh{\wh{\wt{Γ}}}_p - \wh{\wt{\wt{Γ}}}_q - Γ_p + Γ_q)`.
  -/
  diffEq :
    c.α₃ * (Gp (n + 1) (m + 2) l - Gq (n + 2) (m + 1) l - Gp n m l + Gq n m l) =
      (Gq n (m + 1) l / Gq (n + 1) (m + 1) l) *
          (dispPoly c p / (Gp n (m + 1) l * (Gq n (m + 1) l - Gp n (m + 1) l)) +
            dispPoly c q / (Gq n (m + 1) l * (Gp n (m + 1) l - Gq n (m + 1) l)) -
            dispPoly c r / (Gp n (m + 1) l * Gq n (m + 1) l)) -
        (Gp (n + 1) m l / Gp (n + 1) (m + 1) l) *
          (dispPoly c p / (Gp (n + 1) m l * (Gq (n + 1) m l - Gp (n + 1) m l)) +
            dispPoly c q / (Gq (n + 1) m l * (Gp (n + 1) m l - Gq (n + 1) m l)) -
            dispPoly c r / (Gp (n + 1) m l * Gq (n + 1) m l))

theorem nonPotentialExtBSQ2D_iff {K : Type*} [Field K] (c : BoussinesqCoeffs K) (p q r : K)
    (Gp Gq : ℤ → ℤ → ℤ → K) (n m l : ℤ) :
    NonPotentialExtBSQ2D c p q r Gp Gq n m l ↔
      (Gp n (m + 1) l / Gp n m l = Gq (n + 1) m l / Gq n m l) ∧
      (c.α₃ * (Gp (n + 1) (m + 2) l - Gq (n + 2) (m + 1) l - Gp n m l + Gq n m l) =
        (Gq n (m + 1) l / Gq (n + 1) (m + 1) l) *
            (dispPoly c p / (Gp n (m + 1) l * (Gq n (m + 1) l - Gp n (m + 1) l)) +
              dispPoly c q / (Gq n (m + 1) l * (Gp n (m + 1) l - Gq n (m + 1) l)) -
              dispPoly c r / (Gp n (m + 1) l * Gq n (m + 1) l)) -
          (Gp (n + 1) m l / Gp (n + 1) (m + 1) l) *
            (dispPoly c p / (Gp (n + 1) m l * (Gq (n + 1) m l - Gp (n + 1) m l)) +
              dispPoly c q / (Gq (n + 1) m l * (Gp (n + 1) m l - Gq (n + 1) m l)) -
              dispPoly c r / (Gp (n + 1) m l * Gq (n + 1) m l))) :=
  ⟨fun h ↦ ⟨h.ratioEq, h.diffEq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

end MultiformStructures

end Papers.arxiv_2312_12684
