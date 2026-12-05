module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Etl, Mauro Ballicchia, Mihail
   Nedjalkov, Josef Weinbub, "Wigner transport in linear electromagnetic fields",
   arXiv:2310.08376 (v1), https://arxiv.org/abs/2310.08376, DOI:
   https://doi.org/10.1088/1751-8121/ad29a8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Gauge-Invariant Wigner Transport in Linear Electromagnetic Fields

This module defines the shared mathematical objects of Clemens Etl, Mauro Ballicchia, Mihail
Nedjalkov, and Josef Weinbub, *Wigner transport in linear electromagnetic fields*
(`arXiv:2310.08376v1`, Sections 1–2.2 and Appendix A):

* Pure-state density matrix, three-dimensional Weyl transform, Wigner potential, and scalar
  potential (`pureStateDensityMatrix`, `weylTransform`, `wignerPotential`, `scalarPotential`).
* Coordinate gradient and curl operators, electromagnetic gauge transformations, electric and
  magnetic fields from potentials, Bloch–Houston vs. Wannier–Stark gauge potentials, kinetic
  momentum, the gauge-invariant Weyl–Stratonovich transform, and coherence-length momentum
  discretization (`spatialGrad`, `spatialCurl`, `gaugeTransformVecPot`, `gaugeTransformScalarPot`,
  `electricField`, `magneticField`, `blochHoustonGaugeChi`, `kineticMomentum`,
  `weylStratonovichTransform`, `gaugeTransformDensityMatrix`, `coherenceMomentumStep`,
  `discreteCoherenceMomentum`).
* Two-dimensional linear electromagnetic fields, planar Lorentz force, genuine differential
  Liouville and third-order magnetic-gradient quantum operators, and the gauge-invariant Wigner PDE
  (`planarPos3D`, `linearMagneticField3D`, `linearElectricField3D`, `linearElectricField2D`,
  `linearLorentzForce2D`, `liouvilleOperator`, `mixedPartialPy2X`, `mixedPartialPxPyY`,
  `quantumMagneticOperator`, `IsLinearWignerPDESolutionOn`).
* Backward and forward Newtonian integral trajectories, bundled phase-space flows, Liouville volume
  preservation, damped integral form, and the 15-point central finite-difference phase-space
  stencil (`IsBackwardNewtonianTrajectory`, `IsForwardNewtonianTrajectory`, `NewtonianPhaseFlow`,
  `IsVolumePreservingFlow`, `bwFlow`, `fwFlow`, `dampedWignerIntegralRHS`,
  `dampedWignerIntegralRHSConst`, `wignerDampingGamma`, `centralDiffPy2X`, `centralDiffPxPyY`,
  `stencil1D`, `stencilGrid2D`, `stencilPairs`, `wignerStencilAlphaInt`, `wignerStencilAlpha`,
  `phaseShift1D`, `IsFiniteDiffWignerPDESolutionOn`).

## Main declarations

* `Papers.arxiv_2310_08376.pureStateDensityMatrix`, `Papers.arxiv_2310_08376.weylTransform`,
  `Papers.arxiv_2310_08376.wignerPotential`, `Papers.arxiv_2310_08376.weylStratonovichTransform`
* `Papers.arxiv_2310_08376.spatialGrad`, `Papers.arxiv_2310_08376.spatialCurl`,
  `Papers.arxiv_2310_08376.electricField`, `Papers.arxiv_2310_08376.magneticField`,
  `Papers.arxiv_2310_08376.gaugeTransformVecPot`,
  `Papers.arxiv_2310_08376.gaugeTransformScalarPot`, `Papers.arxiv_2310_08376.kineticMomentum`
* `Papers.arxiv_2310_08376.linearLorentzForce2D`, `Papers.arxiv_2310_08376.liouvilleOperator`,
  `Papers.arxiv_2310_08376.mixedPartialPy2X`, `Papers.arxiv_2310_08376.mixedPartialPxPyY`,
  `Papers.arxiv_2310_08376.quantumMagneticOperator`,
  `Papers.arxiv_2310_08376.IsLinearWignerPDESolutionOn`,
  `Papers.arxiv_2310_08376.linearPlanarHamiltonian`
* `Papers.arxiv_2310_08376.IsBackwardNewtonianTrajectory`,
  `Papers.arxiv_2310_08376.IsForwardNewtonianTrajectory`,
  `Papers.arxiv_2310_08376.NewtonianPhaseFlow`, `Papers.arxiv_2310_08376.IsVolumePreservingFlow`
* `Papers.arxiv_2310_08376.dampedWignerIntegralRHS`,
  `Papers.arxiv_2310_08376.wignerDampingGamma`, `Papers.arxiv_2310_08376.centralDiffPy2X`,
  `Papers.arxiv_2310_08376.centralDiffPxPyY`, `Papers.arxiv_2310_08376.wignerStencilAlpha`,
  `Papers.arxiv_2310_08376.IsFiniteDiffWignerPDESolutionOn`

## Source correspondence

* `\label{wf}`, Eq. (3), `\label{linWigEqu}` (Section 1, lines 250–307 of
  `arXiv:2310.08376v1`).
* `\label{Newton1}`, `\label{eq:kernel}`
  (Sections 2.1–2.2 and Appendix A, lines 398–455, 970–989 of `arXiv:2310.08376v1`).

## Formalization notes

None — see `Papers/arxiv_2310_08376/README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2310_08376

/-! ### Standard Wigner theory and electromagnetic gauge potentials (Section 1) -/

/-- Pure-state position-space density matrix `ρ(x, y) = ψ(x) ψ*(y)` associated with a
three-dimensional wave function `ψ : (Fin 3 → ℝ) → ℂ`. -/
def pureStateDensityMatrix (ψ : (Fin 3 → ℝ) → ℂ) (x y : Fin 3 → ℝ) : ℂ :=
  ψ x * starRingEnd ℂ (ψ y)

@[simp, grind =]
theorem pureStateDensityMatrix_apply (ψ : (Fin 3 → ℝ) → ℂ) (x y : Fin 3 → ℝ) :
    pureStateDensityMatrix ψ x y = ψ x * starRingEnd ℂ (ψ y) := by rfl

/-- Standard three-dimensional Weyl transform mapping a position-space density
matrix `ρ` to the phase-space Wigner function `f_w(p, x)`:
`f_w(p, x) = ∫ (2πħ)⁻³ e^{-i (s · p) / ħ} ρ(x + s/2, x - s/2) ds`. -/
noncomputable def weylTransform (hbar : ℝ)
    (ρ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ) (p x : Fin 3 → ℝ) : ℂ :=
  ∫ s : Fin 3 → ℝ,
    ((1 / (2 * Real.pi * hbar) ^ 3 : ℝ) : ℂ) *
      Complex.exp (-Complex.I / (hbar : ℂ) * ((dotProduct s p : ℝ) : ℂ)) *
      ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2)

theorem weylTransform_def (hbar : ℝ)
    (ρ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ) (p x : Fin 3 → ℝ) :
    weylTransform hbar ρ p x =
      ∫ s : Fin 3 → ℝ,
        ((1 / (2 * Real.pi * hbar) ^ 3 : ℝ) : ℂ) *
          Complex.exp (-Complex.I / (hbar : ℂ) * ((dotProduct s p : ℝ) : ℂ)) *
          ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2) := by rfl

/-- Standard three-dimensional Wigner potential associated with potential energy `V`:
`V_w(p, x) = (2πħ)⁻³ ∫ (iħ)⁻¹ e^{-i (s · p) / ħ} [V(x + s/2) - V(x - s/2)] ds`. -/
noncomputable def wignerPotential (hbar : ℝ)
    (V : (Fin 3 → ℝ) → ℝ) (p x : Fin 3 → ℝ) : ℂ :=
  ((1 / (2 * Real.pi * hbar) ^ 3 : ℝ) : ℂ) *
    ∫ s : Fin 3 → ℝ,
      (1 / (Complex.I * (hbar : ℂ))) *
        Complex.exp (-Complex.I / (hbar : ℂ) * ((dotProduct s p : ℝ) : ℂ)) *
        ((V (fun i ↦ x i + s i / 2) - V (fun i ↦ x i - s i / 2) : ℝ) : ℂ)

theorem wignerPotential_def (hbar : ℝ)
    (V : (Fin 3 → ℝ) → ℝ) (p x : Fin 3 → ℝ) :
    wignerPotential hbar V p x =
      ((1 / (2 * Real.pi * hbar) ^ 3 : ℝ) : ℂ) *
        ∫ s : Fin 3 → ℝ,
          (1 / (Complex.I * (hbar : ℂ))) *
            Complex.exp (-Complex.I / (hbar : ℂ) * ((dotProduct s p : ℝ) : ℂ)) *
            ((V (fun i ↦ x i + s i / 2) - V (fun i ↦ x i - s i / 2) : ℝ) : ℂ) := by rfl

/-- Electrostatic scalar potential `φ(x) = V(x) / e` associated with potential energy `V` and
particle charge `e`. -/
noncomputable def scalarPotential (e : ℝ) (V : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  V x / e

@[simp, grind =]
theorem scalarPotential_apply (e : ℝ) (V : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    scalarPotential e V x = V x / e := by rfl

/-- Coordinate gradient `∇f(x)_i = ∂_{x_i} f(x)` of a scalar function `f : (Fin 3 → ℝ) → ℝ`. -/
noncomputable def spatialGrad (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ deriv (fun yᵢ ↦ f (Function.update x i yᵢ)) (x i)

theorem spatialGrad_def (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    spatialGrad f x = fun i ↦ deriv (fun yᵢ ↦ f (Function.update x i yᵢ)) (x i) := by rfl

@[simp, grind =]
theorem spatialGrad_apply (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    spatialGrad f x i = deriv (fun yᵢ ↦ f (Function.update x i yᵢ)) (x i) := by rfl

/-- Three-dimensional spatial curl `(∇ × A)(x)` of a vector field
`A : (Fin 3 → ℝ) → (Fin 3 → ℝ)`. -/
noncomputable def spatialCurl (A : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![deriv (fun y₁ ↦ A (Function.update x 1 y₁) 2) (x 1) -
      deriv (fun y₂ ↦ A (Function.update x 2 y₂) 1) (x 2),
    deriv (fun y₂ ↦ A (Function.update x 2 y₂) 0) (x 2) -
      deriv (fun y₀ ↦ A (Function.update x 0 y₀) 2) (x 0),
    deriv (fun y₀ ↦ A (Function.update x 0 y₀) 1) (x 0) -
      deriv (fun y₁ ↦ A (Function.update x 1 y₁) 0) (x 1)]

theorem spatialCurl_def (A : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    spatialCurl A x =
      ![deriv (fun y₁ ↦ A (Function.update x 1 y₁) 2) (x 1) -
          deriv (fun y₂ ↦ A (Function.update x 2 y₂) 1) (x 2),
        deriv (fun y₂ ↦ A (Function.update x 2 y₂) 0) (x 2) -
          deriv (fun y₀ ↦ A (Function.update x 0 y₀) 2) (x 0),
        deriv (fun y₀ ↦ A (Function.update x 0 y₀) 1) (x 0) -
          deriv (fun y₁ ↦ A (Function.update x 1 y₁) 0) (x 1)] := by rfl

@[simp, grind =]
theorem spatialCurl_zero (A : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    spatialCurl A x 0 =
      deriv (fun y₁ ↦ A (Function.update x 1 y₁) 2) (x 1) -
        deriv (fun y₂ ↦ A (Function.update x 2 y₂) 1) (x 2) := by rfl

@[simp, grind =]
theorem spatialCurl_one (A : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    spatialCurl A x 1 =
      deriv (fun y₂ ↦ A (Function.update x 2 y₂) 0) (x 2) -
        deriv (fun y₀ ↦ A (Function.update x 0 y₀) 2) (x 0) := by rfl

@[simp, grind =]
theorem spatialCurl_two (A : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    spatialCurl A x 2 =
      deriv (fun y₀ ↦ A (Function.update x 0 y₀) 1) (x 0) -
        deriv (fun y₁ ↦ A (Function.update x 1 y₁) 0) (x 1) := by rfl

/-- Gauge-transformed vector potential `A'(t, x) = A(t, x) + ∇χ(t, x)` generated by a spacetime
gauge function `χ : ℝ → (Fin 3 → ℝ) → ℝ`. -/
noncomputable def gaugeTransformVecPot (A : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (χ : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ A t x i + spatialGrad (χ t) x i

theorem gaugeTransformVecPot_def (A : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (χ : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    gaugeTransformVecPot A χ t x = fun i ↦ A t x i + spatialGrad (χ t) x i := by rfl

@[simp, grind =]
theorem gaugeTransformVecPot_apply (A : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (χ : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    gaugeTransformVecPot A χ t x i = A t x i + spatialGrad (χ t) x i := by rfl

/-- Gauge-transformed scalar potential `φ'(t, x) = φ(t, x) - ∂χ/∂t(t, x)` generated by a spacetime
gauge function `χ : ℝ → (Fin 3 → ℝ) → ℝ`. -/
noncomputable def gaugeTransformScalarPot (φ χ : ℝ → (Fin 3 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  φ t x - deriv (fun s ↦ χ s x) t

@[simp, grind =]
theorem gaugeTransformScalarPot_apply (φ χ : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    gaugeTransformScalarPot φ χ t x = φ t x - deriv (fun s ↦ χ s x) t := by rfl

/-- Electric field `E(t, x) = -∇φ(t, x) - ∂A/∂t(t, x)` generated by scalar potential `φ` and vector
potential `A`. -/
noncomputable def electricField (φ : ℝ → (Fin 3 → ℝ) → ℝ)
    (A : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ -spatialGrad (φ t) x i - deriv (fun s ↦ A s x i) t

theorem electricField_def (φ : ℝ → (Fin 3 → ℝ) → ℝ)
    (A : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (t : ℝ) (x : Fin 3 → ℝ) :
    electricField φ A t x = fun i ↦ -spatialGrad (φ t) x i - deriv (fun s ↦ A s x i) t := by rfl

@[simp, grind =]
theorem electricField_apply (φ : ℝ → (Fin 3 → ℝ) → ℝ)
    (A : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    electricField φ A t x i = -spatialGrad (φ t) x i - deriv (fun s ↦ A s x i) t := by rfl

/-- Magnetic field `B(t, x) = (∇ × A)(t, x)` generated by vector potential `A`. -/
noncomputable def magneticField (A : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  spatialCurl (A t) x

theorem magneticField_def (A : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (t : ℝ) (x : Fin 3 → ℝ) :
    magneticField A t x = spatialCurl (A t) x := by rfl

@[simp, grind =]
theorem magneticField_apply (A : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    magneticField A t x i = spatialCurl (A t) x i := by rfl

/-- Gauge function `χ(t, x) = -(E₀ · x) t` linking the Wannier–Stark scalar-potential gauge
`(A = 0, φ = -E₀ · x)` and the Houston accelerated-Bloch vector-potential gauge
`(A = -E₀ t, φ = 0)` for a uniform electric field `E₀` (Section 1, lines 269–271). -/
def blochHoustonGaugeChi (E₀ : Fin 3 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  -(dotProduct E₀ x) * t

@[simp, grind =]
theorem blochHoustonGaugeChi_apply (E₀ : Fin 3 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    blochHoustonGaugeChi E₀ t x = -(dotProduct E₀ x) * t := by rfl

/-- Vector potential `A(t, x) = -E₀ t` in the Houston (accelerated Bloch state) gauge. -/
def houstonVecPot (E₀ : Fin 3 → ℝ) (t : ℝ) (_x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ -E₀ i * t

theorem houstonVecPot_def (E₀ : Fin 3 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    houstonVecPot E₀ t x = fun i ↦ -E₀ i * t := by rfl

@[simp, grind =]
theorem houstonVecPot_apply (E₀ : Fin 3 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    houstonVecPot E₀ t x i = -E₀ i * t := by rfl

/-- Scalar potential `φ(t, x) = 0` in the Houston (accelerated Bloch state) gauge. -/
def houstonScalarPot (_t : ℝ) (_x : Fin 3 → ℝ) : ℝ := 0

@[simp, grind =]
theorem houstonScalarPot_apply (t : ℝ) (x : Fin 3 → ℝ) : houstonScalarPot t x = 0 := by rfl

/-- Vector potential `A(t, x) = 0` in the Wannier–Stark (scalar-potential) gauge. -/
def wannierStarkVecPot (_t : ℝ) (_x : Fin 3 → ℝ) : Fin 3 → ℝ := 0

theorem wannierStarkVecPot_def (t : ℝ) (x : Fin 3 → ℝ) : wannierStarkVecPot t x = 0 := by rfl

@[simp, grind =]
theorem wannierStarkVecPot_apply (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    wannierStarkVecPot t x i = 0 := by rfl

/-- Scalar potential `φ(t, x) = -E₀ · x` in the Wannier–Stark (scalar-potential) gauge. -/
def wannierStarkScalarPot (E₀ : Fin 3 → ℝ) (_t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  -(dotProduct E₀ x)

@[simp, grind =]
theorem wannierStarkScalarPot_apply (E₀ : Fin 3 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    wannierStarkScalarPot E₀ t x = -(dotProduct E₀ x) := by rfl

/-- Kinetic (mechanical) momentum `P = p - e A(x)` for a particle of charge `e` in a vector
potential `A` (Section 1, line 274). -/
def kineticMomentum (e : ℝ) (A : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (p x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ p i - e * A x i

theorem kineticMomentum_def (e : ℝ) (A : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (p x : Fin 3 → ℝ) :
    kineticMomentum e A p x = fun i ↦ p i - e * A x i := by rfl

@[simp, grind =]
theorem kineticMomentum_apply (e : ℝ) (A : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (p x : Fin 3 → ℝ) (i : Fin 3) :
    kineticMomentum e A p x i = p i - e * A x i := by rfl

/-- Three-dimensional Weyl–Stratonovich transform (Eq. 3, line 279) mapping a density matrix `ρ` in
the presence of a vector potential `A` to the gauge-invariant Wigner function `f_w(P, x)` in terms
of kinetic momentum `P`:
`f_w(P, x) = ∫ (2πħ)⁻³ exp(-(i/ħ) s · [P + (e/2) ∫_{-1}^1 A(x + s τ / 2) dτ])`
`  * ρ(x + s/2, x - s/2) ds`. -/
noncomputable def weylStratonovichTransform (hbar e : ℝ)
    (A : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ρ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ) (P x : Fin 3 → ℝ) : ℂ :=
  ∫ s : Fin 3 → ℝ,
    ((1 / (2 * Real.pi * hbar) ^ 3 : ℝ) : ℂ) *
      Complex.exp (-Complex.I / (hbar : ℂ) *
        ((dotProduct s P +
          (e / 2) * ∫ τ in (-1 : ℝ)..1,
            dotProduct s (A (fun i ↦ x i + s i * τ / 2)) : ℝ) : ℂ)) *
      ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2)

theorem weylStratonovichTransform_def (hbar e : ℝ)
    (A : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ρ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ) (P x : Fin 3 → ℝ) :
    weylStratonovichTransform hbar e A ρ P x =
      ∫ s : Fin 3 → ℝ,
        ((1 / (2 * Real.pi * hbar) ^ 3 : ℝ) : ℂ) *
          Complex.exp (-Complex.I / (hbar : ℂ) *
            ((dotProduct s P +
              (e / 2) * ∫ τ in (-1 : ℝ)..1,
                dotProduct s (A (fun i ↦ x i + s i * τ / 2)) : ℝ) : ℂ)) *
          ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2) := by rfl

/-- Density-matrix gauge transformation `ρ'(x, y) = e^{i e (χ(x) - χ(y)) / ħ} ρ(x, y)` induced by
the local `U(1)` wave-function phase change `ψ'(x) = e^{i e χ(x) / ħ} ψ(x)`. -/
noncomputable def gaugeTransformDensityMatrix (hbar e : ℝ)
    (χ : (Fin 3 → ℝ) → ℝ) (ρ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ)
    (x y : Fin 3 → ℝ) : ℂ :=
  Complex.exp (Complex.I * (e : ℂ) / (hbar : ℂ) * ((χ x - χ y : ℝ) : ℂ)) * ρ x y

@[simp, grind =]
theorem gaugeTransformDensityMatrix_apply (hbar e : ℝ)
    (χ : (Fin 3 → ℝ) → ℝ) (ρ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ) (x y : Fin 3 → ℝ) :
    gaugeTransformDensityMatrix hbar e χ ρ x y =
      Complex.exp (Complex.I * (e : ℂ) / (hbar : ℂ) * ((χ x - χ y : ℝ) : ℂ)) * ρ x y := by rfl

/-- Momentum grid spacing `ΔP = 2πħ / L` on a spatially bounded coherence domain `(-L/2, L/2)` with
coherence length `L` (Section 1, line 283). -/
noncomputable def coherenceMomentumStep (hbar L : ℝ) : ℝ :=
  2 * Real.pi * hbar / L

@[simp, grind =]
theorem coherenceMomentumStep_apply (hbar L : ℝ) :
    coherenceMomentumStep hbar L = 2 * Real.pi * hbar / L := by rfl

/-- Discrete two-dimensional kinetic momentum lattice point `P_m = m ΔP` (`m ∈ ℤ × ℤ`) for
coherence length `L` (Section 1, line 283). -/
noncomputable def discreteCoherenceMomentum (hbar L : ℝ) (m : Fin 2 → ℤ) : Fin 2 → ℝ :=
  fun i ↦ (m i : ℝ) * coherenceMomentumStep hbar L

@[simp, grind =]
theorem discreteCoherenceMomentum_apply (hbar L : ℝ) (m : Fin 2 → ℤ) (i : Fin 2) :
    discreteCoherenceMomentum hbar L m i = (m i : ℝ) * coherenceMomentumStep hbar L := by rfl

/-! ### Two-dimensional linear electromagnetic fields and gauge-invariant Wigner PDE (Section 1) -/

/-- Embedding `x = (x₀, x₁) ↦ (x₀, x₁, 0)^T` of the two-dimensional transport plane into `ℝ³`. -/
def planarPos3D (x : Fin 2 → ℝ) : Fin 3 → ℝ := ![x 0, x 1, 0]

theorem planarPos3D_def (x : Fin 2 → ℝ) : planarPos3D x = ![x 0, x 1, 0] := by rfl

@[simp, grind =] theorem planarPos3D_zero (x : Fin 2 → ℝ) : planarPos3D x 0 = x 0 := by rfl
@[simp, grind =] theorem planarPos3D_one (x : Fin 2 → ℝ) : planarPos3D x 1 = x 1 := by rfl
@[simp, grind =] theorem planarPos3D_two (x : Fin 2 → ℝ) : planarPos3D x 2 = 0 := by rfl

/-- Linear perpendicular magnetic field `B(y) = (0, 0, B₀ + B₁ y)^T` on the transport plane. -/
def linearMagneticField3D (B₀ B₁ : ℝ) (x : Fin 2 → ℝ) : Fin 3 → ℝ := ![0, 0, B₀ + B₁ * x 1]

theorem linearMagneticField3D_def (B₀ B₁ : ℝ) (x : Fin 2 → ℝ) :
    linearMagneticField3D B₀ B₁ x = ![0, 0, B₀ + B₁ * x 1] := by rfl

@[simp, grind =]
theorem linearMagneticField3D_zero (B₀ B₁ : ℝ) (x : Fin 2 → ℝ) :
    linearMagneticField3D B₀ B₁ x 0 = 0 := by rfl

@[simp, grind =]
theorem linearMagneticField3D_one (B₀ B₁ : ℝ) (x : Fin 2 → ℝ) :
    linearMagneticField3D B₀ B₁ x 1 = 0 := by rfl

@[simp, grind =]
theorem linearMagneticField3D_two (B₀ B₁ : ℝ) (x : Fin 2 → ℝ) :
    linearMagneticField3D B₀ B₁ x 2 = B₀ + B₁ * x 1 := by rfl

/-- Linear in-plane electric field `E(x, y) = (E_x x, E_y y, 0)^T` in `ℝ³`. -/
def linearElectricField3D (E_x E_y : ℝ) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![E_x * x 0, E_y * x 1, 0]

theorem linearElectricField3D_def (E_x E_y : ℝ) (x : Fin 2 → ℝ) :
    linearElectricField3D E_x E_y x = ![E_x * x 0, E_y * x 1, 0] := by rfl

@[simp, grind =]
theorem linearElectricField3D_zero (E_x E_y : ℝ) (x : Fin 2 → ℝ) :
    linearElectricField3D E_x E_y x 0 = E_x * x 0 := by rfl

@[simp, grind =]
theorem linearElectricField3D_one (E_x E_y : ℝ) (x : Fin 2 → ℝ) :
    linearElectricField3D E_x E_y x 1 = E_y * x 1 := by rfl

@[simp, grind =]
theorem linearElectricField3D_two (E_x E_y : ℝ) (x : Fin 2 → ℝ) :
    linearElectricField3D E_x E_y x 2 = 0 := by rfl

/-- Two-dimensional in-plane linear electric field `E(x, y) = (E_x x, E_y y)^T`. -/
def linearElectricField2D (E_x E_y : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![E_x * x 0, E_y * x 1]

theorem linearElectricField2D_def (E_x E_y : ℝ) (x : Fin 2 → ℝ) :
    linearElectricField2D E_x E_y x = ![E_x * x 0, E_y * x 1] := by rfl

@[simp, grind =]
theorem linearElectricField2D_zero (E_x E_y : ℝ) (x : Fin 2 → ℝ) :
    linearElectricField2D E_x E_y x 0 = E_x * x 0 := by rfl

@[simp, grind =]
theorem linearElectricField2D_one (E_x E_y : ℝ) (x : Fin 2 → ℝ) :
    linearElectricField2D E_x E_y x 1 = E_y * x 1 := by rfl

/-- Two-dimensional planar Lorentz force `F(p, x) = e [E(x, y) + p × B(y) / m]` acting on an
electron of charge `e` and mass `m` in the linear electromagnetic field `(E_x x, E_y y, 0)` and
`(0, 0, B₀ + B₁ y)` (Section 1, line 308). -/
noncomputable def linearLorentzForce2D (e m B₀ B₁ E_x E_y : ℝ)
    (p x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![e * (E_x * x 0 + p 1 * (B₀ + B₁ * x 1) / m),
    e * (E_y * x 1 - p 0 * (B₀ + B₁ * x 1) / m)]

theorem linearLorentzForce2D_def (e m B₀ B₁ E_x E_y : ℝ) (p x : Fin 2 → ℝ) :
    linearLorentzForce2D e m B₀ B₁ E_x E_y p x =
      ![e * (E_x * x 0 + p 1 * (B₀ + B₁ * x 1) / m),
        e * (E_y * x 1 - p 0 * (B₀ + B₁ * x 1) / m)] := by rfl

@[simp, grind =]
theorem linearLorentzForce2D_zero (e m B₀ B₁ E_x E_y : ℝ) (p x : Fin 2 → ℝ) :
    linearLorentzForce2D e m B₀ B₁ E_x E_y p x 0 =
      e * (E_x * x 0 + p 1 * (B₀ + B₁ * x 1) / m) := by rfl

@[simp, grind =]
theorem linearLorentzForce2D_one (e m B₀ B₁ E_x E_y : ℝ) (p x : Fin 2 → ℝ) :
    linearLorentzForce2D e m B₀ B₁ E_x E_y p x 1 =
      e * (E_y * x 1 - p 0 * (B₀ + B₁ * x 1) / m) := by rfl

/-- Two-dimensional Liouville transport differential operator (left-hand side of
`\label{linWigEqu}`, lines 291–297):
`(∂_t + (p / m) · ∂_x + F(p, x) · ∂_p) f_w(p, x, t)`. -/
noncomputable def liouvilleOperator (m : ℝ)
    (F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ)
    (p x : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ fw p x s) t +
    ∑ i : Fin 2, (p i / m) * deriv (fun xᵢ ↦ fw p (Function.update x i xᵢ) t) (x i) +
    ∑ i : Fin 2, F p x i * deriv (fun pᵢ ↦ fw (Function.update p i pᵢ) x t) (p i)

theorem liouvilleOperator_def (m : ℝ)
    (F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ) (p x : Fin 2 → ℝ) (t : ℝ) :
    liouvilleOperator m F fw p x t =
      deriv (fun s ↦ fw p x s) t +
        ∑ i : Fin 2, (p i / m) * deriv (fun xᵢ ↦ fw p (Function.update x i xᵢ) t) (x i) +
        ∑ i : Fin 2, F p x i * deriv (fun pᵢ ↦ fw (Function.update p i pᵢ) x t) (p i) := by rfl

/-- Third-order mixed partial derivative `(∂² / ∂p_y²)(∂ / ∂x) f(p, x)` appearing in
`\label{linWigEqu}` (lines 301–302). -/
noncomputable def mixedPartialPy2X
    (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (p x : Fin 2 → ℝ) : ℝ :=
  deriv (fun p₁ ↦ deriv (fun p₁' ↦
    deriv (fun x₀ ↦ f (Function.update p 1 p₁') (Function.update x 0 x₀)) (x 0)) p₁) (p 1)

theorem mixedPartialPy2X_def (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (p x : Fin 2 → ℝ) :
    mixedPartialPy2X f p x =
      deriv (fun p₁ ↦ deriv (fun p₁' ↦
        deriv (fun x₀ ↦ f (Function.update p 1 p₁') (Function.update x 0 x₀)) (x 0)) p₁) (p 1) := by
  rfl

/-- Third-order mixed partial derivative `(∂ / ∂p_x)(∂ / ∂p_y)(∂ / ∂y) f(p, x)` appearing in
`\label{linWigEqu}` (lines 304–305). -/
noncomputable def mixedPartialPxPyY
    (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (p x : Fin 2 → ℝ) : ℝ :=
  deriv (fun p₀ ↦ deriv (fun p₁ ↦
    deriv (fun x₁ ↦ f (Function.update (Function.update p 0 p₀) 1 p₁)
      (Function.update x 1 x₁)) (x 1)) (p 1)) (p 0)

theorem mixedPartialPxPyY_def (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (p x : Fin 2 → ℝ) :
    mixedPartialPxPyY f p x =
      deriv (fun p₀ ↦ deriv (fun p₁ ↦
        deriv (fun x₁ ↦ f (Function.update (Function.update p 0 p₀) 1 p₁)
          (Function.update x 1 x₁)) (x 1)) (p 1)) (p 0) := by rfl

/-- Third-order magnetic-gradient quantum differential operator (right-hand side of
`\label{linWigEqu}`, lines 299–305):
`(B₁ ħ² / m) (e / 12) ((∂² / ∂p_y²)(∂ / ∂x) - (∂ / ∂p_x)(∂ / ∂p_y)(∂ / ∂y)) f(p, x)`. -/
noncomputable def quantumMagneticOperator (B₁ hbar m e : ℝ)
    (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (p x : Fin 2 → ℝ) : ℝ :=
  (B₁ * hbar ^ 2 / m) * (e / 12) * (mixedPartialPy2X f p x - mixedPartialPxPyY f p x)

theorem quantumMagneticOperator_def (B₁ hbar m e : ℝ)
    (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (p x : Fin 2 → ℝ) :
    quantumMagneticOperator B₁ hbar m e f p x =
      (B₁ * hbar ^ 2 / m) * (e / 12) * (mixedPartialPy2X f p x - mixedPartialPxPyY f p x) := by rfl

/-- Pointwise PDE predicate for the two-dimensional linear-field gauge-invariant Wigner transport
equation (`\label{linWigEqu}`, Eq. 4) on a time set `I ⊆ ℝ`, requiring nonzero particle mass
`m ≠ 0`. -/
def IsLinearWignerPDESolutionOn (e m B₀ B₁ E_x E_y hbar : ℝ)
    (fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ) (I : Set ℝ) : Prop :=
  m ≠ 0 ∧
    ∀ τ ∈ I, ∀ p x : Fin 2 → ℝ,
      liouvilleOperator m (linearLorentzForce2D e m B₀ B₁ E_x E_y) fw p x τ =
        quantumMagneticOperator B₁ hbar m e (fun q y ↦ fw q y τ) p x

theorem isLinearWignerPDESolutionOn_iff {e m B₀ B₁ E_x E_y hbar : ℝ}
    {fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ} {I : Set ℝ} :
    IsLinearWignerPDESolutionOn e m B₀ B₁ E_x E_y hbar fw I ↔
      m ≠ 0 ∧
        ∀ τ ∈ I, ∀ p x : Fin 2 → ℝ,
          liouvilleOperator m (linearLorentzForce2D e m B₀ B₁ E_x E_y) fw p x τ =
            quantumMagneticOperator B₁ hbar m e (fun q y ↦ fw q y τ) p x := by rfl

theorem IsLinearWignerPDESolutionOn.m_ne_zero {e m B₀ B₁ E_x E_y hbar : ℝ}
    {fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : IsLinearWignerPDESolutionOn e m B₀ B₁ E_x E_y hbar fw I) : m ≠ 0 := h.1

/-! ### Newtonian trajectories, phase-space flows, and 15-point stencil (Sections 2.1–2.2) -/

/-- Backward integral equations of motion for a particle of
mass `m` in a two-dimensional force field `F`, initialized at `(p, x)` at reference time `t`. -/
def IsBackwardNewtonianTrajectory (m : ℝ)
    (F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (p x : Fin 2 → ℝ) (t : ℝ) (P X : ℝ → (Fin 2 → ℝ)) : Prop :=
  (∀ t' i, X t' i = x i - ∫ τ in t'..t, P τ i / m) ∧
    (∀ t' i, P t' i = p i - ∫ τ in t'..t, F (P τ) (X τ) i)

@[simp, grind =]
theorem isBackwardNewtonianTrajectory_iff {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {p x : Fin 2 → ℝ} {t : ℝ} {P X : ℝ → (Fin 2 → ℝ)} :
    IsBackwardNewtonianTrajectory m F p x t P X ↔
      (∀ t' i, X t' i = x i - ∫ τ in t'..t, P τ i / m) ∧
        (∀ t' i, P t' i = p i - ∫ τ in t'..t, F (P τ) (X τ) i) := by rfl

/-- Forward integral equations of motion for a particle of mass `m` in a
two-dimensional force field `F`, initialized at `(p', x')` at reference time `t'`. -/
def IsForwardNewtonianTrajectory (m : ℝ)
    (F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (p' x' : Fin 2 → ℝ) (t' : ℝ) (P' X' : ℝ → (Fin 2 → ℝ)) : Prop :=
  (∀ t i, X' t i = x' i + ∫ τ in t'..t, P' τ i / m) ∧
    (∀ t i, P' t i = p' i + ∫ τ in t'..t, F (P' τ) (X' τ) i)

@[simp, grind =]
theorem isForwardNewtonianTrajectory_iff {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {p' x' : Fin 2 → ℝ} {t' : ℝ} {P' X' : ℝ → (Fin 2 → ℝ)} :
    IsForwardNewtonianTrajectory m F p' x' t' P' X' ↔
      (∀ t i, X' t i = x' i + ∫ τ in t'..t, P' τ i / m) ∧
        (∀ t i, P' t i = p' i + ∫ τ in t'..t, F (P' τ) (X' τ) i) := by rfl

/-- Bundled two-parameter phase-space flow `flow τ t (p, x) = (p(τ; p, x, t), x(τ; p, x, t))`
for a particle of mass `m` governed by force field `F`, satisfying the groupoid evolution laws and
Newton's integral equations of motion. -/
@[ext]
structure NewtonianPhaseFlow (m : ℝ)
    (F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) where
  /-- Evolution map sending `(p, x)` initialized at time `t` to its state at time `τ`. -/
  flow : ℝ → ℝ → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ))
  /-- Identity evolution law at equal times. -/
  flow_self : ∀ t z, flow t t z = z
  /-- Groupoid composition law across intermediate times. -/
  flow_trans : ∀ t₂ t₁ t₀ z, flow t₂ t₁ (flow t₁ t₀ z) = flow t₂ t₀ z
  /-- Every trajectory generated by `flow` satisfies the backward Newtonian integral equations. -/
  isBackward_flow : ∀ t z,
    IsBackwardNewtonianTrajectory m F z.1 z.2 t
      (fun τ ↦ (flow τ t z).1) (fun τ ↦ (flow τ t z).2)

/-- Phase-space bijection induced by `Φ.flow t₁ t₀` with inverse `Φ.flow t₀ t₁`. -/
def NewtonianPhaseFlow.flowEquiv {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (t₁ t₀ : ℝ) :
    ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) where
  toFun := Φ.flow t₁ t₀
  invFun := Φ.flow t₀ t₁
  left_inv z := by rw [Φ.flow_trans, Φ.flow_self]
  right_inv z := by rw [Φ.flow_trans, Φ.flow_self]

@[simp, grind =]
theorem NewtonianPhaseFlow.flowEquiv_apply {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (t₁ t₀ : ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    Φ.flowEquiv t₁ t₀ z = Φ.flow t₁ t₀ z := by rfl

@[simp, grind =]
theorem NewtonianPhaseFlow.flowEquiv_symm_apply {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (t₁ t₀ : ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (Φ.flowEquiv t₁ t₀).symm z = Φ.flow t₀ t₁ z := by rfl

/-- Liouville volume-preservation predicate (Section 2.1, line 414) stating that phase-space
Lebesgue measure on `(Fin 2 → ℝ) × (Fin 2 → ℝ)` is preserved between all time pairs `(t₀, t₁)`. -/
def IsVolumePreservingFlow {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) : Prop :=
  ∀ t₁ t₀, MeasurePreserving (Φ.flow t₁ t₀) volume volume

@[simp, grind =]
theorem isVolumePreservingFlow_iff {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F} :
    IsVolumePreservingFlow Φ ↔ ∀ t₁ t₀, MeasurePreserving (Φ.flow t₁ t₀) volume volume := by rfl

/-- Backward phase-space evaluation `(p(t'; p, x, t), x(t'; p, x, t))` at earlier time `t'` from
state `(p, x)` at time `t`. -/
def bwFlow {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (t' : ℝ) (p x : Fin 2 → ℝ) (t : ℝ) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  Φ.flow t' t (p, x)

theorem bwFlow_def {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (t' : ℝ) (p x : Fin 2 → ℝ) (t : ℝ) :
    bwFlow Φ t' p x t = Φ.flow t' t (p, x) := by rfl

/-- Forward phase-space evaluation `(p'(t; p', x', t'), x'(t; p', x', t'))` at later time `t` from
state `(p', x')` at time `t'`. -/
def fwFlow {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (t : ℝ) (p' x' : Fin 2 → ℝ) (t' : ℝ) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  Φ.flow t t' (p', x')

theorem fwFlow_def {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (t : ℝ) (p' x' : Fin 2 → ℝ) (t' : ℝ) :
    fwFlow Φ t p' x' t' = Φ.flow t t' (p', x') := by rfl

/-- Right-hand side of the damped integral Wigner equation integrated from initial time `t₀` to
`t` along a Newtonian trajectory. -/
noncomputable def dampedWignerIntegralRHS (γ Fw Q : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  Real.exp (-∫ τ in t₀..t, γ τ) * Fw t₀ +
    ∫ t' in t₀..t, Real.exp (-∫ τ in t'..t, γ τ) * (Q t' + γ t' * Fw t')

theorem dampedWignerIntegralRHS_def (γ Fw Q : ℝ → ℝ) (t₀ t : ℝ) :
    dampedWignerIntegralRHS γ Fw Q t₀ t =
      Real.exp (-∫ τ in t₀..t, γ τ) * Fw t₀ +
        ∫ t' in t₀..t, Real.exp (-∫ τ in t'..t, γ τ) * (Q t' + γ t' * Fw t') := by rfl

/-- Constant-damping specialization of `dampedWignerIntegralRHS` integrated from `t₀ = 0` to `t`. -/
noncomputable def dampedWignerIntegralRHSConst (γ : ℝ) (Fw Q : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-γ * t) * Fw 0 +
    ∫ t' in (0 : ℝ)..t, Real.exp (-γ * (t - t')) * (Q t' + γ * Fw t')

theorem dampedWignerIntegralRHSConst_def (γ : ℝ) (Fw Q : ℝ → ℝ) (t : ℝ) :
    dampedWignerIntegralRHSConst γ Fw Q t =
      Real.exp (-γ * t) * Fw 0 +
        ∫ t' in (0 : ℝ)..t, Real.exp (-γ * (t - t')) * (Q t' + γ * Fw t') := by rfl

/-- Constant auxiliary damping rate `γ = (B₁ ħ² / m) (e / (96 ΔP² ΔX))` (`\label{gamma}`, Eq. 10).
-/
noncomputable def wignerDampingGamma (B₁ hbar m e ΔP ΔX : ℝ) : ℝ :=
  (B₁ * hbar ^ 2 / m) * (e / (96 * ΔP ^ 2 * ΔX))

theorem wignerDampingGamma_def (B₁ hbar m e ΔP ΔX : ℝ) :
    wignerDampingGamma B₁ hbar m e ΔP ΔX =
      (B₁ * hbar ^ 2 / m) * (e / (96 * ΔP ^ 2 * ΔX)) := by rfl

/-- Six-point central finite-difference approximation to `(∂² / ∂p_y²)(∂ / ∂x) f` on grid steps
`(ΔP, ΔX)`. -/
noncomputable def centralDiffPy2X (ΔP ΔX : ℝ)
    (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (p x : Fin 2 → ℝ) : ℝ :=
  ((f ![p 0, p 1 + ΔP] ![x 0 + ΔX, x 1] - 2 * f ![p 0, p 1] ![x 0 + ΔX, x 1] +
      f ![p 0, p 1 - ΔP] ![x 0 + ΔX, x 1]) -
    (f ![p 0, p 1 + ΔP] ![x 0 - ΔX, x 1] - 2 * f ![p 0, p 1] ![x 0 - ΔX, x 1] +
      f ![p 0, p 1 - ΔP] ![x 0 - ΔX, x 1])) / (2 * ΔP ^ 2 * ΔX)

theorem centralDiffPy2X_def (ΔP ΔX : ℝ)
    (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (p x : Fin 2 → ℝ) :
    centralDiffPy2X ΔP ΔX f p x =
      ((f ![p 0, p 1 + ΔP] ![x 0 + ΔX, x 1] - 2 * f ![p 0, p 1] ![x 0 + ΔX, x 1] +
          f ![p 0, p 1 - ΔP] ![x 0 + ΔX, x 1]) -
        (f ![p 0, p 1 + ΔP] ![x 0 - ΔX, x 1] - 2 * f ![p 0, p 1] ![x 0 - ΔX, x 1] +
          f ![p 0, p 1 - ΔP] ![x 0 - ΔX, x 1])) / (2 * ΔP ^ 2 * ΔX) := by rfl

/-- Eight-point central finite-difference approximation to `(∂ / ∂p_x)(∂ / ∂p_y)(∂ / ∂y) f` on grid
steps `(ΔP, ΔX)`. -/
noncomputable def centralDiffPxPyY (ΔP ΔX : ℝ)
    (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (p x : Fin 2 → ℝ) : ℝ :=
  ((f ![p 0 + ΔP, p 1 + ΔP] ![x 0, x 1 + ΔX] -
      f ![p 0 + ΔP, p 1 - ΔP] ![x 0, x 1 + ΔX] -
      f ![p 0 - ΔP, p 1 + ΔP] ![x 0, x 1 + ΔX] +
      f ![p 0 - ΔP, p 1 - ΔP] ![x 0, x 1 + ΔX]) -
    (f ![p 0 + ΔP, p 1 + ΔP] ![x 0, x 1 - ΔX] -
      f ![p 0 + ΔP, p 1 - ΔP] ![x 0, x 1 - ΔX] -
      f ![p 0 - ΔP, p 1 + ΔP] ![x 0, x 1 - ΔX] +
      f ![p 0 - ΔP, p 1 - ΔP] ![x 0, x 1 - ΔX])) / (8 * ΔP ^ 2 * ΔX)

theorem centralDiffPxPyY_def (ΔP ΔX : ℝ)
    (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (p x : Fin 2 → ℝ) :
    centralDiffPxPyY ΔP ΔX f p x =
      ((f ![p 0 + ΔP, p 1 + ΔP] ![x 0, x 1 + ΔX] -
          f ![p 0 + ΔP, p 1 - ΔP] ![x 0, x 1 + ΔX] -
          f ![p 0 - ΔP, p 1 + ΔP] ![x 0, x 1 + ΔX] +
          f ![p 0 - ΔP, p 1 - ΔP] ![x 0, x 1 + ΔX]) -
        (f ![p 0 + ΔP, p 1 + ΔP] ![x 0, x 1 - ΔX] -
          f ![p 0 + ΔP, p 1 - ΔP] ![x 0, x 1 - ΔX] -
          f ![p 0 - ΔP, p 1 + ΔP] ![x 0, x 1 - ΔX] +
          f ![p 0 - ΔP, p 1 - ΔP] ![x 0, x 1 - ΔX])) / (8 * ΔP ^ 2 * ΔX) := by rfl

/-- One-dimensional three-point central-difference offset set `{-1, 0, 1}`. -/
def stencil1D : Finset ℤ := {-1, 0, 1}

theorem stencil1D_def : stencil1D = ({-1, 0, 1} : Finset ℤ) := by rfl

/-- Two-dimensional nine-point offset grid `{-1, 0, 1}²` embedded as vectors `Fin 2 → ℤ`. -/
def stencilGrid2D : Finset (Fin 2 → ℤ) :=
  Finset.image (fun q : ℤ × ℤ ↦ ![q.1, q.2]) (stencil1D ×ˢ stencil1D)

theorem stencilGrid2D_def :
    stencilGrid2D = Finset.image (fun q : ℤ × ℤ ↦ ![q.1, q.2]) (stencil1D ×ˢ stencil1D) := by rfl

/-- Full 81-element momentum-position offset index grid `stencilGrid2D ×ˢ stencilGrid2D`. -/
def stencilPairs : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
  stencilGrid2D ×ˢ stencilGrid2D

theorem stencilPairs_def : stencilPairs = stencilGrid2D ×ˢ stencilGrid2D := by rfl

/-- Integer stencil weights `α_{i, j}` on `(Fin 2 → ℤ) × (Fin 2 → ℤ)` encoding the 15 nonzero
scattering transitions in the finite-difference Wigner Fredholm kernel. -/
def wignerStencilAlphaInt (i j : Fin 2 → ℤ) : ℤ :=
  match i 0, i 1, j 0, j 1 with
  | 0, 1, 1, 0 => 4
  | 0, 0, 1, 0 => -8
  | 0, -1, 1, 0 => 4
  | 0, 1, -1, 0 => -4
  | 0, 0, -1, 0 => 8
  | 0, -1, -1, 0 => -4
  | 1, 1, 0, 1 => -1
  | 1, -1, 0, 1 => 1
  | -1, 1, 0, 1 => 1
  | -1, -1, 0, 1 => -1
  | 1, 1, 0, -1 => 1
  | 1, -1, 0, -1 => -1
  | -1, 1, 0, -1 => -1
  | -1, -1, 0, -1 => 1
  | 0, 0, 0, 0 => 1
  | _, _, _, _ => 0

theorem wignerStencilAlphaInt_def (i j : Fin 2 → ℤ) :
    wignerStencilAlphaInt i j =
      match i 0, i 1, j 0, j 1 with
      | 0, 1, 1, 0 => 4
      | 0, 0, 1, 0 => -8
      | 0, -1, 1, 0 => 4
      | 0, 1, -1, 0 => -4
      | 0, 0, -1, 0 => 8
      | 0, -1, -1, 0 => -4
      | 1, 1, 0, 1 => -1
      | 1, -1, 0, 1 => 1
      | -1, 1, 0, 1 => 1
      | -1, -1, 0, 1 => -1
      | 1, 1, 0, -1 => 1
      | 1, -1, 0, -1 => -1
      | -1, 1, 0, -1 => -1
      | -1, -1, 0, -1 => 1
      | 0, 0, 0, 0 => 1
      | _, _, _, _ => 0 := by rfl

/-- Real-valued stencil weights `α_{i, j} : ℝ` cast from `wignerStencilAlphaInt`. -/
def wignerStencilAlpha (i j : Fin 2 → ℤ) : ℝ :=
  (wignerStencilAlphaInt i j : ℝ)

theorem wignerStencilAlpha_def (i j : Fin 2 → ℤ) :
    wignerStencilAlpha i j = (wignerStencilAlphaInt i j : ℝ) := by rfl

/-- Two-dimensional grid shift `v + k Δ` shifting each coordinate `v a` by `(k a : ℝ) * Δ`. -/
def phaseShift1D (Δ : ℝ) (v : Fin 2 → ℝ) (k : Fin 2 → ℤ) : Fin 2 → ℝ :=
  fun a ↦ v a + (k a : ℝ) * Δ

theorem phaseShift1D_def (Δ : ℝ) (v : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
    phaseShift1D Δ v k = fun a ↦ v a + (k a : ℝ) * Δ := by rfl

@[simp, grind =]
theorem phaseShift1D_apply (Δ : ℝ) (v : Fin 2 → ℝ) (k : Fin 2 → ℤ) (a : Fin 2) :
    phaseShift1D Δ v k a = v a + (k a : ℝ) * Δ := by rfl

/-- Pointwise semi-discrete transport equation obtained by replacing the third-order mixed
derivatives in `\label{linWigEqu}` with central finite differences `centralDiffPy2X` and
`centralDiffPxPyY` on `I ⊆ ℝ` (Section 2.2.2, lines 439–455), requiring nonzero particle mass
`m ≠ 0` and nonzero grid steps `ΔP ≠ 0`, `ΔX ≠ 0`. -/
def IsFiniteDiffWignerPDESolutionOn (e m B₀ B₁ E_x E_y hbar ΔP ΔX : ℝ)
    (fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ) (I : Set ℝ) : Prop :=
  m ≠ 0 ∧ ΔP ≠ 0 ∧ ΔX ≠ 0 ∧
    ∀ τ ∈ I, ∀ p x : Fin 2 → ℝ,
      liouvilleOperator m (linearLorentzForce2D e m B₀ B₁ E_x E_y) fw p x τ =
        (B₁ * hbar ^ 2 / m) * (e / 12) *
          (centralDiffPy2X ΔP ΔX (fun q y ↦ fw q y τ) p x -
            centralDiffPxPyY ΔP ΔX (fun q y ↦ fw q y τ) p x)

theorem isFiniteDiffWignerPDESolutionOn_iff {e m B₀ B₁ E_x E_y hbar ΔP ΔX : ℝ}
    {fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ} {I : Set ℝ} :
    IsFiniteDiffWignerPDESolutionOn e m B₀ B₁ E_x E_y hbar ΔP ΔX fw I ↔
      m ≠ 0 ∧ ΔP ≠ 0 ∧ ΔX ≠ 0 ∧
        ∀ τ ∈ I, ∀ p x : Fin 2 → ℝ,
          liouvilleOperator m (linearLorentzForce2D e m B₀ B₁ E_x E_y) fw p x τ =
            (B₁ * hbar ^ 2 / m) * (e / 12) *
              (centralDiffPy2X ΔP ΔX (fun q y ↦ fw q y τ) p x -
                centralDiffPxPyY ΔP ΔX (fun q y ↦ fw q y τ) p x) := by rfl

theorem IsFiniteDiffWignerPDESolutionOn.m_ne_zero {e m B₀ B₁ E_x E_y hbar ΔP ΔX : ℝ}
    {fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : IsFiniteDiffWignerPDESolutionOn e m B₀ B₁ E_x E_y hbar ΔP ΔX fw I) : m ≠ 0 := h.1

theorem IsFiniteDiffWignerPDESolutionOn.dP_ne_zero {e m B₀ B₁ E_x E_y hbar ΔP ΔX : ℝ}
    {fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : IsFiniteDiffWignerPDESolutionOn e m B₀ B₁ E_x E_y hbar ΔP ΔX fw I) : ΔP ≠ 0 := h.2.1

theorem IsFiniteDiffWignerPDESolutionOn.dX_ne_zero {e m B₀ B₁ E_x E_y hbar ΔP ΔX : ℝ}
    {fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : IsFiniteDiffWignerPDESolutionOn e m B₀ B₁ E_x E_y hbar ΔP ΔX fw I) : ΔX ≠ 0 := h.2.2.1

/-- Classical electromagnetic Hamiltonian energy
`H(p, x) = (p_x² + p_y²) / (2m) - e (E_x x² + E_y y²) / 2` associated with the 2D linear
electric field `(E_x x, E_y y)` and perpendicular magnetic field `(0, 0, B₀ + B₁ y)`. -/
noncomputable def linearPlanarHamiltonian (e m E_x E_y : ℝ) (p x : Fin 2 → ℝ) : ℝ :=
  (p 0 ^ 2 + p 1 ^ 2) / (2 * m) - e * (E_x * x 0 ^ 2 + E_y * x 1 ^ 2) / 2

@[simp, grind =]
theorem linearPlanarHamiltonian_apply (e m E_x E_y : ℝ) (p x : Fin 2 → ℝ) :
    linearPlanarHamiltonian e m E_x E_y p x =
      (p 0 ^ 2 + p 1 ^ 2) / (2 * m) - e * (E_x * x 0 ^ 2 + E_y * x 1 ^ 2) / 2 := by rfl

end Papers.arxiv_2310_08376
