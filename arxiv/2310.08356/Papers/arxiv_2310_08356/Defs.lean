module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Rémi Abgrall, "A new
   local and explicit kinetic method for linear and non-linear convection-diffusion problems
   with finite kinetic speeds: I. One-dimensional case", arXiv:2310.08356,
   https://arxiv.org/abs/2310.08356v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_08356/README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Matrix.Order

/-!
# Shared Kinetic, Time-Integration, and PDE Definitions for `arXiv:2310.08356v1`

Core mathematical definitions shared across the formalization of Wissocq and Abgrall's
one-dimensional local and explicit kinetic convection-diffusion method (`arXiv:2310.08356v1`,
under standard Lean axioms):

- Block projection `blockProj`, diagonal kinetic velocity matrix `kineticVelMatrix`, and
  block-diagonal MRT collision matrix `blockCollisionMatrix` over `Fin k × Fin p`, plus the
  complex-spectrum spectral radius `matrixSpectralRadius` for real square matrices.
- Two-wave Maxwellians (`twoWaveScalarMaxwellian`, `twoWaveMaxwellian`, `twoWaveMaxwellianBlock`),
  1D compressible Euler/Navier–Stokes state functionals (`eulerPressure`, `eulerFlux`,
  `eulerFluxJacobian`, `nsDiffMatrix`, `nsConvexEntropy`, `nsEntropyHessian`, `nsSoundSpeed`).
- Lobatto IIIC (`q = 2, 4, 6`) and Lobatto IIIA (`q = 2, 4`) `ButcherTableau` definitions, and
  Kronecker-product deferred correction (DeC) stage operators `stageCoeffMat`, `stageNodeMat`,
  `decL1`, `decL2`.
- Spatial finite-difference operators `deltaX1`, `deltaX2`, `deltaX4` on any real vector space,
  their true Fourier symbols `fourierSymbol1`, `fourierSymbol2`, `fourierSymbol4`, and the printed
  symbol variant `fourierSymbol2Printed` used to document the Section 4.3 symbol discrepancy.

## Main declarations
- `blockProj`, `kineticVelMatrix`, `blockCollisionMatrix`, `matrixSpectralRadius`.
- `twoWaveScalarMaxwellian`, `twoWaveMaxwellian`, `twoWaveMaxwellianBlock`.
- `eulerPressure`, `eulerFlux`, `eulerFluxJacobian`, `nsDiffMatrix`, `nsConvexEntropy`,
  `nsEntropyHessian`, `nsSoundSpeed`.
- `lobattoIIIC2`, `lobattoIIIC4`, `lobattoIIIC6`, `lobattoIIIA2`, `lobattoIIIA4`.
- `stageCoeffMat`, `stageNodeMat`, `stageVelMat`, `stageBlockProj`, `decL2`, `decL1`.
- `deltaX1`, `deltaX2`, `deltaX4`, `fourierSymbol1`, `fourierSymbol2`, `fourierSymbol4`,
  `fourierSymbol2Printed`.

## Source correspondence
- `main6.tex` (`arXiv:2310.08356v1`, Sections 2–6).

## Formalization notes
- `fourierSymbol2Printed` captures the `+ 1/6 * exp (2 * I * θ)` sign typo in `main6.tex:868`
  (the true Fourier symbol of `δ_x^2` from `main6.tex:845` is `fourierSymbol2`).
-/

@[expose] public section

namespace Papers.arxiv_2310_08356

open scoped Kronecker Matrix Matrix.Norms.L2Operator

/-! ### Block Projection, Kronecker Operators, and Spectral Radius -/

section KineticOperators

/-- The macroscopic summation projection matrix `ℙ = [I_p ... I_p]` mapping `k` kinetic blocks
of size `p` to `Fin p → ℝ` by summing across the `k` wave indices. -/
def blockProj (k p : ℕ) : Matrix (Fin p) (Fin k × Fin p) ℝ :=
  Matrix.of fun i j ↦ if i = j.2 then 1 else 0

lemma blockProj_def (k p : ℕ) :
    blockProj k p = Matrix.of fun i j ↦ if i = j.2 then 1 else 0 := rfl

@[simp, grind =]
lemma blockProj_apply (k p : ℕ) (i : Fin p) (j : Fin k × Fin p) :
    blockProj k p i j = if i = j.2 then 1 else 0 := rfl

/-- Applying `blockProj k p` to a kinetic vector sums over the `k` wave components. -/
@[simp, grind =]
theorem blockProj_mulVec (k p : ℕ) (F : Fin k × Fin p → ℝ) (i : Fin p) :
    (blockProj k p *ᵥ F) i = ∑ r : Fin k, F (r, i) := by
  simp only [Matrix.mulVec, dotProduct, blockProj_apply, Fintype.sum_prod_type, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Diagonal kinetic velocity matrix `Λ = diag(a_0, ..., a_{k-1}) ⊗ I_p`. -/
def kineticVelMatrix {k : ℕ} (a : Fin k → ℝ) (p : ℕ) :
    Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ :=
  Matrix.diagonal a ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)

lemma kineticVelMatrix_def {k : ℕ} (a : Fin k → ℝ) (p : ℕ) :
    kineticVelMatrix a p = Matrix.diagonal a ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := rfl

@[simp, grind =]
lemma kineticVelMatrix_apply {k : ℕ} (a : Fin k → ℝ) (p : ℕ) (i j : Fin k × Fin p) :
    kineticVelMatrix a p i j = Matrix.diagonal a i.1 j.1 * (1 : Matrix (Fin p) (Fin p) ℝ) i.2 j.2 :=
  rfl

/-- Applying `kineticVelMatrix a p` scales each wave block `i.1` by `a i.1`. -/
@[simp, grind =]
theorem kineticVelMatrix_mulVec {k : ℕ} (a : Fin k → ℝ) (p : ℕ)
    (F : Fin k × Fin p → ℝ) (i : Fin k × Fin p) :
    (kineticVelMatrix a p *ᵥ F) i = a i.1 * F i := by
  simp only [Matrix.mulVec, dotProduct, kineticVelMatrix_apply, Fintype.sum_prod_type,
    Matrix.diagonal_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i.1]
  · simp
  · intro r _ hr; simp [hr.symm]
  · intro h; exact absurd (Finset.mem_univ i.1) h

/-- Block-diagonal multiple-relaxation-time collision matrix `Ω = I_k ⊗ Ωtilde`. -/
def blockCollisionMatrix (k : ℕ) {p : ℕ} (Ωtilde : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ :=
  (1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ Ωtilde

lemma blockCollisionMatrix_def (k : ℕ) {p : ℕ} (Ωtilde : Matrix (Fin p) (Fin p) ℝ) :
    blockCollisionMatrix k Ωtilde = (1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ Ωtilde := rfl

@[simp, grind =]
lemma blockCollisionMatrix_apply (k : ℕ) {p : ℕ} (Ωtilde : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin k × Fin p) :
    blockCollisionMatrix k Ωtilde i j =
      (1 : Matrix (Fin k) (Fin k) ℝ) i.1 j.1 * Ωtilde i.2 j.2 := rfl

/-- Complex-eigenvalue spectral radius `ρ(M) = sup { ‖z‖ | z ∈ σ_ℂ(M) }` of a real square
matrix `M`, coerced to `ℝ`. -/
noncomputable def matrixSpectralRadius {n : Type*} [Fintype n] (M : Matrix n n ℝ) : ℝ :=
  (spectralRadius ℂ (M.map Complex.ofReal)).toReal

lemma matrixSpectralRadius_def {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    matrixSpectralRadius M = (spectralRadius ℂ (M.map Complex.ofReal)).toReal := rfl

lemma matrixSpectralRadius_nonneg {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    0 ≤ matrixSpectralRadius M := ENNReal.toReal_nonneg

end KineticOperators

/-! ### Two-Wave Maxwellians and 1D Compressible Euler / Navier–Stokes Model -/

section MaxwelliansAndNS

/-- Two-wave scalar Maxwellian `(M_1(u), M_2(u)) = ((u - f(u)/a)/2, (u + f(u)/a)/2)` for
wave speeds `(-a, a)`. -/
noncomputable def twoWaveScalarMaxwellian (f : ℝ → ℝ) (a u : ℝ) : Fin 2 → ℝ :=
  ![(u - f u / a) / 2, (u + f u / a) / 2]

lemma twoWaveScalarMaxwellian_def (f : ℝ → ℝ) (a u : ℝ) :
    twoWaveScalarMaxwellian f a u = ![(u - f u / a) / 2, (u + f u / a) / 2] := rfl

@[simp, grind =]
lemma twoWaveScalarMaxwellian_zero (f : ℝ → ℝ) (a u : ℝ) :
    twoWaveScalarMaxwellian f a u 0 = (u - f u / a) / 2 := rfl

@[simp, grind =]
lemma twoWaveScalarMaxwellian_one (f : ℝ → ℝ) (a u : ℝ) :
    twoWaveScalarMaxwellian f a u 1 = (u + f u / a) / 2 := rfl

/-- Two-wave vector Maxwellian for a `p`-component hyperbolic flux `f` with kinetic speeds
`(-a, a)`. -/
noncomputable def twoWaveMaxwellian {p : ℕ} (f : (Fin p → ℝ) → (Fin p → ℝ)) (a : ℝ)
    (u : Fin p → ℝ) : Fin 2 × Fin p → ℝ :=
  fun j ↦ match j.1 with
    | ⟨0, _⟩ => (1 / 2 : ℝ) * (u j.2 - a⁻¹ * f u j.2)
    | ⟨1, _⟩ => (1 / 2 : ℝ) * (u j.2 + a⁻¹ * f u j.2)

lemma twoWaveMaxwellian_def {p : ℕ} (f : (Fin p → ℝ) → (Fin p → ℝ)) (a : ℝ) (u : Fin p → ℝ) :
    twoWaveMaxwellian f a u = fun j ↦ match j.1 with
      | ⟨0, _⟩ => (1 / 2 : ℝ) * (u j.2 - a⁻¹ * f u j.2)
      | ⟨1, _⟩ => (1 / 2 : ℝ) * (u j.2 + a⁻¹ * f u j.2) := rfl

@[simp, grind =]
lemma twoWaveMaxwellian_zero {p : ℕ} (f : (Fin p → ℝ) → (Fin p → ℝ)) (a : ℝ)
    (u : Fin p → ℝ) (l : Fin p) :
    twoWaveMaxwellian f a u (0, l) = (1 / 2 : ℝ) * (u l - a⁻¹ * f u l) := rfl

@[simp, grind =]
lemma twoWaveMaxwellian_one {p : ℕ} (f : (Fin p → ℝ) → (Fin p → ℝ)) (a : ℝ)
    (u : Fin p → ℝ) (l : Fin p) :
    twoWaveMaxwellian f a u (1, l) = (1 / 2 : ℝ) * (u l + a⁻¹ * f u l) := rfl

/-- Jacobian blocks `M_i'(u) = (1/2) (I_p ∓ a⁻¹ f'(u))` of the two-wave Maxwellian with respect
to a flux Jacobian `J : Matrix (Fin p) (Fin p) ℝ`. -/
noncomputable def twoWaveMaxwellianBlock {p : ℕ} (J : Matrix (Fin p) (Fin p) ℝ) (a : ℝ) :
    Fin 2 → Matrix (Fin p) (Fin p) ℝ :=
  ![((1 / 2 : ℝ) • ((1 : Matrix (Fin p) (Fin p) ℝ) - a⁻¹ • J)),
    ((1 / 2 : ℝ) • ((1 : Matrix (Fin p) (Fin p) ℝ) + a⁻¹ • J))]

lemma twoWaveMaxwellianBlock_def {p : ℕ} (J : Matrix (Fin p) (Fin p) ℝ) (a : ℝ) :
    twoWaveMaxwellianBlock J a =
      ![((1 / 2 : ℝ) • ((1 : Matrix (Fin p) (Fin p) ℝ) - a⁻¹ • J)),
        ((1 / 2 : ℝ) • ((1 : Matrix (Fin p) (Fin p) ℝ) + a⁻¹ • J))] := rfl

@[simp, grind =]
lemma twoWaveMaxwellianBlock_zero {p : ℕ} (J : Matrix (Fin p) (Fin p) ℝ) (a : ℝ) :
    twoWaveMaxwellianBlock J a 0 = (1 / 2 : ℝ) • ((1 : Matrix (Fin p) (Fin p) ℝ) - a⁻¹ • J) :=
  rfl

@[simp, grind =]
lemma twoWaveMaxwellianBlock_one {p : ℕ} (J : Matrix (Fin p) (Fin p) ℝ) (a : ℝ) :
    twoWaveMaxwellianBlock J a 1 = (1 / 2 : ℝ) • ((1 : Matrix (Fin p) (Fin p) ℝ) + a⁻¹ • J) :=
  rfl

/-- Ideal-gas thermodynamic pressure `P = (γ - 1) * (E - j^2 / (2 ρ))` for conservative state
`u = ![ρ, j, E]`. -/
noncomputable def eulerPressure (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  (γ - 1) * (u 2 - u 1 ^ 2 / (2 * u 0))

lemma eulerPressure_def (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerPressure γ u = (γ - 1) * (u 2 - u 1 ^ 2 / (2 * u 0)) := rfl

/-- Specific internal energy `e = E / ρ - j^2 / (2 ρ^2)` for conservative state
`u = ![ρ, j, E]`. -/
noncomputable def eulerInternalEnergy (u : Fin 3 → ℝ) : ℝ :=
  u 2 / u 0 - (u 1 / u 0) ^ 2 / 2

lemma eulerInternalEnergy_def (u : Fin 3 → ℝ) :
    eulerInternalEnergy u = u 2 / u 0 - (u 1 / u 0) ^ 2 / 2 := rfl

/-- Adiabatic sound speed `c = √(γ P / ρ)` for conservative state `u = ![ρ, j, E]`. -/
noncomputable def nsSoundSpeed (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (γ * eulerPressure γ u / u 0)

lemma nsSoundSpeed_def (γ : ℝ) (u : Fin 3 → ℝ) :
    nsSoundSpeed γ u = Real.sqrt (γ * eulerPressure γ u / u 0) := rfl

/-- One-dimensional compressible Euler convective flux
`f(ρ, j, E) = ![j, j^2 / ρ + P, (E + P) * j / ρ]`. -/
noncomputable def eulerFlux (γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1, u 1 ^ 2 / u 0 + eulerPressure γ u, (u 2 + eulerPressure γ u) * u 1 / u 0]

lemma eulerFlux_def (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFlux γ u =
      ![u 1, u 1 ^ 2 / u 0 + eulerPressure γ u, (u 2 + eulerPressure γ u) * u 1 / u 0] := rfl

@[simp, grind =]
lemma eulerFlux_zero (γ : ℝ) (u : Fin 3 → ℝ) : eulerFlux γ u 0 = u 1 := rfl

@[simp, grind =]
lemma eulerFlux_one (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFlux γ u 1 = u 1 ^ 2 / u 0 + eulerPressure γ u := rfl

@[simp, grind =]
lemma eulerFlux_two (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFlux γ u 2 = (u 2 + eulerPressure γ u) * u 1 / u 0 := rfl

/-- Exact Jacobian `f'(u)` of the 1D compressible Euler flux at `u = ![ρ, j, E]` (`v = j/ρ`). -/
noncomputable def eulerFluxJacobian (γ : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let v := u 1 / u 0
  let etot := u 2 / u 0
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 0
    | 0, 1 => 1
    | 0, 2 => 0
    | 1, 0 => ((γ - 3) / 2) * v ^ 2
    | 1, 1 => (3 - γ) * v
    | 1, 2 => γ - 1
    | 2, 0 => v * ((γ - 1) * v ^ 2 - γ * etot)
    | 2, 1 => γ * etot - (3 * (γ - 1) / 2) * v ^ 2
    | 2, 2 => γ * v
    | _, _ => 0

lemma eulerFluxJacobian_def (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFluxJacobian γ u =
      let v := u 1 / u 0
      let etot := u 2 / u 0
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 0
        | 0, 1 => 1
        | 0, 2 => 0
        | 1, 0 => ((γ - 3) / 2) * v ^ 2
        | 1, 1 => (3 - γ) * v
        | 1, 2 => γ - 1
        | 2, 0 => v * ((γ - 1) * v ^ 2 - γ * etot)
        | 2, 1 => γ * etot - (3 * (γ - 1) / 2) * v ^ 2
        | 2, 2 => γ * v
        | _, _ => 0 := rfl

@[simp, grind =]
lemma eulerFluxJacobian_apply (γ : ℝ) (u : Fin 3 → ℝ) (i j : Fin 3) :
    eulerFluxJacobian γ u i j =
      let v := u 1 / u 0
      let etot := u 2 / u 0
      match i.1, j.1 with
      | 0, 0 => 0
      | 0, 1 => 1
      | 0, 2 => 0
      | 1, 0 => ((γ - 3) / 2) * v ^ 2
      | 1, 1 => (3 - γ) * v
      | 1, 2 => γ - 1
      | 2, 0 => v * ((γ - 1) * v ^ 2 - γ * etot)
      | 2, 1 => γ * etot - (3 * (γ - 1) / 2) * v ^ 2
      | 2, 2 => γ * v
      | _, _ => 0 := rfl

/-- One-dimensional compressible Navier–Stokes diffusion matrix `D(u)` with kinematic viscosity
`ν`, Prandtl number `Pr`, and adiabatic index `γ`. -/
noncomputable def nsDiffMatrix (γ ν Pr : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let v := u 1 / u 0
  let etot := u 2 / u 0
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => ν * (-(4 / 3 : ℝ) * v)
    | 1, 1 => ν * (4 / 3 : ℝ)
    | 2, 0 => ν * (-(4 / 3 : ℝ) * v ^ 2 + (γ / Pr) * (v ^ 2 - etot))
    | 2, 1 => ν * ((4 / 3 : ℝ) * v - (γ * v / Pr))
    | 2, 2 => ν * (γ / Pr)
    | _, _ => 0

lemma nsDiffMatrix_def (γ ν Pr : ℝ) (u : Fin 3 → ℝ) :
    nsDiffMatrix γ ν Pr u =
      let v := u 1 / u 0
      let etot := u 2 / u 0
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 0 => ν * (-(4 / 3 : ℝ) * v)
        | 1, 1 => ν * (4 / 3 : ℝ)
        | 2, 0 => ν * (-(4 / 3 : ℝ) * v ^ 2 + (γ / Pr) * (v ^ 2 - etot))
        | 2, 1 => ν * ((4 / 3 : ℝ) * v - (γ * v / Pr))
        | 2, 2 => ν * (γ / Pr)
        | _, _ => 0 := rfl

@[simp, grind =]
lemma nsDiffMatrix_apply (γ ν Pr : ℝ) (u : Fin 3 → ℝ) (i j : Fin 3) :
    nsDiffMatrix γ ν Pr u i j =
      let v := u 1 / u 0
      let etot := u 2 / u 0
      match i.1, j.1 with
      | 1, 0 => ν * (-(4 / 3 : ℝ) * v)
      | 1, 1 => ν * (4 / 3 : ℝ)
      | 2, 0 => ν * (-(4 / 3 : ℝ) * v ^ 2 + (γ / Pr) * (v ^ 2 - etot))
      | 2, 1 => ν * ((4 / 3 : ℝ) * v - (γ * v / Pr))
      | 2, 2 => ν * (γ / Pr)
      | _, _ => 0 := rfl

/-- Strictly convex physical entropy `η(ρ, j, E) = -ρ log(P / ρ^γ)` (written via `Real.rpow` for
general `γ : ℝ`) symmetrizing the 1D compressible Navier–Stokes system. -/
noncomputable def nsConvexEntropy (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  -u 0 * Real.log (eulerPressure γ u / (u 0) ^ γ)

lemma nsConvexEntropy_def (γ : ℝ) (u : Fin 3 → ℝ) :
    nsConvexEntropy γ u = -u 0 * Real.log (eulerPressure γ u / (u 0) ^ γ) := rfl

/-- Exact Hessian `A₀ = ∇²_u η(u)` of `nsConvexEntropy γ u`, written in its symmetric rank-1
sum-of-squares form `((γ - 1)/ρ) r₀ r₀ᵀ + (1/(ρ e)) r₁ r₁ᵀ + (1/(ρ e^2)) r₂ r₂ᵀ`. -/
noncomputable def nsEntropyHessian (γ : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let ρ := u 0
  let v := u 1 / u 0
  let e := eulerInternalEnergy u
  let r0 : Fin 3 → ℝ := ![1, 0, 0]
  let r1 : Fin 3 → ℝ := ![-v, 1, 0]
  let r2 : Fin 3 → ℝ := ![v ^ 2 / 2 - e, -v, 1]
  ((γ - 1) / ρ) • Matrix.vecMulVec r0 r0 + (1 / (ρ * e)) • Matrix.vecMulVec r1 r1 +
    (1 / (ρ * e ^ 2)) • Matrix.vecMulVec r2 r2

lemma nsEntropyHessian_def (γ : ℝ) (u : Fin 3 → ℝ) :
    nsEntropyHessian γ u =
      let ρ := u 0
      let v := u 1 / u 0
      let e := eulerInternalEnergy u
      let r0 : Fin 3 → ℝ := ![1, 0, 0]
      let r1 : Fin 3 → ℝ := ![-v, 1, 0]
      let r2 : Fin 3 → ℝ := ![v ^ 2 / 2 - e, -v, 1]
      ((γ - 1) / ρ) • Matrix.vecMulVec r0 r0 + (1 / (ρ * e)) • Matrix.vecMulVec r1 r1 +
        (1 / (ρ * e ^ 2)) • Matrix.vecMulVec r2 r2 := rfl

end MaxwelliansAndNS

/-! ### Lobatto IIIC and Lobatto IIIA Butcher Tableaus and DeC Operators -/

section LobattoAndDeC

/-- Second-order (`q = 2`, `s = 2`) Lobatto IIIC Runge–Kutta Butcher tableau. -/
noncomputable def lobattoIIIC2 : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 / 2
    | 0, 1 => -1 / 2
    | 1, 0 => 1 / 2
    | 1, 1 => 1 / 2
    | _, _ => 0
  weights := ![1 / 2, 1 / 2]
  nodes := ![0, 1]

lemma lobattoIIIC2_def :
    lobattoIIIC2 =
      ⟨Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 1 / 2
        | 0, 1 => -1 / 2
        | 1, 0 => 1 / 2
        | 1, 1 => 1 / 2
        | _, _ => 0,
      ![1 / 2, 1 / 2], ![0, 1]⟩ := rfl

@[simp, grind =]
lemma lobattoIIIC2_matrix_00 : lobattoIIIC2.matrix 0 0 = 1 / 2 := rfl
@[simp, grind =]
lemma lobattoIIIC2_matrix_01 : lobattoIIIC2.matrix 0 1 = -1 / 2 := rfl
@[simp, grind =]
lemma lobattoIIIC2_matrix_10 : lobattoIIIC2.matrix 1 0 = 1 / 2 := rfl
@[simp, grind =]
lemma lobattoIIIC2_matrix_11 : lobattoIIIC2.matrix 1 1 = 1 / 2 := rfl
@[simp, grind =]
lemma lobattoIIIC2_weights (i : Fin 2) : lobattoIIIC2.weights i = 1 / 2 := by
  fin_cases i <;> rfl
@[simp, grind =]
lemma lobattoIIIC2_nodes_0 : lobattoIIIC2.nodes 0 = 0 := rfl
@[simp, grind =]
lemma lobattoIIIC2_nodes_1 : lobattoIIIC2.nodes 1 = 1 := rfl

/-- Fourth-order (`q = 4`, `s = 3`) Lobatto IIIC Runge–Kutta Butcher tableau. -/
noncomputable def lobattoIIIC4 : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 / 6
    | 0, 1 => -1 / 3
    | 0, 2 => 1 / 6
    | 1, 0 => 1 / 6
    | 1, 1 => 5 / 12
    | 1, 2 => -1 / 12
    | 2, 0 => 1 / 6
    | 2, 1 => 2 / 3
    | 2, 2 => 1 / 6
    | _, _ => 0
  weights := ![1 / 6, 2 / 3, 1 / 6]
  nodes := ![0, 1 / 2, 1]

lemma lobattoIIIC4_def :
    lobattoIIIC4 =
      ⟨Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 1 / 6
        | 0, 1 => -1 / 3
        | 0, 2 => 1 / 6
        | 1, 0 => 1 / 6
        | 1, 1 => 5 / 12
        | 1, 2 => -1 / 12
        | 2, 0 => 1 / 6
        | 2, 1 => 2 / 3
        | 2, 2 => 1 / 6
        | _, _ => 0,
      ![1 / 6, 2 / 3, 1 / 6], ![0, 1 / 2, 1]⟩ := rfl

@[simp, grind =]
lemma lobattoIIIC4_matrix_00 : lobattoIIIC4.matrix 0 0 = 1 / 6 := rfl
@[simp, grind =]
lemma lobattoIIIC4_matrix_01 : lobattoIIIC4.matrix 0 1 = -1 / 3 := rfl
@[simp, grind =]
lemma lobattoIIIC4_matrix_02 : lobattoIIIC4.matrix 0 2 = 1 / 6 := rfl
@[simp, grind =]
lemma lobattoIIIC4_matrix_10 : lobattoIIIC4.matrix 1 0 = 1 / 6 := rfl
@[simp, grind =]
lemma lobattoIIIC4_matrix_11 : lobattoIIIC4.matrix 1 1 = 5 / 12 := rfl
@[simp, grind =]
lemma lobattoIIIC4_matrix_12 : lobattoIIIC4.matrix 1 2 = -1 / 12 := rfl
@[simp, grind =]
lemma lobattoIIIC4_matrix_20 : lobattoIIIC4.matrix 2 0 = 1 / 6 := rfl
@[simp, grind =]
lemma lobattoIIIC4_matrix_21 : lobattoIIIC4.matrix 2 1 = 2 / 3 := rfl
@[simp, grind =]
lemma lobattoIIIC4_matrix_22 : lobattoIIIC4.matrix 2 2 = 1 / 6 := rfl
@[simp, grind =]
lemma lobattoIIIC4_weights_0 : lobattoIIIC4.weights 0 = 1 / 6 := rfl
@[simp, grind =]
lemma lobattoIIIC4_weights_1 : lobattoIIIC4.weights 1 = 2 / 3 := rfl
@[simp, grind =]
lemma lobattoIIIC4_weights_2 : lobattoIIIC4.weights 2 = 1 / 6 := rfl
@[simp, grind =]
lemma lobattoIIIC4_nodes_0 : lobattoIIIC4.nodes 0 = 0 := rfl
@[simp, grind =]
lemma lobattoIIIC4_nodes_1 : lobattoIIIC4.nodes 1 = 1 / 2 := rfl
@[simp, grind =]
lemma lobattoIIIC4_nodes_2 : lobattoIIIC4.nodes 2 = 1 := rfl

/-- Sixth-order (`q = 6`, `s = 4`) Lobatto IIIC Runge–Kutta Butcher tableau. -/
noncomputable def lobattoIIIC6 : ButcherTableau 4 where
  matrix :=
    let s5 := Real.sqrt 5
    Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 1 / 12
      | 0, 1 => -s5 / 12
      | 0, 2 => s5 / 12
      | 0, 3 => -1 / 12
      | 1, 0 => 1 / 12
      | 1, 1 => 1 / 4
      | 1, 2 => (10 - 7 * s5) / 60
      | 1, 3 => s5 / 60
      | 2, 0 => 1 / 12
      | 2, 1 => (10 + 7 * s5) / 60
      | 2, 2 => 1 / 4
      | 2, 3 => -s5 / 60
      | 3, 0 => 1 / 12
      | 3, 1 => 5 / 12
      | 3, 2 => 5 / 12
      | 3, 3 => 1 / 12
      | _, _ => 0
  weights := ![1 / 12, 5 / 12, 5 / 12, 1 / 12]
  nodes := ![0, 1 / 2 - Real.sqrt 5 / 10, 1 / 2 + Real.sqrt 5 / 10, 1]

lemma lobattoIIIC6_def :
    lobattoIIIC6 =
      ⟨let s5 := Real.sqrt 5
       Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 1 / 12
        | 0, 1 => -s5 / 12
        | 0, 2 => s5 / 12
        | 0, 3 => -1 / 12
        | 1, 0 => 1 / 12
        | 1, 1 => 1 / 4
        | 1, 2 => (10 - 7 * s5) / 60
        | 1, 3 => s5 / 60
        | 2, 0 => 1 / 12
        | 2, 1 => (10 + 7 * s5) / 60
        | 2, 2 => 1 / 4
        | 2, 3 => -s5 / 60
        | 3, 0 => 1 / 12
        | 3, 1 => 5 / 12
        | 3, 2 => 5 / 12
        | 3, 3 => 1 / 12
        | _, _ => 0,
      ![1 / 12, 5 / 12, 5 / 12, 1 / 12],
      ![0, 1 / 2 - Real.sqrt 5 / 10, 1 / 2 + Real.sqrt 5 / 10, 1]⟩ := rfl

@[simp, grind =]
lemma lobattoIIIC6_matrix_apply (i j : Fin 4) :
    lobattoIIIC6.matrix i j =
      let s5 := Real.sqrt 5
      match i.1, j.1 with
      | 0, 0 => 1 / 12
      | 0, 1 => -s5 / 12
      | 0, 2 => s5 / 12
      | 0, 3 => -1 / 12
      | 1, 0 => 1 / 12
      | 1, 1 => 1 / 4
      | 1, 2 => (10 - 7 * s5) / 60
      | 1, 3 => s5 / 60
      | 2, 0 => 1 / 12
      | 2, 1 => (10 + 7 * s5) / 60
      | 2, 2 => 1 / 4
      | 2, 3 => -s5 / 60
      | 3, 0 => 1 / 12
      | 3, 1 => 5 / 12
      | 3, 2 => 5 / 12
      | 3, 3 => 1 / 12
      | _, _ => 0 := rfl

@[simp, grind =]
lemma lobattoIIIC6_weights_0 : lobattoIIIC6.weights 0 = 1 / 12 := rfl
@[simp, grind =]
lemma lobattoIIIC6_weights_1 : lobattoIIIC6.weights 1 = 5 / 12 := rfl
@[simp, grind =]
lemma lobattoIIIC6_weights_2 : lobattoIIIC6.weights 2 = 5 / 12 := rfl
@[simp, grind =]
lemma lobattoIIIC6_weights_3 : lobattoIIIC6.weights 3 = 1 / 12 := rfl
@[simp, grind =]
lemma lobattoIIIC6_nodes_0 : lobattoIIIC6.nodes 0 = 0 := rfl
@[simp, grind =]
lemma lobattoIIIC6_nodes_1 : lobattoIIIC6.nodes 1 = 1 / 2 - Real.sqrt 5 / 10 := rfl
@[simp, grind =]
lemma lobattoIIIC6_nodes_2 : lobattoIIIC6.nodes 2 = 1 / 2 + Real.sqrt 5 / 10 := rfl
@[simp, grind =]
lemma lobattoIIIC6_nodes_3 : lobattoIIIC6.nodes 3 = 1 := rfl

/-- Second-order (`q = 2`, `s = 2`) Lobatto IIIA (trapezoidal) Runge–Kutta Butcher tableau. -/
noncomputable def lobattoIIIA2 : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1 / 2
    | 1, 1 => 1 / 2
    | _, _ => 0
  weights := ![1 / 2, 1 / 2]
  nodes := ![0, 1]

lemma lobattoIIIA2_def :
    lobattoIIIA2 =
      ⟨Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 0 => 1 / 2
        | 1, 1 => 1 / 2
        | _, _ => 0,
      ![1 / 2, 1 / 2], ![0, 1]⟩ := rfl

@[simp, grind =]
lemma lobattoIIIA2_matrix_00 : lobattoIIIA2.matrix 0 0 = 0 := rfl
@[simp, grind =]
lemma lobattoIIIA2_matrix_01 : lobattoIIIA2.matrix 0 1 = 0 := rfl
@[simp, grind =]
lemma lobattoIIIA2_matrix_10 : lobattoIIIA2.matrix 1 0 = 1 / 2 := rfl
@[simp, grind =]
lemma lobattoIIIA2_matrix_11 : lobattoIIIA2.matrix 1 1 = 1 / 2 := rfl
@[simp, grind =]
lemma lobattoIIIA2_weights (i : Fin 2) : lobattoIIIA2.weights i = 1 / 2 := by
  fin_cases i <;> rfl
@[simp, grind =]
lemma lobattoIIIA2_nodes_0 : lobattoIIIA2.nodes 0 = 0 := rfl
@[simp, grind =]
lemma lobattoIIIA2_nodes_1 : lobattoIIIA2.nodes 1 = 1 := rfl

/-- Fourth-order (`q = 4`, `s = 3`) Lobatto IIIA Runge–Kutta Butcher tableau. -/
noncomputable def lobattoIIIA4 : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 5 / 24
    | 1, 1 => 1 / 3
    | 1, 2 => -1 / 24
    | 2, 0 => 1 / 6
    | 2, 1 => 2 / 3
    | 2, 2 => 1 / 6
    | _, _ => 0
  weights := ![1 / 6, 2 / 3, 1 / 6]
  nodes := ![0, 1 / 2, 1]

lemma lobattoIIIA4_def :
    lobattoIIIA4 =
      ⟨Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 0 => 5 / 24
        | 1, 1 => 1 / 3
        | 1, 2 => -1 / 24
        | 2, 0 => 1 / 6
        | 2, 1 => 2 / 3
        | 2, 2 => 1 / 6
        | _, _ => 0,
      ![1 / 6, 2 / 3, 1 / 6], ![0, 1 / 2, 1]⟩ := rfl

@[simp, grind =]
lemma lobattoIIIA4_matrix_0 (j : Fin 3) : lobattoIIIA4.matrix 0 j = 0 := by
  fin_cases j <;> rfl
@[simp, grind =]
lemma lobattoIIIA4_matrix_10 : lobattoIIIA4.matrix 1 0 = 5 / 24 := rfl
@[simp, grind =]
lemma lobattoIIIA4_matrix_11 : lobattoIIIA4.matrix 1 1 = 1 / 3 := rfl
@[simp, grind =]
lemma lobattoIIIA4_matrix_12 : lobattoIIIA4.matrix 1 2 = -1 / 24 := rfl
@[simp, grind =]
lemma lobattoIIIA4_matrix_20 : lobattoIIIA4.matrix 2 0 = 1 / 6 := rfl
@[simp, grind =]
lemma lobattoIIIA4_matrix_21 : lobattoIIIA4.matrix 2 1 = 2 / 3 := rfl
@[simp, grind =]
lemma lobattoIIIA4_matrix_22 : lobattoIIIA4.matrix 2 2 = 1 / 6 := rfl
@[simp, grind =]
lemma lobattoIIIA4_weights_0 : lobattoIIIA4.weights 0 = 1 / 6 := rfl
@[simp, grind =]
lemma lobattoIIIA4_weights_1 : lobattoIIIA4.weights 1 = 2 / 3 := rfl
@[simp, grind =]
lemma lobattoIIIA4_weights_2 : lobattoIIIA4.weights 2 = 1 / 6 := rfl
@[simp, grind =]
lemma lobattoIIIA4_nodes_0 : lobattoIIIA4.nodes 0 = 0 := rfl
@[simp, grind =]
lemma lobattoIIIA4_nodes_1 : lobattoIIIA4.nodes 1 = 1 / 2 := rfl
@[simp, grind =]
lemma lobattoIIIA4_nodes_2 : lobattoIIIA4.nodes 2 = 1 := rfl

/-- Kronecker-stacked Runge–Kutta coefficient matrix `Â = Δt (A ⊗ I_{kp})` on `Fin s × (Fin k ×
Fin p)`. -/
def stageCoeffMat {s : ℕ} (T : ButcherTableau s) (dt : ℝ) (k p : ℕ) :
    Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ :=
  dt • (T.matrix ⊗ₖ (1 : Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ))

lemma stageCoeffMat_def {s : ℕ} (T : ButcherTableau s) (dt : ℝ) (k p : ℕ) :
    stageCoeffMat T dt k p =
      dt • (T.matrix ⊗ₖ (1 : Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ)) := rfl

/-- Kronecker-stacked abscissa diagonal matrix `Ĉ = Δt (diag(c) ⊗ I_{kp})`. -/
def stageNodeMat {s : ℕ} (T : ButcherTableau s) (dt : ℝ) (k p : ℕ) :
    Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ :=
  dt • (Matrix.diagonal T.nodes ⊗ₖ (1 : Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ))

lemma stageNodeMat_def {s : ℕ} (T : ButcherTableau s) (dt : ℝ) (k p : ℕ) :
    stageNodeMat T dt k p =
      dt • (Matrix.diagonal T.nodes ⊗ₖ (1 : Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ)) := rfl

/-- Kronecker-stacked kinetic velocity matrix `Λhat = I_s ⊗ Λ`. -/
def stageVelMat (s : ℕ) {k : ℕ} (a : Fin k → ℝ) (p : ℕ) :
    Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ :=
  (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ kineticVelMatrix a p

lemma stageVelMat_def (s : ℕ) {k : ℕ} (a : Fin k → ℝ) (p : ℕ) :
    stageVelMat s a p = (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ kineticVelMatrix a p := rfl

/-- Stagewise block summation projector `Phat = I_s ⊗ ℙ`. -/
def stageBlockProj (s k p : ℕ) :
    Matrix (Fin s × Fin p) (Fin s × (Fin k × Fin p)) ℝ :=
  (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ blockProj k p

lemma stageBlockProj_def (s k p : ℕ) :
    stageBlockProj s k p = (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ blockProj k p := rfl

/-- High-order deferred correction residual operator
`ℒ²(Fhat) = Fhat - Fhat₀ + Â Λhat δ_x(Fhat) - Â Ωhat (Mhat - Fhat)`. -/
def decL2 {s k p : ℕ} (Ahat Λhat Ωhat :
    Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ)
    (δx : (Fin s × (Fin k × Fin p) → ℝ) → (Fin s × (Fin k × Fin p) → ℝ))
    (Mhat : (Fin s × (Fin k × Fin p) → ℝ) → (Fin s × (Fin k × Fin p) → ℝ))
    (Fhat₀ Fhat : Fin s × (Fin k × Fin p) → ℝ) : Fin s × (Fin k × Fin p) → ℝ :=
  Fhat - Fhat₀ + Ahat *ᵥ (Λhat *ᵥ δx Fhat) - Ahat *ᵥ (Ωhat *ᵥ (Mhat Fhat - Fhat))

lemma decL2_def {s k p : ℕ} (Ahat Λhat Ωhat :
    Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ)
    (δx Mhat : (Fin s × (Fin k × Fin p) → ℝ) → (Fin s × (Fin k × Fin p) → ℝ))
    (Fhat₀ Fhat : Fin s × (Fin k × Fin p) → ℝ) :
    decL2 Ahat Λhat Ωhat δx Mhat Fhat₀ Fhat =
      Fhat - Fhat₀ + Ahat *ᵥ (Λhat *ᵥ δx Fhat) - Ahat *ᵥ (Ωhat *ᵥ (Mhat Fhat - Fhat)) := rfl

/-- Low-order deferred correction predictor operator
`ℒ¹(Fhat) = Fhat - Fhat₀ + Chat Λhat δ_x(Fhat₀) - Â Ωhat (Mhat - Fhat)`. -/
def decL1 {s k p : ℕ} (Ahat Chat Λhat Ωhat :
    Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ)
    (δx : (Fin s × (Fin k × Fin p) → ℝ) → (Fin s × (Fin k × Fin p) → ℝ))
    (Mhat : (Fin s × (Fin k × Fin p) → ℝ) → (Fin s × (Fin k × Fin p) → ℝ))
    (Fhat₀ Fhat : Fin s × (Fin k × Fin p) → ℝ) : Fin s × (Fin k × Fin p) → ℝ :=
  Fhat - Fhat₀ + Chat *ᵥ (Λhat *ᵥ δx Fhat₀) - Ahat *ᵥ (Ωhat *ᵥ (Mhat Fhat - Fhat))

lemma decL1_def {s k p : ℕ} (Ahat Chat Λhat Ωhat :
    Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ)
    (δx Mhat : (Fin s × (Fin k × Fin p) → ℝ) → (Fin s × (Fin k × Fin p) → ℝ))
    (Fhat₀ Fhat : Fin s × (Fin k × Fin p) → ℝ) :
    decL1 Ahat Chat Λhat Ωhat δx Mhat Fhat₀ Fhat =
      Fhat - Fhat₀ + Chat *ᵥ (Λhat *ᵥ δx Fhat₀) - Ahat *ᵥ (Ωhat *ᵥ (Mhat Fhat - Fhat)) := rfl

end LobattoAndDeC

/-! ### Spatial Finite-Difference Stencils and Fourier Symbols -/

section SpatialDiscretization

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- First-order upwind finite-difference operator `δ_x^1` for kinetic velocity `a` and grid
spacing `dx`. -/
noncomputable def deltaX1 (a dx : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  dx⁻¹ • (if 0 ≤ a then f x - f (x - dx) else f (x + dx) - f x)

lemma deltaX1_def (a dx : ℝ) (f : ℝ → E) (x : ℝ) :
    deltaX1 a dx f x = dx⁻¹ • (if 0 ≤ a then f x - f (x - dx) else f (x + dx) - f x) := rfl

@[simp, grind =]
lemma deltaX1_of_nonneg {a : ℝ} (ha : 0 ≤ a) (dx : ℝ) (f : ℝ → E) (x : ℝ) :
    deltaX1 a dx f x = dx⁻¹ • (f x - f (x - dx)) := by
  simp [deltaX1, ha]

@[simp, grind =]
lemma deltaX1_of_neg {a : ℝ} (ha : a < 0) (dx : ℝ) (f : ℝ → E) (x : ℝ) :
    deltaX1 a dx f x = dx⁻¹ • (f (x + dx) - f x) := by
  simp [deltaX1, ha.not_ge]

/-- Second-order biased-upwind finite-difference operator `δ_x^2` for kinetic velocity `a` and
grid spacing `dx`. -/
noncomputable def deltaX2 (a dx : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  dx⁻¹ •
    (if 0 ≤ a then
      (1 / 3 : ℝ) • f (x + dx) + (1 / 2 : ℝ) • f x - f (x - dx) + (1 / 6 : ℝ) • f (x - 2 * dx)
    else
      -(1 / 3 : ℝ) • f (x - dx) - (1 / 2 : ℝ) • f x + f (x + dx) - (1 / 6 : ℝ) • f (x + 2 * dx))

lemma deltaX2_def (a dx : ℝ) (f : ℝ → E) (x : ℝ) :
    deltaX2 a dx f x = dx⁻¹ •
      (if 0 ≤ a then
        (1 / 3 : ℝ) • f (x + dx) + (1 / 2 : ℝ) • f x - f (x - dx) +
          (1 / 6 : ℝ) • f (x - 2 * dx)
      else
        -(1 / 3 : ℝ) • f (x - dx) - (1 / 2 : ℝ) • f x + f (x + dx) -
          (1 / 6 : ℝ) • f (x + 2 * dx)) :=
  rfl

@[simp, grind =]
lemma deltaX2_of_nonneg {a : ℝ} (ha : 0 ≤ a) (dx : ℝ) (f : ℝ → E) (x : ℝ) :
    deltaX2 a dx f x = dx⁻¹ •
      ((1 / 3 : ℝ) • f (x + dx) + (1 / 2 : ℝ) • f x - f (x - dx) +
        (1 / 6 : ℝ) • f (x - 2 * dx)) := by
  simp [deltaX2, ha]

@[simp, grind =]
lemma deltaX2_of_neg {a : ℝ} (ha : a < 0) (dx : ℝ) (f : ℝ → E) (x : ℝ) :
    deltaX2 a dx f x = dx⁻¹ •
      (-(1 / 3 : ℝ) • f (x - dx) - (1 / 2 : ℝ) • f x + f (x + dx) -
        (1 / 6 : ℝ) • f (x + 2 * dx)) := by
  simp [deltaX2, ha.not_ge]

/-- Fourth-order centered finite-difference operator `δ_x^4` (wave-independent) for grid spacing
`dx`. -/
noncomputable def deltaX4 (dx : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  (12 * dx)⁻¹ • (f (x - 2 * dx) - f (x + 2 * dx)) +
    (2 / (3 * dx)) • (f (x + dx) - f (x - dx))

lemma deltaX4_def (dx : ℝ) (f : ℝ → E) (x : ℝ) :
    deltaX4 dx f x =
      (12 * dx)⁻¹ • (f (x - 2 * dx) - f (x + 2 * dx)) +
        (2 / (3 * dx)) • (f (x + dx) - f (x - dx)) := rfl

@[simp, grind =]
lemma deltaX4_apply (dx : ℝ) (f : ℝ → E) (x : ℝ) :
    deltaX4 dx f x =
      (12 * dx)⁻¹ • (f (x - 2 * dx) - f (x + 2 * dx)) +
        (2 / (3 * dx)) • (f (x + dx) - f (x - dx)) := rfl

/-- Fourier symbol `g_1(θ) = 1 - exp (-i θ)` of `δ_x^1` (`a ≥ 0`) at `θ = k Δx`. -/
noncomputable def fourierSymbol1 (θ : ℝ) : ℂ :=
  1 - Complex.exp (-Complex.I * θ)

lemma fourierSymbol1_def (θ : ℝ) :
    fourierSymbol1 θ = 1 - Complex.exp (-Complex.I * θ) := rfl

@[simp, grind =]
lemma fourierSymbol1_apply (θ : ℝ) :
    fourierSymbol1 θ = 1 - Complex.exp (-Complex.I * θ) := rfl

/-- True Fourier symbol `g_2(θ) = (1/3) e^{iθ} + 1/2 - e^{-iθ} + (1/6) e^{-2iθ}` of `δ_x^2`
(`a ≥ 0`) at `θ = k Δx`. -/
noncomputable def fourierSymbol2 (θ : ℝ) : ℂ :=
  (1 / 3 : ℂ) * Complex.exp (Complex.I * θ) + (1 / 2 : ℂ) - Complex.exp (-Complex.I * θ) +
    (1 / 6 : ℂ) * Complex.exp (-2 * Complex.I * θ)

lemma fourierSymbol2_def (θ : ℝ) :
    fourierSymbol2 θ = (1 / 3 : ℂ) * Complex.exp (Complex.I * θ) + (1 / 2 : ℂ) -
      Complex.exp (-Complex.I * θ) + (1 / 6 : ℂ) * Complex.exp (-2 * Complex.I * θ) := rfl

@[simp, grind =]
lemma fourierSymbol2_apply (θ : ℝ) :
    fourierSymbol2 θ = (1 / 3 : ℂ) * Complex.exp (Complex.I * θ) + (1 / 2 : ℂ) -
      Complex.exp (-Complex.I * θ) + (1 / 6 : ℂ) * Complex.exp (-2 * Complex.I * θ) := rfl

/-- Fourth-order centered Fourier symbol `g_4(θ) = i ((4/3) sin θ - (1/6) sin (2θ))`. -/
noncomputable def fourierSymbol4 (θ : ℝ) : ℂ :=
  Complex.I * (((4 / 3 : ℝ) * Real.sin θ - (1 / 6 : ℝ) * Real.sin (2 * θ) : ℝ) : ℂ)

lemma fourierSymbol4_def (θ : ℝ) :
    fourierSymbol4 θ =
      Complex.I * (((4 / 3 : ℝ) * Real.sin θ - (1 / 6 : ℝ) * Real.sin (2 * θ) : ℝ) : ℂ) := rfl

@[simp, grind =]
lemma fourierSymbol4_apply (θ : ℝ) :
    fourierSymbol4 θ =
      Complex.I * (((4 / 3 : ℝ) * Real.sin θ - (1 / 6 : ℝ) * Real.sin (2 * θ) : ℝ) : ℂ) := rfl

/-- Printed variant of `g_2(θ)` appearing in the source (`+ (1/6) e^{2iθ}` instead of
`+ (1/6) e^{-2iθ}`), retained for documenting the Section 4.3 Fourier-symbol erratum. -/
noncomputable def fourierSymbol2Printed (θ : ℝ) : ℂ :=
  (1 / 3 : ℂ) * Complex.exp (Complex.I * θ) + (1 / 2 : ℂ) - Complex.exp (-Complex.I * θ) +
    (1 / 6 : ℂ) * Complex.exp (2 * Complex.I * θ)

lemma fourierSymbol2Printed_def (θ : ℝ) :
    fourierSymbol2Printed θ = (1 / 3 : ℂ) * Complex.exp (Complex.I * θ) + (1 / 2 : ℂ) -
      Complex.exp (-Complex.I * θ) + (1 / 6 : ℂ) * Complex.exp (2 * Complex.I * θ) := rfl

@[simp, grind =]
lemma fourierSymbol2Printed_apply (θ : ℝ) :
    fourierSymbol2Printed θ = (1 / 3 : ℂ) * Complex.exp (Complex.I * θ) + (1 / 2 : ℂ) -
      Complex.exp (-Complex.I * θ) + (1 / 6 : ℂ) * Complex.exp (2 * Complex.I * θ) := rfl

end SpatialDiscretization

end Papers.arxiv_2310_08356
