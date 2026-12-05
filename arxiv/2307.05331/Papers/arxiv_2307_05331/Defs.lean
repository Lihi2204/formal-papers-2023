module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Won-Kwang Park, "Application of MUSIC-type
   imaging for anomaly detection without background information", arXiv:2307.05331 (v1),
   https://arxiv.org/abs/2307.05331v1, DOI: https://doi.org/10.1016/j.camwa.2024.08.015. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Analysis.CylinderFunction.Hankel

/-!
# Core Definitions for MUSIC Microwave Anomaly Detection

This module formalizes the mathematical setup, electromagnetic scattering parameters,
MUSIC subspace operators, and Bessel-series imaging expressions from Section 2 and
Section 3 of Won-Kwang Park, *Application of MUSIC-type imaging for anomaly detection
without background information* (`arXiv:2307.05331v1`).

## Main declarations

- `PlaneVec`: canonical 2D Euclidean coordinate space `EuclideanSpace ℝ (Fin 2)`.
- `unitDir`, `circularAntennaPos`, `antennaDirection`: circular dipole antenna geometry.
- `wavenumberSq`, `principalWavenumber`, `piecewisePermittivity`, `piecewiseConductivity`,
  `contrastFunction`, `anomalyContrast`: background and inclusion electromagnetic parameters.
- `incidentGreen`, `incidentGreenAsymp`: 2D Helmholtz Green's function `(i/4) H_0^{(2)}`
  and its far-field asymptotic approximation.
- `scatteringParameterIntegral`, `scatteringParameterBorn`: exact integral representation and
  Born-approximated scattered-field $S$-parameter.
- `scatteringMatrix`, `unitTestVector`, `asympTestVector`, `phaseScatteringMatrix`:
  multi-static scattering matrix and normalized test vectors.
- `gramNoiseOperator`, `svdNoiseProjector`, `imagingFunction`, `imagingFunctionGram`,
  `imagingFunctionSVD`: noise-subspace operators and MUSIC imaging functions.
- `besselSeriesRemainder`, `besselImagingExprGram`, `besselImagingExprSVD`,
  `shiftedPeakLocation`: Bessel-series representation and shifted peak formula.

## Source correspondence

- `MUSIC.tex`: Section 2 (, equations
  –) and Section 3 (, Theorem
  , equations –).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the distinction between the
rank-1 SVD projector `I - U_1 U_1^*` and the normalized Gram matrix `I - |τ_1|^{-2} K K^*`.
-/

public section

namespace Papers.arxiv_2307_05331

open Complex Real Matrix MeasureTheory
open scoped BigOperators

/-- Canonical two-dimensional Euclidean plane for the region of interest and antenna array. -/
abbrev PlaneVec := EuclideanSpace ℝ (Fin 2)

/-- Unit vector `(cos θ, sin θ)` in `PlaneVec` at polar angle `θ`. -/
noncomputable def unitDir (θ : ℝ) : PlaneVec :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Unfolding formula for `unitDir`. -/
theorem unitDir_def (θ : ℝ) :
    unitDir θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl

/-- First coordinate of `unitDir θ`. -/
@[simp]
theorem unitDir_zero (θ : ℝ) : unitDir θ 0 = Real.cos θ := by rfl

/-- Second coordinate of `unitDir θ`. -/
@[simp]
theorem unitDir_one (θ : ℝ) : unitDir θ 1 = Real.sin θ := by rfl

/-- Location `a_n = R (cos(2π(n+1)/N), sin(2π(n+1)/N))` of the `n`-th antenna on a circular array
of radius `R` with `N` elements (`0`-indexed `n : Fin N` corresponding to `1, ..., N`). -/
noncomputable def circularAntennaPos (R : ℝ) (N : ℕ) (n : Fin N) : PlaneVec :=
  R • unitDir (2 * Real.pi * ((n.1 + 1 : ℕ) : ℝ) / (N : ℝ))

/-- Unfolding formula for `circularAntennaPos`. -/
theorem circularAntennaPos_def (R : ℝ) (N : ℕ) (n : Fin N) :
    circularAntennaPos R N n =
      R • unitDir (2 * Real.pi * ((n.1 + 1 : ℕ) : ℝ) / (N : ℝ)) := by rfl

/-- Unit radial direction `θ_n = a_n / ‖a_n‖` of an antenna at `a_n` (totalized to `0` at `0`). -/
noncomputable def antennaDirection (a : PlaneVec) : PlaneVec :=
  ‖a‖⁻¹ • a

/-- Unfolding formula for `antennaDirection`. -/
theorem antennaDirection_def (a : PlaneVec) : antennaDirection a = ‖a‖⁻¹ • a := by rfl

/-- Complex squared wavenumber `k^2 = ω^2 μ (ε + i σ / ω)` at angular frequency `ω`,
magnetic permeability `μ`, permittivity `ε`, and conductivity `σ`. -/
noncomputable def wavenumberSq (ω μ ε σ : ℝ) : ℂ :=
  (ω : ℂ) ^ 2 * (μ : ℂ) * ((ε : ℂ) + I * ((σ : ℂ) / (ω : ℂ)))

/-- Unfolding formula for `wavenumberSq`. -/
theorem wavenumberSq_def (ω μ ε σ : ℝ) :
    wavenumberSq ω μ ε σ =
      (ω : ℂ) ^ 2 * (μ : ℂ) * ((ε : ℂ) + I * ((σ : ℂ) / (ω : ℂ))) := by rfl

/-- Principal complex wavenumber `k = √(ω^2 μ (ε + i σ / ω))`. -/
noncomputable def principalWavenumber (ω μ ε σ : ℝ) : ℂ :=
  Complex.sqrt (wavenumberSq ω μ ε σ)

/-- Unfolding formula for `principalWavenumber`. -/
theorem principalWavenumber_def (ω μ ε σ : ℝ) :
    principalWavenumber ω μ ε σ = Complex.sqrt (wavenumberSq ω μ ε σ) := by rfl

/-- Piecewise constant permittivity `ε(r)` equal to `ε_star` on the anomaly `D` and `ε_b`
outside `D`. -/
noncomputable def piecewisePermittivity (D : Set PlaneVec) (ε_star ε_b : ℝ) (r : PlaneVec) : ℝ :=
  by classical exact if r ∈ D then ε_star else ε_b

/-- Unfolding formula for `piecewisePermittivity`. -/
theorem piecewisePermittivity_def (D : Set PlaneVec) (ε_star ε_b : ℝ) (r : PlaneVec) :
    piecewisePermittivity D ε_star ε_b r =
      by classical exact if r ∈ D then ε_star else ε_b := by rfl

/-- Evaluation of `piecewisePermittivity` inside `D`. -/
@[simp]
theorem piecewisePermittivity_of_mem {D : Set PlaneVec} {r : PlaneVec} (hr : r ∈ D)
    (ε_star ε_b : ℝ) :
    piecewisePermittivity D ε_star ε_b r = ε_star := by
  classical
  simp [piecewisePermittivity_def, hr]

/-- Evaluation of `piecewisePermittivity` outside `D`. -/
@[simp]
theorem piecewisePermittivity_of_notMem {D : Set PlaneVec} {r : PlaneVec} (hr : r ∉ D)
    (ε_star ε_b : ℝ) :
    piecewisePermittivity D ε_star ε_b r = ε_b := by
  classical
  simp [piecewisePermittivity_def, hr]

/-- Piecewise constant conductivity `σ(r)` equal to `σ_star` on the anomaly `D` and `σ_b`
outside `D`. -/
noncomputable def piecewiseConductivity (D : Set PlaneVec) (σ_star σ_b : ℝ) (r : PlaneVec) : ℝ :=
  by classical exact if r ∈ D then σ_star else σ_b

/-- Unfolding formula for `piecewiseConductivity`. -/
theorem piecewiseConductivity_def (D : Set PlaneVec) (σ_star σ_b : ℝ) (r : PlaneVec) :
    piecewiseConductivity D σ_star σ_b r =
      by classical exact if r ∈ D then σ_star else σ_b := by rfl

/-- Evaluation of `piecewiseConductivity` inside `D`. -/
@[simp]
theorem piecewiseConductivity_of_mem {D : Set PlaneVec} {r : PlaneVec} (hr : r ∈ D)
    (σ_star σ_b : ℝ) :
    piecewiseConductivity D σ_star σ_b r = σ_star := by
  classical
  simp [piecewiseConductivity_def, hr]

/-- Evaluation of `piecewiseConductivity` outside `D`. -/
@[simp]
theorem piecewiseConductivity_of_notMem {D : Set PlaneVec} {r : PlaneVec} (hr : r ∉ D)
    (σ_star σ_b : ℝ) :
    piecewiseConductivity D σ_star σ_b r = σ_b := by
  classical
  simp [piecewiseConductivity_def, hr]

/-- Complex dielectric/conductive contrast `(ε(r) - ε_b)/ε_b + i (σ(r) - σ_b)/(ω ε_b)`. -/
noncomputable def contrastFunction (ω ε_b σ_b : ℝ) (ε σ : PlaneVec → ℝ) (r : PlaneVec) : ℂ :=
  (((ε r - ε_b : ℝ) / ε_b : ℝ) : ℂ) + I * (((σ r - σ_b : ℝ) / (ω * ε_b) : ℝ) : ℂ)

/-- Unfolding formula for `contrastFunction`. -/
theorem contrastFunction_def (ω ε_b σ_b : ℝ) (ε σ : PlaneVec → ℝ) (r : PlaneVec) :
    contrastFunction ω ε_b σ_b ε σ r =
      (((ε r - ε_b : ℝ) / ε_b : ℝ) : ℂ) + I * (((σ r - σ_b : ℝ) / (ω * ε_b) : ℝ) : ℂ) := by rfl

/-- Constant contrast factor `O = (ε_star - ε_b)/ε_b + i (σ_star - σ_b)/(ω ε_b)` of a
homogeneous anomaly with parameters `(ε_star, σ_star)`. -/
noncomputable def anomalyContrast (ω ε_b σ_b ε_star σ_star : ℝ) : ℂ :=
  (((ε_star - ε_b : ℝ) / ε_b : ℝ) : ℂ) + I * (((σ_star - σ_b : ℝ) / (ω * ε_b) : ℝ) : ℂ)

/-- Unfolding formula for `anomalyContrast`. -/
theorem anomalyContrast_def (ω ε_b σ_b ε_star σ_star : ℝ) :
    anomalyContrast ω ε_b σ_b ε_star σ_star =
      (((ε_star - ε_b : ℝ) / ε_b : ℝ) : ℂ) +
        I * (((σ_star - σ_b : ℝ) / (ω * ε_b) : ℝ) : ℂ) := by rfl

/-- Two-dimensional Helmholtz Green's function `u(k, r, r') = (i / 4) H_0^{(2)}(k ‖r - r'‖)`
for `r ≠ r'`, totalized to `0` at `r = r'`. -/
noncomputable def incidentGreen (k : ℂ) (r r' : PlaneVec) : ℂ :=
  if r = r' then 0 else (I / 4) * Complex.hankelH2 0 (k * (‖r - r'‖ : ℂ))

/-- Unfolding formula for `incidentGreen`. -/
theorem incidentGreen_def (k : ℂ) (r r' : PlaneVec) :
    incidentGreen k r r' =
      if r = r' then 0 else (I / 4) * Complex.hankelH2 0 (k * (‖r - r'‖ : ℂ)) := by rfl

/-- Evaluation of `incidentGreen` at `r = r'`. -/
@[simp]
theorem incidentGreen_self (k : ℂ) (r : PlaneVec) : incidentGreen k r r = 0 := by
  simp [incidentGreen_def]

/-- Evaluation of `incidentGreen` for distinct points `r ≠ r'`. -/
theorem incidentGreen_of_ne (k : ℂ) {r r' : PlaneVec} (h : r ≠ r') :
    incidentGreen k r r' = (I / 4) * Complex.hankelH2 0 (k * (‖r - r'‖ : ℂ)) := by
  simp [incidentGreen_def, h]

/-- Far-field asymptotic form `((-1 + i) e^{-i k ‖a‖} / (4 √(k π ‖a‖))) e^{i k ⟨θ_a, r'⟩}`
of `incidentGreen k a r'` for `‖a - r'‖ ≫ 1 / (4 |k|)`. -/
noncomputable def incidentGreenAsymp (k : ℂ) (a r' : PlaneVec) : ℂ :=
  ((-1 + I) * Complex.exp (-I * k * (‖a‖ : ℂ)) /
    (4 * Complex.sqrt (k * (Real.pi : ℂ) * (‖a‖ : ℂ)))) *
    Complex.exp (I * k * (inner ℝ (antennaDirection a) r' : ℂ))

/-- Unfolding formula for `incidentGreenAsymp`. -/
theorem incidentGreenAsymp_def (k : ℂ) (a r' : PlaneVec) :
    incidentGreenAsymp k a r' =
      ((-1 + I) * Complex.exp (-I * k * (‖a‖ : ℂ)) /
        (4 * Complex.sqrt (k * (Real.pi : ℂ) * (‖a‖ : ℂ)))) *
        Complex.exp (I * k * (inner ℝ (antennaDirection a) r' : ℂ)) := by rfl

/-- Exact integral representation of the scattered-field $S$-parameter
`S_scat(n, m)` over the region of interest `Ω`. -/
noncomputable def scatteringParameterIntegral
    (Ω : Set PlaneVec) (k_b : ℂ) (ω μ_b ε_b σ_b : ℝ)
    (ε σ : PlaneVec → ℝ) (eIncDotETot : PlaneVec → ℂ) : ℂ :=
  (I * k_b ^ 2 / (4 * (ω : ℂ) * (μ_b : ℂ))) *
    ∫ r' in Ω, contrastFunction ω ε_b σ_b ε σ r' * eIncDotETot r'

/-- Unfolding formula for `scatteringParameterIntegral`. -/
theorem scatteringParameterIntegral_def
    (Ω : Set PlaneVec) (k_b : ℂ) (ω μ_b ε_b σ_b : ℝ)
    (ε σ : PlaneVec → ℝ) (eIncDotETot : PlaneVec → ℂ) :
    scatteringParameterIntegral Ω k_b ω μ_b ε_b σ_b ε σ eIncDotETot =
      (I * k_b ^ 2 / (4 * (ω : ℂ) * (μ_b : ℂ))) *
        ∫ r' in Ω, contrastFunction ω ε_b σ_b ε σ r' * eIncDotETot r' := by rfl

/-- Born-approximated scattered-field $S$-parameter for a small circular anomaly
of radius `α` centered at `r_star` with parameters `(ε_star, σ_star)`. -/
noncomputable def scatteringParameterBorn
    (k_b : ℂ) (ω μ_b ε_b σ_b ε_star σ_star α : ℝ) (a_m a_n r_star : PlaneVec) : ℂ :=
  (I * (α : ℂ) ^ 2 * k_b ^ 2 * (Real.pi : ℂ) / (4 * (ω : ℂ) * (μ_b : ℂ))) *
    anomalyContrast ω ε_b σ_b ε_star σ_star *
    incidentGreen k_b a_m r_star * incidentGreen k_b a_n r_star

/-- Unfolding formula for `scatteringParameterBorn`. -/
theorem scatteringParameterBorn_def
    (k_b : ℂ) (ω μ_b ε_b σ_b ε_star σ_star α : ℝ) (a_m a_n r_star : PlaneVec) :
    scatteringParameterBorn k_b ω μ_b ε_b σ_b ε_star σ_star α a_m a_n r_star =
      (I * (α : ℂ) ^ 2 * k_b ^ 2 * (Real.pi : ℂ) / (4 * (ω : ℂ) * (μ_b : ℂ))) *
        anomalyContrast ω ε_b σ_b ε_star σ_star *
        incidentGreen k_b a_m r_star * incidentGreen k_b a_n r_star := by rfl

/-- Multi-static scattering matrix `K ∈ ℂ^{N × N}` with zero diagonal and off-diagonal
entries `S_scat(n, m)`. -/
def scatteringMatrix {N : ℕ} (sScat : Fin N → Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n m ↦ if n = m then 0 else sScat n m

/-- Unfolding formula for `scatteringMatrix`. -/
theorem scatteringMatrix_def {N : ℕ} (sScat : Fin N → Fin N → ℂ) :
    scatteringMatrix sScat = Matrix.of fun n m ↦ if n = m then 0 else sScat n m := by rfl

/-- Diagonal entries of `scatteringMatrix` vanish. -/
@[simp]
theorem scatteringMatrix_diag {N : ℕ} (sScat : Fin N → Fin N → ℂ) (n : Fin N) :
    scatteringMatrix sScat n n = 0 := by
  simp [scatteringMatrix_def]

/-- Off-diagonal entries of `scatteringMatrix`. -/
@[simp]
theorem scatteringMatrix_of_ne {N : ℕ} (sScat : Fin N → Fin N → ℂ) {n m : Fin N} (h : n ≠ m) :
    scatteringMatrix sScat n m = sScat n m := by
  simp [scatteringMatrix_def, h]

/-- Unnormalized Green's-function test vector `f(k, r) = [u(k, a_1, r), ..., u(k, a_N, r)]^T`. -/
noncomputable def rawTestVector {N : ℕ} (k : ℂ) (a : Fin N → PlaneVec) (r : PlaneVec) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n ↦ incidentGreen k (a n) r

/-- Unfolding formula for `rawTestVector`. -/
theorem rawTestVector_def {N : ℕ} (k : ℂ) (a : Fin N → PlaneVec) (r : PlaneVec) :
    rawTestVector k a r = WithLp.toLp 2 fun n ↦ incidentGreen k (a n) r := by rfl

/-- Coordinate evaluation of `rawTestVector`. -/
@[simp]
theorem rawTestVector_apply {N : ℕ} (k : ℂ) (a : Fin N → PlaneVec) (r : PlaneVec) (n : Fin N) :
    rawTestVector k a r n = incidentGreen k (a n) r := by rfl

/-- Normalized unit test vector `W(k, r) = f(k, r) / ‖f(k, r)‖`. -/
noncomputable def unitTestVector {N : ℕ} (k : ℂ) (a : Fin N → PlaneVec) (r : PlaneVec) :
    EuclideanSpace ℂ (Fin N) :=
  ‖rawTestVector k a r‖⁻¹ • rawTestVector k a r

/-- Unfolding formula for `unitTestVector`. -/
theorem unitTestVector_def {N : ℕ} (k : ℂ) (a : Fin N → PlaneVec) (r : PlaneVec) :
    unitTestVector k a r = ‖rawTestVector k a r‖⁻¹ • rawTestVector k a r := by rfl

/-- Far-field asymptotic unit test vector `W_asymp(k, r) = N^{-1/2} [e^{i k ⟨θ_n, r⟩}]_{n=1}^N`. -/
noncomputable def asympTestVector {N : ℕ} (k : ℂ) (θ : Fin N → PlaneVec) (r : PlaneVec) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n ↦
    ((Real.sqrt (N : ℝ) : ℂ))⁻¹ * Complex.exp (I * k * (inner ℝ (θ n) r : ℂ))

/-- Unfolding formula for `asympTestVector`. -/
theorem asympTestVector_def {N : ℕ} (k : ℂ) (θ : Fin N → PlaneVec) (r : PlaneVec) :
    asympTestVector k θ r =
      WithLp.toLp 2 fun n ↦
        ((Real.sqrt (N : ℝ) : ℂ))⁻¹ * Complex.exp (I * k * (inner ℝ (θ n) r : ℂ)) := by rfl

/-- Coordinate evaluation of `asympTestVector`. -/
@[simp]
theorem asympTestVector_apply {N : ℕ} (k : ℂ) (θ : Fin N → PlaneVec) (r : PlaneVec) (n : Fin N) :
    asympTestVector k θ r n =
      ((Real.sqrt (N : ℝ) : ℂ))⁻¹ * Complex.exp (I * k * (inner ℝ (θ n) r : ℂ)) := by rfl

/-- Phase vector `v(k_b, r_star) = [e^{i k_b ⟨θ_n, r_star⟩}]_{n=1}^N` spanning the signal
subspace in the far-field Born regime. -/
noncomputable def signalPhaseVector {N : ℕ} (k_b : ℂ) (θ : Fin N → PlaneVec) (r_star : PlaneVec) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n ↦ Complex.exp (I * k_b * (inner ℝ (θ n) r_star : ℂ))

/-- Unfolding formula for `signalPhaseVector`. -/
theorem signalPhaseVector_def {N : ℕ} (k_b : ℂ) (θ : Fin N → PlaneVec) (r_star : PlaneVec) :
    signalPhaseVector k_b θ r_star =
      WithLp.toLp 2 fun n ↦ Complex.exp (I * k_b * (inner ℝ (θ n) r_star : ℂ)) := by rfl

/-- Coordinate evaluation of `signalPhaseVector`. -/
@[simp]
theorem signalPhaseVector_apply {N : ℕ} (k_b : ℂ) (θ : Fin N → PlaneVec) (r_star : PlaneVec)
    (n : Fin N) :
    signalPhaseVector k_b θ r_star n =
      Complex.exp (I * k_b * (inner ℝ (θ n) r_star : ℂ)) := by rfl

/-- Normalized far-field phase scattering matrix `M ∈ ℂ^{N × N}` with zero diagonal and
off-diagonal entries `e^{i k_b ⟨θ_n + θ_m, r_star⟩}`. -/
noncomputable def phaseScatteringMatrix {N : ℕ} (k_b : ℂ) (θ : Fin N → PlaneVec)
    (r_star : PlaneVec) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n m ↦
    if n = m then 0 else Complex.exp (I * k_b * (inner ℝ (θ n + θ m) r_star : ℂ))

/-- Unfolding formula for `phaseScatteringMatrix`. -/
theorem phaseScatteringMatrix_def {N : ℕ} (k_b : ℂ) (θ : Fin N → PlaneVec) (r_star : PlaneVec) :
    phaseScatteringMatrix k_b θ r_star =
      Matrix.of fun n m ↦
        if n = m then 0 else Complex.exp (I * k_b * (inner ℝ (θ n + θ m) r_star : ℂ)) := by rfl

/-- Diagonal entries of `phaseScatteringMatrix` vanish. -/
@[simp]
theorem phaseScatteringMatrix_diag {N : ℕ} (k_b : ℂ) (θ : Fin N → PlaneVec) (r_star : PlaneVec)
    (n : Fin N) :
    phaseScatteringMatrix k_b θ r_star n n = 0 := by
  simp [phaseScatteringMatrix_def]

/-- Off-diagonal entries of `phaseScatteringMatrix`. -/
@[simp]
theorem phaseScatteringMatrix_of_ne {N : ℕ} (k_b : ℂ) (θ : Fin N → PlaneVec) (r_star : PlaneVec)
    {n m : Fin N} (h : n ≠ m) :
    phaseScatteringMatrix k_b θ r_star n m =
      Complex.exp (I * k_b * (inner ℝ (θ n + θ m) r_star : ℂ)) := by
  simp [phaseScatteringMatrix_def, h]

/-- Action of a complex `N × N` matrix `M` on `EuclideanSpace ℂ (Fin N)`. -/
noncomputable def applyMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (w : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (M *ᵥ w.ofLp)

/-- Unfolding formula for `applyMatrix`. -/
theorem applyMatrix_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (w : EuclideanSpace ℂ (Fin N)) :
    applyMatrix M w = WithLp.toLp 2 (M *ᵥ w.ofLp) := by rfl

/-- Coordinate evaluation of `applyMatrix`. -/
@[simp]
theorem applyMatrix_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (w : EuclideanSpace ℂ (Fin N))
    (n : Fin N) :
    applyMatrix M w n = ∑ m : Fin N, M n m * w m := by rfl

/-- Exact rank-1 SVD noise-subspace projection `P_noise = I - u_1 u_1^*` associated with a unit
first left-singular vector `u_1`. -/
noncomputable def svdNoiseProjector {N : ℕ} (u₁ w : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  w - (inner ℂ u₁ w) • u₁

/-- Unfolding formula for `svdNoiseProjector`. -/
theorem svdNoiseProjector_def {N : ℕ} (u₁ w : EuclideanSpace ℂ (Fin N)) :
    svdNoiseProjector u₁ w = w - (inner ℂ u₁ w) • u₁ := by rfl

/-- Gram-normalized noise operator `I - (N - 1)^{-2} M M^*` for the far-field phase matrix. -/
noncomputable def gramNoiseOperator {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (w : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  w - (((N - 1 : ℝ) ^ 2 : ℝ)⁻¹ : ℂ) • applyMatrix (M * Mᴴ) w

/-- Unfolding formula for `gramNoiseOperator`. -/
theorem gramNoiseOperator_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (w : EuclideanSpace ℂ (Fin N)) :
    gramNoiseOperator M w =
      w - (((N - 1 : ℝ) ^ 2 : ℝ)⁻¹ : ℂ) • applyMatrix (M * Mᴴ) w := by rfl

/-- General MUSIC imaging function `F(w) = ‖P w‖⁻¹` for a noise-subspace operator `P`
and test vector `w` (totalized to `0` when `P w = 0`). -/
noncomputable def imagingFunction {N : ℕ}
    (P : EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin N))
    (w : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ‖P w‖⁻¹

/-- Unfolding formula for `imagingFunction`. -/
theorem imagingFunction_def {N : ℕ}
    (P : EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin N))
    (w : EuclideanSpace ℂ (Fin N)) :
    imagingFunction P w = ‖P w‖⁻¹ := by rfl

/-- Asymptotic MUSIC imaging function evaluated with the Gram-normalized noise operator
`I - (N - 1)^{-2} M M^*`. -/
noncomputable def imagingFunctionGram {N : ℕ} (k_b k_a : ℝ) (θ : Fin N → PlaneVec)
    (r_star r : PlaneVec) : ℝ :=
  imagingFunction (gramNoiseOperator (phaseScatteringMatrix (k_b : ℂ) θ r_star))
    (asympTestVector (k_a : ℂ) θ r)

/-- Unfolding formula for `imagingFunctionGram`. -/
theorem imagingFunctionGram_def {N : ℕ} (k_b k_a : ℝ) (θ : Fin N → PlaneVec)
    (r_star r : PlaneVec) :
    imagingFunctionGram k_b k_a θ r_star r =
      imagingFunction (gramNoiseOperator (phaseScatteringMatrix (k_b : ℂ) θ r_star))
        (asympTestVector (k_a : ℂ) θ r) := by rfl

/-- Asymptotic MUSIC imaging function evaluated with the exact rank-1 SVD noise projector
`I - u_1 u_1^*` where `u_1 = N^{-1/2} v(k_b, r_star)`. -/
noncomputable def imagingFunctionSVD {N : ℕ} (k_b k_a : ℝ) (θ : Fin N → PlaneVec)
    (r_star r : PlaneVec) : ℝ :=
  imagingFunction
    (svdNoiseProjector (((Real.sqrt (N : ℝ) : ℂ))⁻¹ • signalPhaseVector (k_b : ℂ) θ r_star))
    (asympTestVector (k_a : ℂ) θ r)

/-- Unfolding formula for `imagingFunctionSVD`. -/
theorem imagingFunctionSVD_def {N : ℕ} (k_b k_a : ℝ) (θ : Fin N → PlaneVec)
    (r_star r : PlaneVec) :
    imagingFunctionSVD k_b k_a θ r_star r =
      imagingFunction
        (svdNoiseProjector (((Real.sqrt (N : ℝ) : ℂ))⁻¹ • signalPhaseVector (k_b : ℂ) θ r_star))
        (asympTestVector (k_a : ℂ) θ r) := by rfl

/-- Nonzero-order Bessel series error term
`E = (1 / N) ∑_{n=1}^N ∑'_{q ∈ ℤ \ {0}} i^q J_q(ρ) e^{i q (θ_n - φ)}`. -/
noncomputable def besselSeriesRemainder {N : ℕ} (ρ φ : ℝ) (θ : Fin N → ℝ) : ℂ :=
  ((N : ℂ))⁻¹ * ∑ n : Fin N, ∑' q : {q : ℤ // q ≠ 0},
    I ^ q.1 * Complex.besselJ q.1 (ρ : ℂ) * Complex.exp (I * (q.1 : ℂ) * ((θ n - φ : ℝ) : ℂ))

/-- Unfolding formula for `besselSeriesRemainder`. -/
theorem besselSeriesRemainder_def {N : ℕ} (ρ φ : ℝ) (θ : Fin N → ℝ) :
    besselSeriesRemainder ρ φ θ =
      ((N : ℂ))⁻¹ * ∑ n : Fin N, ∑' q : {q : ℤ // q ≠ 0},
        I ^ q.1 * Complex.besselJ q.1 (ρ : ℂ) *
          Complex.exp (I * (q.1 : ℂ) * ((θ n - φ : ℝ) : ℂ)) := by rfl

/-- Closed-form Bessel-series imaging formula with the Gram prefactor
`(N^2 - 2N + 1) / (N^2 - 2N)`. -/
noncomputable def besselImagingExprGram {N : ℕ} (ρ φ : ℝ) (θ : Fin N → ℝ) : ℝ :=
  (((N : ℝ) ^ 2 - 2 * (N : ℝ) + 1) / ((N : ℝ) ^ 2 - 2 * (N : ℝ))) *
    (Real.sqrt (1 - ‖Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ‖ ^ 2))⁻¹

/-- Unfolding formula for `besselImagingExprGram`. -/
theorem besselImagingExprGram_def {N : ℕ} (ρ φ : ℝ) (θ : Fin N → ℝ) :
    besselImagingExprGram ρ φ θ =
      (((N : ℝ) ^ 2 - 2 * (N : ℝ) + 1) / ((N : ℝ) ^ 2 - 2 * (N : ℝ))) *
        (Real.sqrt (1 - ‖Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ‖ ^ 2))⁻¹ := by
  rfl

/-- Exact rank-1 SVD Bessel-series imaging formula `(1 - |J_0(ρ) + E|^2)^{-1/2}`
without the finite-array Gram prefactor. -/
noncomputable def besselImagingExprSVD {N : ℕ} (ρ φ : ℝ) (θ : Fin N → ℝ) : ℝ :=
  (Real.sqrt (1 - ‖Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ‖ ^ 2))⁻¹

/-- Unfolding formula for `besselImagingExprSVD`. -/
theorem besselImagingExprSVD_def {N : ℕ} (ρ φ : ℝ) (θ : Fin N → ℝ) :
    besselImagingExprSVD ρ φ θ =
      (Real.sqrt
        (1 - ‖Complex.besselJ 0 (ρ : ℂ) + besselSeriesRemainder ρ φ θ‖ ^ 2))⁻¹ := by rfl

/-- Shifted anomaly peak location `r = (k_b / k_a) r_star` when an inaccurate background
wavenumber `k_a ≠ 0` is used in place of the true wavenumber `k_b`. -/
noncomputable def shiftedPeakLocation (k_b k_a : ℝ) (r_star : PlaneVec) : PlaneVec :=
  (k_b / k_a) • r_star

/-- Unfolding formula for `shiftedPeakLocation`. -/
theorem shiftedPeakLocation_def (k_b k_a : ℝ) (r_star : PlaneVec) :
    shiftedPeakLocation k_b k_a r_star = (k_b / k_a) • r_star := by rfl

end Papers.arxiv_2307_05331
