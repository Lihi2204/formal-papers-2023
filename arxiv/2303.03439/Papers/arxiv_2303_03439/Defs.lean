module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold D. Kim, Chrysoula Tsogka, "Synthetic
   aperture imaging of dispersive targets", arXiv:2303.03439 (v1),
   https://arxiv.org/abs/2303.03439v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Core Definitions for Synthetic Aperture Imaging of Dispersive Targets

Foundational definitions for the dispersive point target model, synthetic aperture radar (SAR)
measurement matrices, Kirchhoff migration (KM) and tunable modified KM imaging functions,
range-shift Taylor coefficients, single- and multi-target phase-compensated frequency responses,
and radar cross-section (RCS) estimators.

## Main declarations

- `Papers.arxiv_2303_03439.farFieldSphericalWave`: leading far-field scattered spherical wave.
- `Papers.arxiv_2303_03439.radarCrossSection`: monostatic radar cross-section `4π |ϱ(ω)|^2`.
- `Papers.arxiv_2303_03439.pointTargetScatteredField`: classical point target scattered field.
- `Papers.arxiv_2303_03439.dispersivePointTargetScatteredField`: dispersive point target field.
- `Papers.arxiv_2303_03439.flightPathPos`: emitter/receiver position along a linear aperture.
- `Papers.arxiv_2303_03439.sarMeasurementEntry`, `sarMeasurementMatrix`: single-target SAR data.
- `Papers.arxiv_2303_03439.kirchhoffMigration`, `modifiedKirchhoffMigration`:
  KM imaging functions.
- `Papers.arxiv_2303_03439.rangeKernel`, `rescaledRangeKernel`,
  `dirichletRangeKernel`: range-shift kernels `a(y)`, `A(Y)`, and `Ψ_r^M(Y)`.
- `Papers.arxiv_2303_03439.rangeShiftAlpha1`, `rangeShiftAlpha2`, `rangeShiftEstimate`:
  quadratic critical-point range-shift estimate `Ŷ = -3(M - 1) α₁ / α₂`.
- `Papers.arxiv_2303_03439.backpropagatedResponse`, `estimatedRcs`: single-target RCS recovery.
- `Papers.arxiv_2303_03439.multiTargetMeasurementMatrix`, `multiTargetCouplingMatrix`,
  `approxMultiTargetCouplingMatrix`, `multiTargetEstimatedRcs`: multi-target SAR and RCS recovery.

## Source correspondence

- `KimTsogka-2023-arXiv.tex` Section 2, Equations (1)–(4).
- `KimTsogka-2023-arXiv.tex` Section 3, Equation (5).
- `KimTsogka-2023-arXiv.tex` Section 4, Equations (6)–(26).
- `KimTsogka-2023-arXiv.tex` Section 5, Equations (27)–(35).

## Formalization Notes

- None in the core definitions of this module; algebraic and index discrepancies in derived
  equations are documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2303_03439

open Complex Real

/-- Three-dimensional Euclidean space `ℝ³` carrying emitter, receiver, and target coordinates. -/
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-! ### Section 2: Scattering by a particle and dispersive point target model -/

/-- Leading far-field scattered wave `f(ô, î; ω) exp(i ω R / c) / R` at distance `R` from a
particle, for observation direction `oHat`, incident direction `iHat`, frequency `ω`, and wave
speed `c`. -/
noncomputable def farFieldSphericalWave (f : Space3 → Space3 → ℝ → ℂ)
    (oHat iHat : Space3) (ω R c : ℝ) : ℂ :=
  f oHat iHat ω * Complex.exp (Complex.I * (ω * R / c)) / (R : ℂ)

theorem farFieldSphericalWave_def (f : Space3 → Space3 → ℝ → ℂ)
    (oHat iHat : Space3) (ω R c : ℝ) :
    farFieldSphericalWave f oHat iHat ω R c =
      f oHat iHat ω * Complex.exp (Complex.I * (ω * R / c)) / (R : ℂ) := rfl

/-- Monostatic radar cross-section `σ_RCS(ω) = 4π |ϱ(ω)|^2` associated with a backscattering
amplitude or frequency-dependent reflectivity `ϱ`. -/
noncomputable def radarCrossSection (ϱ : ℝ → ℂ) (ω : ℝ) : ℝ :=
  4 * Real.pi * Complex.normSq (ϱ ω)

theorem radarCrossSection_def (ϱ : ℝ → ℂ) (ω : ℝ) :
    radarCrossSection ϱ ω = 4 * Real.pi * Complex.normSq (ϱ ω) := rfl

theorem radarCrossSection_nonneg (ϱ : ℝ → ℂ) (ω : ℝ) :
    0 ≤ radarCrossSection ϱ ω := by
  rw [radarCrossSection_def]
  exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)

/-- Classical frequency-independent point target scattered field
`ρ (exp(i ω ‖x - y‖ / c) / (4π ‖x - y‖)) U_inc(y)`. -/
noncomputable def pointTargetScatteredField (ρ : ℂ) (y x : Space3) (ω c : ℝ)
    (uInc : Space3 → ℂ) : ℂ :=
  ρ * (Complex.exp (Complex.I * (ω * ‖x - y‖ / c)) / (4 * Real.pi * ‖x - y‖ : ℝ)) * uInc y

theorem pointTargetScatteredField_def (ρ : ℂ) (y x : Space3) (ω c : ℝ)
    (uInc : Space3 → ℂ) :
    pointTargetScatteredField ρ y x ω c uInc =
      ρ * (Complex.exp (Complex.I * (ω * ‖x - y‖ / c)) / (4 * Real.pi * ‖x - y‖ : ℝ)) * uInc y :=
  rfl

/-- Dispersive point target scattered field with frequency-dependent reflectivity `ϱ(ω)`. -/
noncomputable def dispersivePointTargetScatteredField (ϱ : ℝ → ℂ) (y x : Space3) (ω c : ℝ)
    (uInc : Space3 → ℂ) : ℂ :=
  ϱ ω * (Complex.exp (Complex.I * (ω * ‖x - y‖ / c)) / (4 * Real.pi * ‖x - y‖ : ℝ)) * uInc y

theorem dispersivePointTargetScatteredField_def (ϱ : ℝ → ℂ) (y x : Space3) (ω c : ℝ)
    (uInc : Space3 → ℂ) :
    dispersivePointTargetScatteredField ϱ y x ω c uInc =
      ϱ ω * (Complex.exp (Complex.I * (ω * ‖x - y‖ / c)) / (4 * Real.pi * ‖x - y‖ : ℝ)) *
        uInc y := rfl

/-- When `ϱ(ω) = ρ` is independent of frequency, the dispersive point target model reduces to the
classical point target model. -/
theorem dispersivePointTargetScatteredField_const (ρ : ℂ) (y x : Space3) (ω c : ℝ)
    (uInc : Space3 → ℂ) :
    dispersivePointTargetScatteredField (fun _ ↦ ρ) y x ω c uInc =
      pointTargetScatteredField ρ y x ω c uInc := rfl

/-! ### Section 3: Synthetic aperture imaging -/

/-- Emitter/receiver position `x_n = (ξ_n, L sin θ, L cos θ)` along a linear synthetic aperture of
length `a` at slant range `L` and look angle `θ`, where `ξ_n = -a/2 + a n / (N - 1)` for
`n : Fin N`. -/
noncomputable def flightPathPos (a L θ : ℝ) (N : ℕ) (n : Fin N) : Space3 :=
  !₂[-a / 2 + a * (n : ℝ) / ((N : ℝ) - 1), L * Real.sin θ, L * Real.cos θ]

theorem flightPathPos_def (a L θ : ℝ) (N : ℕ) (n : Fin N) :
    flightPathPos a L θ N n =
      !₂[-a / 2 + a * (n : ℝ) / ((N : ℝ) - 1), L * Real.sin θ, L * Real.cos θ] := rfl

@[simp]
theorem flightPathPos_zero (a L θ : ℝ) (N : ℕ) (n : Fin N) :
    flightPathPos a L θ N n 0 = -a / 2 + a * (n : ℝ) / ((N : ℝ) - 1) := rfl

@[simp]
theorem flightPathPos_one (a L θ : ℝ) (N : ℕ) (n : Fin N) :
    flightPathPos a L θ N n 1 = L * Real.sin θ := rfl

@[simp]
theorem flightPathPos_two (a L θ : ℝ) (N : ℕ) (n : Fin N) :
    flightPathPos a L θ N n 2 = L * Real.cos θ := rfl

/-- Single-target SAR measurement entry
`d_{mn} = ϱ₀(ω_m) exp(i 2 ω_m ‖x_n - y₀‖ / c) / (4π ‖x_n - y₀‖)^2`. -/
noncomputable def sarMeasurementEntry (ϱ₀ : ℝ → ℂ) (y₀ x : Space3) (ω c : ℝ) : ℂ :=
  ϱ₀ ω * Complex.exp (Complex.I * (2 * ω * ‖x - y₀‖ / c)) / ((4 * Real.pi * ‖x - y₀‖) ^ 2 : ℝ)

theorem sarMeasurementEntry_def (ϱ₀ : ℝ → ℂ) (y₀ x : Space3) (ω c : ℝ) :
    sarMeasurementEntry ϱ₀ y₀ x ω c =
      ϱ₀ ω * Complex.exp (Complex.I * (2 * ω * ‖x - y₀‖ / c)) /
        ((4 * Real.pi * ‖x - y₀‖) ^ 2 : ℝ) := rfl

/-- SAR data matrix `D ∈ ℂ^{M × N}` for a single dispersive point target at `y₀` with reflectivity
`ϱ₀`, sampled at frequencies `ω` and sensor locations `x`. -/
noncomputable def sarMeasurementMatrix {M N : ℕ} (ϱ₀ : ℝ → ℂ) (y₀ : Space3)
    (x : Fin N → Space3) (ω : Fin M → ℝ) (c : ℝ) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦ sarMeasurementEntry ϱ₀ y₀ (x n) (ω m) c

@[simp]
theorem sarMeasurementMatrix_apply {M N : ℕ} (ϱ₀ : ℝ → ℂ) (y₀ : Space3)
    (x : Fin N → Space3) (ω : Fin M → ℝ) (c : ℝ) (m : Fin M) (n : Fin N) :
    sarMeasurementMatrix ϱ₀ y₀ x ω c m n = sarMeasurementEntry ϱ₀ y₀ (x n) (ω m) c := rfl

/-! ### Section 4: Kirchhoff migration and range shift -/

/-- Kirchhoff migration (KM) imaging function
`I^KM(y) = ∑_{m,n} d_{mn} exp(-i 2 ω_m ‖x_n - y‖ / c)`. -/
noncomputable def kirchhoffMigration {M N : ℕ} (D : Matrix (Fin M) (Fin N) ℂ)
    (x : Fin N → Space3) (ω : Fin M → ℝ) (c : ℝ) (y : Space3) : ℂ :=
  ∑ m : Fin M, ∑ n : Fin N, D m n * Complex.exp (-Complex.I * (2 * ω m * ‖x n - y‖ / c))

theorem kirchhoffMigration_def {M N : ℕ} (D : Matrix (Fin M) (Fin N) ℂ)
    (x : Fin N → Space3) (ω : Fin M → ℝ) (c : ℝ) (y : Space3) :
    kirchhoffMigration D x ω c y =
      ∑ m : Fin M, ∑ n : Fin N, D m n * Complex.exp (-Complex.I * (2 * ω m * ‖x n - y‖ / c)) :=
  rfl

/-- Modified tunable KM transformation `I_ε^KM = ε / (1 - (1 - ε) Ĩ^KM)` for resolution parameter
`ε` and normalized image value `u`. -/
noncomputable def modifiedKirchhoffMigration (ε u : ℝ) : ℝ :=
  ε / (1 - (1 - ε) * u)

theorem modifiedKirchhoffMigration_def (ε u : ℝ) :
    modifiedKirchhoffMigration ε u = ε / (1 - (1 - ε) * u) := rfl

/-- Equispaced wavenumber grid `k_m = k₀ + (2π B / c)(-1/2 + m / (M - 1))` for `m : Fin M`. -/
noncomputable def wavenumberGrid (k₀ B c : ℝ) (M : ℕ) (m : Fin M) : ℝ :=
  k₀ + (2 * Real.pi * B / c) * (-1 / 2 + (m : ℝ) / ((M : ℝ) - 1))

theorem wavenumberGrid_def (k₀ B c : ℝ) (M : ℕ) (m : Fin M) :
    wavenumberGrid k₀ B c M m =
      k₀ + (2 * Real.pi * B / c) * (-1 / 2 + (m : ℝ) / ((M : ℝ) - 1)) := rfl

/-- Range-profile exponential sum `a(y) = ∑_{m=0}^{M-1} ϱ_m exp(i 2 k_m y sin θ)`. -/
noncomputable def rangeKernel {M : ℕ} (ϱ : Fin M → ℂ) (k : Fin M → ℝ) (θ y : ℝ) : ℂ :=
  ∑ m : Fin M, ϱ m * Complex.exp (Complex.I * (2 * k m * y * Real.sin θ))

theorem rangeKernel_def {M : ℕ} (ϱ : Fin M → ℂ) (k : Fin M → ℝ) (θ y : ℝ) :
    rangeKernel ϱ k θ y =
      ∑ m : Fin M, ϱ m * Complex.exp (Complex.I * (2 * k m * y * Real.sin θ)) := rfl

/-- Dimensionless rescaled range-profile sum
`A(Y) = ∑_{m=0}^{M-1} ϱ_m exp(i (-1 + 2 m / (M - 1)) Y)`. -/
noncomputable def rescaledRangeKernel {M : ℕ} (ϱ : Fin M → ℂ) (Y : ℝ) : ℂ :=
  ∑ m : Fin M,
    ϱ m * Complex.exp (Complex.I * ((-1 + 2 * (m : ℝ) / ((M : ℝ) - 1)) * Y))

theorem rescaledRangeKernel_def {M : ℕ} (ϱ : Fin M → ℂ) (Y : ℝ) :
    rescaledRangeKernel ϱ Y =
      ∑ m : Fin M,
        ϱ m * Complex.exp (Complex.I * ((-1 + 2 * (m : ℝ) / ((M : ℝ) - 1)) * Y)) := rfl

/-- Dirichlet-type summation-by-parts kernel
`Ψ_r^M(Y) = sin((M - r) Y / (M - 1)) / sin(Y / (M - 1))` with continuous removable-singularity
extension `(M - r) * cos(Y / (M - 1))^(M - r - 1)` when `sin(Y / (M - 1)) = 0`. -/
noncomputable def dirichletRangeKernel (M r : ℕ) (Y : ℝ) : ℝ :=
  if Real.sin (Y / ((M : ℝ) - 1)) = 0 then
    ((M : ℝ) - (r : ℝ)) * Real.cos (Y / ((M : ℝ) - 1)) ^ (M - r - 1)
  else Real.sin (((M : ℝ) - (r : ℝ)) * Y / ((M : ℝ) - 1)) / Real.sin (Y / ((M : ℝ) - 1))

theorem dirichletRangeKernel_def (M r : ℕ) (Y : ℝ) :
    dirichletRangeKernel M r Y =
      if Real.sin (Y / ((M : ℝ) - 1)) = 0 then
        ((M : ℝ) - (r : ℝ)) * Real.cos (Y / ((M : ℝ) - 1)) ^ (M - r - 1)
      else Real.sin (((M : ℝ) - (r : ℝ)) * Y / ((M : ℝ) - 1)) /
        Real.sin (Y / ((M : ℝ) - 1)) := rfl

/-- Backward reflectivity difference `Δϱ_m = ϱ_m - ϱ_{m-1}` with `ϱ_{-1} = 0`. -/
def reflectivityDiff {M : ℕ} (ϱ : Fin M → ℂ) (m : Fin M) : ℂ :=
  if h : (m : ℕ) = 0 then ϱ m
  else ϱ m - ϱ ⟨(m : ℕ) - 1, by omega⟩

theorem reflectivityDiff_zero {M : ℕ} (ϱ : Fin M → ℂ) (hM : 0 < M) :
    reflectivityDiff ϱ ⟨0, hM⟩ = ϱ ⟨0, hM⟩ := by
  simp [reflectivityDiff]

theorem reflectivityDiff_succ {M : ℕ} (ϱ : Fin M → ℂ) (k : ℕ) (hk : k + 1 < M) :
    reflectivityDiff ϱ ⟨k + 1, hk⟩ = ϱ ⟨k + 1, hk⟩ - ϱ ⟨k, by omega⟩ := by
  simp [reflectivityDiff]

/-- First-order Taylor coefficient `α₁` for the quadratic approximation of `|A(Y)|^2` around
`Y = 0` (with corrected conjugation `Δϱ_m^* Δϱ_r` on 0-indexed `m < r < M`). -/
noncomputable def rangeShiftAlpha1 {M : ℕ} (ϱ : Fin M → ℂ) : ℝ :=
  ∑ m : Fin M, ∑ r : Fin M,
    if m < r then
      (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).im *
        ((r : ℝ) - (m : ℝ)) * ((M : ℝ) - (m : ℝ)) * ((M : ℝ) - (r : ℝ))
    else 0

theorem rangeShiftAlpha1_def {M : ℕ} (ϱ : Fin M → ℂ) :
    rangeShiftAlpha1 ϱ =
      ∑ m : Fin M, ∑ r : Fin M,
        if m < r then
          (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).im *
            ((r : ℝ) - (m : ℝ)) * ((M : ℝ) - (m : ℝ)) * ((M : ℝ) - (r : ℝ))
        else 0 := rfl

/-- Second-order Taylor coefficient `α₂` for the quadratic approximation of `|A(Y)|^2` around
`Y = 0` (with corrected quartic cross-term polynomial in `d_m = M - m`, `d_r = M - r`). -/
noncomputable def rangeShiftAlpha2 {M : ℕ} (ϱ : Fin M → ℂ) : ℝ :=
  (∑ m : Fin M,
    Complex.normSq (reflectivityDiff ϱ m) * (((M : ℝ) - (m : ℝ)) ^ 4 - ((M : ℝ) - (m : ℝ)) ^ 2)) +
  ∑ m : Fin M, ∑ r : Fin M,
    if m < r then
      (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).re *
        (((M : ℝ) - (m : ℝ)) * ((M : ℝ) - (r : ℝ)) *
          (3 * ((r : ℝ) - (m : ℝ)) ^ 2 + ((M : ℝ) - (m : ℝ)) ^ 2 + ((M : ℝ) - (r : ℝ)) ^ 2 - 2))
    else 0

theorem rangeShiftAlpha2_def {M : ℕ} (ϱ : Fin M → ℂ) :
    rangeShiftAlpha2 ϱ =
      (∑ m : Fin M,
        Complex.normSq (reflectivityDiff ϱ m) *
          (((M : ℝ) - (m : ℝ)) ^ 4 - ((M : ℝ) - (m : ℝ)) ^ 2)) +
      ∑ m : Fin M, ∑ r : Fin M,
        if m < r then
          (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).re *
            (((M : ℝ) - (m : ℝ)) * ((M : ℝ) - (r : ℝ)) *
              (3 * ((r : ℝ) - (m : ℝ)) ^ 2 + ((M : ℝ) - (m : ℝ)) ^ 2 +
                ((M : ℝ) - (r : ℝ)) ^ 2 - 2))
        else 0 := rfl

/-- Quadratic critical-point range-shift estimate `Ŷ = -3 (M - 1) α₁ / α₂`. -/
noncomputable def rangeShiftEstimate {M : ℕ} (ϱ : Fin M → ℂ) : ℝ :=
  -3 * ((M : ℝ) - 1) * rangeShiftAlpha1 ϱ / rangeShiftAlpha2 ϱ

theorem rangeShiftEstimate_def {M : ℕ} (ϱ : Fin M → ℂ) :
    rangeShiftEstimate ϱ = -3 * ((M : ℝ) - 1) * rangeShiftAlpha1 ϱ / rangeShiftAlpha2 ϱ := rfl

/-! ### Section 4.2 & Section 5: Backpropagated response, RCS recovery, and multiple targets -/

/-- Phase-compensated backpropagated frequency response
`φ_m(ŷ) = (1 / N) ∑_n d_{mn} (4π ‖x_n - ŷ‖)^2 exp(-i 2 ω_m ‖x_n - ŷ‖ / c)`. -/
noncomputable def backpropagatedResponse {M N : ℕ} (D : Matrix (Fin M) (Fin N) ℂ)
    (x : Fin N → Space3) (ω : Fin M → ℝ) (c : ℝ) (yHat : Space3) (m : Fin M) : ℂ :=
  (1 / (N : ℂ)) * ∑ n : Fin N,
    D m n * (((4 * Real.pi * ‖x n - yHat‖) ^ 2 : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (2 * ω m * ‖x n - yHat‖ / c))

theorem backpropagatedResponse_def {M N : ℕ} (D : Matrix (Fin M) (Fin N) ℂ)
    (x : Fin N → Space3) (ω : Fin M → ℝ) (c : ℝ) (yHat : Space3) (m : Fin M) :
    backpropagatedResponse D x ω c yHat m =
      (1 / (N : ℂ)) * ∑ n : Fin N,
        D m n * (((4 * Real.pi * ‖x n - yHat‖) ^ 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (2 * ω m * ‖x n - yHat‖ / c)) := rfl

/-- Single-target RCS estimator `σ̂_RCS(ω_m) = 4π |φ_m|^2`. -/
noncomputable def estimatedRcs {M : ℕ} (φ : Fin M → ℂ) (m : Fin M) : ℝ :=
  4 * Real.pi * Complex.normSq (φ m)

theorem estimatedRcs_def {M : ℕ} (φ : Fin M → ℂ) (m : Fin M) :
    estimatedRcs φ m = 4 * Real.pi * Complex.normSq (φ m) := rfl

/-- Multi-target SAR data matrix `d_{mn} = ∑_{q=1}^Q ϱ_q(ω_m) exp(i 2 ω_m ‖x_n - y_q‖ / c) /
(4π ‖x_n - y_q‖)^2` for `Q` independently scattering targets. -/
noncomputable def multiTargetMeasurementMatrix {M N Q : ℕ} (ϱ : Fin Q → ℝ → ℂ)
    (y : Fin Q → Space3) (x : Fin N → Space3) (ω : Fin M → ℝ) (c : ℝ) :
    Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦ ∑ q : Fin Q, sarMeasurementEntry (ϱ q) (y q) (x n) (ω m) c

@[simp]
theorem multiTargetMeasurementMatrix_apply {M N Q : ℕ} (ϱ : Fin Q → ℝ → ℂ)
    (y : Fin Q → Space3) (x : Fin N → Space3) (ω : Fin M → ℝ) (c : ℝ)
    (m : Fin M) (n : Fin N) :
    multiTargetMeasurementMatrix ϱ y x ω c m n =
      ∑ q : Fin Q, sarMeasurementEntry (ϱ q) (y q) (x n) (ω m) c := rfl

/-- Exact multi-target coupling matrix
`a_{pq}(ω) = (1 / N) ∑_n (‖x_n - ŷ_p‖^2 / ‖x_n - y_q‖^2) exp(i 2 ω (‖x_n - y_q‖ - ‖x_n - ŷ_p‖) /
c)`. -/
noncomputable def multiTargetCouplingMatrix {N Q : ℕ} (y yHat : Fin Q → Space3)
    (x : Fin N → Space3) (ω c : ℝ) : Matrix (Fin Q) (Fin Q) ℂ :=
  Matrix.of fun p q ↦
    (1 / (N : ℂ)) * ∑ n : Fin N,
      (((‖x n - yHat p‖ ^ 2 / ‖x n - y q‖ ^ 2 : ℝ)) : ℂ) *
        Complex.exp (Complex.I * (2 * ω * (‖x n - y q‖ - ‖x n - yHat p‖) / c))

@[simp]
theorem multiTargetCouplingMatrix_apply {N Q : ℕ} (y yHat : Fin Q → Space3)
    (x : Fin N → Space3) (ω c : ℝ) (p q : Fin Q) :
    multiTargetCouplingMatrix y yHat x ω c p q =
      (1 / (N : ℂ)) * ∑ n : Fin N,
        (((‖x n - yHat p‖ ^ 2 / ‖x n - y q‖ ^ 2 : ℝ)) : ℂ) *
          Complex.exp (Complex.I * (2 * ω * (‖x n - y q‖ - ‖x n - yHat p‖) / c)) := rfl

/-- Approximate multi-target coupling matrix `ã_{pq}(ω)` obtained by replacing exact target
locations `y_q` with predicted locations `ŷ_q`. -/
noncomputable def approxMultiTargetCouplingMatrix {N Q : ℕ} (yHat : Fin Q → Space3)
    (x : Fin N → Space3) (ω c : ℝ) : Matrix (Fin Q) (Fin Q) ℂ :=
  multiTargetCouplingMatrix yHat yHat x ω c

theorem approxMultiTargetCouplingMatrix_def {N Q : ℕ} (yHat : Fin Q → Space3)
    (x : Fin N → Space3) (ω c : ℝ) :
    approxMultiTargetCouplingMatrix yHat x ω c =
      multiTargetCouplingMatrix yHat yHat x ω c := rfl

/-- Multi-target RCS estimate `4π |ϱ̃_q|^2` from the approximate linear system solution
`ϱ̃`. -/
noncomputable def multiTargetEstimatedRcs {Q : ℕ} (ϱTilde : Fin Q → ℂ) (q : Fin Q) : ℝ :=
  4 * Real.pi * Complex.normSq (ϱTilde q)

theorem multiTargetEstimatedRcs_def {Q : ℕ} (ϱTilde : Fin Q → ℂ) (q : Fin Q) :
    multiTargetEstimatedRcs ϱTilde q = 4 * Real.pi * Complex.normSq (ϱTilde q) := rfl

end Papers.arxiv_2303_03439

end
