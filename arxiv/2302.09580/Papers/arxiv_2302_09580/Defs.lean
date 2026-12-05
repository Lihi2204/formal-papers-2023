module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionissios T. Hristopulos, "Non-Separable
   Covariance Kernels for Spatiotemporal Gaussian Processes Based on a Hybrid Spectral Method
   and the Harmonic Oscillator", arXiv:2302.09580, https://arxiv.org/abs/2302.09580, DOI:
   https://doi.org/10.1109/tit.2023.3321215. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.RadialEuclidean
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian

/-!
# Spatiotemporal Covariance, Hybrid Spectral, and Quadratic-Dispersion LDHO Definitions

Core definitions for stationary spatiotemporal covariance kernels, physics-normalized space-time
Fourier transforms, the hybrid spectral generative-ODE framework, temporal stochastic linear damped
harmonic oscillator (LDHO) spectral densities and covariance kernels, quadratic-dispersion
spatiotemporal LDHO covariance kernels across underdamped, overdamped, and critically damped
regimes, full reflection symmetry, frozen-field advection, Gneiting kernels, and the space-time
interaction ratio.

## Main declarations

* `Papers.arxiv_2302_09580.kernelGramMatrix`, `Papers.arxiv_2302_09580.IsNonnegDefinite`,
  `Papers.arxiv_2302_09580.IsPosDefinite`, `Papers.arxiv_2302_09580.stationaryLagKernel`,
  `Papers.arxiv_2302_09580.spatiotemporalLagKernel`.
* `Papers.arxiv_2302_09580.spacetimeFT`, `Papers.arxiv_2302_09580.spacetimeIFT`,
  `Papers.arxiv_2302_09580.temporalFourierMode`,
  `Papers.arxiv_2302_09580.IsRadialSpatiotemporal`,
  `Papers.arxiv_2302_09580.spatialMarginal`, `Papers.arxiv_2302_09580.temporalMarginal`,
  `Papers.arxiv_2302_09580.evenGenerativeODEOp`, `Papers.arxiv_2302_09580.evenCharPoly`.
* `Papers.arxiv_2302_09580.ldhoOmega0`, `Papers.arxiv_2302_09580.ldhoTauC`,
  `Papers.arxiv_2302_09580.ldhoSigma`, `Papers.arxiv_2302_09580.ldhoCritFriction`,
  `Papers.arxiv_2302_09580.ldhoOmegaD`, `Papers.arxiv_2302_09580.ldhoSpectralEta`,
  `Papers.arxiv_2302_09580.ldhoSpectral`, `Papers.arxiv_2302_09580.ldhoTemporalUnder`,
  `Papers.arxiv_2302_09580.ldhoTauSlow`, `Papers.arxiv_2302_09580.ldhoTauFast`,
  `Papers.arxiv_2302_09580.ldhoTemporalOver`, `Papers.arxiv_2302_09580.ldhoTemporalCrit`.
* `Papers.arxiv_2302_09580.ldhoDispersedSpectral`, `Papers.arxiv_2302_09580.quadDispersionB`,
  `Papers.arxiv_2302_09580.quadDispersionA`, `Papers.arxiv_2302_09580.ldhoQuadSpectralRadial`,
  `Papers.arxiv_2302_09580.ldhoC0`, `Papers.arxiv_2302_09580.ldhoQuadKappaSq`,
  `Papers.arxiv_2302_09580.ldhoQuadLambdaSq`, `Papers.arxiv_2302_09580.ldhoQuadPhi`,
  `Papers.arxiv_2302_09580.ldhoQuadGre`, `Papers.arxiv_2302_09580.ldhoQuadGim`,
  `Papers.arxiv_2302_09580.ldhoQuadUnder`, `Papers.arxiv_2302_09580.ldhoQuadUnderPaper`,
  `Papers.arxiv_2302_09580.ldhoQuadVLRT`, `Papers.arxiv_2302_09580.ldhoQuadVLRTPaper`,
  `Papers.arxiv_2302_09580.ldhoBetaSlow`, `Papers.arxiv_2302_09580.ldhoBetaFast`,
  `Papers.arxiv_2302_09580.ldhoQuadOver`, `Papers.arxiv_2302_09580.ldhoQuadCrit`.
* `Papers.arxiv_2302_09580.IsFullySymmetric`, `Papers.arxiv_2302_09580.frozenFieldKernel`,
  `Papers.arxiv_2302_09580.gneitingKernel`, `Papers.arxiv_2302_09580.interactionRatio`.

## Source correspondence

* `IEEE-IT-22-0886-Final_Eprint.tex` (`arXiv:2302.09580`):
  - Section II: `kernelGramMatrix`, `IsNonnegDefinite`, `IsPosDefinite`,
    `spacetimeFT`, `spacetimeIFT`,
    `IsRadialSpatiotemporal`, `spatialMarginal` and `temporalMarginal`.
  - Section III: `ldhoOmega0`, `ldhoTauC`, `ldhoSigma`, `ldhoCritFriction`,
    `ldhoOmegaD`, `ldhoSpectralEta`,
    `ldhoSpectral`, `ldhoTemporalUnder`,
    `ldhoTauSlow` and `ldhoTauFast`, `ldhoTemporalOver`, `ldhoTemporalCrit`.
  - Section IV: `temporalFourierMode`, `evenGenerativeODEOp`,
    `evenCharPoly`.
  - Section V: `ldhoDispersedSpectral`, `quadDispersionB`, `quadDispersionA`,
    `ldhoQuadSpectralRadial`, `ldhoQuadUnder`, `ldhoQuadVLRT`, `ldhoQuadOver`, `ldhoQuadCrit`.
  - Section VI: `IsFullySymmetric`, `frozenFieldKernel`,
    `gneitingKernel`, `interactionRatio`.

## Formalization Notes

Both the Fourier-exact expressions (`ldhoQuadUnder`, `ldhoQuadVLRT`) and the literal printed
formulas (`ldhoQuadUnderPaper`, `ldhoQuadVLRTPaper`) are defined here; see
`Papers/arxiv_2302_09580/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09580

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace Real

/-! ### 1. Covariance Kernels, Space-Time Fourier Transforms, and Hybrid Spectral Operators -/

/-- The `n × n` covariance (Gram) matrix `[C]_{i,j} = C (x i) (x j)` on sample points `x`. -/
def kernelGramMatrix {X : Type*} {n : ℕ} (C : X → X → ℝ) (x : Fin n → X) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ C (x i) (x j)

theorem kernelGramMatrix_def {X : Type*} {n : ℕ} (C : X → X → ℝ) (x : Fin n → X) :
    kernelGramMatrix C x = Matrix.of fun i j ↦ C (x i) (x j) := by rfl

@[simp]
theorem kernelGramMatrix_apply {X : Type*} {n : ℕ} (C : X → X → ℝ) (x : Fin n → X)
    (i j : Fin n) : kernelGramMatrix C x i j = C (x i) (x j) := by rfl

/-- Non-negative definiteness of a real two-point kernel `C : X → X → ℝ`: every finite real
quadratic form `∑ i, ∑ j, v i * C (x i) (x j) * v j` is nonnegative. -/
def IsNonnegDefinite {X : Type*} (C : X → X → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X) (v : Fin n → ℝ),
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * C (x i) (x j) * v j

theorem isNonnegDefinite_def {X : Type*} (C : X → X → ℝ) :
    IsNonnegDefinite C = ∀ (n : ℕ) (x : Fin n → X) (v : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * C (x i) (x j) * v j := by rfl

@[simp]
theorem isNonnegDefinite_iff {X : Type*} {C : X → X → ℝ} :
    IsNonnegDefinite C ↔ ∀ (n : ℕ) (x : Fin n → X) (v : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * C (x i) (x j) * v j := by rfl

/-- Strict positive definiteness of a real two-point kernel `C : X → X → ℝ` on pairwise distinct
sample points `x₁, …, xₙ` for every nonzero real vector `v ≠ 0`. -/
def IsPosDefinite {X : Type*} (C : X → X → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X), Function.Injective x →
    ∀ v : Fin n → ℝ, v ≠ 0 → 0 < ∑ i : Fin n, ∑ j : Fin n, v i * C (x i) (x j) * v j

theorem isPosDefinite_def {X : Type*} (C : X → X → ℝ) :
    IsPosDefinite C = ∀ (n : ℕ) (x : Fin n → X), Function.Injective x →
      ∀ v : Fin n → ℝ, v ≠ 0 → 0 < ∑ i : Fin n, ∑ j : Fin n, v i * C (x i) (x j) * v j := by rfl

@[simp]
theorem isPosDefinite_iff {X : Type*} {C : X → X → ℝ} :
    IsPosDefinite C ↔ ∀ (n : ℕ) (x : Fin n → X), Function.Injective x →
      ∀ v : Fin n → ℝ, v ≠ 0 → 0 < ∑ i : Fin n, ∑ j : Fin n, v i * C (x i) (x j) * v j := by rfl

/-- Stationary two-point covariance kernel `(x₁, x₂) ↦ C (x₁ - x₂)` on an additive group `G`. -/
def stationaryLagKernel {G : Type*} [Sub G] (C : G → ℝ) (x₁ x₂ : G) : ℝ :=
  C (x₁ - x₂)

theorem stationaryLagKernel_def {G : Type*} [Sub G] (C : G → ℝ) :
    stationaryLagKernel C = fun x₁ x₂ ↦ C (x₁ - x₂) := by rfl

@[simp]
theorem stationaryLagKernel_apply {G : Type*} [Sub G] (C : G → ℝ) (x₁ x₂ : G) :
    stationaryLagKernel C x₁ x₂ = C (x₁ - x₂) := by rfl

/-- Stationary spatiotemporal two-point kernel `((s₁, t₁), (s₂, t₂)) ↦ C (s₁ - s₂) (t₁ - t₂)` on
`EuclideanSpace ℝ (Fin d) × ℝ`. -/
def spatiotemporalLagKernel (d : ℕ) (C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  C (x₁.1 - x₂.1) (x₁.2 - x₂.2)

theorem spatiotemporalLagKernel_def (d : ℕ) (C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    spatiotemporalLagKernel d C = fun x₁ x₂ ↦ C (x₁.1 - x₂.1) (x₁.2 - x₂.2) := by rfl

@[simp]
theorem spatiotemporalLagKernel_apply (d : ℕ) (C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d) × ℝ) :
    spatiotemporalLagKernel d C x₁ x₂ = C (x₁.1 - x₂.1) (x₁.2 - x₂.2) := by rfl

/-- Physics-normalized space-time Fourier transform
`∫_{ℝ^d × ℝ} exp(-i (⟪k, r⟫ + ω τ)) C(r, τ) dr dτ`. -/
def spacetimeFT (d : ℕ) (C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) : ℂ :=
  ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
    Complex.exp (-Complex.I * ((⟪k, p.1⟫_ℝ : ℂ) + (ω : ℂ) * (p.2 : ℂ))) * (C p.1 p.2 : ℂ)

theorem spacetimeFT_def (d : ℕ) (C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    spacetimeFT d C = fun k (ω : ℝ) ↦ ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
      Complex.exp (-Complex.I * ((⟪k, p.1⟫_ℝ : ℂ) + (ω : ℂ) * (p.2 : ℂ))) * (C p.1 p.2 : ℂ) := by
  rfl

@[simp]
theorem spacetimeFT_apply (d : ℕ) (C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    spacetimeFT d C k ω = ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
      Complex.exp (-Complex.I * ((⟪k, p.1⟫_ℝ : ℂ) + (ω : ℂ) * (p.2 : ℂ))) * (C p.1 p.2 : ℂ) := by
  rfl

/-- Physics-normalized space-time inverse Fourier transform
`(2π)^{-(d+1)} ∫_{ℝ^d × ℝ} exp(i (⟪k, r⟫ + ω τ)) C̃(k, ω) dk dω`. -/
def spacetimeIFT (d : ℕ) (Ctilde : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℂ :=
  ((2 * Real.pi) ^ (-((d : ℝ) + 1)) : ℝ) •
    ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
      Complex.exp (Complex.I * ((⟪p.1, r⟫_ℝ : ℂ) + (p.2 : ℂ) * (τ : ℂ))) * Ctilde p.1 p.2

theorem spacetimeIFT_def (d : ℕ) (Ctilde : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) :
    spacetimeIFT d Ctilde = fun r (τ : ℝ) ↦ ((2 * Real.pi) ^ (-((d : ℝ) + 1)) : ℝ) •
      ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
        Complex.exp (Complex.I * ((⟪p.1, r⟫_ℝ : ℂ) + (p.2 : ℂ) * (τ : ℂ))) * Ctilde p.1 p.2 := by
  rfl

@[simp]
theorem spacetimeIFT_apply (d : ℕ) (Ctilde : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    spacetimeIFT d Ctilde r τ = ((2 * Real.pi) ^ (-((d : ℝ) + 1)) : ℝ) •
      ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
        Complex.exp (Complex.I * ((⟪p.1, r⟫_ℝ : ℂ) + (p.2 : ℂ) * (τ : ℂ))) * Ctilde p.1 p.2 := by
  rfl

/-- Temporal Fourier mode `C̃_{-ω}(k, τ) = IFT_ω[C̃(k, ·)](τ)` obtained by partial temporal inverse
Fourier transformation at fixed spatial wavevector `k`. -/
def temporalFourierMode {d : ℕ} (Ctilde : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (k : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℂ :=
  MeasureTheory.fourierPhysInv (Ctilde k) τ

theorem temporalFourierMode_def {d : ℕ} (Ctilde : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) :
    temporalFourierMode Ctilde = fun k τ ↦ MeasureTheory.fourierPhysInv (Ctilde k) τ := by rfl

@[simp]
theorem temporalFourierMode_apply {d : ℕ} (Ctilde : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (k : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    temporalFourierMode Ctilde k τ = MeasureTheory.fourierPhysInv (Ctilde k) τ := by rfl

/-- Spatial radiality (isotropy) of a space-time function `C : ℝ^d → ℝ → α`: `C r τ` depends on
`r` solely through its Euclidean norm `‖r‖`. -/
def IsRadialSpatiotemporal (d : ℕ) {α : Type*} (C : EuclideanSpace ℝ (Fin d) → ℝ → α) : Prop :=
  ∃ Cr : ℝ → ℝ → α, ∀ (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ), C r τ = Cr ‖r‖ τ

theorem isRadialSpatiotemporal_def (d : ℕ) {α : Type*} (C : EuclideanSpace ℝ (Fin d) → ℝ → α) :
    IsRadialSpatiotemporal d C =
      ∃ Cr : ℝ → ℝ → α, ∀ (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ), C r τ = Cr ‖r‖ τ := by rfl

@[simp]
theorem isRadialSpatiotemporal_iff {d : ℕ} {α : Type*} {C : EuclideanSpace ℝ (Fin d) → ℝ → α} :
    IsRadialSpatiotemporal d C ↔
      ∃ Cr : ℝ → ℝ → α, ∀ (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ), C r τ = Cr ‖r‖ τ := by rfl

/-- Spatial marginal covariance kernel `C_S(r) = C(r, 0)` at zero temporal lag. -/
def spatialMarginal (C : ℝ → ℝ → ℝ) (r : ℝ) : ℝ := C r 0

theorem spatialMarginal_def (C : ℝ → ℝ → ℝ) : spatialMarginal C = fun r ↦ C r 0 := by rfl

@[simp]
theorem spatialMarginal_apply (C : ℝ → ℝ → ℝ) (r : ℝ) : spatialMarginal C r = C r 0 := by rfl

/-- Temporal marginal covariance kernel `C_T(τ) = C(0, τ)` at zero spatial lag. -/
def temporalMarginal (C : ℝ → ℝ → ℝ) (τ : ℝ) : ℝ := C 0 τ

theorem temporalMarginal_def (C : ℝ → ℝ → ℝ) : temporalMarginal C = fun τ ↦ C 0 τ := by rfl

@[simp]
theorem temporalMarginal_apply (C : ℝ → ℝ → ℝ) (τ : ℝ) : temporalMarginal C τ = C 0 τ := by rfl

/-- Even-order linear differential operator `ℒ_τ C(τ) = ∑_{p=0}^P c_p C^{(2p)}(τ)` in the hybrid
spectral generative ODE. -/
def evenGenerativeODEOp (P : ℕ) (c : ℕ → ℝ) (C : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (P + 1), c p * iteratedDeriv (2 * p) C τ

theorem evenGenerativeODEOp_def (P : ℕ) (c : ℕ → ℝ) (C : ℝ → ℝ) :
    evenGenerativeODEOp P c C =
      fun τ ↦ ∑ p ∈ Finset.range (P + 1), c p * iteratedDeriv (2 * p) C τ := by rfl

@[simp]
theorem evenGenerativeODEOp_apply (P : ℕ) (c : ℕ → ℝ) (C : ℝ → ℝ) (τ : ℝ) :
    evenGenerativeODEOp P c C τ =
      ∑ p ∈ Finset.range (P + 1), c p * iteratedDeriv (2 * p) C τ := by rfl

/-- Characteristic polynomial `Π(ω) = ∑_{p=0}^P (-1)^p c_p ω^{2p}` associated to
`evenGenerativeODEOp P c`. -/
def evenCharPoly (P : ℕ) (c : ℕ → ℝ) (ω : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (P + 1), (-1 : ℝ) ^ p * c p * ω ^ (2 * p)

theorem evenCharPoly_def (P : ℕ) (c : ℕ → ℝ) :
    evenCharPoly P c =
      fun ω ↦ ∑ p ∈ Finset.range (P + 1), (-1 : ℝ) ^ p * c p * ω ^ (2 * p) := by rfl

@[simp]
theorem evenCharPoly_apply (P : ℕ) (c : ℕ → ℝ) (ω : ℝ) :
    evenCharPoly P c ω =
      ∑ p ∈ Finset.range (P + 1), (-1 : ℝ) ^ p * c p * ω ^ (2 * p) := by rfl

/-! ### 2. Temporal Linear Damped Harmonic Oscillator (LDHO) Parameters and Kernels -/

/-- Natural undamped frequency `ω₀ = √(κ / m)` of the harmonic oscillator. -/
def ldhoOmega0 (κ m : ℝ) : ℝ := √(κ / m)

@[simp] theorem ldhoOmega0_apply (κ m : ℝ) : ldhoOmega0 κ m = √(κ / m) := by rfl

/-- Characteristic damping time `τ_c = m / γ` of the harmonic oscillator. -/
def ldhoTauC (m γ : ℝ) : ℝ := m / γ

@[simp] theorem ldhoTauC_apply (m γ : ℝ) : ldhoTauC m γ = m / γ := by rfl

/-- Mass-rescaled forcing amplitude `σ = σ_η / m`. -/
def ldhoSigma (ση m : ℝ) : ℝ := ση / m

@[simp] theorem ldhoSigma_apply (ση m : ℝ) : ldhoSigma ση m = ση / m := by rfl

/-- Critical friction coefficient `γ_crit = 2 √(m κ)`. -/
def ldhoCritFriction (m κ : ℝ) : ℝ := 2 * √(m * κ)

@[simp] theorem ldhoCritFriction_apply (m κ : ℝ) : ldhoCritFriction m κ = 2 * √(m * κ) := by rfl

/-- Magnitude of the damped natural frequency `|ω_d| = √(|ω₀² - 1 / (4 τ_c²)|)`, equal to the
oscillation frequency in the underdamped regime (`ω₀ τ_c > 1/2`), `0` at critical damping
(`ω₀ τ_c = 1/2`), and the imaginary-frequency modulus in the overdamped regime (`ω₀ τ_c < 1/2`). -/
def ldhoOmegaD (ω₀ τc : ℝ) : ℝ := √(|ω₀ ^ 2 - 1 / (4 * τc ^ 2)|)

theorem ldhoOmegaD_def (ω₀ τc : ℝ) : ldhoOmegaD ω₀ τc = √(|ω₀ ^ 2 - 1 / (4 * τc ^ 2)|) := by rfl

/-- Temporal LDHO spectral density `C̃(ω) = σ_η² τ_c² / (τ_c² (ω² - ω₀²)² + ω²)` parameterized by
the white-noise amplitude `σ_η`. -/
def ldhoSpectralEta (ση ω₀ τc ω : ℝ) : ℝ :=
  ση ^ 2 * τc ^ 2 / (τc ^ 2 * (ω ^ 2 - ω₀ ^ 2) ^ 2 + ω ^ 2)

theorem ldhoSpectralEta_def (ση ω₀ τc : ℝ) :
    ldhoSpectralEta ση ω₀ τc =
      fun ω ↦ ση ^ 2 * τc ^ 2 / (τc ^ 2 * (ω ^ 2 - ω₀ ^ 2) ^ 2 + ω ^ 2) := by rfl

@[simp]
theorem ldhoSpectralEta_apply (ση ω₀ τc ω : ℝ) :
    ldhoSpectralEta ση ω₀ τc ω = ση ^ 2 * τc ^ 2 / (τc ^ 2 * (ω ^ 2 - ω₀ ^ 2) ^ 2 + ω ^ 2) := by
  rfl

/-- Temporal LDHO spectral density `C̃(ω) = σ² / (τ_c² (ω² - ω₀²)² + ω²)` parameterized by
`σ² = σ_η² τ_c²`. -/
def ldhoSpectral (σ ω₀ τc ω : ℝ) : ℝ :=
  σ ^ 2 / (τc ^ 2 * (ω ^ 2 - ω₀ ^ 2) ^ 2 + ω ^ 2)

theorem ldhoSpectral_def (σ ω₀ τc : ℝ) :
    ldhoSpectral σ ω₀ τc = fun ω ↦ σ ^ 2 / (τc ^ 2 * (ω ^ 2 - ω₀ ^ 2) ^ 2 + ω ^ 2) := by rfl

@[simp]
theorem ldhoSpectral_apply (σ ω₀ τc ω : ℝ) :
    ldhoSpectral σ ω₀ τc ω = σ ^ 2 / (τc ^ 2 * (ω ^ 2 - ω₀ ^ 2) ^ 2 + ω ^ 2) := by rfl

/-- Temporal LDHO covariance kernel in the underdamped regime (`ω₀ τ_c > 1 / 2`). -/
def ldhoTemporalUnder (σ ω₀ τc τ : ℝ) : ℝ :=
  (σ ^ 2 / (2 * ω₀ ^ 2 * τc)) * Real.exp (-|τ| / (2 * τc)) *
    (Real.cos (ldhoOmegaD ω₀ τc * τ) +
      Real.sin (ldhoOmegaD ω₀ τc * |τ|) / (2 * ldhoOmegaD ω₀ τc * τc))

theorem ldhoTemporalUnder_def (σ ω₀ τc : ℝ) :
    ldhoTemporalUnder σ ω₀ τc = fun τ ↦
      (σ ^ 2 / (2 * ω₀ ^ 2 * τc)) * Real.exp (-|τ| / (2 * τc)) *
        (Real.cos (ldhoOmegaD ω₀ τc * τ) +
          Real.sin (ldhoOmegaD ω₀ τc * |τ|) / (2 * ldhoOmegaD ω₀ τc * τc)) := by rfl

@[simp]
theorem ldhoTemporalUnder_apply (σ ω₀ τc τ : ℝ) :
    ldhoTemporalUnder σ ω₀ τc τ =
      (σ ^ 2 / (2 * ω₀ ^ 2 * τc)) * Real.exp (-|τ| / (2 * τc)) *
        (Real.cos (ldhoOmegaD ω₀ τc * τ) +
          Real.sin (ldhoOmegaD ω₀ τc * |τ|) / (2 * ldhoOmegaD ω₀ τc * τc)) := by rfl

/-- Slow characteristic relaxation time `τ_s = 2 τ_c / (1 - 2 τ_c |ω_d|)` in the overdamped
regime. -/
def ldhoTauSlow (ω₀ τc : ℝ) : ℝ := 2 * τc / (1 - 2 * τc * ldhoOmegaD ω₀ τc)

@[simp]
theorem ldhoTauSlow_apply (ω₀ τc : ℝ) :
    ldhoTauSlow ω₀ τc = 2 * τc / (1 - 2 * τc * ldhoOmegaD ω₀ τc) := by rfl

/-- Fast characteristic relaxation time `τ_f = 2 τ_c / (1 + 2 τ_c |ω_d|)` in the overdamped
regime. -/
def ldhoTauFast (ω₀ τc : ℝ) : ℝ := 2 * τc / (1 + 2 * τc * ldhoOmegaD ω₀ τc)

@[simp]
theorem ldhoTauFast_apply (ω₀ τc : ℝ) :
    ldhoTauFast ω₀ τc = 2 * τc / (1 + 2 * τc * ldhoOmegaD ω₀ τc) := by rfl

/-- Temporal LDHO covariance kernel in the overdamped regime (`ω₀ τ_c < 1 / 2`). -/
def ldhoTemporalOver (σ ω₀ τc τ : ℝ) : ℝ :=
  (σ ^ 2 / (4 * ω₀ ^ 2 * τc)) *
    (Real.exp (-|τ| / ldhoTauSlow ω₀ τc) / (ldhoOmegaD ω₀ τc * ldhoTauFast ω₀ τc) -
      Real.exp (-|τ| / ldhoTauFast ω₀ τc) / (ldhoOmegaD ω₀ τc * ldhoTauSlow ω₀ τc))

theorem ldhoTemporalOver_def (σ ω₀ τc : ℝ) :
    ldhoTemporalOver σ ω₀ τc = fun τ ↦
      (σ ^ 2 / (4 * ω₀ ^ 2 * τc)) *
        (Real.exp (-|τ| / ldhoTauSlow ω₀ τc) / (ldhoOmegaD ω₀ τc * ldhoTauFast ω₀ τc) -
          Real.exp (-|τ| / ldhoTauFast ω₀ τc) / (ldhoOmegaD ω₀ τc * ldhoTauSlow ω₀ τc)) := by rfl

@[simp]
theorem ldhoTemporalOver_apply (σ ω₀ τc τ : ℝ) :
    ldhoTemporalOver σ ω₀ τc τ =
      (σ ^ 2 / (4 * ω₀ ^ 2 * τc)) *
        (Real.exp (-|τ| / (2 * τc / (1 - 2 * τc * ldhoOmegaD ω₀ τc))) /
            (ldhoOmegaD ω₀ τc * (2 * τc / (1 + 2 * τc * ldhoOmegaD ω₀ τc))) -
          Real.exp (-|τ| / (2 * τc / (1 + 2 * τc * ldhoOmegaD ω₀ τc))) /
            (ldhoOmegaD ω₀ τc * (2 * τc / (1 - 2 * τc * ldhoOmegaD ω₀ τc)))) := by rfl

/-- Temporal LDHO covariance kernel in the critically damped regime (`ω₀ τ_c = 1 / 2`). -/
def ldhoTemporalCrit (σ ω₀ τc τ : ℝ) : ℝ :=
  (σ ^ 2 / (2 * ω₀ ^ 2 * τc)) * Real.exp (-|τ| / (2 * τc)) * (1 + |τ| / (2 * τc))

theorem ldhoTemporalCrit_def (σ ω₀ τc : ℝ) :
    ldhoTemporalCrit σ ω₀ τc = fun τ ↦
      (σ ^ 2 / (2 * ω₀ ^ 2 * τc)) * Real.exp (-|τ| / (2 * τc)) * (1 + |τ| / (2 * τc)) := by rfl

@[simp]
theorem ldhoTemporalCrit_apply (σ ω₀ τc τ : ℝ) :
    ldhoTemporalCrit σ ω₀ τc τ =
      (σ ^ 2 / (2 * ω₀ ^ 2 * τc)) * Real.exp (-|τ| / (2 * τc)) * (1 + |τ| / (2 * τc)) := by rfl

/-! ### 3. Dispersive LDHO Spectral Densities and Quadratic-Dispersion Kernels -/

/-- General dispersed LDHO space-time spectral density
`C̃(k, ω) = σ₀² A(k) / (ω² + (ω² - ω̃₀² B(k)²)² τ̃_c² / B(k)²)`. -/
def ldhoDispersedSpectral (d : ℕ) (σ₀ ω₀ τc : ℝ)
    (A B : EuclideanSpace ℝ (Fin d) → ℝ) (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) : ℝ :=
  σ₀ ^ 2 * A k / (ω ^ 2 + (ω ^ 2 - ω₀ ^ 2 * B k ^ 2) ^ 2 * τc ^ 2 / B k ^ 2)

@[simp]
theorem ldhoDispersedSpectral_apply (d : ℕ) (σ₀ ω₀ τc : ℝ)
    (A B : EuclideanSpace ℝ (Fin d) → ℝ) (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    ldhoDispersedSpectral d σ₀ ω₀ τc A B k ω =
      σ₀ ^ 2 * A k / (ω ^ 2 + (ω ^ 2 - ω₀ ^ 2 * B k ^ 2) ^ 2 * τc ^ 2 / B k ^ 2) := by rfl

/-- Quadratic radial frequency dispersion function `B(k) = 1 + b k²`. -/
def quadDispersionB (b k : ℝ) : ℝ := 1 + b * k ^ 2

@[simp] theorem quadDispersionB_apply (b k : ℝ) : quadDispersionB b k = 1 + b * k ^ 2 := by rfl

/-- Quadratic radial variance dispersion function `A(k) = exp(-ε k²) (1 + b k²)`. -/
def quadDispersionA (b ε k : ℝ) : ℝ := Real.exp (-ε * k ^ 2) * quadDispersionB b k

@[simp]
theorem quadDispersionA_apply (b ε k : ℝ) :
    quadDispersionA b ε k = Real.exp (-ε * k ^ 2) * (1 + b * k ^ 2) := by rfl

/-- Radial LDHO space-time spectral density under quadratic dispersion `B(k) = 1 + b k²`,
`A(k) = exp(-ε k²) B(k)`. -/
def ldhoQuadSpectralRadial (σ₀ ω₀ τc b ε k ω : ℝ) : ℝ :=
  σ₀ ^ 2 * (1 + b * k ^ 2) * Real.exp (-ε * k ^ 2) /
    (ω ^ 2 + (ω ^ 2 - ω₀ ^ 2 * (1 + b * k ^ 2) ^ 2) ^ 2 * (τc ^ 2 / (1 + b * k ^ 2) ^ 2))

@[simp]
theorem ldhoQuadSpectralRadial_apply (σ₀ ω₀ τc b ε k ω : ℝ) :
    ldhoQuadSpectralRadial σ₀ ω₀ τc b ε k ω =
      σ₀ ^ 2 * (1 + b * k ^ 2) * Real.exp (-ε * k ^ 2) /
        (ω ^ 2 + (ω ^ 2 - ω₀ ^ 2 * (1 + b * k ^ 2) ^ 2) ^ 2 * (τc ^ 2 / (1 + b * k ^ 2) ^ 2)) := by
  rfl

/-- Amplitude hyperparameter `c₀ = σ₀² / (2 τ̃_c ω̃₀²)`. -/
def ldhoC0 (σ₀ ω₀ τc : ℝ) : ℝ := σ₀ ^ 2 / (2 * τc * ω₀ ^ 2)

@[simp] theorem ldhoC0_apply (σ₀ ω₀ τc : ℝ) : ldhoC0 σ₀ ω₀ τc = σ₀ ^ 2 / (2 * τc * ω₀ ^ 2) := by rfl

/-- Spatial-oscillation interaction function `κ²(τ)` for the quadratic-dispersion underdamped LDHO
kernel. -/
def ldhoQuadKappaSq (τc ωd b ε τ : ℝ) : ℝ :=
  b * ωd * |τ| / ((b * |τ| / τc + 2 * ε) ^ 2 + (2 * b * ωd * |τ|) ^ 2)

theorem ldhoQuadKappaSq_def (τc ωd b ε τ : ℝ) :
    ldhoQuadKappaSq τc ωd b ε τ =
      b * ωd * |τ| / ((b * |τ| / τc + 2 * ε) ^ 2 + (2 * b * ωd * |τ|) ^ 2) := by rfl

/-- Spatial-decay interaction function `λ²(τ)` for the quadratic-dispersion underdamped LDHO
kernel. -/
def ldhoQuadLambdaSq (τc ωd b ε τ : ℝ) : ℝ :=
  (b * |τ| / (2 * τc) + ε) / ((b * |τ| / τc + 2 * ε) ^ 2 + (2 * b * ωd * |τ|) ^ 2)

theorem ldhoQuadLambdaSq_def (τc ωd b ε τ : ℝ) :
    ldhoQuadLambdaSq τc ωd b ε τ =
      (b * |τ| / (2 * τc) + ε) / ((b * |τ| / τc + 2 * ε) ^ 2 + (2 * b * ωd * |τ|) ^ 2) := by rfl

/-- Phase interaction function `φ(τ) = arctan(-2 b ω̃_d |τ| τ̃_c / (b |τ| + 2 ε τ̃_c))` for the
quadratic-dispersion underdamped LDHO kernel. -/
def ldhoQuadPhi (τc ωd b ε τ : ℝ) : ℝ :=
  Real.arctan (-2 * b * ωd * |τ| * τc / (b * |τ| + 2 * ε * τc))

theorem ldhoQuadPhi_def (τc ωd b ε τ : ℝ) :
    ldhoQuadPhi τc ωd b ε τ = Real.arctan (-2 * b * ωd * |τ| * τc / (b * |τ| + 2 * ε * τc)) := by
  rfl

/-- Real auxiliary oscillatory factor `g_re(r, τ)` for the quadratic-dispersion underdamped LDHO
kernel. -/
def ldhoQuadGre (d : ℕ) (τc ωd b ε r τ : ℝ) : ℝ :=
  Real.exp (-ldhoQuadLambdaSq τc ωd b ε τ * r ^ 2) *
    Real.cos (ldhoQuadKappaSq τc ωd b ε τ * r ^ 2 + (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) /
    ((4 * Real.pi) ^ ((d : ℝ) / 2) *
      ((ε + |τ| * b / (2 * τc)) ^ 2 + b ^ 2 * ωd ^ 2 * |τ| ^ 2) ^ ((d : ℝ) / 4))

theorem ldhoQuadGre_def (d : ℕ) (τc ωd b ε r τ : ℝ) :
    ldhoQuadGre d τc ωd b ε r τ =
      Real.exp (-ldhoQuadLambdaSq τc ωd b ε τ * r ^ 2) *
        Real.cos (ldhoQuadKappaSq τc ωd b ε τ * r ^ 2 + (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) /
        ((4 * Real.pi) ^ ((d : ℝ) / 2) *
          ((ε + |τ| * b / (2 * τc)) ^ 2 + b ^ 2 * ωd ^ 2 * |τ| ^ 2) ^ ((d : ℝ) / 4)) := by rfl

/-- Imaginary auxiliary oscillatory factor `g_im(r, τ)` for the quadratic-dispersion underdamped
LDHO kernel. -/
def ldhoQuadGim (d : ℕ) (τc ωd b ε r τ : ℝ) : ℝ :=
  Real.exp (-ldhoQuadLambdaSq τc ωd b ε τ * r ^ 2) *
    Real.sin (ldhoQuadKappaSq τc ωd b ε τ * r ^ 2 + (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) /
    ((4 * Real.pi) ^ ((d : ℝ) / 2) *
      ((ε + |τ| * b / (2 * τc)) ^ 2 + b ^ 2 * ωd ^ 2 * |τ| ^ 2) ^ ((d : ℝ) / 4))

theorem ldhoQuadGim_def (d : ℕ) (τc ωd b ε r τ : ℝ) :
    ldhoQuadGim d τc ωd b ε r τ =
      Real.exp (-ldhoQuadLambdaSq τc ωd b ε τ * r ^ 2) *
        Real.sin (ldhoQuadKappaSq τc ωd b ε τ * r ^ 2 + (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) /
        ((4 * Real.pi) ^ ((d : ℝ) / 2) *
          ((ε + |τ| * b / (2 * τc)) ^ 2 + b ^ 2 * ωd ^ 2 * |τ| ^ 2) ^ ((d : ℝ) / 4)) := by rfl

/-- Exact quadratic-dispersion underdamped LDHO spatiotemporal covariance kernel `C(r, τ)` obtained
by space-time inverse Fourier transformation of `ldhoQuadSpectralRadial`. -/
def ldhoQuadUnder (d : ℕ) (c₀ τc ωd b ε r τ : ℝ) : ℝ :=
  c₀ * Real.exp (-|τ| / (2 * τc)) *
    ((Real.cos (ωd * τ) * ldhoQuadGre d τc ωd b ε r τ +
        Real.sin (ωd * |τ|) * ldhoQuadGim d τc ωd b ε r τ) +
      (Real.sin (ωd * |τ|) * ldhoQuadGre d τc ωd b ε r τ -
        Real.cos (ωd * |τ|) * ldhoQuadGim d τc ωd b ε r τ) / (2 * ωd * τc))

theorem ldhoQuadUnder_def (d : ℕ) (c₀ τc ωd b ε r τ : ℝ) :
    ldhoQuadUnder d c₀ τc ωd b ε r τ =
      c₀ * Real.exp (-|τ| / (2 * τc)) *
        ((Real.cos (ωd * τ) * ldhoQuadGre d τc ωd b ε r τ +
            Real.sin (ωd * |τ|) * ldhoQuadGim d τc ωd b ε r τ) +
          (Real.sin (ωd * |τ|) * ldhoQuadGre d τc ωd b ε r τ -
            Real.cos (ωd * |τ|) * ldhoQuadGim d τc ωd b ε r τ) / (2 * ωd * τc)) := by rfl

/-- Literal printed expression for the quadratic-dispersion underdamped LDHO kernel (with swapped
`g_im` sign from pairing `exp(i ω̃_d |τ|)` with `I₊` rather than `I₋`). -/
def ldhoQuadUnderPaper (d : ℕ) (c₀ τc ωd b ε r τ : ℝ) : ℝ :=
  c₀ * Real.exp (-|τ| / (2 * τc)) *
    ((Real.cos (ωd * τ) * ldhoQuadGre d τc ωd b ε r τ -
        Real.sin (ωd * |τ|) * ldhoQuadGim d τc ωd b ε r τ) +
      (Real.sin (ωd * |τ|) * ldhoQuadGre d τc ωd b ε r τ +
        Real.cos (ωd * |τ|) * ldhoQuadGim d τc ωd b ε r τ) / (2 * ωd * τc))

theorem ldhoQuadUnderPaper_def (d : ℕ) (c₀ τc ωd b ε r τ : ℝ) :
    ldhoQuadUnderPaper d c₀ τc ωd b ε r τ =
      c₀ * Real.exp (-|τ| / (2 * τc)) *
        ((Real.cos (ωd * τ) * ldhoQuadGre d τc ωd b ε r τ -
            Real.sin (ωd * |τ|) * ldhoQuadGim d τc ωd b ε r τ) +
          (Real.sin (ωd * |τ|) * ldhoQuadGre d τc ωd b ε r τ +
            Real.cos (ωd * |τ|) * ldhoQuadGim d τc ωd b ε r τ) / (2 * ωd * τc)) := by rfl

/-- Very-large-relaxation-time (`τ̃_c → ∞`) wavenumber function `κ₀²(τ)`. -/
def ldhoQuadKappa0Sq (ω₀ b ε τ : ℝ) : ℝ :=
  b * ω₀ * |τ| / (4 * (ε ^ 2 + b ^ 2 * ω₀ ^ 2 * |τ| ^ 2))

theorem ldhoQuadKappa0Sq_def (ω₀ b ε τ : ℝ) :
    ldhoQuadKappa0Sq ω₀ b ε τ = b * ω₀ * |τ| / (4 * (ε ^ 2 + b ^ 2 * ω₀ ^ 2 * |τ| ^ 2)) := by rfl

/-- Very-large-relaxation-time (`τ̃_c → ∞`) spatial-decay function `λ₀²(τ)`. -/
def ldhoQuadLambda0Sq (ω₀ b ε τ : ℝ) : ℝ :=
  ε / (4 * (ε ^ 2 + b ^ 2 * ω₀ ^ 2 * |τ| ^ 2))

theorem ldhoQuadLambda0Sq_def (ω₀ b ε τ : ℝ) :
    ldhoQuadLambda0Sq ω₀ b ε τ = ε / (4 * (ε ^ 2 + b ^ 2 * ω₀ ^ 2 * |τ| ^ 2)) := by rfl

/-- Very-large-relaxation-time (`τ̃_c → ∞`) phase function `φ₀(τ) = arctan(-b ω̃₀ |τ| / ε)`. -/
def ldhoQuadPhi0 (ω₀ b ε τ : ℝ) : ℝ := Real.arctan (-b * ω₀ * |τ| / ε)

theorem ldhoQuadPhi0_def (ω₀ b ε τ : ℝ) :
    ldhoQuadPhi0 ω₀ b ε τ = Real.arctan (-b * ω₀ * |τ| / ε) := by rfl

/-- Exact very-large-relaxation-time (`τ̃_c → ∞`) limit `C_*(r, τ)` of `ldhoQuadUnder`. -/
def ldhoQuadVLRT (d : ℕ) (c₀ ω₀ b ε r τ : ℝ) : ℝ :=
  c₀ * Real.exp (-ldhoQuadLambda0Sq ω₀ b ε τ * r ^ 2) *
    Real.cos (ω₀ * |τ| - ldhoQuadKappa0Sq ω₀ b ε τ * r ^ 2 -
      (d : ℝ) * ldhoQuadPhi0 ω₀ b ε τ / 2) /
    ((4 * Real.pi) ^ ((d : ℝ) / 2) * (ε ^ 2 + b ^ 2 * ω₀ ^ 2 * |τ| ^ 2) ^ ((d : ℝ) / 4))

theorem ldhoQuadVLRT_def (d : ℕ) (c₀ ω₀ b ε r τ : ℝ) :
    ldhoQuadVLRT d c₀ ω₀ b ε r τ =
      c₀ * Real.exp (-ldhoQuadLambda0Sq ω₀ b ε τ * r ^ 2) *
        Real.cos (ω₀ * |τ| - ldhoQuadKappa0Sq ω₀ b ε τ * r ^ 2 -
          (d : ℝ) * ldhoQuadPhi0 ω₀ b ε τ / 2) /
        ((4 * Real.pi) ^ ((d : ℝ) / 2) * (ε ^ 2 + b ^ 2 * ω₀ ^ 2 * |τ| ^ 2) ^ ((d : ℝ) / 4)) := by
  rfl

/-- Literal printed expression for the very-large-relaxation-time limit (with signed `ω̃₀ τ` and
`+` phase signs). -/
def ldhoQuadVLRTPaper (d : ℕ) (c₀ ω₀ b ε r τ : ℝ) : ℝ :=
  c₀ * Real.exp (-ldhoQuadLambda0Sq ω₀ b ε τ * r ^ 2) *
    Real.cos (ω₀ * τ + ldhoQuadKappa0Sq ω₀ b ε τ * r ^ 2 +
      (d : ℝ) * ldhoQuadPhi0 ω₀ b ε τ / 2) /
    ((4 * Real.pi) ^ ((d : ℝ) / 2) * (ε ^ 2 + b ^ 2 * ω₀ ^ 2 * |τ| ^ 2) ^ ((d : ℝ) / 4))

theorem ldhoQuadVLRTPaper_def (d : ℕ) (c₀ ω₀ b ε r τ : ℝ) :
    ldhoQuadVLRTPaper d c₀ ω₀ b ε r τ =
      c₀ * Real.exp (-ldhoQuadLambda0Sq ω₀ b ε τ * r ^ 2) *
        Real.cos (ω₀ * τ + ldhoQuadKappa0Sq ω₀ b ε τ * r ^ 2 +
          (d : ℝ) * ldhoQuadPhi0 ω₀ b ε τ / 2) /
        ((4 * Real.pi) ^ ((d : ℝ) / 2) * (ε ^ 2 + b ^ 2 * ω₀ ^ 2 * |τ| ^ 2) ^ ((d : ℝ) / 4)) := by
  rfl

/-- Slow dimensionless overdamped decay factor `β_s = 1 - 2 τ̃_c ω̃_d`. -/
def ldhoBetaSlow (τc ωd : ℝ) : ℝ := 1 - 2 * τc * ωd

@[simp] theorem ldhoBetaSlow_apply (τc ωd : ℝ) : ldhoBetaSlow τc ωd = 1 - 2 * τc * ωd := by rfl

/-- Fast dimensionless overdamped decay factor `β_f = 1 + 2 τ̃_c ω̃_d`. -/
def ldhoBetaFast (τc ωd : ℝ) : ℝ := 1 + 2 * τc * ωd

@[simp] theorem ldhoBetaFast_apply (τc ωd : ℝ) : ldhoBetaFast τc ωd = 1 + 2 * τc * ωd := by rfl

/-- Quadratic-dispersion overdamped LDHO spatiotemporal covariance kernel (`ω̃₀ τ̃_c < 1 / 2`). -/
def ldhoQuadOver (d : ℕ) (c₀ τc ωd b ε r τ : ℝ) : ℝ :=
  let βs := ldhoBetaSlow τc ωd
  let βf := ldhoBetaFast τc ωd
  (c₀ * τc ^ ((d : ℝ) / 2 - 1) / (4 * ωd)) *
    (βf * Real.exp (-βs * |τ| / (2 * τc) - r ^ 2 * τc / (2 * b * |τ| * βs + 4 * ε * τc)) /
        (2 * Real.pi * b * βs * |τ| + 4 * Real.pi * ε * τc) ^ ((d : ℝ) / 2) -
      βs * Real.exp (-βf * |τ| / (2 * τc) - r ^ 2 * τc / (2 * b * |τ| * βf + 4 * ε * τc)) /
        (2 * Real.pi * b * βf * |τ| + 4 * Real.pi * ε * τc) ^ ((d : ℝ) / 2))

theorem ldhoQuadOver_def (d : ℕ) (c₀ τc ωd b ε r τ : ℝ) :
    ldhoQuadOver d c₀ τc ωd b ε r τ =
      (c₀ * τc ^ ((d : ℝ) / 2 - 1) / (4 * ωd)) *
        (ldhoBetaFast τc ωd *
            Real.exp (-ldhoBetaSlow τc ωd * |τ| / (2 * τc) -
              r ^ 2 * τc / (2 * b * |τ| * ldhoBetaSlow τc ωd + 4 * ε * τc)) /
            (2 * Real.pi * b * ldhoBetaSlow τc ωd * |τ| + 4 * Real.pi * ε * τc) ^ ((d : ℝ) / 2) -
          ldhoBetaSlow τc ωd *
            Real.exp (-ldhoBetaFast τc ωd * |τ| / (2 * τc) -
              r ^ 2 * τc / (2 * b * |τ| * ldhoBetaFast τc ωd + 4 * ε * τc)) /
            (2 * Real.pi * b * ldhoBetaFast τc ωd * |τ| + 4 * Real.pi * ε * τc) ^ ((d : ℝ) / 2)) :=
  by rfl

/-- Quadratic-dispersion critically damped LDHO spatiotemporal covariance kernel
(`ω̃₀ τ̃_c = 1 / 2`). -/
def ldhoQuadCrit (d : ℕ) (c₀ τc b ε r τ : ℝ) : ℝ :=
  c₀ * (τc / (2 * Real.pi * (b * |τ| + 2 * ε * τc))) ^ ((d : ℝ) / 2) *
    Real.exp (-|τ| / (2 * τc) - r ^ 2 * τc / (2 * b * |τ| + 4 * ε * τc)) *
    (1 + |τ| / (2 * τc) -
      (r ^ 2 * b * |τ| * τc / (2 * (b * |τ| + 2 * ε * τc) ^ 2) -
        (d : ℝ) * b * |τ| / (2 * b * |τ| + 4 * ε * τc)))

theorem ldhoQuadCrit_def (d : ℕ) (c₀ τc b ε r τ : ℝ) :
    ldhoQuadCrit d c₀ τc b ε r τ =
      c₀ * (τc / (2 * Real.pi * (b * |τ| + 2 * ε * τc))) ^ ((d : ℝ) / 2) *
        Real.exp (-|τ| / (2 * τc) - r ^ 2 * τc / (2 * b * |τ| + 4 * ε * τc)) *
        (1 + |τ| / (2 * τc) -
          (r ^ 2 * b * |τ| * τc / (2 * (b * |τ| + 2 * ε * τc) ^ 2) -
            (d : ℝ) * b * |τ| / (2 * b * |τ| + 4 * ε * τc))) := by rfl

/-! ### 4. Symmetry, Advection, Gneiting Kernels, and Interaction Ratio -/

/-- Full space-time reflection symmetry `C(r, τ) = C(r, -τ) = C(-r, τ) = C(-r, -τ)`. -/
def IsFullySymmetric (d : ℕ) (C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ),
    C r (-τ) = C r τ ∧ C (-r) τ = C r τ ∧ C (-r) (-τ) = C r τ

theorem isFullySymmetric_def (d : ℕ) (C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsFullySymmetric d C = ∀ (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ),
      C r (-τ) = C r τ ∧ C (-r) τ = C r τ ∧ C (-r) (-τ) = C r τ := by rfl

@[simp]
theorem isFullySymmetric_iff {d : ℕ} {C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    IsFullySymmetric d C ↔ ∀ (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ),
      C r (-τ) = C r τ ∧ C (-r) τ = C r τ ∧ C (-r) (-τ) = C r τ := by rfl

/-- Taylor's frozen-field advection model `C(r, τ) = C_s(r - τ v)` with uniform advection velocity
`v ∈ ℝ^d`. -/
def frozenFieldKernel (d : ℕ) (Cs : EuclideanSpace ℝ (Fin d) → ℝ)
    (v r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ :=
  Cs (r - τ • v)

@[simp]
theorem frozenFieldKernel_apply (d : ℕ) (Cs : EuclideanSpace ℝ (Fin d) → ℝ)
    (v r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    frozenFieldKernel d Cs v r τ = Cs (r - τ • v) := by rfl

/-- Gneiting's non-separable spatiotemporal covariance family
`C(r, τ) = σ² / ψ(τ²)^{d/2} φ(r² / ψ(τ²))`. -/
def gneitingKernel (d : ℕ) (σ : ℝ) (φ ψ : ℝ → ℝ) (r τ : ℝ) : ℝ :=
  σ ^ 2 / ψ (τ ^ 2) ^ ((d : ℝ) / 2) * φ (r ^ 2 / ψ (τ ^ 2))

@[simp]
theorem gneitingKernel_apply (d : ℕ) (σ : ℝ) (φ ψ : ℝ → ℝ) (r τ : ℝ) :
    gneitingKernel d σ φ ψ r τ = σ ^ 2 / ψ (τ ^ 2) ^ ((d : ℝ) / 2) * φ (r ^ 2 / ψ (τ ^ 2)) := by
  rfl

/-- Space-time interaction ratio `Q_int(r, τ) = C(0, 0) C(r, τ) / (C_S(r) C_T(τ))`. -/
def interactionRatio (C : ℝ → ℝ → ℝ) (r τ : ℝ) : ℝ :=
  C 0 0 * C r τ / (spatialMarginal C r * temporalMarginal C τ)

theorem interactionRatio_def (C : ℝ → ℝ → ℝ) (r τ : ℝ) :
    interactionRatio C r τ = C 0 0 * C r τ / (spatialMarginal C r * temporalMarginal C τ) := by rfl

@[simp]
theorem interactionRatio_apply (C : ℝ → ℝ → ℝ) (r τ : ℝ) :
    interactionRatio C r τ = C 0 0 * C r τ / (C r 0 * C 0 τ) := by rfl

end Papers.arxiv_2302_09580

end
