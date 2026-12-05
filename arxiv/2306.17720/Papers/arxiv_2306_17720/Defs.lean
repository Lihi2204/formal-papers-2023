module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David B. Reinhardt, Dean Lee, Wolfgang P.
   Schleich, Matthias Meister, "Conformal duality of the nonlinear Schr\"odinger equation:
   Theory and applications to parameter estimation", arXiv:2306.17720 (v1),
   https://arxiv.org/abs/2306.17720. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import PaperLib.Algebra.Field.CrossRatio
public import PaperLib.Algebra.Polynomial.QuarticDiscriminant
public import TauCeti.Algebra.Field.LinearFractional
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

/-!
# Core Definitions for Conformal Duality of the Nonlinear Schrödinger Equation

Core equations, polynomials, M\"obius transformations, cross-ratios, elliptic moduli, and
Hamiltonian potentials for:
David B. Reinhardt, Dean Lee, Wolfgang P. Schleich, and Matthias Meister,
*"Conformal duality of the nonlinear Schr\"odinger equation: Theory and applications to
parameter estimation"*, `arXiv:2306.17720v1` (2023).

## Main declarations

- `Papers.arxiv_2306_17720.StationaryNLSE`: Dimensionless 1D time-independent cubic-quintic
  NLSE (Eq. (1)).
- `Papers.arxiv_2306_17720.TimeDependentCQNLSE` and `TimeDependentNLSE`: 1D time-dependent
  cubic-quintic NLSE (Eq. (S21)).
- `Papers.arxiv_2306_17720.amplitudePhaseWave`: Madelung amplitude-phase representation
  $\psi(x) = \sqrt{\sigma(x)} \exp(i\phi(x))$.
- `Papers.arxiv_2306_17720.densityPoly` and `densityPolyVal`: Quartic density polynomial
  $P(\sigma)$ (Eq. (3)).
- `Papers.arxiv_2306_17720.DensityODE` and `PhaseGradientODE`: Coupled density and
  phase-gradient ODEs (Eqs. (2) and (4)).
- `Papers.arxiv_2306_17720.quarticRootDiscriminant`: Quartic discriminant
  $\Delta = a_4^6 \prod_{j < k} (\sigma_j - \sigma_k)^2$.
- `Papers.arxiv_2306_17720.moebiusTransform`, `invMoebiusTransform`, and `conformalCoord`:
  Linear fractional density transformation (Eq. (5)) and affine spatial rescaling.
- `Papers.arxiv_2306_17720.crossRatio4`, `ellipticModulusSq`, and `complementaryModulusSq`:
  Four-point cross-ratio $\Lambda$ (Eq. (S15)) and elliptic moduli $k^2, k'^2$
  (Eqs. (S16)--(S17)).
- `Papers.arxiv_2306_17720.classicalHamiltonian` and `nlsePotential`: Newtonian mechanical
  Hamiltonian $\mathcal{H}(\sigma', \sigma)$ and potential $U(\sigma)$ (Eq. (7)).
-/

public section

namespace Papers.arxiv_2306_17720

/-- Dimensionless 1D time-independent cubic-quintic nonlinear Schr\"odinger equation (Eq. (1)):
$(-\frac{1}{2} \frac{d^2}{dx^2} + a_3 |\psi|^2 + \frac{a_4}{2} |\psi|^4) \psi = a_2 \psi$. -/
def StationaryNLSE (a₂ a₃ a₄ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : Prop :=
  -(1 / 2 : ℂ) * deriv (deriv ψ) x +
    (a₃ : ℂ) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) * ψ x +
    (a₄ / 2 : ℂ) * ((‖ψ x‖ ^ 4 : ℝ) : ℂ) * ψ x = (a₂ : ℂ) * ψ x

@[simp]
theorem stationaryNLSE_iff (a₂ a₃ a₄ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    StationaryNLSE a₂ a₃ a₄ ψ x ↔
      -(1 / 2 : ℂ) * deriv (deriv ψ) x +
        (a₃ : ℂ) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) * ψ x +
        (a₄ / 2 : ℂ) * ((‖ψ x‖ ^ 4 : ℝ) : ℂ) * ψ x = (a₂ : ℂ) * ψ x := by
  unfold StationaryNLSE
  rfl

/-- Dimensionless 1D time-dependent cubic-quintic NLSE with cubic coupling `a₃` and quintic
coupling `c₅`:
$i \partial_t \psi(x, t) = (-\frac{1}{2} \partial_x^2 + a_3 |\psi|^2 + c_5 |\psi|^4) \psi$. -/
def TimeDependentCQNLSE (a₃ c₅ : ℝ) (ψ : ℝ → ℝ → ℂ) (x t : ℝ) : Prop :=
  Complex.I * deriv (fun s ↦ ψ x s) t =
    -(1 / 2 : ℂ) * deriv (fun y ↦ deriv (fun z ↦ ψ z t) y) x +
      (a₃ : ℂ) * ((‖ψ x t‖ ^ 2 : ℝ) : ℂ) * ψ x t +
      (c₅ : ℂ) * ((‖ψ x t‖ ^ 4 : ℝ) : ℂ) * ψ x t

@[simp]
theorem timeDependentCQNLSE_iff (a₃ c₅ : ℝ) (ψ : ℝ → ℝ → ℂ) (x t : ℝ) :
    TimeDependentCQNLSE a₃ c₅ ψ x t ↔
      Complex.I * deriv (fun s ↦ ψ x s) t =
        -(1 / 2 : ℂ) * deriv (fun y ↦ deriv (fun z ↦ ψ z t) y) x +
          (a₃ : ℂ) * ((‖ψ x t‖ ^ 2 : ℝ) : ℂ) * ψ x t +
          (c₅ : ℂ) * ((‖ψ x t‖ ^ 4 : ℝ) : ℂ) * ψ x t := by
  unfold TimeDependentCQNLSE
  rfl

/-- Time-dependent cubic-quintic NLSE in the normalization of Eq. (S21) (`c₅ = a₄`). -/
def TimeDependentNLSE (a₃ a₄ : ℝ) (ψ : ℝ → ℝ → ℂ) (x t : ℝ) : Prop :=
  TimeDependentCQNLSE a₃ a₄ ψ x t

@[simp]
theorem timeDependentNLSE_iff (a₃ a₄ : ℝ) (ψ : ℝ → ℝ → ℂ) (x t : ℝ) :
    TimeDependentNLSE a₃ a₄ ψ x t ↔ TimeDependentCQNLSE a₃ a₄ ψ x t := by
  unfold TimeDependentNLSE
  rfl

/-- Madelung amplitude-phase representation $\psi(x) = \sqrt{\sigma(x)} \exp(i \phi(x))$. -/
noncomputable def amplitudePhaseWave (σ φ : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((Real.sqrt (σ x) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ x : ℂ))

@[simp]
theorem amplitudePhaseWave_apply (σ φ : ℝ → ℝ) (x : ℝ) :
    amplitudePhaseWave σ φ x =
      ((Real.sqrt (σ x) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ x : ℂ)) := by
  unfold amplitudePhaseWave
  rfl

/-- Quartic density polynomial $P(\sigma)$ of Eq. (3) as a `Polynomial ℝ`:
$P(\sigma) = \frac{4}{3} a_4 \sigma^4 + 4 a_3 \sigma^3 - 8 a_2 \sigma^2 - 16 a_1 \sigma - 4 a_0$. -/
noncomputable def densityPoly (a₄ a₃ a₂ a₁ a₀ : ℝ) : Polynomial ℝ :=
  Polynomial.quarticPoly (4 / 3 * a₄) (4 * a₃) (-8 * a₂) (-16 * a₁) (-4 * a₀)

theorem densityPoly_def (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    densityPoly a₄ a₃ a₂ a₁ a₀ =
      Polynomial.quarticPoly (4 / 3 * a₄) (4 * a₃) (-8 * a₂) (-16 * a₁) (-4 * a₀) := by
  unfold densityPoly
  rfl

/-- Explicit polynomial evaluation $P(\sigma)$ of Eq. (3). -/
noncomputable def densityPolyVal (a₄ a₃ a₂ a₁ a₀ σ : ℝ) : ℝ :=
  4 / 3 * a₄ * σ ^ 4 + 4 * a₃ * σ ^ 3 - 8 * a₂ * σ ^ 2 - 16 * a₁ * σ - 4 * a₀

@[simp]
theorem densityPolyVal_apply (a₄ a₃ a₂ a₁ a₀ σ : ℝ) :
    densityPolyVal a₄ a₃ a₂ a₁ a₀ σ =
      4 / 3 * a₄ * σ ^ 4 + 4 * a₃ * σ ^ 3 - 8 * a₂ * σ ^ 2 - 16 * a₁ * σ - 4 * a₀ := by
  unfold densityPolyVal
  rfl

@[simp]
theorem densityPoly_eval (a₄ a₃ a₂ a₁ a₀ σ : ℝ) :
    (densityPoly a₄ a₃ a₂ a₁ a₀).eval σ = densityPolyVal a₄ a₃ a₂ a₁ a₀ σ := by
  simp only [densityPoly_def, Polynomial.quarticPoly_def, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, densityPolyVal_apply]
  ring

/-- Differential equation $(d\sigma / dx)^2 = P(\sigma)$ for the density $\sigma(x)$ (Eq. (2)). -/
def DensityODE (a₄ a₃ a₂ a₁ a₀ : ℝ) (σ : ℝ → ℝ) (x : ℝ) : Prop :=
  deriv σ x ^ 2 = densityPolyVal a₄ a₃ a₂ a₁ a₀ (σ x)

@[simp]
theorem densityODE_iff (a₄ a₃ a₂ a₁ a₀ : ℝ) (σ : ℝ → ℝ) (x : ℝ) :
    DensityODE a₄ a₃ a₂ a₁ a₀ σ x ↔
      deriv σ x ^ 2 = densityPolyVal a₄ a₃ a₂ a₁ a₀ (σ x) := by
  unfold DensityODE
  rfl

/-- Differential equation $d\phi / dx = s \sqrt{a_0} / \sigma(x)$ ($s \in \{+1, -1\}$) for the
phase $\phi(x)$ (Eq. (4)). -/
def PhaseGradientODE (s a₀ : ℝ) (σ φ : ℝ → ℝ) (x : ℝ) : Prop :=
  deriv φ x = s * Real.sqrt a₀ / σ x

@[simp]
theorem phaseGradientODE_iff (s a₀ : ℝ) (σ φ : ℝ → ℝ) (x : ℝ) :
    PhaseGradientODE s a₀ σ φ x ↔ deriv φ x = s * Real.sqrt a₀ / σ x := by
  unfold PhaseGradientODE
  rfl

/-- Quartic discriminant $\Delta = a_4^6 \prod_{j < k} (\sigma_j - \sigma_k)^2$ in terms of the
four roots $\sigma_1, \sigma_2, \sigma_3, \sigma_4$ and leading parameter $a_4$. -/
def quarticRootDiscriminant {𝕜 : Type*} [Field 𝕜] (a₄ σ₁ σ₂ σ₃ σ₄ : 𝕜) : 𝕜 :=
  a₄ ^ 6 * ((σ₁ - σ₂) * (σ₁ - σ₃) * (σ₁ - σ₄) * (σ₂ - σ₃) * (σ₂ - σ₄) * (σ₃ - σ₄)) ^ 2

@[simp]
theorem quarticRootDiscriminant_apply {𝕜 : Type*} [Field 𝕜] (a₄ σ₁ σ₂ σ₃ σ₄ : 𝕜) :
    quarticRootDiscriminant a₄ σ₁ σ₂ σ₃ σ₄ =
      a₄ ^ 6 * ((σ₁ - σ₂) * (σ₁ - σ₃) * (σ₁ - σ₄) * (σ₂ - σ₃) * (σ₂ - σ₄) * (σ₃ - σ₄)) ^ 2 := by
  unfold quarticRootDiscriminant
  rfl

/-- M\"obius (linear fractional) transformation $\sigma = \frac{A \tilde{\sigma} + B}
{C \tilde{\sigma} + D}$ (Eq. (5)). -/
def moebiusTransform {𝕜 : Type*} [Field 𝕜] (A B C D z : 𝕜) : 𝕜 :=
  (A * z + B) / (C * z + D)

@[simp]
theorem moebiusTransform_apply {𝕜 : Type*} [Field 𝕜] (A B C D z : 𝕜) :
    moebiusTransform A B C D z = (A * z + B) / (C * z + D) := by
  unfold moebiusTransform
  rfl

/-- Inverse M\"obius transformation $\tilde{\sigma}_j = \frac{D \sigma_j - B}{-C \sigma_j + A}$
(Eq. (S10)). -/
def invMoebiusTransform {𝕜 : Type*} [Field 𝕜] (A B C D z : 𝕜) : 𝕜 :=
  (D * z - B) / (-C * z + A)

@[simp]
theorem invMoebiusTransform_apply {𝕜 : Type*} [Field 𝕜] (A B C D z : 𝕜) :
    invMoebiusTransform A B C D z = (D * z - B) / (-C * z + A) := by
  unfold invMoebiusTransform
  rfl

/-- Affine coordinate transformation $x = x_0 + (AD - BC) \tilde{x}$ accompanying the M\"obius
density map. -/
def conformalCoord {𝕜 : Type*} [Field 𝕜] (x₀ A B C D xTilde : 𝕜) : 𝕜 :=
  x₀ + (A * D - B * C) * xTilde

@[simp]
theorem conformalCoord_apply {𝕜 : Type*} [Field 𝕜] (x₀ A B C D xTilde : 𝕜) :
    conformalCoord x₀ A B C D xTilde = x₀ + (A * D - B * C) * xTilde := by
  unfold conformalCoord
  rfl

/-- Four-point cross-ratio $(z_1, z_2; z_3, z_4) = \frac{z_3 - z_1}{z_3 - z_2}
\frac{z_4 - z_2}{z_4 - z_1}$ as defined in Eq. (S15). -/
def crossRatio4 {𝕜 : Type*} [Field 𝕜] (z₁ z₂ z₃ z₄ : 𝕜) : 𝕜 :=
  ((z₃ - z₁) / (z₃ - z₂)) * ((z₄ - z₂) / (z₄ - z₁))

@[simp]
theorem crossRatio4_apply {𝕜 : Type*} [Field 𝕜] (z₁ z₂ z₃ z₄ : 𝕜) :
    crossRatio4 z₁ z₂ z₃ z₄ = ((z₃ - z₁) / (z₃ - z₂)) * ((z₄ - z₂) / (z₄ - z₁)) := by
  unfold crossRatio4
  rfl

/-- Elliptic modulus squared $k^2 = \frac{\sigma_4 - \sigma_3}{\sigma_4 - \sigma_2}
\frac{\sigma_2 - \sigma_1}{\sigma_3 - \sigma_1}$ for a W-shaped quartic (Eq. (S16)). -/
def ellipticModulusSq {𝕜 : Type*} [Field 𝕜] (σ₁ σ₂ σ₃ σ₄ : 𝕜) : 𝕜 :=
  ((σ₄ - σ₃) / (σ₄ - σ₂)) * ((σ₂ - σ₁) / (σ₃ - σ₁))

@[simp]
theorem ellipticModulusSq_apply {𝕜 : Type*} [Field 𝕜] (σ₁ σ₂ σ₃ σ₄ : 𝕜) :
    ellipticModulusSq σ₁ σ₂ σ₃ σ₄ = ((σ₄ - σ₃) / (σ₄ - σ₂)) * ((σ₂ - σ₁) / (σ₃ - σ₁)) := by
  unfold ellipticModulusSq
  rfl

/-- Complementary elliptic modulus squared $k'^2 = \frac{\sigma_3 - \sigma_2}{\sigma_4 - \sigma_2}
\frac{\sigma_4 - \sigma_1}{\sigma_3 - \sigma_1}$ for an M-shaped quartic (Eq. (S17)). -/
def complementaryModulusSq {𝕜 : Type*} [Field 𝕜] (σ₁ σ₂ σ₃ σ₄ : 𝕜) : 𝕜 :=
  ((σ₃ - σ₂) / (σ₄ - σ₂)) * ((σ₄ - σ₁) / (σ₃ - σ₁))

@[simp]
theorem complementaryModulusSq_apply {𝕜 : Type*} [Field 𝕜] (σ₁ σ₂ σ₃ σ₄ : 𝕜) :
    complementaryModulusSq σ₁ σ₂ σ₃ σ₄ =
      ((σ₃ - σ₂) / (σ₄ - σ₂)) * ((σ₄ - σ₁) / (σ₃ - σ₁)) := by
  unfold complementaryModulusSq
  rfl

/-- Classical Hamiltonian $\mathcal{H}(\sigma', \sigma) = \frac{1}{2} (\sigma')^2 + U(\sigma)$
in the Newtonian mechanics correspondence (Eq. (7)). -/
noncomputable def classicalHamiltonian (U : ℝ → ℝ) (v q : ℝ) : ℝ :=
  (1 / 2) * v ^ 2 + U q

@[simp]
theorem classicalHamiltonian_apply (U : ℝ → ℝ) (v q : ℝ) :
    classicalHamiltonian U v q = (1 / 2) * v ^ 2 + U q := by
  unfold classicalHamiltonian
  rfl

/-- Classical potential $U(\sigma) = 2 a_0 - P(\sigma) / 2$ associated with the quartic density
polynomial $P(\sigma)$. -/
noncomputable def nlsePotential (a₄ a₃ a₂ a₁ a₀ σ : ℝ) : ℝ :=
  2 * a₀ - densityPolyVal a₄ a₃ a₂ a₁ a₀ σ / 2

@[simp]
theorem nlsePotential_apply (a₄ a₃ a₂ a₁ a₀ σ : ℝ) :
    nlsePotential a₄ a₃ a₂ a₁ a₀ σ = 2 * a₀ - densityPolyVal a₄ a₃ a₂ a₁ a₀ σ / 2 := by
  unfold nlsePotential
  rfl

end Papers.arxiv_2306_17720
