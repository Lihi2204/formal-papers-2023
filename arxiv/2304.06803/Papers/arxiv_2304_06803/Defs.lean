module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Burroni, Justin Domke, Daniel
   Sheldon, "Sample Average Approximation for Black-Box VI", arXiv:2304.06803 (v2),
   https://arxiv.org/abs/2304.06803v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.SampleAverage
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Definitions for Sample Average Approximation in Black-Box Variational Inference

Core definitions and definitional API lemmas for *Sample Average Approximation for Black-Box VI*
(`arXiv:2304.06803v2`), built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`ProbabilityTheory.multivariateGaussian`,
`TauCeti.Probability.multivariateGaussianPDFReal`, `TauCeti.PosDiagLowerTriangular`,
`TauCeti.choleskyReconstruction`, and `ProbabilityTheory.saaIndexedObjective`).

## Main declarations

* `Papers.arxiv_2304_06803.elbo`, `Papers.arxiv_2304_06803.logWeight`,
  `Papers.arxiv_2304_06803.saaElbo`: Evidence Lower Bound (ELBO), reparameterized log-weights
  (log-importance ratios), and Sample Average Approximation (SAA) training objective.
* `Papers.arxiv_2304_06803.SatisfiesStrongWolfeAscent`: strong Wolfe line-search conditions for
  maximizing a differentiable objective along an ascent direction.
* `Papers.arxiv_2304_06803.gaussianCov`, `Papers.arxiv_2304_06803.gaussianApprox`,
  `Papers.arxiv_2304_06803.gaussianApproxDensity`,
  `Papers.arxiv_2304_06803.gaussianReparam`, `Papers.arxiv_2304_06803.gaussianElbo`,
  `Papers.arxiv_2304_06803.gaussianSaaElbo`: dense-covariance multivariate Gaussian variational
  family parameterized by mean and lower-triangular positive-diagonal Cholesky factor.

## Source correspondence

* `background.tex`: `elbo`.
* `methods.tex` (, items `i)`–`ii)`):
  `logWeight`, `saaElbo`, `SatisfiesStrongWolfeAscent`.
* `appendix-addendum.tex`:
  `gaussianCov`, `gaussianApprox`, `gaussianApproxDensity`, `gaussianReparam`, `gaussianElbo`,
  `gaussianSaaElbo`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_06803

open MeasureTheory ProbabilityTheory Real
open scoped Gradient InnerProductSpace Matrix

section VariationalObjectives

variable {Θ Z E ι : Type*}

/-- The Evidence Lower Bound (ELBO) $\mathcal{L}(\theta) = \mathbb{E}_{Z \sim q_\theta}
[\ln p(Z, x) - \ln q_\theta(Z)]$ for target unnormalized joint density `p : Z → ℝ` and
approximating family `q : Θ → Measure Z` with reference densities `qDens : Θ → Z → ℝ`. -/
def elbo [MeasurableSpace Z] (q : Θ → Measure Z) (p : Z → ℝ) (qDens : Θ → Z → ℝ)
    (θ : Θ) : ℝ :=
  ∫ z, Real.log (p z) - Real.log (qDens θ z) ∂(q θ)

theorem elbo_def [MeasurableSpace Z] (q : Θ → Measure Z) (p : Z → ℝ) (qDens : Θ → Z → ℝ) :
    elbo q p qDens = fun θ ↦ ∫ z, Real.log (p z) - Real.log (qDens θ z) ∂(q θ) := by
  unfold elbo; rfl

@[simp, grind =]
theorem elbo_apply [MeasurableSpace Z] (q : Θ → Measure Z) (p : Z → ℝ) (qDens : Θ → Z → ℝ)
    (θ : Θ) :
    elbo q p qDens θ = ∫ z, Real.log (p z) - Real.log (qDens θ z) ∂(q θ) := by
  unfold elbo; rfl

/-- Reparameterized log-weight (log-importance ratio)
$v_\theta(\epsilon) = \ln p(z_\theta(\epsilon), x) - \ln q_\theta(z_\theta(\epsilon))$. -/
def logWeight (p : Z → ℝ) (qDens : Θ → Z → ℝ) (reparam : Θ → E → Z) (θ : Θ) (ε : E) : ℝ :=
  Real.log (p (reparam θ ε)) - Real.log (qDens θ (reparam θ ε))

theorem logWeight_def (p : Z → ℝ) (qDens : Θ → Z → ℝ) (reparam : Θ → E → Z) :
    logWeight p qDens reparam =
      fun θ ε ↦ Real.log (p (reparam θ ε)) - Real.log (qDens θ (reparam θ ε)) := by
  unfold logWeight; rfl

@[simp, grind =]
theorem logWeight_apply (p : Z → ℝ) (qDens : Θ → Z → ℝ) (reparam : Θ → E → Z)
    (θ : Θ) (ε : E) :
    logWeight p qDens reparam θ ε =
      Real.log (p (reparam θ ε)) - Real.log (qDens θ (reparam θ ε)) := by
  unfold logWeight; rfl

/-- Sample Average Approximation (SAA) training objective
$\hat{\mathcal{L}}_{\boldsymbol{\epsilon}}(\theta) =
|\iota|^{-1} \sum_{i \in \iota} v_\theta(\epsilon_i)$,
realized via `ProbabilityTheory.saaIndexedObjective`. -/
def saaElbo [Fintype ι] (p : Z → ℝ) (qDens : Θ → Z → ℝ) (reparam : Θ → E → Z)
    (ε : ι → E) (θ : Θ) : ℝ :=
  saaIndexedObjective (logWeight p qDens reparam) ε θ

theorem saaElbo_def [Fintype ι] (p : Z → ℝ) (qDens : Θ → Z → ℝ) (reparam : Θ → E → Z)
    (ε : ι → E) (θ : Θ) :
    saaElbo p qDens reparam ε θ = saaIndexedObjective (logWeight p qDens reparam) ε θ := by
  unfold saaElbo; rfl

@[simp, grind =]
theorem saaElbo_apply [Fintype ι] (p : Z → ℝ) (qDens : Θ → Z → ℝ) (reparam : Θ → E → Z)
    (ε : ι → E) (θ : Θ) :
    saaElbo p qDens reparam ε θ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
      (Real.log (p (reparam θ (ε i))) - Real.log (qDens θ (reparam θ (ε i)))) := by
  simp only [saaElbo_def, saaIndexedObjective_apply, logWeight_apply]

end VariationalObjectives

section LineSearch

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Strong Wolfe line-search conditions for maximizing `f : H → ℝ` from `θ` along `r` with
parameters `(c₁, c₂)` and step size `γ > 0`:
(i) sufficient increase $f(\theta) + c_1 \gamma \langle \nabla f(\theta), r \rangle \le
f(\theta + \gamma r)$, and
(ii) modified curvature $|\langle \nabla f(\theta + \gamma r), r \rangle| \le c_2 |\langle
\nabla f(\theta), r \rangle|$. -/
def SatisfiesStrongWolfeAscent (f : H → ℝ) (θ r : H) (c₁ c₂ γ : ℝ) : Prop :=
  0 < γ ∧
    f θ + c₁ * γ * ⟪∇ f θ, r⟫_ℝ ≤ f (θ + γ • r) ∧
    |⟪∇ f (θ + γ • r), r⟫_ℝ| ≤ c₂ * |⟪∇ f θ, r⟫_ℝ|

theorem satisfiesStrongWolfeAscent_def (f : H → ℝ) (θ r : H) (c₁ c₂ γ : ℝ) :
    SatisfiesStrongWolfeAscent f θ r c₁ c₂ γ =
      (0 < γ ∧
        f θ + c₁ * γ * ⟪∇ f θ, r⟫_ℝ ≤ f (θ + γ • r) ∧
        |⟪∇ f (θ + γ • r), r⟫_ℝ| ≤ c₂ * |⟪∇ f θ, r⟫_ℝ|) := by
  unfold SatisfiesStrongWolfeAscent; rfl

@[simp, grind =]
theorem satisfiesStrongWolfeAscent_iff (f : H → ℝ) (θ r : H) (c₁ c₂ γ : ℝ) :
    SatisfiesStrongWolfeAscent f θ r c₁ c₂ γ ↔
      0 < γ ∧
        f θ + c₁ * γ * ⟪∇ f θ, r⟫_ℝ ≤ f (θ + γ • r) ∧
        |⟪∇ f (θ + γ • r), r⟫_ℝ| ≤ c₂ * |⟪∇ f θ, r⟫_ℝ| := by
  rw [satisfiesStrongWolfeAscent_def]

end LineSearch

section GaussianFamily

/-- Covariance matrix $\Sigma = L L^{\mathrm{T}}$ reconstructed from a lower-triangular Cholesky
factor `L : TauCeti.PosDiagLowerTriangular d` with strictly positive diagonal entries. -/
def gaussianCov {d : ℕ} (L : TauCeti.PosDiagLowerTriangular d) : Matrix (Fin d) (Fin d) ℝ :=
  (TauCeti.choleskyReconstruction L).1

theorem gaussianCov_def {d : ℕ} (L : TauCeti.PosDiagLowerTriangular d) :
    gaussianCov L = (TauCeti.choleskyReconstruction L).1 := by
  unfold gaussianCov; rfl

@[simp, grind =]
theorem gaussianCov_coe {d : ℕ} (L : TauCeti.PosDiagLowerTriangular d) :
    (gaussianCov L : Matrix (Fin d) (Fin d) ℝ) = L.1 * L.1ᵀ := by
  rw [gaussianCov_def, TauCeti.choleskyReconstruction_coe]

/-- Positive definiteness of $L L^{\mathrm{T}}$. -/
theorem gaussianCov_posDef {d : ℕ} (L : TauCeti.PosDiagLowerTriangular d) :
    (gaussianCov L).PosDef := by
  rw [gaussianCov_def]
  exact (TauCeti.choleskyReconstruction L).2

/-- Dense-covariance multivariate Gaussian variational distribution $q_\theta = \mathcal{N}(\mu,
L L^{\mathrm{T}})$ on `EuclideanSpace ℝ (Fin d)` for `θ = (μ, L)`. -/
def gaussianApprox (d : ℕ)
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian θ.1 (gaussianCov θ.2)

theorem gaussianApprox_def (d : ℕ)
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d) :
    gaussianApprox d θ = multivariateGaussian θ.1 (gaussianCov θ.2) := by
  unfold gaussianApprox; rfl

/-- Lebesgue density of $q_\theta = \mathcal{N}(\mu, L L^{\mathrm{T}})$. -/
def gaussianApproxDensity (d : ℕ)
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal θ.1 (gaussianCov θ.2) z

theorem gaussianApproxDensity_def (d : ℕ)
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d) :
    gaussianApproxDensity d θ =
      TauCeti.Probability.multivariateGaussianPDFReal θ.1 (gaussianCov θ.2) := by
  unfold gaussianApproxDensity; rfl

theorem gaussianApproxDensity_apply (d : ℕ)
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d)
    (z : EuclideanSpace ℝ (Fin d)) :
    gaussianApproxDensity d θ z =
      TauCeti.Probability.multivariateGaussianPDFReal θ.1 (gaussianCov θ.2) z := by
  unfold gaussianApproxDensity; rfl

/-- Standard reparameterization map $z_\theta(\epsilon) = \mu + L \epsilon$. -/
def gaussianReparam (d : ℕ)
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d)
    (ε : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  θ.1 + θ.2.1.toEuclideanLin ε

theorem gaussianReparam_def (d : ℕ)
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d)
    (ε : EuclideanSpace ℝ (Fin d)) :
    gaussianReparam d θ ε = θ.1 + θ.2.1.toEuclideanLin ε := by
  unfold gaussianReparam; rfl

@[simp, grind =]
theorem gaussianReparam_apply (d : ℕ)
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d)
    (ε : EuclideanSpace ℝ (Fin d)) :
    gaussianReparam d θ ε = θ.1 + θ.2.1.toEuclideanLin ε := by
  unfold gaussianReparam; rfl

/-- Evidence Lower Bound for the dense-covariance Gaussian variational family. -/
def gaussianElbo (d : ℕ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d) : ℝ :=
  elbo (gaussianApprox d) p (gaussianApproxDensity d) θ

theorem gaussianElbo_def (d : ℕ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d) :
    gaussianElbo d p θ = elbo (gaussianApprox d) p (gaussianApproxDensity d) θ := by
  unfold gaussianElbo; rfl

/-- SAA ELBO training objective for the dense-covariance Gaussian variational family. -/
def gaussianSaaElbo (d : ℕ) {n : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d) : ℝ :=
  saaElbo p (gaussianApproxDensity d) (gaussianReparam d) ε θ

theorem gaussianSaaElbo_def (d : ℕ) {n : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d) :
    gaussianSaaElbo d p ε θ =
      saaElbo p (gaussianApproxDensity d) (gaussianReparam d) ε θ := by
  unfold gaussianSaaElbo; rfl

theorem gaussianSaaElbo_apply (d : ℕ) {n : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d) :
    gaussianSaaElbo d p ε θ = (n : ℝ)⁻¹ * ∑ i : Fin n,
      (Real.log (p (gaussianReparam d θ (ε i))) -
        Real.log (gaussianApproxDensity d θ (gaussianReparam d θ (ε i)))) := by
  simp [gaussianSaaElbo_def]

end GaussianFamily

end Papers.arxiv_2304_06803
