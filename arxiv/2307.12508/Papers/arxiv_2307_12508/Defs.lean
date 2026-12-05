module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-ichi Amari, Takeru Matsuda,
   "Information Geometry of Wasserstein Statistics on Shapes and Affine Deformations",
   arXiv:2307.12508, https://arxiv.org/abs/2307.12508v3. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions for Information Geometry of Wasserstein Statistics on Shapes

Foundational definitions for Amari and Matsuda (2023), *Information Geometry of Wasserstein
Statistics on Shapes and Affine Deformations* (`arXiv:2307.12508`): standard shape densities,
spherical symmetry, the affine deformation model, invariant divergences (`α`-divergence, KL,
Hellinger), the `L²`-Wasserstein divergence, Fisher and Wasserstein score functions, the Fisher
and Wasserstein Riemannian metrics, Wasserstein covariance, and sample moments.

## Main declarations

- `IsStandardShape`, `IsSphericallySymmetric`: standard shape distributions with zero mean and
  identity covariance (`\eqref{eq:am2}`--`\eqref{eq:am4}`), and spherically symmetric waveforms.
- `affineDeform`, `affineDeformInv`, `affineDeformDensity`: affine coordinate transformation
  `T_θ(x) = Λ (x - μ)` and deformed density `p(x, θ) = |det Λ| f(Λ (x - μ))`
  (`\eqref{eq:am220230131}`).
- `alphaDiv`, `klDivDensity`, `hellingerDivDensity`, `wassersteinDiv`: invariant divergences
  and `L²`-Wasserstein divergence (`D_W = W_2^2`).
- `fisherScore`, `fisherMetric`: Fisher score function and Fisher--Rao metric tensor.
- `laplacianVec`, `weightedDiv`, `IsWassersteinScore`, `wassersteinMetric`: Euclidean Laplacian,
  weighted divergence `Δ_p Φ = div(p ∇Φ)`, Wasserstein score equation (`\eqref{eq:poisson}`),
  and Wasserstein information matrix (`\eqref{WIM}`).
- `wassersteinCov`, `sampleMean`, `sampleCovMatrix`: Wasserstein covariance (`\eqref{Wcov}`)
  and sample first and second moments.
- `isStandardShape_standardGaussianPDF`, `isSphericallySymmetric_standardGaussianPDF`: concrete
  non-vacuity witness via the standard `d`-dimensional Gaussian density.

## Source correspondence

- `IGWS_v3.tex`, Sections 1--6
  (`\label{sec:1}`--`\label{sec:robust}`).

## Formalization Notes

- None in these definitions (see `README.md#formalization-notes` for the transpose in
  the Wasserstein--Cramér--Rao inequality `\eqref{eq:WCR}`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2307_12508

section ShapesAndAffineDeformations

variable {d : ℕ}

/-- A standard shape probability density `f : EuclideanSpace ℝ (Fin d) → ℝ` satisfying
`∫ f(z) dz = 1` with finite second moments, zero mean `∫ z f(z) dz = 0`, and identity second
moment matrix `∫ z zᵀ f(z) dz = I` (`\eqref{eq:am2}`--`\eqref{eq:am4}`). -/
def IsStandardShape (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  InformationTheory.HasFiniteSecondMoment f ∧
    InformationTheory.densityFirstMoment f = 0 ∧
    ∀ i j : Fin d, ∫ z : EuclideanSpace ℝ (Fin d), (z i * z j) * f z = if i = j then 1 else 0

lemma isStandardShape_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStandardShape f ↔
      InformationTheory.HasFiniteSecondMoment f ∧
        InformationTheory.densityFirstMoment f = 0 ∧
        ∀ i j : Fin d, ∫ z : EuclideanSpace ℝ (Fin d), (z i * z j) * f z = if i = j then 1 else 0 :=
  Iff.rfl

@[simp]
lemma isStandardShape_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStandardShape f ↔
      InformationTheory.HasFiniteSecondMoment f ∧
        InformationTheory.densityFirstMoment f = 0 ∧
        ∀ i j : Fin d, ∫ z : EuclideanSpace ℝ (Fin d), (z i * z j) * f z = if i = j then 1 else 0 :=
  Iff.rfl

lemma IsStandardShape.hasFiniteSecondMoment {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsStandardShape f) : InformationTheory.HasFiniteSecondMoment f := hf.1

lemma IsStandardShape.isProbabilityDensity {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsStandardShape f) : InformationTheory.IsProbabilityDensity f := hf.1.1

lemma IsStandardShape.firstMoment_eq_zero {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsStandardShape f) : InformationTheory.densityFirstMoment f = 0 := hf.2.1

lemma IsStandardShape.secondMoment_entry {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsStandardShape f) (i j : Fin d) :
    ∫ z : EuclideanSpace ℝ (Fin d), (z i * z j) * f z = if i = j then 1 else 0 := hf.2.2 i j

/-- A density `f : EuclideanSpace ℝ (Fin d) → ℝ` is spherically symmetric with radial profile
`g : ℝ → ℝ` if `f(z) = g(‖z‖)` for all `z`. -/
def IsSphericallySymmetric (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ z : EuclideanSpace ℝ (Fin d), f z = g ‖z‖

lemma isSphericallySymmetric_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : ℝ → ℝ) :
    IsSphericallySymmetric f g ↔ ∀ z : EuclideanSpace ℝ (Fin d), f z = g ‖z‖ := Iff.rfl

@[simp]
lemma isSphericallySymmetric_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : ℝ → ℝ} :
    IsSphericallySymmetric f g ↔ ∀ z : EuclideanSpace ℝ (Fin d), f z = g ‖z‖ := Iff.rfl

/-- Affine deformation map `T_θ(x) = Λ (x - μ)` on `EuclideanSpace ℝ (Fin d)`. -/
def affineDeform (μ : EuclideanSpace ℝ (Fin d)) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Λ *ᵥ (x.ofLp - μ.ofLp))

lemma affineDeform_def (μ : EuclideanSpace ℝ (Fin d)) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    affineDeform μ Λ x = WithLp.toLp 2 (Λ *ᵥ (x.ofLp - μ.ofLp)) := rfl

@[simp]
lemma affineDeform_apply (μ : EuclideanSpace ℝ (Fin d)) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    affineDeform μ Λ x = WithLp.toLp 2 (Λ *ᵥ (x.ofLp - μ.ofLp)) := rfl

lemma affineDeform_coord (μ : EuclideanSpace ℝ (Fin d)) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    affineDeform μ Λ x i = ∑ j : Fin d, Λ i j * (x j - μ j) := by
  simp [affineDeform, Matrix.mulVec, dotProduct]

/-- Inverse affine deformation `z ↦ Λ⁻¹ z + μ` when `Λ` is invertible. -/
def affineDeformInv (μ : EuclideanSpace ℝ (Fin d)) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Λ⁻¹ *ᵥ z.ofLp + μ.ofLp)

lemma affineDeformInv_def (μ : EuclideanSpace ℝ (Fin d)) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    affineDeformInv μ Λ z = WithLp.toLp 2 (Λ⁻¹ *ᵥ z.ofLp + μ.ofLp) := rfl

lemma affineDeform_affineDeformInv (μ : EuclideanSpace ℝ (Fin d)) {Λ : Matrix (Fin d) (Fin d) ℝ}
    (hΛ : IsUnit Λ.det) (z : EuclideanSpace ℝ (Fin d)) :
    affineDeform μ Λ (affineDeformInv μ Λ z) = z := by
  ext i
  simp [affineDeform, affineDeformInv, Matrix.mul_nonsing_inv _ hΛ]

lemma affineDeformInv_affineDeform (μ : EuclideanSpace ℝ (Fin d)) {Λ : Matrix (Fin d) (Fin d) ℝ}
    (hΛ : IsUnit Λ.det) (x : EuclideanSpace ℝ (Fin d)) :
    affineDeformInv μ Λ (affineDeform μ Λ x) = x := by
  ext i
  simp [affineDeform, affineDeformInv, Matrix.nonsing_inv_mul _ hΛ]

/-- Density of the affine deformation statistical model
`p(x, (μ, Λ)) = |det Λ| f(Λ (x - μ))` (`\eqref{eq:am220230131}`). -/
def affineDeformDensity (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (Λ : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |Λ.det| * f (affineDeform μ Λ x)

lemma affineDeformDensity_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (Λ : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    affineDeformDensity f μ Λ x = |Λ.det| * f (affineDeform μ Λ x) := rfl

@[simp]
lemma affineDeformDensity_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (Λ : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    affineDeformDensity f μ Λ x = |Λ.det| * f (affineDeform μ Λ x) := rfl

end ShapesAndAffineDeformations

section DivergencesAndMetrics

variable {d m : ℕ}

/-- Amari's `α`-divergence `D_α[p, q] = 4 / (1 - α^2) * (1 - ∫ p(x)^((1+α)/2) q(x)^((1-α)/2) dx)`
for `α ≠ ±1` (Section 2 of `IGWS_v3.tex`). -/
def alphaDiv (α : ℝ) (p q : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (4 / (1 - α ^ 2)) *
    (1 - ∫ x : EuclideanSpace ℝ (Fin d), p x ^ ((1 + α) / 2) * q x ^ ((1 - α) / 2))

lemma alphaDiv_def (α : ℝ) (p q : EuclideanSpace ℝ (Fin d) → ℝ) :
    alphaDiv α p q = (4 / (1 - α ^ 2)) *
      (1 - ∫ x : EuclideanSpace ℝ (Fin d), p x ^ ((1 + α) / 2) * q x ^ ((1 - α) / 2)) := rfl

/-- Kullback--Leibler divergence `D_1[p, q] = ∫ p(x) log(p(x) / q(x)) dx` for Lebesgue densities
on `EuclideanSpace ℝ (Fin d)` (Section 2 of `IGWS_v3.tex`). -/
def klDivDensity (p q : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), p x * Real.log (p x / q x)

lemma klDivDensity_def (p q : EuclideanSpace ℝ (Fin d) → ℝ) :
    klDivDensity p q = ∫ x : EuclideanSpace ℝ (Fin d), p x * Real.log (p x / q x) := rfl

/-- Squared Hellinger divergence `H^2[p, q] = (1/2) ∫ (√p(x) - √q(x))^2 dx`
(Section 2 of `IGWS_v3.tex`). -/
def hellingerDivDensity (p q : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d), (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2

lemma hellingerDivDensity_def (p q : EuclideanSpace ℝ (Fin d) → ℝ) :
    hellingerDivDensity p q =
      (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d), (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 := rfl

/-- The `L²`-Wasserstein divergence `D_W[μ, ν] = W_2(μ, ν)^2` on probability measures over
`EuclideanSpace ℝ (Fin d)` (Section 2 of `IGWS_v3.tex`). -/
def wassersteinDiv (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2

lemma wassersteinDiv_def (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    wassersteinDiv μ ν = (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 := rfl

@[simp]
lemma wassersteinDiv_self (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    wassersteinDiv μ μ = 0 := by
  simp [wassersteinDiv]

lemma wassersteinDiv_nonneg (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ wassersteinDiv μ ν :=
  sq_nonneg _

/-- Fisher score function `S^F_i(θ, x) = ∂_{θ_i} log p(x, θ)` for a parameterized density family
`p : (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ` (Section 3 of `IGWS_v3.tex`). -/
def fisherScore (p : (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin m)
    (θ : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (fun η ↦ Real.log (p η x)) θ (Pi.single i 1)

lemma fisherScore_def (p : (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin m)
    (θ : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fisherScore p i θ x = fderiv ℝ (fun η ↦ Real.log (p η x)) θ (Pi.single i 1) := rfl

/-- Fisher--Rao Riemannian metric tensor
`g^F_{ij}(θ) = ∫ p(x, θ) S^F_i(θ, x) S^F_j(θ, x) dx` (Section 3 of `IGWS_v3.tex`). -/
def fisherMetric (p : (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    ∫ x : EuclideanSpace ℝ (Fin d), p θ x * fisherScore p i θ x * fisherScore p j θ x

lemma fisherMetric_def (p : (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (θ : Fin m → ℝ) :
    fisherMetric p θ = Matrix.of fun i j ↦
      ∫ x : EuclideanSpace ℝ (Fin d), p θ x * fisherScore p i θ x * fisherScore p j θ x := rfl

@[simp]
lemma fisherMetric_apply (p : (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : Fin m → ℝ) (i j : Fin m) :
    fisherMetric p θ i j =
      ∫ x : EuclideanSpace ℝ (Fin d), p θ x * fisherScore p i θ x * fisherScore p j θ x := rfl

/-- Euclidean Laplacian `Δ_x φ(x) = ∑_{i=1}^d ∂²φ / ∂x_i² (x)` on `EuclideanSpace ℝ (Fin d)`. -/
def laplacianVec (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d,
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ gradient φ y i) x (EuclideanSpace.single i 1)

lemma laplacianVec_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    laplacianVec φ x = ∑ i : Fin d,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ gradient φ y i) x (EuclideanSpace.single i 1) :=
  rfl

/-- Density-weighted divergence operator `Δ_p Φ(x) = ∑_{i=1}^d ∂_{x_i}(p(x) (∇Φ(x))_i)`
(Section 2 of `IGWS_v3.tex`). -/
def weightedDiv (p Φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d,
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ p y * gradient Φ y i) x
      (EuclideanSpace.single i 1)

lemma weightedDiv_def (p Φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    weightedDiv p Φ x = ∑ i : Fin d,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ p y * gradient Φ y i) x
        (EuclideanSpace.single i 1) := rfl

/-- `score : EuclideanSpace ℝ (Fin d) → ℝ` is a Wasserstein score function for parameter direction
`v` at density `p : P → EuclideanSpace ℝ (Fin d) → ℝ` (`\eqref{eq:poisson}` and
`E_θ[S] = 0`). -/
def IsWassersteinScore {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (p : P → EuclideanSpace ℝ (Fin d) → ℝ) (θ : P) (v : P)
    (score : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x : EuclideanSpace ℝ (Fin d),
    inner (𝕜 := ℝ) (gradient (fun y ↦ Real.log (p θ y)) x) (gradient score x) +
      laplacianVec score x + fderiv ℝ (fun η ↦ Real.log (p η x)) θ v = 0) ∧
    ∫ x : EuclideanSpace ℝ (Fin d), score x * p θ x = 0

lemma isWassersteinScore_def {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (p : P → EuclideanSpace ℝ (Fin d) → ℝ) (θ : P) (v : P)
    (score : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsWassersteinScore p θ v score ↔
      (∀ x : EuclideanSpace ℝ (Fin d),
        inner (𝕜 := ℝ) (gradient (fun y ↦ Real.log (p θ y)) x) (gradient score x) +
          laplacianVec score x + fderiv ℝ (fun η ↦ Real.log (p η x)) θ v = 0) ∧
        ∫ x : EuclideanSpace ℝ (Fin d), score x * p θ x = 0 := Iff.rfl

/-- Wasserstein information matrix `G_W(θ)_{ij} = ∫ p(x, θ) ⟪∇ S^W_i(x), ∇ S^W_j(x)⟫ dx`
given Wasserstein score functions `scoreW : Fin m → EuclideanSpace ℝ (Fin d) → ℝ`
(`\eqref{WIM}`). -/
def wassersteinMetric (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (scoreW : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    ∫ x : EuclideanSpace ℝ (Fin d),
      p x * inner (𝕜 := ℝ) (gradient (scoreW i) x) (gradient (scoreW j) x)

lemma wassersteinMetric_def (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (scoreW : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    wassersteinMetric p scoreW = Matrix.of fun i j ↦
      ∫ x : EuclideanSpace ℝ (Fin d),
        p x * inner (𝕜 := ℝ) (gradient (scoreW i) x) (gradient (scoreW j) x) := rfl

@[simp]
lemma wassersteinMetric_apply (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (scoreW : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin m) :
    wassersteinMetric p scoreW i j =
      ∫ x : EuclideanSpace ℝ (Fin d),
        p x * inner (𝕜 := ℝ) (gradient (scoreW i) x) (gradient (scoreW j) x) := rfl

/-- Wasserstein covariance matrix of an estimator `est : EuclideanSpace ℝ (Fin d) → Fin m → ℝ`
under density `p`: `Var^W_p[est]_{ab} = ∫ p(x) ⟪∇ est_a(x), ∇ est_b(x)⟫ dx`
(`\eqref{Wcov}`). -/
def wassersteinCov (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (est : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b ↦
    ∫ x : EuclideanSpace ℝ (Fin d),
      p x * inner (𝕜 := ℝ) (gradient (fun y ↦ est y a) x) (gradient (fun y ↦ est y b) x)

lemma wassersteinCov_def (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (est : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    wassersteinCov p est = Matrix.of fun a b ↦
      ∫ x : EuclideanSpace ℝ (Fin d),
        p x * inner (𝕜 := ℝ) (gradient (fun y ↦ est y a) x) (gradient (fun y ↦ est y b) x) := rfl

@[simp]
lemma wassersteinCov_apply (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (est : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (a b : Fin m) :
    wassersteinCov p est a b =
      ∫ x : EuclideanSpace ℝ (Fin d),
        p x * inner (𝕜 := ℝ) (gradient (fun y ↦ est y a) x) (gradient (fun y ↦ est y b) x) := rfl

/-- Sample mean `(1 / n) ∑_{t=1}^n x_t` of `n` observations in `EuclideanSpace ℝ (Fin d)`. -/
def sampleMean {n : ℕ} (xs : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ t : Fin n, xs t

lemma sampleMean_def {n : ℕ} (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    sampleMean xs = (n : ℝ)⁻¹ • ∑ t : Fin n, xs t := rfl

@[simp]
lemma sampleMean_apply {n : ℕ} (xs : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    sampleMean xs i = (n : ℝ)⁻¹ * ∑ t : Fin n, xs t i := by
  simp [sampleMean, Finset.sum_apply]

/-- Empirical centered second-moment (sample covariance) matrix
`(1 / n) ∑_{t=1}^n (x_t - x̄)(x_t - x̄)ᵀ`. -/
def sampleCovMatrix {n : ℕ} (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    (n : ℝ)⁻¹ * ∑ t : Fin n, (xs t i - sampleMean xs i) * (xs t j - sampleMean xs j)

lemma sampleCovMatrix_def {n : ℕ} (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    sampleCovMatrix xs = Matrix.of fun i j ↦
      (n : ℝ)⁻¹ * ∑ t : Fin n, (xs t i - sampleMean xs i) * (xs t j - sampleMean xs j) := rfl

@[simp]
lemma sampleCovMatrix_apply {n : ℕ} (xs : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    sampleCovMatrix xs i j =
      (n : ℝ)⁻¹ * ∑ t : Fin n, (xs t i - sampleMean xs i) * (xs t j - sampleMean xs j) := rfl

end DivergencesAndMetrics

section NonVacuityWitness

/-- Non-vacuity witness: the standard `d`-dimensional Gaussian density
`(2π)^(-d/2) exp(-‖z‖^2 / 2)` is spherically symmetric with radial profile
`r ↦ (2π)^(-d/2) exp(-r^2 / 2)`. -/
theorem isSphericallySymmetric_standardGaussianPDF (d : ℕ) :
    IsSphericallySymmetric
      (InformationTheory.isotropicGaussianPDF (1 : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ)
      (fun r ↦ (2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / 2)) := by
  intro z
  rw [InformationTheory.isotropicGaussianPDF_apply zero_lt_one]
  simp

private def coordSwapIsometry {d : ℕ} (i j : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearEquiv :=
    { toFun := fun z ↦ WithLp.toLp 2 (z.ofLp ∘ Equiv.swap i j)
      map_add' := fun x y ↦ by ext k; simp
      map_smul' := fun c x ↦ by ext k; simp
      invFun := fun z ↦ WithLp.toLp 2 (z.ofLp ∘ Equiv.swap i j)
      left_inv := fun z ↦ by ext k; simp
      right_inv := fun z ↦ by ext k; simp }
  norm_map' := fun z ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Equiv.sum_comp (Equiv.swap i j) (fun k ↦ ‖z k‖ ^ 2)

private def coordReflectIsometry {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearEquiv :=
    { toFun := fun z ↦ WithLp.toLp 2 (fun k ↦ if k = i then -z k else z k)
      map_add' := fun x y ↦ by
        ext k; dsimp; split_ifs <;> simp [add_comm]
      map_smul' := fun c x ↦ by
        ext k; dsimp; split_ifs <;> simp
      invFun := fun z ↦ WithLp.toLp 2 (fun k ↦ if k = i then -z k else z k)
      left_inv := fun z ↦ by
        ext k; dsimp; split_ifs <;> simp
      right_inv := fun z ↦ by
        ext k; dsimp; split_ifs <;> simp }
  norm_map' := fun z ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp; split_ifs <;> simp

private lemma integrable_coord_mul_standardGaussian {d : ℕ} (i j : Fin d) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      (z i * z j) * InformationTheory.isotropicGaussianPDF (1 : ℝ) z) volume := by
  have h2 := InformationTheory.integrable_norm_sq_mul_isotropicGaussianPDF
    (E := EuclideanSpace ℝ (Fin d)) 1
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
      (z i * z j) * InformationTheory.isotropicGaussianPDF (1 : ℝ) z :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)) |>.mul
      (InformationTheory.contDiff_isotropicGaussianPDF (1 : ℝ) (k := 0)).continuous
  refine h2.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with z
  have hpdf := InformationTheory.isotropicGaussianPDF_nonneg (1 : ℝ) z
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hpdf]
  have hzi : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have hzj : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
  have hmul : |z i| * |z j| ≤ ‖z‖ ^ 2 := by
    nlinarith [abs_nonneg (z i), abs_nonneg (z j), norm_nonneg z]
  exact mul_le_mul_of_nonneg_right hmul hpdf

/-- Non-vacuity witness: the standard `d`-dimensional Gaussian density
`InformationTheory.isotropicGaussianPDF 1` is a standard shape density (`IsStandardShape`)
in every dimension `d`: it has unit mass, finite second moment, zero mean, and identity
covariance matrix. -/
theorem isStandardShape_standardGaussianPDF (d : ℕ) :
    IsStandardShape
      (InformationTheory.isotropicGaussianPDF (1 : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ) := by
  refine ⟨InformationTheory.hasFiniteSecondMoment_isotropicGaussianPDF zero_lt_one,
    InformationTheory.densityFirstMoment_isotropicGaussianPDF 1, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hdiag (k : Fin d) :
        (∫ z : EuclideanSpace ℝ (Fin d),
          (z k * z k) * InformationTheory.isotropicGaussianPDF (1 : ℝ) z) =
        (∫ z : EuclideanSpace ℝ (Fin d),
          (z i * z i) * InformationTheory.isotropicGaussianPDF (1 : ℝ) z) := by
      let e := coordSwapIsometry i k
      have hcomp := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
        (fun z : EuclideanSpace ℝ (Fin d) ↦
          (z k * z k) * InformationTheory.isotropicGaussianPDF (1 : ℝ) z)
      rw [← hcomp]
      congr 1; ext z
      have hpdf : InformationTheory.isotropicGaussianPDF (1 : ℝ) (e z) =
          InformationTheory.isotropicGaussianPDF (1 : ℝ) z := by
        rw [(isSphericallySymmetric_standardGaussianPDF d) (e z),
          (isSphericallySymmetric_standardGaussianPDF d) z, e.norm_map z]
      have hek : e z k = z i := by simp [e, coordSwapIsometry]
      rw [hek, hpdf]
    have hsum :
        (∑ k : Fin d, ∫ z : EuclideanSpace ℝ (Fin d),
          (z k * z k) * InformationTheory.isotropicGaussianPDF (1 : ℝ) z) = (d : ℝ) := by
      have hlin : ∀ s : Finset (Fin d),
          Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
            ∑ k ∈ s, (z k * z k) * InformationTheory.isotropicGaussianPDF (1 : ℝ) z) volume ∧
          (∑ k ∈ s, ∫ z : EuclideanSpace ℝ (Fin d),
            (z k * z k) * InformationTheory.isotropicGaussianPDF (1 : ℝ) z) =
          ∫ z : EuclideanSpace ℝ (Fin d),
            ∑ k ∈ s, (z k * z k) * InformationTheory.isotropicGaussianPDF (1 : ℝ) z := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
              ∑ k ∈ insert a s, (z k * z k) * InformationTheory.isotropicGaussianPDF (1 : ℝ) z)
              volume := by
            simp_rw [Finset.sum_insert ha]
            exact (integrable_coord_mul_standardGaussian a a).add ih.1
          refine ⟨hint, ?_⟩
          rw [Finset.sum_insert ha, ih.2,
            ← integral_add (integrable_coord_mul_standardGaussian a a) ih.1]
          congr 1; ext z; rw [Finset.sum_insert ha]
      rw [(hlin Finset.univ).2]
      have hpt : (fun z : EuclideanSpace ℝ (Fin d) ↦
          ∑ k : Fin d, (z k * z k) * InformationTheory.isotropicGaussianPDF (1 : ℝ) z) =
          fun z ↦ ‖z‖ ^ 2 * InformationTheory.isotropicGaussianPDF (1 : ℝ) z := by
        ext z
        rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, sq]
      rw [hpt, ← InformationTheory.densitySecondMoment_def,
        InformationTheory.densitySecondMoment_isotropicGaussianPDF zero_lt_one]
      simp
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
    exact mul_left_cancel₀ hd_ne (hsum.trans (mul_one _).symm)
  · simp only [hij, ↓reduceIte]
    let e := coordReflectIsometry i
    have hcomp := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        (z i * z j) * InformationTheory.isotropicGaussianPDF (1 : ℝ) z)
    have hpt :
        (fun z : EuclideanSpace ℝ (Fin d) ↦
          (e z i * e z j) * InformationTheory.isotropicGaussianPDF (1 : ℝ) (e z)) =
        fun z ↦ -((z i * z j) * InformationTheory.isotropicGaussianPDF (1 : ℝ) z) := by
      ext z
      have hpdf : InformationTheory.isotropicGaussianPDF (1 : ℝ) (e z) =
          InformationTheory.isotropicGaussianPDF (1 : ℝ) z := by
        rw [(isSphericallySymmetric_standardGaussianPDF d) (e z),
          (isSphericallySymmetric_standardGaussianPDF d) z, e.norm_map z]
      have hei : e z i = -z i := by simp [e, coordReflectIsometry]
      have hej : e z j = z j := by simp [e, coordReflectIsometry, Ne.symm hij]
      rw [hei, hej, hpdf]
      ring
    rw [hpt, integral_neg] at hcomp
    linarith

end NonVacuityWitness

end Papers.arxiv_2307_12508
