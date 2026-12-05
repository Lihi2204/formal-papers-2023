module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binxu Wang, John J. Vastola, "The Hidden
   Linear Structure in Score-Based Models and its Application", arXiv:2311.10892 (v1),
   https://arxiv.org/abs/2311.10892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Core Definitions for Gaussian and Mixture Score-Based Diffusion Models

This module defines the mathematical objects studied in Binxu Wang and John J. Vastola,
*The Hidden Linear Structure in Score-Based Models and its Application* (`arXiv:2311.10892v1`):
semi-orthogonal eigendecompositions, Woodbury-factored Gaussian scores, closed-form EDM and
VP-SDE probability flow ODE trajectories and ideal denoisers, Gaussian mixture and delta
point-cloud scores, empirical moments, and the hybrid Gaussian-teleportation Heun sampler.

## Main declarations

* `Papers.arxiv_2311_10892.IsSemiOrthogonal` and `IsCompactEigendecomp`: semi-orthogonal factor
  $U^\top U = I$ and compact eigendecomposition $S = U \Lambda U^\top$.
* `Papers.arxiv_2311_10892.gaussianScore` and `woodburyGaussianScore`: exact and
  Woodbury-factored score functions of $\mathcal{N}(\mu, S + \sigma^2 I)$.
* `Papers.arxiv_2311_10892.edmGaussianTrajectory` and `edmGaussianDenoiserTrajectory`:
  closed-form trajectory and ideal denoiser along the EDM probability flow ODE.
* `Papers.arxiv_2311_10892.vpGaussianTrajectory` and `vpGaussianDenoiserTrajectory`:
  closed-form trajectory and ideal denoiser along the VP-SDE probability flow ODE.
* `Papers.arxiv_2311_10892.gmmDensity`, `gmmWeight`, `gmmScore`, and `pointCloudScore`:
  Gaussian mixture and softmax-weighted point-cloud score functions.
* `Papers.arxiv_2311_10892.empiricalMean`, `empiricalCov`, and `empiricalThirdMoment`:
  empirical first, second central, and third central moments of a finite point cloud.
* `Papers.arxiv_2311_10892.edmNoiseSchedule`, `heunStep`, and `hybridSampler`: EDM noise
  schedule, second-order Heun step, and hybrid teleportation sampler.

## Source correspondence

* Compiled source: `neurips_2023.tex` (`arXiv:2311.10892v1`).
* Sections 2–3, Detailed Methods (Section 6), and Detailed Derivations (Section 7).
-/

public section

namespace Papers.arxiv_2311_10892

open scoped Matrix

section MatrixDecomp

/-- A matrix `U : Matrix ι κ ℝ` is semi-orthogonal when `Uᵀ * U = 1`. -/
def IsSemiOrthogonal {ι κ : Type*} [Fintype ι] [DecidableEq κ] (U : Matrix ι κ ℝ) : Prop :=
  Uᵀ * U = 1

lemma isSemiOrthogonal_def {ι κ : Type*} [Fintype ι] [DecidableEq κ] (U : Matrix ι κ ℝ) :
    IsSemiOrthogonal U = (Uᵀ * U = 1) := by
  unfold IsSemiOrthogonal; rfl

@[simp]
lemma isSemiOrthogonal_iff {ι κ : Type*} [Fintype ι] [DecidableEq κ] {U : Matrix ι κ ℝ} :
    IsSemiOrthogonal U ↔ Uᵀ * U = 1 := by
  unfold IsSemiOrthogonal; exact Iff.rfl

/-- Compact eigendecomposition `S = U * diagonal lam * Uᵀ` with semi-orthogonal `U`. -/
def IsCompactEigendecomp {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (lam : κ → ℝ) : Prop :=
  IsSemiOrthogonal U ∧ S = U * Matrix.diagonal lam * Uᵀ

lemma isCompactEigendecomp_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (lam : κ → ℝ) :
    IsCompactEigendecomp S U lam = (IsSemiOrthogonal U ∧ S = U * Matrix.diagonal lam * Uᵀ) := by
  unfold IsCompactEigendecomp; rfl

@[simp]
lemma isCompactEigendecomp_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ} :
    IsCompactEigendecomp S U lam ↔ IsSemiOrthogonal U ∧ S = U * Matrix.diagonal lam * Uᵀ := by
  unfold IsCompactEigendecomp; exact Iff.rfl

/-- Orthogonal projection `(I - U * Uᵀ) (x - μ)` onto the off-manifold subspace `U⊥`. -/
noncomputable def offManifoldProj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (U : Matrix ι κ ℝ) (μ x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ((1 : Matrix ι ι ℝ) - U * Uᵀ).toEuclideanLin (x - μ)

lemma offManifoldProj_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (U : Matrix ι κ ℝ) (μ x : EuclideanSpace ℝ ι) :
    offManifoldProj U μ x = ((1 : Matrix ι ι ℝ) - U * Uᵀ).toEuclideanLin (x - μ) := by
  unfold offManifoldProj; rfl

/-- Projection coefficient `u_kᵀ (x - μ)` along the `k`-th column of `U`. -/
def eigenModeCoeff {ι κ : Type*} [Fintype ι]
    (U : Matrix ι κ ℝ) (μ x : EuclideanSpace ℝ ι) (k : κ) : ℝ :=
  (Uᵀ.mulVec (x - μ).ofLp) k

lemma eigenModeCoeff_def {ι κ : Type*} [Fintype ι]
    (U : Matrix ι κ ℝ) (μ x : EuclideanSpace ℝ ι) :
    eigenModeCoeff U μ x = fun k ↦ (Uᵀ.mulVec (x - μ).ofLp) k := by
  unfold eigenModeCoeff; rfl

@[simp]
lemma eigenModeCoeff_apply {ι κ : Type*} [Fintype ι]
    (U : Matrix ι κ ℝ) (μ x : EuclideanSpace ℝ ι) (k : κ) :
    eigenModeCoeff U μ x k = (Uᵀ.mulVec (x - μ).ofLp) k := by
  unfold eigenModeCoeff; rfl

/-- The `k`-th column of `U` embedded in `EuclideanSpace ℝ ι`. -/
def eigenColumn {ι κ : Type*} (U : Matrix ι κ ℝ) (k : κ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ U i k)

lemma eigenColumn_def {ι κ : Type*} (U : Matrix ι κ ℝ) (k : κ) :
    eigenColumn U k = WithLp.toLp 2 (fun i ↦ U i k) := by
  unfold eigenColumn; rfl

@[simp]
lemma eigenColumn_apply {ι κ : Type*} (U : Matrix ι κ ℝ) (k : κ) (i : ι) :
    eigenColumn U k i = U i k := by
  unfold eigenColumn; rfl

end MatrixDecomp

section GaussianScoreDefs

/-- Exact Gaussian score `(σ ^ 2 • I + S)⁻¹ (μ - x)` at noise scale `σ`. -/
noncomputable def gaussianScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ((σ ^ 2) • (1 : Matrix ι ι ℝ) + S)⁻¹.toEuclideanLin (μ - x)

lemma gaussianScore_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (σ : ℝ) :
    gaussianScore μ S σ = fun x ↦ ((σ ^ 2) • (1 : Matrix ι ι ℝ) + S)⁻¹.toEuclideanLin (μ - x) := by
  unfold gaussianScore; rfl

@[simp]
lemma gaussianScore_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    gaussianScore μ S σ x = ((σ ^ 2) • (1 : Matrix ι ι ℝ) + S)⁻¹.toEuclideanLin (μ - x) := by
  unfold gaussianScore; rfl

/-- Isotropic score approximation `(μ - x) / σ ^ 2` depending only on the mean `μ`. -/
noncomputable def isotropicScore {ι : Type*}
    (μ : EuclideanSpace ℝ ι) (σ : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (1 / σ ^ 2) • (μ - x)

lemma isotropicScore_def {ι : Type*}
    (μ : EuclideanSpace ℝ ι) (σ : ℝ) :
    isotropicScore μ σ = fun x ↦ (1 / σ ^ 2) • (μ - x) := by
  unfold isotropicScore; rfl

@[simp]
lemma isotropicScore_apply {ι : Type*}
    (μ : EuclideanSpace ℝ ι) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    isotropicScore μ σ x = (1 / σ ^ 2) • (μ - x) := by
  unfold isotropicScore; rfl

/-- Spectral shrinkage factor `λ_k / (λ_k + σ ^ 2)` in the Woodbury Gaussian score. -/
noncomputable def woodburyEigenFilter {κ : Type*} (lam : κ → ℝ) (σ : ℝ) (k : κ) : ℝ :=
  lam k / (lam k + σ ^ 2)

lemma woodburyEigenFilter_def {κ : Type*} (lam : κ → ℝ) (σ : ℝ) :
    woodburyEigenFilter lam σ = fun k ↦ lam k / (lam k + σ ^ 2) := by
  unfold woodburyEigenFilter; rfl

@[simp]
lemma woodburyEigenFilter_apply {κ : Type*} (lam : κ → ℝ) (σ : ℝ) (k : κ) :
    woodburyEigenFilter lam σ k = lam k / (lam k + σ ^ 2) := by
  unfold woodburyEigenFilter; rfl

/-- Woodbury-factored Gaussian score `(1 / σ ^ 2) (I - U \tilde{Λ}_σ Uᵀ) (μ - x)`. -/
noncomputable def woodburyGaussianScore {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ)
    (lam : κ → ℝ) (σ : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ((1 / σ ^ 2) • ((1 : Matrix ι ι ℝ) -
    U * Matrix.diagonal (woodburyEigenFilter lam σ) * Uᵀ)).toEuclideanLin (μ - x)

lemma woodburyGaussianScore_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ)
    (lam : κ → ℝ) (σ : ℝ) :
    woodburyGaussianScore μ U lam σ = fun x ↦
      ((1 / σ ^ 2) • ((1 : Matrix ι ι ℝ) -
        U * Matrix.diagonal (woodburyEigenFilter lam σ) * Uᵀ)).toEuclideanLin (μ - x) := by
  unfold woodburyGaussianScore; rfl

@[simp]
lemma woodburyGaussianScore_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ)
    (lam : κ → ℝ) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    woodburyGaussianScore μ U lam σ x =
      ((1 / σ ^ 2) • ((1 : Matrix ι ι ℝ) -
        U * Matrix.diagonal (woodburyEigenFilter lam σ) * Uᵀ)).toEuclideanLin (μ - x) := by
  unfold woodburyGaussianScore; rfl

/-- Ideal EDM denoiser `D(x, σ) = x + σ ^ 2 • s(x, σ)`. -/
noncomputable def idealDenoiser {ι : Type*}
    (s : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (σ : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  x + (σ ^ 2) • s x σ

lemma idealDenoiser_def {ι : Type*}
    (s : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι) (σ : ℝ) :
    idealDenoiser s σ = fun x ↦ x + (σ ^ 2) • s x σ := by
  unfold idealDenoiser; rfl

@[simp]
lemma idealDenoiser_apply {ι : Type*}
    (s : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    idealDenoiser s σ x = x + (σ ^ 2) • s x σ := by
  unfold idealDenoiser; rfl

end GaussianScoreDefs

section EDMTrajectoryDefs

/-- Eigenmode contraction factor `ψ(σ_t, σ_T, λ) = √((σ_t^2 + λ) / (σ_T^2 + λ))`. -/
noncomputable def edmPsi (σt σT lam : ℝ) : ℝ :=
  Real.sqrt ((σt ^ 2 + lam) / (σT ^ 2 + lam))

lemma edmPsi_def (σt σT lam : ℝ) :
    edmPsi σt σT lam = Real.sqrt ((σt ^ 2 + lam) / (σT ^ 2 + lam)) := by
  unfold edmPsi; rfl

/-- Denoiser eigenmode factor `ξ(σ_t, σ_T, λ) = λ / √((λ + σ_t^2)(λ + σ_T^2))`. -/
noncomputable def edmXi (σt σT lam : ℝ) : ℝ :=
  lam / Real.sqrt ((lam + σt ^ 2) * (lam + σT ^ 2))

lemma edmXi_def (σt σT lam : ℝ) :
    edmXi σt σT lam = lam / Real.sqrt ((lam + σt ^ 2) * (lam + σT ^ 2)) := by
  unfold edmXi; rfl

/-- Closed-form EDM trajectory `x_t` starting from `x_T` at time `T`. -/
noncomputable def edmGaussianTrajectory {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (μ : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ)
    (lam : κ → ℝ) (σ : ℝ → ℝ) (T : ℝ) (xT : EuclideanSpace ℝ ι) (t : ℝ) :
    EuclideanSpace ℝ ι :=
  μ + (σ t / σ T) • offManifoldProj U μ xT +
    ∑ k : κ, (edmPsi (σ t) (σ T) (lam k) * eigenModeCoeff U μ xT k) • eigenColumn U k

lemma edmGaussianTrajectory_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (μ : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ)
    (lam : κ → ℝ) (σ : ℝ → ℝ) (T : ℝ) (xT : EuclideanSpace ℝ ι) :
    edmGaussianTrajectory μ U lam σ T xT = fun t ↦
      μ + (σ t / σ T) • offManifoldProj U μ xT +
        ∑ k : κ, (edmPsi (σ t) (σ T) (lam k) * eigenModeCoeff U μ xT k) • eigenColumn U k := by
  unfold edmGaussianTrajectory; rfl

@[simp]
lemma edmGaussianTrajectory_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (μ : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ)
    (lam : κ → ℝ) (σ : ℝ → ℝ) (T : ℝ) (xT : EuclideanSpace ℝ ι) (t : ℝ) :
    edmGaussianTrajectory μ U lam σ T xT t =
      μ + (σ t / σ T) • offManifoldProj U μ xT +
        ∑ k : κ, (edmPsi (σ t) (σ T) (lam k) * eigenModeCoeff U μ xT k) • eigenColumn U k := by
  unfold edmGaussianTrajectory; rfl

/-- Closed-form EDM ideal denoiser trajectory `D(x_t, σ_t)` starting from `x_T` at time `T`. -/
noncomputable def edmGaussianDenoiserTrajectory {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ)
    (lam : κ → ℝ) (σ : ℝ → ℝ) (T : ℝ) (xT : EuclideanSpace ℝ ι) (t : ℝ) :
    EuclideanSpace ℝ ι :=
  μ + ∑ k : κ, (edmXi (σ t) (σ T) (lam k) * eigenModeCoeff U μ xT k) • eigenColumn U k

lemma edmGaussianDenoiserTrajectory_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ)
    (lam : κ → ℝ) (σ : ℝ → ℝ) (T : ℝ) (xT : EuclideanSpace ℝ ι) :
    edmGaussianDenoiserTrajectory μ U lam σ T xT = fun t ↦
      μ + ∑ k : κ, (edmXi (σ t) (σ T) (lam k) * eigenModeCoeff U μ xT k) • eigenColumn U k := by
  unfold edmGaussianDenoiserTrajectory; rfl

@[simp]
lemma edmGaussianDenoiserTrajectory_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ)
    (lam : κ → ℝ) (σ : ℝ → ℝ) (T : ℝ) (xT : EuclideanSpace ℝ ι) (t : ℝ) :
    edmGaussianDenoiserTrajectory μ U lam σ T xT t =
      μ + ∑ k : κ, (edmXi (σ t) (σ T) (lam k) * eigenModeCoeff U μ xT k) • eigenColumn U k := by
  unfold edmGaussianDenoiserTrajectory; rfl

end EDMTrajectoryDefs

section VPTrajectoryDefs

/-- VP-SDE Gaussian score `(σ ^ 2 • I + α ^ 2 • S)⁻¹ (α • μ - x)`. -/
noncomputable def vpGaussianScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α σ : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ((σ ^ 2) • (1 : Matrix ι ι ℝ) + (α ^ 2) • S)⁻¹.toEuclideanLin (α • μ - x)

lemma vpGaussianScore_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α σ : ℝ) :
    vpGaussianScore μ S α σ = fun x ↦
      ((σ ^ 2) • (1 : Matrix ι ι ℝ) + (α ^ 2) • S)⁻¹.toEuclideanLin (α • μ - x) := by
  unfold vpGaussianScore; rfl

@[simp]
lemma vpGaussianScore_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α σ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    vpGaussianScore μ S α σ x =
      ((σ ^ 2) • (1 : Matrix ι ι ℝ) + (α ^ 2) • S)⁻¹.toEuclideanLin (α • μ - x) := by
  unfold vpGaussianScore; rfl

/-- VP-SDE spectral filter `α ^ 2 * λ_k / (α ^ 2 * λ_k + σ ^ 2)`. -/
noncomputable def vpWoodburyEigenFilter {κ : Type*} (lam : κ → ℝ) (α σ : ℝ) (k : κ) : ℝ :=
  (α ^ 2 * lam k) / (α ^ 2 * lam k + σ ^ 2)

lemma vpWoodburyEigenFilter_def {κ : Type*} (lam : κ → ℝ) (α σ : ℝ) :
    vpWoodburyEigenFilter lam α σ = fun k ↦ (α ^ 2 * lam k) / (α ^ 2 * lam k + σ ^ 2) := by
  unfold vpWoodburyEigenFilter; rfl

@[simp]
lemma vpWoodburyEigenFilter_apply {κ : Type*} (lam : κ → ℝ) (α σ : ℝ) (k : κ) :
    vpWoodburyEigenFilter lam α σ k = (α ^ 2 * lam k) / (α ^ 2 * lam k + σ ^ 2) := by
  unfold vpWoodburyEigenFilter; rfl

/-- VP-SDE eigenmode factor `ψ_VP = √((σ_t^2 + λ α_t^2) / (σ_T^2 + λ α_T^2))`. -/
noncomputable def vpPsi (αt σt αT σT lam : ℝ) : ℝ :=
  Real.sqrt ((σt ^ 2 + lam * αt ^ 2) / (σT ^ 2 + lam * αT ^ 2))

lemma vpPsi_def (αt σt αT σT lam : ℝ) :
    vpPsi αt σt αT σT lam = Real.sqrt ((σt ^ 2 + lam * αt ^ 2) / (σT ^ 2 + lam * αT ^ 2)) := by
  unfold vpPsi; rfl

/-- Closed-form VP-SDE probability flow ODE trajectory starting from `x_T` at time `T`. -/
noncomputable def vpGaussianTrajectory {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (μ : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ)
    (lam : κ → ℝ) (α σ : ℝ → ℝ) (T : ℝ) (xT : EuclideanSpace ℝ ι) (t : ℝ) :
    EuclideanSpace ℝ ι :=
  α t • μ + (σ t / σ T) • offManifoldProj U (α T • μ) xT +
    ∑ k : κ, (vpPsi (α t) (σ t) (α T) (σ T) (lam k) *
      eigenModeCoeff U (α T • μ) xT k) • eigenColumn U k

lemma vpGaussianTrajectory_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (μ : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ)
    (lam : κ → ℝ) (α σ : ℝ → ℝ) (T : ℝ) (xT : EuclideanSpace ℝ ι) :
    vpGaussianTrajectory μ U lam α σ T xT = fun t ↦
      α t • μ + (σ t / σ T) • offManifoldProj U (α T • μ) xT +
        ∑ k : κ, (vpPsi (α t) (σ t) (α T) (σ T) (lam k) *
          eigenModeCoeff U (α T • μ) xT k) • eigenColumn U k := by
  unfold vpGaussianTrajectory; rfl

@[simp]
lemma vpGaussianTrajectory_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (μ : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ)
    (lam : κ → ℝ) (α σ : ℝ → ℝ) (T : ℝ) (xT : EuclideanSpace ℝ ι) (t : ℝ) :
    vpGaussianTrajectory μ U lam α σ T xT t =
      α t • μ + (σ t / σ T) • offManifoldProj U (α T • μ) xT +
        ∑ k : κ, (vpPsi (α t) (σ t) (α T) (σ T) (lam k) *
          eigenModeCoeff U (α T • μ) xT k) • eigenColumn U k := by
  unfold vpGaussianTrajectory; rfl

/-- VP-SDE ideal denoiser `(x + σ ^ 2 • s) / α`. -/
noncomputable def vpIdealDenoiser {ι : Type*}
    (s : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (α σ : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (1 / α) • (x + (σ ^ 2) • s x σ)

lemma vpIdealDenoiser_def {ι : Type*}
    (s : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι) (α σ : ℝ) :
    vpIdealDenoiser s α σ = fun x ↦ (1 / α) • (x + (σ ^ 2) • s x σ) := by
  unfold vpIdealDenoiser; rfl

@[simp]
lemma vpIdealDenoiser_apply {ι : Type*}
    (s : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (α σ : ℝ) (x : EuclideanSpace ℝ ι) :
    vpIdealDenoiser s α σ x = (1 / α) • (x + (σ ^ 2) • s x σ) := by
  unfold vpIdealDenoiser; rfl

/-- Closed-form VP-SDE ideal denoiser trajectory starting from `x_T` at time `T`. -/
noncomputable def vpGaussianDenoiserTrajectory {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ)
    (lam : κ → ℝ) (α σ : ℝ → ℝ) (T : ℝ) (xT : EuclideanSpace ℝ ι) (t : ℝ) :
    EuclideanSpace ℝ ι :=
  μ + ∑ k : κ, ((α t * lam k /
      Real.sqrt ((α t ^ 2 * lam k + σ t ^ 2) * (α T ^ 2 * lam k + σ T ^ 2))) *
      eigenModeCoeff U (α T • μ) xT k) • eigenColumn U k

lemma vpGaussianDenoiserTrajectory_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ)
    (lam : κ → ℝ) (α σ : ℝ → ℝ) (T : ℝ) (xT : EuclideanSpace ℝ ι) :
    vpGaussianDenoiserTrajectory μ U lam α σ T xT = fun t ↦
      μ + ∑ k : κ, ((α t * lam k /
          Real.sqrt ((α t ^ 2 * lam k + σ t ^ 2) * (α T ^ 2 * lam k + σ T ^ 2))) *
          eigenModeCoeff U (α T • μ) xT k) • eigenColumn U k := by
  unfold vpGaussianDenoiserTrajectory; rfl

@[simp]
lemma vpGaussianDenoiserTrajectory_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ)
    (lam : κ → ℝ) (α σ : ℝ → ℝ) (T : ℝ) (xT : EuclideanSpace ℝ ι) (t : ℝ) :
    vpGaussianDenoiserTrajectory μ U lam α σ T xT t =
      μ + ∑ k : κ, ((α t * lam k /
          Real.sqrt ((α t ^ 2 * lam k + σ t ^ 2) * (α T ^ 2 * lam k + σ T ^ 2))) *
          eigenModeCoeff U (α T • μ) xT k) • eigenColumn U k := by
  unfold vpGaussianDenoiserTrajectory; rfl

end VPTrajectoryDefs

section MixtureAndEmpiricalDefs

/-- Gaussian mixture density `∑ i, π_i * N(x; μ_i, S_i)`. -/
noncomputable def gmmDensity {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (π : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : κ, π i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x

lemma gmmDensity_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (π : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    gmmDensity π μ S = fun x ↦
      ∑ i : κ, π i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x := by
  unfold gmmDensity; rfl

@[simp]
lemma gmmDensity_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (π : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    gmmDensity π μ S x =
      ∑ i : κ, π i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x := by
  unfold gmmDensity; rfl

/-- Posterior responsibility weight `w_i(x) = π_i N(x; μ_i, S_i) / q(x)` of a Gaussian mixture. -/
noncomputable def gmmWeight {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (π : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (i : κ) : ℝ :=
  (π i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x) / gmmDensity π μ S x

lemma gmmWeight_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (π : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    gmmWeight π μ S x = fun i ↦
      (π i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x) /
        gmmDensity π μ S x := by
  unfold gmmWeight; rfl

@[simp]
lemma gmmWeight_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (π : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (i : κ) :
    gmmWeight π μ S x i =
      (π i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x) /
        gmmDensity π μ S x := by
  unfold gmmWeight; rfl

/-- Score function `- ∑ i, w_i(x) S_i⁻¹ (x - μ_i)` of a general Gaussian mixture. -/
noncomputable def gmmScore {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (π : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∑ i : κ, (-gmmWeight π μ S x i) • ((S i)⁻¹.toEuclideanLin (x - μ i))

lemma gmmScore_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (π : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    gmmScore π μ S = fun x ↦
      ∑ i : κ, (-gmmWeight π μ S x i) • ((S i)⁻¹.toEuclideanLin (x - μ i)) := by
  unfold gmmScore; rfl

@[simp]
lemma gmmScore_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (π : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    gmmScore π μ S x =
      ∑ i : κ, (-gmmWeight π μ S x i) • ((S i)⁻¹.toEuclideanLin (x - μ i)) := by
  unfold gmmScore; rfl

/-- Softmax weight `softmax_i (-‖y_i - x‖^2 / (2 σ^2))` for a point cloud `{y_i}`. -/
noncomputable def pointCloudWeight {ι κ : Type*} [Fintype ι] [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) (σ : ℝ)
    (x : EuclideanSpace ℝ ι) (i : κ) : ℝ :=
  Finset.univ.softmax (fun j ↦ -(1 / (2 * σ ^ 2)) * ‖y j - x‖ ^ 2) i

lemma pointCloudWeight_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    pointCloudWeight y σ x =
      Finset.univ.softmax (fun j ↦ -(1 / (2 * σ ^ 2)) * ‖y j - x‖ ^ 2) := by
  unfold pointCloudWeight; rfl

@[simp]
lemma pointCloudWeight_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) (σ : ℝ)
    (x : EuclideanSpace ℝ ι) (i : κ) :
    pointCloudWeight y σ x i =
      Finset.univ.softmax (fun j ↦ -(1 / (2 * σ ^ 2)) * ‖y j - x‖ ^ 2) i := by
  unfold pointCloudWeight; rfl

/-- Exact point-cloud score `(1 / σ^2) (-x + ∑ i, w_i(x) y_i)` at noise scale `σ`. -/
noncomputable def pointCloudScore {ι κ : Type*} [Fintype ι] [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) (σ : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (1 / σ ^ 2) • (-x + ∑ i : κ, pointCloudWeight y σ x i • y i)

lemma pointCloudScore_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) (σ : ℝ) :
    pointCloudScore y σ = fun x ↦
      (1 / σ ^ 2) • (-x + ∑ i : κ, pointCloudWeight y σ x i • y i) := by
  unfold pointCloudScore; rfl

@[simp]
lemma pointCloudScore_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    pointCloudScore y σ x =
      (1 / σ ^ 2) • (-x + ∑ i : κ, pointCloudWeight y σ x i • y i) := by
  unfold pointCloudScore; rfl

/-- Empirical mean `(1 / N) ∑ i, y_i` of a finite point cloud. -/
noncomputable def empiricalMean {ι κ : Type*} [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (1 / (Fintype.card κ : ℝ)) • ∑ i : κ, y i

lemma empiricalMean_def {ι κ : Type*} [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) :
    empiricalMean y = (1 / (Fintype.card κ : ℝ)) • ∑ i : κ, y i := by
  unfold empiricalMean; rfl

/-- Empirical covariance `(1 / N) ∑ i, y_i y_iᵀ - μ μᵀ` of a finite point cloud. -/
noncomputable def empiricalCov {ι κ : Type*} [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (1 / (Fintype.card κ : ℝ)) • ∑ i : κ,
      Matrix.vecMulVec (y i).ofLp (y i).ofLp -
    Matrix.vecMulVec (empiricalMean y).ofLp (empiricalMean y).ofLp

lemma empiricalCov_def {ι κ : Type*} [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) :
    empiricalCov y =
      (1 / (Fintype.card κ : ℝ)) • ∑ i : κ,
          Matrix.vecMulVec (y i).ofLp (y i).ofLp -
        Matrix.vecMulVec (empiricalMean y).ofLp (empiricalMean y).ofLp := by
  unfold empiricalCov; rfl

/-- Third central moment vector `γ = (1 / N) ∑ i, ‖y_i - μ‖^2 (y_i - μ)`. -/
noncomputable def empiricalThirdMoment {ι κ : Type*} [Fintype ι] [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (1 / (Fintype.card κ : ℝ)) • ∑ i : κ, ‖y i - empiricalMean y‖ ^ 2 • (y i - empiricalMean y)

lemma empiricalThirdMoment_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) :
    empiricalThirdMoment y =
      (1 / (Fintype.card κ : ℝ)) •
        ∑ i : κ, ‖y i - empiricalMean y‖ ^ 2 • (y i - empiricalMean y) := by
  unfold empiricalThirdMoment; rfl

end MixtureAndEmpiricalDefs

section AlgorithmDefs

/-- EDM polynomial noise schedule
`σ_i = (σ_max^(1/ρ) + i/(n_step - 1) (σ_min^(1/ρ) - σ_max^(1/ρ)))^ρ`. -/
noncomputable def edmNoiseSchedule (σmin σmax ρ : ℝ) (nStep i : ℕ) : ℝ :=
  (σmax ^ (1 / ρ) + ((i : ℝ) / ((nStep : ℝ) - 1)) * (σmin ^ (1 / ρ) - σmax ^ (1 / ρ))) ^ ρ

lemma edmNoiseSchedule_def (σmin σmax ρ : ℝ) (nStep i : ℕ) :
    edmNoiseSchedule σmin σmax ρ nStep i =
      (σmax ^ (1 / ρ) +
        ((i : ℝ) / ((nStep : ℝ) - 1)) * (σmin ^ (1 / ρ) - σmax ^ (1 / ρ))) ^ ρ := by
  unfold edmNoiseSchedule; rfl

/-- Single second-order Heun predictor-corrector step from noise level `σ_cur` to `σ_next`
for the EDM probability flow ODE `dx/dσ = -σ s(x, σ)`. -/
noncomputable def heunStep {ι : Type*}
    (s : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (σCur σNext : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  let dCur := (-σCur) • s x σCur
  let xEuler := x + (σNext - σCur) • dCur
  if σNext = 0 then xEuler
  else
    let dNext := (-σNext) • s xEuler σNext
    x + ((σNext - σCur) / 2) • (dCur + dNext)

lemma heunStep_def {ι : Type*}
    (s : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (σCur σNext : ℝ) (x : EuclideanSpace ℝ ι) :
    heunStep s σCur σNext x =
      let dCur := (-σCur) • s x σCur
      let xEuler := x + (σNext - σCur) • dCur
      if σNext = 0 then xEuler
      else
        let dNext := (-σNext) • s xEuler σNext
        x + ((σNext - σCur) / 2) • (dCur + dNext) := by
  unfold heunStep; rfl

/-- Hybrid teleportation sampler (Algorithm 1): analytically jump from `σ_0` to `σ_skipIdx` via
the Gaussian trajectory and run Heun steps from `skipIdx` to `nStep - 1`. -/
noncomputable def hybridSampler {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (μ : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ) (lam : κ → ℝ)
    (s : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι) (σSched : ℕ → ℝ)
    (skipIdx nStep : ℕ) (xT : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  let xSkip := edmGaussianTrajectory μ U lam (fun t ↦ t) (σSched 0) xT (σSched skipIdx)
  (List.range (nStep - 1 - skipIdx)).foldl
    (fun acc j ↦ heunStep s (σSched (skipIdx + j)) (σSched (skipIdx + j + 1)) acc)
    xSkip

lemma hybridSampler_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (μ : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ) (lam : κ → ℝ)
    (s : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι) (σSched : ℕ → ℝ)
    (skipIdx nStep : ℕ) (xT : EuclideanSpace ℝ ι) :
    hybridSampler μ U lam s σSched skipIdx nStep xT =
      let xSkip := edmGaussianTrajectory μ U lam (fun t ↦ t) (σSched 0) xT (σSched skipIdx)
      (List.range (nStep - 1 - skipIdx)).foldl
        (fun acc j ↦ heunStep s (σSched (skipIdx + j)) (σSched (skipIdx + j + 1)) acc)
        xSkip := by
  unfold hybridSampler; rfl

end AlgorithmDefs

end Papers.arxiv_2311_10892

end
