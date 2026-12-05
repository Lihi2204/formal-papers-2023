module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Brodie A. J. Lawson, Kevin Burrage,
Kerrie Mengersen, and Rodrigo Weber dos Santos, "The Fisher Geometry and Geodesics of the
Multivariate Normals, without Differential Geometry", arXiv:2306.01278 (v1),
https://arxiv.org/abs/2306.01278v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2306_01278.AffineTransform
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Barycenter

import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.Matrix.GeometricMean

/-!
# Non-Geodesic Reference Paths in Multivariate Normal Space

This module formalizes the three closed-form non-geodesic interpolation paths on the multivariate
normal (MVN) parameter space `EuclideanSpace ℝ ι × Matrix ι ι ℝ`, together with their density,
Loewner-order, Kullback–Leibler variational, and quadratic-Wasserstein optimality properties under
standard Lean axioms:

1. **Annealing (exponential/geometric) path**: linear interpolation in canonical precision
   coordinates `(δ, Δ) = (S⁻¹ μ, S⁻¹)`, geometric log-density and power-density interpolation with
   explicit log-normalizer `mvnAnnealingLogNormalizer`, and exact reverse-KL Bregman decomposition
   and unique variational optimality.
2. **Moment-averaged paths and forward-KL optimality**: the `(1/4) t (1 - t)`-scaled moment path
   `mvnPaperMomentPath` and the exact `t (1 - t)` mixture-moment path `mvnForwardKLMomentPath`,
   positive definiteness and Loewner variance-injection bounds, exact forward-KL Bregman
   decomposition and unique minimization for `mvnForwardKLMomentPath`, and a concrete bivariate
   counterexample refuting forward-KL optimality for `mvnPaperMomentPath`.
3. **2-Wasserstein geodesic path**: optimal-transport matrix `mvnWassersteinTransportMatrix` and
   path `mvnWassersteinPath`, canonical identification with `TauCeti.geometricMean S₀⁻¹ʳ S₁` and
   `TauCeti.gaussianInterpolationCovariance`, quadratic Fréchet barycenter optimality in
   `WassersteinSpace 2 (EuclideanSpace ℝ ι)`, and univariate standard-deviation linearity.

## Main declarations

- `Papers.arxiv_2306_01278.mvnAnnealingCanonical`, `Papers.arxiv_2306_01278.mvnAnnealingPath`,
  `Papers.arxiv_2306_01278.mvnAnnealingLogNormalizer`,
  `Papers.arxiv_2306_01278.posDef_mvnAnnealingPath_snd`,
  `Papers.arxiv_2306_01278.mvnLogDensity_mvnAnnealingPath`,
  `Papers.arxiv_2306_01278.reverseKL_mvnAnnealingPath_eq_add`,
  `Papers.arxiv_2306_01278.reverseKL_mvnAnnealingPath_le`,
  `Papers.arxiv_2306_01278.reverseKL_eq_mvnAnnealingPath_iff`.
- `Papers.arxiv_2306_01278.mvnPaperMomentPath`,
  `Papers.arxiv_2306_01278.posDef_mvnPaperMomentPath_snd`,
  `Papers.arxiv_2306_01278.le_mvnPaperMomentPath_snd`,
  `Papers.arxiv_2306_01278.mvnForwardKLMomentPath`,
  `Papers.arxiv_2306_01278.forwardKL_mvnForwardKLMomentPath_eq_add`,
  `Papers.arxiv_2306_01278.forwardKL_mvnForwardKLMomentPath_le`,
  `Papers.arxiv_2306_01278.forwardKL_eq_mvnForwardKLMomentPath_iff`,
  `Papers.arxiv_2306_01278.exists_counterexample_paperMomentPath_forwardKL`.
- `Papers.arxiv_2306_01278.mvnWassersteinTransportMatrix`,
  `Papers.arxiv_2306_01278.mvnWassersteinPath`,
  `Papers.arxiv_2306_01278.mvnWassersteinTransportMatrix_eq_geometricMean`,
  `Papers.arxiv_2306_01278.mvnWassersteinPath_snd_eq_gaussianInterpolationCovariance`,
  `Papers.arxiv_2306_01278.isFrechetBarycenter_mvnWassersteinPath`,
  `Papers.arxiv_2306_01278.sqrt_mvnWassersteinPath_snd_unique`.

## Source correspondence

- `MVNgeodesics.tex` (Section 3.1, lines 348–414,
  `arXiv:2306.01278v1`): annealing path (lines 355–360, 385), moment-averaged path
  `\label{moment_path}` (lines 361–370, 385), and 2-Wasserstein path `\label{wasserstein_path}`
  (lines 371–382).

## Formalization Notes

- Section 3.1 (`MVNgeodesics.tex`, `\eqref{moment_path}`, line 366, and line 385,
  `arXiv:2306.01278v1`) prints the moment-averaged covariance path with coefficient
  `(1/4) t (1 - t)` on `(μ₁ - μ₀)(μ₁ - μ₀)ᵀ` while stating on line 385 (citing Grosse et al.,
  2013) that the moment-averaged path is forward-KL optimal. Because the `(1 - t, t)` mixture
  covariance carries coefficient `t (1 - t)` (equaling `1/4` at `t = 1/2` rather than `1/16`),
  unique forward-KL minimization holds for `mvnForwardKLMomentPath`, whereas `mvnPaperMomentPath`
  is strictly suboptimal at `t = 1/2` whenever `μ₀ ≠ μ₁`
  (`exists_counterexample_paperMomentPath_forwardKL`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01278

open MeasureTheory ProbabilityTheory InformationTheory Ring
open scoped Matrix MatrixOrder RealInnerProductSpace

/-! ### Private matrix positivity, quadratic-form, and Gaussian identifiability helpers -/

private lemma posDef_convex_comb {ι : Type*} {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ((1 - t) • A + t • B).PosDef := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simpa using hA
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simpa using hB
    · exact (hA.smul (sub_pos.mpr ht1)).add (hB.smul ht0)

section PrivateGaussianHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isUnit_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) : IsUnit S :=
  (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hS.det_pos.ne')

private lemma det_cfcSqrt_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) : 0 < (CFC.sqrt S).det := by
  have hpsd : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  refine (hpsd.posDef_iff_det_ne_zero.mpr fun hdet ↦ ?_).det_pos
  have hsq := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg)
  rw [Matrix.det_mul, hdet, zero_mul] at hsq
  exact hS.det_pos.ne' hsq.symm

private lemma inner_sub_toEuclideanLin_self {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x μ : EuclideanSpace ℝ ι) :
    ⟪x - μ, A.toEuclideanLin (x - μ)⟫ =
      ⟪x, A.toEuclideanLin x⟫ - 2 * ⟪x, A.toEuclideanLin μ⟫ + ⟪μ, A.toEuclideanLin μ⟫ := by
  have hcross : ⟪μ, A.toEuclideanLin x⟫ = ⟪x, A.toEuclideanLin μ⟫ :=
    (real_inner_comm _ _).trans ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) x μ)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hcross]
  ring

private lemma multivariateGaussian_eq_iff {μ₁ μ₂ : EuclideanSpace ℝ ι}
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    multivariateGaussian μ₁ S₁ = multivariateGaussian μ₂ S₂ ↔ (μ₁, S₁) = (μ₂, S₂) := by
  refine ⟨fun h ↦ Prod.ext ?_ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  · simpa only [integral_id_multivariateGaussian] using
      congrArg (fun P : Measure (EuclideanSpace ℝ ι) ↦ ∫ x, x ∂P) h
  · simpa only [TauCeti.Probability.covMatrix_multivariateGaussian _ hS₁,
      TauCeti.Probability.covMatrix_multivariateGaussian _ hS₂] using
      congrArg TauCeti.covMatrix h

private lemma toReal_klDiv_multivariateGaussian_eq_zero_iff {μ₁ μ₂ : EuclideanSpace ℝ ι}
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)).toReal = 0 ↔
      (μ₁, S₁) = (μ₂, S₂) := by
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left (klDiv_multivariateGaussian_ne_top hS₁ hS₂),
    klDiv_eq_zero_iff, multivariateGaussian_eq_iff hS₁.posSemidef hS₂.posSemidef]

end PrivateGaussianHelpers

/-! ### 1. Annealing (exponential/geometric) path and reverse-KL optimality -/

section AnnealingPath

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Linear interpolation in canonical precision coordinates `(δ, Δ) = (S⁻¹ μ, S⁻¹)` between two
multivariate normal parameter pairs `θ₀` and `θ₁`. -/
def mvnAnnealingCanonical (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  ((1 - t) • (mvnCanonicalCoord θ₀).1 + t • (mvnCanonicalCoord θ₁).1,
    (1 - t) • (mvnCanonicalCoord θ₀).2 + t • (mvnCanonicalCoord θ₁).2)

/-- Defining formula for `mvnAnnealingCanonical`. -/
theorem mvnAnnealingCanonical_def (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    mvnAnnealingCanonical θ₀ θ₁ t =
      ((1 - t) • (mvnCanonicalCoord θ₀).1 + t • (mvnCanonicalCoord θ₁).1,
        (1 - t) • (mvnCanonicalCoord θ₀).2 + t • (mvnCanonicalCoord θ₁).2) := by rfl

@[simp, grind =] theorem mvnAnnealingCanonical_fst (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    (t : ℝ) : (mvnAnnealingCanonical θ₀ θ₁ t).1 =
      (1 - t) • (mvnCanonicalCoord θ₀).1 + t • (mvnCanonicalCoord θ₁).1 := by rfl

@[simp, grind =] theorem mvnAnnealingCanonical_snd (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    (t : ℝ) : (mvnAnnealingCanonical θ₀ θ₁ t).2 =
      (1 - t) • (mvnCanonicalCoord θ₀).2 + t • (mvnCanonicalCoord θ₁).2 := by rfl

@[simp, grind =] theorem mvnAnnealingCanonical_zero (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnAnnealingCanonical θ₀ θ₁ 0 = mvnCanonicalCoord θ₀ := by ext <;> simp [mvnAnnealingCanonical]

@[simp, grind =] theorem mvnAnnealingCanonical_one (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnAnnealingCanonical θ₀ θ₁ 1 = mvnCanonicalCoord θ₁ := by ext <;> simp [mvnAnnealingCanonical]

/-- The annealing (exponential/geometric) path in mean-covariance coordinates `(μ(t), S(t))`,
obtained by mapping linear canonical-coordinate interpolation back via `mvnFromCanonicalCoord`. -/
def mvnAnnealingPath (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  mvnFromCanonicalCoord (mvnAnnealingCanonical θ₀ θ₁ t)

/-- Defining formula for `mvnAnnealingPath`. -/
theorem mvnAnnealingPath_def (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    mvnAnnealingPath θ₀ θ₁ t = mvnFromCanonicalCoord (mvnAnnealingCanonical θ₀ θ₁ t) := by rfl

@[simp, grind =] theorem mvnAnnealingPath_fst (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    (mvnAnnealingPath θ₀ θ₁ t).1 = ((1 - t) • θ₀.2⁻¹ + t • θ₁.2⁻¹)⁻¹.toEuclideanLin
      ((1 - t) • θ₀.2⁻¹.toEuclideanLin θ₀.1 + t • θ₁.2⁻¹.toEuclideanLin θ₁.1) := by
  simp [mvnAnnealingPath_def]

@[simp, grind =] theorem mvnAnnealingPath_snd (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    (mvnAnnealingPath θ₀ θ₁ t).2 = ((1 - t) • θ₀.2⁻¹ + t • θ₁.2⁻¹)⁻¹ := by
  simp [mvnAnnealingPath_def]

/-- Starting endpoint `mvnAnnealingPath θ₀ θ₁ 0 = θ₀` when `θ₀.2` is invertible. -/
@[simp] theorem mvnAnnealingPath_zero {θ₀ : EuclideanSpace ℝ ι × Matrix ι ι ℝ} (hS₀ : IsUnit θ₀.2)
    (θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) : mvnAnnealingPath θ₀ θ₁ 0 = θ₀ := by
  rw [mvnAnnealingPath_def, mvnAnnealingCanonical_zero, mvnFromCanonicalCoord_mvnCanonicalCoord hS₀]

/-- Target endpoint `mvnAnnealingPath θ₀ θ₁ 1 = θ₁` when `θ₁.2` is invertible. -/
@[simp] theorem mvnAnnealingPath_one (θ₀ : EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    {θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ} (hS₁ : IsUnit θ₁.2) :
    mvnAnnealingPath θ₀ θ₁ 1 = θ₁ := by
  rw [mvnAnnealingPath_def, mvnAnnealingCanonical_one, mvnFromCanonicalCoord_mvnCanonicalCoord hS₁]

/-- Starting endpoint `mvnAnnealingPath θ₀ θ₁ 0 = θ₀` under positive definiteness of `θ₀.2`. -/
theorem mvnAnnealingPath_zero_of_posDef {θ₀ : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hS₀ : θ₀.2.PosDef) (θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnAnnealingPath θ₀ θ₁ 0 = θ₀ :=
  mvnAnnealingPath_zero (isUnit_of_posDef hS₀) θ₁

/-- Target endpoint `mvnAnnealingPath θ₀ θ₁ 1 = θ₁` under positive definiteness of `θ₁.2`. -/
theorem mvnAnnealingPath_one_of_posDef (θ₀ : EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    {θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ} (hS₁ : θ₁.2.PosDef) :
    mvnAnnealingPath θ₀ θ₁ 1 = θ₁ :=
  mvnAnnealingPath_one θ₀ (isUnit_of_posDef hS₁)

/-- Positive definiteness of the interpolated precision matrix `(mvnAnnealingCanonical θ₀ θ₁ t).2`
for `t ∈ [0, 1]`. -/
theorem posDef_mvnAnnealingCanonical_snd {θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hS₀ : θ₀.2.PosDef) (hS₁ : θ₁.2.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (mvnAnnealingCanonical θ₀ θ₁ t).2.PosDef := by
  rw [mvnAnnealingCanonical_snd, mvnCanonicalCoord_snd, mvnCanonicalCoord_snd]
  exact posDef_convex_comb hS₀.inv hS₁.inv ht

/-- Positive definiteness of the annealing covariance matrix `(mvnAnnealingPath θ₀ θ₁ t).2` for
`t ∈ [0, 1]`. -/
theorem posDef_mvnAnnealingPath_snd {θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hS₀ : θ₀.2.PosDef) (hS₁ : θ₁.2.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (mvnAnnealingPath θ₀ θ₁ t).2.PosDef := by
  rw [mvnAnnealingPath_def, mvnFromCanonicalCoord_snd]
  exact (posDef_mvnAnnealingCanonical_snd hS₀ hS₁ ht).inv

/-- Canonical precision coordinates along `mvnAnnealingPath` recover `mvnAnnealingCanonical`
for `t ∈ [0, 1]`. -/
theorem mvnCanonicalCoord_mvnAnnealingPath {θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hS₀ : θ₀.2.PosDef) (hS₁ : θ₁.2.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    mvnCanonicalCoord (mvnAnnealingPath θ₀ θ₁ t) = mvnAnnealingCanonical θ₀ θ₁ t :=
  mvnCanonicalCoord_mvnFromCanonicalCoord
    (isUnit_of_posDef (posDef_mvnAnnealingCanonical_snd hS₀ hS₁ ht))

/-- Explicit `x`-independent normalizing constant for geometric log-density interpolation along
`mvnAnnealingPath`. -/
def mvnAnnealingLogNormalizer (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) : ℝ :=
  let θt := mvnAnnealingPath θ₀ θ₁ t
  (1 / 2 : ℝ) * (Real.log θt.2.det - (1 - t) * Real.log θ₀.2.det - t * Real.log θ₁.2.det +
    ⟪θt.1, θt.2⁻¹.toEuclideanLin θt.1⟫ - (1 - t) * ⟪θ₀.1, θ₀.2⁻¹.toEuclideanLin θ₀.1⟫ -
    t * ⟪θ₁.1, θ₁.2⁻¹.toEuclideanLin θ₁.1⟫)

/-- Defining formula for `mvnAnnealingLogNormalizer`. -/
theorem mvnAnnealingLogNormalizer_def (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    mvnAnnealingLogNormalizer θ₀ θ₁ t = (1 / 2 : ℝ) *
      (Real.log (mvnAnnealingPath θ₀ θ₁ t).2.det - (1 - t) * Real.log θ₀.2.det -
        t * Real.log θ₁.2.det + ⟪(mvnAnnealingPath θ₀ θ₁ t).1,
          (mvnAnnealingPath θ₀ θ₁ t).2⁻¹.toEuclideanLin (mvnAnnealingPath θ₀ θ₁ t).1⟫ -
        (1 - t) * ⟪θ₀.1, θ₀.2⁻¹.toEuclideanLin θ₀.1⟫ -
        t * ⟪θ₁.1, θ₁.2⁻¹.toEuclideanLin θ₁.1⟫) := by rfl

private lemma annealing_quad_combo (μ₀ μ₁ : EuclideanSpace ℝ ι) {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ ι) :
    let θt := mvnAnnealingPath (μ₀, S₀) (μ₁, S₁) t
    (1 - t) * ⟪x - μ₀, S₀⁻¹.toEuclideanLin (x - μ₀)⟫ +
        t * ⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫ =
      ⟪x - θt.1, θt.2⁻¹.toEuclideanLin (x - θt.1)⟫ +
        ((1 - t) * ⟪μ₀, S₀⁻¹.toEuclideanLin μ₀⟫ + t * ⟪μ₁, S₁⁻¹.toEuclideanLin μ₁⟫ -
          ⟪θt.1, θt.2⁻¹.toEuclideanLin θt.1⟫) := by
  intro θt
  have hS_t : θt.2.PosDef := posDef_mvnAnnealingPath_snd hS₀ hS₁ ht
  have hcan := mvnCanonicalCoord_mvnAnnealingPath (θ₀ := (μ₀, S₀)) (θ₁ := (μ₁, S₁)) hS₀ hS₁ ht
  have hΔ : θt.2⁻¹ = (1 - t) • S₀⁻¹ + t • S₁⁻¹ := by
    simpa only [mvnCanonicalCoord_snd, mvnAnnealingCanonical_snd] using congrArg Prod.snd hcan
  have hδ : θt.2⁻¹.toEuclideanLin θt.1 =
      (1 - t) • S₀⁻¹.toEuclideanLin μ₀ + t • S₁⁻¹.toEuclideanLin μ₁ := by
    simpa only [mvnCanonicalCoord_fst, mvnAnnealingCanonical_fst] using congrArg Prod.fst hcan
  rw [inner_sub_toEuclideanLin_self hS₀.inv.isHermitian x μ₀,
    inner_sub_toEuclideanLin_self hS₁.inv.isHermitian x μ₁,
    inner_sub_toEuclideanLin_self hS_t.inv.isHermitian x θt.1]
  have hqx : ⟪x, θt.2⁻¹.toEuclideanLin x⟫ =
      (1 - t) * ⟪x, S₀⁻¹.toEuclideanLin x⟫ + t * ⟪x, S₁⁻¹.toEuclideanLin x⟫ := by
    rw [hΔ, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, inner_add_right, inner_smul_right, inner_smul_right]
  have hlx : ⟪x, θt.2⁻¹.toEuclideanLin θt.1⟫ =
      (1 - t) * ⟪x, S₀⁻¹.toEuclideanLin μ₀⟫ + t * ⟪x, S₁⁻¹.toEuclideanLin μ₁⟫ := by
    rw [hδ, inner_add_right, inner_smul_right, inner_smul_right]
  rw [hqx, hlx]; ring

/-- **Log-density geometric interpolation along the annealing path**: for `S₀, S₁` positive definite
and `t ∈ [0, 1]`, `(1 - t) log p₀(x) + t log p₁(x)` equals `log p_t(x)` plus the `x`-independent
constant `mvnAnnealingLogNormalizer (μ₀, S₀) (μ₁, S₁) t`. -/
theorem mvnLogDensity_mvnAnnealingPath (μ₀ μ₁ : EuclideanSpace ℝ ι) {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ ι) :
    (1 - t) * mvnLogDensity μ₀ S₀ x + t * mvnLogDensity μ₁ S₁ x =
      mvnLogDensity (mvnAnnealingPath (μ₀, S₀) (μ₁, S₁) t).1
        (mvnAnnealingPath (μ₀, S₀) (μ₁, S₁) t).2 x +
        mvnAnnealingLogNormalizer (μ₀, S₀) (μ₁, S₁) t := by
  have hS_t := posDef_mvnAnnealingPath_snd (θ₀ := (μ₀, S₀)) (θ₁ := (μ₁, S₁)) hS₀ hS₁ ht
  have hq := annealing_quad_combo μ₀ μ₁ hS₀ hS₁ ht x; dsimp only at hq
  rw [mvnLogDensity_eq hS₀ μ₀ x, mvnLogDensity_eq hS₁ μ₁ x,
    mvnLogDensity_eq hS_t (mvnAnnealingPath (μ₀, S₀) (μ₁, S₁) t).1 x, mvnAnnealingLogNormalizer_def]
  linarith [hq]

/-- Unnormalized power-density proportionality `p₀(x)^{1-t} p₁(x)^t = exp(c) p_t(x)` along the
annealing path. -/
theorem multivariateGaussianPDFReal_rpow_mul_rpow_eq_mvnAnnealingPath
    (μ₀ μ₁ : EuclideanSpace ℝ ι) {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ ι) :
    (TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀ x) ^ (1 - t) *
        (TauCeti.Probability.multivariateGaussianPDFReal μ₁ S₁ x) ^ t =
      Real.exp (mvnAnnealingLogNormalizer (μ₀, S₀) (μ₁, S₁) t) *
        TauCeti.Probability.multivariateGaussianPDFReal
          (mvnAnnealingPath (μ₀, S₀) (μ₁, S₁) t).1 (mvnAnnealingPath (μ₀, S₀) (μ₁, S₁) t).2 x := by
  have hS_t := posDef_mvnAnnealingPath_snd (θ₀ := (μ₀, S₀)) (θ₁ := (μ₁, S₁)) hS₀ hS₁ ht
  have hp₀ := TauCeti.Probability.multivariateGaussianPDFReal_pos hS₀.det_pos μ₀ x
  have hp₁ := TauCeti.Probability.multivariateGaussianPDFReal_pos hS₁.det_pos μ₁ x
  have hp_t := TauCeti.Probability.multivariateGaussianPDFReal_pos hS_t.det_pos
    (mvnAnnealingPath (μ₀, S₀) (μ₁, S₁) t).1 x
  have hlog := mvnLogDensity_mvnAnnealingPath μ₀ μ₁ hS₀ hS₁ ht x
  simp only [mvnLogDensity_def] at hlog
  rw [Real.rpow_def_of_pos hp₀, Real.rpow_def_of_pos hp₁, ← Real.exp_add,
    show Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀ x) * (1 - t) +
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ₁ S₁ x) * t =
      (1 - t) * Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀ x) +
        t * Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ₁ S₁ x) by ring,
    hlog, add_comm, Real.exp_add, Real.exp_log hp_t]

/-- **Reverse-KL Bregman/Pythagorean decomposition for the annealing path**: for any candidate
multivariate normal `(μ, S)` with `S.PosDef` and `t ∈ [0, 1]`, the `(1 - t, t)` reverse-KL
objective decomposes into `klDiv (N(μ, S)) (N(θ_t))` plus the minimum value at `θ_t`. -/
theorem reverseKL_mvnAnnealingPath_eq_add (μ₀ μ₁ μ : EuclideanSpace ℝ ι)
    {S₀ S₁ S : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (hS : S.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let θt := mvnAnnealingPath (μ₀, S₀) (μ₁, S₁) t
    (1 - t) * (klDiv (multivariateGaussian μ S) (multivariateGaussian μ₀ S₀)).toReal +
        t * (klDiv (multivariateGaussian μ S) (multivariateGaussian μ₁ S₁)).toReal =
      (klDiv (multivariateGaussian μ S) (multivariateGaussian θt.1 θt.2)).toReal +
        ((1 - t) * (klDiv (multivariateGaussian θt.1 θt.2) (multivariateGaussian μ₀ S₀)).toReal +
          t * (klDiv (multivariateGaussian θt.1 θt.2) (multivariateGaussian μ₁ S₁)).toReal) := by
  intro θt
  have hS_t : θt.2.PosDef := posDef_mvnAnnealingPath_snd hS₀ hS₁ ht
  have hcan := mvnCanonicalCoord_mvnAnnealingPath (θ₀ := (μ₀, S₀)) (θ₁ := (μ₁, S₁)) hS₀ hS₁ ht
  have hΔ : θt.2⁻¹ = (1 - t) • S₀⁻¹ + t • S₁⁻¹ := by
    simpa only [mvnCanonicalCoord_snd, mvnAnnealingCanonical_snd] using congrArg Prod.snd hcan
  have htr : ∀ A : Matrix ι ι ℝ,
      (θt.2⁻¹ * A).trace = (1 - t) * (S₀⁻¹ * A).trace + t * (S₁⁻¹ * A).trace := fun A ↦ by
    rw [hΔ, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have hquad_sym : ∀ (m₁ m₂ : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ),
      ⟪m₂ - m₁, B.toEuclideanLin (m₂ - m₁)⟫ = ⟪m₁ - m₂, B.toEuclideanLin (m₁ - m₂)⟫ :=
    fun m₁ m₂ B ↦ by
      rw [show m₂ - m₁ = -(m₁ - m₂) by abel, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hqμ := annealing_quad_combo μ₀ μ₁ hS₀ hS₁ ht μ
  have hqθ := annealing_quad_combo μ₀ μ₁ hS₀ hS₁ ht θt.1
  dsimp only at hqμ hqθ
  rw [sub_self, map_zero, inner_zero_right, zero_add] at hqθ
  have htr_t := htr θt.2
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS_t.det_pos.ne'), Matrix.trace_one] at htr_t
  rw [toReal_klDiv_multivariateGaussian μ μ₀ hS hS₀, toReal_klDiv_multivariateGaussian μ μ₁ hS hS₁,
    toReal_klDiv_multivariateGaussian μ θt.1 hS hS_t,
    toReal_klDiv_multivariateGaussian θt.1 μ₀ hS_t hS₀,
    toReal_klDiv_multivariateGaussian θt.1 μ₁ hS_t hS₁,
    Real.log_div hS₀.det_pos.ne' hS.det_pos.ne', Real.log_div hS₁.det_pos.ne' hS.det_pos.ne',
    Real.log_div hS_t.det_pos.ne' hS.det_pos.ne', Real.log_div hS₀.det_pos.ne' hS_t.det_pos.ne',
    Real.log_div hS₁.det_pos.ne' hS_t.det_pos.ne', hquad_sym μ μ₀ S₀⁻¹, hquad_sym μ μ₁ S₁⁻¹,
    hquad_sym μ θt.1 θt.2⁻¹, hquad_sym θt.1 μ₀ S₀⁻¹, hquad_sym θt.1 μ₁ S₁⁻¹, htr S]
  linarith [hqμ, hqθ, htr_t]

/-- **Reverse-KL minimization of the annealing path**: `mvnAnnealingPath (μ₀, S₀) (μ₁, S₁) t`
minimizes the `(1 - t, t)`-weighted reverse-KL divergence over all MVNs `(μ, S)` with `S.PosDef`. -/
theorem reverseKL_mvnAnnealingPath_le (μ₀ μ₁ μ : EuclideanSpace ℝ ι)
    {S₀ S₁ S : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (hS : S.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let θt := mvnAnnealingPath (μ₀, S₀) (μ₁, S₁) t
    (1 - t) * (klDiv (multivariateGaussian θt.1 θt.2) (multivariateGaussian μ₀ S₀)).toReal +
        t * (klDiv (multivariateGaussian θt.1 θt.2) (multivariateGaussian μ₁ S₁)).toReal ≤
      (1 - t) * (klDiv (multivariateGaussian μ S) (multivariateGaussian μ₀ S₀)).toReal +
        t * (klDiv (multivariateGaussian μ S) (multivariateGaussian μ₁ S₁)).toReal := by
  intro θt
  rw [reverseKL_mvnAnnealingPath_eq_add μ₀ μ₁ μ hS₀ hS₁ hS ht]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- **Unique reverse-KL optimality of the annealing path**: equality in
`reverseKL_mvnAnnealingPath_le` holds if and only if
`(μ, S) = mvnAnnealingPath (μ₀, S₀) (μ₁, S₁) t`. -/
theorem reverseKL_eq_mvnAnnealingPath_iff (μ₀ μ₁ μ : EuclideanSpace ℝ ι)
    {S₀ S₁ S : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (hS : S.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let θt := mvnAnnealingPath (μ₀, S₀) (μ₁, S₁) t
    (1 - t) * (klDiv (multivariateGaussian μ S) (multivariateGaussian μ₀ S₀)).toReal +
        t * (klDiv (multivariateGaussian μ S) (multivariateGaussian μ₁ S₁)).toReal =
      (1 - t) * (klDiv (multivariateGaussian θt.1 θt.2) (multivariateGaussian μ₀ S₀)).toReal +
        t * (klDiv (multivariateGaussian θt.1 θt.2) (multivariateGaussian μ₁ S₁)).toReal ↔
      (μ, S) = θt := by
  intro θt
  rw [reverseKL_mvnAnnealingPath_eq_add μ₀ μ₁ μ hS₀ hS₁ hS ht, add_eq_right,
    toReal_klDiv_multivariateGaussian_eq_zero_iff hS (posDef_mvnAnnealingPath_snd hS₀ hS₁ ht)]

end AnnealingPath

/-! ### 2. Moment-averaged paths, forward-KL optimality, and bivariate counterexample -/

section MomentPathsBasic

variable {ι : Type*}

/-- The `1/4`-scaled moment-averaged path
`((1 - t) μ₀ + t μ₁, (1 - t) Σ₀ + t Σ₁ + (1/4) t (1 - t) (μ₁ - μ₀)(μ₁ - μ₀)ᵀ)`. -/
def mvnPaperMomentPath (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  ((1 - t) • θ₀.1 + t • θ₁.1,
    (1 - t) • θ₀.2 + t • θ₁.2 + ((1 / 4 : ℝ) * t * (1 - t)) • mvnOuter (θ₁.1 - θ₀.1) (θ₁.1 - θ₀.1))

/-- Defining formula for `mvnPaperMomentPath`. -/
theorem mvnPaperMomentPath_def (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    mvnPaperMomentPath θ₀ θ₁ t = ((1 - t) • θ₀.1 + t • θ₁.1,
      (1 - t) • θ₀.2 + t • θ₁.2 +
        ((1 / 4 : ℝ) * t * (1 - t)) • mvnOuter (θ₁.1 - θ₀.1) (θ₁.1 - θ₀.1)) := by rfl

@[simp, grind =] theorem mvnPaperMomentPath_fst (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    (t : ℝ) : (mvnPaperMomentPath θ₀ θ₁ t).1 = (1 - t) • θ₀.1 + t • θ₁.1 := by rfl

@[simp, grind =] theorem mvnPaperMomentPath_snd (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    (t : ℝ) : (mvnPaperMomentPath θ₀ θ₁ t).2 = (1 - t) • θ₀.2 + t • θ₁.2 +
      ((1 / 4 : ℝ) * t * (1 - t)) • mvnOuter (θ₁.1 - θ₀.1) (θ₁.1 - θ₀.1) := by rfl

@[simp, grind =] theorem mvnPaperMomentPath_zero (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnPaperMomentPath θ₀ θ₁ 0 = θ₀ := by ext <;> simp [mvnPaperMomentPath]

@[simp, grind =] theorem mvnPaperMomentPath_one (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnPaperMomentPath θ₀ θ₁ 1 = θ₁ := by ext <;> simp [mvnPaperMomentPath]

/-- The exact mixture-moment path
`((1 - t) μ₀ + t μ₁, (1 - t) Σ₀ + t Σ₁ + t (1 - t) (μ₁ - μ₀)(μ₁ - μ₀)ᵀ)`, matching the mean and
covariance of the `(1 - t, t)` two-component Gaussian mixture. -/
def mvnForwardKLMomentPath (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  ((1 - t) • θ₀.1 + t • θ₁.1,
    (1 - t) • θ₀.2 + t • θ₁.2 + (t * (1 - t)) • mvnOuter (θ₁.1 - θ₀.1) (θ₁.1 - θ₀.1))

/-- Defining formula for `mvnForwardKLMomentPath`. -/
theorem mvnForwardKLMomentPath_def (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    mvnForwardKLMomentPath θ₀ θ₁ t = ((1 - t) • θ₀.1 + t • θ₁.1,
      (1 - t) • θ₀.2 + t • θ₁.2 + (t * (1 - t)) • mvnOuter (θ₁.1 - θ₀.1) (θ₁.1 - θ₀.1)) := by rfl

@[simp, grind =] theorem mvnForwardKLMomentPath_fst (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    (t : ℝ) : (mvnForwardKLMomentPath θ₀ θ₁ t).1 = (1 - t) • θ₀.1 + t • θ₁.1 := by rfl

@[simp, grind =] theorem mvnForwardKLMomentPath_snd (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    (t : ℝ) : (mvnForwardKLMomentPath θ₀ θ₁ t).2 =
      (1 - t) • θ₀.2 + t • θ₁.2 + (t * (1 - t)) • mvnOuter (θ₁.1 - θ₀.1) (θ₁.1 - θ₀.1) := by rfl

@[simp, grind =] theorem mvnForwardKLMomentPath_zero (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnForwardKLMomentPath θ₀ θ₁ 0 = θ₀ := by ext <;> simp [mvnForwardKLMomentPath]

@[simp, grind =] theorem mvnForwardKLMomentPath_one (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnForwardKLMomentPath θ₀ θ₁ 1 = θ₁ := by ext <;> simp [mvnForwardKLMomentPath]

private lemma second_moment_mvnForwardKLMomentPath (μ₀ μ₁ μ : EuclideanSpace ℝ ι)
    (S₀ S₁ : Matrix ι ι ℝ) (t : ℝ) :
    let θt := mvnForwardKLMomentPath (μ₀, S₀) (μ₁, S₁) t
    (1 - t) • (S₀ + mvnOuter (μ - μ₀) (μ - μ₀)) + t • (S₁ + mvnOuter (μ - μ₁) (μ - μ₁)) =
      θt.2 + mvnOuter (μ - θt.1) (μ - θt.1) := by
  intro θt; ext i j
  simp only [θt, mvnForwardKLMomentPath_fst, mvnForwardKLMomentPath_snd, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, mvnOuter_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
  ring

end MomentPathsBasic

section MomentPathsOrder

variable {ι : Type*} [Finite ι]

/-- Positive definiteness of `(mvnPaperMomentPath θ₀ θ₁ t).2` for `t ∈ [0, 1]`. -/
theorem posDef_mvnPaperMomentPath_snd {θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hS₀ : θ₀.2.PosDef) (hS₁ : θ₁.2.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (mvnPaperMomentPath θ₀ θ₁ t).2.PosDef :=
  (posDef_convex_comb hS₀ hS₁ ht).add_posSemidef <|
    (posSemidef_mvnOuter_self (θ₁.1 - θ₀.1)).smul
      (mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2))

/-- Loewner variance-injection bound `(1 - t) Σ₀ + t Σ₁ ≤ (mvnPaperMomentPath θ₀ θ₁ t).2` for
`t ∈ [0, 1]`. -/
theorem le_mvnPaperMomentPath_snd (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • θ₀.2 + t • θ₁.2 ≤ (mvnPaperMomentPath θ₀ θ₁ t).2 := by
  rw [Matrix.le_iff, mvnPaperMomentPath_snd, add_sub_cancel_left]
  exact (posSemidef_mvnOuter_self (θ₁.1 - θ₀.1)).smul
    (mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2))

/-- Positive definiteness of `(mvnForwardKLMomentPath θ₀ θ₁ t).2` for `t ∈ [0, 1]`. -/
theorem posDef_mvnForwardKLMomentPath_snd {θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hS₀ : θ₀.2.PosDef) (hS₁ : θ₁.2.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (mvnForwardKLMomentPath θ₀ θ₁ t).2.PosDef :=
  (posDef_convex_comb hS₀ hS₁ ht).add_posSemidef <|
    (posSemidef_mvnOuter_self (θ₁.1 - θ₀.1)).smul (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))

/-- Loewner variance-injection bound `(1 - t) Σ₀ + t Σ₁ ≤ (mvnForwardKLMomentPath θ₀ θ₁ t).2` for
`t ∈ [0, 1]`. -/
theorem le_mvnForwardKLMomentPath_snd (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • θ₀.2 + t • θ₁.2 ≤ (mvnForwardKLMomentPath θ₀ θ₁ t).2 := by
  rw [Matrix.le_iff, mvnForwardKLMomentPath_snd, add_sub_cancel_left]
  exact (posSemidef_mvnOuter_self (θ₁.1 - θ₀.1)).smul (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))

end MomentPathsOrder

section ForwardKLOptimality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma trace_quad_mvnForwardKLMomentPath (μ₀ μ₁ μ : EuclideanSpace ℝ ι)
    (S₀ S₁ B : Matrix ι ι ℝ) (t : ℝ) :
    let θt := mvnForwardKLMomentPath (μ₀, S₀) (μ₁, S₁) t
    (1 - t) * ((B * S₀).trace + ⟪μ - μ₀, B.toEuclideanLin (μ - μ₀)⟫) +
        t * ((B * S₁).trace + ⟪μ - μ₁, B.toEuclideanLin (μ - μ₁)⟫) =
      (B * θt.2).trace + ⟪μ - θt.1, B.toEuclideanLin (μ - θt.1)⟫ := by
  intro θt
  have hm := congrArg (fun M ↦ (B * M).trace)
    (second_moment_mvnForwardKLMomentPath μ₀ μ₁ μ S₀ S₁ t)
  simpa only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    trace_mul_mvnOuter] using hm

/-- **Forward-KL Bregman/Pythagorean decomposition for `mvnForwardKLMomentPath`**: for any
candidate MVN `(μ, S)` with `S.PosDef` and `t ∈ [0, 1]`, the `(1 - t, t)` forward-KL objective
splits into `klDiv (N(θ*_t)) (N(μ, S))` plus the minimum value at `θ*_t`. -/
theorem forwardKL_mvnForwardKLMomentPath_eq_add (μ₀ μ₁ μ : EuclideanSpace ℝ ι)
    {S₀ S₁ S : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (hS : S.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let θt := mvnForwardKLMomentPath (μ₀, S₀) (μ₁, S₁) t
    (1 - t) * (klDiv (multivariateGaussian μ₀ S₀) (multivariateGaussian μ S)).toReal +
        t * (klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ S)).toReal =
      (klDiv (multivariateGaussian θt.1 θt.2) (multivariateGaussian μ S)).toReal +
        ((1 - t) * (klDiv (multivariateGaussian μ₀ S₀) (multivariateGaussian θt.1 θt.2)).toReal +
          t * (klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian θt.1 θt.2)).toReal) := by
  intro θt
  have hS_t : θt.2.PosDef := posDef_mvnForwardKLMomentPath_snd hS₀ hS₁ ht
  have htr_S := trace_quad_mvnForwardKLMomentPath μ₀ μ₁ μ S₀ S₁ S⁻¹ t
  have htr_t := trace_quad_mvnForwardKLMomentPath μ₀ μ₁ θt.1 S₀ S₁ θt.2⁻¹ t
  dsimp only at htr_S htr_t
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS_t.det_pos.ne'), Matrix.trace_one,
    sub_self, map_zero, inner_zero_right, add_zero] at htr_t
  rw [toReal_klDiv_multivariateGaussian μ₀ μ hS₀ hS, toReal_klDiv_multivariateGaussian μ₁ μ hS₁ hS,
    toReal_klDiv_multivariateGaussian θt.1 μ hS_t hS,
    toReal_klDiv_multivariateGaussian μ₀ θt.1 hS₀ hS_t,
    toReal_klDiv_multivariateGaussian μ₁ θt.1 hS₁ hS_t,
    Real.log_div hS.det_pos.ne' hS₀.det_pos.ne', Real.log_div hS.det_pos.ne' hS₁.det_pos.ne',
    Real.log_div hS.det_pos.ne' hS_t.det_pos.ne', Real.log_div hS_t.det_pos.ne' hS₀.det_pos.ne',
    Real.log_div hS_t.det_pos.ne' hS₁.det_pos.ne']
  linarith [htr_S, htr_t]

/-- **Forward-KL minimization of `mvnForwardKLMomentPath`**: `mvnForwardKLMomentPath` minimizes the
`(1 - t, t)`-weighted forward-KL divergence over all MVNs `(μ, S)` with `S.PosDef`. -/
theorem forwardKL_mvnForwardKLMomentPath_le (μ₀ μ₁ μ : EuclideanSpace ℝ ι)
    {S₀ S₁ S : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (hS : S.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let θt := mvnForwardKLMomentPath (μ₀, S₀) (μ₁, S₁) t
    (1 - t) * (klDiv (multivariateGaussian μ₀ S₀) (multivariateGaussian θt.1 θt.2)).toReal +
        t * (klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian θt.1 θt.2)).toReal ≤
      (1 - t) * (klDiv (multivariateGaussian μ₀ S₀) (multivariateGaussian μ S)).toReal +
        t * (klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ S)).toReal := by
  intro θt
  rw [forwardKL_mvnForwardKLMomentPath_eq_add μ₀ μ₁ μ hS₀ hS₁ hS ht]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- **Unique forward-KL optimality of `mvnForwardKLMomentPath`**: equality in
`forwardKL_mvnForwardKLMomentPath_le` holds if and only if
`(μ, S) = mvnForwardKLMomentPath (μ₀, S₀) (μ₁, S₁) t`. -/
theorem forwardKL_eq_mvnForwardKLMomentPath_iff (μ₀ μ₁ μ : EuclideanSpace ℝ ι)
    {S₀ S₁ S : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (hS : S.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let θt := mvnForwardKLMomentPath (μ₀, S₀) (μ₁, S₁) t
    (1 - t) * (klDiv (multivariateGaussian μ₀ S₀) (multivariateGaussian μ S)).toReal +
        t * (klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ S)).toReal =
      (1 - t) * (klDiv (multivariateGaussian μ₀ S₀) (multivariateGaussian θt.1 θt.2)).toReal +
        t * (klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian θt.1 θt.2)).toReal ↔
      (μ, S) = θt := by
  intro θt
  rw [forwardKL_mvnForwardKLMomentPath_eq_add μ₀ μ₁ μ hS₀ hS₁ hS ht, add_eq_right,
    toReal_klDiv_multivariateGaussian_eq_zero_iff (posDef_mvnForwardKLMomentPath_snd hS₀ hS₁ ht) hS,
    eq_comm]

/-- **Genuine bivariate counterexample refuting forward-KL optimality of `mvnPaperMomentPath`**:
there exist non-diagonal positive-definite `2 × 2` covariance matrices `S₀, S₁` and distinct means
`μ₀ ≠ μ₁` in `EuclideanSpace ℝ (Fin 2)` such that at `t = 1 / 2`, `mvnForwardKLMomentPath` achieves
a strictly smaller `(1 - t, t)` forward-KL objective than `mvnPaperMomentPath`. -/
theorem exists_counterexample_paperMomentPath_forwardKL :
    ∃ (μ₀ μ₁ : EuclideanSpace ℝ (Fin 2)) (S₀ S₁ : Matrix (Fin 2) (Fin 2) ℝ),
      S₀.PosDef ∧ S₁.PosDef ∧ μ₀ ≠ μ₁ ∧
      let t : ℝ := 1 / 2
      let θp := mvnPaperMomentPath (μ₀, S₀) (μ₁, S₁) t
      let θf := mvnForwardKLMomentPath (μ₀, S₀) (μ₁, S₁) t
      (1 - t) * (klDiv (multivariateGaussian μ₀ S₀) (multivariateGaussian θf.1 θf.2)).toReal +
          t * (klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian θf.1 θf.2)).toReal <
        (1 - t) * (klDiv (multivariateGaussian μ₀ S₀) (multivariateGaussian θp.1 θp.2)).toReal +
          t * (klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian θp.1 θp.2)).toReal := by
  let μ₀ : EuclideanSpace ℝ (Fin 2) := 0
  let μ₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.equicorr (Fin 2) (1 / 2)
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.equicorr (Fin 2) (-1 / 2)
  have hS₀ : S₀.PosDef := Matrix.posDef_equicorr_of_mem_Ioo (by decide) ⟨by norm_num, by norm_num⟩
  have hS₁ : S₁.PosDef := Matrix.posDef_equicorr_of_mem_Ioo (by decide) ⟨by norm_num, by norm_num⟩
  have hμ : μ₀ ≠ μ₁ := fun h ↦ by simpa [μ₀, μ₁] using congrArg (fun v : _ ↦ v 0) h
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨μ₀, μ₁, S₀, S₁, hS₀, hS₁, hμ, ?_⟩
  dsimp only
  set θp := mvnPaperMomentPath (μ₀, S₀) (μ₁, S₁) (1 / 2)
  set θf := mvnForwardKLMomentPath (μ₀, S₀) (μ₁, S₁) (1 / 2)
  have hSp : θp.2.PosDef := posDef_mvnPaperMomentPath_snd hS₀ hS₁ ht
  refine lt_of_le_of_ne (forwardKL_mvnForwardKLMomentPath_le μ₀ μ₁ θp.1 hS₀ hS₁ hSp ht) fun heq ↦ ?_
  have hθeq : θp = θf :=
    (forwardKL_eq_mvnForwardKLMomentPath_iff μ₀ μ₁ θp.1 hS₀ hS₁ hSp ht).mp heq.symm
  have hmat := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ ↦ p.2 0 0) hθeq
  simp only [θp, θf, mvnPaperMomentPath_snd, mvnForwardKLMomentPath_snd, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, mvnOuter_apply, μ₀, μ₁, sub_zero, PiLp.single_apply,
    ↓reduceIte] at hmat
  linarith

end ForwardKLOptimality

/-! ### 3. 2-Wasserstein geodesic path, geometric-mean bridge, and Fréchet optimality -/

section WassersteinPath

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The symmetric positive-definite optimal-transport matrix
`C = S₁^{1/2} (S₁^{1/2} S₀ S₁^{1/2})^{-1/2} S₁^{1/2}` mapping covariance `S₀` to `S₁` via
`C S₀ C = S₁`. -/
def mvnWassersteinTransportMatrix (S₀ S₁ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt S₁ * (CFC.sqrt (CFC.sqrt S₁ * S₀ * CFC.sqrt S₁))⁻¹ * CFC.sqrt S₁

/-- Defining formula for `mvnWassersteinTransportMatrix`. -/
theorem mvnWassersteinTransportMatrix_def (S₀ S₁ : Matrix ι ι ℝ) :
    mvnWassersteinTransportMatrix S₀ S₁ =
      CFC.sqrt S₁ * (CFC.sqrt (CFC.sqrt S₁ * S₀ * CFC.sqrt S₁))⁻¹ * CFC.sqrt S₁ := by rfl

/-- `mvnWassersteinTransportMatrix S₀ S₁` is symmetric for every `S₀, S₁`. -/
theorem isSymm_mvnWassersteinTransportMatrix (S₀ S₁ : Matrix ι ι ℝ) :
    (mvnWassersteinTransportMatrix S₀ S₁).IsSymm := by
  have hsym : ∀ A : Matrix ι ι ℝ, (CFC.sqrt A)ᵀ = CFC.sqrt A := fun A ↦ by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  rw [Matrix.IsSymm, mvnWassersteinTransportMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, hsym S₁, hsym _, ← Matrix.mul_assoc]

/-- The closed-form 2-Wasserstein geodesic path
`((1 - t) μ₀ + t μ₁, ((1 - t) I + t C) Σ₀ ((1 - t) I + t C))` in MVN parameter space. -/
def mvnWassersteinPath (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  ((1 - t) • θ₀.1 + t • θ₁.1,
    ((1 - t) • 1 + t • mvnWassersteinTransportMatrix θ₀.2 θ₁.2) * θ₀.2 *
      ((1 - t) • 1 + t • mvnWassersteinTransportMatrix θ₀.2 θ₁.2))

/-- Defining formula for `mvnWassersteinPath`. -/
theorem mvnWassersteinPath_def (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    mvnWassersteinPath θ₀ θ₁ t = ((1 - t) • θ₀.1 + t • θ₁.1,
      ((1 - t) • 1 + t • mvnWassersteinTransportMatrix θ₀.2 θ₁.2) * θ₀.2 *
        ((1 - t) • 1 + t • mvnWassersteinTransportMatrix θ₀.2 θ₁.2)) := by rfl

@[simp, grind =] theorem mvnWassersteinPath_fst (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    (t : ℝ) : (mvnWassersteinPath θ₀ θ₁ t).1 = (1 - t) • θ₀.1 + t • θ₁.1 := by rfl

@[simp, grind =] theorem mvnWassersteinPath_snd (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    (t : ℝ) : (mvnWassersteinPath θ₀ θ₁ t).2 =
      ((1 - t) • 1 + t • mvnWassersteinTransportMatrix θ₀.2 θ₁.2) * θ₀.2 *
        ((1 - t) • 1 + t • mvnWassersteinTransportMatrix θ₀.2 θ₁.2) := by rfl

@[simp, grind =] theorem mvnWassersteinPath_zero (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnWassersteinPath θ₀ θ₁ 0 = θ₀ := by ext <;> simp [mvnWassersteinPath]

/-- Affine pushforward representation of `mvnWassersteinPath` from the starting distribution `θ₀`
under the linearly interpolated affine map `((1 - t) I + t C, t (μ₁ - C μ₀))`. -/
theorem mvnWassersteinPath_eq_mvnAffineParam (θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (t : ℝ) :
    mvnWassersteinPath θ₀ θ₁ t =
      mvnAffineParam ((1 - t) • 1 + t • mvnWassersteinTransportMatrix θ₀.2 θ₁.2)
        (t • (θ₁.1 - (mvnWassersteinTransportMatrix θ₀.2 θ₁.2).toEuclideanLin θ₀.1)) θ₀ := by
  have hCt : (mvnWassersteinTransportMatrix θ₀.2 θ₁.2)ᵀ = mvnWassersteinTransportMatrix θ₀.2 θ₁.2 :=
    isSymm_mvnWassersteinTransportMatrix θ₀.2 θ₁.2
  refine Prod.ext ?_ (by simp [mvnWassersteinPath_snd, mvnAffineParam_snd, Matrix.transpose_add,
    Matrix.transpose_smul, hCt])
  simp only [mvnWassersteinPath_fst, mvnAffineParam_fst, map_add, map_smul, Matrix.toEuclideanLin,
    Matrix.toLpLin_one, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_sub]
  abel

/-- **Operator geometric-mean identification of the 2-Wasserstein transport matrix**: for
positive-definite `S₀, S₁`,
`mvnWassersteinTransportMatrix S₀ S₁ = TauCeti.geometricMean S₀⁻¹ʳ S₁`. -/
theorem mvnWassersteinTransportMatrix_eq_geometricMean {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    mvnWassersteinTransportMatrix S₀ S₁ = TauCeti.geometricMean S₀⁻¹ʳ S₁ := by
  have hdet₁ : IsUnit (CFC.sqrt S₁).det := isUnit_iff_ne_zero.mpr (det_cfcSqrt_pos hS₁).ne'
  rw [← hS₁.inv_geometricMean_ringInverse hS₀, hS₁.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv (CFC.sqrt S₁) hdet₁,
    mvnWassersteinTransportMatrix_def]
  simp only [Matrix.mul_assoc]

/-- Positive definiteness of `mvnWassersteinTransportMatrix S₀ S₁` for positive-definite
`S₀, S₁`. -/
theorem posDef_mvnWassersteinTransportMatrix {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) : (mvnWassersteinTransportMatrix S₀ S₁).PosDef := by
  rw [mvnWassersteinTransportMatrix_eq_geometricMean hS₀ hS₁]
  exact hS₀.posDef_geometricMean_ringInverse hS₁

/-- Riccati transport identity `C * S₀ * C = S₁` for `C = mvnWassersteinTransportMatrix S₀ S₁`. -/
theorem mvnWassersteinTransportMatrix_mul_mul {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    mvnWassersteinTransportMatrix S₀ S₁ * S₀ * mvnWassersteinTransportMatrix S₀ S₁ = S₁ := by
  rw [mvnWassersteinTransportMatrix_eq_geometricMean hS₀ hS₁]
  simpa only [Matrix.isHermitian_geometricMean.eq] using
    hS₀.mul_mul_conjTranspose_geometricMean hS₁.posSemidef

/-- Target endpoint `mvnWassersteinPath θ₀ θ₁ 1 = θ₁` for positive-definite `θ₀.2` and `θ₁.2`. -/
@[simp] theorem mvnWassersteinPath_one {θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hS₀ : θ₀.2.PosDef) (hS₁ : θ₁.2.PosDef) : mvnWassersteinPath θ₀ θ₁ 1 = θ₁ :=
  Prod.ext (by simp) (by simpa [mvnWassersteinPath_snd] using
    mvnWassersteinTransportMatrix_mul_mul hS₀ hS₁)

/-- **Canonical covariance-interpolation bridge**: for positive-definite `S₀, S₁`, the covariance
component of `mvnWassersteinPath` equals `TauCeti.gaussianInterpolationCovariance S₀ S₁ t`. -/
theorem mvnWassersteinPath_snd_eq_gaussianInterpolationCovariance
    (μ₀ μ₁ : EuclideanSpace ℝ ι) {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (t : ℝ) :
    (mvnWassersteinPath (μ₀, S₀) (μ₁, S₁) t).2 =
      TauCeti.gaussianInterpolationCovariance S₀ S₁ t := by
  have hCt : (TauCeti.geometricMean S₀⁻¹ʳ S₁)ᵀ = TauCeti.geometricMean S₀⁻¹ʳ S₁ := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_geometricMean (a := S₀⁻¹ʳ) (b := S₁))
  rw [mvnWassersteinPath_snd, mvnWassersteinTransportMatrix_eq_geometricMean hS₀ hS₁,
    TauCeti.gaussianInterpolationCovariance_def, TauCeti.gaussianInterpolationMatrix_def,
    Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one, hCt]

/-- Positive definiteness of `(mvnWassersteinPath θ₀ θ₁ t).2` for `t ∈ [0, 1]`. -/
theorem posDef_mvnWassersteinPath_snd {θ₀ θ₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hS₀ : θ₀.2.PosDef) (hS₁ : θ₁.2.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (mvnWassersteinPath θ₀ θ₁ t).2.PosDef := by
  set M := (1 - t) • (1 : Matrix ι ι ℝ) + t • mvnWassersteinTransportMatrix θ₀.2 θ₁.2
  have hM : M.PosDef :=
    posDef_convex_comb Matrix.PosDef.one (posDef_mvnWassersteinTransportMatrix hS₀ hS₁) ht
  have hMstar : star M = M := by simpa only [Matrix.star_eq_conjTranspose] using hM.isHermitian.eq
  simpa only [mvnWassersteinPath_snd, M, hMstar, Matrix.mul_assoc] using
    (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := θ₀.2) (isUnit_of_posDef hM)).mpr hS₀

/-- **2-Wasserstein Fréchet barycenter optimality of `mvnWassersteinPath`**: for positive-definite
covariances `S₀, S₁` and `t ∈ [0, 1]`, the Gaussian law along `mvnWassersteinPath` is a quadratic
Fréchet barycenter in `WassersteinSpace 2 (EuclideanSpace ℝ ι)` between the endpoint Gaussian laws
with weights `(1 - t, t)`. -/
theorem isFrechetBarycenter_mvnWassersteinPath (μ₀ μ₁ : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.IsFrechetBarycenter 2
      (ENNReal.ofReal (1 - t) • Measure.dirac (TauCeti.Probability.gaussianWassersteinLaw μ₀ S₀) +
        ENNReal.ofReal t • Measure.dirac (TauCeti.Probability.gaussianWassersteinLaw μ₁ S₁))
      (TauCeti.Probability.gaussianWassersteinLaw
        (mvnWassersteinPath (μ₀, S₀) (μ₁, S₁) t).1
        (mvnWassersteinPath (μ₀, S₀) (μ₁, S₁) t).2) := by
  rw [mvnWassersteinPath_fst,
    mvnWassersteinPath_snd_eq_gaussianInterpolationCovariance μ₀ μ₁ hS₀ hS₁ t]
  exact TauCeti.Probability.isFrechetBarycenter_two_multivariateGaussian μ₀ μ₁ hS₀ hS₁.posSemidef ht

/-- **2-Wasserstein geodesic segment realization of `mvnWassersteinPath`**: for positive-definite
`S₀, S₁`, `mvnWassersteinPath (μ₀, S₀) (μ₁, S₁)` traces a metric geodesic segment in
`WassersteinSpace 2 (EuclideanSpace ℝ ι)` over `t ∈ [0, 1]`. -/
theorem exists_isGeodesicSegment_mvnWassersteinPath (μ₀ μ₁ : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    ∃ γ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι),
      TauCeti.IsGeodesicSegment γ
        (TauCeti.Probability.gaussianWassersteinLaw μ₀ S₀)
        (TauCeti.Probability.gaussianWassersteinLaw μ₁ S₁) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        γ t = TauCeti.Probability.gaussianWassersteinLaw
          (mvnWassersteinPath (μ₀, S₀) (μ₁, S₁) t).1
          (mvnWassersteinPath (μ₀, S₀) (μ₁, S₁) t).2 := by
  obtain ⟨γ, hγ, hγlaw⟩ :=
    TauCeti.Probability.exists_isGeodesicSegment_multivariateGaussian μ₀ μ₁ hS₀ hS₁.posSemidef
  refine ⟨γ, hγ, fun t ht ↦ ?_⟩
  rw [hγlaw t ht, mvnWassersteinPath_fst,
    mvnWassersteinPath_snd_eq_gaussianInterpolationCovariance μ₀ μ₁ hS₀ hS₁ t]

end WassersteinPath

section UnivariateWasserstein

/-- **Univariate standard-deviation reduction of `mvnWassersteinPath`**: over `[Unique ι]`, the
standard deviation `√(Σ(t)_{i,i})` along `mvnWassersteinPath` interpolates linearly between
`√(Σ₀_{i,i})` and `√(Σ₁_{i,i})` for `t ∈ [0, 1]`. -/
theorem sqrt_mvnWassersteinPath_snd_unique {ι : Type*} [Unique ι] (i : ι)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt ((mvnWassersteinPath (μ₀, S₀) (μ₁, S₁) t).2 i i) =
      (1 - t) * Real.sqrt (S₀ i i) + t * Real.sqrt (S₁ i i) := by
  obtain rfl : i = default := Subsingleton.elim i default
  have hmul_u : ∀ A B : Matrix ι ι ℝ,
      (A * B) default default = A default default * B default default :=
    fun A B ↦ by simp [Matrix.mul_apply]
  set C := mvnWassersteinTransportMatrix S₀ S₁
  have hS₀_pos : 0 < S₀ default default := by simpa [Matrix.det_unique] using hS₀.det_pos
  have hS₁_pos : 0 < S₁ default default := by simpa [Matrix.det_unique] using hS₁.det_pos
  have hC_pos : 0 < C default default := by
    simpa [Matrix.det_unique] using (posDef_mvnWassersteinTransportMatrix hS₀ hS₁).det_pos
  have hric : C default default * S₀ default default * C default default = S₁ default default := by
    simpa only [hmul_u] using congrArg (fun M : Matrix ι ι ℝ ↦ M default default)
      (mvnWassersteinTransportMatrix_mul_mul hS₀ hS₁)
  have hC_sq : (C default default * Real.sqrt (S₀ default default)) ^ 2 =
      (Real.sqrt (S₁ default default)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hS₀_pos.le, Real.sq_sqrt hS₁_pos.le]; linarith [hric]
  have hC_mul : C default default * Real.sqrt (S₀ default default) =
      Real.sqrt (S₁ default default) :=
    (sq_eq_sq₀ (mul_nonneg hC_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp hC_sq
  have hpath_val : (mvnWassersteinPath (μ₀, S₀) (μ₁, S₁) t).2 default default =
      ((1 - t) * Real.sqrt (S₀ default default) + t * Real.sqrt (S₁ default default)) ^ 2 := by
    rw [mvnWassersteinPath_snd, hmul_u, hmul_u]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    calc ((1 - t + t * C default default) * S₀ default default) * (1 - t + t * C default default)
        = ((1 - t) * Real.sqrt (S₀ default default) +
            t * (C default default * Real.sqrt (S₀ default default))) ^ 2 := by
            nlinarith [Real.sq_sqrt hS₀_pos.le]
      _ = ((1 - t) * Real.sqrt (S₀ default default) +
            t * Real.sqrt (S₁ default default)) ^ 2 := by rw [hC_mul]
  rw [hpath_val, Real.sqrt_sq (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (Real.sqrt_nonneg _))
    (mul_nonneg ht.1 (Real.sqrt_nonneg _)))]

end UnivariateWasserstein

end Papers.arxiv_2306_01278

end
