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

public import PaperLib.Statistics.Whitening.Basic
public import Papers.arxiv_2306_01278.FisherMetric

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Affine Reparameterizations, Fisher Invariance, and Origin Whitening of Multivariate Normals

This module formalizes affine parameter transformations `(μ, S) ↦ (P μ + r, P S Pᵀ)` of the
multivariate normal family, exact affine invariance of the Fisher information metric, canonical
precision coordinates `(δ, Δ) = (S⁻¹ μ, S⁻¹)`, and the origin-mapping whitening transformation
`P = S₀^{1/2} R` carrying `(0, 1)` to `(μ₀, S₀)` while transforming any target `(μ₁, S₁)` to
`mvnOriginTarget μ₀ S₀ R μ₁ S₁`.

## Main declarations

- `Papers.arxiv_2306_01278.mvnCanonicalCoord`, `Papers.arxiv_2306_01278.mvnFromCanonicalCoord`:
  canonical precision coordinates `(S⁻¹ μ, S⁻¹)` and inverse map `(Δ⁻¹ δ, Δ⁻¹)`.
- `Papers.arxiv_2306_01278.mvnAffineParam`, `Papers.arxiv_2306_01278.mvnAffineTangent`,
  `Papers.arxiv_2306_01278.map_mvnAffineParam_multivariateGaussian`,
  `Papers.arxiv_2306_01278.mvnFisherInner_mvnAffineTangent`: affine action on MVN parameters and
  tangents, compatibility with Gaussian pushforward, and exact invariance of the Fisher metric.
- `Papers.arxiv_2306_01278.mvnOriginMatrix`, `Papers.arxiv_2306_01278.mvnOriginTarget`,
  `Papers.arxiv_2306_01278.isWhiteningMatrix_mvnOriginMatrix_inv`,
  `Papers.arxiv_2306_01278.mvnAffineParam_mvnOriginMatrix_origin`,
  `Papers.arxiv_2306_01278.mvnAffineParam_mvnOriginMatrix_target`,
  `Papers.arxiv_2306_01278.mvnFisherInner_mvnOriginMatrix`: origin-mapping affine transformation
  `P = S₀^{1/2} R`, whitening matrix property, target reconstruction, and Fisher pullback isometry.
- `Papers.arxiv_2306_01278.mvnCanonicalCoord_mvnOriginTarget`,
  `Papers.arxiv_2306_01278.exists_counterexample_supp_origin_canonical_target`: exact canonical
  coordinates `(Rᵀ S₀^{1/2} S₁⁻¹ (μ₁ - μ₀), Rᵀ S₀^{1/2} S₁⁻¹ S₀^{1/2} R)` of the whitened target,
  together with a genuine-carrier counterexample to the uninverted formula printed in the
  supplementary derivation.
- `Papers.arxiv_2306_01278.exists_bivariate_mvnFisherMetric_witness`: concrete bivariate (`Fin 2`)
  non-diagonal covariance witness verifying standing hypotheses and main identities.

## Source correspondence

- `MVNgeodesics.tex`:
  - Affine parameter transformations and metric invariance: `\label{affine_transform}`
    (lines 180–188, `arXiv:2306.01278v1`).
  - Origin-mapping transformation, whitening freedom, transformed target, and initial velocity
    pushforward: `\label{affine_origin}`, `\label{affine_target}` (lines 213–225 and 273–278,
    `arXiv:2306.01278v1`).
  - Canonical coordinates `(δ, Δ) = (S⁻¹ μ, S⁻¹)` and whitened canonical target: line 233 and
    supplementary lines 644–647 (`arXiv:2306.01278v1`).

## Formalization Notes

- Supplementary Section S.1 (`MVNgeodesics.tex`, line 646, `arXiv:2306.01278v1`) writes the
  whitened target in canonical coordinates as
  `δ_t = Rᵀ Σ₀^{-1/2} Σ₁⁻¹ (μ₁ - μ₀)` and `Δ_t = Rᵀ Σ₀^{-1/2} Σ₁ Σ₀^{-1/2} R`. Because
  `(μ_t, Σ_t) = (Rᵀ Σ₀^{-1/2} (μ₁ - μ₀), Rᵀ Σ₀^{-1/2} Σ₁ Σ₀^{-1/2} R)` and `(δ_t, Δ_t) =
  (Σ_t⁻¹ μ_t, Σ_t⁻¹)`, the exact formulas are `δ_t = Rᵀ Σ₀^{1/2} Σ₁⁻¹ (μ₁ - μ₀)` and
  `Δ_t = Rᵀ Σ₀^{1/2} Σ₁⁻¹ Σ₀^{1/2} R` (`mvnCanonicalCoord_mvnOriginTarget`), with a concrete
  `Fin 2` counterexample in `exists_counterexample_supp_origin_canonical_target`. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01278

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder RealInnerProductSpace

/-! ### Private matrix square-root and orthogonal helpers -/

section PrivateHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma det_cfcSqrt_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) : 0 < (CFC.sqrt S).det := by
  have hpsd : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  refine (hpsd.posDef_iff_det_ne_zero.mpr fun hdet ↦ ?_).det_pos
  have hsq := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg)
  rw [Matrix.det_mul, hdet, zero_mul] at hsq
  exact hS.det_pos.ne' hsq.symm

private lemma isSymm_inv_cfcSqrt (S : Matrix ι ι ℝ) : ((CFC.sqrt S)⁻¹).IsSymm := by
  have hCt : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hCt]

private lemma cfcSqrt_mul_inv {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_cfcSqrt_pos hS).ne')

private lemma inv_cfcSqrt_mul {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_cfcSqrt_pos hS).ne')

private lemma mul_transpose_of_mem_orthogonal {R : Matrix ι ι ℝ}
    (hR : R ∈ Matrix.orthogonalGroup ι ℝ) : R * Rᵀ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff).mp hR

private lemma transpose_mul_of_mem_orthogonal {R : Matrix ι ι ℝ}
    (hR : R ∈ Matrix.orthogonalGroup ι ℝ) : Rᵀ * R = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff').mp hR

end PrivateHelpers

/-! ### Canonical precision coordinates `(δ, Δ) = (S⁻¹ μ, S⁻¹)` -/

section CanonicalCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical precision coordinates `(δ, Δ) = (S⁻¹ μ, S⁻¹)` of a multivariate normal parameter pair
`θ = (μ, S)`. -/
def mvnCanonicalCoord (θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  (θ.2⁻¹.toEuclideanLin θ.1, θ.2⁻¹)

/-- Reconstruction `(μ, S) = (Δ⁻¹ δ, Δ⁻¹)` of mean-covariance parameters from canonical precision
coordinates `η = (δ, Δ)`. -/
def mvnFromCanonicalCoord (η : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  (η.2⁻¹.toEuclideanLin η.1, η.2⁻¹)

/-- Defining formula for `mvnCanonicalCoord`. -/
theorem mvnCanonicalCoord_def (θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnCanonicalCoord θ = (θ.2⁻¹.toEuclideanLin θ.1, θ.2⁻¹) := by rfl

/-- Defining formula for `mvnFromCanonicalCoord`. -/
theorem mvnFromCanonicalCoord_def (η : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFromCanonicalCoord η = (η.2⁻¹.toEuclideanLin η.1, η.2⁻¹) := by rfl

@[simp, grind =]
theorem mvnCanonicalCoord_fst (θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    (mvnCanonicalCoord θ).1 = θ.2⁻¹.toEuclideanLin θ.1 := by rfl

@[simp, grind =]
theorem mvnCanonicalCoord_snd (θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    (mvnCanonicalCoord θ).2 = θ.2⁻¹ := by rfl

@[simp, grind =]
theorem mvnFromCanonicalCoord_fst (η : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    (mvnFromCanonicalCoord η).1 = η.2⁻¹.toEuclideanLin η.1 := by rfl

@[simp, grind =]
theorem mvnFromCanonicalCoord_snd (η : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    (mvnFromCanonicalCoord η).2 = η.2⁻¹ := by rfl

@[simp, grind =]
theorem mvnCanonicalCoord_origin :
    mvnCanonicalCoord ((0 : EuclideanSpace ℝ ι), (1 : Matrix ι ι ℝ)) = (0, 1) := by
  ext <;> simp [mvnCanonicalCoord]

/-- Left-inverse property `mvnFromCanonicalCoord (mvnCanonicalCoord θ) = θ` for invertible `θ.2`. -/
theorem mvnFromCanonicalCoord_mvnCanonicalCoord {θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hS : IsUnit θ.2) :
    mvnFromCanonicalCoord (mvnCanonicalCoord θ) = θ := by
  have hdet : IsUnit θ.2.det := (Matrix.isUnit_iff_isUnit_det θ.2).mp hS
  have hinvinv : θ.2⁻¹⁻¹ = θ.2 := Matrix.nonsing_inv_nonsing_inv θ.2 hdet
  refine Prod.ext ?_ ?_
  · simp only [mvnFromCanonicalCoord_fst, mvnCanonicalCoord_fst, mvnCanonicalCoord_snd, hinvinv,
      Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv _ hdet, Matrix.toLpLin_one, LinearMap.id_apply]
  · exact hinvinv

/-- Right-inverse property `mvnCanonicalCoord (mvnFromCanonicalCoord η) = η` for invertible
`η.2`. -/
theorem mvnCanonicalCoord_mvnFromCanonicalCoord {η : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hΔ : IsUnit η.2) :
    mvnCanonicalCoord (mvnFromCanonicalCoord η) = η :=
  mvnFromCanonicalCoord_mvnCanonicalCoord hΔ

end CanonicalCoordinates

/-! ### Affine parameter transformations, metric invariance, and whitening to the origin -/

section AffineInvariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Affine transformation `(μ, S) ↦ (P μ + r, P S Pᵀ)` of multivariate normal parameters induced by
the sample-space affine map `x ↦ P x + r`. -/
def mvnAffineParam (P : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) : EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  (P.toEuclideanLin θ.1 + r, P * θ.2 * Pᵀ)

/-- Linear pushforward `(dμ, dS) ↦ (P dμ, P dS Pᵀ)` of a multivariate normal tangent vector under
the affine transformation `(μ, S) ↦ (P μ + r, P S Pᵀ)`. -/
def mvnAffineTangent (P : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) : EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  (P.toEuclideanLin u.1, P * u.2 * Pᵀ)

/-- Defining formula for `mvnAffineParam`. -/
theorem mvnAffineParam_def (P : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnAffineParam P r θ = (P.toEuclideanLin θ.1 + r, P * θ.2 * Pᵀ) := by rfl

/-- Defining formula for `mvnAffineTangent`. -/
theorem mvnAffineTangent_def (P : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnAffineTangent P u = (P.toEuclideanLin u.1, P * u.2 * Pᵀ) := by rfl

@[simp, grind =]
theorem mvnAffineParam_fst (P : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    (mvnAffineParam P r θ).1 = P.toEuclideanLin θ.1 + r := by rfl

@[simp, grind =]
theorem mvnAffineParam_snd (P : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    (mvnAffineParam P r θ).2 = P * θ.2 * Pᵀ := by rfl

@[simp, grind =]
theorem mvnAffineTangent_fst (P : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    (mvnAffineTangent P u).1 = P.toEuclideanLin u.1 := by rfl

@[simp, grind =]
theorem mvnAffineTangent_snd (P : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    (mvnAffineTangent P u).2 = P * u.2 * Pᵀ := by rfl

@[simp, grind =]
theorem mvnAffineParam_one_zero (θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnAffineParam 1 0 θ = θ := by ext <;> simp [mvnAffineParam]

/-- Composition law for affine transformations of multivariate normal parameters. -/
theorem mvnAffineParam_comp (P Q : Matrix ι ι ℝ) (r s : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnAffineParam P r (mvnAffineParam Q s θ) =
      mvnAffineParam (P * Q) (P.toEuclideanLin s + r) θ := by
  refine Prod.ext ?_ ?_
  · simp [mvnAffineParam, map_add, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, add_assoc]
  · simp [mvnAffineParam, Matrix.transpose_mul, Matrix.mul_assoc]

@[simp, grind =]
theorem mvnAffineTangent_one (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnAffineTangent 1 u = u := by ext <;> simp [mvnAffineTangent]

@[simp, grind =]
theorem mvnAffineTangent_zero (P : Matrix ι ι ℝ) :
    mvnAffineTangent P 0 = 0 := by ext <;> simp [mvnAffineTangent]

/-- Additivity of `mvnAffineTangent P`. -/
theorem mvnAffineTangent_add (P : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnAffineTangent P (u + v) = mvnAffineTangent P u + mvnAffineTangent P v := by
  refine Prod.ext ?_ ?_
  · simp [mvnAffineTangent, map_add]
  · simp [mvnAffineTangent, Matrix.mul_add, Matrix.add_mul]

/-- Scalar linearity of `mvnAffineTangent P`. -/
theorem mvnAffineTangent_smul (P : Matrix ι ι ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnAffineTangent P (c • u) = c • mvnAffineTangent P u := by
  refine Prod.ext ?_ ?_
  · simp [mvnAffineTangent, map_smul]
  · simp [mvnAffineTangent]

/-- Composition law for tangent pushforwards `mvnAffineTangent`. -/
theorem mvnAffineTangent_comp (P Q : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnAffineTangent P (mvnAffineTangent Q u) = mvnAffineTangent (P * Q) u := by
  refine Prod.ext ?_ ?_
  · simp [mvnAffineTangent, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  · simp [mvnAffineTangent, Matrix.transpose_mul, Matrix.mul_assoc]

/-- `mvnAffineTangent P` preserves symmetry of the covariance tangent component. -/
theorem isSymm_mvnAffineTangent_snd (P : Matrix ι ι ℝ)
    {u : EuclideanSpace ℝ ι × Matrix ι ι ℝ} (hu : u.2.IsSymm) :
    (mvnAffineTangent P u).2.IsSymm := by
  simp [mvnAffineTangent, Matrix.IsSymm, Matrix.transpose_mul, hu.eq, Matrix.mul_assoc]

/-- Invertible affine transformations preserve positive definiteness of the covariance parameter. -/
theorem posDef_mvnAffineParam_snd {P : Matrix ι ι ℝ} (hP : IsUnit P) (r : EuclideanSpace ℝ ι)
    {θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ} (hS : θ.2.PosDef) :
    (mvnAffineParam P r θ).2.PosDef := by
  rw [mvnAffineParam_snd, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.star_eq_conjTranspose]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hP).mpr hS

/-- Positive-determinant affine transformations (`0 < P.det`) preserve positive definiteness of the
covariance parameter. -/
theorem posDef_mvnAffineParam_snd_of_det_pos {P : Matrix ι ι ℝ} (hP : 0 < P.det)
    (r : EuclideanSpace ℝ ι) {θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ} (hS : θ.2.PosDef) :
    (mvnAffineParam P r θ).2.PosDef :=
  posDef_mvnAffineParam_snd
    ((Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hP.ne')) r hS

/-- Pushforward of `multivariateGaussian μ S` along `x ↦ P x + r` is the multivariate Gaussian with
affine-transformed parameters `mvnAffineParam P r (μ, S)`. -/
theorem map_mvnAffineParam_multivariateGaussian (P : Matrix ι ι ℝ) (r μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian μ S).map (fun x ↦ P.toEuclideanLin x + r) =
      multivariateGaussian (mvnAffineParam P r (μ, S)).1 (mvnAffineParam P r (μ, S)).2 := by
  simpa only [mvnAffineParam_fst, mvnAffineParam_snd] using
    TauCeti.Probability.map_affine_multivariateGaussian μ hS P r

/-- Exact affine invariance of `mvnFisherInner`: for every invertible matrix `P`, congruence of `S`
by `P` and pushforward of tangents by `mvnAffineTangent P` leave `mvnFisherInner` unchanged. -/
theorem mvnFisherInner_mvnAffineTangent {P : Matrix ι ι ℝ} (hP : IsUnit P)
    (S : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherInner (P * S * Pᵀ) (mvnAffineTangent P u) (mvnAffineTangent P v) =
      mvnFisherInner S u v := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPtdet : IsUnit Pᵀ.det := by simpa only [Matrix.det_transpose] using hPdet
  have hinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ hPdet
  have hPtinv : Pᵀ * (Pᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hPtdet
  have hPSP_inv : (P * S * Pᵀ)⁻¹ = (Pᵀ)⁻¹ * S⁻¹ * P⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have h1 : ⟪(mvnAffineTangent P u).1, (P * S * Pᵀ)⁻¹.toEuclideanLin (mvnAffineTangent P v).1⟫ =
      ⟪u.1, S⁻¹.toEuclideanLin v.1⟫ := by
    rw [mvnAffineTangent_fst, mvnAffineTangent_fst, hPSP_inv,
      ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    have hmat : Pᵀ * (((Pᵀ)⁻¹ * S⁻¹ * P⁻¹) * P) = S⁻¹ := by
      calc Pᵀ * (((Pᵀ)⁻¹ * S⁻¹ * P⁻¹) * P)
        _ = (Pᵀ * (Pᵀ)⁻¹) * S⁻¹ * (P⁻¹ * P) := by simp [Matrix.mul_assoc]
        _ = S⁻¹ := by rw [hPtinv, hinvP, one_mul, mul_one]
    rw [hmat]
  have h2 : ((P * S * Pᵀ)⁻¹ * (mvnAffineTangent P u).2 *
        (P * S * Pᵀ)⁻¹ * (mvnAffineTangent P v).2).trace =
      (S⁻¹ * u.2 * S⁻¹ * v.2).trace := by
    rw [mvnAffineTangent_snd, mvnAffineTangent_snd, hPSP_inv]
    have hmid : ((Pᵀ)⁻¹ * S⁻¹ * P⁻¹) * (P * u.2 * Pᵀ) *
          ((Pᵀ)⁻¹ * S⁻¹ * P⁻¹) * (P * v.2 * Pᵀ) =
        (Pᵀ)⁻¹ * (S⁻¹ * u.2 * S⁻¹ * v.2) * Pᵀ := by
      calc ((Pᵀ)⁻¹ * S⁻¹ * P⁻¹) * (P * u.2 * Pᵀ) * ((Pᵀ)⁻¹ * S⁻¹ * P⁻¹) * (P * v.2 * Pᵀ)
        _ = (Pᵀ)⁻¹ * S⁻¹ * (P⁻¹ * P) * u.2 * (Pᵀ * (Pᵀ)⁻¹) * S⁻¹ * (P⁻¹ * P) * v.2 * Pᵀ := by
          simp [Matrix.mul_assoc]
        _ = (Pᵀ)⁻¹ * (S⁻¹ * u.2 * S⁻¹ * v.2) * Pᵀ := by
          rw [hinvP, hPtinv]; simp [Matrix.mul_assoc]
    rw [hmid, Matrix.trace_mul_cycle, hPtinv, one_mul]
  rw [mvnFisherInner_def, h1, h2, ← mvnFisherInner_def]

/-- Orientation-preserving (`0 < P.det`) specialization of `mvnFisherInner_mvnAffineTangent`. -/
theorem mvnFisherInner_mvnAffineTangent_of_det_pos {P : Matrix ι ι ℝ} (hP : 0 < P.det)
    (S : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherInner (P * S * Pᵀ) (mvnAffineTangent P u) (mvnAffineTangent P v) =
      mvnFisherInner S u v :=
  mvnFisherInner_mvnAffineTangent
    ((Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hP.ne')) S u v

/-- Exact affine invariance of the squared Fisher metric `mvnFisherNormSq` under invertible `P`. -/
theorem mvnFisherNormSq_mvnAffineTangent {P : Matrix ι ι ℝ} (hP : IsUnit P)
    (S : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherNormSq (P * S * Pᵀ) (mvnAffineTangent P u) = mvnFisherNormSq S u := by
  rw [mvnFisherNormSq_def, mvnFisherInner_mvnAffineTangent hP, ← mvnFisherNormSq_def]

/-- Orientation-preserving (`0 < P.det`) specialization of `mvnFisherNormSq_mvnAffineTangent`. -/
theorem mvnFisherNormSq_mvnAffineTangent_of_det_pos {P : Matrix ι ι ℝ} (hP : 0 < P.det)
    (S : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherNormSq (P * S * Pᵀ) (mvnAffineTangent P u) = mvnFisherNormSq S u :=
  mvnFisherNormSq_mvnAffineTangent
    ((Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hP.ne')) S u

/-- Exact affine invariance of `mvnFisherNorm` under invertible `P`. -/
theorem mvnFisherNorm_mvnAffineTangent {P : Matrix ι ι ℝ} (hP : IsUnit P)
    (S : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherNorm (P * S * Pᵀ) (mvnAffineTangent P u) = mvnFisherNorm S u := by
  rw [mvnFisherNorm_def, mvnFisherNormSq_mvnAffineTangent hP, ← mvnFisherNorm_def]

/-- Orientation-preserving (`0 < P.det`) specialization of `mvnFisherNorm_mvnAffineTangent`. -/
theorem mvnFisherNorm_mvnAffineTangent_of_det_pos {P : Matrix ι ι ℝ} (hP : 0 < P.det)
    (S : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherNorm (P * S * Pᵀ) (mvnAffineTangent P u) = mvnFisherNorm S u := by
  rw [mvnFisherNorm_def, mvnFisherNormSq_mvnAffineTangent_of_det_pos hP, ← mvnFisherNorm_def]

/-! ### Origin-mapping transformation `P = S₀^{1/2} R` and target whitening -/

/-- The origin-mapping matrix `P = S₀^{1/2} R` carrying `(0, 1)` to `(μ₀, S₀)` (when paired with
translation `r = μ₀`), parameterized by an orthogonal matrix `R`. -/
def mvnOriginMatrix (S₀ R : Matrix ι ι ℝ) : Matrix ι ι ℝ := CFC.sqrt S₀ * R

/-- Defining formula for `mvnOriginMatrix`. -/
theorem mvnOriginMatrix_def (S₀ R : Matrix ι ι ℝ) :
    mvnOriginMatrix S₀ R = CFC.sqrt S₀ * R := by rfl

/-- The whitened target point `(μ_t, S_t) = (Rᵀ S₀^{-1/2} (μ₁ - μ₀), Rᵀ S₀^{-1/2} S₁ S₀^{-1/2} R)`
obtained by pulling `(μ₁, S₁)` back to the origin frame of `(μ₀, S₀)`. -/
def mvnOriginTarget (μ₀ : EuclideanSpace ℝ ι) (S₀ R : Matrix ι ι ℝ)
    (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ) : EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  (Rᵀ.toEuclideanLin (((CFC.sqrt S₀)⁻¹).toEuclideanLin (μ₁ - μ₀)),
    Rᵀ * (CFC.sqrt S₀)⁻¹ * S₁ * (CFC.sqrt S₀)⁻¹ * R)

/-- Defining formula for `mvnOriginTarget`. -/
theorem mvnOriginTarget_def (μ₀ : EuclideanSpace ℝ ι) (S₀ R : Matrix ι ι ℝ)
    (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ) :
    mvnOriginTarget μ₀ S₀ R μ₁ S₁ =
      (Rᵀ.toEuclideanLin (((CFC.sqrt S₀)⁻¹).toEuclideanLin (μ₁ - μ₀)),
        Rᵀ * (CFC.sqrt S₀)⁻¹ * S₁ * (CFC.sqrt S₀)⁻¹ * R) := by rfl

@[simp, grind =]
theorem mvnOriginTarget_fst (μ₀ : EuclideanSpace ℝ ι) (S₀ R : Matrix ι ι ℝ)
    (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ) :
    (mvnOriginTarget μ₀ S₀ R μ₁ S₁).1 =
      Rᵀ.toEuclideanLin (((CFC.sqrt S₀)⁻¹).toEuclideanLin (μ₁ - μ₀)) := by rfl

@[simp, grind =]
theorem mvnOriginTarget_snd (μ₀ : EuclideanSpace ℝ ι) (S₀ R : Matrix ι ι ℝ)
    (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ) :
    (mvnOriginTarget μ₀ S₀ R μ₁ S₁).2 =
      Rᵀ * (CFC.sqrt S₀)⁻¹ * S₁ * (CFC.sqrt S₀)⁻¹ * R := by rfl

/-- Pushforward `(S₀^{1/2} R x, S₀^{1/2} R B Rᵀ S₀^{1/2})` of an origin initial velocity `(x, B)`
to the basepoint `(μ₀, S₀)` along `mvnOriginMatrix S₀ R`. -/
theorem mvnAffineTangent_mvnOriginMatrix (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnAffineTangent (mvnOriginMatrix S₀ R) (x, B) =
      ((CFC.sqrt S₀ * R).toEuclideanLin x, CFC.sqrt S₀ * R * B * Rᵀ * CFC.sqrt S₀) := by
  have hCt : (CFC.sqrt S₀)ᵀ = CFC.sqrt S₀ := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₀)).isHermitian
  refine Prod.ext (by rfl) ?_
  simp only [mvnAffineTangent_snd, mvnOriginMatrix_def, Matrix.transpose_mul, hCt, Matrix.mul_assoc]

/-- For positive-definite `S₀` and orthogonal `R`, `mvnOriginMatrix S₀ R` is invertible. -/
theorem isUnit_mvnOriginMatrix {S₀ R : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (hR : R ∈ Matrix.orthogonalGroup ι ℝ) :
    IsUnit (mvnOriginMatrix S₀ R) := by
  have hC : IsUnit (CFC.sqrt S₀) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_cfcSqrt_pos hS₀).ne')
  have hRu : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).mpr <|
    IsUnit.of_mul_eq_one R.det (by
      simpa [Matrix.det_mul, Matrix.det_transpose] using
        congrArg Matrix.det (mul_transpose_of_mem_orthogonal hR))
  exact hC.mul hRu

/-- When `S₀` is positive definite and `0 < R.det`, `mvnOriginMatrix S₀ R` has positive
determinant. -/
theorem det_mvnOriginMatrix_pos {S₀ R : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hR : 0 < R.det) :
    0 < (mvnOriginMatrix S₀ R).det := by
  rw [mvnOriginMatrix_def, Matrix.det_mul]
  exact mul_pos (det_cfcSqrt_pos hS₀) hR

/-- Factorization `mvnOriginMatrix S₀ R * (mvnOriginMatrix S₀ R)ᵀ = S₀` for positive-definite `S₀`
and orthogonal `R`. -/
theorem mvnOriginMatrix_mul_transpose {S₀ R : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (hR : R ∈ Matrix.orthogonalGroup ι ℝ) :
    mvnOriginMatrix S₀ R * (mvnOriginMatrix S₀ R)ᵀ = S₀ := by
  have hCt : (CFC.sqrt S₀)ᵀ = CFC.sqrt S₀ := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₀)).isHermitian
  rw [mvnOriginMatrix_def, Matrix.transpose_mul]
  calc CFC.sqrt S₀ * R * (Rᵀ * (CFC.sqrt S₀)ᵀ)
    _ = CFC.sqrt S₀ * (R * Rᵀ) * (CFC.sqrt S₀)ᵀ := by simp [Matrix.mul_assoc]
    _ = CFC.sqrt S₀ * CFC.sqrt S₀ := by
        rw [mul_transpose_of_mem_orthogonal hR, mul_one, hCt]
    _ = S₀ := CFC.sqrt_mul_sqrt_self S₀ hS₀.posSemidef.nonneg

/-- Explicit inverse `(mvnOriginMatrix S₀ R)⁻¹ = Rᵀ * (CFC.sqrt S₀)⁻¹` for positive-definite `S₀`
and orthogonal `R`. -/
theorem mvnOriginMatrix_inv {S₀ R : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (hR : R ∈ Matrix.orthogonalGroup ι ℝ) :
    (mvnOriginMatrix S₀ R)⁻¹ = Rᵀ * (CFC.sqrt S₀)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [mvnOriginMatrix_def]
  calc CFC.sqrt S₀ * R * (Rᵀ * (CFC.sqrt S₀)⁻¹)
    _ = CFC.sqrt S₀ * (R * Rᵀ) * (CFC.sqrt S₀)⁻¹ := by simp [Matrix.mul_assoc]
    _ = 1 := by rw [mul_transpose_of_mem_orthogonal hR, mul_one, cfcSqrt_mul_inv hS₀]

/-- Every inverse origin matrix `(mvnOriginMatrix S₀ R)⁻¹` is a whitening matrix for `S₀` in the
sense of `Matrix.IsWhiteningMatrix`. -/
theorem isWhiteningMatrix_mvnOriginMatrix_inv {S₀ R : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (hR : R ∈ Matrix.orthogonalGroup ι ℝ) :
    Matrix.IsWhiteningMatrix S₀ (mvnOriginMatrix S₀ R)⁻¹ := by
  rw [Matrix.isWhiteningMatrix_iff, mvnOriginMatrix_inv hS₀ hR, Matrix.transpose_mul,
    (isSymm_inv_cfcSqrt S₀).eq, Matrix.transpose_transpose]
  have hS₀_sq : S₀ = CFC.sqrt S₀ * CFC.sqrt S₀ :=
    (CFC.sqrt_mul_sqrt_self S₀ hS₀.posSemidef.nonneg).symm
  calc Rᵀ * (CFC.sqrt S₀)⁻¹ * S₀ * ((CFC.sqrt S₀)⁻¹ * R)
    _ = Rᵀ * ((CFC.sqrt S₀)⁻¹ * CFC.sqrt S₀ * (CFC.sqrt S₀ * (CFC.sqrt S₀)⁻¹)) * R := by
      nth_rw 2 [hS₀_sq]; simp [Matrix.mul_assoc]
    _ = 1 := by
      rw [inv_cfcSqrt_mul hS₀, cfcSqrt_mul_inv hS₀, one_mul, mul_one,
        transpose_mul_of_mem_orthogonal hR]

/-- The origin-mapping transformation `(mvnOriginMatrix S₀ R, μ₀)` sends the MVN origin `(0, 1)` to
`(μ₀, S₀)`. -/
theorem mvnAffineParam_mvnOriginMatrix_origin (μ₀ : EuclideanSpace ℝ ι)
    {S₀ R : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ) :
    mvnAffineParam (mvnOriginMatrix S₀ R) μ₀ (0, 1) = (μ₀, S₀) := by
  refine Prod.ext (by simp [mvnAffineParam]) (by simp [mvnAffineParam,
    mvnOriginMatrix_mul_transpose hS₀ hR])

/-- The origin-mapping transformation `(mvnOriginMatrix S₀ R, μ₀)` sends the whitened target
`mvnOriginTarget μ₀ S₀ R μ₁ S₁` to `(μ₁, S₁)`. -/
theorem mvnAffineParam_mvnOriginMatrix_target (μ₀ : EuclideanSpace ℝ ι)
    {S₀ R : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ)
    (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ) :
    mvnAffineParam (mvnOriginMatrix S₀ R) μ₀ (mvnOriginTarget μ₀ S₀ R μ₁ S₁) = (μ₁, S₁) := by
  have hRRt : R * Rᵀ = 1 := mul_transpose_of_mem_orthogonal hR
  have hCW : CFC.sqrt S₀ * (CFC.sqrt S₀)⁻¹ = 1 := cfcSqrt_mul_inv hS₀
  have hWC : (CFC.sqrt S₀)⁻¹ * CFC.sqrt S₀ = 1 := inv_cfcSqrt_mul hS₀
  have hCt : (CFC.sqrt S₀)ᵀ = CFC.sqrt S₀ := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₀)).isHermitian
  refine Prod.ext ?_ ?_
  · simp only [mvnAffineParam_fst, mvnOriginTarget_fst, mvnOriginMatrix_def,
      Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    have hmul : CFC.sqrt S₀ * R * (Rᵀ * (CFC.sqrt S₀)⁻¹) = 1 := by
      calc CFC.sqrt S₀ * R * (Rᵀ * (CFC.sqrt S₀)⁻¹)
        _ = CFC.sqrt S₀ * (R * Rᵀ) * (CFC.sqrt S₀)⁻¹ := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hRRt, mul_one, hCW]
    rw [hmul]; simp
  · simp only [mvnAffineParam_snd, mvnOriginTarget_snd, mvnOriginMatrix_def,
      Matrix.transpose_mul, hCt]
    calc CFC.sqrt S₀ * R * (Rᵀ * (CFC.sqrt S₀)⁻¹ * S₁ * (CFC.sqrt S₀)⁻¹ * R) *
          (Rᵀ * CFC.sqrt S₀)
      _ = (CFC.sqrt S₀ * (R * Rᵀ) * (CFC.sqrt S₀)⁻¹) * S₁ *
          ((CFC.sqrt S₀)⁻¹ * (R * Rᵀ) * CFC.sqrt S₀) := by simp [Matrix.mul_assoc]
      _ = S₁ := by rw [hRRt, mul_one, mul_one, hCW, hWC, one_mul, mul_one]

/-- When `S₀` and `S₁` are positive definite and `R` is orthogonal, the whitened target covariance
`(mvnOriginTarget μ₀ S₀ R μ₁ S₁).2` is positive definite. -/
theorem posDef_mvnOriginTarget_snd (μ₀ : EuclideanSpace ℝ ι)
    {S₀ R : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ)
    (μ₁ : EuclideanSpace ℝ ι) {S₁ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) :
    (mvnOriginTarget μ₀ S₀ R μ₁ S₁).2.PosDef := by
  let Q : Matrix ι ι ℝ := Rᵀ * (CFC.sqrt S₀)⁻¹
  have hQu : IsUnit Q := by
    rw [show Q = (mvnOriginMatrix S₀ R)⁻¹ from (mvnOriginMatrix_inv hS₀ hR).symm,
      Matrix.isUnit_nonsing_inv_iff]
    exact isUnit_mvnOriginMatrix hS₀ hR
  have hsnd : (mvnOriginTarget μ₀ S₀ R μ₁ S₁).2 = Q * S₁ * Qᵀ := by
    simp [mvnOriginTarget_snd, Q, Matrix.transpose_mul, (isSymm_inv_cfcSqrt S₀).eq,
      Matrix.mul_assoc]
  rw [hsnd, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hQu).mpr hS₁

/-- Exact canonical precision coordinates `(δ_t, Δ_t) = (Σ_t⁻¹ μ_t, Σ_t⁻¹)` of the whitened target
`mvnOriginTarget μ₀ S₀ R μ₁ S₁` (repairing the uninverted formula printed in Supplementary Section
S.1, line 646): `δ_t = Rᵀ S₀^{1/2} S₁⁻¹ (μ₁ - μ₀)` and `Δ_t = Rᵀ S₀^{1/2} S₁⁻¹ S₀^{1/2} R`. -/
theorem mvnCanonicalCoord_mvnOriginTarget (μ₀ : EuclideanSpace ℝ ι)
    {S₀ R : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ)
    (μ₁ : EuclideanSpace ℝ ι) {S₁ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) :
    mvnCanonicalCoord (mvnOriginTarget μ₀ S₀ R μ₁ S₁) =
      ((Rᵀ * CFC.sqrt S₀ * S₁⁻¹).toEuclideanLin (μ₁ - μ₀),
        Rᵀ * CFC.sqrt S₀ * S₁⁻¹ * CFC.sqrt S₀ * R) := by
  have hRRt : R * Rᵀ = 1 := mul_transpose_of_mem_orthogonal hR
  have hRtR : Rᵀ * R = 1 := transpose_mul_of_mem_orthogonal hR
  have hCW : CFC.sqrt S₀ * (CFC.sqrt S₀)⁻¹ = 1 := cfcSqrt_mul_inv hS₀
  have hWC : (CFC.sqrt S₀)⁻¹ * CFC.sqrt S₀ = 1 := inv_cfcSqrt_mul hS₀
  have hS₁inv : S₁ * S₁⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS₁.det_pos.ne')
  have hinv_snd : (mvnOriginTarget μ₀ S₀ R μ₁ S₁).2⁻¹ =
      Rᵀ * CFC.sqrt S₀ * S₁⁻¹ * CFC.sqrt S₀ * R := by
    apply Matrix.inv_eq_right_inv
    rw [mvnOriginTarget_snd]
    calc (Rᵀ * (CFC.sqrt S₀)⁻¹ * S₁ * (CFC.sqrt S₀)⁻¹ * R) *
          (Rᵀ * CFC.sqrt S₀ * S₁⁻¹ * CFC.sqrt S₀ * R)
      _ = Rᵀ * (CFC.sqrt S₀)⁻¹ * S₁ * ((CFC.sqrt S₀)⁻¹ * (R * Rᵀ) * CFC.sqrt S₀) * S₁⁻¹ *
            CFC.sqrt S₀ * R := by simp [Matrix.mul_assoc]
      _ = Rᵀ * (CFC.sqrt S₀)⁻¹ * (S₁ * S₁⁻¹) * CFC.sqrt S₀ * R := by
            rw [hRRt, mul_one, hWC, mul_one]; simp [Matrix.mul_assoc]
      _ = Rᵀ * ((CFC.sqrt S₀)⁻¹ * CFC.sqrt S₀) * R := by
            rw [hS₁inv, mul_one]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hWC, mul_one, hRtR]
  refine Prod.ext ?_ hinv_snd
  simp only [mvnCanonicalCoord_fst, hinv_snd, mvnOriginTarget_fst,
    Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have hmat : (Rᵀ * CFC.sqrt S₀ * S₁⁻¹ * CFC.sqrt S₀ * R) * (Rᵀ * (CFC.sqrt S₀)⁻¹) =
      Rᵀ * CFC.sqrt S₀ * S₁⁻¹ := by
    calc (Rᵀ * CFC.sqrt S₀ * S₁⁻¹ * CFC.sqrt S₀ * R) * (Rᵀ * (CFC.sqrt S₀)⁻¹)
      _ = Rᵀ * CFC.sqrt S₀ * S₁⁻¹ * (CFC.sqrt S₀ * (R * Rᵀ) * (CFC.sqrt S₀)⁻¹) := by
          simp [Matrix.mul_assoc]
      _ = Rᵀ * CFC.sqrt S₀ * S₁⁻¹ := by rw [hRRt, mul_one, hCW, mul_one]
  rw [hmat]

/-- Pulling tangent vectors at `(μ₀, S₀)` back to the origin `(0, 1)` along `mvnOriginMatrix S₀ R`
identifies `mvnFisherInner S₀` with the standard origin inner product `mvnFisherInner 1`. -/
theorem mvnFisherInner_mvnOriginMatrix {S₀ R : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (hR : R ∈ Matrix.orthogonalGroup ι ℝ)
    (u v : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherInner S₀ (mvnAffineTangent (mvnOriginMatrix S₀ R) u)
        (mvnAffineTangent (mvnOriginMatrix S₀ R) v) =
      mvnFisherInner 1 u v := by
  have hS₀_eq : S₀ = mvnOriginMatrix S₀ R * 1 * (mvnOriginMatrix S₀ R)ᵀ := by
    rw [mul_one, mvnOriginMatrix_mul_transpose hS₀ hR]
  nth_rw 1 [hS₀_eq]
  exact mvnFisherInner_mvnAffineTangent (isUnit_mvnOriginMatrix hS₀ hR) 1 u v

/-- Pulling tangent vectors at `(μ₀, S₀)` back to `(0, 1)` along `mvnOriginMatrix S₀ R` identifies
`mvnFisherNormSq S₀` with `mvnFisherNormSq 1`. -/
theorem mvnFisherNormSq_mvnOriginMatrix {S₀ R : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (hR : R ∈ Matrix.orthogonalGroup ι ℝ)
    (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherNormSq S₀ (mvnAffineTangent (mvnOriginMatrix S₀ R) u) =
      mvnFisherNormSq 1 u := by
  rw [mvnFisherNormSq_def, mvnFisherNormSq_def]
  exact mvnFisherInner_mvnOriginMatrix hS₀ hR u u

/-- Pulling tangent vectors at `(μ₀, S₀)` back to `(0, 1)` along `mvnOriginMatrix S₀ R` identifies
`mvnFisherNorm S₀` with `mvnFisherNorm 1`. -/
theorem mvnFisherNorm_mvnOriginMatrix {S₀ R : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (hR : R ∈ Matrix.orthogonalGroup ι ℝ)
    (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherNorm S₀ (mvnAffineTangent (mvnOriginMatrix S₀ R) u) =
      mvnFisherNorm 1 u := by
  rw [mvnFisherNorm_def, mvnFisherNormSq_mvnOriginMatrix hS₀ hR, ← mvnFisherNorm_def]

end AffineInvariance

/-! ### Concrete bivariate (`Fin 2`) witnesses and Supplementary Section S.1 counterexample -/

/-- Counterexample on bivariate (`Fin 2`) positive-definite covariances to the uninverted canonical
target expression printed in Supplementary Section S.1 (`MVNgeodesics.tex`, line 646): both
components `(Rᵀ S₀^{-1/2} S₁⁻¹ (μ₁ - μ₀), Rᵀ S₀^{-1/2} S₁ S₀^{-1/2} R)` differ from the actual
canonical coordinates `mvnCanonicalCoord (mvnOriginTarget μ₀ S₀ R μ₁ S₁)`. -/
theorem exists_counterexample_supp_origin_canonical_target :
    ∃ (μ₀ μ₁ : EuclideanSpace ℝ (Fin 2)) (S₀ S₁ R : Matrix (Fin 2) (Fin 2) ℝ),
      S₀.PosDef ∧ S₁.PosDef ∧ R ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      (mvnCanonicalCoord (mvnOriginTarget μ₀ S₀ R μ₁ S₁)).1 ≠
        (Rᵀ * (CFC.sqrt S₀)⁻¹ * S₁⁻¹).toEuclideanLin (μ₁ - μ₀) ∧
      (mvnCanonicalCoord (mvnOriginTarget μ₀ S₀ R μ₁ S₁)).2 ≠
        Rᵀ * (CFC.sqrt S₀)⁻¹ * S₁ * (CFC.sqrt S₀)⁻¹ * R := by
  let μ₀ : EuclideanSpace ℝ (Fin 2) := 0
  let μ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  have hS₀ : S₀.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hS₁ : S₁.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hR : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    one_mem (Matrix.orthogonalGroup (Fin 2) ℝ)
  have hsqrt : CFC.sqrt S₀ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h2nn : 0 ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      (Matrix.PosDef.one.smul (by norm_num)).posSemidef.nonneg
    exact (CFC.sqrt_eq_iff S₀ ((2 : ℝ) • 1) hS₀.posSemidef.nonneg h2nn).mpr
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [S₀, sq])
  have hinvsqrt : (CFC.sqrt S₀)⁻¹ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hsqrt]
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hS₁inv : S₁⁻¹ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [S₁]
  refine ⟨μ₀, μ₁, S₀, S₁, 1, hS₀, hS₁, hR, ?_, ?_⟩
  · rw [mvnCanonicalCoord_mvnOriginTarget μ₀ hS₀ hR μ₁ hS₁, hinvsqrt, hsqrt, hS₁inv]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [μ₀, μ₁] at h0
    norm_num at h0
  · rw [mvnCanonicalCoord_mvnOriginTarget μ₀ hS₀ hR μ₁ hS₁, hinvsqrt, hsqrt, hS₁inv]
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [S₁] at h00
    norm_num at h00

/-- Concrete bivariate (`Fin 2`) witness with a non-diagonal positive-definite covariance matrix
`S₀ = ![![2, 1], ![1, 2]]`, nonzero mean shift `dμ`, and non-scalar symmetric covariance tangent
`dS`, simultaneously verifying positive definiteness, strict positivity of `mvnFisherNormSq`,
the score second-moment identity under `multivariateGaussian μ₀ S₀`, and exact origin-whitening
target reconstruction. -/
theorem exists_bivariate_mvnFisherMetric_witness :
    ∃ (μ₀ μ₁ dμ : EuclideanSpace ℝ (Fin 2)) (S₀ S₁ dS : Matrix (Fin 2) (Fin 2) ℝ),
      S₀ 0 1 ≠ 0 ∧ dμ ≠ 0 ∧ dS.IsSymm ∧ dS 0 1 ≠ 0 ∧ S₀.PosDef ∧ S₁.PosDef ∧
      0 < mvnFisherNormSq S₀ (dμ, dS) ∧
      (∫ x, (mvnScore μ₀ S₀ dμ dS x) ^ 2 ∂multivariateGaussian μ₀ S₀) =
        mvnFisherNormSq S₀ (dμ, dS) ∧
      mvnAffineParam (mvnOriginMatrix S₀ 1) μ₀ (mvnOriginTarget μ₀ S₀ 1 μ₁ S₁) =
        (μ₁, S₁) := by
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  let w' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -2]
  let μ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 2]
  let μ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, (3 : ℝ)]
  let dμ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := 1 + mvnOuter w' w'
  let dS : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![2, -1]]
  have hS₀_decomp : S₀ = 1 + mvnOuter w w := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [S₀, w]
  have hS₀ : S₀.PosDef := by
    rw [hS₀_decomp]; exact Matrix.PosDef.one.add_posSemidef (posSemidef_mvnOuter_self w)
  have hS₁ : S₁.PosDef := Matrix.PosDef.one.add_posSemidef (posSemidef_mvnOuter_self w')
  have hdS : dS.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdμ_ne : dμ ≠ 0 := fun h ↦ by
    have h0 : dμ 0 = 0 := by simp [h]
    norm_num [dμ] at h0
  have hpair_ne : ((dμ, dS) : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 :=
    fun h ↦ hdμ_ne (congrArg Prod.fst h)
  have hpos : 0 < mvnFisherNormSq S₀ (dμ, dS) :=
    lt_of_le_of_ne (mvnFisherNormSq_nonneg hS₀ hdS)
      (Ne.symm ((mvnFisherNormSq_eq_zero_iff hS₀ hdS).not.mpr hpair_ne))
  exact ⟨μ₀, μ₁, dμ, S₀, S₁, dS, by norm_num [S₀], hdμ_ne, hdS, by norm_num [dS], hS₀, hS₁,
    hpos, integral_mvnScore_sq_eq_mvnFisherNormSq μ₀ hS₀ (dμ, dS) hdS,
    mvnAffineParam_mvnOriginMatrix_target μ₀ hS₀
      (one_mem (Matrix.orthogonalGroup (Fin 2) ℝ)) μ₁ S₁⟩

end Papers.arxiv_2306_01278

end
