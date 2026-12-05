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

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.OddMoments

/-!
# The Fisher Information Metric of Multivariate Normal Distributions

This module formalizes the Fisher information geometry of the multivariate normal (MVN)
distribution family on `EuclideanSpace ℝ ι` with parameter pairs `(μ, S)` in
`EuclideanSpace ℝ ι × Matrix ι ι ℝ`, where `μ` is the mean vector and `S` is a positive-definite
covariance matrix.

Starting from the real Gaussian density `TauCeti.Probability.multivariateGaussianPDFReal` and the
Gaussian law `ProbabilityTheory.multivariateGaussian`, we establish the closed-form log-density,
prove that its directional derivative along any tangent vector `(dμ, dS)` with symmetric `dS`
equals the directional score `mvnScore`, and prove via Gaussian second, odd, and fourth mixed
moments that the Fisher information covariance of directional scores equals the Riemannian inner
product `mvnFisherInner` and squared line element `mvnFisherNormSq`. We also prove the whitened
Euclidean-plus-Frobenius norm representation, strict positive definiteness on symmetric covariance
tangents, and the Cauchy–Schwarz inequality.

## Main declarations

- `Papers.arxiv_2306_01278.mvnOuter`: rank-one outer product `x yᵀ` on `EuclideanSpace ℝ ι`,
  with transpose, trace, Euclidean linear action, multiplication, and bilinearity lemmas.
- `Papers.arxiv_2306_01278.mvnLogDensity`, `Papers.arxiv_2306_01278.mvnScore`,
  `Papers.arxiv_2306_01278.mvnLogDensity_eq`,
  `Papers.arxiv_2306_01278.hasDerivAt_mvnLogDensity`:
  log-density of the multivariate normal law and its directional derivative (`mvnScore`).
- `Papers.arxiv_2306_01278.mvnFisherInner`, `Papers.arxiv_2306_01278.mvnFisherNormSq`,
  `Papers.arxiv_2306_01278.mvnFisherNorm`: the Fisher information inner product, squared Fisher
  metric, and Fisher norm on tangent pairs `EuclideanSpace ℝ ι × Matrix ι ι ℝ`.
- `Papers.arxiv_2306_01278.integral_mvnScore_eq_zero`,
  `Papers.arxiv_2306_01278.integral_mvnScore_mul_eq_mvnFisherInner`,
  `Papers.arxiv_2306_01278.integral_mvnScore_sq_eq_mvnFisherNormSq`,
  `Papers.arxiv_2306_01278.integral_mvnScore_mean_mul_cov_eq_zero`: exact Fisher information
  expectation identities and mean–covariance block orthogonality under `multivariateGaussian μ S`.
- `Papers.arxiv_2306_01278.mvnFisherNormSq_eq_whitened_normSq`,
  `Papers.arxiv_2306_01278.mvnFisherNormSq_eq_zero_iff`,
  `Papers.arxiv_2306_01278.mvnFisherInner_sq_le`: whitened Frobenius norm representation,
  nondegeneracy, and Cauchy–Schwarz inequality.

## Source correspondence

- `MVNgeodesics.tex`:
  - MVN log-density, directional score, Fisher information matrix, and squared line element:
    `\label{metric}`, `\label{MVNmetric}` (lines 156–186, `arXiv:2306.01278v1`).
  - Fisher inner product on tangent pairs: `\label{MVNinnerproduct}` (lines 506–511) and
    `\label{suppalg:subfunctions1}` (`innerProduct`, lines 952–957, `arXiv:2306.01278v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01278

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix MatrixOrder RealInnerProductSpace Topology

/-! ### Rank-one outer product on `EuclideanSpace ℝ ι` -/

section OuterBasic

variable {ι : Type*}

/-- The rank-one outer product matrix `x yᵀ` of two Euclidean vectors `x, y : EuclideanSpace ℝ ι`,
with `(i, j)`-entry `x i * y j`. -/
def mvnOuter (x y : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.vecMulVec x.ofLp y.ofLp

/-- Defining formula for `mvnOuter` via `Matrix.vecMulVec`. -/
theorem mvnOuter_def (x y : EuclideanSpace ℝ ι) :
    mvnOuter x y = Matrix.vecMulVec x.ofLp y.ofLp := by rfl

@[simp, grind =]
theorem mvnOuter_apply (x y : EuclideanSpace ℝ ι) (i j : ι) :
    mvnOuter x y i j = x i * y j := by rfl

@[simp, grind =]
theorem mvnOuter_transpose (x y : EuclideanSpace ℝ ι) :
    (mvnOuter x y)ᵀ = mvnOuter y x := by
  ext i j; simp only [Matrix.transpose_apply, mvnOuter_apply, mul_comm]

/-- A self-outer-product `mvnOuter x x` is symmetric. -/
theorem isSymm_mvnOuter_self (x : EuclideanSpace ℝ ι) : (mvnOuter x x).IsSymm :=
  mvnOuter_transpose x x

/-- Over `ℝ`, `mvnOuter x x` is Hermitian. -/
theorem isHermitian_mvnOuter_self (x : EuclideanSpace ℝ ι) : (mvnOuter x x).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_mvnOuter_self x

@[simp, grind =]
theorem mvnOuter_zero_left (y : EuclideanSpace ℝ ι) : mvnOuter 0 y = 0 := by ext; simp

@[simp, grind =]
theorem mvnOuter_zero_right (x : EuclideanSpace ℝ ι) : mvnOuter x 0 = 0 := by ext; simp

@[simp, grind =]
theorem mvnOuter_add_left (x₁ x₂ y : EuclideanSpace ℝ ι) :
    mvnOuter (x₁ + x₂) y = mvnOuter x₁ y + mvnOuter x₂ y := by ext; simp [add_mul]

@[simp, grind =]
theorem mvnOuter_add_right (x y₁ y₂ : EuclideanSpace ℝ ι) :
    mvnOuter x (y₁ + y₂) = mvnOuter x y₁ + mvnOuter x y₂ := by ext; simp [mul_add]

@[simp, grind =]
theorem mvnOuter_smul_left (c : ℝ) (x y : EuclideanSpace ℝ ι) :
    mvnOuter (c • x) y = c • mvnOuter x y := by ext; simp [mul_assoc]

@[simp, grind =]
theorem mvnOuter_smul_right (c : ℝ) (x y : EuclideanSpace ℝ ι) :
    mvnOuter x (c • y) = c • mvnOuter x y := by ext; simp [mul_left_comm]

@[simp, grind =]
theorem mvnOuter_neg_left (x y : EuclideanSpace ℝ ι) : mvnOuter (-x) y = -mvnOuter x y := by
  ext; simp

@[simp, grind =]
theorem mvnOuter_neg_right (x y : EuclideanSpace ℝ ι) : mvnOuter x (-y) = -mvnOuter x y := by
  ext; simp

end OuterBasic

/-- Every self-outer-product `mvnOuter x x` is positive semidefinite. -/
theorem posSemidef_mvnOuter_self {ι : Type*} [Finite ι] (x : EuclideanSpace ℝ ι) :
    (mvnOuter x x).PosSemidef := by
  let _ := Fintype.ofFinite ι
  simpa only [mvnOuter, star_trivial] using Matrix.posSemidef_vecMulVec_self_star x.ofLp

@[simp, grind =]
theorem trace_mvnOuter {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    (mvnOuter x y).trace = ⟪x, y⟫ := by
  simp [Matrix.trace, PiLp.inner_apply, mul_comm]

section OuterFintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp, grind =]
theorem toEuclideanLin_mvnOuter (x y z : EuclideanSpace ℝ ι) :
    (mvnOuter x y).toEuclideanLin z = ⟪y, z⟫ • x := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mvnOuter_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

@[simp, grind =]
theorem mul_mvnOuter (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    A * mvnOuter x y = mvnOuter (A.toEuclideanLin x) y := by
  ext i j
  simp only [Matrix.mul_apply, mvnOuter_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, mul_assoc]

@[simp, grind =]
theorem mvnOuter_mul (x y : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) :
    mvnOuter x y * A = mvnOuter x (Aᵀ.toEuclideanLin y) := by
  ext i j
  simp only [Matrix.mul_apply, mvnOuter_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The trace of `A * mvnOuter x y` equals the Euclidean inner product `⟪y, A.toEuclideanLin x⟫`. -/
theorem trace_mul_mvnOuter (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    (A * mvnOuter x y).trace = ⟪y, A.toEuclideanLin x⟫ := by
  rw [mul_mvnOuter, trace_mvnOuter, real_inner_comm]

end OuterFintype

/-! ### Private matrix square-root and Gaussian moment helpers -/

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

private lemma inv_cfcSqrt_mul_self {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹ := by
  rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]

private lemma mul_transpose_of_mem_orthogonal {R : Matrix ι ι ℝ}
    (hR : R ∈ Matrix.orthogonalGroup ι ℝ) : R * Rᵀ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff).mp hR

private lemma transpose_mul_of_mem_orthogonal {R : Matrix ι ι ℝ}
    (hR : R ∈ Matrix.orthogonalGroup ι ℝ) : Rᵀ * R = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff').mp hR

private lemma inner_toEuclideanLin_eq_sum (A : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    ⟪z, A.toEuclideanLin z⟫ = ∑ i, ∑ j, A i j * (z i * z j) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrable_four_sub (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i j k l : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
      (x i - μ i) * (x j - μ j) * (x k - μ k) * (x l - μ l))
      (multivariateGaussian μ S) := by
  have h := IsGaussian.integrable_prod_clm (multivariateGaussian μ S)
    (Finset.univ : Finset (Fin 4))
    ![EuclideanSpace.proj i, EuclideanSpace.proj j, EuclideanSpace.proj k, EuclideanSpace.proj l]
    ![-μ i, -μ j, -μ k, -μ l]
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    mul_one, EuclideanSpace.coe_proj, sub_eq_add_neg]
  ring

private lemma memLp_two_quad_sub (μ : EuclideanSpace ℝ ι) (S A : Matrix ι ι ℝ) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, A.toEuclideanLin (x - μ)⟫) 2
      (multivariateGaussian μ S) := by
  have hexp : (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, A.toEuclideanLin (x - μ)⟫) =
      fun x ↦ ∑ i, ∑ j, A i j * ((x i - μ i) * (x j - μ j)) := by
    ext x
    simpa only [PiLp.sub_apply] using inner_toEuclideanLin_eq_sum A (x - μ)
  rw [hexp]
  refine memLp_finsetSum Finset.univ
    (f := fun i (x : EuclideanSpace ℝ ι) ↦ ∑ j, A i j * ((x i - μ i) * (x j - μ j))) fun i _ ↦ ?_
  refine memLp_finsetSum Finset.univ
    (f := fun j (x : EuclideanSpace ℝ ι) ↦ A i j * ((x i - μ i) * (x j - μ j))) fun j _ ↦ ?_
  have hmul : MemLp (fun x : EuclideanSpace ℝ ι ↦ (x i - μ i) * (x j - μ j)) 2
      (multivariateGaussian μ S) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr <|
      (integrable_four_sub μ S i j i j).congr (ae_of_all _ fun x ↦ by ring)
  exact hmul.const_mul (A i j)

private lemma integral_quad_sub (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (A : Matrix ι ι ℝ) :
    ∫ x, ⟪x - μ, A.toEuclideanLin (x - μ)⟫ ∂multivariateGaussian μ S = (A * S).trace := by
  have h := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
    (multivariateGaussian μ S) IsGaussian.memLp_two_id A
  rw [integral_id_multivariateGaussian, TauCeti.Probability.covMatrix_multivariateGaussian μ hS]
    at h
  simpa only [real_inner_comm] using h

end PrivateHelpers

/-! ### Multivariate normal log-density and directional score -/

private lemma hasDerivAt_spectral_surrogate {ι : Type*} [Fintype ι] (c₀ l₀ : ℝ) (a z w : ι → ℝ) :
    HasDerivAt (fun ε : ℝ ↦ c₀ - (1 / 2 : ℝ) * (l₀ + ∑ i, Real.log (1 + ε * a i)) -
        (1 / 2 : ℝ) * ∑ i, (z i - ε * w i) ^ 2 * (1 + ε * a i)⁻¹)
      (-(1 / 2 : ℝ) * (∑ i, a i) -
        (1 / 2 : ℝ) * (∑ i, (-2 * z i * w i - a i * (z i) ^ 2))) 0 := by
  have hsum_log : HasDerivAt (fun ε : ℝ ↦ ∑ i, Real.log (1 + ε * a i)) (∑ i, a i) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ by
      have hlin : HasDerivAt (fun ε : ℝ ↦ 1 + ε * a i) (a i) 0 := by
        have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
          ((hasDerivAt_id (0 : ℝ)).mul_const (a i))
        rwa [one_mul, zero_add] at h
      have hlog := hlin.log (by norm_num)
      rwa [zero_mul, add_zero, div_one] at hlog
  have hderiv_log : HasDerivAt (fun ε : ℝ ↦ l₀ + ∑ i, Real.log (1 + ε * a i)) (∑ i, a i) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) l₀).add hsum_log
    rwa [zero_add] at h
  have hderiv_quad : HasDerivAt (fun ε : ℝ ↦ ∑ i, (z i - ε * w i) ^ 2 * (1 + ε * a i)⁻¹)
      (∑ i, (-2 * z i * w i - a i * (z i) ^ 2)) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ by
      have hsub : HasDerivAt (fun ε : ℝ ↦ z i - ε * w i) (-w i) 0 := by
        have h := (hasDerivAt_const (0 : ℝ) (z i)).sub
          ((hasDerivAt_id (0 : ℝ)).mul_const (w i))
        rwa [one_mul, zero_sub] at h
      have hpow : HasDerivAt (fun ε : ℝ ↦ (z i - ε * w i) ^ 2) (-2 * z i * w i) 0 := by
        have h := hsub.fun_pow 2
        convert h using 1; ring
      have hlin : HasDerivAt (fun ε : ℝ ↦ 1 + ε * a i) (a i) 0 := by
        have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
          ((hasDerivAt_id (0 : ℝ)).mul_const (a i))
        rwa [one_mul, zero_add] at h
      have hinv : HasDerivAt (fun ε : ℝ ↦ (1 + ε * a i)⁻¹) (-a i) 0 := by
        have h := (hasDerivAt_inv (by norm_num : (1 + (0 : ℝ) * a i) ≠ 0)).comp (0 : ℝ) hlin
        rw [show -((1 + (0 : ℝ) * a i) ^ 2)⁻¹ * a i = -a i by ring] at h
        exact h
      have hmul := hpow.fun_mul hinv
      convert hmul using 1; ring
  have h := ((hasDerivAt_const (0 : ℝ) c₀).sub (hderiv_log.const_mul (1 / 2 : ℝ))).sub
    (hderiv_quad.const_mul (1 / 2 : ℝ))
  convert h using 1; ring

section LogDensityAndScore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The log-density `log f(x; μ, S)` of the multivariate Gaussian density
`TauCeti.Probability.multivariateGaussianPDFReal μ S x`. -/
def mvnLogDensity (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ S x)

/-- Defining formula for `mvnLogDensity`. -/
theorem mvnLogDensity_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    mvnLogDensity μ S x =
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ S x) := by rfl

/-- Explicit quadratic-plus-log-determinant formula for the multivariate normal log-density when
the covariance matrix `S` is positive definite:
`mvnLogDensity μ S x = -(d / 2) log(2π) - (1 / 2) log(det S) - (1 / 2) ⟪x - μ, S⁻¹ (x - μ)⟫`. -/
theorem mvnLogDensity_eq {S : Matrix ι ι ℝ} (hS : S.PosDef) (μ x : EuclideanSpace ℝ ι) :
    mvnLogDensity μ S x =
      -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * Real.log S.det -
        (1 / 2 : ℝ) * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hdet : 0 < S.det := hS.det_pos
  rw [mvnLogDensity_def, congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def μ S) x]
  have hp1 : 0 < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) := Real.rpow_pos_of_pos h2pi _
  have hp2 : 0 < S.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hdet _
  have hp3 : 0 < Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2) := Real.exp_pos _
  rw [Real.log_mul (mul_pos hp1 hp2).ne' hp3.ne', Real.log_mul hp1.ne' hp2.ne',
    Real.log_rpow h2pi, Real.log_rpow hdet, Real.log_exp]
  ring

/-- The directional score `(d/dε)|_{ε=0} log f(x; μ + ε dμ, S + ε dS)` of the multivariate normal
family at `(μ, S)` along a mean perturbation `dμ` and covariance perturbation `dS`. -/
def mvnScore (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (dμ : EuclideanSpace ℝ ι) (dS : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ⟪x - μ, S⁻¹.toEuclideanLin dμ⟫ +
    (1 / 2 : ℝ) * (⟪x - μ, (S⁻¹ * dS * S⁻¹).toEuclideanLin (x - μ)⟫ - (S⁻¹ * dS).trace)

/-- Defining formula for `mvnScore`. -/
theorem mvnScore_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (dμ : EuclideanSpace ℝ ι) (dS : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    mvnScore μ S dμ dS x =
      ⟪x - μ, S⁻¹.toEuclideanLin dμ⟫ +
        (1 / 2 : ℝ) * (⟪x - μ, (S⁻¹ * dS * S⁻¹).toEuclideanLin (x - μ)⟫ - (S⁻¹ * dS).trace) := by
  rfl

@[simp, grind =]
theorem mvnScore_zero_right (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (dμ x : EuclideanSpace ℝ ι) :
    mvnScore μ S dμ 0 x = ⟪x - μ, S⁻¹.toEuclideanLin dμ⟫ := by simp [mvnScore]

@[simp, grind =]
theorem mvnScore_zero_left (μ : EuclideanSpace ℝ ι) (S dS : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    mvnScore μ S 0 dS x =
      (1 / 2 : ℝ) * (⟪x - μ, (S⁻¹ * dS * S⁻¹).toEuclideanLin (x - μ)⟫ - (S⁻¹ * dS).trace) := by
  simp [mvnScore]

/-- Decomposition of `mvnScore` into its mean-perturbation and covariance-perturbation scores. -/
theorem mvnScore_eq_add (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (dμ : EuclideanSpace ℝ ι) (dS : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    mvnScore μ S dμ dS x = mvnScore μ S dμ 0 x + mvnScore μ S 0 dS x := by simp [mvnScore]

private lemma memLp_two_mvnScore (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (dμ : EuclideanSpace ℝ ι) (dS : Matrix ι ι ℝ) :
    MemLp (mvnScore μ S dμ dS) 2 (multivariateGaussian μ S) := by
  have hlin : MemLp (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, S⁻¹.toEuclideanLin dμ⟫) 2
      (multivariateGaussian μ S) := by
    have heq : (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, S⁻¹.toEuclideanLin dμ⟫) =
        fun x ↦ (innerSL ℝ (S⁻¹.toEuclideanLin dμ)) x - ⟪μ, S⁻¹.toEuclideanLin dμ⟫ := by
      ext x; simp [inner_sub_left, real_inner_comm]
    rw [heq]
    exact (IsGaussian.memLp_dual (multivariateGaussian μ S) _ 2 (by simp)).sub (memLp_const _)
  exact hlin.add (((memLp_two_quad_sub μ S _).sub (memLp_const _)).const_mul _)

/-- Genuine directional derivative of the multivariate normal log-density: for positive-definite
`S` and symmetric covariance tangent `dS`, `ε ↦ mvnLogDensity (μ + ε • dμ) (S + ε • dS) x` has
derivative `mvnScore μ S dμ dS x` at `ε = 0`. -/
theorem hasDerivAt_mvnLogDensity {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (μ dμ x : EuclideanSpace ℝ ι) {dS : Matrix ι ι ℝ} (hdS : dS.IsSymm) :
    HasDerivAt (fun ε : ℝ ↦ mvnLogDensity (μ + ε • dμ) (S + ε • dS) x)
      (mvnScore μ S dμ dS x) 0 := by
  let C : Matrix ι ι ℝ := CFC.sqrt S
  let W : Matrix ι ι ℝ := C⁻¹
  have hCC : C * C = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hCt : Cᵀ = C := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hWsymm : W.IsSymm := isSymm_inv_cfcSqrt S
  have hCW : C * W = 1 := cfcSqrt_mul_inv hS
  have hWC : W * C = 1 := inv_cfcSqrt_mul hS
  have hWW : W * W = S⁻¹ := inv_cfcSqrt_mul_self hS
  let A : Matrix ι ι ℝ := W * dS * W
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [A, Matrix.transpose_mul, hWsymm.eq, hdS.eq, Matrix.mul_assoc]
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let a : ι → ℝ := hA.eigenvalues
  have hUUt : U * Uᵀ = 1 := mul_transpose_of_mem_orthogonal hA.eigenvectorUnitary.prop
  have hAspec : A = U * Matrix.diagonal a * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, U, a] using
      hA.spectral_theorem
  let M : Matrix ι ι ℝ := C * U
  let K : Matrix ι ι ℝ := Uᵀ * W
  have hMt : Mᵀ = Uᵀ * C := by simp [M, Matrix.transpose_mul, hCt]
  have hKt : Kᵀ = W * U := by simp [K, Matrix.transpose_mul, hWsymm.eq]
  have hMK : M * K = 1 := by
    calc C * U * (Uᵀ * W) = C * (U * Uᵀ) * W := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hUUt, mul_one, hCW]
  have hMtKt : Mᵀ * Kᵀ = 1 := by
    have hKM : K * M = 1 := by
      calc Uᵀ * W * (C * U) = Uᵀ * (W * C) * U := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hWC, mul_one, transpose_mul_of_mem_orthogonal hA.eigenvectorUnitary.prop]
    rw [← Matrix.transpose_mul, hKM, Matrix.transpose_one]
  have hMunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr <|
    IsUnit.of_mul_eq_one K.det (by simpa [Matrix.det_mul] using congrArg Matrix.det hMK)
  have hMdet_sq : M.det * M.det = S.det := by
    have hUdet : U.det * U.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hUUt
    have hCdet : C.det * C.det = S.det := by simpa [Matrix.det_mul] using congrArg Matrix.det hCC
    calc M.det * M.det = (C.det * C.det) * (U.det * U.det) := by simp [M, Matrix.det_mul]; ring
      _ = S.det := by rw [hCdet, hUdet, mul_one]
  have hpencil (ε : ℝ) : S + ε • dS = M * Matrix.diagonal (fun i ↦ 1 + ε * a i) * Mᵀ := by
    have hdS_eq : dS = C * A * C := by
      calc dS = (C * W) * dS * (W * C) := by rw [hCW, hWC, one_mul, mul_one]
        _ = C * A * C := by simp [A, Matrix.mul_assoc]
    have hdiag : Matrix.diagonal (fun i ↦ 1 + ε * a i) = 1 + ε • Matrix.diagonal a := by
      ext i j; by_cases hij : i = j; · subst hij; simp
      · simp [hij]
    have h1 : (1 : Matrix ι ι ℝ) = U * 1 * Uᵀ := by rw [mul_one, hUUt]
    calc S + ε • dS = C * (1 + ε • A) * C := by
          rw [← hCC, hdS_eq]; simp [Matrix.mul_add, Matrix.add_mul]
      _ = C * (U * (1 + ε • Matrix.diagonal a) * Uᵀ) * C := by
          rw [hAspec]; nth_rw 1 [h1]; simp [Matrix.mul_add, Matrix.add_mul]
      _ = M * Matrix.diagonal (fun i ↦ 1 + ε * a i) * Mᵀ := by
          rw [hdiag, hMt]; simp [M, Matrix.mul_assoc]
  let z₀ : EuclideanSpace ℝ ι := K.toEuclideanLin (x - μ)
  let w₀ : EuclideanSpace ℝ ι := K.toEuclideanLin dμ
  have hev_pos : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i : ι, 0 < 1 + ε * a i :=
    eventually_all.mpr fun i ↦
      ((by fun_prop : Continuous fun ε : ℝ ↦ 1 + ε * a i).tendsto 0).eventually
        (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 + 0 * a i))
  have heq : (fun ε : ℝ ↦ mvnLogDensity (μ + ε • dμ) (S + ε • dS) x) =ᶠ[𝓝 0]
      fun ε ↦ -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * (Real.log S.det + ∑ i, Real.log (1 + ε * a i)) -
        (1 / 2 : ℝ) * ∑ i, (z₀ i - ε * w₀ i) ^ 2 * (1 + ε * a i)⁻¹ := by
    filter_upwards [hev_pos] with ε hε
    let D : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ 1 + ε * a i)
    let Dinv : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ (1 + ε * a i)⁻¹)
    have hSε_pd : (S + ε • dS).PosDef := by
      rw [hpencil ε, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
      exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hMunit).mpr (Matrix.PosDef.diagonal hε)
    have hDDinv : D * Dinv = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [D, Dinv, (hε i).ne']
      · simp [D, Dinv, hij]
    have hSε_inv : (S + ε • dS)⁻¹ = Kᵀ * Dinv * K := Matrix.inv_eq_right_inv <| by
      rw [hpencil ε]
      calc (M * D * Mᵀ) * (Kᵀ * Dinv * K)
        _ = M * (D * ((Mᵀ * Kᵀ) * Dinv)) * K := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hMtKt, one_mul, hDDinv, mul_one, hMK]
    have hlog_det : Real.log (S + ε • dS).det =
        Real.log S.det + ∑ i, Real.log (1 + ε * a i) := by
      have hdet_eq : (S + ε • dS).det = S.det * ∏ i, (1 + ε * a i) := by
        rw [hpencil ε, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
          ← hMdet_sq]
        ring
      rw [hdet_eq, Real.log_mul hS.det_pos.ne' (Finset.prod_pos fun i _ ↦ hε i).ne',
        Real.log_prod fun i _ ↦ (hε i).ne']
    have hquad : ⟪x - (μ + ε • dμ), (S + ε • dS)⁻¹.toEuclideanLin (x - (μ + ε • dμ))⟫ =
        ∑ i, (z₀ i - ε * w₀ i) ^ 2 * (1 + ε * a i)⁻¹ := by
      rw [hSε_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial K,
        ← Matrix.inner_toEuclideanLin_toEuclideanLin K Dinv,
        show K.toEuclideanLin (x - (μ + ε • dμ)) = z₀ - ε • w₀ by
          rw [show x - (μ + ε • dμ) = (x - μ) - ε • dμ by abel, map_sub, map_smul]]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Dinv, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [mvnLogDensity_eq hSε_pd, hlog_det, hquad]
  have htr_eq : (∑ i, a i) = (S⁻¹ * dS).trace := by
    have htrA : A.trace = ∑ i, a i := by simpa [a] using hA.trace_eq_sum_eigenvalues
    rw [← htrA, show A = W * dS * W from rfl, Matrix.trace_mul_cycle, hWW]
  have hlin_inner : (∑ i, z₀ i * w₀ i) = ⟪x - μ, S⁻¹.toEuclideanLin dμ⟫ := by
    have hKtK : Kᵀ * K = S⁻¹ := by
      calc Kᵀ * K = W * (U * Uᵀ) * W := by rw [hKt]; simp [K, Matrix.mul_assoc]
        _ = S⁻¹ := by rw [hUUt, mul_one, hWW]
    calc (∑ i, z₀ i * w₀ i) = ⟪K.toEuclideanLin (x - μ), K.toEuclideanLin dμ⟫ := by
          simp [z₀, w₀, PiLp.inner_apply, mul_comm]
      _ = ⟪x - μ, S⁻¹.toEuclideanLin dμ⟫ := by
          rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            Matrix.conjTranspose_eq_transpose_of_trivial]
          simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hKtK]
  have hquad_inner : (∑ i, a i * (z₀ i) ^ 2) =
      ⟪x - μ, (S⁻¹ * dS * S⁻¹).toEuclideanLin (x - μ)⟫ := by
    have hKtDK : Kᵀ * Matrix.diagonal a * K = S⁻¹ * dS * S⁻¹ := by
      calc Kᵀ * Matrix.diagonal a * K
        _ = W * (U * Matrix.diagonal a * Uᵀ) * W := by rw [hKt]; simp [K, Matrix.mul_assoc]
        _ = (W * W) * dS * (W * W) := by rw [← hAspec]; simp [A, Matrix.mul_assoc]
        _ = S⁻¹ * dS * S⁻¹ := by rw [hWW]
    calc (∑ i, a i * (z₀ i) ^ 2) = ⟪z₀, (Matrix.diagonal a).toEuclideanLin z₀⟫ := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
            Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ⟪x - μ, (S⁻¹ * dS * S⁻¹).toEuclideanLin (x - μ)⟫ := by
          rw [← hKtDK, ← Matrix.conjTranspose_eq_transpose_of_trivial K,
            ← Matrix.inner_toEuclideanLin_toEuclideanLin K (Matrix.diagonal a)]
  have hg := hasDerivAt_spectral_surrogate
    (-(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi)) (Real.log S.det) a z₀.ofLp w₀.ofLp
  have hval_eq : -(1 / 2 : ℝ) * (∑ i, a i) -
        (1 / 2 : ℝ) * (∑ i, (-2 * z₀ i * w₀ i - a i * (z₀ i) ^ 2)) =
      mvnScore μ S dμ dS x := by
    have hsplit : (∑ i, (-2 * z₀ i * w₀ i - a i * (z₀ i) ^ 2)) =
        -2 * (∑ i, z₀ i * w₀ i) - ∑ i, a i * (z₀ i) ^ 2 := by
      simp [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]
    rw [hsplit, htr_eq, hlin_inner, hquad_inner, mvnScore_def]; ring
  rw [← hval_eq]
  exact hg.congr_of_eventuallyEq heq

end LogDensityAndScore

/-! ### Fisher inner product, squared Fisher metric, and score expectations -/

section FisherMetric

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Fisher information inner product on MVN tangent pairs
`u, v : EuclideanSpace ℝ ι × Matrix ι ι ℝ` at covariance parameter `S`:
`⟨u, v⟩_S = ⟪u.1, S⁻¹ v.1⟫ + (1 / 2) tr(S⁻¹ u.2 S⁻¹ v.2)`. -/
def mvnFisherInner (S : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι × Matrix ι ι ℝ) : ℝ :=
  ⟪u.1, S⁻¹.toEuclideanLin v.1⟫ + (1 / 2 : ℝ) * (S⁻¹ * u.2 * S⁻¹ * v.2).trace

/-- The squared Fisher information metric `ds² = ⟨u, u⟩_S` at covariance parameter `S`. -/
def mvnFisherNormSq (S : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) : ℝ :=
  mvnFisherInner S u u

/-- The Fisher information norm `√(mvnFisherNormSq S u)` at covariance parameter `S`. -/
def mvnFisherNorm (S : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) : ℝ :=
  Real.sqrt (mvnFisherNormSq S u)

/-- Defining formula for `mvnFisherInner`. -/
theorem mvnFisherInner_def (S : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherInner S u v =
      ⟪u.1, S⁻¹.toEuclideanLin v.1⟫ + (1 / 2 : ℝ) * (S⁻¹ * u.2 * S⁻¹ * v.2).trace := by rfl

/-- Defining formula for `mvnFisherNormSq`. -/
theorem mvnFisherNormSq_def (S : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherNormSq S u = mvnFisherInner S u u := by rfl

/-- Defining formula for `mvnFisherNorm`. -/
theorem mvnFisherNorm_def (S : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherNorm S u = Real.sqrt (mvnFisherNormSq S u) := by rfl

@[simp, grind =]
theorem mvnFisherInner_one (u v : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherInner 1 u v = ⟪u.1, v.1⟫ + (1 / 2 : ℝ) * (u.2 * v.2).trace := by
  simp [mvnFisherInner]

@[simp, grind =]
theorem mvnFisherNormSq_one (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherNormSq 1 u = ‖u.1‖ ^ 2 + (1 / 2 : ℝ) * (u.2 * u.2).trace := by
  simp [mvnFisherNormSq]

@[simp, grind =]
theorem mvnFisherInner_zero_left (S : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherInner S 0 v = 0 := by simp [mvnFisherInner]

@[simp, grind =]
theorem mvnFisherInner_zero_right (S : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherInner S u 0 = 0 := by simp [mvnFisherInner]

@[simp, grind =]
theorem mvnFisherNormSq_zero (S : Matrix ι ι ℝ) : mvnFisherNormSq S 0 = 0 := by
  simp [mvnFisherNormSq]

@[simp, grind =]
theorem mvnFisherNorm_zero (S : Matrix ι ι ℝ) : mvnFisherNorm S 0 = 0 := by
  simp [mvnFisherNorm]

/-- When `S` is symmetric, `mvnFisherInner S` is symmetric in its two tangent arguments. -/
theorem mvnFisherInner_comm {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (u v : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherInner S u v = mvnFisherInner S v u := by
  have hSinv : (S⁻¹)ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS.eq]
  have h1 : ⟪u.1, S⁻¹.toEuclideanLin v.1⟫ = ⟪v.1, S⁻¹.toEuclideanLin u.1⟫ := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hSinv, real_inner_comm]
  simp only [mvnFisherInner_def, h1]
  rw [show S⁻¹ * u.2 * S⁻¹ * v.2 = (S⁻¹ * u.2) * (S⁻¹ * v.2) by simp [Matrix.mul_assoc],
    Matrix.trace_mul_comm, show (S⁻¹ * v.2) * (S⁻¹ * u.2) = S⁻¹ * v.2 * S⁻¹ * u.2 by
      simp [Matrix.mul_assoc]]

/-- Left additivity of `mvnFisherInner`. -/
theorem mvnFisherInner_add_left (S : Matrix ι ι ℝ)
    (u₁ u₂ v : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherInner S (u₁ + u₂) v = mvnFisherInner S u₁ v + mvnFisherInner S u₂ v := by
  simp only [mvnFisherInner_def, Prod.fst_add, Prod.snd_add, inner_add_left,
    Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]; ring

/-- Right additivity of `mvnFisherInner`. -/
theorem mvnFisherInner_add_right (S : Matrix ι ι ℝ)
    (u v₁ v₂ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherInner S u (v₁ + v₂) = mvnFisherInner S u v₁ + mvnFisherInner S u v₂ := by
  simp only [mvnFisherInner_def, Prod.fst_add, Prod.snd_add, map_add, inner_add_right,
    Matrix.mul_add, Matrix.trace_add]; ring

/-- Left scalar linearity of `mvnFisherInner`. -/
theorem mvnFisherInner_smul_left (S : Matrix ι ι ℝ) (c : ℝ)
    (u v : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherInner S (c • u) v = c * mvnFisherInner S u v := by
  simp only [mvnFisherInner_def, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring

/-- Right scalar linearity of `mvnFisherInner`. -/
theorem mvnFisherInner_smul_right (S : Matrix ι ι ℝ) (c : ℝ)
    (u v : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherInner S u (c • v) = c * mvnFisherInner S u v := by
  simp only [mvnFisherInner_def, Prod.smul_fst, Prod.smul_snd, map_smul, real_inner_smul_right,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring

/-- Left negation law for `mvnFisherInner`. -/
theorem mvnFisherInner_neg_left (S : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherInner S (-u) v = -mvnFisherInner S u v := by
  simpa using mvnFisherInner_smul_left S (-1) u v

/-- Right negation law for `mvnFisherInner`. -/
theorem mvnFisherInner_neg_right (S : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherInner S u (-v) = -mvnFisherInner S u v := by
  simpa using mvnFisherInner_smul_right S (-1) u v

/-- Left subtraction law for `mvnFisherInner`. -/
theorem mvnFisherInner_sub_left (S : Matrix ι ι ℝ)
    (u₁ u₂ v : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherInner S (u₁ - u₂) v = mvnFisherInner S u₁ v - mvnFisherInner S u₂ v := by
  rw [sub_eq_add_neg, mvnFisherInner_add_left, mvnFisherInner_neg_left, sub_eq_add_neg]

/-- Right subtraction law for `mvnFisherInner`. -/
theorem mvnFisherInner_sub_right (S : Matrix ι ι ℝ)
    (u v₁ v₂ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherInner S u (v₁ - v₂) = mvnFisherInner S u v₁ - mvnFisherInner S u v₂ := by
  rw [sub_eq_add_neg, mvnFisherInner_add_right, mvnFisherInner_neg_right, sub_eq_add_neg]

/-- Quadratic homogeneity of `mvnFisherNormSq` under scalar multiplication. -/
theorem mvnFisherNormSq_smul (S : Matrix ι ι ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherNormSq S (c • u) = c ^ 2 * mvnFisherNormSq S u := by
  rw [mvnFisherNormSq_def, mvnFisherInner_smul_left, mvnFisherInner_smul_right,
    ← mvnFisherNormSq_def]; ring

/-- Positive homogeneity of `mvnFisherNorm` under scalar multiplication. -/
theorem mvnFisherNorm_smul (S : Matrix ι ι ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnFisherNorm S (c • u) = |c| * mvnFisherNorm S u := by
  rw [mvnFisherNorm_def, mvnFisherNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← mvnFisherNorm_def]

/-- Block orthogonality of pure mean tangents `(dμ, 0)` and pure covariance tangents `(0, dS)`
under `mvnFisherInner`. -/
theorem mvnFisherInner_orthogonal_blocks (S : Matrix ι ι ℝ)
    (dμ : EuclideanSpace ℝ ι) (dS : Matrix ι ι ℝ) :
    mvnFisherInner S (dμ, 0) (0, dS) = 0 := by simp [mvnFisherInner]

/-- Mahalanobis specialization: for a pure mean shift `(dμ, 0)`, the squared Fisher metric reduces
to the precision-weighted quadratic form `⟪dμ, S⁻¹.toEuclideanLin dμ⟫`. -/
theorem mvnFisherNormSq_mean_only (S : Matrix ι ι ℝ) (dμ : EuclideanSpace ℝ ι) :
    mvnFisherNormSq S (dμ, 0) = ⟪dμ, S⁻¹.toEuclideanLin dμ⟫ := by
  simp [mvnFisherNormSq, mvnFisherInner]

/-- First Bartlett identity for the multivariate normal directional score: for positive-definite
`S`, the expectation of `mvnScore μ S u.1 u.2` under `multivariateGaussian μ S` vanishes. -/
theorem integral_mvnScore_eq_zero (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    ∫ x, mvnScore μ S u.1 u.2 x ∂multivariateGaussian μ S = 0 := by
  have hmean : ∫ x, mvnScore μ S u.1 0 x ∂multivariateGaussian μ S = 0 := by
    have hf : Function.Odd (fun z : EuclideanSpace ℝ ι ↦ ⟪z, S⁻¹.toEuclideanLin u.1⟫) :=
      fun z ↦ by simp [inner_neg_left]
    have h0 := IsGaussian.integral_comp_sub_eq_zero_of_odd (multivariateGaussian μ S) hf
    simpa only [integral_id_multivariateGaussian', mvnScore_zero_right] using h0
  have hcov : ∫ x, mvnScore μ S 0 u.2 x ∂multivariateGaussian μ S = 0 := by
    have hq : Integrable (fun x : EuclideanSpace ℝ ι ↦
        ⟪x - μ, (S⁻¹ * u.2 * S⁻¹).toEuclideanLin (x - μ)⟫) (multivariateGaussian μ S) :=
      (memLp_two_quad_sub μ S _).integrable one_le_two
    simp_rw [mvnScore_zero_left]
    rw [integral_const_mul, integral_sub hq (integrable_const _),
      integral_quad_sub μ hS.posSemidef, integral_const]
    have hSdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
    rw [Matrix.mul_assoc (S⁻¹ * u.2) S⁻¹ S, Matrix.nonsing_inv_mul _ hSdet, mul_one]
    simp
  simp_rw [mvnScore_eq_add μ S u.1 u.2]
  rw [integral_add ((memLp_two_mvnScore μ S u.1 0).integrable one_le_two)
    ((memLp_two_mvnScore μ S 0 u.2).integrable one_le_two), hmean, hcov, add_zero]

/-- Block-diagonality of the MVN Fisher information matrix: the score of any pure mean tangent
`(dμ, 0)` and the score of any pure covariance tangent `(0, dS)` have zero expectation product
under `multivariateGaussian μ S`. -/
theorem integral_mvnScore_mean_mul_cov_eq_zero (μ dμ : EuclideanSpace ℝ ι)
    (S dS : Matrix ι ι ℝ) :
    ∫ x, mvnScore μ S dμ 0 x * mvnScore μ S 0 dS x ∂multivariateGaussian μ S = 0 := by
  let f : EuclideanSpace ℝ ι → ℝ := fun z ↦
    ⟪z, S⁻¹.toEuclideanLin dμ⟫ *
      ((1 / 2 : ℝ) * (⟪z, (S⁻¹ * dS * S⁻¹).toEuclideanLin z⟫ - (S⁻¹ * dS).trace))
  have hf : Function.Odd f := fun z ↦ by
    simp only [f, map_neg, inner_neg_left, inner_neg_right, neg_neg, neg_mul]
  have h0 := IsGaussian.integral_comp_sub_eq_zero_of_odd (multivariateGaussian μ S) hf
  simpa only [f, integral_id_multivariateGaussian', mvnScore_zero_right, mvnScore_zero_left]
    using h0

private lemma integral_quad_mul_quad_sub (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {A B : Matrix ι ι ℝ} (hAsymm : A.IsSymm) (hBsymm : B.IsSymm) :
    ∫ x, ⟪x - μ, A.toEuclideanLin (x - μ)⟫ * ⟪x - μ, B.toEuclideanLin (x - μ)⟫
      ∂multivariateGaussian μ S =
        (A * S).trace * (B * S).trace + 2 * (A * S * B * S).trace := by
  have hSsymm : S.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.isHermitian
  have hexp_qq (x : EuclideanSpace ℝ ι) :
      ⟪x - μ, A.toEuclideanLin (x - μ)⟫ * ⟪x - μ, B.toEuclideanLin (x - μ)⟫ =
        ∑ i, ∑ j, ∑ k, ∑ l, (A i j * B k l) *
          ((x i - μ i) * (x j - μ j) * (x k - μ k) * (x l - μ l)) := by
    rw [inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum]
    simp only [PiLp.sub_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexp_qq]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      (integrable_four_sub μ S i j k l).const_mul _]
  have h4 : (∑ i, ∫ x, (∑ j, ∑ k, ∑ l, (A i j * B k l) *
        ((x i - μ i) * (x j - μ j) * (x k - μ k) * (x l - μ l)))
      ∂multivariateGaussian μ S) =
      ∑ i, ∑ j, ∑ k, ∑ l, (A i j * B k l) *
        (S i j * S k l + S i k * S j l + S i l * S j k) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦ (integrable_four_sub μ S i j k l).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      (integrable_four_sub μ S i j k l).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ (integrable_four_sub μ S i j k l).const_mul _]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul,
      TauCeti.Probability.integral_mul_mul_mul_sub_multivariateGaussian μ hS]
  rw [h4]
  have ht1 : (∑ i, ∑ j, ∑ k, ∑ l, (A i j * B k l) * (S i j * S k l)) =
      (A * S).trace * (B * S).trace := by
    rw [Matrix.trace_mul_comm B S]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hSsymm.apply j i, hBsymm.apply l k]; ring
  have ht2 : (∑ i, ∑ j, ∑ k, ∑ l, (A i j * B k l) * (S i k * S j l)) =
      (A * S * B * S).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => enter [2, k]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hAsymm.apply j i, hSsymm.apply l j]; ring
  have ht3 : (∑ i, ∑ j, ∑ k, ∑ l, (A i j * B k l) * (S i l * S j k)) =
      (A * S * B * S).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => enter [2, k]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hSsymm.apply l i]; ring
  have hsplit : (∑ i, ∑ j, ∑ k, ∑ l, (A i j * B k l) *
        (S i j * S k l + S i k * S j l + S i l * S j k)) =
      (∑ i, ∑ j, ∑ k, ∑ l, (A i j * B k l) * (S i j * S k l)) +
      (∑ i, ∑ j, ∑ k, ∑ l, (A i j * B k l) * (S i k * S j l)) +
      (∑ i, ∑ j, ∑ k, ∑ l, (A i j * B k l) * (S i l * S j k)) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsplit, ht1, ht2, ht3]; ring

/-- Exact Fisher information identity: for positive-definite `S` and tangent pairs `u, v` with
symmetric covariance components `u.2, v.2`, the second moment of directional scores under
`multivariateGaussian μ S` equals `mvnFisherInner S u v`. -/
theorem integral_mvnScore_mul_eq_mvnFisherInner (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (u v : EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    (hu : u.2.IsSymm) (hv : v.2.IsSymm) :
    ∫ x, mvnScore μ S u.1 u.2 x * mvnScore μ S v.1 v.2 x ∂multivariateGaussian μ S =
      mvnFisherInner S u v := by
  have hSsymm : S.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.isHermitian
  have hSinv_t : (S⁻¹)ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSsymm.eq]
  have hSdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hval_mm : ∫ x, mvnScore μ S u.1 0 x * mvnScore μ S v.1 0 x ∂multivariateGaussian μ S =
      ⟪u.1, S⁻¹.toEuclideanLin v.1⟫ := by
    let a : EuclideanSpace ℝ ι := S⁻¹.toEuclideanLin u.1
    let b : EuclideanSpace ℝ ι := S⁻¹.toEuclideanLin v.1
    have hcov := covarianceBilin_apply (μ := multivariateGaussian μ S) IsGaussian.memLp_two_id a b
    rw [integral_id_multivariateGaussian', covarianceBilin_multivariateGaussian hS.posSemidef]
      at hcov
    have hInt : ∫ x, mvnScore μ S u.1 0 x * mvnScore μ S v.1 0 x ∂multivariateGaussian μ S =
        a ⬝ᵥ S *ᵥ b := by
      simpa only [mvnScore_zero_right, a, b, real_inner_comm] using hcov.symm
    rw [hInt]
    have hSb : S *ᵥ b.ofLp = v.1.ofLp := by
      have := congrArg WithLp.ofLp (show S.toEuclideanLin b = v.1 by
        simp only [b, Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
          Matrix.mul_nonsing_inv _ hSdet, Matrix.toLpLin_one, LinearMap.id_apply])
      simpa only [Matrix.toLpLin_apply] using this
    calc a.ofLp ⬝ᵥ S *ᵥ b.ofLp = ⟪a, v.1⟫ := by
          rw [hSb]; simp [PiLp.inner_apply, dotProduct, mul_comm]
      _ = ⟪u.1, S⁻¹.toEuclideanLin v.1⟫ := by
          rw [show a = S⁻¹.toEuclideanLin u.1 from rfl, ← LinearMap.adjoint_inner_left,
            ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            Matrix.conjTranspose_eq_transpose_of_trivial, hSinv_t]
  let A : Matrix ι ι ℝ := S⁻¹ * u.2 * S⁻¹
  let B : Matrix ι ι ℝ := S⁻¹ * v.2 * S⁻¹
  have hAsymm : A.IsSymm := by
    simp [A, Matrix.IsSymm, Matrix.transpose_mul, hSinv_t, hu.eq, Matrix.mul_assoc]
  have hBsymm : B.IsSymm := by
    simp [B, Matrix.IsSymm, Matrix.transpose_mul, hSinv_t, hv.eq, Matrix.mul_assoc]
  have hval_cc : ∫ x, mvnScore μ S 0 u.2 x * mvnScore μ S 0 v.2 x ∂multivariateGaussian μ S =
      (1 / 2 : ℝ) * (S⁻¹ * u.2 * S⁻¹ * v.2).trace := by
    have hqA : Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, A.toEuclideanLin (x - μ)⟫)
        (multivariateGaussian μ S) := (memLp_two_quad_sub μ S A).integrable one_le_two
    have hqB : Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, B.toEuclideanLin (x - μ)⟫)
        (multivariateGaussian μ S) := (memLp_two_quad_sub μ S B).integrable one_le_two
    have hqq : Integrable (fun x : EuclideanSpace ℝ ι ↦
        ⟪x - μ, A.toEuclideanLin (x - μ)⟫ * ⟪x - μ, B.toEuclideanLin (x - μ)⟫)
        (multivariateGaussian μ S) :=
      (memLp_two_quad_sub μ S A).integrable_mul (memLp_two_quad_sub μ S B)
    let cA := (S⁻¹ * u.2).trace
    let cB := (S⁻¹ * v.2).trace
    have h1 : Integrable (fun x : EuclideanSpace ℝ ι ↦
        ⟪x - μ, A.toEuclideanLin (x - μ)⟫ * ⟪x - μ, B.toEuclideanLin (x - μ)⟫ -
          cB * ⟪x - μ, A.toEuclideanLin (x - μ)⟫) (multivariateGaussian μ S) :=
      hqq.sub (hqA.const_mul cB)
    have h2 : Integrable (fun x : EuclideanSpace ℝ ι ↦
        (⟪x - μ, A.toEuclideanLin (x - μ)⟫ * ⟪x - μ, B.toEuclideanLin (x - μ)⟫ -
          cB * ⟪x - μ, A.toEuclideanLin (x - μ)⟫) -
          cA * ⟪x - μ, B.toEuclideanLin (x - μ)⟫) (multivariateGaussian μ S) :=
      h1.sub (hqB.const_mul cA)
    have hexp (x : EuclideanSpace ℝ ι) : mvnScore μ S 0 u.2 x * mvnScore μ S 0 v.2 x =
        (1 / 4 : ℝ) * (((⟪x - μ, A.toEuclideanLin (x - μ)⟫ * ⟪x - μ, B.toEuclideanLin (x - μ)⟫ -
          cB * ⟪x - μ, A.toEuclideanLin (x - μ)⟫) -
          cA * ⟪x - μ, B.toEuclideanLin (x - μ)⟫) + cA * cB) := by
      simp only [mvnScore_zero_left, A, B, cA, cB]; ring
    simp_rw [hexp]
    rw [integral_const_mul, integral_add h2 (integrable_const _),
      integral_sub h1 (hqB.const_mul cA), integral_sub hqq (hqA.const_mul cB),
      integral_const_mul, integral_const_mul,
      integral_quad_mul_quad_sub μ hS.posSemidef hAsymm hBsymm,
      integral_quad_sub μ hS.posSemidef A, integral_quad_sub μ hS.posSemidef B, integral_const]
    have hAS : A * S = S⁻¹ * u.2 := by
      simp only [A, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSdet, mul_one]
    have hBS : B * S = S⁻¹ * v.2 := by
      simp only [B, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSdet, mul_one]
    have hASBS : A * S * B * S = S⁻¹ * u.2 * S⁻¹ * v.2 := by
      rw [Matrix.mul_assoc (A * S) B S, hAS, hBS, ← Matrix.mul_assoc]
    rw [hASBS, hAS, hBS]
    simp only [probReal_univ, one_smul, cA, cB]
    ring
  have hint (a₁ b₁ : EuclideanSpace ℝ ι) (a₂ b₂ : Matrix ι ι ℝ) :
      Integrable (fun x : EuclideanSpace ℝ ι ↦ mvnScore μ S a₁ a₂ x * mvnScore μ S b₁ b₂ x)
        (multivariateGaussian μ S) :=
    (memLp_two_mvnScore μ S a₁ a₂).integrable_mul (memLp_two_mvnScore μ S b₁ b₂)
  have hdecomp (x : EuclideanSpace ℝ ι) :
      mvnScore μ S u.1 u.2 x * mvnScore μ S v.1 v.2 x =
        (mvnScore μ S u.1 0 x * mvnScore μ S v.1 0 x +
          mvnScore μ S u.1 0 x * mvnScore μ S 0 v.2 x) +
        (mvnScore μ S 0 u.2 x * mvnScore μ S v.1 0 x +
          mvnScore μ S 0 u.2 x * mvnScore μ S 0 v.2 x) := by
    rw [mvnScore_eq_add μ S u.1 u.2 x, mvnScore_eq_add μ S v.1 v.2 x]; ring
  have hL : Integrable (fun x : EuclideanSpace ℝ ι ↦
      mvnScore μ S u.1 0 x * mvnScore μ S v.1 0 x +
        mvnScore μ S u.1 0 x * mvnScore μ S 0 v.2 x) (multivariateGaussian μ S) :=
    (hint u.1 v.1 0 0).add (hint u.1 0 0 v.2)
  have hR : Integrable (fun x : EuclideanSpace ℝ ι ↦
      mvnScore μ S 0 u.2 x * mvnScore μ S v.1 0 x +
        mvnScore μ S 0 u.2 x * mvnScore μ S 0 v.2 x) (multivariateGaussian μ S) :=
    (hint 0 v.1 u.2 0).add (hint 0 0 u.2 v.2)
  have hval_cm :
      ∫ x, mvnScore μ S 0 u.2 x * mvnScore μ S v.1 0 x ∂multivariateGaussian μ S = 0 := by
    simpa only [mul_comm] using integral_mvnScore_mean_mul_cov_eq_zero μ v.1 S u.2
  simp_rw [hdecomp]
  rw [integral_add hL hR, integral_add (hint u.1 v.1 0 0) (hint u.1 0 0 v.2),
    integral_add (hint 0 v.1 u.2 0) (hint 0 0 u.2 v.2),
    hval_mm, integral_mvnScore_mean_mul_cov_eq_zero, hval_cm, hval_cc,
    add_zero, zero_add, mvnFisherInner_def]

/-- Squared score expectation identity: for positive-definite `S` and symmetric `u.2`, the
expected squared directional score equals `mvnFisherNormSq S u`. -/
theorem integral_mvnScore_sq_eq_mvnFisherNormSq (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    (hu : u.2.IsSymm) :
    ∫ x, (mvnScore μ S u.1 u.2 x) ^ 2 ∂multivariateGaussian μ S = mvnFisherNormSq S u := by
  simpa only [sq, mvnFisherNormSq_def] using
    integral_mvnScore_mul_eq_mvnFisherInner μ hS u u hu hu

/-! ### Whitened Frobenius form, positivity, nondegeneracy, and Cauchy–Schwarz -/

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_trace_mul_self {X : Matrix ι ι ℝ} (hX : X.IsSymm) :
    ‖X‖ ^ 2 = (X * X).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, hX.apply j i, sq]

open scoped Matrix.Norms.Frobenius in
/-- Whitened Euclidean-plus-Frobenius representation of the squared Fisher metric:
for positive-definite `S` and symmetric `u.2`,
`mvnFisherNormSq S u = ‖S^{-1/2} u.1‖² + (1 / 2) ‖S^{-1/2} u.2 S^{-1/2}‖_F²`. -/
theorem mvnFisherNormSq_eq_whitened_normSq {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {u : EuclideanSpace ℝ ι × Matrix ι ι ℝ} (hu : u.2.IsSymm) :
    mvnFisherNormSq S u =
      ‖((CFC.sqrt S)⁻¹).toEuclideanLin u.1‖ ^ 2 +
        (1 / 2 : ℝ) * ‖(CFC.sqrt S)⁻¹ * u.2 * (CFC.sqrt S)⁻¹‖ ^ 2 := by
  let W : Matrix ι ι ℝ := (CFC.sqrt S)⁻¹
  have hWsymm : W.IsSymm := isSymm_inv_cfcSqrt S
  have hWW : W * W = S⁻¹ := inv_cfcSqrt_mul_self hS
  have h1 : ‖W.toEuclideanLin u.1‖ ^ 2 = ⟪u.1, S⁻¹.toEuclideanLin u.1⟫ := by
    rw [← real_inner_self_eq_norm_sq,
      ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hWsymm.eq]
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hWW]
  have hXsymm : (W * u.2 * W).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_mul, hWsymm.eq, hu.eq, Matrix.mul_assoc]
  have h2 : ‖W * u.2 * W‖ ^ 2 = (S⁻¹ * u.2 * S⁻¹ * u.2).trace := by
    rw [frobenius_norm_sq_eq_trace_mul_self hXsymm]
    calc ((W * u.2 * W) * (W * u.2 * W)).trace
      _ = ((W * u.2 * (W * (W * u.2))) * W).trace := by simp only [Matrix.mul_assoc]
      _ = (W * (W * u.2 * (W * (W * u.2)))).trace := Matrix.trace_mul_comm _ W
      _ = ((W * W) * u.2 * (W * W) * u.2).trace := by simp only [Matrix.mul_assoc]
      _ = (S⁻¹ * u.2 * S⁻¹ * u.2).trace := by rw [hWW]
  rw [mvnFisherNormSq_def, mvnFisherInner_def, h1, h2]

/-- For positive-definite `S` and symmetric `u.2`, `mvnFisherNormSq S u` is nonnegative. -/
theorem mvnFisherNormSq_nonneg {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {u : EuclideanSpace ℝ ι × Matrix ι ι ℝ} (hu : u.2.IsSymm) :
    0 ≤ mvnFisherNormSq S u := by
  open scoped Matrix.Norms.Frobenius in
  rw [mvnFisherNormSq_eq_whitened_normSq hS hu]
  positivity

/-- `mvnFisherNorm S u` is nonnegative. -/
theorem mvnFisherNorm_nonneg (S : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    0 ≤ mvnFisherNorm S u :=
  Real.sqrt_nonneg _

/-- Strict positive definiteness of the Fisher metric on symmetric covariance tangents:
`mvnFisherNormSq S u = 0 ↔ u = 0`. -/
theorem mvnFisherNormSq_eq_zero_iff {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {u : EuclideanSpace ℝ ι × Matrix ι ι ℝ} (hu : u.2.IsSymm) :
    mvnFisherNormSq S u = 0 ↔ u = 0 := by
  open scoped Matrix.Norms.Frobenius in
  constructor
  · intro h0
    rw [mvnFisherNormSq_eq_whitened_normSq hS hu] at h0
    have hn1 : ‖((CFC.sqrt S)⁻¹).toEuclideanLin u.1‖ ^ 2 = 0 := by
      have ha : 0 ≤ ‖((CFC.sqrt S)⁻¹).toEuclideanLin u.1‖ ^ 2 := sq_nonneg _
      have hb : 0 ≤ (1 / 2 : ℝ) * ‖(CFC.sqrt S)⁻¹ * u.2 * (CFC.sqrt S)⁻¹‖ ^ 2 := by positivity
      linarith
    have hn2 : ‖(CFC.sqrt S)⁻¹ * u.2 * (CFC.sqrt S)⁻¹‖ ^ 2 = 0 := by linarith
    have hu1_w : ((CFC.sqrt S)⁻¹).toEuclideanLin u.1 = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hn1)
    have hu1 : u.1 = 0 := by
      have := congrArg (CFC.sqrt S).toEuclideanLin hu1_w
      simpa only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        cfcSqrt_mul_inv hS, Matrix.toLpLin_one, LinearMap.id_apply, map_zero] using this
    have hu2_w : (CFC.sqrt S)⁻¹ * u.2 * (CFC.sqrt S)⁻¹ = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hn2)
    have hu2 : u.2 = 0 := by
      calc u.2 = (CFC.sqrt S * (CFC.sqrt S)⁻¹) * u.2 * ((CFC.sqrt S)⁻¹ * CFC.sqrt S) := by
            rw [cfcSqrt_mul_inv hS, inv_cfcSqrt_mul hS, one_mul, mul_one]
        _ = CFC.sqrt S * ((CFC.sqrt S)⁻¹ * u.2 * (CFC.sqrt S)⁻¹) * CFC.sqrt S := by
            simp [Matrix.mul_assoc]
        _ = 0 := by rw [hu2_w]; simp
    exact Prod.ext hu1 hu2
  · rintro rfl
    exact mvnFisherNormSq_zero S

/-- `mvnFisherNorm S u = 0 ↔ u = 0` for positive-definite `S` and symmetric `u.2`. -/
theorem mvnFisherNorm_eq_zero_iff {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {u : EuclideanSpace ℝ ι × Matrix ι ι ℝ} (hu : u.2.IsSymm) :
    mvnFisherNorm S u = 0 ↔ u = 0 := by
  rw [mvnFisherNorm_def, Real.sqrt_eq_zero (mvnFisherNormSq_nonneg hS hu),
    mvnFisherNormSq_eq_zero_iff hS hu]

/-- Cauchy–Schwarz inequality for `mvnFisherInner` on symmetric covariance tangents:
`(mvnFisherInner S u v) ^ 2 ≤ mvnFisherNormSq S u * mvnFisherNormSq S v`. -/
theorem mvnFisherInner_sq_le {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {u v : EuclideanSpace ℝ ι × Matrix ι ι ℝ} (hu : u.2.IsSymm) (hv : v.2.IsSymm) :
    (mvnFisherInner S u v) ^ 2 ≤ mvnFisherNormSq S u * mvnFisherNormSq S v := by
  have hSsymm : S.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.isHermitian
  by_cases hu0 : mvnFisherNormSq S u = 0
  · rw [(mvnFisherNormSq_eq_zero_iff hS hu).mp hu0]; simp
  · have hu_pos : 0 < mvnFisherNormSq S u :=
      lt_of_le_of_ne (mvnFisherNormSq_nonneg hS hu) (Ne.symm hu0)
    let t : ℝ := mvnFisherInner S u v / mvnFisherNormSq S u
    have hnn : 0 ≤ mvnFisherNormSq S (t • u - v) := mvnFisherNormSq_nonneg hS ((hu.smul t).sub hv)
    have hexp : mvnFisherNormSq S (t • u - v) =
        t ^ 2 * mvnFisherNormSq S u - 2 * t * mvnFisherInner S u v + mvnFisherNormSq S v := by
      rw [mvnFisherNormSq_def, mvnFisherInner_sub_left, mvnFisherInner_sub_right,
        mvnFisherInner_sub_right, mvnFisherInner_smul_left, mvnFisherInner_smul_right,
        mvnFisherInner_smul_left, mvnFisherInner_smul_right, mvnFisherInner_comm hSsymm v u,
        ← mvnFisherNormSq_def, ← mvnFisherNormSq_def]
      ring
    rw [hexp] at hnn
    have hmul := mul_nonneg hu_pos.le hnn
    have hid : mvnFisherNormSq S u *
        (t ^ 2 * mvnFisherNormSq S u - 2 * t * mvnFisherInner S u v + mvnFisherNormSq S v) =
        mvnFisherNormSq S u * mvnFisherNormSq S v - (mvnFisherInner S u v) ^ 2 := by
      dsimp [t]; field_simp [hu0]; ring
    linarith

/-- Norm form of the Cauchy–Schwarz inequality for `mvnFisherInner`:
`|mvnFisherInner S u v| ≤ mvnFisherNorm S u * mvnFisherNorm S v`. -/
theorem abs_mvnFisherInner_le {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {u v : EuclideanSpace ℝ ι × Matrix ι ι ℝ} (hu : u.2.IsSymm) (hv : v.2.IsSymm) :
    |mvnFisherInner S u v| ≤ mvnFisherNorm S u * mvnFisherNorm S v := by
  rw [← Real.sqrt_sq_eq_abs, mvnFisherNorm_def, mvnFisherNorm_def,
    ← Real.sqrt_mul (mvnFisherNormSq_nonneg hS hu)]
  exact Real.sqrt_le_sqrt (mvnFisherInner_sq_le hS hu hv)

end FisherMetric

end Papers.arxiv_2306_01278

end
