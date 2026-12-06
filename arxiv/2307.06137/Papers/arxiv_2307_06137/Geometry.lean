module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Okano, Masaaki Imaizumi,
   "Distribution-on-Distribution Regression with Wasserstein Metric: Multivariate Gaussian
   Case", arXiv:2307.06137 (v1), https://arxiv.org/abs/2307.06137. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
public import PaperLib.Probability.Distributions.Elliptical
public import Papers.arxiv_2307_06137.Defs

import PaperLib.Analysis.Matrix.CongruenceDiag
import PaperLib.MeasureTheory.OptimalTransport.WeightedSobolevComparison.Linearization
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Probability.Moments.Covariance

/-!
# Tangent Space Geometry, Nearly Isometric Maps, and Elliptical Extension

Formalization of Sections 3.1, 3.2, and 3.4 and Appendix A of `arXiv:2307.06137v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Tangent inner product & norm**: `xiInner_comm`, `xiInner_add_left`, `xiInner_smul_left`,
  `xiNormSq_nonneg`, `xiNormSq_eq_zero_iff`, `xiInner_eq_integral_multivariateGaussian`.
- **Logarithmic and exponential maps**: `gaussianLogMap_self`, `gaussianExpMap_gaussianLogMap`,
  `isInGaussianLogRange_gaussianLogMap`, `gaussianLogMap_gaussianExpMap`,
  `gaussianExpMap_posSemidef`.
- **Proposition 1 (`draft_arXiv.tex:406`) & curvature upper bound**: `prop_isomet_ref`,
  `prop_isomet_diag_class`, `wassersteinDistGaussian_le_xiNorm_sub`.
- **Regression operators & scalar response (Remark 1)**: `gammaLin_zero`, `gammaLin_add`,
  `gammaLin_smul`, `gammaGaussian_frechetMean`, `isLowRankTensor_isBasicTensor`,
  `scalarRegressionPred` and its linearity lemmas.
- **Elliptically symmetric extension (Section 3.4)**:
  `wassersteinEDist_toReal_eq_sqrt_gaussianWassersteinSq_of_isEllipticalWith`,
  `wassersteinEDist_toReal_eq_sqrt_gaussianWassersteinSq_of_elliptical_posDef`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Ring
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2307_06137

/-! ### 1. Tangent Space Inner Product and Norm -/

section InnerProduct

variable {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d)) (SStar : Matrix (Fin d) (Fin d) ℝ)

/-- Symmetry of `xiInner mStar SStar` when `SStar` is symmetric. -/
theorem xiInner_comm (hSStar : SStar.IsSymm) (x y : XiSpace d) :
    xiInner mStar SStar x y = xiInner mStar SStar y x := by
  rw [xiInner_def, xiInner_def, real_inner_comm]
  congr 1
  calc
    (x.V * SStar * y.V).trace = ((x.V * SStar * y.V)ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = (y.Vᵀ * SStarᵀ * x.Vᵀ).trace := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (y.V * SStar * x.V).trace := by rw [y.symm.eq, x.symm.eq, hSStar.eq]

@[simp]
theorem xiInner_zero_left (y : XiSpace d) : xiInner mStar SStar 0 y = 0 := by
  calc
    xiInner mStar SStar 0 y =
        ⟪(0 : XiSpace d).a + (0 : XiSpace d).V.toEuclideanLin mStar,
          y.a + y.V.toEuclideanLin mStar⟫ + ((0 : XiSpace d).V * SStar * y.V).trace := by
      rw [xiInner_def]
    _ = 0 := by simp

@[simp]
theorem xiInner_zero_right (x : XiSpace d) : xiInner mStar SStar x 0 = 0 := by
  calc
    xiInner mStar SStar x 0 =
        ⟪x.a + x.V.toEuclideanLin mStar,
          (0 : XiSpace d).a + (0 : XiSpace d).V.toEuclideanLin mStar⟫ +
          (x.V * SStar * (0 : XiSpace d).V).trace := by
      rw [xiInner_def]
    _ = 0 := by simp

theorem xiInner_add_left (x y z : XiSpace d) :
    xiInner mStar SStar (x + y) z = xiInner mStar SStar x z + xiInner mStar SStar y z := by
  simp only [xiInner_def, XiSpace.add_a, XiSpace.add_V, map_add, LinearMap.add_apply,
    Matrix.add_mul, Matrix.trace_add]
  have hvec :
      (x.a + y.a) + (x.V.toEuclideanLin mStar + y.V.toEuclideanLin mStar) =
        (x.a + x.V.toEuclideanLin mStar) + (y.a + y.V.toEuclideanLin mStar) := by
    abel
  rw [hvec, inner_add_left]
  ring

theorem xiInner_add_right (x y z : XiSpace d) :
    xiInner mStar SStar x (y + z) = xiInner mStar SStar x y + xiInner mStar SStar x z := by
  simp only [xiInner_def, XiSpace.add_a, XiSpace.add_V, map_add, LinearMap.add_apply,
    Matrix.mul_add, Matrix.trace_add]
  have hvec :
      (y.a + z.a) + (y.V.toEuclideanLin mStar + z.V.toEuclideanLin mStar) =
        (y.a + y.V.toEuclideanLin mStar) + (z.a + z.V.toEuclideanLin mStar) := by
    abel
  rw [hvec, inner_add_right]
  ring

theorem xiInner_smul_left (c : ℝ) (x y : XiSpace d) :
    xiInner mStar SStar (c • x) y = c * xiInner mStar SStar x y := by
  simp only [xiInner_def, XiSpace.smul_a, XiSpace.smul_V, map_smul, LinearMap.smul_apply,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← smul_add, inner_smul_left,
    RCLike.conj_to_real]
  ring

theorem xiInner_smul_right (c : ℝ) (x y : XiSpace d) :
    xiInner mStar SStar x (c • y) = c * xiInner mStar SStar x y := by
  simp only [xiInner_def, XiSpace.smul_a, XiSpace.smul_V, map_smul, LinearMap.smul_apply,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← smul_add, inner_smul_right]
  ring

theorem xiInner_self_eq_xiNormSq (x : XiSpace d) :
    xiInner mStar SStar x x = xiNormSq mStar SStar x := by
  rw [xiInner_def, xiNormSq_def, real_inner_self_eq_norm_sq]

@[simp]
theorem xiNormSq_zero : xiNormSq mStar SStar (0 : XiSpace d) = 0 := by
  rw [← xiInner_self_eq_xiNormSq]
  exact xiInner_zero_left mStar SStar 0

theorem xiNorm_nonneg (x : XiSpace d) : 0 ≤ xiNorm mStar SStar x := by
  rw [xiNorm_def]
  exact Real.sqrt_nonneg _

/-- Nonnegativity of `xiNormSq` when `SStar` is positive semidefinite. -/
theorem xiNormSq_nonneg {SStar : Matrix (Fin d) (Fin d) ℝ} (hSStar : SStar.PosSemidef)
    (x : XiSpace d) : 0 ≤ xiNormSq mStar SStar x := by
  rw [xiNormSq_def]
  have htr : 0 ≤ (x.V * SStar * x.V).trace := by
    have hVh : x.Vᴴ = x.V := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      exact x.symm.eq
    calc
      0 ≤ (x.V * SStar * x.Vᴴ).trace := (hSStar.mul_mul_conjTranspose_same x.V).trace_nonneg
      _ = (x.V * SStar * x.V).trace := by rw [hVh]
  exact add_nonneg (sq_nonneg _) htr

theorem xiNorm_sq {SStar : Matrix (Fin d) (Fin d) ℝ} (hSStar : SStar.PosSemidef)
    (x : XiSpace d) : xiNorm mStar SStar x ^ 2 = xiNormSq mStar SStar x := by
  rw [xiNorm_def, Real.sq_sqrt (xiNormSq_nonneg mStar hSStar x)]

/-- Positive definiteness of `xiNormSq` when `SStar` is positive definite. -/
theorem xiNormSq_eq_zero_iff {SStar : Matrix (Fin d) (Fin d) ℝ} (hSStar : SStar.PosDef)
    (x : XiSpace d) : xiNormSq mStar SStar x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ by rw [hx, xiNormSq_zero]⟩
  have htr_nn : 0 ≤ (x.V * SStar * x.V).trace := by
    have hVh : x.Vᴴ = x.V := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      exact x.symm.eq
    calc
      0 ≤ (x.V * SStar * x.Vᴴ).trace :=
        (hSStar.posSemidef.mul_mul_conjTranspose_same x.V).trace_nonneg
      _ = (x.V * SStar * x.V).trace := by rw [hVh]
  rw [xiNormSq_def] at h0
  have hvec0 : ‖x.a + x.V.toEuclideanLin mStar‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  have htr0 : (x.V * SStar * x.V).trace = 0 :=
    le_antisymm (by linarith) htr_nn
  have hV0 : x.V = 0 := by
    have htr0' : (x.Vᵀ * SStar * x.V * (1 : Matrix (Fin d) (Fin d) ℝ)).trace = 0 := by
      rwa [x.symm.eq, Matrix.mul_one]
    exact (Matrix.PosDef.trace_transpose_mul_mul_mul_eq_zero_iff hSStar Matrix.PosDef.one x.V).mp
      htr0'
  have ha0 : x.a = 0 := by
    have h1 : x.a + x.V.toEuclideanLin mStar = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hvec0)
    simpa [hV0] using h1
  ext i
  · exact congrFun (congrArg WithLp.ofLp ha0) i
  · exact congrFun (congrFun hV0 i) _

/-- `L²(N(m_*, Σ_*))` integral representation of `xiInner` (Section 3.1). -/
theorem xiInner_eq_integral_multivariateGaussian {SStar : Matrix (Fin d) (Fin d) ℝ}
    (hSStar : SStar.PosSemidef) (x y : XiSpace d) :
    xiInner mStar SStar x y =
      ∫ z, ⟪x.a + x.V.toEuclideanLin z, y.a + y.V.toEuclideanLin z⟫
        ∂(multivariateGaussian mStar SStar) := by
  let μ := multivariateGaussian mStar SStar
  let u₀ := x.a + x.V.toEuclideanLin mStar
  let v₀ := y.a + y.V.toEuclideanLin mStar
  have hdecomp (z : EuclideanSpace ℝ (Fin d)) :
      ⟪x.a + x.V.toEuclideanLin z, y.a + y.V.toEuclideanLin z⟫ =
        ⟪u₀, v₀⟫ + ⟪u₀, y.V.toEuclideanLin (z - mStar)⟫ +
          ⟪x.V.toEuclideanLin (z - mStar), v₀⟫ +
          ⟪(y.V * x.V).toEuclideanLin (z - mStar), z - mStar⟫ := by
    have hx : x.a + x.V.toEuclideanLin z = u₀ + x.V.toEuclideanLin (z - mStar) := by
      dsimp only [u₀]; rw [map_sub]; abel
    have hy : y.a + y.V.toEuclideanLin z = v₀ + y.V.toEuclideanLin (z - mStar) := by
      dsimp only [v₀]; rw [map_sub]; abel
    have hadj : ⟪x.V.toEuclideanLin (z - mStar), y.V.toEuclideanLin (z - mStar)⟫ =
        ⟪(y.V * x.V).toEuclideanLin (z - mStar), z - mStar⟫ := by
      have hyh : y.Vᴴ = y.V := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact y.symm.eq
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hyh]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    calc
      ⟪x.a + x.V.toEuclideanLin z, y.a + y.V.toEuclideanLin z⟫
          = ⟪u₀ + x.V.toEuclideanLin (z - mStar), v₀ + y.V.toEuclideanLin (z - mStar)⟫ := by
            rw [hx, hy]
      _ = ⟪u₀, v₀⟫ + ⟪u₀, y.V.toEuclideanLin (z - mStar)⟫ +
            ⟪x.V.toEuclideanLin (z - mStar), v₀⟫ +
            ⟪x.V.toEuclideanLin (z - mStar), y.V.toEuclideanLin (z - mStar)⟫ := by
            rw [inner_add_left, inner_add_right u₀,
              inner_add_right (x.V.toEuclideanLin (z - mStar))]
            abel
      _ = _ := by rw [hadj]
  have hc : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ z - mStar) 2 μ :=
    IsGaussian.memLp_two_id.sub (memLp_const mStar)
  have hLy : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ y.V.toEuclideanLin (z - mStar)) 2 μ :=
    y.V.toEuclideanLin.toContinuousLinearMap.comp_memLp' hc
  have hLx : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ x.V.toEuclideanLin (z - mStar)) 2 μ :=
    x.V.toEuclideanLin.toContinuousLinearMap.comp_memLp' hc
  have hLyx : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦
      (y.V * x.V).toEuclideanLin (z - mStar)) 2 μ :=
    (y.V * x.V).toEuclideanLin.toContinuousLinearMap.comp_memLp' hc
  have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ ⟪u₀, v₀⟫) μ := integrable_const _
  have h2 : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪u₀, y.V.toEuclideanLin (z - mStar)⟫) μ :=
    (hLy.integrable one_le_two).const_inner u₀
  have h3 : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪x.V.toEuclideanLin (z - mStar), v₀⟫) μ :=
    (hLx.integrable one_le_two).inner_const v₀
  have h4 : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪(y.V * x.V).toEuclideanLin (z - mStar), z - mStar⟫) μ :=
    (hLyx.norm.integrable_mul hc.norm).mono'
      (hLyx.aestronglyMeasurable.inner hc.aestronglyMeasurable)
      (.of_forall fun z ↦ by
        simpa only [Real.norm_eq_abs, Pi.mul_apply] using abs_real_inner_le_norm _ _)
  have hm_int : ∫ z, z ∂μ = mStar := integral_id_multivariateGaussian
  have hzero_lin : ∫ z, (z - mStar) ∂μ = 0 := by
    rw [integral_sub (f := fun z ↦ z) (IsGaussian.memLp_two_id.integrable one_le_two)
      (integrable_const mStar), hm_int, integral_const, probReal_univ, one_smul, sub_self]
  have hi2 : ∫ z, ⟪u₀, y.V.toEuclideanLin (z - mStar)⟫ ∂μ = 0 := by
    rw [integral_inner (hLy.integrable one_le_two)]
    have hcomp := y.V.toEuclideanLin.toContinuousLinearMap.integral_comp_comm
      (hc.integrable one_le_two)
    have hly0 : ∫ z, y.V.toEuclideanLin (z - mStar) ∂μ = 0 := by
      change ∫ z, y.V.toEuclideanLin.toContinuousLinearMap (z - mStar) ∂μ = 0
      rw [hcomp, hzero_lin, map_zero]
    rw [hly0, inner_zero_right]
  have hi3 : ∫ z, ⟪x.V.toEuclideanLin (z - mStar), v₀⟫ ∂μ = 0 := by
    rw [integral_congr_ae (.of_forall fun z ↦ real_inner_comm v₀ _)]
    rw [integral_inner (hLx.integrable one_le_two)]
    have hcomp := x.V.toEuclideanLin.toContinuousLinearMap.integral_comp_comm
      (hc.integrable one_le_two)
    have hlx0 : ∫ z, x.V.toEuclideanLin (z - mStar) ∂μ = 0 := by
      change ∫ z, x.V.toEuclideanLin.toContinuousLinearMap (z - mStar) ∂μ = 0
      rw [hcomp, hzero_lin, map_zero]
    rw [hlx0, inner_zero_right]
  have hi4 :
      ∫ z, ⟪(y.V * x.V).toEuclideanLin (z - mStar), z - mStar⟫ ∂μ = (x.V * SStar * y.V).trace := by
    have htr := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
      μ IsGaussian.memLp_two_id (y.V * x.V)
    rw [hm_int, TauCeti.Probability.covMatrix_multivariateGaussian mStar hSStar] at htr
    rw [htr, Matrix.mul_assoc, Matrix.trace_mul_comm y.V (x.V * SStar)]
  rw [integral_congr_ae (.of_forall hdecomp),
    integral_add
      (f := fun z ↦ ⟪u₀, v₀⟫ + ⟪u₀, y.V.toEuclideanLin (z - mStar)⟫ +
        ⟪x.V.toEuclideanLin (z - mStar), v₀⟫)
      ((h1.add h2).add h3) h4,
    integral_add
      (f := fun z ↦ ⟪u₀, v₀⟫ + ⟪u₀, y.V.toEuclideanLin (z - mStar)⟫)
      (h1.add h2) h3,
    integral_add (f := fun _ ↦ ⟪u₀, v₀⟫) h1 h2,
    integral_const, probReal_univ, one_smul, hi2, hi3, hi4, add_zero, add_zero, xiInner_def]

end InnerProduct

/-! ### 2. Gaussian Logarithmic and Exponential Maps -/

section LogExpMaps

variable {d : ℕ}

@[simp]
theorem gaussianTransportMat_self {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    gaussianTransportMat S S = 1 := by
  rw [gaussianTransportMat_def]
  exact (TauCeti.eq_geometricMean_ringInverse_of_mul_mul
    (by rw [one_mul, mul_one]) hS.isStrictlyPositive zero_le_one).symm

/-- The logarithmic map vanishes at the reference Gaussian: $\varphi_{\mu_*}(\mu_*) = 0$. -/
@[simp]
theorem gaussianLogMap_self (mStar : EuclideanSpace ℝ (Fin d))
    {SStar : Matrix (Fin d) (Fin d) ℝ} (hSStar : SStar.PosDef) :
    gaussianLogMap mStar SStar mStar SStar = 0 := by
  ext i
  · simp [gaussianTransportMat_self hSStar]
  · simp [gaussianTransportMat_self hSStar]

/-- The exponential map sends $0 \in \Xi_d$ to $(m_*, \Sigma_*)$. -/
@[simp]
theorem gaussianExpMap_zero (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) :
    gaussianExpMap mStar SStar 0 = (mStar, SStar) := by
  simp [gaussianExpMap_def]

/-- `gaussianExpMap` is a left inverse to `gaussianLogMap` on $\mathcal{G}(\mathbb{R}^d)$. -/
theorem gaussianExpMap_gaussianLogMap (mStar : EuclideanSpace ℝ (Fin d))
    {SStar S : Matrix (Fin d) (Fin d) ℝ} (hSStar : SStar.PosDef) (hS : S.PosSemidef)
    (m : EuclideanSpace ℝ (Fin d)) :
    gaussianExpMap mStar SStar (gaussianLogMap mStar SStar m S) = (m, S) := by
  rw [gaussianExpMap_def]
  simp only [gaussianLogMap_a, gaussianLogMap_V, sub_add_cancel]
  refine Prod.ext rfl ?_
  rw [gaussianTransportMat_def]
  exact TauCeti.geometricMean_ringInverse_mul_mul_geometricMean_ringInverse
    hSStar.isStrictlyPositive hS.nonneg

/-- Every point in the image of `gaussianLogMap` satisfies `IsInGaussianLogRange`. -/
theorem isInGaussianLogRange_gaussianLogMap (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    IsInGaussianLogRange (gaussianLogMap mStar SStar m S) := by
  rw [isInGaussianLogRange_iff, gaussianLogMap_V, sub_add_cancel, gaussianTransportMat_def]
  exact Matrix.nonneg_iff_posSemidef.mp (TauCeti.geometricMean_nonneg _ _)

/-- `gaussianLogMap` is a left inverse to `gaussianExpMap` on `IsInGaussianLogRange`. -/
theorem gaussianLogMap_gaussianExpMap (mStar : EuclideanSpace ℝ (Fin d))
    {SStar : Matrix (Fin d) (Fin d) ℝ} (hSStar : SStar.PosDef) {x : XiSpace d}
    (hx : IsInGaussianLogRange x) :
    gaussianLogMap mStar SStar
      (gaussianExpMap mStar SStar x).1 (gaussianExpMap mStar SStar x).2 = x := by
  have hA : (x.V + 1).PosSemidef := (isInGaussianLogRange_iff x).mp hx
  have hT : gaussianTransportMat SStar ((x.V + 1) * SStar * (x.V + 1)) = x.V + 1 := by
    rw [gaussianTransportMat_def]
    exact (TauCeti.eq_geometricMean_ringInverse_of_mul_mul rfl
      hSStar.isStrictlyPositive hA.nonneg).symm
  ext i
  · simp [gaussianExpMap_def, hT]
  · simp [gaussianExpMap_def, hT]

/-- `gaussianExpMap` always produces a positive semidefinite covariance matrix when `SStar` is
positive semidefinite. -/
theorem gaussianExpMap_posSemidef (mStar : EuclideanSpace ℝ (Fin d))
    {SStar : Matrix (Fin d) (Fin d) ℝ} (hSStar : SStar.PosSemidef) (x : XiSpace d) :
    (gaussianExpMap mStar SStar x).2.PosSemidef := by
  have hVh : (x.V + 1)ᴴ = x.V + 1 := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, x.symm.eq]
  have hS : ((x.V + 1) * SStar * (x.V + 1)ᴴ).PosSemidef :=
    hSStar.mul_mul_conjTranspose_same (x.V + 1)
  simpa only [gaussianExpMap_def, hVh] using hS

end LogExpMaps

/-! ### 3. Proposition 1 and Pushforward-Coupling Upper Bound -/

section Proposition1

variable {d : ℕ}

/-- **Proposition 1, Part 1** (`draft_arXiv.tex:406`): the $2$-Wasserstein distance between any
Gaussian $N(m, \Sigma)$ and the reference Gaussian $\mu_* = N(m_*, \Sigma_*)$ equals the tangent
norm $\|\varphi_{\mu_*}(N(m, \Sigma))\|_{(m_*, \Sigma_*)}$. -/
theorem prop_isomet_ref (mStar : EuclideanSpace ℝ (Fin d))
    {SStar S : Matrix (Fin d) (Fin d) ℝ} (hSStar : SStar.PosDef) (hS : S.PosSemidef)
    (m : EuclideanSpace ℝ (Fin d)) :
    wassersteinDistGaussian m S mStar SStar =
      xiNorm mStar SStar (gaussianLogMap mStar SStar m S) := by
  have hw_edist :
      TauCeti.wassersteinEDist 2 (multivariateGaussian m S) (multivariateGaussian mStar SStar) =
        ENNReal.ofReal (Real.sqrt (TauCeti.gaussianWassersteinSq mStar m SStar S)) := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    exact TauCeti.wassersteinEDist_two_multivariateGaussian hSStar hS mStar m
  have hw : wassersteinDistGaussian m S mStar SStar =
      Real.sqrt (TauCeti.gaussianWassersteinSq mStar m SStar S) := by
    rw [wassersteinDistGaussian_def, hw_edist, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  let A := gaussianTransportMat SStar S
  have hA_herm : A.IsHermitian := by
    dsimp only [A]
    rw [gaussianTransportMat_def]
    exact Matrix.isHermitian_geometricMean
  have h1A_herm : (1 - A)ᴴ = 1 - A := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA_herm.eq]
  have hnorm_sq : xiNormSq mStar SStar (gaussianLogMap mStar SStar m S) =
      TauCeti.gaussianWassersteinSq mStar m SStar S := by
    rw [xiNormSq_def, TauCeti.gaussianWassersteinSq_def]
    simp only [gaussianLogMap_a, gaussianLogMap_V]
    have hmean :
        (m - A.toEuclideanLin mStar) + (A - 1).toEuclideanLin mStar = m - mStar := by
      rw [map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply]
      abel
    have htr : ((A - 1) * SStar * (A - 1)).trace =
        SStar.trace + S.trace - 2 * (CFC.sqrt (CFC.sqrt SStar * S * CFC.sqrt SStar)).trace := by
      have heq : (A - 1) * SStar * (A - 1) = (1 - A) * SStar * (1 - A)ᴴ := by
        rw [h1A_herm]; noncomm_ring
      rw [heq]
      dsimp only [A]
      rw [gaussianTransportMat_def]
      exact hSStar.trace_one_sub_geometricMean_ringInverse_mul_mul_conjTranspose hS
    rw [hmean, norm_sub_rev m mStar, htr]
    ring
  rw [hw, xiNorm_def, hnorm_sq]

private lemma commute_of_isDiagInBasis {U A B : Matrix (Fin d) (Fin d) ℝ}
    (hU : U * Uᵀ = 1) (hA : IsDiagInBasis U A) (hB : IsDiagInBasis U B) :
    A * B = B * A := by
  have hUt : Uᵀ * U = 1 := mul_eq_one_comm.mp hU
  have hdiagA : U * A * Uᵀ = Matrix.diagonal (fun i ↦ (U * A * Uᵀ) i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal, hij, hA i j hij]
  have hdiagB : U * B * Uᵀ = Matrix.diagonal (fun i ↦ (U * B * Uᵀ) i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal, hij, hB i j hij]
  have hdiag_comm : (U * A * Uᵀ) * (U * B * Uᵀ) = (U * B * Uᵀ) * (U * A * Uᵀ) := by
    rw [hdiagA, hdiagB, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; ring
  have hconj : U * (A * B) * Uᵀ = U * (B * A) * Uᵀ := by
    calc
      U * (A * B) * Uᵀ = U * A * (Uᵀ * U) * B * Uᵀ := by rw [hUt]; simp [Matrix.mul_assoc]
      _ = (U * A * Uᵀ) * (U * B * Uᵀ) := by simp [Matrix.mul_assoc]
      _ = (U * B * Uᵀ) * (U * A * Uᵀ) := hdiag_comm
      _ = U * B * (Uᵀ * U) * A * Uᵀ := by simp [Matrix.mul_assoc]
      _ = U * (B * A) * Uᵀ := by rw [hUt]; simp [Matrix.mul_assoc]
  calc
    A * B = (Uᵀ * U) * (A * B) * (Uᵀ * U) := by rw [hUt, Matrix.one_mul, Matrix.mul_one]
    _ = Uᵀ * (U * (A * B) * Uᵀ) * U := by simp [Matrix.mul_assoc]
    _ = Uᵀ * (U * (B * A) * Uᵀ) * U := by rw [hconj]
    _ = (Uᵀ * U) * (B * A) * (Uᵀ * U) := by simp [Matrix.mul_assoc]
    _ = B * A := by rw [hUt, Matrix.one_mul, Matrix.mul_one]

private lemma cfc_sqrt_comm {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hcomm : A * B = B * A) :
    CFC.sqrt A * CFC.sqrt B = CFC.sqrt B * CFC.sqrt A := by
  have hsqrt_eq (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.PosSemidef) :
      CFC.sqrt M = cfc Real.sqrt M := by
    rw [CFC.sqrt_eq_real_sqrt M hM.nonneg,
      cfcₙ_eq_cfc (hf := Real.continuous_sqrt.continuousOn) (hf0 := Real.sqrt_zero)]
  have h1 : CFC.sqrt A * B = B * CFC.sqrt A := by
    rw [hsqrt_eq A hA]
    exact Matrix.IsHermitian.cfc_mul_eq_mul_cfc hA.isHermitian hA.isHermitian hcomm Real.sqrt
  rw [hsqrt_eq B hB]
  exact (Matrix.IsHermitian.cfc_mul_eq_mul_cfc hB.isHermitian hB.isHermitian h1.symm Real.sqrt).symm

private lemma gaussianTransportMat_of_commute {SStar S : Matrix (Fin d) (Fin d) ℝ}
    (hSStar : SStar.PosDef) (hS : S.PosSemidef) (hcomm : SStar * S = S * SStar) :
    gaussianTransportMat SStar S = CFC.sqrt S * (CFC.sqrt SStar)⁻¹ := by
  let RStar := CFC.sqrt SStar
  let RS := CFC.sqrt S
  have hRStar_unit : IsUnit RStar := hSStar.isStrictlyPositive.isUnit_cfcSqrt SStar
  have hRStar_sp : IsStrictlyPositive RStar :=
    hRStar_unit.isStrictlyPositive (CFC.sqrt_nonneg SStar)
  let _ : Invertible RStar := hRStar_unit.invertible
  have hR_comm : RStar * RS = RS * RStar := cfc_sqrt_comm hSStar.posSemidef hS hcomm
  have hRinv_comm : RS * RStar⁻¹ = RStar⁻¹ * RS := by
    calc
      RS * RStar⁻¹ = RStar⁻¹ * (RStar * RS) * RStar⁻¹ := by
        simp [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible]
      _ = RStar⁻¹ * (RS * RStar) * RStar⁻¹ := by rw [hR_comm]
      _ = RStar⁻¹ * RS := by simp [Matrix.mul_assoc, Matrix.mul_inv_of_invertible]
  have hSS : RS * RS = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hnonneg : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ RS * RStar⁻¹ := by
    have hRStar_pd : RStar.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp hRStar_sp
    have hRStar_inv_psd : RStar⁻¹.PosSemidef := hRStar_pd.inv.posSemidef
    have hRS_psd : RS.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
    have hc_herm : (CFC.sqrt RStar⁻¹)ᴴ = CFC.sqrt RStar⁻¹ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
    have hS_Rinv_comm : RStar⁻¹ * S = S * RStar⁻¹ := by
      calc
        RStar⁻¹ * S = RStar⁻¹ * (RS * RS) := by rw [hSS]
        _ = (RStar⁻¹ * RS) * RS := by simp [Matrix.mul_assoc]
        _ = (RS * RStar⁻¹) * RS := by rw [hRinv_comm]
        _ = RS * (RStar⁻¹ * RS) := by simp [Matrix.mul_assoc]
        _ = RS * (RS * RStar⁻¹) := by rw [hRinv_comm]
        _ = S * RStar⁻¹ := by rw [← Matrix.mul_assoc, hSS]
    have hc_comm : CFC.sqrt RStar⁻¹ * RS = RS * CFC.sqrt RStar⁻¹ :=
      cfc_sqrt_comm hRStar_inv_psd hS hS_Rinv_comm
    have hsq : RS * RStar⁻¹ = CFC.sqrt RStar⁻¹ * RS * (CFC.sqrt RStar⁻¹)ᴴ := by
      calc
        RS * RStar⁻¹ = RStar⁻¹ * RS := hRinv_comm
        _ = (CFC.sqrt RStar⁻¹ * CFC.sqrt RStar⁻¹) * RS := by
          rw [CFC.sqrt_mul_sqrt_self RStar⁻¹ hRStar_inv_psd.nonneg]
        _ = CFC.sqrt RStar⁻¹ * (CFC.sqrt RStar⁻¹ * RS) := by simp [Matrix.mul_assoc]
        _ = CFC.sqrt RStar⁻¹ * (RS * CFC.sqrt RStar⁻¹) := by rw [hc_comm]
        _ = CFC.sqrt RStar⁻¹ * RS * (CFC.sqrt RStar⁻¹)ᴴ := by
          rw [hc_herm, Matrix.mul_assoc]
    rw [hsq]
    exact (hRS_psd.mul_mul_conjTranspose_same (CFC.sqrt RStar⁻¹)).nonneg
  have hriccati : (RS * RStar⁻¹) * SStar * (RS * RStar⁻¹) = S := by
    have hSt : RStar * RStar = SStar := CFC.sqrt_mul_sqrt_self SStar hSStar.posSemidef.nonneg
    calc
      (RS * RStar⁻¹) * SStar * (RS * RStar⁻¹) =
          (RS * RStar⁻¹) * (RStar * RStar) * (RStar⁻¹ * RS) := by rw [hSt, hRinv_comm]
      _ = RS * (RStar⁻¹ * RStar) * (RStar * RStar⁻¹) * RS := by simp [Matrix.mul_assoc]
      _ = RS * RS := by simp [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible]
      _ = S := hSS
  rw [gaussianTransportMat_def]
  exact (TauCeti.eq_geometricMean_ringInverse_of_mul_mul
    hriccati hSStar.isStrictlyPositive hnonneg).symm

/-- **Proposition 1, Part 2** (`draft_arXiv.tex:406`): on any simultaneously diagonalizable
Gaussian class $\mathscr{C}_U$, $\varphi_{\mu_*}$ is an exact isometry into
$(\Xi_d, \|\cdot\|_{(m_*, \Sigma_*)})$. -/
theorem prop_isomet_diag_class {U SStar S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hU : U * Uᵀ = 1) (hdiagStar : IsDiagInBasis U SStar) (hdiag₁ : IsDiagInBasis U S₁)
    (hdiag₂ : IsDiagInBasis U S₂) (hSStar : SStar.PosDef) (hS₁ : S₁.PosSemidef)
    (hS₂ : S₂.PosSemidef) (mStar m₁ m₂ : EuclideanSpace ℝ (Fin d)) :
    wassersteinDistGaussian m₁ S₁ m₂ S₂ =
      xiNorm mStar SStar
        (gaussianLogMap mStar SStar m₁ S₁ - gaussianLogMap mStar SStar m₂ S₂) := by
  have hcomm12 : S₁ * S₂ = S₂ * S₁ := commute_of_isDiagInBasis hU hdiag₁ hdiag₂
  have hcommStar1 : SStar * S₁ = S₁ * SStar := commute_of_isDiagInBasis hU hdiagStar hdiag₁
  have hcommStar2 : SStar * S₂ = S₂ * SStar := commute_of_isDiagInBasis hU hdiagStar hdiag₂
  have hw : wassersteinDistGaussian m₁ S₁ m₂ S₂ =
      Real.sqrt (‖m₁ - m₂‖ ^ 2 + ((CFC.sqrt S₁ - CFC.sqrt S₂) ^ 2).trace) := by
    rw [wassersteinDistGaussian_def,
      MeasureTheory.wassersteinEDist_two_multivariateGaussian_of_posSemidef hS₁ hS₂ m₁ m₂,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      MeasureTheory.gaussianWassersteinSq_of_commute m₁ m₂ hS₁ hS₂ hcomm12]
  let RStar := CFC.sqrt SStar
  let D := CFC.sqrt S₁ - CFC.sqrt S₂
  have hRStar_unit : IsUnit RStar := hSStar.isStrictlyPositive.isUnit_cfcSqrt SStar
  let _ : Invertible RStar := hRStar_unit.invertible
  have hT₁ : gaussianTransportMat SStar S₁ = CFC.sqrt S₁ * RStar⁻¹ :=
    gaussianTransportMat_of_commute hSStar hS₁ hcommStar1
  have hT₂ : gaussianTransportMat SStar S₂ = CFC.sqrt S₂ * RStar⁻¹ :=
    gaussianTransportMat_of_commute hSStar hS₂ hcommStar2
  have hD_comm : RStar * D = D * RStar := by
    have h1 := cfc_sqrt_comm hSStar.posSemidef hS₁ hcommStar1
    have h2 := cfc_sqrt_comm hSStar.posSemidef hS₂ hcommStar2
    dsimp only [D]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
  have hD_inv_comm : D * RStar⁻¹ = RStar⁻¹ * D := by
    calc
      D * RStar⁻¹ = RStar⁻¹ * (RStar * D) * RStar⁻¹ := by
        simp [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible]
      _ = RStar⁻¹ * (D * RStar) * RStar⁻¹ := by rw [hD_comm]
      _ = RStar⁻¹ * D := by simp [Matrix.mul_assoc, Matrix.mul_inv_of_invertible]
  have hV_diff : (gaussianLogMap mStar SStar m₁ S₁ - gaussianLogMap mStar SStar m₂ S₂).V =
      D * RStar⁻¹ := by
    simp only [XiSpace.sub_V, gaussianLogMap_V, hT₁, hT₂, D]
    rw [sub_sub_sub_cancel_right, Matrix.sub_mul]
  have ha_diff : (gaussianLogMap mStar SStar m₁ S₁ - gaussianLogMap mStar SStar m₂ S₂).a =
      (m₁ - m₂) - (D * RStar⁻¹).toEuclideanLin mStar := by
    simp only [XiSpace.sub_a, gaussianLogMap_a, hT₁, hT₂, D]
    rw [Matrix.sub_mul, map_sub, LinearMap.sub_apply]
    abel
  have hnorm_sq :
      xiNormSq mStar SStar
          (gaussianLogMap mStar SStar m₁ S₁ - gaussianLogMap mStar SStar m₂ S₂) =
        ‖m₁ - m₂‖ ^ 2 + ((CFC.sqrt S₁ - CFC.sqrt S₂) ^ 2).trace := by
    rw [xiNormSq_def, ha_diff, hV_diff, sub_add_cancel]
    congr 2
    have hSt : RStar * RStar = SStar := CFC.sqrt_mul_sqrt_self SStar hSStar.posSemidef.nonneg
    calc
      D * RStar⁻¹ * SStar * (D * RStar⁻¹) =
          D * RStar⁻¹ * (RStar * RStar) * (RStar⁻¹ * D) := by rw [hSt, hD_inv_comm]
      _ = D * (RStar⁻¹ * RStar) * (RStar * RStar⁻¹) * D := by simp [Matrix.mul_assoc]
      _ = D ^ 2 := by
        simp [sq, Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible]
  rw [hw, xiNorm_def, hnorm_sq]

/-- **Pushforward-coupling upper bound** (Appendix A, nonnegative sectional curvature of the
Wasserstein space): $d_W(\mu_1, \mu_2) \le \|\varphi_{\mu_*}(\mu_1) -
\varphi_{\mu_*}(\mu_2)\|_{(m_*, \Sigma_*)}$ for all
$\mu_1, \mu_2 \in \mathcal{G}(\mathbb{R}^d)$. -/
theorem wassersteinDistGaussian_le_xiNorm_sub (mStar : EuclideanSpace ℝ (Fin d))
    {SStar S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hSStar : SStar.PosDef) (hS₁ : S₁.PosSemidef)
    (hS₂ : S₂.PosSemidef) (m₁ m₂ : EuclideanSpace ℝ (Fin d)) :
    wassersteinDistGaussian m₁ S₁ m₂ S₂ ≤
      xiNorm mStar SStar
        (gaussianLogMap mStar SStar m₁ S₁ - gaussianLogMap mStar SStar m₂ S₂) := by
  let μStar := multivariateGaussian mStar SStar
  let T₁ := TauCeti.Probability.affineGeometricMean SStar S₁ mStar m₁
  let T₂ := TauCeti.Probability.affineGeometricMean SStar S₂ mStar m₂
  let x₁ := gaussianLogMap mStar SStar m₁ S₁
  let x₂ := gaussianLogMap mStar SStar m₂ S₂
  let π := μStar.map (fun z ↦ (T₁ z, T₂ z))
  have hT₁m : Measurable T₁ := TauCeti.Probability.measurable_affineGeometricMean SStar S₁ mStar m₁
  have hT₂m : Measurable T₂ := TauCeti.Probability.measurable_affineGeometricMean SStar S₂ mStar m₂
  have hπ : TauCeti.IsCoupling π (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hT₁m.aemeasurable hT₂m.aemeasurable
      (TauCeti.Probability.map_affineGeometricMean_multivariateGaussian mStar m₁ hSStar hS₁)
      (TauCeti.Probability.map_affineGeometricMean_multivariateGaussian mStar m₂ hSStar hS₂)
  have hdiff (z : EuclideanSpace ℝ (Fin d)) :
      T₁ z - T₂ z = (x₁ - x₂).a + (x₁ - x₂).V.toEuclideanLin z := by
    have h1 : T₁ z = x₁.a + x₁.V.toEuclideanLin z + z := by
      dsimp only [T₁, x₁]
      rw [TauCeti.Probability.affineGeometricMean_sub, gaussianLogMap_a, gaussianLogMap_V,
        gaussianTransportMat_def, map_sub, map_sub, LinearMap.sub_apply, Matrix.toLpLin_one,
        LinearMap.id_apply]
      abel
    have h2 : T₂ z = x₂.a + x₂.V.toEuclideanLin z + z := by
      dsimp only [T₂, x₂]
      rw [TauCeti.Probability.affineGeometricMean_sub, gaussianLogMap_a, gaussianLogMap_V,
        gaussianTransportMat_def, map_sub, map_sub, LinearMap.sub_apply, Matrix.toLpLin_one,
        LinearMap.id_apply]
      abel
    rw [h1, h2, XiSpace.sub_a, XiSpace.sub_V, map_sub, LinearMap.sub_apply]
    abel
  have hmem : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ T₁ z - T₂ z) 2 μStar := by
    have haff : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦
        (x₁ - x₂).a + (x₁ - x₂).V.toEuclideanLin z) 2 μStar :=
      (memLp_const (x₁ - x₂).a).add
        ((x₁ - x₂).V.toEuclideanLin.toContinuousLinearMap.comp_memLp' IsGaussian.memLp_two_id)
    simpa only [hdiff] using haff
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖T₁ z - T₂ z‖ ^ 2) μStar :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hint_eq : ∫ z, ‖T₁ z - T₂ z‖ ^ 2 ∂μStar = xiNormSq mStar SStar (x₁ - x₂) := by
    rw [← xiInner_self_eq_xiNormSq,
      xiInner_eq_integral_multivariateGaussian mStar hSStar.posSemidef (x₁ - x₂) (x₁ - x₂)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [hdiff z, real_inner_self_eq_norm_sq]
  have hw_sq :
      TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) ^
          (2 : ℝ) ≤ ENNReal.ofReal (xiNormSq mStar SStar (x₁ - x₂)) := by
    calc
      TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) ^
          (2 : ℝ) ≤ ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ≥0∞).toReal ∂π := by
            simpa only [ENNReal.toReal_ofNat] using
              TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
                ENNReal.ofNat_ne_top hπ
      _ = ∫⁻ z, edist (T₁ z) (T₂ z) ^ (2 : ℝ) ∂μStar := by
            rw [ENNReal.toReal_ofNat, lintegral_map (by fun_prop) (hT₁m.prodMk hT₂m)]
      _ = ENNReal.ofReal (∫ z, ‖T₁ z - T₂ z‖ ^ 2 ∂μStar) := by
            have hconv : (fun z : EuclideanSpace ℝ (Fin d) ↦ edist (T₁ z) (T₂ z) ^ (2 : ℝ)) =
                fun z ↦ ENNReal.ofReal (‖T₁ z - T₂ z‖ ^ 2) := by
              funext z
              rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
            rw [hconv]
            exact (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)).symm
      _ = ENNReal.ofReal (xiNormSq mStar SStar (x₁ - x₂)) := by rw [hint_eq]
  have hw_edist :
      TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) ≤
        ENNReal.ofReal (xiNorm mStar SStar (x₁ - x₂)) := by
    have hnn := xiNormSq_nonneg mStar hSStar.posSemidef (x₁ - x₂)
    calc
      TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
          (TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) ^
            (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ ENNReal.ofReal (xiNormSq mStar SStar (x₁ - x₂)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hw_sq (by norm_num)
      _ = ENNReal.ofReal (xiNorm mStar SStar (x₁ - x₂)) := by
          rw [xiNorm_def, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num)]
  rw [wassersteinDistGaussian_def, ← ENNReal.toReal_ofReal (xiNorm_nonneg mStar SStar (x₁ - x₂))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hw_edist

end Proposition1

/-! ### 4. Linear Regression Operators, Low-Rank Symmetry, and Scalar Response Model -/

section RegressionOperators

@[simp]
theorem xiToAugMat_zero (d : ℕ) : xiToAugMat (0 : XiSpace d) = 0 := by
  ext p q
  refine Fin.cases ?_ (fun j ↦ ?_) q <;> simp

theorem xiToAugMat_add {d : ℕ} (X Y : XiSpace d) :
    xiToAugMat (X + Y) = xiToAugMat X + xiToAugMat Y := by
  ext p q
  refine Fin.cases ?_ (fun j ↦ ?_) q <;> simp

theorem xiToAugMat_smul {d : ℕ} (c : ℝ) (X : XiSpace d) :
    xiToAugMat (c • X) = c • xiToAugMat X := by
  ext p q
  refine Fin.cases ?_ (fun j ↦ ?_) q <;> simp

@[simp]
theorem tensorContract₂_zero_left {d₁ d₂ : ℕ} (B : Tensor4 d₁ d₂) :
    tensorContract₂ (0 : Matrix (Fin d₁) (Fin (d₁ + 1)) ℝ) B = 0 := by
  ext r s
  simp

theorem tensorContract₂_add_left {d₁ d₂ : ℕ}
    (A₁ A₂ : Matrix (Fin d₁) (Fin (d₁ + 1)) ℝ) (B : Tensor4 d₁ d₂) :
    tensorContract₂ (A₁ + A₂) B = tensorContract₂ A₁ B + tensorContract₂ A₂ B := by
  ext r s
  simp [add_mul, Finset.sum_add_distrib]

theorem tensorContract₂_smul_left {d₁ d₂ : ℕ} (c : ℝ)
    (A : Matrix (Fin d₁) (Fin (d₁ + 1)) ℝ) (B : Tensor4 d₁ d₂) :
    tensorContract₂ (c • A) B = c • tensorContract₂ A B := by
  ext r s
  simp [Finset.mul_sum, mul_assoc]

@[simp]
theorem gammaLin_zero {d₁ d₂ : ℕ} (B : Tensor4 d₁ d₂) (hB : IsBasicTensor B) :
    gammaLin B hB 0 = 0 := by
  ext r
  · simp [gammaAugMat_def]
  · simp [gammaAugMat_def]

theorem gammaLin_add {d₁ d₂ : ℕ} (B : Tensor4 d₁ d₂) (hB : IsBasicTensor B)
    (X Y : XiSpace d₁) :
    gammaLin B hB (X + Y) = gammaLin B hB X + gammaLin B hB Y := by
  ext r
  · simp only [gammaLin_a, XiSpace.add_a, PiLp.add_apply, gammaAugMat_def, xiToAugMat_add,
      tensorContract₂_add_left, Matrix.add_apply]
  · simp only [gammaLin_V, XiSpace.add_V, Matrix.add_apply, gammaAugMat_def, xiToAugMat_add,
      tensorContract₂_add_left]

theorem gammaLin_smul {d₁ d₂ : ℕ} (B : Tensor4 d₁ d₂) (hB : IsBasicTensor B)
    (c : ℝ) (X : XiSpace d₁) :
    gammaLin B hB (c • X) = c • gammaLin B hB X := by
  ext r
  · simp only [gammaLin_a, XiSpace.smul_a, PiLp.smul_apply, gammaAugMat_def, xiToAugMat_smul,
      tensorContract₂_smul_left, Matrix.smul_apply]
  · simp only [gammaLin_V, XiSpace.smul_V, Matrix.smul_apply, gammaAugMat_def, xiToAugMat_smul,
      tensorContract₂_smul_left]

/-- **Fréchet-mean preservation** (Section 3.2.1): $\Gamma_{\mathcal{G}, \mathbb{B}}(\nu_{1\oplus})
= \nu_{2\oplus}$. -/
theorem gammaGaussian_frechetMean {d₁ d₂ : ℕ} (m₁Star : EuclideanSpace ℝ (Fin d₁))
    {S₁Star : Matrix (Fin d₁) (Fin d₁) ℝ} (hS₁Star : S₁Star.PosDef)
    (m₂Star : EuclideanSpace ℝ (Fin d₂)) (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ)
    (B : Tensor4 d₁ d₂) (hB : IsBasicTensor B) :
    gammaGaussian m₁Star S₁Star m₂Star S₂Star B hB m₁Star S₁Star = (m₂Star, S₂Star) := by
  rw [gammaGaussian_def, gaussianLogMap_self m₁Star hS₁Star, gammaLin_zero, gaussianExpMap_zero]

/-- Every low-rank tensor $\mathbb{B} \in \mathcal{B}_{\mathrm{low}}$ belongs to the basic-model
parameter space $\mathcal{B}$ (Section 3.2.2). -/
theorem isLowRankTensor_isBasicTensor {d₁ d₂ K : ℕ} {B : Tensor4 d₁ d₂}
    (hB : IsLowRankTensor K B) : IsBasicTensor B := by
  obtain ⟨A₁, A₂, A₃, A₄, rfl⟩ := (isLowRankTensor_iff K B).mp hB
  exact blockTensor4_isBasicTensor A₁ A₂ A₃ A₄

/-- Scalar regression predictor $\langle \varphi_{\nu_{1\oplus}}(N(m, \Sigma)), \mathbb{B}_0
\rangle$ for the Gaussian distribution-to-scalar linear regression model (Remark 1, Eq. (25),
`draft_arXiv.tex:530-541`). -/
@[expose, nolint defsWithUnderscore]
def scalarRegressionPred {d : ℕ}
    (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) (B₀ : Matrix (Fin d) (Fin (d + 1)) ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  matInner (xiToAugMat (gaussianLogMap mStar SStar m S)) B₀

/-- Definitional unfolding of `scalarRegressionPred`. -/
theorem scalarRegressionPred_def {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) (B₀ : Matrix (Fin d) (Fin (d + 1)) ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    scalarRegressionPred mStar SStar B₀ m S =
      matInner (xiToAugMat (gaussianLogMap mStar SStar m S)) B₀ := rfl

theorem matInner_xiToAugMat_zero {d : ℕ} (B₀ : Matrix (Fin d) (Fin (d + 1)) ℝ) :
    matInner (xiToAugMat (0 : XiSpace d)) B₀ = 0 := by
  simp [matInner_def]

theorem matInner_xiToAugMat_add {d : ℕ} (X Y : XiSpace d)
    (B₀ : Matrix (Fin d) (Fin (d + 1)) ℝ) :
    matInner (xiToAugMat (X + Y)) B₀ =
      matInner (xiToAugMat X) B₀ + matInner (xiToAugMat Y) B₀ := by
  simp [matInner_def, xiToAugMat_add, add_mul, Finset.sum_add_distrib]

theorem matInner_xiToAugMat_smul {d : ℕ} (c : ℝ) (X : XiSpace d)
    (B₀ : Matrix (Fin d) (Fin (d + 1)) ℝ) :
    matInner (xiToAugMat (c • X)) B₀ = c * matInner (xiToAugMat X) B₀ := by
  simp [matInner_def, xiToAugMat_smul, Finset.mul_sum, mul_assoc]

@[simp]
theorem scalarRegressionPred_zero {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    scalarRegressionPred mStar SStar 0 m S = 0 := by
  simp [scalarRegressionPred_def, matInner_def]

theorem scalarRegressionPred_add {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) (B₁ B₂ : Matrix (Fin d) (Fin (d + 1)) ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    scalarRegressionPred mStar SStar (B₁ + B₂) m S =
      scalarRegressionPred mStar SStar B₁ m S + scalarRegressionPred mStar SStar B₂ m S := by
  simp [scalarRegressionPred_def, matInner_def, mul_add, Finset.sum_add_distrib]

theorem scalarRegressionPred_smul {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (B₀ : Matrix (Fin d) (Fin (d + 1)) ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    scalarRegressionPred mStar SStar (c • B₀) m S =
      c * scalarRegressionPred mStar SStar B₀ m S := by
  simp [scalarRegressionPred_def, matInner_def, Finset.mul_sum, mul_left_comm]

@[simp]
theorem scalarRegressionPred_frechetMean {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    {SStar : Matrix (Fin d) (Fin d) ℝ} (hSStar : SStar.PosDef)
    (B₀ : Matrix (Fin d) (Fin (d + 1)) ℝ) :
    scalarRegressionPred mStar SStar B₀ mStar SStar = 0 := by
  rw [scalarRegressionPred_def, gaussianLogMap_self mStar hSStar, matInner_xiToAugMat_zero]

end RegressionOperators

/-! ### 5. Elliptically Symmetric Extension (Section 3.4) -/

section EllipticalExtension

variable {d : ℕ}

private def orthToLinearIsometryEquiv (U : Matrix (Fin d) (Fin d) ℝ) (hU : Uᵀ * U = 1) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearEquiv :=
    { toFun := U.toEuclideanLin
      invFun := Uᵀ.toEuclideanLin
      left_inv := fun x ↦ by
        calc
          Uᵀ.toEuclideanLin (U.toEuclideanLin x) = (Uᵀ * U).toEuclideanLin x := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
          _ = x := by rw [hU]; simp
      right_inv := fun x ↦ by
        calc
          U.toEuclideanLin (Uᵀ.toEuclideanLin x) = (U * Uᵀ).toEuclideanLin x := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
          _ = x := by rw [mul_eq_one_comm.mp hU]; simp
      map_add' := map_add _
      map_smul' := map_smul _ }
  norm_map' x := by
    have hsq : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      have Uh : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
      calc
        ‖U.toEuclideanLin x‖ ^ 2 = ⟪U.toEuclideanLin x, U.toEuclideanLin x⟫ :=
          (real_inner_self_eq_norm_sq _).symm
        _ = ⟪x, Uᵀ.toEuclideanLin (U.toEuclideanLin x)⟫ := by
          rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Uh]
        _ = ⟪x, (Uᵀ * U).toEuclideanLin x⟫ := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        _ = ‖x‖ ^ 2 := by rw [hU]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma memLp_ellipticalTransform {Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q) (m : EuclideanSpace ℝ (Fin d))
    (P : Matrix (Fin d) (Fin d) ℝ) :
    MemLp (ellipticalTransform m P) 2 Q := by
  have hlin : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ P.toEuclideanLin z) 2 Q :=
    P.toEuclideanLin.toContinuousLinearMap.comp_memLp' hQ
  change MemLp (fun z ↦ P.toEuclideanLin z + m) 2 Q
  exact hlin.add (memLp_const m)

private lemma memLp_id_map_ellipticalTransform {Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q) (m : EuclideanSpace ℝ (Fin d))
    (P : Matrix (Fin d) (Fin d) ℝ) :
    MemLp id 2 (Q.map (ellipticalTransform m P)) :=
  (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_ellipticalTransform m P).aemeasurable).mpr (memLp_ellipticalTransform hQ m P)

private lemma integral_id_map_ellipticalTransform {Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q) (hQ_mean : ∫ z, z ∂Q = 0)
    (m : EuclideanSpace ℝ (Fin d)) (P : Matrix (Fin d) (Fin d) ℝ) :
    ∫ y, y ∂(Q.map (ellipticalTransform m P)) = m := by
  rw [show (∫ y, y ∂(Q.map (ellipticalTransform m P))) =
      ∫ y, id y ∂(Q.map (ellipticalTransform m P)) from rfl,
    integral_map (measurable_ellipticalTransform m P).aemeasurable aestronglyMeasurable_id]
  have hlin_int : ∫ z, P.toEuclideanLin z ∂Q = 0 := by
    have hcomp := P.toEuclideanLin.toContinuousLinearMap.integral_comp_comm
      (hQ.integrable one_le_two)
    change ∫ z, P.toEuclideanLin.toContinuousLinearMap (id z) ∂Q = 0
    rw [hcomp, show ∫ z, id z ∂Q = 0 from hQ_mean, map_zero]
  have hlin_intable : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ P.toEuclideanLin z) Q :=
    (P.toEuclideanLin.toContinuousLinearMap.comp_memLp' hQ).integrable one_le_two
  simp only [id_eq, ellipticalTransform_apply]
  rw [integral_add hlin_intable (integrable_const m), hlin_int, integral_const,
    probReal_univ, one_smul, zero_add]

private lemma covMatrix_map_ellipticalTransform {Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q) (hQ_mean : ∫ z, z ∂Q = 0)
    (hQ_cov : TauCeti.covMatrix Q = 1) (m : EuclideanSpace ℝ (Fin d))
    (P : Matrix (Fin d) (Fin d) ℝ) :
    TauCeti.covMatrix (Q.map (ellipticalTransform m P)) = P * Pᵀ := by
  have hcoord (k : Fin d) : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) 2 Q := by
    simpa only [Function.comp_def, id_eq, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hQ
  have hcoord_mean (k : Fin d) : ∫ z, z k ∂Q = 0 := by
    simpa only [id_eq, EuclideanSpace.coe_proj, hQ_mean, PiLp.zero_apply] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm (hQ.integrable one_le_two)
  have hsecond (k l : Fin d) : ∫ z, z k * z l ∂Q = (1 : Matrix (Fin d) (Fin d) ℝ) k l := by
    have hcov_kl : cov[fun z : EuclideanSpace ℝ (Fin d) ↦ z k, fun z ↦ z l; Q] =
        (1 : Matrix (Fin d) (Fin d) ℝ) k l := by
      simpa [TauCeti.covMatrix_apply] using congrFun (congrFun hQ_cov k) l
    rw [covariance_eq_sub (hcoord k) (hcoord l), hcoord_mean k, hcoord_mean l] at hcov_kl
    simpa using hcov_kl
  refine Matrix.ext fun i j ↦ ?_
  rw [TauCeti.covMatrix_apply]
  have hcm := covariance_map (μ := Q)
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
    (measurable_ellipticalTransform m P).aemeasurable
  simp only [EuclideanSpace.coe_proj, Function.comp_def] at hcm
  rw [hcm]
  have hfi : (fun z : EuclideanSpace ℝ (Fin d) ↦ (ellipticalTransform m P z) i) =
      fun z ↦ (∑ k : Fin d, P i k * z k) + m i := by
    funext z; simp [ellipticalTransform_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hfj : (fun z : EuclideanSpace ℝ (Fin d) ↦ (ellipticalTransform m P z) j) =
      fun z ↦ (∑ l : Fin d, P j l * z l) + m j := by
    funext z; simp [ellipticalTransform_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hmem_i : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ k : Fin d, P i k * z k) 2 Q :=
    memLp_finsetSum Finset.univ fun k _ ↦ (hcoord k).const_mul (P i k)
  have hmem_j : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ l : Fin d, P j l * z l) 2 Q :=
    memLp_finsetSum Finset.univ fun l _ ↦ (hcoord l).const_mul (P j l)
  have hmi : ∫ z, (∑ k : Fin d, P i k * z k) ∂Q = 0 := by
    rw [integral_finsetSum _ fun k _ ↦ ((hcoord k).integrable one_le_two).const_mul _]
    simp [integral_const_mul, hcoord_mean]
  have hmj : ∫ z, (∑ l : Fin d, P j l * z l) ∂Q = 0 := by
    rw [integral_finsetSum _ fun l _ ↦ ((hcoord l).integrable one_le_two).const_mul _]
    simp [integral_const_mul, hcoord_mean]
  change cov[fun z ↦ (ellipticalTransform m P z) i, fun z ↦ (ellipticalTransform m P z) j; Q] = _
  rw [hfi, hfj, covariance_add_const_left (hmem_i.integrable one_le_two),
    covariance_add_const_right (hmem_j.integrable one_le_two),
    covariance_eq_sub hmem_i hmem_j, hmi, hmj, mul_zero, sub_zero]
  have hprod (z : EuclideanSpace ℝ (Fin d)) :
      (∑ k : Fin d, P i k * z k) * (∑ l : Fin d, P j l * z l) =
        ∑ p : Fin d × Fin d, P i p.1 * P j p.2 * (z p.1 * z p.2) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hint_p (p : Fin d × Fin d) :
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ P i p.1 * P j p.2 * (z p.1 * z p.2)) Q :=
    (((hcoord p.1).integrable_mul (hcoord p.2)).const_mul _)
  rw [integral_congr_ae (.of_forall fun z ↦ by
    change (∑ k : Fin d, P i k * z k) * (∑ l : Fin d, P j l * z l) = _
    exact hprod z)]
  rw [integral_finsetSum _ fun p _ ↦ hint_p p]
  simp only [Fintype.sum_prod_type, integral_const_mul, hsecond, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- **Section 3.4 Elliptically Symmetric Extension**: if $\mu_1, \mu_2$ belong to the same
elliptically symmetric family generated from a centered unit-covariance spherical base law $Q$
with dispersion matrices $P_1, P_2$ satisfying $P_1 P_1^\top = \Sigma_1$ and
$P_2 P_2^\top = \Sigma_2$, then their $2$-Wasserstein distance equals the Gelbrich/Gaussian
closed form $\sqrt{\|m_1 - m_2\|^2 + \mathrm{tr}(\Sigma_1 + \Sigma_2 -
2(\Sigma_1^{1/2}\Sigma_2\Sigma_1^{1/2})^{1/2})}$. -/
theorem wassersteinEDist_toReal_eq_sqrt_gaussianWassersteinSq_of_isEllipticalWith
    {Q μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hQ_mem : MemLp id 2 Q) (hQ_mean : ∫ z, z ∂Q = 0) (hQ_cov : TauCeti.covMatrix Q = 1)
    {m₁ m₂ : EuclideanSpace ℝ (Fin d)} {P₁ P₂ S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hμ₁ : IsEllipticalWith m₁ P₁ Q μ₁) (hμ₂ : IsEllipticalWith m₂ P₂ Q μ₂)
    (hP₁ : P₁ * P₁ᵀ = S₁) (hP₂ : P₂ * P₂ᵀ = S₂) :
    (TauCeti.wassersteinEDist 2 μ₁ μ₂).toReal =
      Real.sqrt (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) := by
  obtain ⟨hQ_sph, rfl⟩ := (isEllipticalWith_iff).mp hμ₁
  obtain ⟨_, rfl⟩ := (isEllipticalWith_iff).mp hμ₂
  have hS₁ : S₁.PosSemidef := by
    rw [← hP₁]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose P₁
  have hS₂ : S₂.PosSemidef := by
    rw [← hP₂]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose P₂
  have hmem₁ : MemLp id 2 (Q.map (ellipticalTransform m₁ P₁)) :=
    memLp_id_map_ellipticalTransform hQ_mem m₁ P₁
  have hmem₂ : MemLp id 2 (Q.map (ellipticalTransform m₂ P₂)) :=
    memLp_id_map_ellipticalTransform hQ_mem m₂ P₂
  have hm₁_eq : ∫ x, x ∂(Q.map (ellipticalTransform m₁ P₁)) = m₁ :=
    integral_id_map_ellipticalTransform hQ_mem hQ_mean m₁ P₁
  have hm₂_eq : ∫ y, y ∂(Q.map (ellipticalTransform m₂ P₂)) = m₂ :=
    integral_id_map_ellipticalTransform hQ_mem hQ_mean m₂ P₂
  have hcov₁_eq : TauCeti.covMatrix (Q.map (ellipticalTransform m₁ P₁)) = S₁ := by
    rw [covMatrix_map_ellipticalTransform hQ_mem hQ_mean hQ_cov m₁ P₁, hP₁]
  have hcov₂_eq : TauCeti.covMatrix (Q.map (ellipticalTransform m₂ P₂)) = S₂ := by
    rw [covMatrix_map_ellipticalTransform hQ_mem hQ_mean hQ_cov m₂ P₂, hP₂]
  have hlower :
      ENNReal.ofReal (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) ≤
        TauCeti.wassersteinEDist 2
          (Q.map (ellipticalTransform m₁ P₁)) (Q.map (ellipticalTransform m₂ P₂)) ^ (2 : ℝ) := by
    simpa only [hm₁_eq, hm₂_eq, hcov₁_eq, hcov₂_eq] using
      MeasureTheory.gelbrich_le_wassersteinEDist_sq hmem₁ hmem₂
  obtain ⟨U, hU, hUmax⟩ := Matrix.exists_orthogonal_mem_traceMaximizerSet (P₁ᵀ * P₂)
  let Uiso := orthToLinearIsometryEquiv U hU
  let T₁ := ellipticalTransform m₁ P₁
  let T₂ := fun z : EuclideanSpace ℝ (Fin d) ↦ ellipticalTransform m₂ P₂ (Uiso z)
  let π := Q.map (fun z ↦ (T₁ z, T₂ z))
  have hT₁m : Measurable T₁ := measurable_ellipticalTransform m₁ P₁
  have hT₂m : Measurable T₂ :=
    (measurable_ellipticalTransform m₂ P₂).comp Uiso.continuous.measurable
  have hT₂_map : Q.map T₂ = Q.map (ellipticalTransform m₂ P₂) := by
    change Q.map (ellipticalTransform m₂ P₂ ∘ Uiso) = _
    rw [← Measure.map_map (measurable_ellipticalTransform m₂ P₂) Uiso.continuous.measurable,
      hQ_sph.map_eq Uiso]
  have hπ : TauCeti.IsCoupling π
      (Q.map (ellipticalTransform m₁ P₁)) (Q.map (ellipticalTransform m₂ P₂)) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hT₁m.aemeasurable hT₂m.aemeasurable rfl hT₂_map
  have hdiff (z : EuclideanSpace ℝ (Fin d)) :
      T₁ z - T₂ z = (m₁ - m₂) + (P₁ - P₂ * U).toEuclideanLin z := by
    have hUapply : P₂.toEuclideanLin (Uiso z) = (P₂ * U).toEuclideanLin z := by
      simp [Uiso, orthToLinearIsometryEquiv, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    dsimp only [T₁, T₂]
    rw [ellipticalTransform_apply, ellipticalTransform_apply, hUapply,
      map_sub Matrix.toEuclideanLin, LinearMap.sub_apply]
    abel
  have hmem_diff : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ T₁ z - T₂ z) 2 Q := by
    have haff : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦
        (m₁ - m₂) + (P₁ - P₂ * U).toEuclideanLin z) 2 Q :=
      (memLp_const (m₁ - m₂)).add
        ((P₁ - P₂ * U).toEuclideanLin.toContinuousLinearMap.comp_memLp' hQ_mem)
    simpa only [hdiff] using haff
  have hint_diff : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖T₁ z - T₂ z‖ ^ 2) Q :=
    (memLp_two_iff_integrable_sq_norm hmem_diff.aestronglyMeasurable).mp hmem_diff
  have hsecond_id : secondMomentMatrix Q id = 1 := by
    have hmean_id : ∫ ω, id ω ∂Q = 0 := hQ_mean
    rw [secondMomentMatrix_eq_covMatrix_add_outer hQ_mem, Measure.map_id, hQ_cov, hmean_id]
    ext i j
    simp
  have hcost : ∫ z, ‖T₁ z - T₂ z‖ ^ 2 ∂Q = TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ := by
    open scoped Matrix.Norms.Frobenius in
    have hexp (z : EuclideanSpace ℝ (Fin d)) :
        ‖(m₁ - m₂) + (P₁ - P₂ * U).toEuclideanLin z‖ ^ 2 =
          ‖m₁ - m₂‖ ^ 2 + 2 * ⟪m₁ - m₂, (P₁ - P₂ * U).toEuclideanLin z⟫ +
            ‖(P₁ - P₂ * U).toEuclideanLin z‖ ^ 2 := by
      rw [norm_add_sq_real]
    have hL_diff : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦
        (P₁ - P₂ * U).toEuclideanLin z) 2 Q :=
      (P₁ - P₂ * U).toEuclideanLin.toContinuousLinearMap.comp_memLp' hQ_mem
    have hlin_zero : ∫ z, 2 * ⟪m₁ - m₂, (P₁ - P₂ * U).toEuclideanLin z⟫ ∂Q = 0 := by
      have hi : ∫ z, ⟪m₁ - m₂, (P₁ - P₂ * U).toEuclideanLin z⟫ ∂Q = 0 := by
        rw [integral_inner (hL_diff.integrable one_le_two)]
        have hcomp := (P₁ - P₂ * U).toEuclideanLin.toContinuousLinearMap.integral_comp_comm
          (hQ_mem.integrable one_le_two)
        have hL0 : ∫ z, (P₁ - P₂ * U).toEuclideanLin z ∂Q = 0 := by
          change ∫ z, (P₁ - P₂ * U).toEuclideanLin.toContinuousLinearMap (id z) ∂Q = 0
          rw [hcomp, show ∫ z, id z ∂Q = 0 from hQ_mean, map_zero]
        rw [hL0, inner_zero_right]
      rw [integral_const_mul, hi, mul_zero]
    have hquad_norm : ∫ z, ‖(P₁ - P₂ * U).toEuclideanLin z‖ ^ 2 ∂Q = ‖P₁ - P₂ * U‖ ^ 2 := by
      have h := integral_norm_mulVec_sq hQ_mem (P₁ - P₂ * U)
      simpa only [id_eq, hsecond_id, Matrix.mul_one,
        ← Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self (P₁ - P₂ * U)] using h
    have h_i1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ ‖m₁ - m₂‖ ^ 2) Q :=
      integrable_const _
    have h_i2 : Integrable
        (fun z : EuclideanSpace ℝ (Fin d) ↦ 2 * ⟪m₁ - m₂, (P₁ - P₂ * U).toEuclideanLin z⟫) Q :=
      ((hL_diff.integrable one_le_two).const_inner (m₁ - m₂)).const_mul 2
    have h_i3 : Integrable
        (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖(P₁ - P₂ * U).toEuclideanLin z‖ ^ 2) Q :=
      hL_diff.norm.integrable_sq
    rw [integral_congr_ae (.of_forall fun z ↦ by rw [hdiff z, hexp z]),
      integral_add
        (f := fun z ↦ ‖m₁ - m₂‖ ^ 2 + 2 * ⟪m₁ - m₂, (P₁ - P₂ * U).toEuclideanLin z⟫)
        (h_i1.add h_i2) h_i3,
      integral_add (f := fun _ ↦ ‖m₁ - m₂‖ ^ 2) h_i1 h_i2,
      integral_const, probReal_univ, one_smul, hlin_zero, add_zero, hquad_norm,
      Matrix.frobenius_sub_mul_sq_eq P₁ P₂ hU, (Matrix.mem_traceMaximizerSet_iff.mp hUmax).2,
      ← hP₁, ← hP₂, Matrix.gaussianWassersteinSq_eq_frobenius_sub_nuclearNorm]
    ring
  have hupper :
      TauCeti.wassersteinEDist 2
          (Q.map (ellipticalTransform m₁ P₁)) (Q.map (ellipticalTransform m₂ P₂)) ^ (2 : ℝ) ≤
        ENNReal.ofReal (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) := by
    calc
      TauCeti.wassersteinEDist 2
          (Q.map (ellipticalTransform m₁ P₁)) (Q.map (ellipticalTransform m₂ P₂)) ^ (2 : ℝ) ≤
          ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ≥0∞).toReal ∂π := by
            simpa only [ENNReal.toReal_ofNat] using
              TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
                ENNReal.ofNat_ne_top hπ
      _ = ∫⁻ z, edist (T₁ z) (T₂ z) ^ (2 : ℝ) ∂Q := by
            rw [ENNReal.toReal_ofNat, lintegral_map (by fun_prop) (hT₁m.prodMk hT₂m)]
      _ = ENNReal.ofReal (∫ z, ‖T₁ z - T₂ z‖ ^ 2 ∂Q) := by
            have hconv : (fun z : EuclideanSpace ℝ (Fin d) ↦ edist (T₁ z) (T₂ z) ^ (2 : ℝ)) =
                fun z ↦ ENNReal.ofReal (‖T₁ z - T₂ z‖ ^ 2) := by
              funext z
              rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
            rw [hconv]
            exact (ofReal_integral_eq_lintegral_ofReal hint_diff
              (.of_forall fun _ ↦ sq_nonneg _)).symm
      _ = ENNReal.ofReal (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) := by rw [hcost]
  have heq_sq := le_antisymm hupper hlower
  have hnn := MeasureTheory.gaussianWassersteinSq_nonneg_of_posSemidef hS₁ hS₂ m₁ m₂
  have heq_edist :
      TauCeti.wassersteinEDist 2
          (Q.map (ellipticalTransform m₁ P₁)) (Q.map (ellipticalTransform m₂ P₂)) =
        ENNReal.ofReal (Real.sqrt (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂)) := by
    calc
      TauCeti.wassersteinEDist 2
          (Q.map (ellipticalTransform m₁ P₁)) (Q.map (ellipticalTransform m₂ P₂)) =
          (TauCeti.wassersteinEDist 2
            (Q.map (ellipticalTransform m₁ P₁)) (Q.map (ellipticalTransform m₂ P₂)) ^
              (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.rpow_mul]; norm_num
      _ = ENNReal.ofReal (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) ^ (1 / 2 : ℝ) := by
          rw [heq_sq]
      _ = ENNReal.ofReal (Real.sqrt (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂)) := by
          rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num)]
  rw [heq_edist, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Specialization of `wassersteinEDist_toReal_eq_sqrt_gaussianWassersteinSq_of_isEllipticalWith`
to positive-definite scale matrices `S₁, S₂` with canonical dispersion factors `CFC.sqrt S₁` and
`CFC.sqrt S₂` (noting that such `μ₁, μ₂` satisfy `IsEllipticallySymmetric`). -/
theorem wassersteinEDist_toReal_eq_sqrt_gaussianWassersteinSq_of_elliptical_posDef
    {Q μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hQ_mem : MemLp id 2 Q) (hQ_mean : ∫ z, z ∂Q = 0) (hQ_cov : TauCeti.covMatrix Q = 1)
    {m₁ m₂ : EuclideanSpace ℝ (Fin d)} {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hμ₁ : IsEllipticalWith m₁ (CFC.sqrt S₁) Q μ₁)
    (hμ₂ : IsEllipticalWith m₂ (CFC.sqrt S₂) Q μ₂) :
    IsEllipticallySymmetric μ₁ ∧ IsEllipticallySymmetric μ₂ ∧
      (TauCeti.wassersteinEDist 2 μ₁ μ₂).toReal =
        Real.sqrt (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) := by
  have hP₁ : CFC.sqrt S₁ * (CFC.sqrt S₁)ᵀ = S₁ := by
    have hH : (CFC.sqrt S₁)ᵀ = CFC.sqrt S₁ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₁)).isHermitian.eq
    rw [hH]; exact CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg
  have hP₂ : CFC.sqrt S₂ * (CFC.sqrt S₂)ᵀ = S₂ := by
    have hH : (CFC.sqrt S₂)ᵀ = CFC.sqrt S₂ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₂)).isHermitian.eq
    rw [hH]; exact CFC.sqrt_mul_sqrt_self S₂ hS₂.posSemidef.nonneg
  refine ⟨⟨m₁, CFC.sqrt S₁, Q, inferInstance, hμ₁⟩, ⟨m₂, CFC.sqrt S₂, Q, inferInstance, hμ₂⟩, ?_⟩
  exact wassersteinEDist_toReal_eq_sqrt_gaussianWassersteinSq_of_isEllipticalWith
    hQ_mem hQ_mean hQ_cov hμ₁ hμ₂ hP₁ hP₂

end EllipticalExtension

end Papers.arxiv_2307_06137

end
