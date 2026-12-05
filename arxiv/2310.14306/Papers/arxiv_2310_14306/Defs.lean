module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Yang and Zhengtao Gui,
   "An introduction on the multivariate normal-ratio distribution", arXiv:2310.14306,
   https://arxiv.org/abs/2310.14306. Original paper copyright (c) 2023 Sheng Yang and
   Zhengtao Gui, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Definitions for Multivariate Normal-Ratio Distributions (`arXiv:2310.14306`)

Core definitions, coordinate APIs, regularity lemmas, and positive-definiteness estimates for
*An introduction on the multivariate normal-ratio distribution* by Sheng Yang and Zhengtao Gui
(`main.tex`, `arXiv:2310.14306`).

## Main declarations

- **Ratio transformation & distribution (Sections 1–2)**: `ratioDirection`, `ratioTransform`,
  `normalRatioMap`, `normalRatioMeasure`, `isProbabilityMeasure_normalRatioMeasure`.
- **Normalizing constants & densities (Sections 1–2)**: `normalRatioNormConst`,
  `normalRatioNormConstLit`, `multivariateGaussianPDFLitReal`, `jointRatioPDFReal`,
  `normalRatioPDFReal`, `normalRatioPDF`, `normalRatioPDFLitReal`.
- **Quadratic completion & positivity (Section 2.1)**: `ratioQuadM`, `ratioQuadK`, `ratioQuadL`,
  `ratioShiftB`, `ratioDiscrA`, `ratioQuadM_pos`, `ratioQuadL_ge_one`,
  `ratioDiscrA_eq_cauchySchwarz`, `ratioDiscrA_pos`.
- **Odd and even dimension density formulas (Sections 2.1–2.2)**: `normalRatioPDFOdd`,
  `normalRatioPDFEven`, `normalRatioPDFEvenPos`, `normalRatioPDFEvenNegRepaired`,
  `normalRatioPDFEvenNegLit`, `normalRatioPDFEvenZero`, `normalRatioPDFEvenEvaluated`.
- **Normal approximation & bivariate example (Section 3)**: `ratioLinearMatrix`,
  `ratioLinearDiff`, `exampleMean3`, `exampleCov3`, `exampleThreshold2`, `exampleOutMean2`,
  `exampleOutCov2`, `exampleOutCov2Lit`.
- **Demand elasticity application (Section 4)**: `demandLinearModel`, `priceElasticity`,
  `incomeElasticity`, `elasticityPair`, `elasticityAffineMatrix`, `elasticityOffset`.

## Source correspondence

- **Section 1 & Section 2 (`\label{sec:meth}`)**: ratio map
  $Y = (x_2/x_1, \dots, x_p/x_1)$, ray parameterization $X = zW$ with
  $W' = (1, y_1, \dots, y_{p-1})$, joint density $h(z, Y)$, marginal density $g(Y)$, and quadratic
  parameters $M, K, L, b, a$.
- **Section 2.1**: odd-dimension closed form `normalRatioPDFOdd` using $\Gamma(j + 1/2)$.
- **Section 2.2**: even-dimension density formulas `normalRatioPDFEven`, `normalRatioPDFEvenPos`,
  `normalRatioPDFEvenNegRepaired`, `normalRatioPDFEvenNegLit`, boundary `normalRatioPDFEvenZero`,
  and evaluated form `normalRatioPDFEvenEvaluated` using `Real.Gamma` and
  `TauCeti.lowerIncompleteGamma`.
- **Section 3**: linear difference map `ratioLinearMatrix`, `ratioLinearDiff`, and the
  trivariate normal example (`exampleMean3`, `exampleCov3`, `exampleThreshold2`, `exampleOutMean2`,
  `exampleOutCov2`, `exampleOutCov2Lit`).
- **Section 4**: linear demand model `demandLinearModel`, elasticities `priceElasticity`,
  `incomeElasticity`, `elasticityPair`, and affine representation `elasticityAffineMatrix`,
  `elasticityOffset`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2310_14306

/-! ### 1. Ratio Transformation and Distribution -/

section RatioMaps

variable {d : ℕ}

/-- Direction vector $W = (1, y_1, \dots, y_d) \in \mathbb{R}^{d+1}$ associated to $y$. -/
def ratioDirection (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cons 1 y.ofLp)

theorem ratioDirection_def (y : EuclideanSpace ℝ (Fin d)) :
    ratioDirection y = WithLp.toLp 2 (Fin.cons 1 y.ofLp) := by rfl

@[simp, grind =]
theorem ratioDirection_zero (y : EuclideanSpace ℝ (Fin d)) : ratioDirection y 0 = 1 := by rfl

@[simp, grind =]
theorem ratioDirection_succ (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ratioDirection y (Fin.succ i) = y i := by rfl

@[simp]
theorem ratioDirection_ne_zero (y : EuclideanSpace ℝ (Fin d)) : ratioDirection y ≠ 0 := by
  intro h; have h0 : ratioDirection y 0 = (0 : EuclideanSpace ℝ (Fin (d + 1))) 0 := congrArg (· 0) h
  simp at h0

/-- `ratioDirection` is injective. -/
theorem ratioDirection_injective : Function.Injective (ratioDirection (d := d)) := by
  intro y₁ y₂ h; ext i
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v (Fin.succ i)) h

@[fun_prop]
theorem continuous_ratioDirection : Continuous (ratioDirection (d := d)) := by
  rw [funext (ratioDirection_def (d := d))]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simpa using (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
  · simpa using PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i

@[fun_prop]
theorem measurable_ratioDirection : Measurable (ratioDirection (d := d)) :=
  continuous_ratioDirection.measurable

/-- Ray parameterization $(z, y) \mapsto z \cdot (1, y_1, \dots, y_d) \in \mathbb{R}^{d+1}$. -/
def ratioTransform (z : ℝ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  z • ratioDirection y

theorem ratioTransform_def (z : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ratioTransform z y = z • ratioDirection y := by rfl

@[simp, grind =]
theorem ratioTransform_zero (z : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ratioTransform z y 0 = z := by
  simp [ratioTransform_def]

@[simp, grind =]
theorem ratioTransform_succ (z : ℝ) (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ratioTransform z y (Fin.succ i) = z * y i := by
  simp [ratioTransform_def]

@[fun_prop]
theorem continuous_ratioTransform :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ratioTransform p.1 p.2) := by
  simp only [ratioTransform_def]; fun_prop

@[fun_prop]
theorem measurable_ratioTransform :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ratioTransform p.1 p.2) :=
  continuous_ratioTransform.measurable

/-- Ratio map $x \mapsto (x_2/x_1, \dots, x_{d+1}/x_1)$ from $\mathbb{R}^{d+1}$ to $\mathbb{R}^d$,
taking totalized division value `0` on the hyperplane $\{x : x_0 = 0\}$. -/
def normalRatioMap (x : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ x (Fin.succ i) / x 0)

theorem normalRatioMap_def (x : EuclideanSpace ℝ (Fin (d + 1))) :
    normalRatioMap x = WithLp.toLp 2 (fun i : Fin d ↦ x (Fin.succ i) / x 0) := by rfl

@[simp, grind =]
theorem normalRatioMap_apply (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    normalRatioMap x i = x (Fin.succ i) / x 0 := by rfl

/-- `normalRatioMap` inverts `ratioTransform z` for every `z ≠ 0`. -/
theorem normalRatioMap_ratioTransform {z : ℝ} (hz : z ≠ 0) (y : EuclideanSpace ℝ (Fin d)) :
    normalRatioMap (ratioTransform z y) = y := by ext i; simp [mul_div_cancel_left₀ _ hz]

/-- `ratioTransform (x 0)` inverts `normalRatioMap` away from `{x | x 0 = 0}`. -/
theorem ratioTransform_normalRatioMap {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x 0 ≠ 0) :
    ratioTransform (x 0) (normalRatioMap x) = x := by
  ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [mul_div_cancel₀ _ hx]

/-- `normalRatioMap` is continuous away from `{x | x 0 = 0}`. -/
theorem continuousOn_normalRatioMap : ContinuousOn (normalRatioMap (d := d)) {x | x 0 ≠ 0} := by
  rw [funext (normalRatioMap_def (d := d))]; intro x hx
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).continuousAt.comp_continuousWithinAt ?_
  refine continuousWithinAt_pi.mpr fun i ↦ ?_
  exact ((PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) (Fin.succ i)).continuousAt.div
    (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) 0).continuousAt hx).continuousWithinAt

@[fun_prop]
theorem measurable_normalRatioMap : Measurable (normalRatioMap (d := d)) := by
  rw [funext (normalRatioMap_def (d := d))]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) (Fin.succ i)).measurable.div
        (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) 0).measurable)

/-- Law of the multivariate normal-ratio vector $Y = (x_2/x_1, \dots, x_{d+1}/x_1)$ when
$X \sim \mathcal{N}_{d+1}(\mu, S)$. -/
def normalRatioMeasure (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (multivariateGaussian μ S).map normalRatioMap

theorem normalRatioMeasure_def (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    normalRatioMeasure μ S = (multivariateGaussian μ S).map normalRatioMap := by rfl

/-- `normalRatioMeasure μ S` is a probability measure for all `μ` and `S`. -/
instance isProbabilityMeasure_normalRatioMeasure (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    IsProbabilityMeasure (normalRatioMeasure μ S) := by rw [normalRatioMeasure_def]; infer_instance

end RatioMaps

/-! ### 2. Normalizing Constants and Densities -/

section Densities

variable {d : ℕ}

/-- Standard multivariate Gaussian normalizing constant $(2\pi)^{-(d+1)/2} |S|^{-1/2}$. -/
def normalRatioNormConst (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : ℝ :=
  (2 * Real.pi) ^ (-((d + 1 : ℕ) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)

theorem normalRatioNormConst_def (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    normalRatioNormConst S =
      (2 * Real.pi) ^ (-((d + 1 : ℕ) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by rfl

/-- `normalRatioNormConst` is positive when `0 < S.det`. -/
theorem normalRatioNormConst_pos {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hdet : 0 < S.det) :
    0 < normalRatioNormConst S := by rw [normalRatioNormConst_def]; positivity

/-- `normalRatioNormConst` is nonnegative for every matrix `S`. -/
theorem normalRatioNormConst_nonneg (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    0 ≤ normalRatioNormConst S := by
  rw [normalRatioNormConst_def]
  have hdet : 0 ≤ S.det ^ (-(1 : ℝ) / 2) := by
    rcases le_or_gt 0 S.det with h | h
    · exact Real.rpow_nonneg h _
    · have harg : -(1 : ℝ) / 2 * Real.pi = -(Real.pi / 2) := by ring
      rw [Real.rpow_def_of_neg h, harg, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) hdet

@[fun_prop]
theorem measurable_normalRatioNormConst : Measurable (normalRatioNormConst (d := d)) := by
  rw [funext (normalRatioNormConst_def (d := d))]; fun_prop

/-- Source literal normalizing constant $((2\pi)^{(d+1)/2} |S|^{-1/2})^{-1}$ from Section 1 and
Section 2.1. -/
def normalRatioNormConstLit (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : ℝ :=
  ((2 * Real.pi) ^ (((d + 1 : ℕ) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))⁻¹

theorem normalRatioNormConstLit_def (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    normalRatioNormConstLit S =
      ((2 * Real.pi) ^ (((d + 1 : ℕ) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))⁻¹ := by rfl

/-- When `0 < S.det`, `normalRatioNormConstLit S` differs from `normalRatioNormConst S` by `S.det`.
-/
theorem normalRatioNormConstLit_eq_det_mul_normalRatioNormConst
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hdet : 0 < S.det) :
    normalRatioNormConstLit S = S.det * normalRatioNormConst S := by
  rw [normalRatioNormConstLit_def, normalRatioNormConst_def, mul_inv]
  have hpi : ((2 * Real.pi) ^ (((d + 1 : ℕ) : ℝ) / 2))⁻¹ =
      (2 * Real.pi) ^ (-((d + 1 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_neg (by positivity)]
    congr 1; ring
  have hdet1 : (S.det ^ (-(1 : ℝ) / 2))⁻¹ = S.det * S.det ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_neg hdet.le, ← Real.rpow_one_add' hdet.le (by norm_num)]
    congr 1; norm_num
  rw [hpi, hdet1]; ring

@[fun_prop]
theorem measurable_normalRatioNormConstLit : Measurable (normalRatioNormConstLit (d := d)) := by
  rw [funext (normalRatioNormConstLit_def (d := d))]; fun_prop

/-- Source literal multivariate Gaussian density using `normalRatioNormConstLit`. -/
def multivariateGaussianPDFLitReal (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  normalRatioNormConstLit S * Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2)

theorem multivariateGaussianPDFLitReal_def (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    multivariateGaussianPDFLitReal μ S x =
      normalRatioNormConstLit S * Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2) := by rfl

/-- Comparison between `multivariateGaussianPDFLitReal` and
`TauCeti.Probability.multivariateGaussianPDFReal`. -/
theorem multivariateGaussianPDFLitReal_eq_det_mul (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hdet : 0 < S.det)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    multivariateGaussianPDFLitReal μ S x =
      S.det * TauCeti.Probability.multivariateGaussianPDFReal μ S x := by
  rw [multivariateGaussianPDFLitReal_def,
    normalRatioNormConstLit_eq_det_mul_normalRatioNormConst hdet,
    TauCeti.Probability.multivariateGaussianPDFReal_def, normalRatioNormConst_def]
  simp only [Fintype.card_fin]; ring

@[fun_prop]
theorem continuous_multivariateGaussianPDFLitReal (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    Continuous (multivariateGaussianPDFLitReal μ S) := by
  rw [funext (multivariateGaussianPDFLitReal_def μ S)]; fun_prop

@[fun_prop]
theorem measurable_multivariateGaussianPDFLitReal (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    Measurable (multivariateGaussianPDFLitReal μ S) :=
  (continuous_multivariateGaussianPDFLitReal μ S).measurable

/-- Joint probability density function $h(z, y)$ of $(x_1, y)$ after $x = z W(y)$. -/
def jointRatioPDFReal (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (z : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  normalRatioNormConst S *
    Real.exp (-⟪ratioTransform z y - μ, S⁻¹.toEuclideanLin (ratioTransform z y - μ)⟫ / 2) *
    |z| ^ d

theorem jointRatioPDFReal_def (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (z : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    jointRatioPDFReal μ S z y = normalRatioNormConst S *
      Real.exp (-⟪ratioTransform z y - μ, S⁻¹.toEuclideanLin (ratioTransform z y - μ)⟫ / 2) *
      |z| ^ d := by rfl

/-- `jointRatioPDFReal` equals `multivariateGaussianPDFReal` along `ratioTransform` times `|z| ^ d`.
-/
theorem jointRatioPDFReal_eq_multivariateGaussianPDFReal (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (z : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    jointRatioPDFReal μ S z y =
      TauCeti.Probability.multivariateGaussianPDFReal μ S (ratioTransform z y) * |z| ^ d := by
  rw [jointRatioPDFReal_def, TauCeti.Probability.multivariateGaussianPDFReal_def,
    normalRatioNormConst_def]; simp only [Fintype.card_fin]

/-- `jointRatioPDFReal` is nonnegative everywhere. -/
theorem jointRatioPDFReal_nonneg (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (z : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ jointRatioPDFReal μ S z y := by
  rw [jointRatioPDFReal_def]
  exact mul_nonneg (mul_nonneg (normalRatioNormConst_nonneg S) (Real.exp_pos _).le)
    (pow_nonneg (abs_nonneg z) d)

@[fun_prop]
theorem continuous_jointRatioPDFReal (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ jointRatioPDFReal μ S p.1 p.2) := by
  simp_rw [jointRatioPDFReal_def]; fun_prop

@[fun_prop]
theorem measurable_jointRatioPDFReal (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ jointRatioPDFReal μ S p.1 p.2) :=
  (continuous_jointRatioPDFReal μ S).measurable

/-- Real-valued marginal density $g(y) = \int_{-\infty}^{\infty} h(z, y)\,dz$. -/
def normalRatioPDFReal (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z : ℝ, jointRatioPDFReal μ S z y

theorem normalRatioPDFReal_def (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    normalRatioPDFReal μ S y = ∫ z : ℝ, jointRatioPDFReal μ S z y := by rfl

/-- `normalRatioPDFReal` is nonnegative everywhere. -/
theorem normalRatioPDFReal_nonneg (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ normalRatioPDFReal μ S y := by
  rw [normalRatioPDFReal_def]; exact integral_nonneg fun z ↦ jointRatioPDFReal_nonneg μ S z y

@[fun_prop]
theorem measurable_normalRatioPDFReal (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Measurable (normalRatioPDFReal μ S) := by
  rw [funext (normalRatioPDFReal_def μ S)]
  exact (measurable_jointRatioPDFReal μ S).stronglyMeasurable.integral_prod_left.measurable

/-- `ℝ≥0∞`-valued density of the multivariate normal-ratio distribution. -/
def normalRatioPDF (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (normalRatioPDFReal μ S y)

theorem normalRatioPDF_def (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    normalRatioPDF μ S y = ENNReal.ofReal (normalRatioPDFReal μ S y) := by rfl

@[simp]
theorem normalRatioPDF_ne_top (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    normalRatioPDF μ S y ≠ ⊤ := ENNReal.ofReal_ne_top

@[simp]
theorem toReal_normalRatioPDF (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    (normalRatioPDF μ S y).toReal = normalRatioPDFReal μ S y := by
  rw [normalRatioPDF_def, ENNReal.toReal_ofReal (normalRatioPDFReal_nonneg μ S y)]

@[fun_prop]
theorem measurable_normalRatioPDF (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Measurable (normalRatioPDF μ S) := by
  rw [funext (normalRatioPDF_def μ S)]
  exact (measurable_normalRatioPDFReal μ S).ennreal_ofReal

/-- Source literal marginal density using `normalRatioNormConstLit`. -/
def normalRatioPDFLitReal (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z : ℝ, normalRatioNormConstLit S *
    Real.exp (-⟪ratioTransform z y - μ, S⁻¹.toEuclideanLin (ratioTransform z y - μ)⟫ / 2) *
    |z| ^ d

theorem normalRatioPDFLitReal_def (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    normalRatioPDFLitReal μ S y = ∫ z : ℝ, normalRatioNormConstLit S *
      Real.exp (-⟪ratioTransform z y - μ, S⁻¹.toEuclideanLin (ratioTransform z y - μ)⟫ / 2) *
      |z| ^ d := by rfl

/-- When `0 < S.det`, `normalRatioPDFLitReal` differs from `normalRatioPDFReal` by `S.det`. -/
theorem normalRatioPDFLitReal_eq_det_mul (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hdet : 0 < S.det)
    (y : EuclideanSpace ℝ (Fin d)) :
    normalRatioPDFLitReal μ S y = S.det * normalRatioPDFReal μ S y := by
  rw [normalRatioPDFLitReal_def, normalRatioPDFReal_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [jointRatioPDFReal_def, normalRatioNormConstLit_eq_det_mul_normalRatioNormConst hdet]
  ring

@[fun_prop]
theorem measurable_normalRatioPDFLitReal (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Measurable (normalRatioPDFLitReal μ S) := by
  rw [funext (normalRatioPDFLitReal_def μ S)]
  have hm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ normalRatioNormConstLit S *
      Real.exp (-⟪ratioTransform p.1 p.2 - μ, S⁻¹.toEuclideanLin (ratioTransform p.1 p.2 - μ)⟫ /
        2) * |p.1| ^ d) := by fun_prop
  exact hm.stronglyMeasurable.integral_prod_left.measurable

end Densities

/-! ### 3. Quadratic Completion Parameters and Positivity -/

section QuadraticCompletion

variable {d : ℕ}

/-- Quadratic coefficient $M = W' S^{-1} W$ in Section 2.1. -/
def ratioQuadM (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪ratioDirection y, S⁻¹.toEuclideanLin (ratioDirection y)⟫

theorem ratioQuadM_def (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ratioQuadM S y = ⟪ratioDirection y, S⁻¹.toEuclideanLin (ratioDirection y)⟫ := by rfl

/-- When `S` is positive definite, `ratioQuadM S y` is strictly positive for all `y`. -/
theorem ratioQuadM_pos {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ (Fin d)) : 0 < ratioQuadM S y := by
  rw [ratioQuadM_def]
  have hne : (ratioDirection y).ofLp ≠ 0 := fun h ↦
    ratioDirection_ne_zero y (WithLp.ofLp_injective 2 h)
  have hdot : 0 < (ratioDirection y).ofLp ⬝ᵥ (S⁻¹ *ᵥ (ratioDirection y).ofLp) := by
    simpa only [star_trivial] using hS.inv.dotProduct_mulVec_pos hne
  simpa only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm] using hdot

/-- When `S` is positive definite, `ratioQuadM S y ≠ 0`. -/
theorem ratioQuadM_ne_zero {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ (Fin d)) : ratioQuadM S y ≠ 0 := (ratioQuadM_pos hS y).ne'

@[fun_prop]
theorem continuous_ratioQuadM (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    Continuous (ratioQuadM S) := by rw [funext (ratioQuadM_def S)]; fun_prop

@[fun_prop]
theorem measurable_ratioQuadM (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    Measurable (ratioQuadM S) := (continuous_ratioQuadM S).measurable

/-- Linear coefficient $K = -2 W' S^{-1} \mu$ in Section 2.1. -/
def ratioQuadK (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -2 * ⟪ratioDirection y, S⁻¹.toEuclideanLin μ⟫

theorem ratioQuadK_def (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ratioQuadK μ S y = -2 * ⟪ratioDirection y, S⁻¹.toEuclideanLin μ⟫ := by rfl

@[fun_prop]
theorem continuous_ratioQuadK (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Continuous (ratioQuadK μ S) := by
  rw [funext (ratioQuadK_def μ S)]; fun_prop

@[fun_prop]
theorem measurable_ratioQuadK (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Measurable (ratioQuadK μ S) :=
  (continuous_ratioQuadK μ S).measurable

/-- Constant term $L = \mu' S^{-1} \mu + 1$ in Section 2.1. -/
def ratioQuadL (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : ℝ := ⟪μ, S⁻¹.toEuclideanLin μ⟫ + 1

theorem ratioQuadL_def (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    ratioQuadL μ S = ⟪μ, S⁻¹.toEuclideanLin μ⟫ + 1 := by rfl

/-- When `S` is positive definite, `1 ≤ ratioQuadL μ S`. -/
theorem ratioQuadL_ge_one (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef) : 1 ≤ ratioQuadL μ S := by
  rw [ratioQuadL_def]
  have hnonneg : 0 ≤ μ.ofLp ⬝ᵥ (S⁻¹ *ᵥ μ.ofLp) := by
    simpa only [star_trivial] using hS.inv.posSemidef.dotProduct_mulVec_nonneg μ.ofLp
  have hinner : 0 ≤ ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm] using hnonneg
  linarith

@[fun_prop]
theorem continuous_ratioQuadL (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    Continuous (fun μ ↦ ratioQuadL μ S) := by simp_rw [ratioQuadL_def]; fun_prop

@[fun_prop]
theorem measurable_ratioQuadL (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    Measurable (fun μ ↦ ratioQuadL μ S) := (continuous_ratioQuadL S).measurable

/-- Shift parameter $b = -K / (2M)$ in Section 2.1. -/
def ratioShiftB (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(ratioQuadK μ S y) / (2 * ratioQuadM S y)

theorem ratioShiftB_def (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ratioShiftB μ S y = -(ratioQuadK μ S y) / (2 * ratioQuadM S y) := by rfl

/-- Simplified quotient form $b = \langle W, S^{-1}\mu \rangle / M$. -/
theorem ratioShiftB_eq_div (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ratioShiftB μ S y = ⟪ratioDirection y, S⁻¹.toEuclideanLin μ⟫ / ratioQuadM S y := by
  rw [ratioShiftB_def, ratioQuadK_def]; ring

@[fun_prop]
theorem continuous_ratioShiftB (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef) : Continuous (ratioShiftB μ S) := by
  rw [funext (ratioShiftB_def μ S)]
  exact Continuous.div (continuous_ratioQuadK μ S).neg
    (continuous_const.mul (continuous_ratioQuadM S)) fun y ↦
      mul_ne_zero two_ne_zero (ratioQuadM_ne_zero hS y)

@[fun_prop]
theorem measurable_ratioShiftB (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Measurable (ratioShiftB μ S) := by
  rw [funext (ratioShiftB_def μ S)]; fun_prop

/-- Discriminant parameter $a = L/M - K^2 / (4M^2)$ in Section 2.1. -/
def ratioDiscrA (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ratioQuadL μ S / ratioQuadM S y - (ratioQuadK μ S y) ^ 2 / (4 * (ratioQuadM S y) ^ 2)

theorem ratioDiscrA_def (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ratioDiscrA μ S y =
      ratioQuadL μ S / ratioQuadM S y - (ratioQuadK μ S y) ^ 2 / (4 * (ratioQuadM S y) ^ 2) := by
  rfl

/-- Cauchy-Schwarz decomposition of `ratioDiscrA`:
$a = M^{-1} + M^{-2}(M \langle \mu, S^{-1}\mu \rangle - \langle W, S^{-1}\mu \rangle^2)$. -/
theorem ratioDiscrA_eq_cauchySchwarz (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ (Fin d)) :
    ratioDiscrA μ S y = (ratioQuadM S y)⁻¹ +
      (ratioQuadM S y * ⟪μ, S⁻¹.toEuclideanLin μ⟫ -
        ⟪ratioDirection y, S⁻¹.toEuclideanLin μ⟫ ^ 2) / (ratioQuadM S y) ^ 2 := by
  have hM : ratioQuadM S y ≠ 0 := ratioQuadM_ne_zero hS y
  rw [ratioDiscrA_def, ratioQuadL_def, ratioQuadK_def]; field_simp [hM]; ring

/-- When `S` is positive definite, `ratioDiscrA μ S y` is strictly positive for all `y`. -/
theorem ratioDiscrA_pos (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ (Fin d)) : 0 < ratioDiscrA μ S y := by
  have hMpos : 0 < ratioQuadM S y := ratioQuadM_pos hS y
  have hsymm : (S⁻¹.toEuclideanLin).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.inv.isHermitian
  let v : EuclideanSpace ℝ (Fin (d + 1)) := ratioShiftB μ S y • ratioDirection y - μ
  have hnonneg : 0 ≤ ⟪v, S⁻¹.toEuclideanLin v⟫ := by
    have hdot : 0 ≤ v.ofLp ⬝ᵥ (S⁻¹ *ᵥ v.ofLp) := by
      simpa only [star_trivial] using hS.inv.posSemidef.dotProduct_mulVec_nonneg v.ofLp
    simpa only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm] using hdot
  have hexpand : ⟪v, S⁻¹.toEuclideanLin v⟫ =
      (ratioQuadM S y * ⟪μ, S⁻¹.toEuclideanLin μ⟫ -
        ⟪ratioDirection y, S⁻¹.toEuclideanLin μ⟫ ^ 2) / ratioQuadM S y := by
    have hsymm_eval : ⟪μ, S⁻¹.toEuclideanLin (ratioDirection y)⟫ =
        ⟪ratioDirection y, S⁻¹.toEuclideanLin μ⟫ := by rw [← hsymm]; exact real_inner_comm _ _
    have hexp0 : ⟪v, S⁻¹.toEuclideanLin v⟫ = ratioShiftB μ S y ^ 2 * ratioQuadM S y -
        2 * ratioShiftB μ S y * ⟪ratioDirection y, S⁻¹.toEuclideanLin μ⟫ +
        ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
      simp only [v, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, starRingEnd_apply, star_trivial, hsymm_eval, ratioQuadM_def]; ring
    rw [hexp0, ratioShiftB_eq_div]; field_simp [hMpos.ne']; ring
  have hcs : 0 ≤ ratioQuadM S y * ⟪μ, S⁻¹.toEuclideanLin μ⟫ -
      ⟪ratioDirection y, S⁻¹.toEuclideanLin μ⟫ ^ 2 := by
    rw [hexpand] at hnonneg
    exact (div_nonneg_iff.mp hnonneg).elim (fun h ↦ h.1) fun h ↦ by linarith
  rw [ratioDiscrA_eq_cauchySchwarz μ hS y]
  have h1 : 0 < (ratioQuadM S y)⁻¹ := inv_pos.mpr hMpos
  have h2 : 0 ≤ (ratioQuadM S y * ⟪μ, S⁻¹.toEuclideanLin μ⟫ -
      ⟪ratioDirection y, S⁻¹.toEuclideanLin μ⟫ ^ 2) / (ratioQuadM S y) ^ 2 :=
    div_nonneg hcs (sq_nonneg _)
  linarith

/-- When `S` is positive definite, `ratioDiscrA μ S y ≠ 0`. -/
theorem ratioDiscrA_ne_zero (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ (Fin d)) : ratioDiscrA μ S y ≠ 0 := (ratioDiscrA_pos μ hS y).ne'

@[fun_prop]
theorem continuous_ratioDiscrA (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef) : Continuous (ratioDiscrA μ S) := by
  rw [funext (ratioDiscrA_def μ S)]
  refine Continuous.sub
    (continuous_const.div (continuous_ratioQuadM S) fun y ↦ ratioQuadM_ne_zero hS y) ?_
  exact Continuous.div ((continuous_ratioQuadK μ S).pow 2)
    (continuous_const.mul ((continuous_ratioQuadM S).pow 2)) fun y ↦
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (ratioQuadM_ne_zero hS y))

@[fun_prop]
theorem measurable_ratioDiscrA (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Measurable (ratioDiscrA μ S) := by
  rw [funext (ratioDiscrA_def μ S)]; fun_prop

/-- Quadratic completion identity for the exponent in `jointRatioPDFReal`. -/
theorem inner_inv_ratioTransform_sub (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef)
    (z : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ⟪ratioTransform z y - μ, S⁻¹.toEuclideanLin (ratioTransform z y - μ)⟫ =
      ratioQuadM S y * ((z - ratioShiftB μ S y) ^ 2 + ratioDiscrA μ S y) - 1 := by
  have hM : ratioQuadM S y ≠ 0 := ratioQuadM_ne_zero hS y
  have hsymm : (S⁻¹.toEuclideanLin).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.inv.isHermitian
  have hsymm_eval : ⟪μ, S⁻¹.toEuclideanLin (ratioDirection y)⟫ =
      ⟪ratioDirection y, S⁻¹.toEuclideanLin μ⟫ := by rw [← hsymm]; exact real_inner_comm _ _
  have hexp : ⟪ratioTransform z y - μ, S⁻¹.toEuclideanLin (ratioTransform z y - μ)⟫ =
      z ^ 2 * ratioQuadM S y + z * ratioQuadK μ S y + (ratioQuadL μ S - 1) := by
    simp only [ratioTransform_def, map_sub, map_smul, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hsymm_eval,
      ratioQuadM_def, ratioQuadK_def, ratioQuadL_def]; ring
  rw [hexp, ratioShiftB_def, ratioDiscrA_def]; field_simp [hM]; ring

end QuadraticCompletion

/-! ### 4. Odd and Even Dimension Explicit Density Formulas (Sections 2.1–2.2) -/

section ExplicitDensities

private lemma measurable_setIntegral_Ioi_of_joint {α : Type*} [MeasurableSpace α]
    {c : α → ℝ} (hc : Measurable c) {f : α × ℝ → ℝ} (hf : Measurable f) :
    Measurable fun y ↦ ∫ u in Set.Ioi (c y), f (y, u) := by
  have hind : Measurable fun q : α × ℝ ↦ if c q.1 < q.2 then f q else 0 :=
    Measurable.ite (measurableSet_lt (hc.comp measurable_fst) measurable_snd) hf measurable_const
  have hrew : (fun y ↦ ∫ u in Set.Ioi (c y), f (y, u)) =
      fun y ↦ ∫ u, if c y < u then f (y, u) else 0 := by
    ext y; rw [← integral_indicator measurableSet_Ioi]; simp [Set.indicator_apply]
  rw [hrew]; exact hind.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_setIntegral_Ioc_of_joint {α : Type*} [MeasurableSpace α]
    {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) {f : α × ℝ → ℝ} (hf : Measurable f) :
    Measurable fun y ↦ ∫ u in Set.Ioc (a y) (b y), f (y, u) := by
  have hset : MeasurableSet {q : α × ℝ | a q.1 < q.2 ∧ q.2 ≤ b q.1} :=
    (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
  have hind : Measurable fun q : α × ℝ ↦ if a q.1 < q.2 ∧ q.2 ≤ b q.1 then f q else 0 :=
    Measurable.ite hset hf measurable_const
  have hrew : (fun y ↦ ∫ u in Set.Ioc (a y) (b y), f (y, u)) =
      fun y ↦ ∫ u, if a y < u ∧ u ≤ b y then f (y, u) else 0 := by
    ext y; rw [← integral_indicator measurableSet_Ioc]; simp [Set.indicator_apply]
  rw [hrew]; exact hind.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_intervalIntegral_zero_of_joint {α : Type*} [MeasurableSpace α]
    {c : α → ℝ} (hc : Measurable c) {f : α × ℝ → ℝ} (hf : Measurable f) :
    Measurable fun y ↦ ∫ u in (0 : ℝ)..(c y), f (y, u) := by
  have hc0 : Measurable (fun _ : α ↦ (0 : ℝ)) := measurable_const
  have hi1 := measurable_setIntegral_Ioc_of_joint hc0 hc hf
  have hi2 := measurable_setIntegral_Ioc_of_joint hc hc0 hf
  have hrew : (fun y ↦ ∫ u in (0 : ℝ)..(c y), f (y, u)) = fun y ↦
      if 0 ≤ c y then ∫ u in Set.Ioc (0 : ℝ) (c y), f (y, u)
      else -∫ u in Set.Ioc (c y) (0 : ℝ), f (y, u) := by
    ext y
    by_cases hy : 0 ≤ c y
    · simp [hy, intervalIntegral.integral_of_le]
    · simp [hy, intervalIntegral.integral_of_ge (le_of_not_ge hy)]
  rw [hrew]; exact Measurable.ite (measurableSet_le hc0 hc) hi1 hi2.neg

section OddDim

variable {m : ℕ}

/-- Explicit density formula for odd ambient dimension $p = 2m + 1$ (Section 2.1). -/
def normalRatioPDFOdd (μ : EuclideanSpace ℝ (Fin (2 * m + 1)))
    (S : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * m))) : ℝ :=
  let M := ratioQuadM S y
  let b := ratioShiftB μ S y
  let a := ratioDiscrA μ S y
  normalRatioNormConst S * a * Real.exp (-(1 / 2 : ℝ) * M * a + 1 / 2) *
    ∑ j ∈ Finset.range (m + 1),
      (Nat.choose (2 * m) (2 * m - 2 * j) : ℝ) * a ^ (2 * j) * b ^ (2 * m - 2 * j) *
        ((1 / 2 : ℝ) * M * a ^ 2) ^ (-((1 / 2 : ℝ) + (j : ℝ))) * Real.Gamma ((j : ℝ) + 1 / 2)

theorem normalRatioPDFOdd_def (μ : EuclideanSpace ℝ (Fin (2 * m + 1)))
    (S : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * m))) :
    normalRatioPDFOdd μ S y =
      normalRatioNormConst S * ratioDiscrA μ S y *
        Real.exp (-(1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y + 1 / 2) *
        ∑ j ∈ Finset.range (m + 1),
          (Nat.choose (2 * m) (2 * m - 2 * j) : ℝ) * ratioDiscrA μ S y ^ (2 * j) *
            ratioShiftB μ S y ^ (2 * m - 2 * j) *
            ((1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2) ^
              (-((1 / 2 : ℝ) + (j : ℝ))) * Real.Gamma ((j : ℝ) + 1 / 2) := by rfl

@[fun_prop]
theorem continuous_normalRatioPDFOdd (μ : EuclideanSpace ℝ (Fin (2 * m + 1)))
    {S : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hS : S.PosDef) :
    Continuous (normalRatioPDFOdd μ S) := by
  rw [funext (normalRatioPDFOdd_def μ S)]
  have hterm : ∀ j : ℕ, Continuous fun y ↦
      (Nat.choose (2 * m) (2 * m - 2 * j) : ℝ) * ratioDiscrA μ S y ^ (2 * j) *
        ratioShiftB μ S y ^ (2 * m - 2 * j) *
        ((1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2) ^ (-((1 / 2 : ℝ) + (j : ℝ))) *
        Real.Gamma ((j : ℝ) + 1 / 2) := fun j ↦ by
    refine Continuous.mul (Continuous.mul (by fun_prop) ?_) continuous_const
    refine Continuous.rpow_const (by fun_prop) fun y ↦ Or.inl ?_
    have hM := ratioQuadM_pos hS y; have ha := ratioDiscrA_pos μ hS y; positivity
  fun_prop

@[fun_prop]
theorem measurable_normalRatioPDFOdd (μ : EuclideanSpace ℝ (Fin (2 * m + 1)))
    (S : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) : Measurable (normalRatioPDFOdd μ S) := by
  rw [funext (normalRatioPDFOdd_def μ S)]; fun_prop

end OddDim

section EvenDim

variable {m : ℕ}

private lemma measurable_even_combo (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ)
    (p c : EuclideanSpace ℝ (Fin (2 * m + 1)) → ℝ) (hp : Measurable p) (hc : Measurable c)
    (s₁ s₂ : ℕ → EuclideanSpace ℝ (Fin (2 * m + 1)) → ℝ)
    (hs₁ : ∀ i, Measurable (s₁ i)) (hs₂ : ∀ i, Measurable (s₂ i)) (σ : ℝ) :
    Measurable fun y ↦ p y *
      ((∑ i ∈ Finset.Icc 1 (m + 1), s₁ i y * ∫ u in Set.Ioi (c y),
        Real.exp (-(1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2 * u ^ 2) *
          u ^ (2 * i - 1)) +
      σ * ∑ i ∈ Finset.range (m + 1), s₂ i y * ∫ u in (0 : ℝ)..(c y),
        Real.exp (-(1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2 * u ^ 2) *
          u ^ (2 * i)) := by
  refine Measurable.mul hp (Measurable.add ?_ (measurable_const.mul ?_))
  · refine Finset.measurable_sum _ fun i _ ↦ Measurable.mul (hs₁ i) ?_
    exact measurable_setIntegral_Ioi_of_joint hc
      (f := fun q ↦ Real.exp (-(1 / 2 : ℝ) * ratioQuadM S q.1 * ratioDiscrA μ S q.1 ^ 2 *
        q.2 ^ 2) * q.2 ^ (2 * i - 1)) (by fun_prop)
  · refine Finset.measurable_sum _ fun i _ ↦ Measurable.mul (hs₂ i) ?_
    exact measurable_intervalIntegral_zero_of_joint hc
      (f := fun q ↦ Real.exp (-(1 / 2 : ℝ) * ratioQuadM S q.1 * ratioDiscrA μ S q.1 ^ 2 *
        q.2 ^ 2) * q.2 ^ (2 * i)) (by fun_prop)

/-- Unified all-`b` density formula for even ambient dimension $p = 2m + 2$ (Section 2.2), using
`|b|` and `|b| / a` so it covers `b > 0`, `b < 0`, and `b = 0`. -/
def normalRatioPDFEven (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * m + 1))) : ℝ :=
  let M := ratioQuadM S y; let b := ratioShiftB μ S y; let a := ratioDiscrA μ S y
  2 * normalRatioNormConst S * a * Real.exp (1 / 2 - (1 / 2 : ℝ) * M * a) *
    ((∑ i ∈ Finset.Icc 1 (m + 1),
      (Nat.choose (2 * m + 1) (2 * m + 2 - 2 * i) : ℝ) * a ^ (2 * i - 1) *
        |b| ^ (2 * m + 2 - 2 * i) * ∫ u in Set.Ioi (|b| / a),
          Real.exp (-(1 / 2 : ℝ) * M * a ^ 2 * u ^ 2) * u ^ (2 * i - 1)) +
    ∑ i ∈ Finset.range (m + 1),
      (Nat.choose (2 * m + 1) (2 * m + 1 - 2 * i) : ℝ) * a ^ (2 * i) *
        |b| ^ (2 * m + 1 - 2 * i) * ∫ u in (0 : ℝ)..(|b| / a),
          Real.exp (-(1 / 2 : ℝ) * M * a ^ 2 * u ^ 2) * u ^ (2 * i))

theorem normalRatioPDFEven_def (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ) (y : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    normalRatioPDFEven μ S y = 2 * normalRatioNormConst S * ratioDiscrA μ S y *
      Real.exp (1 / 2 - (1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y) *
      ((∑ i ∈ Finset.Icc 1 (m + 1), (Nat.choose (2 * m + 1) (2 * m + 2 - 2 * i) : ℝ) *
        ratioDiscrA μ S y ^ (2 * i - 1) * |ratioShiftB μ S y| ^ (2 * m + 2 - 2 * i) *
        ∫ u in Set.Ioi (|ratioShiftB μ S y| / ratioDiscrA μ S y),
          Real.exp (-(1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2 * u ^ 2) *
            u ^ (2 * i - 1)) +
      ∑ i ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) (2 * m + 1 - 2 * i) : ℝ) *
        ratioDiscrA μ S y ^ (2 * i) * |ratioShiftB μ S y| ^ (2 * m + 1 - 2 * i) *
        ∫ u in (0 : ℝ)..(|ratioShiftB μ S y| / ratioDiscrA μ S y),
          Real.exp (-(1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2 * u ^ 2) *
            u ^ (2 * i)) := by rfl

@[fun_prop]
theorem measurable_normalRatioPDFEven (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ) : Measurable (normalRatioPDFEven μ S) := by
  rw [funext (normalRatioPDFEven_def μ S)]
  simpa only [one_mul, mul_assoc] using measurable_even_combo μ S
    (fun y ↦ 2 * normalRatioNormConst S * ratioDiscrA μ S y *
      Real.exp (1 / 2 - (1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y))
    (fun y ↦ |ratioShiftB μ S y| / ratioDiscrA μ S y) (by fun_prop) (by fun_prop)
    (fun i y ↦ (Nat.choose (2 * m + 1) (2 * m + 2 - 2 * i) : ℝ) * ratioDiscrA μ S y ^ (2 * i - 1) *
      |ratioShiftB μ S y| ^ (2 * m + 2 - 2 * i))
    (fun i y ↦ (Nat.choose (2 * m + 1) (2 * m + 1 - 2 * i) : ℝ) * ratioDiscrA μ S y ^ (2 * i) *
      |ratioShiftB μ S y| ^ (2 * m + 1 - 2 * i)) (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop) 1

/-- Even-dimension density formula for $b > 0$ (Section 2.2), factoring $b^{2m+1}$ outside. -/
def normalRatioPDFEvenPos (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * m + 1))) : ℝ :=
  let M := ratioQuadM S y; let b := ratioShiftB μ S y; let a := ratioDiscrA μ S y
  2 * normalRatioNormConst S * a * b ^ (2 * m + 1) * Real.exp (1 / 2 - (1 / 2 : ℝ) * M * a) *
    ((∑ i ∈ Finset.Icc 1 (m + 1), (Nat.choose (2 * m + 1) (2 * m + 2 - 2 * i) : ℝ) *
      a ^ (2 * i - 1) * (b ^ (2 * i - 1))⁻¹ * ∫ u in Set.Ioi (b / a),
        Real.exp (-(1 / 2 : ℝ) * M * a ^ 2 * u ^ 2) * u ^ (2 * i - 1)) +
    ∑ i ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) (2 * m + 1 - 2 * i) : ℝ) *
      a ^ (2 * i) * (b ^ (2 * i))⁻¹ * ∫ u in (0 : ℝ)..(b / a),
        Real.exp (-(1 / 2 : ℝ) * M * a ^ 2 * u ^ 2) * u ^ (2 * i))

theorem normalRatioPDFEvenPos_def (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ) (y : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    normalRatioPDFEvenPos μ S y = 2 * normalRatioNormConst S * ratioDiscrA μ S y *
      ratioShiftB μ S y ^ (2 * m + 1) *
      Real.exp (1 / 2 - (1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y) *
      ((∑ i ∈ Finset.Icc 1 (m + 1), (Nat.choose (2 * m + 1) (2 * m + 2 - 2 * i) : ℝ) *
        ratioDiscrA μ S y ^ (2 * i - 1) * (ratioShiftB μ S y ^ (2 * i - 1))⁻¹ *
        ∫ u in Set.Ioi (ratioShiftB μ S y / ratioDiscrA μ S y),
          Real.exp (-(1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2 * u ^ 2) *
            u ^ (2 * i - 1)) +
      ∑ i ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) (2 * m + 1 - 2 * i) : ℝ) *
        ratioDiscrA μ S y ^ (2 * i) * (ratioShiftB μ S y ^ (2 * i))⁻¹ *
        ∫ u in (0 : ℝ)..(ratioShiftB μ S y / ratioDiscrA μ S y),
          Real.exp (-(1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2 * u ^ 2) *
            u ^ (2 * i)) := by rfl

/-- When `0 < ratioShiftB μ S y`, `normalRatioPDFEvenPos` agrees with `normalRatioPDFEven`. -/
theorem normalRatioPDFEvenPos_eq_normalRatioPDFEven (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ)
    {y : EuclideanSpace ℝ (Fin (2 * m + 1))} (hb : 0 < ratioShiftB μ S y) :
    normalRatioPDFEvenPos μ S y = normalRatioPDFEven μ S y := by
  rw [normalRatioPDFEvenPos_def, normalRatioPDFEven_def, abs_of_pos hb]
  set M := ratioQuadM S y; set b := ratioShiftB μ S y; set a := ratioDiscrA μ S y
  have hrew : 2 * normalRatioNormConst S * a * b ^ (2 * m + 1) *
      Real.exp (1 / 2 - (1 / 2 : ℝ) * M * a) =
      (2 * normalRatioNormConst S * a * Real.exp (1 / 2 - (1 / 2 : ℝ) * M * a)) *
        b ^ (2 * m + 1) := by ring
  rw [hrew, mul_assoc (2 * normalRatioNormConst S * a * Real.exp _), mul_add,
    Finset.mul_sum, Finset.mul_sum]
  congr 2
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi2 : i ≤ m + 1 := (Finset.mem_Icc.mp hi).2
    have hpow : b ^ (2 * m + 1) * (b ^ (2 * i - 1))⁻¹ = b ^ (2 * m + 2 - 2 * i) := by
      rw [(pow_sub₀ _ hb.ne' (by omega)).symm]; congr 1; omega
    rw [← hpow]; ring
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2 : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : b ^ (2 * m + 1) * (b ^ (2 * i))⁻¹ = b ^ (2 * m + 1 - 2 * i) :=
      (pow_sub₀ _ hb.ne' (by omega)).symm
    rw [← hpow]; ring

@[fun_prop]
theorem measurable_normalRatioPDFEvenPos (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ) :
    Measurable (normalRatioPDFEvenPos μ S) := by
  rw [funext (normalRatioPDFEvenPos_def μ S)]
  simpa only [one_mul, mul_assoc] using measurable_even_combo μ S
    (fun y ↦ 2 * normalRatioNormConst S * ratioDiscrA μ S y * ratioShiftB μ S y ^ (2 * m + 1) *
      Real.exp (1 / 2 - (1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y))
    (fun y ↦ ratioShiftB μ S y / ratioDiscrA μ S y) (by fun_prop) (by fun_prop)
    (fun i y ↦ (Nat.choose (2 * m + 1) (2 * m + 2 - 2 * i) : ℝ) * ratioDiscrA μ S y ^ (2 * i - 1) *
      (ratioShiftB μ S y ^ (2 * i - 1))⁻¹)
    (fun i y ↦ (Nat.choose (2 * m + 1) (2 * m + 1 - 2 * i) : ℝ) * ratioDiscrA μ S y ^ (2 * i) *
      (ratioShiftB μ S y ^ (2 * i))⁻¹) (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop) 1

/-- Repaired even-dimension density formula for $b < 0$ (Section 2.2), with `-` in front of the
second sum. -/
def normalRatioPDFEvenNegRepaired (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * m + 1))) : ℝ :=
  let M := ratioQuadM S y; let b := ratioShiftB μ S y; let a := ratioDiscrA μ S y
  2 * normalRatioNormConst S * a * b ^ (2 * m + 1) * Real.exp (1 / 2 - (1 / 2 : ℝ) * M * a) *
    ((∑ i ∈ Finset.Icc 1 (m + 1), (Nat.choose (2 * m + 1) (2 * m + 2 - 2 * i) : ℝ) *
      a ^ (2 * i - 1) * (b ^ (2 * i - 1))⁻¹ * ∫ u in Set.Ioi (-b / a),
        Real.exp (-(1 / 2 : ℝ) * M * a ^ 2 * u ^ 2) * u ^ (2 * i - 1)) -
    ∑ i ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) (2 * m + 1 - 2 * i) : ℝ) *
      a ^ (2 * i) * (b ^ (2 * i))⁻¹ * ∫ u in (0 : ℝ)..(-b / a),
        Real.exp (-(1 / 2 : ℝ) * M * a ^ 2 * u ^ 2) * u ^ (2 * i))

theorem normalRatioPDFEvenNegRepaired_def (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ) (y : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    normalRatioPDFEvenNegRepaired μ S y = 2 * normalRatioNormConst S * ratioDiscrA μ S y *
      ratioShiftB μ S y ^ (2 * m + 1) *
      Real.exp (1 / 2 - (1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y) *
      ((∑ i ∈ Finset.Icc 1 (m + 1), (Nat.choose (2 * m + 1) (2 * m + 2 - 2 * i) : ℝ) *
        ratioDiscrA μ S y ^ (2 * i - 1) * (ratioShiftB μ S y ^ (2 * i - 1))⁻¹ *
        ∫ u in Set.Ioi (-ratioShiftB μ S y / ratioDiscrA μ S y),
          Real.exp (-(1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2 * u ^ 2) *
            u ^ (2 * i - 1)) -
      ∑ i ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) (2 * m + 1 - 2 * i) : ℝ) *
        ratioDiscrA μ S y ^ (2 * i) * (ratioShiftB μ S y ^ (2 * i))⁻¹ *
        ∫ u in (0 : ℝ)..(-ratioShiftB μ S y / ratioDiscrA μ S y),
          Real.exp (-(1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2 * u ^ 2) *
            u ^ (2 * i)) := by rfl

/-- When `ratioShiftB μ S y < 0`, `normalRatioPDFEvenNegRepaired` agrees with
`normalRatioPDFEven`. -/
theorem normalRatioPDFEvenNegRepaired_eq_normalRatioPDFEven
    (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ)
    {y : EuclideanSpace ℝ (Fin (2 * m + 1))} (hb : ratioShiftB μ S y < 0) :
    normalRatioPDFEvenNegRepaired μ S y = normalRatioPDFEven μ S y := by
  rw [normalRatioPDFEvenNegRepaired_def, normalRatioPDFEven_def, abs_of_neg hb]
  set M := ratioQuadM S y; set b := ratioShiftB μ S y; set a := ratioDiscrA μ S y
  have hrew : 2 * normalRatioNormConst S * a * b ^ (2 * m + 1) *
      Real.exp (1 / 2 - (1 / 2 : ℝ) * M * a) =
      (2 * normalRatioNormConst S * a * Real.exp (1 / 2 - (1 / 2 : ℝ) * M * a)) *
        b ^ (2 * m + 1) := by ring
  rw [hrew, mul_assoc (2 * normalRatioNormConst S * a * Real.exp _), mul_sub,
    Finset.mul_sum, Finset.mul_sum]
  rw [sub_eq_add_neg (∑ i ∈ Finset.Icc 1 (m + 1), _), ← Finset.sum_neg_distrib]
  congr 2
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi2 : i ≤ m + 1 := (Finset.mem_Icc.mp hi).2
    have hpow : b ^ (2 * m + 1) * (b ^ (2 * i - 1))⁻¹ = (-b) ^ (2 * m + 2 - 2 * i) := by
      rw [(pow_sub₀ _ hb.ne (by omega)).symm]
      have heven : Even (2 * m + 2 - 2 * i) := ⟨m + 1 - i, by omega⟩
      rw [show 2 * m + 1 - (2 * i - 1) = 2 * m + 2 - 2 * i by omega, heven.neg_pow]
    rw [← hpow]; ring
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2 : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : -(b ^ (2 * m + 1) * (b ^ (2 * i))⁻¹) = (-b) ^ (2 * m + 1 - 2 * i) := by
      rw [(pow_sub₀ _ hb.ne (by omega)).symm]
      have hodd : Odd (2 * m + 1 - 2 * i) := ⟨m - i, by omega⟩
      rw [hodd.neg_pow]
    rw [← hpow]; ring

@[fun_prop]
theorem measurable_normalRatioPDFEvenNegRepaired (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ) :
    Measurable (normalRatioPDFEvenNegRepaired μ S) := by
  rw [funext (normalRatioPDFEvenNegRepaired_def μ S)]
  simpa only [sub_eq_add_neg, neg_one_mul, mul_assoc] using measurable_even_combo μ S
    (fun y ↦ 2 * normalRatioNormConst S * ratioDiscrA μ S y * ratioShiftB μ S y ^ (2 * m + 1) *
      Real.exp (1 / 2 - (1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y))
    (fun y ↦ -ratioShiftB μ S y / ratioDiscrA μ S y) (by fun_prop) (by fun_prop)
    (fun i y ↦ (Nat.choose (2 * m + 1) (2 * m + 2 - 2 * i) : ℝ) * ratioDiscrA μ S y ^ (2 * i - 1) *
      (ratioShiftB μ S y ^ (2 * i - 1))⁻¹)
    (fun i y ↦ (Nat.choose (2 * m + 1) (2 * m + 1 - 2 * i) : ℝ) * ratioDiscrA μ S y ^ (2 * i) *
      (ratioShiftB μ S y ^ (2 * i))⁻¹) (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop) (-1)

/-- Source literal even-dimension density formula for $b < 0$ (Section 2.2), with `+` in front
of the second sum. -/
def normalRatioPDFEvenNegLit (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * m + 1))) : ℝ :=
  let M := ratioQuadM S y; let b := ratioShiftB μ S y; let a := ratioDiscrA μ S y
  2 * normalRatioNormConst S * a * b ^ (2 * m + 1) * Real.exp (1 / 2 - (1 / 2 : ℝ) * M * a) *
    ((∑ i ∈ Finset.Icc 1 (m + 1), (Nat.choose (2 * m + 1) (2 * m + 2 - 2 * i) : ℝ) *
      a ^ (2 * i - 1) * (b ^ (2 * i - 1))⁻¹ * ∫ u in Set.Ioi (-b / a),
        Real.exp (-(1 / 2 : ℝ) * M * a ^ 2 * u ^ 2) * u ^ (2 * i - 1)) +
    ∑ i ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) (2 * m + 1 - 2 * i) : ℝ) *
      a ^ (2 * i) * (b ^ (2 * i))⁻¹ * ∫ u in (0 : ℝ)..(-b / a),
        Real.exp (-(1 / 2 : ℝ) * M * a ^ 2 * u ^ 2) * u ^ (2 * i))

theorem normalRatioPDFEvenNegLit_def (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ) (y : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    normalRatioPDFEvenNegLit μ S y = 2 * normalRatioNormConst S * ratioDiscrA μ S y *
      ratioShiftB μ S y ^ (2 * m + 1) *
      Real.exp (1 / 2 - (1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y) *
      ((∑ i ∈ Finset.Icc 1 (m + 1), (Nat.choose (2 * m + 1) (2 * m + 2 - 2 * i) : ℝ) *
        ratioDiscrA μ S y ^ (2 * i - 1) * (ratioShiftB μ S y ^ (2 * i - 1))⁻¹ *
        ∫ u in Set.Ioi (-ratioShiftB μ S y / ratioDiscrA μ S y),
          Real.exp (-(1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2 * u ^ 2) *
            u ^ (2 * i - 1)) +
      ∑ i ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) (2 * m + 1 - 2 * i) : ℝ) *
        ratioDiscrA μ S y ^ (2 * i) * (ratioShiftB μ S y ^ (2 * i))⁻¹ *
        ∫ u in (0 : ℝ)..(-ratioShiftB μ S y / ratioDiscrA μ S y),
          Real.exp (-(1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2 * u ^ 2) *
            u ^ (2 * i)) := by rfl

@[fun_prop]
theorem measurable_normalRatioPDFEvenNegLit (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ) :
    Measurable (normalRatioPDFEvenNegLit μ S) := by
  rw [funext (normalRatioPDFEvenNegLit_def μ S)]
  simpa only [one_mul, mul_assoc] using measurable_even_combo μ S
    (fun y ↦ 2 * normalRatioNormConst S * ratioDiscrA μ S y * ratioShiftB μ S y ^ (2 * m + 1) *
      Real.exp (1 / 2 - (1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y))
    (fun y ↦ -ratioShiftB μ S y / ratioDiscrA μ S y) (by fun_prop) (by fun_prop)
    (fun i y ↦ (Nat.choose (2 * m + 1) (2 * m + 2 - 2 * i) : ℝ) * ratioDiscrA μ S y ^ (2 * i - 1) *
      (ratioShiftB μ S y ^ (2 * i - 1))⁻¹)
    (fun i y ↦ (Nat.choose (2 * m + 1) (2 * m + 1 - 2 * i) : ℝ) * ratioDiscrA μ S y ^ (2 * i) *
      (ratioShiftB μ S y ^ (2 * i))⁻¹) (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop) 1

/-- Closed-form boundary density formula for even ambient dimension $p = 2m + 2$ at $b = 0$. -/
def normalRatioPDFEvenZero (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * m + 1))) : ℝ :=
  let M := ratioQuadM S y; let a := ratioDiscrA μ S y
  normalRatioNormConst S * Real.exp (1 / 2 - (1 / 2 : ℝ) * M * a) *
    ((1 / 2 : ℝ) * M) ^ (-((m + 1 : ℕ) : ℝ)) * Real.Gamma (m + 1)

theorem normalRatioPDFEvenZero_def (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    normalRatioPDFEvenZero μ S y = normalRatioNormConst S *
      Real.exp (1 / 2 - (1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y) *
      ((1 / 2 : ℝ) * ratioQuadM S y) ^ (-((m + 1 : ℕ) : ℝ)) * Real.Gamma (m + 1) := by rfl

@[fun_prop]
theorem continuous_normalRatioPDFEvenZero (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    {S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ} (hS : S.PosDef) :
    Continuous (normalRatioPDFEvenZero μ S) := by
  rw [funext (normalRatioPDFEvenZero_def μ S)]
  refine Continuous.mul (Continuous.mul (by fun_prop) ?_) continuous_const
  refine Continuous.rpow_const (by fun_prop) fun y ↦ Or.inl ?_
  have hM := ratioQuadM_pos hS y; positivity

@[fun_prop]
theorem measurable_normalRatioPDFEvenZero (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ) :
    Measurable (normalRatioPDFEvenZero μ S) := by
  rw [funext (normalRatioPDFEvenZero_def μ S)]; fun_prop

/-- Evaluated even-dimension density formula (Section 2.2) expressing all integrals in
`normalRatioPDFEven` via `Real.Gamma`, $\int_0^d e^{-t^2}\,dt$, and
`TauCeti.lowerIncompleteGamma`. -/
def normalRatioPDFEvenEvaluated (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * m + 1))) : ℝ :=
  let M := ratioQuadM S y; let b := ratioShiftB μ S y; let a := ratioDiscrA μ S y
  let d := |b| / a * √((1 / 2 : ℝ) * M * a ^ 2); let c := d ^ 2
  2 * normalRatioNormConst S * a * Real.exp (1 / 2 - (1 / 2 : ℝ) * M * a) *
    ((∑ i ∈ Finset.Icc 1 (m + 1),
      (Nat.choose (2 * m + 1) (2 * m + 2 - 2 * i) : ℝ) * a ^ (2 * i - 1) *
        |b| ^ (2 * m + 2 - 2 * i) * (((1 / 2 : ℝ) * M * a ^ 2) ^ (-(i : ℝ)) * (1 / 2 : ℝ) *
          (Real.Gamma (i : ℝ) - TauCeti.lowerIncompleteGamma (i : ℝ) c))) +
    ((Nat.choose (2 * m + 1) (2 * m + 1) : ℝ) * |b| ^ (2 * m + 1) *
      (((1 / 2 : ℝ) * M * a ^ 2) ^ (-(1 / 2 : ℝ)) * ∫ t in (0 : ℝ)..d, Real.exp (-t ^ 2)) +
    ∑ i ∈ Finset.Icc 1 m,
      (Nat.choose (2 * m + 1) (2 * m + 1 - 2 * i) : ℝ) * a ^ (2 * i) *
        |b| ^ (2 * m + 1 - 2 * i) *
        (((1 / 2 : ℝ) * M * a ^ 2) ^ (-((1 / 2 : ℝ) + (i : ℝ))) * (1 / 2 : ℝ) *
          TauCeti.lowerIncompleteGamma ((i : ℝ) + 1 / 2) c)))

theorem normalRatioPDFEvenEvaluated_def (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ) (y : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    normalRatioPDFEvenEvaluated μ S y = 2 * normalRatioNormConst S * ratioDiscrA μ S y *
      Real.exp (1 / 2 - (1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y) *
      ((∑ i ∈ Finset.Icc 1 (m + 1), (Nat.choose (2 * m + 1) (2 * m + 2 - 2 * i) : ℝ) *
        ratioDiscrA μ S y ^ (2 * i - 1) * |ratioShiftB μ S y| ^ (2 * m + 2 - 2 * i) *
        (((1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2) ^ (-(i : ℝ)) * (1 / 2 : ℝ) *
          (Real.Gamma (i : ℝ) - TauCeti.lowerIncompleteGamma (i : ℝ)
            ((|ratioShiftB μ S y| / ratioDiscrA μ S y *
              √((1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2)) ^ 2)))) +
      ((Nat.choose (2 * m + 1) (2 * m + 1) : ℝ) * |ratioShiftB μ S y| ^ (2 * m + 1) *
        (((1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2) ^ (-(1 / 2 : ℝ)) *
          ∫ t in (0 : ℝ)..(|ratioShiftB μ S y| / ratioDiscrA μ S y *
            √((1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2)), Real.exp (-t ^ 2)) +
      ∑ i ∈ Finset.Icc 1 m, (Nat.choose (2 * m + 1) (2 * m + 1 - 2 * i) : ℝ) *
        ratioDiscrA μ S y ^ (2 * i) * |ratioShiftB μ S y| ^ (2 * m + 1 - 2 * i) *
        (((1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2) ^ (-((1 / 2 : ℝ) + (i : ℝ))) *
          (1 / 2 : ℝ) * TauCeti.lowerIncompleteGamma ((i : ℝ) + 1 / 2)
            ((|ratioShiftB μ S y| / ratioDiscrA μ S y *
              √((1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2)) ^ 2)))) := by rfl

private lemma integral_exp_neg_sq_eq_erf (x : ℝ) :
    ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) = √Real.pi / 2 * TauCeti.Real.erf x := by
  rw [TauCeti.Real.erf_def]
  have hpi : √Real.pi ≠ 0 := by positivity
  field_simp [hpi]

@[fun_prop]
theorem continuous_normalRatioPDFEvenEvaluated (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    {S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ} (hS : S.PosDef) :
    Continuous (normalRatioPDFEvenEvaluated μ S) := by
  rw [funext (normalRatioPDFEvenEvaluated_def μ S)]; simp_rw [integral_exp_neg_sq_eq_erf]
  have hd : Continuous fun y ↦ |ratioShiftB μ S y| / ratioDiscrA μ S y *
      √((1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2) :=
    Continuous.mul ((continuous_ratioShiftB μ hS).abs.div (continuous_ratioDiscrA μ hS)
      (ratioDiscrA_ne_zero μ hS)) (Continuous.sqrt (by fun_prop))
  have hbase : Continuous fun y ↦ (1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2 := by
    fun_prop
  have hpos : ∀ y, (1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2 ≠ 0 := fun y ↦ by
    have hM := ratioQuadM_pos hS y; have ha := ratioDiscrA_pos μ hS y; positivity
  have hrpow : ∀ r : ℝ, Continuous fun y ↦
      ((1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2) ^ r := fun r ↦
    hbase.rpow_const fun y ↦ Or.inl (hpos y)
  have hgam : ∀ s : ℝ, Continuous fun y ↦ TauCeti.lowerIncompleteGamma s ((|ratioShiftB μ S y| /
      ratioDiscrA μ S y * √((1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2)) ^ 2) :=
    fun s ↦ (TauCeti.continuous_lowerIncompleteGamma s).comp (hd.pow 2)
  have ht1 : ∀ i : ℕ, Continuous fun y ↦
      (Nat.choose (2 * m + 1) (2 * m + 2 - 2 * i) : ℝ) * ratioDiscrA μ S y ^ (2 * i - 1) *
        |ratioShiftB μ S y| ^ (2 * m + 2 - 2 * i) *
        (((1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2) ^ (-(i : ℝ)) * (1 / 2 : ℝ) *
          (Real.Gamma (i : ℝ) - TauCeti.lowerIncompleteGamma (i : ℝ) ((|ratioShiftB μ S y| /
            ratioDiscrA μ S y * √((1 / 2 : ℝ) * ratioQuadM S y *
              ratioDiscrA μ S y ^ 2)) ^ 2))) := fun i ↦
    Continuous.mul (by fun_prop) (Continuous.mul ((hrpow _).mul continuous_const)
      (continuous_const.sub (hgam _)))
  have ht2 : ∀ i : ℕ, Continuous fun y ↦
      (Nat.choose (2 * m + 1) (2 * m + 1 - 2 * i) : ℝ) * ratioDiscrA μ S y ^ (2 * i) *
        |ratioShiftB μ S y| ^ (2 * m + 1 - 2 * i) *
        (((1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2) ^ (-((1 / 2 : ℝ) + (i : ℝ))) *
          (1 / 2 : ℝ) * TauCeti.lowerIncompleteGamma ((i : ℝ) + 1 / 2) ((|ratioShiftB μ S y| /
            ratioDiscrA μ S y * √((1 / 2 : ℝ) * ratioQuadM S y *
              ratioDiscrA μ S y ^ 2)) ^ 2)) := fun i ↦
    Continuous.mul (by fun_prop) (Continuous.mul ((hrpow _).mul continuous_const) (hgam _))
  have ht0 : Continuous fun y ↦ TauCeti.Real.erf (|ratioShiftB μ S y| / ratioDiscrA μ S y *
      √((1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2)) :=
    TauCeti.Real.continuous_erf.comp hd
  fun_prop

@[fun_prop]
theorem measurable_normalRatioPDFEvenEvaluated (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    (S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ) :
    Measurable (normalRatioPDFEvenEvaluated μ S) := by
  rw [funext (normalRatioPDFEvenEvaluated_def μ S)]; simp_rw [integral_exp_neg_sq_eq_erf]
  have hd : Measurable fun y ↦ |ratioShiftB μ S y| / ratioDiscrA μ S y *
      √((1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2) := by fun_prop
  have hm_gam : ∀ s : ℝ, Measurable fun y ↦ TauCeti.lowerIncompleteGamma s ((|ratioShiftB μ S y| /
      ratioDiscrA μ S y * √((1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2)) ^ 2) :=
    fun s ↦ TauCeti.measurable_lowerIncompleteGamma.comp (measurable_const.prodMk (hd.pow_const 2))
  refine Measurable.mul (by fun_prop) (Measurable.add ?_ (Measurable.add ?_ ?_))
  · refine Finset.measurable_sum _ fun i _ ↦ Measurable.mul (by fun_prop) ?_
    exact Measurable.mul (by fun_prop) (measurable_const.sub (hm_gam (i : ℝ)))
  · exact Measurable.mul (by fun_prop) (Measurable.mul (by fun_prop)
      (measurable_const.mul (TauCeti.Real.continuous_erf.measurable.comp hd)))
  · refine Finset.measurable_sum _ fun i _ ↦ Measurable.mul (by fun_prop) ?_
    exact Measurable.mul (by fun_prop) (hm_gam ((i : ℝ) + 1 / 2))

end EvenDim

end ExplicitDensities

/-! ### 5. Section 3 Linear Approximation and Bivariate Normal Example -/

section LinearApprox

variable {d : ℕ}

/-- Linear matrix $A(t) \in \mathbb{R}^{d \times (d+1)}$ mapping $x = (x_0, x_1, \dots, x_d)$ to
$(x_1 - t_1 x_0, \dots, x_d - t_d x_0)$. -/
def ratioLinearMatrix (t : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin (d + 1)) ℝ :=
  Matrix.of fun i ↦ Fin.cases (-t i) (fun k ↦ if i = k then 1 else 0)

theorem ratioLinearMatrix_def (t : EuclideanSpace ℝ (Fin d)) :
    ratioLinearMatrix t =
      Matrix.of fun i ↦ Fin.cases (-t i) (fun k ↦ if i = k then 1 else 0) := by rfl

@[simp, grind =]
theorem ratioLinearMatrix_zero (t : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ratioLinearMatrix t i 0 = -t i := by rfl

@[simp, grind =]
theorem ratioLinearMatrix_succ (t : EuclideanSpace ℝ (Fin d)) (i k : Fin d) :
    ratioLinearMatrix t i (Fin.succ k) = if i = k then 1 else 0 := by rfl

@[fun_prop]
theorem continuous_ratioLinearMatrix : Continuous (ratioLinearMatrix (d := d)) := by
  rw [funext (ratioLinearMatrix_def (d := d))]
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j
  · simp only [Matrix.of_apply]
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).neg
  · simp only [Matrix.of_apply]; exact continuous_const

@[fun_prop]
theorem measurable_ratioLinearMatrix : Measurable (ratioLinearMatrix (d := d)) :=
  continuous_ratioLinearMatrix.measurable

/-- Linear combination $x \mapsto (x_{i+1} - t_i x_0)_{i}$ used in Section 3. -/
def ratioLinearDiff (t : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) :=
  (ratioLinearMatrix t).toEuclideanLin x

theorem ratioLinearDiff_def (t : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ratioLinearDiff t x = (ratioLinearMatrix t).toEuclideanLin x := by rfl

@[simp, grind =]
theorem ratioLinearDiff_apply (t : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    ratioLinearDiff t x i = x (Fin.succ i) - t i * x 0 := by
  rw [ratioLinearDiff_def]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, ratioLinearMatrix_zero, ratioLinearMatrix_succ, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- On the half-space `0 < x 0`, `normalRatioMap x i < t i` iff `ratioLinearDiff t x i < 0`. -/
theorem normalRatioMap_lt_iff_ratioLinearDiff_lt (t : EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : 0 < x 0) (i : Fin d) :
    normalRatioMap x i < t i ↔ ratioLinearDiff t x i < 0 := by
  rw [normalRatioMap_apply, ratioLinearDiff_apply, div_lt_iff₀ hx, sub_lt_zero]

@[fun_prop]
theorem continuous_ratioLinearDiff :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (d + 1)) ↦
      ratioLinearDiff p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (d + 1)) ↦
      ratioLinearDiff p.1 p.2) = fun p ↦ WithLp.toLp 2 (fun i ↦ p.2 (Fin.succ i) - p.1 i * p.2 0)
      := by ext p i; exact ratioLinearDiff_apply p.1 p.2 i
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  exact ((PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) (Fin.succ i)).comp
    continuous_snd).sub
    (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) 0).comp continuous_snd))

@[fun_prop]
theorem measurable_ratioLinearDiff :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (d + 1)) ↦
      ratioLinearDiff p.1 p.2) :=
  continuous_ratioLinearDiff.measurable

/-- Mean vector $(10, 0, 0)'$ for the Section 3 example. -/
def exampleMean3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![10, 0, 0]

theorem exampleMean3_def : exampleMean3 = WithLp.toLp 2 ![10, 0, 0] := by rfl

@[simp, grind =]
theorem exampleMean3_apply (i : Fin 3) : exampleMean3 i = ![10, 0, 0] i := by rfl

/-- Covariance matrix for the Section 3 example: unit variances and correlations `1 / 2`. -/
def exampleCov3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1 / 2, 1 / 2], ![1 / 2, 1, 1 / 2], ![1 / 2, 1 / 2, 1]]

theorem exampleCov3_def :
    exampleCov3 = Matrix.of ![![1, 1 / 2, 1 / 2], ![1 / 2, 1, 1 / 2], ![1 / 2, 1 / 2, 1]] := by rfl

@[simp, grind =]
theorem exampleCov3_apply (i j : Fin 3) :
    exampleCov3 i j = ![![1, 1 / 2, 1 / 2], ![1 / 2, 1, 1 / 2], ![1 / 2, 1 / 2, 1]] i j := by rfl

/-- The covariance matrix `exampleCov3` is positive definite. -/
theorem exampleCov3_posDef : exampleCov3.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hquad : star x ⬝ᵥ (exampleCov3 *ᵥ x) =
        (1 / 2 : ℝ) * ((x 0 + x 1 + x 2) ^ 2 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, exampleCov3_apply,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> simp [h]
    rcases hne with h0 | h1 | h2 <;> positivity

/-- Threshold vector $t = (2, 3)'$ for the Section 3 example. -/
def exampleThreshold2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]

theorem exampleThreshold2_def : exampleThreshold2 = WithLp.toLp 2 ![2, 3] := by rfl

@[simp, grind =]
theorem exampleThreshold2_apply (i : Fin 2) : exampleThreshold2 i = ![2, 3] i := by rfl

/-- Transformed bivariate mean $(-20, -30)'$ in Section 3. -/
def exampleOutMean2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-20, -30]

theorem exampleOutMean2_def : exampleOutMean2 = WithLp.toLp 2 ![-20, -30] := by rfl

@[simp, grind =]
theorem exampleOutMean2_apply (i : Fin 2) : exampleOutMean2 i = ![-20, -30] i := by rfl

/-- Exact transformed bivariate covariance matrix `![![3, 4], ![4, 7]]` in Section 3. -/
def exampleOutCov2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 4], ![4, 7]]

theorem exampleOutCov2_def : exampleOutCov2 = Matrix.of ![![3, 4], ![4, 7]] := by rfl

@[simp, grind =]
theorem exampleOutCov2_apply (i j : Fin 2) :
    exampleOutCov2 i j = ![![3, 4], ![4, 7]] i j := by rfl

/-- The exact covariance matrix `exampleOutCov2` is positive definite. -/
theorem exampleOutCov2_posDef : exampleOutCov2.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hquad : star x ⬝ᵥ (exampleOutCov2 *ᵥ x) =
        3 * (x 0 + 4 / 3 * x 1) ^ 2 + (5 / 3 : ℝ) * x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, exampleOutCov2_apply,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> simp [h]
    rcases hne with h0 | h1
    · by_cases h1' : x 1 = 0
      · simp [h1', sq_pos_of_ne_zero h0]
      · positivity
    · positivity

/-- Source literal transformed bivariate covariance matrix `![![3, 9 / 2], ![9 / 2, 7]]` from
Section 3. -/
def exampleOutCov2Lit : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 9 / 2], ![9 / 2, 7]]

theorem exampleOutCov2Lit_def :
    exampleOutCov2Lit = Matrix.of ![![3, 9 / 2], ![9 / 2, 7]] := by rfl

@[simp, grind =]
theorem exampleOutCov2Lit_apply (i j : Fin 2) :
    exampleOutCov2Lit i j = ![![3, 9 / 2], ![9 / 2, 7]] i j := by rfl

end LinearApprox

/-! ### 6. Section 4 Economic Demand and Elasticity Definitions -/

section Economics

/-- Linear demand model $y = \beta_0 + \beta_1 p + \beta_2 m + \varepsilon$ (Section 4). -/
def demandLinearModel (β₀ β₁ β₂ p m ε : ℝ) : ℝ := β₀ + β₁ * p + β₂ * m + ε

theorem demandLinearModel_def (β₀ β₁ β₂ p m ε : ℝ) :
    demandLinearModel β₀ β₁ β₂ p m ε = β₀ + β₁ * p + β₂ * m + ε := by rfl

@[fun_prop]
theorem continuous_demandLinearModel (β₀ β₁ β₂ : ℝ) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ demandLinearModel β₀ β₁ β₂ q.1 q.2.1 q.2.2) := by
  simp_rw [demandLinearModel_def]; fun_prop

@[fun_prop]
theorem measurable_demandLinearModel (β₀ β₁ β₂ : ℝ) :
    Measurable (fun q : ℝ × ℝ × ℝ ↦ demandLinearModel β₀ β₁ β₂ q.1 q.2.1 q.2.2) :=
  (continuous_demandLinearModel β₀ β₁ β₂).measurable

/-- Price elasticity $\varepsilon_p = \beta_1 p / y$ (Section 4). -/
def priceElasticity (β₁ p y : ℝ) : ℝ := β₁ * p / y

theorem priceElasticity_def (β₁ p y : ℝ) : priceElasticity β₁ p y = β₁ * p / y := by rfl

/-- `priceElasticity` is continuous where `y ≠ 0`. -/
theorem continuousOn_priceElasticity (β₁ : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ priceElasticity β₁ q.1 q.2) {q | q.2 ≠ 0} := by
  intro q hq; simp_rw [priceElasticity_def]
  exact ((continuous_const.mul continuous_fst).continuousAt.div
    continuous_snd.continuousAt hq).continuousWithinAt

@[fun_prop]
theorem measurable_priceElasticity (β₁ : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ priceElasticity β₁ q.1 q.2) := by
  simp_rw [priceElasticity_def]; fun_prop

/-- Income elasticity $\varepsilon_m = \beta_2 m / y$ (Section 4). -/
def incomeElasticity (β₂ m y : ℝ) : ℝ := β₂ * m / y

theorem incomeElasticity_def (β₂ m y : ℝ) : incomeElasticity β₂ m y = β₂ * m / y := by rfl

/-- `incomeElasticity` is continuous where `y ≠ 0`. -/
theorem continuousOn_incomeElasticity (β₂ : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ incomeElasticity β₂ q.1 q.2) {q | q.2 ≠ 0} := by
  intro q hq; simp_rw [incomeElasticity_def]
  exact ((continuous_const.mul continuous_fst).continuousAt.div
    continuous_snd.continuousAt hq).continuousWithinAt

@[fun_prop]
theorem measurable_incomeElasticity (β₂ : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ incomeElasticity β₂ q.1 q.2) := by
  simp_rw [incomeElasticity_def]; fun_prop

/-- Joint elasticity vector $(\varepsilon_p, \varepsilon_m) \in \mathbb{R}^2$ under the linear
demand model (Section 4). -/
def elasticityPair {Ω : Type*} (β₀ β₁ β₂ : ℝ) (p m ε : Ω → ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin 2) :=
  let y := demandLinearModel β₀ β₁ β₂ (p ω) (m ω) (ε ω)
  WithLp.toLp 2 ![priceElasticity β₁ (p ω) y, incomeElasticity β₂ (m ω) y]

theorem elasticityPair_def {Ω : Type*} (β₀ β₁ β₂ : ℝ) (p m ε : Ω → ℝ) (ω : Ω) :
    elasticityPair β₀ β₁ β₂ p m ε ω =
      WithLp.toLp 2
        ![priceElasticity β₁ (p ω) (demandLinearModel β₀ β₁ β₂ (p ω) (m ω) (ε ω)),
          incomeElasticity β₂ (m ω) (demandLinearModel β₀ β₁ β₂ (p ω) (m ω) (ε ω))] := by rfl

@[simp, grind =]
theorem elasticityPair_zero {Ω : Type*} (β₀ β₁ β₂ : ℝ) (p m ε : Ω → ℝ) (ω : Ω) :
    elasticityPair β₀ β₁ β₂ p m ε ω 0 =
      priceElasticity β₁ (p ω) (demandLinearModel β₀ β₁ β₂ (p ω) (m ω) (ε ω)) := by rfl

@[simp, grind =]
theorem elasticityPair_one {Ω : Type*} (β₀ β₁ β₂ : ℝ) (p m ε : Ω → ℝ) (ω : Ω) :
    elasticityPair β₀ β₁ β₂ p m ε ω 1 =
      incomeElasticity β₂ (m ω) (demandLinearModel β₀ β₁ β₂ (p ω) (m ω) (ε ω)) := by rfl

/-- `elasticityPair` is continuous where demand `y` is nonzero and `p`, `m`, `ε` are continuous.
-/
theorem continuousAt_elasticityPair {Ω : Type*} [TopologicalSpace Ω] (β₀ β₁ β₂ : ℝ)
    {p m ε : Ω → ℝ} {ω : Ω} (hp : ContinuousAt p ω) (hm : ContinuousAt m ω)
    (hε : ContinuousAt ε ω) (hy : demandLinearModel β₀ β₁ β₂ (p ω) (m ω) (ε ω) ≠ 0) :
    ContinuousAt (elasticityPair β₀ β₁ β₂ p m ε) ω := by
  rw [funext (elasticityPair_def β₀ β₁ β₂ p m ε)]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.comp
    (continuousAt_pi.mpr fun i ↦ ?_)
  have hyc : ContinuousAt (fun ω' ↦ demandLinearModel β₀ β₁ β₂ (p ω') (m ω') (ε ω')) ω :=
    (continuous_demandLinearModel β₀ β₁ β₂).continuousAt.comp (hp.prodMk (hm.prodMk hε))
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, priceElasticity_def]
    fun_prop (disch := exact hy)
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_one, incomeElasticity_def]
    fun_prop (disch := exact hy)

@[fun_prop]
theorem measurable_elasticityPair {Ω : Type*} [MeasurableSpace Ω] (β₀ β₁ β₂ : ℝ)
    {p m ε : Ω → ℝ} (hp : Measurable p) (hm : Measurable m) (hε : Measurable ε) :
    Measurable (elasticityPair β₀ β₁ β₂ p m ε) := by
  rw [funext (elasticityPair_def β₀ β₁ β₂ p m ε)]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ ?_)
  have hym : Measurable fun ω ↦ demandLinearModel β₀ β₁ β₂ (p ω) (m ω) (ε ω) :=
    (measurable_demandLinearModel β₀ β₁ β₂).comp (hp.prodMk (hm.prodMk hε))
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, priceElasticity_def]; fun_prop
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_one, incomeElasticity_def]; fun_prop

/-- Linear matrix mapping $(p, m, \varepsilon)'$ to $(\beta_1 p + \beta_2 m + \varepsilon,
\beta_1 p, \beta_2 m)'$ for the Section 4 normal-ratio reduction. -/
def elasticityAffineMatrix (β₁ β₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![β₁, β₂, 1], ![β₁, 0, 0], ![0, β₂, 0]]

theorem elasticityAffineMatrix_def (β₁ β₂ : ℝ) :
    elasticityAffineMatrix β₁ β₂ =
      Matrix.of ![![β₁, β₂, 1], ![β₁, 0, 0], ![0, β₂, 0]] := by rfl

@[simp, grind =]
theorem elasticityAffineMatrix_apply (β₁ β₂ : ℝ) (i j : Fin 3) :
    elasticityAffineMatrix β₁ β₂ i j =
      ![![β₁, β₂, 1], ![β₁, 0, 0], ![0, β₂, 0]] i j := by rfl

@[fun_prop]
theorem continuous_elasticityAffineMatrix :
    Continuous (fun p : ℝ × ℝ ↦ elasticityAffineMatrix p.1 p.2) := by
  simp_rw [elasticityAffineMatrix_def]
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply] <;> fun_prop

@[fun_prop]
theorem measurable_elasticityAffineMatrix :
    Measurable (fun p : ℝ × ℝ ↦ elasticityAffineMatrix p.1 p.2) :=
  continuous_elasticityAffineMatrix.measurable

/-- Translation vector $(\beta_0, 0, 0)'$ for the Section 4 normal-ratio reduction. -/
def elasticityOffset (β₀ : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![β₀, 0, 0]

theorem elasticityOffset_def (β₀ : ℝ) :
    elasticityOffset β₀ = WithLp.toLp 2 ![β₀, 0, 0] := by rfl

@[simp, grind =]
theorem elasticityOffset_apply (β₀ : ℝ) (i : Fin 3) :
    elasticityOffset β₀ i = ![β₀, 0, 0] i := by rfl

@[fun_prop]
theorem continuous_elasticityOffset : Continuous elasticityOffset := by
  rw [funext elasticityOffset_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> fun_prop

@[fun_prop]
theorem measurable_elasticityOffset : Measurable elasticityOffset :=
  continuous_elasticityOffset.measurable

/-- Coordinate evaluation of the Section 4 affine map
$x \mapsto \mathrm{elasticityAffineMatrix}(\beta_1, \beta_2) x$
$+ \mathrm{elasticityOffset}(\beta_0)$. -/
@[simp, grind =]
theorem elasticityAffine_apply (β₀ β₁ β₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (elasticityAffineMatrix β₁ β₂).toEuclideanLin x + elasticityOffset β₀ =
      WithLp.toLp 2
        ![demandLinearModel β₀ β₁ β₂ (x 0) (x 1) (x 2), β₁ * x 0, β₂ * x 1] := by
  ext i
  fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, demandLinearModel_def]; ring

/-- Composing `normalRatioMap` with the Section 4 affine map recovers `elasticityPair`. -/
theorem normalRatioMap_elasticityAffine (β₀ β₁ β₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    normalRatioMap ((elasticityAffineMatrix β₁ β₂).toEuclideanLin x + elasticityOffset β₀) =
      elasticityPair β₀ β₁ β₂ (fun v ↦ v 0) (fun v ↦ v 1) (fun v ↦ v 2) x := by
  rw [elasticityAffine_apply, elasticityPair_def]
  ext i; fin_cases i <;> simp [priceElasticity_def, incomeElasticity_def]

end Economics

end Papers.arxiv_2310_14306

end
