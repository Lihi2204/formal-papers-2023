module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixiang Ren, Yunfei Peng, Xianxin Song,
   Yuan Fang, Ling Qiu, Liang Liu, Derrick Wing Kwan Ng, Jie Xu, "Fundamental CRB-Rate Tradeoff
   in Multi-Antenna ISAC Systems with Information Multicasting and Multi-Target Sensing",
   arXiv:2307.11337 (v1), https://arxiv.org/abs/2307.11337. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2307_11337.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Analysis.Matrix.UnitarySVD
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Fisher Information Matrix for CSCG Mean Models and Scenario II ISAC Sensing

This module formalizes the complex circularly symmetric Gaussian (CSCG) Fisher information
lemma and the block Fisher information matrix derivation in Section II-B (`arXiv:2307.11337v1`,
`MulticastISACDraftarxiv.tex`) of Ren et al., *Fundamental CRB-Rate Tradeoff in Multi-Antenna ISAC
Systems with Information Multicasting and Multi-Target Sensing*:

1. **CSCG mean-parameter score and Lemma 1 (`\label{lem:1-1}`, Eq. `(12)`)**: for a CSCG family
   `θ ↦ properComplexGaussianMeasure (μ_fn θ) C` with constant positive-definite covariance `C`,
   we construct the score function `cscgMeanScoreFun` and continuous linear score operator
   `cscgMeanScoreOp`, prove `HasDirectionalScoreAt` and `HasLinearScoreOpAt` for any
   Fréchet-differentiable mean map `μ_fn`, evaluate the exact $L^2$ inner product via complex
   covariance and vanishing pseudocovariance, and deduce the entrywise Fisher information formula
   `fisherMatrix S i j = 2 * (star (∂_i μ) ⬝ᵥ C⁻¹ *ᵥ (∂_j μ)).re` and positive semidefiniteness.
2. **Scenario II block FIM derivation (Eqs. `(13)`–`(17)`)**: we formalize the parameterized mean
   `scenarioIIMean` of Eqs. `(8)`–`(9)`, prove its Fréchet differentiability
   `hasFDerivAt_scenarioIIMean`, derive the exact `3M × 3M` block Fisher information matrix
   `scenarioIIFIM` from Lemma 1 under the sample covariance relation `X * Xᴴ = L • S_x`, and prove
   symmetry, positive semidefiniteness, and the injectivity criterion for positive definiteness.

## Main declarations

- `Papers.arxiv_2307_11337.cscgMeanScoreFun`, `Papers.arxiv_2307_11337.cscgMeanScoreOp`:
  pointwise and $L^2$ score operator for CSCG mean estimation.
- `Papers.arxiv_2307_11337.integral_mul_cscgMeanScoreFun`,
  `Papers.arxiv_2307_11337.hasDirectionalScoreAt_properComplexGaussianMeasure`,
  `Papers.arxiv_2307_11337.hasLinearScoreOpAt_properComplexGaussianMeasure`: quadratic-mean
  score regularity for differentiable CSCG mean models.
- `Papers.arxiv_2307_11337.cscgFisherMatrix_apply`,
  `Papers.arxiv_2307_11337.cscgFisherMatrix_apply_eq_deriv`,
  `Papers.arxiv_2307_11337.posSemidef_cscgFisherMatrix`: Lemma 1 (Eq. `(12)`).
- `Papers.arxiv_2307_11337.scenarioIIMean`, `Papers.arxiv_2307_11337.scenarioIIDerivMat`,
  `Papers.arxiv_2307_11337.scenarioIIDerivCLM`,
  `Papers.arxiv_2307_11337.hasFDerivAt_scenarioIIMean`: Scenario II received-echo mean model and
  its exact Fréchet derivative.
- `Papers.arxiv_2307_11337.fisherMatrix_scenarioIIDerivCLM_eq_scenarioIIFIM`,
  `Papers.arxiv_2307_11337.isSymm_scenarioIIFIM`,
  `Papers.arxiv_2307_11337.posSemidef_scenarioIIFIM`,
  `Papers.arxiv_2307_11337.posDef_scenarioIIFIM_iff_injective`: exact derivation and spectral
  properties of Eqs. `(13)`–`(17)` from Lemma 1.

## Source correspondence

- `MulticastISACDraftarxiv.tex` (`arXiv:2307.11337v1`):
  - Lemma 1 (`\label{lem:1-1}`, Eq. `(12)`): `cscgMeanScoreFun`, `cscgMeanScoreOp`,
    `hasLinearScoreOpAt_properComplexGaussianMeasure`, `cscgFisherMatrix_apply`,
    `cscgFisherMatrix_apply_eq_deriv`.
  - Eqs. `(8)`–`(9)` (`\label{eq:Total received signal}`, `\label{eq:vector form}`),
    Eqs. `(13)`–`(17)` (`\label{eq:FIM}`): `scenarioIIMean`, `hasFDerivAt_scenarioIIMean`,
    `fisherMatrix_scenarioIIDerivCLM_eq_scenarioIIFIM`, `posSemidef_scenarioIIFIM`,
    `posDef_scenarioIIFIM_iff_injective`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_11337

open Complex Matrix Filter MeasureTheory ProbabilityTheory TauCeti.Probability InformationTheory
open scoped ENNReal NNReal Topology InnerProductSpace Matrix ComplexOrder

/-! ### Section 1: CSCG Score Operator and Lemma 1 -/

section CSCGScore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pointwise directional score function `z ↦ 2 * Re(dμᴴ C⁻¹ (z - μ₀))` of a proper complex
Gaussian location family `μ ↦ 𝒞𝒩(μ, C)` with constant covariance `C`. -/
def cscgMeanScoreFun (C : Matrix ι ι ℂ) (dμ μ₀ z : ι → ℂ) : ℝ :=
  2 * (star dμ ⬝ᵥ C⁻¹ *ᵥ (z - μ₀)).re

/-- Definitional expansion of `cscgMeanScoreFun`. -/
lemma cscgMeanScoreFun_def (C : Matrix ι ι ℂ) (dμ μ₀ : ι → ℂ) :
    cscgMeanScoreFun C dμ μ₀ = fun z ↦ 2 * (star dμ ⬝ᵥ C⁻¹ *ᵥ (z - μ₀)).re := by rfl

/-- Evaluation of `cscgMeanScoreFun` at `z`. -/
@[simp, grind =]
theorem cscgMeanScoreFun_apply (C : Matrix ι ι ℂ) (dμ μ₀ z : ι → ℂ) :
    cscgMeanScoreFun C dμ μ₀ z = 2 * (star dμ ⬝ᵥ C⁻¹ *ᵥ (z - μ₀)).re := by rfl

/-- Continuity of `z ↦ cscgMeanScoreFun C dμ μ₀ z`. -/
@[fun_prop]
theorem continuous_cscgMeanScoreFun (C : Matrix ι ι ℂ) (dμ μ₀ : ι → ℂ) :
    Continuous (cscgMeanScoreFun C dμ μ₀) := by
  rw [cscgMeanScoreFun_def]
  fun_prop

/-- Measurability of `z ↦ cscgMeanScoreFun C dμ μ₀ z`. -/
@[fun_prop]
theorem measurable_cscgMeanScoreFun (C : Matrix ι ι ℂ) (dμ μ₀ : ι → ℂ) :
    Measurable (cscgMeanScoreFun C dμ μ₀) :=
  (continuous_cscgMeanScoreFun C dμ μ₀).measurable

/-- Additivity of `cscgMeanScoreFun` in the mean direction `dμ`. -/
theorem cscgMeanScoreFun_add (C : Matrix ι ι ℂ) (dμ₁ dμ₂ μ₀ z : ι → ℂ) :
    cscgMeanScoreFun C (dμ₁ + dμ₂) μ₀ z =
      cscgMeanScoreFun C dμ₁ μ₀ z + cscgMeanScoreFun C dμ₂ μ₀ z := by
  simp only [cscgMeanScoreFun_apply, star_add, add_dotProduct, Complex.add_re]
  ring

/-- Real scalar homogeneity of `cscgMeanScoreFun` in the mean direction `dμ`. -/
theorem cscgMeanScoreFun_smul (C : Matrix ι ι ℂ) (c : ℝ) (dμ μ₀ z : ι → ℂ) :
    cscgMeanScoreFun C (c • dμ) μ₀ z = c * cscgMeanScoreFun C dμ μ₀ z := by
  simp only [cscgMeanScoreFun_apply, Pi.smul_def, Complex.real_smul]
  have hstar : star (fun i ↦ (c : ℂ) * dμ i) = (c : ℂ) • star dμ := by
    ext i; simp [Complex.conj_ofReal]
  rw [hstar, smul_dotProduct, smul_eq_mul, Complex.re_ofReal_mul]
  ring

private def cscgScoreLinearCLM (C : Matrix ι ι ℂ) (dμ : ι → ℂ) : (ι → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ 2 * (star dμ ⬝ᵥ C⁻¹ *ᵥ w).re
      map_add' := fun w₁ w₂ ↦ by
        simp only [Matrix.mulVec_add, dotProduct_add, Complex.add_re]
        ring
      map_smul' := fun c w ↦ by
        have hsm : (c • w : ι → ℂ) = (c : ℂ) • w := by ext i; simp [Complex.real_smul]
        rw [hsm, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
        simp only [RingHom.id_apply, smul_eq_mul]
        ring }

/-- Square-integrability of `cscgMeanScoreFun C dμ μ₀` under `properComplexGaussianMeasure μ₀ C`.
-/
theorem memLp_cscgMeanScoreFun (C : Matrix ι ι ℂ) (dμ μ₀ : ι → ℂ) :
    MemLp (cscgMeanScoreFun C dμ μ₀) 2 (properComplexGaussianMeasure μ₀ C) := by
  have hsub : MemLp (fun z : ι → ℂ ↦ z - μ₀) 2 (properComplexGaussianMeasure μ₀ C) :=
    (IsGaussian.memLp_two_id (μ := properComplexGaussianMeasure μ₀ C)).sub (memLp_const μ₀)
  simpa only [cscgScoreLinearCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, cscgMeanScoreFun_def] using
    hsub.continuousLinearMap_comp (cscgScoreLinearCLM C dμ)

private lemma star_dotProduct_inv_mulVec_eq {C : Matrix ι ι ℂ} (hC : C.PosDef)
    (v x : ι → ℂ) :
    star v ⬝ᵥ C⁻¹ *ᵥ x = star (C⁻¹ *ᵥ v) ⬝ᵥ x := by
  have hinvH : C⁻¹.IsHermitian := hC.inv.isHermitian
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul']
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : star (C⁻¹ i j) = C⁻¹ j i := by
    simpa [Matrix.conjTranspose_apply] using congr_fun₂ hinvH.eq j i
  rw [← hij, star_star]
  ring

private lemma star_inv_mulVec_dotProduct_mulVec {C : Matrix ι ι ℂ} (hC : C.PosDef)
    (v w : ι → ℂ) :
    star (C⁻¹ *ᵥ v) ⬝ᵥ C *ᵥ (C⁻¹ *ᵥ w) = star v ⬝ᵥ C⁻¹ *ᵥ w := by
  have hunit : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
  rw [← star_dotProduct_inv_mulVec_eq hC v (C *ᵥ (C⁻¹ *ᵥ w)), Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C hunit, Matrix.one_mul]

private lemma complex_two_re_eq_add_star (z : ℂ) : ((2 * z.re : ℝ) : ℂ) = z + star z := by
  apply Complex.ext <;> simp [two_mul]

/-- Exact $L^2$ inner product of CSCG mean scores under `properComplexGaussianMeasure μ₀ C`:
`∫ z, s_v(z) s_w(z) = 2 * Re(vᴴ C⁻¹ w)`. -/
theorem integral_mul_cscgMeanScoreFun {C : Matrix ι ι ℂ} (hC : C.PosDef) (v w μ₀ : ι → ℂ) :
    ∫ z, cscgMeanScoreFun C v μ₀ z * cscgMeanScoreFun C w μ₀ z
        ∂properComplexGaussianMeasure μ₀ C =
      2 * (star v ⬝ᵥ C⁻¹ *ᵥ w).re := by
  let P : Measure (ι → ℂ) := properComplexGaussianMeasure μ₀ C
  let u₁ : ι → ℂ := C⁻¹ *ᵥ v
  let u₂ : ι → ℂ := C⁻¹ *ᵥ w
  let T1 : ι → ι → (ι → ℂ) → ℂ := fun i j z ↦
    (star (u₁ i) * star (u₂ j)) * ((z i - μ₀ i) * (z j - μ₀ j))
  let T2 : ι → ι → (ι → ℂ) → ℂ := fun i j z ↦
    (u₁ i * u₂ j) * star ((z i - μ₀ i) * (z j - μ₀ j))
  let T3 : ι → ι → (ι → ℂ) → ℂ := fun i j z ↦
    (star (u₁ i) * u₂ j) * ((z i - μ₀ i) * star (z j - μ₀ j))
  let T4 : ι → ι → (ι → ℂ) → ℂ := fun i j z ↦
    (u₁ i * star (u₂ j)) * ((z j - μ₀ j) * star (z i - μ₀ i))
  have hcast : ∀ z : ι → ℂ,
      ((cscgMeanScoreFun C v μ₀ z * cscgMeanScoreFun C w μ₀ z : ℝ) : ℂ) =
        ∑ i : ι, ∑ j : ι, (T1 i j z + T2 i j z + T3 i j z + T4 i j z) := by
    intro z
    have hv : ((cscgMeanScoreFun C v μ₀ z : ℝ) : ℂ) =
        star u₁ ⬝ᵥ (z - μ₀) + star (star u₁ ⬝ᵥ (z - μ₀)) := by
      rw [cscgMeanScoreFun_apply, star_dotProduct_inv_mulVec_eq hC v (z - μ₀),
        complex_two_re_eq_add_star]
    have hw : ((cscgMeanScoreFun C w μ₀ z : ℝ) : ℂ) =
        star u₂ ⬝ᵥ (z - μ₀) + star (star u₂ ⬝ᵥ (z - μ₀)) := by
      rw [cscgMeanScoreFun_apply, star_dotProduct_inv_mulVec_eq hC w (z - μ₀),
        complex_two_re_eq_add_star]
    rw [Complex.ofReal_mul, hv, hw]
    simp only [dotProduct, Pi.star_apply, Pi.sub_apply, star_sum, star_mul', star_star]
    simp_rw [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    simp only [T1, T2, T3, T4, star_mul', mul_comm, mul_left_comm, mul_assoc]
    abel
  have hInt1 : ∀ i j, Integrable (T1 i j) P := fun i j ↦
    (integrable_mul_sub_properComplexGaussianMeasure μ₀ C i j).const_mul _
  have hInt2 : ∀ i j, Integrable (T2 i j) P := fun i j ↦
    (Complex.conjLIE.toContinuousLinearMap.integrable_comp
      (integrable_mul_sub_properComplexGaussianMeasure μ₀ C i j)).const_mul _
  have hInt3 : ∀ i j, Integrable (T3 i j) P := fun i j ↦
    (integrable_mul_conj_sub_properComplexGaussianMeasure μ₀ C i j).const_mul _
  have hInt4 : ∀ i j, Integrable (T4 i j) P := fun i j ↦
    (integrable_mul_conj_sub_properComplexGaussianMeasure μ₀ C j i).const_mul _
  have hIntTerm : ∀ i j, Integrable (fun z ↦ T1 i j z + T2 i j z + T3 i j z + T4 i j z) P :=
    fun i j ↦ (((hInt1 i j).add (hInt2 i j)).add (hInt3 i j)).add (hInt4 i j)
  have hIntInner : ∀ i,
      Integrable (fun z ↦ ∑ j : ι, (T1 i j z + T2 i j z + T3 i j z + T4 i j z)) P :=
    fun i ↦ integrable_finsetSum _ fun j _ ↦ hIntTerm i j
  have hI1 : ∀ i j, ∫ z, T1 i j z ∂P = 0 := fun i j ↦ by
    dsimp [T1, P]
    rw [integral_const_mul, integral_mul_sub_properComplexGaussianMeasure μ₀ hC.posSemidef i j,
      mul_zero]
  have hI2 : ∀ i j, ∫ z, T2 i j z ∂P = 0 := fun i j ↦ by
    dsimp [T2, P]
    rw [integral_const_mul, integral_conj,
      integral_mul_sub_properComplexGaussianMeasure μ₀ hC.posSemidef i j,
      map_zero (starRingEnd ℂ), mul_zero]
  have hI3 : ∀ i j, ∫ z, T3 i j z ∂P = (star (u₁ i) * u₂ j) * C i j := fun i j ↦ by
    dsimp [T3, P]
    rw [integral_const_mul]
    congr 1
    exact integral_mul_conj_sub_properComplexGaussianMeasure μ₀ hC.posSemidef i j
  have hI4 : ∀ i j, ∫ z, T4 i j z ∂P = (u₁ i * star (u₂ j)) * C j i := fun i j ↦ by
    dsimp [T4, P]
    rw [integral_const_mul]
    congr 1
    exact integral_mul_conj_sub_properComplexGaussianMeasure μ₀ hC.posSemidef j i
  have hComplex :
      ((∫ z, cscgMeanScoreFun C v μ₀ z * cscgMeanScoreFun C w μ₀ z ∂P : ℝ) : ℂ) =
        ((2 * (star v ⬝ᵥ C⁻¹ *ᵥ w).re : ℝ) : ℂ) := by
    have hofReal :
        ((∫ z, cscgMeanScoreFun C v μ₀ z * cscgMeanScoreFun C w μ₀ z ∂P : ℝ) : ℂ) =
          ∫ z, ((cscgMeanScoreFun C v μ₀ z * cscgMeanScoreFun C w μ₀ z : ℝ) : ℂ) ∂P := by
      simpa [RCLike.ofReal_eq_complex_ofReal] using
        (integral_ofReal (𝕜 := ℂ) (μ := P)
          (f := fun z ↦ cscgMeanScoreFun C v μ₀ z * cscgMeanScoreFun C w μ₀ z)).symm
    rw [hofReal]
    have hfun : (fun z ↦ ((cscgMeanScoreFun C v μ₀ z * cscgMeanScoreFun C w μ₀ z : ℝ) : ℂ)) =
        fun z ↦ ∑ i : ι, ∑ j : ι, (T1 i j z + T2 i j z + T3 i j z + T4 i j z) :=
      funext hcast
    rw [hfun, integral_finsetSum _ fun i _ ↦ hIntInner i]
    have hsum_inner : ∀ i : ι,
        ∫ z, ∑ j : ι, (T1 i j z + T2 i j z + T3 i j z + T4 i j z) ∂P =
          ∑ j : ι, ∫ z, (T1 i j z + T2 i j z + T3 i j z + T4 i j z) ∂P :=
      fun i ↦ integral_finsetSum _ fun j _ ↦ hIntTerm i j
    simp_rw [hsum_inner]
    have hterm_int : ∀ i j : ι,
        ∫ z, (T1 i j z + T2 i j z + T3 i j z + T4 i j z) ∂P =
          (star (u₁ i) * u₂ j) * C i j + (u₁ i * star (u₂ j)) * C j i := by
      intro i j
      have ha1 := integral_add (f := fun z ↦ T1 i j z + T2 i j z + T3 i j z) (g := T4 i j)
        (((hInt1 i j).add (hInt2 i j)).add (hInt3 i j)) (hInt4 i j)
      have ha2 := integral_add (f := fun z ↦ T1 i j z + T2 i j z) (g := T3 i j)
        ((hInt1 i j).add (hInt2 i j)) (hInt3 i j)
      have ha3 := integral_add (f := T1 i j) (g := T2 i j) (hInt1 i j) (hInt2 i j)
      rw [ha1, ha2, ha3, hI1, hI2, hI3, hI4]
      simp
    simp_rw [hterm_int, Finset.sum_add_distrib]
    have hsum3 : (∑ i : ι, ∑ j : ι, (star (u₁ i) * u₂ j) * C i j) = star v ⬝ᵥ C⁻¹ *ᵥ w := by
      rw [← star_inv_mulVec_dotProduct_mulVec hC v w]
      change (∑ i : ι, ∑ j : ι, (star (u₁ i) * u₂ j) * C i j) = star u₁ ⬝ᵥ C *ᵥ u₂
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hsum4 :
        (∑ i : ι, ∑ j : ι, (u₁ i * star (u₂ j)) * C j i) = star (star v ⬝ᵥ C⁻¹ *ᵥ w) := by
      have hswap : (∑ i : ι, ∑ j : ι, (u₁ i * star (u₂ j)) * C j i) = star w ⬝ᵥ C⁻¹ *ᵥ v := by
        rw [← star_inv_mulVec_dotProduct_mulVec hC w v, Finset.sum_comm]
        change (∑ j : ι, ∑ i : ι, (u₁ i * star (u₂ j)) * C j i) = star u₂ ⬝ᵥ C *ᵥ u₁
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hswap, star_dotProduct_inv_mulVec_eq hC v w]
      have h2 : star (star (C⁻¹ *ᵥ v) ⬝ᵥ w) = star w ⬝ᵥ C⁻¹ *ᵥ v := by
        simp [dotProduct, star_sum, mul_comm]
      rw [h2]
    rw [hsum3, hsum4, complex_two_re_eq_add_star]
  exact Complex.ofReal_inj.mp hComplex

/-- Continuous linear score operator `v ↦ (z ↦ 2 * Re(vᴴ C⁻¹ (z - μ₀)))` in
`(ι → ℂ) →L[ℝ] Lp ℝ 2 (properComplexGaussianMeasure μ₀ C)`. -/
def cscgMeanScoreOp (C : Matrix ι ι ℂ) (μ₀ : ι → ℂ) :
    (ι → ℂ) →L[ℝ] Lp ℝ 2 (properComplexGaussianMeasure μ₀ C) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (memLp_cscgMeanScoreFun C v μ₀).toLp (cscgMeanScoreFun C v μ₀)
      map_add' := fun v₁ v₂ ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_cscgMeanScoreFun C (v₁ + v₂) μ₀).coeFn_toLp,
          Lp.coeFn_add ((memLp_cscgMeanScoreFun C v₁ μ₀).toLp (cscgMeanScoreFun C v₁ μ₀))
            ((memLp_cscgMeanScoreFun C v₂ μ₀).toLp (cscgMeanScoreFun C v₂ μ₀)),
          (memLp_cscgMeanScoreFun C v₁ μ₀).coeFn_toLp,
          (memLp_cscgMeanScoreFun C v₂ μ₀).coeFn_toLp] with z hsum hadd h1 h2
        rw [hsum, hadd, Pi.add_apply, h1, h2, cscgMeanScoreFun_add]
      map_smul' := fun c v ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_cscgMeanScoreFun C (c • v) μ₀).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_cscgMeanScoreFun C v μ₀).toLp (cscgMeanScoreFun C v μ₀)),
          (memLp_cscgMeanScoreFun C v μ₀).coeFn_toLp] with z hsm hcoe h1
        simp only [RingHom.id_apply]
        rw [hsm, hcoe, Pi.smul_apply, smul_eq_mul, h1, cscgMeanScoreFun_smul] }

/-- Definitional evaluation of `cscgMeanScoreOp C μ₀` as an `Lp` class. -/
lemma cscgMeanScoreOp_def (C : Matrix ι ι ℂ) (μ₀ v : ι → ℂ) :
    cscgMeanScoreOp C μ₀ v = (memLp_cscgMeanScoreFun C v μ₀).toLp (cscgMeanScoreFun C v μ₀) := by
  rfl

/-- Almost-everywhere pointwise formula for `cscgMeanScoreOp C μ₀ v`. -/
theorem cscgMeanScoreOp_ae_eq (C : Matrix ι ι ℂ) (μ₀ v : ι → ℂ) :
    (cscgMeanScoreOp C μ₀ v : (ι → ℂ) → ℝ) =ᵐ[properComplexGaussianMeasure μ₀ C]
      cscgMeanScoreFun C v μ₀ :=
  (memLp_cscgMeanScoreFun C v μ₀).coeFn_toLp

/-- Exact $L^2$ inner product of `cscgMeanScoreOp C μ₀` when `C` is positive definite:
`⟪cscgMeanScoreOp C μ₀ v, cscgMeanScoreOp C μ₀ w⟫_ℝ = 2 * (star v ⬝ᵥ C⁻¹ *ᵥ w).re`. -/
@[simp, grind =]
theorem inner_cscgMeanScoreOp {C : Matrix ι ι ℂ} (hC : C.PosDef) (μ₀ v w : ι → ℂ) :
    ⟪cscgMeanScoreOp C μ₀ v, cscgMeanScoreOp C μ₀ w⟫_ℝ = 2 * (star v ⬝ᵥ C⁻¹ *ᵥ w).re := by
  rw [L2.inner_def]
  have hae : (fun z ↦ ⟪(cscgMeanScoreOp C μ₀ v) z, (cscgMeanScoreOp C μ₀ w) z⟫_ℝ) =ᵐ[
      properComplexGaussianMeasure μ₀ C]
      fun z ↦ cscgMeanScoreFun C v μ₀ z * cscgMeanScoreFun C w μ₀ z := by
    filter_upwards [cscgMeanScoreOp_ae_eq C μ₀ v, cscgMeanScoreOp_ae_eq C μ₀ w] with z hv hw
    rw [hv, hw, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae, integral_mul_cscgMeanScoreFun hC]

private lemma volume_ac_properComplexGaussian (μ₀ : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosDef) :
    (volume : Measure (ι → ℂ)) ≪ properComplexGaussianMeasure μ₀ C := by
  rw [properComplexGaussianMeasure_eq_withDensity μ₀ hC, properComplexGaussianPDF_eq_ofReal]
  exact absolutelyContinuous_withDensity_ofReal
    (measurable_properComplexGaussianPDFReal μ₀ C).aemeasurable
    (ae_of_all _ fun z ↦ properComplexGaussianPDFReal_pos μ₀ z hC)

private lemma properComplexGaussianPDFReal_add_mean {C : Matrix ι ι ℂ} (hC : C.PosDef)
    (μ₀ δ z : ι → ℂ) :
    properComplexGaussianPDFReal (μ₀ + δ) C z =
      properComplexGaussianPDFReal μ₀ C z *
        Real.exp (2 * (star δ ⬝ᵥ C⁻¹ *ᵥ (z - μ₀)).re - (star δ ⬝ᵥ C⁻¹ *ᵥ δ).re) := by
  rw [properComplexGaussianPDFReal_of_posDef _ z hC, properComplexGaussianPDFReal_of_posDef _ z hC]
  set w : ι → ℂ := z - μ₀
  have hwδ : z - (μ₀ + δ) = w - δ := by dsimp [w]; abel
  have hcross : (star w ⬝ᵥ C⁻¹ *ᵥ δ).re = (star δ ⬝ᵥ C⁻¹ *ᵥ w).re := by
    have hconj : star (star w ⬝ᵥ C⁻¹ *ᵥ δ) = star δ ⬝ᵥ C⁻¹ *ᵥ w := by
      rw [star_dotProduct_inv_mulVec_eq hC w δ]
      simp [dotProduct, star_sum, mul_comm]
    simpa [Complex.star_def, Complex.conj_re] using congrArg Complex.re hconj
  have hquad : -(star (w - δ) ⬝ᵥ C⁻¹ *ᵥ (w - δ)).re =
      -(star w ⬝ᵥ C⁻¹ *ᵥ w).re + (2 * (star δ ⬝ᵥ C⁻¹ *ᵥ w).re - (star δ ⬝ᵥ C⁻¹ *ᵥ δ).re) := by
    simp only [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, Complex.sub_re, hcross]
    ring
  rw [hwδ, hquad, Real.exp_add]
  ring

private lemma abs_exp_sub_one_sub_le (z : ℝ) :
    |Real.exp z - 1 - z| ≤ z ^ 2 * Real.exp |z| := by
  have h := @Complex.norm_exp_sub_sum_le_norm_mul_exp (z : ℂ) 2
  have hsum : ∑ m ∈ Finset.range 2, (z : ℂ) ^ m / m.factorial = 1 + (z : ℂ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, ← sub_sub] at h
  have hlhs : ‖Complex.exp (z : ℂ) - 1 - (z : ℂ)‖ = |Real.exp z - 1 - z| := by
    have heq : Complex.exp (z : ℂ) - 1 - (z : ℂ) = ((Real.exp z - 1 - z : ℝ) : ℂ) := by
      push_cast; simp
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  rw [hlhs, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  exact h.trans (by
    have hnonneg : 0 ≤ z ^ 2 * Real.exp |z| := by positivity
    norm_num [Nat.factorial])

private lemma abs_re_dotProduct_inv_mulVec_le (C : Matrix ι ι ℂ) (u w : ι → ℂ) :
    |(star u ⬝ᵥ C⁻¹ *ᵥ w).re| ≤ (∑ i : ι, ∑ j : ι, ‖C⁻¹ i j‖) * ‖u‖ * ‖w‖ := by
  have hre : |(star u ⬝ᵥ C⁻¹ *ᵥ w).re| ≤ ‖star u ⬝ᵥ C⁻¹ *ᵥ w‖ := Complex.abs_re_le_norm _
  refine hre.trans ?_
  calc ‖star u ⬝ᵥ C⁻¹ *ᵥ w‖
      = ‖∑ i : ι, star (u i) * ∑ j : ι, C⁻¹ i j * w j‖ := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    _ ≤ ∑ i : ι, ‖star (u i) * ∑ j : ι, C⁻¹ i j * w j‖ := norm_sum_le _ _
    _ = ∑ i : ι, ‖u i‖ * ‖∑ j : ι, C⁻¹ i j * w j‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, norm_star]
    _ ≤ ∑ i : ι, ‖u‖ * ∑ j : ι, ‖C⁻¹ i j‖ * ‖w‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine mul_le_mul (norm_le_pi_norm u i) ?_ (norm_nonneg _) (norm_nonneg _)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w j) (norm_nonneg _)
    _ = (∑ i : ι, ∑ j : ι, ‖C⁻¹ i j‖) * ‖u‖ * ‖w‖ := by
        rw [← Finset.mul_sum]
        have hinner : (∑ i : ι, ∑ j : ι, ‖C⁻¹ i j‖ * ‖w‖) =
            (∑ i : ι, ∑ j : ι, ‖C⁻¹ i j‖) * ‖w‖ := by
          simp_rw [← Finset.sum_mul]
        rw [hinner]
        ring

private lemma integrable_dom_cscgMeanScore {C : Matrix ι ι ℂ} (hC : C.PosDef) (μ₀ : ι → ℂ)
    {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) :
    Integrable (fun z : ι → ℂ ↦
        properComplexGaussianPDFReal μ₀ C z *
          ((R * ‖z - μ₀‖ + B + 1) ^ 4 * Real.exp (2 * (R * ‖z - μ₀‖ + B + 1))))
      volume := by
  obtain ⟨c, hc_pos, hc_int⟩ :=
    IsGaussian.exists_integrable_exp_sq (properComplexGaussianMeasure μ₀ C)
  let A : ℝ := 3 * R
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let K : ℝ := 24 * Real.exp (A * ‖μ₀‖ + 3 * (B + 1) + A ^ 2 / (4 * c))
  have hg_int : Integrable
      (fun z : ι → ℂ ↦ (R * ‖z - μ₀‖ + B + 1) ^ 4 * Real.exp (2 * (R * ‖z - μ₀‖ + B + 1)))
      (properComplexGaussianMeasure μ₀ C) := by
    refine (hc_int.const_mul K).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    set r : ℝ := R * ‖z - μ₀‖ + B + 1
    have hr_nn : 0 ≤ r := by dsimp [r]; positivity
    have hr4 : r ^ 4 ≤ 24 * Real.exp r := by
      have hsum := Real.sum_le_exp_of_nonneg hr_nn 5
      have hterm : r ^ 4 / (Nat.factorial 4 : ℝ) ≤
          ∑ i ∈ Finset.range 5, r ^ i / ((i : ℕ).factorial : ℝ) :=
        Finset.single_le_sum (f := fun i : ℕ ↦ r ^ i / (i.factorial : ℝ))
          (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by decide : 4 < 5))
      have h24 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [h24] at hterm
      linarith [hterm.trans hsum]
    have hnorm_sub : ‖z - μ₀‖ ≤ ‖z‖ + ‖μ₀‖ := norm_sub_le z μ₀
    have hsq : A * ‖z‖ ≤ c * ‖z‖ ^ 2 + A ^ 2 / (4 * c) := by
      have h0 : 0 ≤ (2 * c * ‖z‖ - A) ^ 2 := sq_nonneg _
      have hdiv : 4 * c * (A * ‖z‖) ≤ 4 * c * (c * ‖z‖ ^ 2 + A ^ 2 / (4 * c)) := by
        have hcancel : 4 * c * (A ^ 2 / (4 * c)) = A ^ 2 := by field_simp [hc_pos.ne']
        nlinarith [h0, hcancel]
      exact le_of_mul_le_mul_left hdiv (by positivity)
    have hexp_le : 3 * r ≤ A * ‖μ₀‖ + 3 * (B + 1) + A ^ 2 / (4 * c) + c * ‖z‖ ^ 2 := by
      have hr_eq : 3 * r = A * ‖z - μ₀‖ + 3 * (B + 1) := by dsimp [r, A]; ring
      nlinarith [mul_le_mul_of_nonneg_left hnorm_sub hA, hsq]
    rw [Real.norm_of_nonneg (by positivity)]
    calc r ^ 4 * Real.exp (2 * r)
        ≤ (24 * Real.exp r) * Real.exp (2 * r) := by gcongr
      _ = 24 * Real.exp (3 * r) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ 24 * Real.exp (A * ‖μ₀‖ + 3 * (B + 1) + A ^ 2 / (4 * c) + c * ‖z‖ ^ 2) := by gcongr
      _ = K * Real.exp (c * ‖z‖ ^ 2) := by
          dsimp [K]
          rw [Real.exp_add, mul_assoc]
          ring
  rw [properComplexGaussianMeasure_eq_withDensity μ₀ hC,
    integrable_withDensity_iff (measurable_properComplexGaussianPDF μ₀ C)
      (ae_of_all _ fun z ↦ (properComplexGaussianPDF_ne_top μ₀ C z).lt_top)] at hg_int
  refine hg_int.congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [toReal_properComplexGaussianPDF, mul_comm]

private lemma dqmRemainderSq_properComplexGaussianMeasure {C : Matrix ι ι ℂ} (hC : C.PosDef)
    (μ₀ μ₁ dμ : ι → ℂ) {t : ℝ} (ht0 : t ≠ 0) :
    t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq
        (properComplexGaussianMeasure μ₀ C) (properComplexGaussianMeasure μ₁ C) t
        (cscgMeanScoreOp C μ₀ dμ) =
      ∫ z, properComplexGaussianPDFReal μ₀ C z *
        (t⁻¹ * (Real.exp ((t * cscgMeanScoreFun C (t⁻¹ • (μ₁ - μ₀)) μ₀ z -
            t ^ 2 * (star (t⁻¹ • (μ₁ - μ₀)) ⬝ᵥ C⁻¹ *ᵥ (t⁻¹ • (μ₁ - μ₀))).re) / 2) -
          1 - t * cscgMeanScoreFun C dμ μ₀ z / 2)) ^ 2 ∂volume := by
  let u : ι → ℂ := t⁻¹ • (μ₁ - μ₀)
  have hμ₁ : μ₁ = μ₀ + t • u := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ ht0, one_smul, add_sub_cancel]
  have hac0 : properComplexGaussianMeasure μ₀ C ≪ volume := by
    rw [properComplexGaussianMeasure_eq_withDensity μ₀ hC]
    exact withDensity_absolutelyContinuous _ _
  have hac1 : properComplexGaussianMeasure μ₁ C ≪ volume := by
    rw [properComplexGaussianMeasure_eq_withDensity μ₁ hC]
    exact withDensity_absolutelyContinuous _ _
  rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac hac0 hac1, ← integral_const_mul]
  refine integral_congr_ae ?_
  have huae : (cscgMeanScoreOp C μ₀ dμ : (ι → ℂ) → ℝ) =ᵐ[volume] cscgMeanScoreFun C dμ μ₀ :=
    (volume_ac_properComplexGaussian μ₀ hC).ae_le (cscgMeanScoreOp_ae_eq C μ₀ dμ)
  filter_upwards [rnDeriv_properComplexGaussianMeasure μ₀ hC,
    rnDeriv_properComplexGaussianMeasure μ₁ hC, huae] with z h0 h1 hu
  rw [h0, h1, toReal_properComplexGaussianPDF, toReal_properComplexGaussianPDF, hu]
  have hp0_nn : 0 ≤ properComplexGaussianPDFReal μ₀ C z :=
    properComplexGaussianPDFReal_nonneg μ₀ C z
  have hp_ratio : properComplexGaussianPDFReal μ₁ C z =
      properComplexGaussianPDFReal μ₀ C z *
        Real.exp (t * cscgMeanScoreFun C u μ₀ z - t ^ 2 * (star u ⬝ᵥ C⁻¹ *ᵥ u).re) := by
    rw [hμ₁, properComplexGaussianPDFReal_add_mean hC μ₀ (t • u) z]
    have h1eq : 2 * (star (t • u) ⬝ᵥ C⁻¹ *ᵥ (z - μ₀)).re = t * cscgMeanScoreFun C u μ₀ z := by
      have hstar : star (t • u) = (t : ℂ) • star u := by
        ext i; simp [Complex.real_smul, Complex.conj_ofReal]
      rw [hstar, smul_dotProduct, smul_eq_mul, Complex.re_ofReal_mul, cscgMeanScoreFun_apply]
      ring
    have h2eq : (star (t • u) ⬝ᵥ C⁻¹ *ᵥ (t • u)).re = t ^ 2 * (star u ⬝ᵥ C⁻¹ *ᵥ u).re := by
      have hstar : star (t • u) = (t : ℂ) • star u := by
        ext i; simp [Complex.real_smul, Complex.conj_ofReal]
      have hsm : (t • u : ι → ℂ) = (t : ℂ) • u := by ext i; simp [Complex.real_smul]
      rw [hstar, hsm, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]
    rw [h1eq, h2eq]
  have hsqrt_ratio : √(properComplexGaussianPDFReal μ₁ C z) =
      √(properComplexGaussianPDFReal μ₀ C z) *
        Real.exp ((t * cscgMeanScoreFun C u μ₀ z -
          t ^ 2 * (star u ⬝ᵥ C⁻¹ *ᵥ u).re) / 2) := by
    rw [hp_ratio, Real.sqrt_mul hp0_nn]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  have hfac :
      √(properComplexGaussianPDFReal μ₁ C z) - √(properComplexGaussianPDFReal μ₀ C z) -
          (t / 2) * cscgMeanScoreFun C dμ μ₀ z * √(properComplexGaussianPDFReal μ₀ C z) =
        √(properComplexGaussianPDFReal μ₀ C z) *
          (Real.exp ((t * cscgMeanScoreFun C u μ₀ z -
              t ^ 2 * (star u ⬝ᵥ C⁻¹ *ᵥ u).re) / 2) -
            1 - t * cscgMeanScoreFun C dμ μ₀ z / 2) := by
    rw [hsqrt_ratio]
    ring
  change t⁻¹ ^ 2 *
      (√(properComplexGaussianPDFReal μ₁ C z) - √(properComplexGaussianPDFReal μ₀ C z) -
        (t / 2) * cscgMeanScoreFun C dμ μ₀ z * √(properComplexGaussianPDFReal μ₀ C z)) ^ 2 =
    properComplexGaussianPDFReal μ₀ C z *
      (t⁻¹ * (Real.exp ((t * cscgMeanScoreFun C u μ₀ z -
          t ^ 2 * (star u ⬝ᵥ C⁻¹ *ᵥ u).re) / 2) -
        1 - t * cscgMeanScoreFun C dμ μ₀ z / 2)) ^ 2
  rw [hfac, mul_pow, Real.sq_sqrt hp0_nn]
  ring

private lemma sq_cscg_ratio_le {a A b B R t : ℝ} (ht0 : t ≠ 0) (ht1 : |t| ≤ 1)
    (ha : |a| ≤ R) (hA : |A| ≤ R) (hb : |b| ≤ B) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    (t⁻¹ * (Real.exp ((t * A - t ^ 2 * b) / 2) - 1 - t * a / 2)) ^ 2 ≤
      (R + B + 1) ^ 4 * Real.exp (2 * (R + B + 1)) := by
  set z : ℝ := (t * A - t ^ 2 * b) / 2
  have hid : t⁻¹ * (Real.exp z - 1 - t * a / 2) =
      t⁻¹ * (Real.exp z - 1 - z) + (A - a) / 2 - t * b / 2 := by
    dsimp [z]
    field_simp [ht0]
    ring
  have hz_eq : z = t * ((A - t * b) / 2) := by dsimp [z]; ring
  have hq : |(A - t * b) / 2| ≤ R + B := by
    have htb : |t * b| ≤ B := by
      rw [abs_mul]
      exact (mul_le_mul ht1 hb (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
    have hnum : |A - t * b| ≤ 2 * (R + B) := by
      calc |A - t * b| ≤ |A| + |t * b| := abs_sub _ _
        _ ≤ R + B := add_le_add hA htb
        _ ≤ 2 * (R + B) := by linarith
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    linarith
  have hz_abs : |z| ≤ R + B := by
    rw [hz_eq, abs_mul]
    exact (mul_le_mul ht1 hq (abs_nonneg _) zero_le_one).trans_eq (one_mul (R + B))
  have hterm1 : |t⁻¹ * (Real.exp z - 1 - z)| ≤ (R + B) ^ 2 * Real.exp (R + B) := by
    rw [abs_mul, abs_inv]
    calc |t|⁻¹ * |Real.exp z - 1 - z|
        ≤ |t|⁻¹ * (z ^ 2 * Real.exp |z|) := by gcongr; exact abs_exp_sub_one_sub_le z
      _ = |t| * ((A - t * b) / 2) ^ 2 * Real.exp |z| := by
          rw [hz_eq, mul_pow]
          field_simp [abs_ne_zero.mpr ht0]
          rw [sq_abs]
      _ ≤ 1 * (R + B) ^ 2 * Real.exp (R + B) := by
          have hsq : ((A - t * b) / 2) ^ 2 ≤ (R + B) ^ 2 := by
            rw [← sq_abs ((A - t * b) / 2)]
            exact pow_le_pow_left₀ (abs_nonneg _) hq 2
          gcongr
      _ = (R + B) ^ 2 * Real.exp (R + B) := by rw [one_mul]
  have hterm2 : |(A - a) / 2| ≤ R := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    linarith [abs_sub A a]
  have hterm3 : |t * b / 2| ≤ B := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    have htb : |t| * |b| ≤ B :=
      (mul_le_mul ht1 hb (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
    linarith
  have h1exp : 1 ≤ Real.exp (R + B + 1) := Real.one_le_exp (by positivity)
  have hsum_le : |t⁻¹ * (Real.exp z - 1 - t * a / 2)| ≤
      (R + B + 1) ^ 2 * Real.exp (R + B + 1) := by
    rw [hid]
    have htri : |t⁻¹ * (Real.exp z - 1 - z) + (A - a) / 2 - t * b / 2| ≤
        |t⁻¹ * (Real.exp z - 1 - z)| + |(A - a) / 2| + |t * b / 2| := by
      calc |t⁻¹ * (Real.exp z - 1 - z) + (A - a) / 2 - t * b / 2|
          ≤ |t⁻¹ * (Real.exp z - 1 - z) + (A - a) / 2| + |t * b / 2| := abs_sub _ _
        _ ≤ |t⁻¹ * (Real.exp z - 1 - z)| + |(A - a) / 2| + |t * b / 2| := by
            gcongr; exact abs_add_le _ _
    have hpoly : (R + B) ^ 2 + R + B ≤ (R + B + 1) ^ 2 := by
      have : 0 ≤ R + B := by positivity
      nlinarith
    calc |t⁻¹ * (Real.exp z - 1 - z) + (A - a) / 2 - t * b / 2|
        ≤ (R + B) ^ 2 * Real.exp (R + B) + R + B := by linarith
      _ ≤ (R + B) ^ 2 * Real.exp (R + B + 1) + (R + B) * Real.exp (R + B + 1) := by
          have hrb : R + B ≤ (R + B) * Real.exp (R + B + 1) :=
            le_mul_of_one_le_right (by positivity) h1exp
          nlinarith [Real.exp_le_exp.mpr (by linarith : R + B ≤ R + B + 1), sq_nonneg (R + B)]
      _ ≤ (R + B + 1) ^ 2 * Real.exp (R + B + 1) := by
          nlinarith [Real.exp_pos (R + B + 1)]
  rw [← sq_abs (t⁻¹ * (Real.exp z - 1 - t * a / 2))]
  calc |t⁻¹ * (Real.exp z - 1 - t * a / 2)| ^ 2
      ≤ ((R + B + 1) ^ 2 * Real.exp (R + B + 1)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hsum_le 2
    _ = (R + B + 1) ^ 4 * Real.exp (2 * (R + B + 1)) := by
        rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
        ring_nf

private lemma tendsto_cscg_ratio_sq {A b : ℝ → ℝ} {a₀ b₀ : ℝ}
    (hA_lim : Tendsto A (𝓝[≠] 0) (𝓝 a₀)) (hb_lim : Tendsto b (𝓝[≠] 0) (𝓝 b₀)) :
    Tendsto (fun t : ℝ ↦ (t⁻¹ * (Real.exp ((t * A t - t ^ 2 * b t) / 2) - 1 - t * a₀ / 2)) ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let q : ℝ → ℝ := fun t ↦ (A t - t * b t) / 2
  have hq_lim : Tendsto q (𝓝[≠] 0) (𝓝 (a₀ / 2)) := by
    dsimp [q]
    simpa using ((hA_lim.sub (hid.mul hb_lim)).div_const 2)
  have hzt_lim : Tendsto (fun t : ℝ ↦ (t * A t - t ^ 2 * b t) / 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (((hid.mul hA_lim).sub ((hid.pow 2).mul hb_lim)).div_const 2)
  have hterm1 : Tendsto (fun t : ℝ ↦
      t⁻¹ * (Real.exp ((t * A t - t ^ 2 * b t) / 2) - 1 - (t * A t - t ^ 2 * b t) / 2))
      (𝓝[≠] 0) (𝓝 0) := by
    have hdom_lim : Tendsto (fun t : ℝ ↦
        |t| * q t ^ 2 * Real.exp |(t * A t - t ^ 2 * b t) / 2|) (𝓝[≠] 0) (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp |(t * A t - t ^ 2 * b t) / 2|)
          (𝓝[≠] 0) (𝓝 1) := by
        have hzt_abs : Tendsto (fun t : ℝ ↦ |(t * A t - t ^ 2 * b t) / 2|) (𝓝[≠] 0) (𝓝 0) := by
          simpa using hzt_lim.abs
        simpa only [Function.comp_def, Real.exp_zero] using
          (Real.continuous_exp.tendsto 0).comp hzt_abs
      simpa using ((hid.abs.mul (hq_lim.pow 2)).mul hexp)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hdom_lim (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    set w : ℝ := (t * A t - t ^ 2 * b t) / 2
    have hwq : w = t * q t := by dsimp [w, q]; ring
    rw [Real.norm_eq_abs, abs_mul, abs_inv]
    calc |t|⁻¹ * |Real.exp w - 1 - w|
        ≤ |t|⁻¹ * (w ^ 2 * Real.exp |w|) := by gcongr; exact abs_exp_sub_one_sub_le w
      _ = |t| * q t ^ 2 * Real.exp |w| := by
          rw [hwq, mul_pow]
          field_simp [abs_ne_zero.mpr ht0]
          rw [sq_abs]
  have hterm2 : Tendsto (fun t : ℝ ↦ (A t - a₀) / 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((hA_lim.sub (tendsto_const_nhds (x := a₀))).div_const 2)
  have hterm3 : Tendsto (fun t : ℝ ↦ t * b t / 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((hid.mul hb_lim).div_const 2)
  have hsub : Tendsto (fun t : ℝ ↦
      t⁻¹ * (Real.exp ((t * A t - t ^ 2 * b t) / 2) - 1 - (t * A t - t ^ 2 * b t) / 2) +
        (A t - a₀) / 2 - t * b t / 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hterm1.add hterm2).sub hterm3
  have hdiff : Tendsto (fun t : ℝ ↦
      t⁻¹ * (Real.exp ((t * A t - t ^ 2 * b t) / 2) - 1 - t * a₀ / 2)) (𝓝[≠] 0) (𝓝 0) := by
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    field_simp [ht0]
    ring
  simpa using hdiff.pow 2

/-- Directional quadratic-mean differentiability of `η ↦ properComplexGaussianMeasure (μ_fn η) C`
along `v` whenever `t ↦ μ_fn (θ + t • v)` is differentiable at `0` with derivative `dμ`. -/
theorem hasDirectionalScoreAt_properComplexGaussianMeasure_of_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Matrix ι ι ℂ} (hC : C.PosDef)
    {μ_fn : E → (ι → ℂ)} {θ v : E} {dμ : ι → ℂ}
    (hderiv : HasDerivAt (fun t : ℝ ↦ μ_fn (θ + t • v)) dμ 0) :
    HasDirectionalScoreAt (fun η ↦ properComplexGaussianMeasure (μ_fn η) C) θ v
      (cscgMeanScoreOp C (μ_fn θ) dμ) := by
  rw [hasDirectionalScoreAt_iff]
  refine ⟨inferInstance, Eventually.of_forall fun _ ↦ inferInstance, ?_⟩
  let μ₀ : ι → ℂ := μ_fn θ
  let u : ℝ → ι → ℂ := fun t ↦ t⁻¹ • (μ_fn (θ + t • v) - μ₀)
  let b : ℝ → ℝ := fun t ↦ (star (u t) ⬝ᵥ C⁻¹ *ᵥ u t).re
  let F : ℝ → (ι → ℂ) → ℝ := fun t z ↦
    properComplexGaussianPDFReal μ₀ C z *
      (t⁻¹ * (Real.exp ((t * cscgMeanScoreFun C (u t) μ₀ z - t ^ 2 * b t) / 2) -
        1 - t * cscgMeanScoreFun C dμ μ₀ z / 2)) ^ 2
  have hu_lim : Tendsto u (𝓝[≠] 0) (𝓝 dμ) := by
    have hs := hderiv.tendsto_slope_zero
    simpa [u, μ₀, slope_def_module, zero_smul, add_zero] using hs
  let Cmax : ℝ := ∑ i : ι, ∑ j : ι, ‖C⁻¹ i j‖
  have hCmax : 0 ≤ Cmax := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let M : ℝ := ‖dμ‖ + 1
  have hM : 0 < M := by positivity
  let R₁ : ℝ := 2 * Cmax * M
  let B₁ : ℝ := Cmax * M ^ 2
  have hR₁ : 0 ≤ R₁ := by dsimp [R₁]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hlim_int : Tendsto (fun t : ℝ ↦ ∫ z, F t z ∂volume) (𝓝[≠] 0) (𝓝 0) := by
    have hzero : ∫ z : ι → ℂ, (0 : ℝ) ∂volume = 0 := integral_zero _ _
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ z : ι → ℂ, (0 : ℝ) ∂volume) from congrArg 𝓝 hzero.symm]
    refine tendsto_integral_filter_of_dominated_convergence
      (F := F) (f := fun _ ↦ (0 : ℝ)) (l := 𝓝[≠] (0 : ℝ))
      (fun z ↦ properComplexGaussianPDFReal μ₀ C z *
        ((R₁ * ‖z - μ₀‖ + B₁ + 1) ^ 4 * Real.exp (2 * (R₁ * ‖z - μ₀‖ + B₁ + 1))))
      (Eventually.of_forall fun t ↦ ?_) ?_
      (integrable_dom_cscgMeanScore hC μ₀ hR₁ hB₁)
      (ae_of_all _ fun z ↦ ?_)
    · have hmeas : Measurable (F t) := by
        have hpdf : Measurable (properComplexGaussianPDFReal μ₀ C) :=
          measurable_properComplexGaussianPDFReal μ₀ C
        have hAu : Continuous (cscgMeanScoreFun C (u t) μ₀) :=
          continuous_cscgMeanScoreFun C (u t) μ₀
        have had : Continuous (cscgMeanScoreFun C dμ μ₀) :=
          continuous_cscgMeanScoreFun C dμ μ₀
        dsimp [F]
        exact hpdf.mul (((Real.continuous_exp.comp
          (((continuous_const.mul hAu).sub continuous_const).div_const 2)).sub
          continuous_const).sub ((continuous_const.mul had).div_const 2) |>.const_mul t⁻¹
            |>.pow 2).measurable
      exact hmeas.aestronglyMeasurable
    · have hu_bound : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖u t‖ ≤ M := by
        have hball : ∀ᶠ t : ℝ in 𝓝[≠] 0, u t ∈ Metric.ball dμ 1 :=
          hu_lim (Metric.ball_mem_nhds dμ zero_lt_one)
        filter_upwards [hball] with t ht
        have hdist : ‖u t - dμ‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using ht
        calc ‖u t‖ = ‖(u t - dμ) + dμ‖ := by simp
          _ ≤ ‖u t - dμ‖ + ‖dμ‖ := norm_add_le _ _
          _ ≤ M := by linarith
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
        self_mem_nhdsWithin, hu_bound] with t ht_ball ht_ne hut
      have ht1 : |t| ≤ 1 := by
        have hlt : |t| < 1 := by simpa [Real.dist_eq] using ht_ball
        exact hlt.le
      refine ae_of_all _ fun z ↦ ?_
      have hp_nn : 0 ≤ properComplexGaussianPDFReal μ₀ C z :=
        properComplexGaussianPDFReal_nonneg μ₀ C z
      rw [Real.norm_of_nonneg (mul_nonneg hp_nn (sq_nonneg _))]
      have ha_le : |cscgMeanScoreFun C dμ μ₀ z| ≤ R₁ * ‖z - μ₀‖ := by
        rw [cscgMeanScoreFun_apply, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
        have h1 := abs_re_dotProduct_inv_mulVec_le C dμ (z - μ₀)
        have hdm : ‖dμ‖ ≤ M := by dsimp [M]; linarith
        calc 2 * |(star dμ ⬝ᵥ C⁻¹ *ᵥ (z - μ₀)).re|
            ≤ 2 * (Cmax * ‖dμ‖ * ‖z - μ₀‖) := by gcongr
          _ ≤ 2 * (Cmax * M * ‖z - μ₀‖) := by gcongr
          _ = R₁ * ‖z - μ₀‖ := by dsimp [R₁]; ring
      have hA_le : |cscgMeanScoreFun C (u t) μ₀ z| ≤ R₁ * ‖z - μ₀‖ := by
        rw [cscgMeanScoreFun_apply, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
        have h1 := abs_re_dotProduct_inv_mulVec_le C (u t) (z - μ₀)
        calc 2 * |(star (u t) ⬝ᵥ C⁻¹ *ᵥ (z - μ₀)).re|
            ≤ 2 * (Cmax * ‖u t‖ * ‖z - μ₀‖) := by gcongr
          _ ≤ 2 * (Cmax * M * ‖z - μ₀‖) := by gcongr
          _ = R₁ * ‖z - μ₀‖ := by dsimp [R₁]; ring
      have hb_le : |b t| ≤ B₁ := by
        dsimp [b]
        have h1 := abs_re_dotProduct_inv_mulVec_le C (u t) (u t)
        calc |(star (u t) ⬝ᵥ C⁻¹ *ᵥ u t).re|
            ≤ Cmax * ‖u t‖ * ‖u t‖ := h1
          _ ≤ Cmax * M * M := by gcongr
          _ = B₁ := by dsimp [B₁]; ring
      have hsq := sq_cscg_ratio_le ht_ne ht1 ha_le hA_le hb_le
        (by positivity : 0 ≤ R₁ * ‖z - μ₀‖) hB₁
      exact mul_le_mul_of_nonneg_left hsq hp_nn
    · have hA_lim : Tendsto (fun t : ℝ ↦ cscgMeanScoreFun C (u t) μ₀ z)
          (𝓝[≠] 0) (𝓝 (cscgMeanScoreFun C dμ μ₀ z)) := by
        have hlin : Continuous (fun w : ι → ℂ ↦ cscgMeanScoreFun C w μ₀ z) := by
          simp only [cscgMeanScoreFun_apply]
          fun_prop
        exact (hlin.tendsto dμ).comp hu_lim
      have hb_lim : Tendsto b (𝓝[≠] 0) (𝓝 (star dμ ⬝ᵥ C⁻¹ *ᵥ dμ).re) := by
        have hcont : Continuous (fun w : ι → ℂ ↦ (star w ⬝ᵥ C⁻¹ *ᵥ w).re) := by fun_prop
        exact (hcont.tendsto dμ).comp hu_lim
      simpa [F] using (tendsto_cscg_ratio_sq hA_lim hb_lim).const_mul
        (properComplexGaussianPDFReal μ₀ C z)
  refine hlim_int.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (dqmRemainderSq_properComplexGaussianMeasure hC μ₀ (μ_fn (θ + t • v)) dμ ht).symm

/-- Directional quadratic-mean score for a Fréchet-differentiable CSCG mean family
`η ↦ properComplexGaussianMeasure (μ_fn η) C` at `θ` along `v`. -/
theorem hasDirectionalScoreAt_properComplexGaussianMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Matrix ι ι ℂ} (hC : C.PosDef)
    {μ_fn : E → (ι → ℂ)} {Dμ : E →L[ℝ] (ι → ℂ)} {θ : E}
    (hderiv : HasFDerivAt μ_fn Dμ θ) (v : E) :
    HasDirectionalScoreAt (fun η ↦ properComplexGaussianMeasure (μ_fn η) C) θ v
      (cscgMeanScoreOp C (μ_fn θ) (Dμ v)) := by
  have hline : HasDerivAt (fun t : ℝ ↦ θ + t • v) v 0 := by
    have hsm : HasDerivAt (fun t : ℝ ↦ t • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const v
    rw [one_smul] at hsm
    have hadd := (hasDerivAt_const (0 : ℝ) θ).add hsm
    rw [zero_add] at hadd
    exact hadd
  have hderiv0 : HasFDerivAt μ_fn Dμ (θ + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hderiv
  exact hasDirectionalScoreAt_properComplexGaussianMeasure_of_hasDerivAt hC
    (hderiv0.comp_hasDerivAt (0 : ℝ) hline)

/-- Continuous linear score operator for any Fréchet-differentiable CSCG mean family
`η ↦ properComplexGaussianMeasure (μ_fn η) C` at `θ` with constant covariance `C ≻ 0`. -/
theorem hasLinearScoreOpAt_properComplexGaussianMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Matrix ι ι ℂ} (hC : C.PosDef)
    {μ_fn : E → (ι → ℂ)} {Dμ : E →L[ℝ] (ι → ℂ)} {θ : E}
    (hderiv : HasFDerivAt μ_fn Dμ θ) :
    HasLinearScoreOpAt (fun η ↦ properComplexGaussianMeasure (μ_fn η) C) θ
      ((cscgMeanScoreOp C (μ_fn θ)).comp Dμ) :=
  hasLinearScoreOpAt_iff.mpr fun v ↦ hasDirectionalScoreAt_properComplexGaussianMeasure hC hderiv v

/-- Coordinate Fisher information matrix entry `2 * Re((∂_i μ)ᴴ C⁻¹ (∂_j μ))` for a
differentiable CSCG mean family `η ↦ 𝒞𝒩(μ_fn η, C)` with Fréchet derivative `Dμ`. -/
theorem cscgFisherMatrix_apply {P : Type*} [DecidableEq P]
    {C : Matrix ι ι ℂ} (hC : C.PosDef) (μ₀ : ι → ℂ) (Dμ : (P → ℝ) →L[ℝ] (ι → ℂ)) (i j : P) :
    fisherMatrix ((cscgMeanScoreOp C μ₀).comp Dμ) i j =
      2 * (star (Dμ (Pi.single i 1)) ⬝ᵥ C⁻¹ *ᵥ Dμ (Pi.single j 1)).re := by
  rw [fisherMatrix_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    inner_cscgMeanScoreOp hC]

/-- Partial-derivative form of the CSCG mean Fisher information matrix, expressing `fisherMatrix`
via the coordinate partial derivatives `deriv (fun t ↦ μ_fn (Function.update θ i t)) (θ i)`. -/
theorem cscgFisherMatrix_apply_eq_deriv {P : Type*} [Finite P] [DecidableEq P]
    {C : Matrix ι ι ℂ} (hC : C.PosDef) {μ_fn : (P → ℝ) → (ι → ℂ)}
    {Dμ : (P → ℝ) →L[ℝ] (ι → ℂ)} {θ : P → ℝ} (hderiv : HasFDerivAt μ_fn Dμ θ) (i j : P) :
    fisherMatrix ((cscgMeanScoreOp C (μ_fn θ)).comp Dμ) i j =
      2 * (star (deriv (fun t : ℝ ↦ μ_fn (Function.update θ i t)) (θ i)) ⬝ᵥ
        C⁻¹ *ᵥ deriv (fun t : ℝ ↦ μ_fn (Function.update θ j t)) (θ j)).re := by
  have := Fintype.ofFinite P
  have hpar : ∀ k : P, deriv (fun t : ℝ ↦ μ_fn (Function.update θ k t)) (θ k) =
      Dμ (Pi.single k 1) := by
    intro k
    have hθ : HasFDerivAt μ_fn Dμ (Function.update θ k (θ k)) := by
      rwa [Function.update_eq_self]
    exact (hθ.comp_hasDerivAt (θ k) (hasDerivAt_update θ k (θ k))).deriv
  rw [cscgFisherMatrix_apply hC, hpar i, hpar j]

/-- Positive semidefiniteness of the CSCG mean Fisher information matrix. -/
theorem posSemidef_cscgFisherMatrix {P : Type*} [DecidableEq P]
    (C : Matrix ι ι ℂ) (μ₀ : ι → ℂ) (Dμ : (P → ℝ) →L[ℝ] (ι → ℂ)) :
    (fisherMatrix ((cscgMeanScoreOp C μ₀).comp Dμ)).PosSemidef :=
  posSemidef_fisherMatrix _

end CSCGScore

/-! ### Section 2: Derivation of Scenario II Block Fisher Information Matrix -/

section ScenarioIIFIM

section ParameterExtraction

variable {M : Type*}

/-- Target angle vector `θ : M → ℝ` extracted from the `3M`-dimensional Scenario II parameter
vector `ξ = [θᵀ, Re(β)ᵀ, Im(β)ᵀ]ᵀ`. -/
def scenarioIITheta (ξ : M ⊕ M ⊕ M → ℝ) (m : M) : ℝ := ξ (Sum.inl m)

/-- Definitional expansion of `scenarioIITheta`. -/
lemma scenarioIITheta_def (ξ : M ⊕ M ⊕ M → ℝ) :
    scenarioIITheta ξ = fun m ↦ ξ (Sum.inl m) := by rfl

@[simp, grind =]
theorem scenarioIITheta_apply (ξ : M ⊕ M ⊕ M → ℝ) (m : M) :
    scenarioIITheta ξ m = ξ (Sum.inl m) := by rfl

/-- Complex target reflection coefficient vector `β : M → ℂ` extracted from the real and
imaginary parts in `ξ : M ⊕ M ⊕ M → ℝ`. -/
def scenarioIIBeta (ξ : M ⊕ M ⊕ M → ℝ) (m : M) : ℂ :=
  (ξ (Sum.inr (Sum.inl m)) : ℂ) + (ξ (Sum.inr (Sum.inr m)) : ℂ) * Complex.I

/-- Definitional expansion of `scenarioIIBeta`. -/
lemma scenarioIIBeta_def (ξ : M ⊕ M ⊕ M → ℝ) :
    scenarioIIBeta ξ =
      fun m ↦ (ξ (Sum.inr (Sum.inl m)) : ℂ) + (ξ (Sum.inr (Sum.inr m)) : ℂ) * Complex.I := by
  rfl

@[simp, grind =]
theorem scenarioIIBeta_apply (ξ : M ⊕ M ⊕ M → ℝ) (m : M) :
    scenarioIIBeta ξ m =
      (ξ (Sum.inr (Sum.inl m)) : ℂ) + (ξ (Sum.inr (Sum.inr m)) : ℂ) * Complex.I := by
  rfl

/-- Steering matrix `[a(θ₁), …, a(θ_M)]` formed from a steering vector function `a : ℝ → K → ℂ`
evaluated at target angles `θ : M → ℝ`. -/
def steeringMat {K : Type*} (a : ℝ → K → ℂ) (θ : M → ℝ) : Matrix K M ℂ :=
  Matrix.of fun k m ↦ a (θ m) k

/-- Definitional expansion of `steeringMat`. -/
lemma steeringMat_def {K : Type*} (a : ℝ → K → ℂ) (θ : M → ℝ) :
    steeringMat a θ = Matrix.of fun k m ↦ a (θ m) k := by rfl

@[simp, grind =]
theorem steeringMat_apply {K : Type*} (a : ℝ → K → ℂ) (θ : M → ℝ) (k : K) (m : M) :
    steeringMat a θ k m = a (θ m) k := by rfl

private lemma hasFDerivAt_scenarioIIBeta [Finite M] (ξ : M ⊕ M ⊕ M → ℝ) (m : M) :
    HasFDerivAt (fun η : M ⊕ M ⊕ M → ℝ ↦ scenarioIIBeta η m)
      ((Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M ⊕ M ⊕ M ↦ ℝ) (Sum.inr (Sum.inl m)))) +
        (ContinuousLinearMap.smulRight
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M ⊕ M ⊕ M ↦ ℝ) (Sum.inr (Sum.inr m)))
          Complex.I)) ξ := by
  have := Fintype.ofFinite M
  let L : (M ⊕ M ⊕ M → ℝ) →L[ℝ] ℂ :=
    (Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M ⊕ M ⊕ M ↦ ℝ) (Sum.inr (Sum.inl m)))) +
    (ContinuousLinearMap.smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M ⊕ M ⊕ M ↦ ℝ) (Sum.inr (Sum.inr m)))
      Complex.I)
  have hfun : (fun η : M ⊕ M ⊕ M → ℝ ↦ scenarioIIBeta η m) = ⇑L := by
    ext η
    simp [L, scenarioIIBeta_apply, Complex.real_smul]
  rw [hfun]
  exact L.hasFDerivAt

end ParameterExtraction

section MeanAndDerivative

variable {Nt Nr M LL : Type*} [Fintype Nt] [Fintype M] [DecidableEq M]

/-- Vectorized echo mean `vec(A_r(θ)^c diag(β) A_t(θ)^H X)` of the Scenario II received signal
`ỹ ~ 𝒞𝒩(vec(A_r^c B A_t^H X), σ_r² I)`. -/
def scenarioIIMean (ar : ℝ → Nr → ℂ) (at_ : ℝ → Nt → ℂ) (X : Matrix Nt LL ℂ)
    (ξ : M ⊕ M ⊕ M → ℝ) : LL × Nr → ℂ :=
  Matrix.vec
    (targetResponseMat (steeringMat ar (scenarioIITheta ξ)) (scenarioIIBeta ξ)
        (steeringMat at_ (scenarioIITheta ξ)) * X)

/-- Definitional expansion of `scenarioIIMean`. -/
lemma scenarioIIMean_def (ar : ℝ → Nr → ℂ) (at_ : ℝ → Nt → ℂ) (X : Matrix Nt LL ℂ)
    (ξ : M ⊕ M ⊕ M → ℝ) :
    scenarioIIMean ar at_ X ξ =
      Matrix.vec
        (targetResponseMat (steeringMat ar (scenarioIITheta ξ)) (scenarioIIBeta ξ)
            (steeringMat at_ (scenarioIITheta ξ)) * X) := by rfl

private def rankOneEchoBlock (P : Matrix Nr M ℂ) (Q : Matrix Nt M ℂ) (X : Matrix Nt LL ℂ)
    (m : M) : Matrix Nr LL ℂ :=
  matConj P * Matrix.diagonal (Pi.single m (1 : ℂ)) * Qᴴ * X

private lemma rankOneEchoBlock_apply (P : Matrix Nr M ℂ) (Q : Matrix Nt M ℂ) (X : Matrix Nt LL ℂ)
    (m : M) (r : Nr) (l : LL) :
    rankOneEchoBlock P Q X m r l = star (P r m) * ∑ t : Nt, star (Q t m) * X t l := by
  simp only [rankOneEchoBlock, matConj_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Pi.single_apply, conjTranspose_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single m]
  · rw [Finset.sum_comm]
    rw [Finset.sum_eq_single m]
    · simp [Finset.mul_sum, mul_assoc]
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  · intro k _ hk; simp [hk]
  · intro hm; exact absurd (Finset.mem_univ m) hm

/-- Partial-derivative matrix `∂(A_r^c B A_t^H X) / ∂ξ_k` for each coordinate `k : M ⊕ M ⊕ M`. -/
def scenarioIIDerivMat (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (X : Matrix Nt LL ℂ) : M ⊕ M ⊕ M → Matrix Nr LL ℂ
  | Sum.inl m =>
      (β m) • (matConj dAr * Matrix.diagonal (Pi.single m (1 : ℂ)) * Atᴴ * X +
        matConj Ar * Matrix.diagonal (Pi.single m (1 : ℂ)) * dAtᴴ * X)
  | Sum.inr (Sum.inl m) => matConj Ar * Matrix.diagonal (Pi.single m (1 : ℂ)) * Atᴴ * X
  | Sum.inr (Sum.inr m) =>
      Complex.I • (matConj Ar * Matrix.diagonal (Pi.single m (1 : ℂ)) * Atᴴ * X)

@[simp]
theorem scenarioIIDerivMat_inl (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (X : Matrix Nt LL ℂ) (m : M) :
    scenarioIIDerivMat Ar dAr At dAt β X (Sum.inl m) =
      (β m) • (matConj dAr * Matrix.diagonal (Pi.single m (1 : ℂ)) * Atᴴ * X +
        matConj Ar * Matrix.diagonal (Pi.single m (1 : ℂ)) * dAtᴴ * X) := by rfl

@[simp]
theorem scenarioIIDerivMat_inr_inl (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (X : Matrix Nt LL ℂ) (m : M) :
    scenarioIIDerivMat Ar dAr At dAt β X (Sum.inr (Sum.inl m)) =
      matConj Ar * Matrix.diagonal (Pi.single m (1 : ℂ)) * Atᴴ * X := by rfl

@[simp]
theorem scenarioIIDerivMat_inr_inr (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (X : Matrix Nt LL ℂ) (m : M) :
    scenarioIIDerivMat Ar dAr At dAt β X (Sum.inr (Sum.inr m)) =
      Complex.I • (matConj Ar * Matrix.diagonal (Pi.single m (1 : ℂ)) * Atᴴ * X) := by rfl

/-- Real Fréchet derivative linear map `(M ⊕ M ⊕ M → ℝ) →L[ℝ] (LL × Nr → ℂ)` of `scenarioIIMean`.
-/
def scenarioIIDerivCLM (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (X : Matrix Nt LL ℂ) : (M ⊕ M ⊕ M → ℝ) →L[ℝ] (LL × Nr → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ∑ k : M ⊕ M ⊕ M, v k • Matrix.vec (scenarioIIDerivMat Ar dAr At dAt β X k)
      map_add' := fun v w ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }

@[simp, grind =]
theorem scenarioIIDerivCLM_single (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (X : Matrix Nt LL ℂ) (k : M ⊕ M ⊕ M) :
    scenarioIIDerivCLM Ar dAr At dAt β X (Pi.single k 1) =
      Matrix.vec (scenarioIIDerivMat Ar dAr At dAt β X k) := by
  change (∑ j : M ⊕ M ⊕ M, ((Pi.single k (1 : ℝ) : M ⊕ M ⊕ M → ℝ) j) •
    Matrix.vec (scenarioIIDerivMat Ar dAr At dAt β X j)) = _
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Exact Fréchet differentiability of `scenarioIIMean` with respect to `ξ = (θ, Re(β), Im(β))`.
Requires finite receiver/snapshot index sets `[Finite Nr] [Finite LL]` so `LL × Nr → ℂ` carries
its finite-product norm topology. -/
theorem hasFDerivAt_scenarioIIMean [Finite Nr] [Finite LL]
    (ar : ℝ → Nr → ℂ) (at_ : ℝ → Nt → ℂ) (X : Matrix Nt LL ℂ)
    {ξ : M ⊕ M ⊕ M → ℝ} {dar : M → Nr → ℂ} {dat : M → Nt → ℂ}
    (har : ∀ m : M, HasDerivAt ar (dar m) (scenarioIITheta ξ m))
    (hat : ∀ m : M, HasDerivAt at_ (dat m) (scenarioIITheta ξ m)) :
    HasFDerivAt (scenarioIIMean ar at_ X)
      (scenarioIIDerivCLM (steeringMat ar (scenarioIITheta ξ)) (Matrix.of fun r m ↦ dar m r)
        (steeringMat at_ (scenarioIITheta ξ)) (Matrix.of fun t m ↦ dat m t)
        (scenarioIIBeta ξ) X) ξ := by
  have := Fintype.ofFinite Nr; have := Fintype.ofFinite LL
  let Ar := steeringMat ar (scenarioIITheta ξ); let dAr := Matrix.of fun r m ↦ dar m r
  let At := steeringMat at_ (scenarioIITheta ξ); let dAt := Matrix.of fun t m ↦ dat m t
  let β := scenarioIIBeta ξ
  let starCLM : ℂ →L[ℝ] ℂ := Complex.conjLIE.toContinuousLinearMap
  let termCLM (l : LL) (r : Nr) (m : M) : (M ⊕ M ⊕ M → ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M ⊕ M ⊕ M ↦ ℝ) (Sum.inl m)).smulRight
      (β m * (star (dAr r m) * ∑ t : Nt, star (At t m) * X t l +
        star (Ar r m) * ∑ t : Nt, star (dAt t m) * X t l)) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M ⊕ M ⊕ M ↦ ℝ)
      (Sum.inr (Sum.inl m))).smulRight
      (star (Ar r m) * ∑ t : Nt, star (At t m) * X t l) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M ⊕ M ⊕ M ↦ ℝ)
      (Sum.inr (Sum.inr m))).smulRight
      (Complex.I * (star (Ar r m) * ∑ t : Nt, star (At t m) * X t l))
  let D_lr : LL × Nr → (M ⊕ M ⊕ M → ℝ) →L[ℝ] ℂ := fun lr ↦ ∑ m : M, termCLM lr.1 lr.2 m
  have hcomp : ∀ lr : LL × Nr, HasFDerivAt (fun η ↦ scenarioIIMean ar at_ X η lr) (D_lr lr) ξ := by
    intro ⟨l, r⟩
    have hmean_eq : (fun η : M ⊕ M ⊕ M → ℝ ↦ scenarioIIMean ar at_ X η (l, r)) =
        fun η ↦ ∑ m : M, scenarioIIBeta η m * star (ar (η (Sum.inl m)) r) *
          ∑ t : Nt, star (at_ (η (Sum.inl m)) t) * X t l := by
      ext η
      have hdiag : targetResponseMat (steeringMat ar (scenarioIITheta η)) (scenarioIIBeta η)
          (steeringMat at_ (scenarioIITheta η)) * X =
          ∑ m : M, scenarioIIBeta η m •
            rankOneEchoBlock (steeringMat ar (scenarioIITheta η))
              (steeringMat at_ (scenarioIITheta η)) X m := by
        have hB : Matrix.diagonal (scenarioIIBeta η) =
            ∑ m : M, scenarioIIBeta η m • Matrix.diagonal (Pi.single m (1 : ℂ)) := by
          ext i j
          simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, Pi.single_apply,
            smul_eq_mul]
          by_cases hij : i = j
          · subst hij
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · simp [hij]
        rw [targetResponseMat_def, hB, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun m _ ↦ by
          simp only [rankOneEchoBlock, Matrix.mul_smul, Matrix.smul_mul]
      simp only [scenarioIIMean_def, Matrix.vec, hdiag, Matrix.sum_apply, Matrix.smul_apply,
        rankOneEchoBlock_apply, steeringMat_apply, scenarioIITheta_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hmean_eq]
    refine HasFDerivAt.fun_sum fun m _ ↦ ?_
    let p_inlm : (M ⊕ M ⊕ M → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M ⊕ M ⊕ M ↦ ℝ) (Sum.inl m)
    have har_eta : HasFDerivAt (fun η : M ⊕ M ⊕ M → ℝ ↦ ar (η (Sum.inl m)) r)
        (p_inlm.smulRight (dar m r)) ξ := by
      let proj_r : (Nr → ℂ) →L[ℝ] ℂ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Nr ↦ ℂ) r
      have h1 : HasFDerivAt ar ((ContinuousLinearMap.id ℝ ℝ).smulRight (dar m)) (p_inlm ξ) :=
        (har m).hasFDerivAt
      have h2 : HasFDerivAt (fun η : M ⊕ M ⊕ M → ℝ ↦ ar (η (Sum.inl m)))
          (((ContinuousLinearMap.id ℝ ℝ).smulRight (dar m)).comp p_inlm) ξ :=
        h1.comp ξ p_inlm.hasFDerivAt
      refine (proj_r.hasFDerivAt.comp ξ h2).congr_fderiv ?_
      ext v; rfl
    have hconj_ar : HasFDerivAt (fun η : M ⊕ M ⊕ M → ℝ ↦ star (ar (η (Sum.inl m)) r))
        (starCLM.comp (p_inlm.smulRight (dar m r))) ξ :=
      starCLM.hasFDerivAt.comp ξ har_eta
    have hsum_at : HasFDerivAt
        (fun η : M ⊕ M ⊕ M → ℝ ↦ ∑ t : Nt, star (at_ (η (Sum.inl m)) t) * X t l)
        (∑ t : Nt, X t l • (starCLM.comp (p_inlm.smulRight (dat m t)))) ξ := by
      refine HasFDerivAt.fun_sum fun t _ ↦ ?_
      let proj_t : (Nt → ℂ) →L[ℝ] ℂ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Nt ↦ ℂ) t
      have h1 : HasFDerivAt at_ ((ContinuousLinearMap.id ℝ ℝ).smulRight (dat m)) (p_inlm ξ) :=
        (hat m).hasFDerivAt
      have h2 : HasFDerivAt (fun η : M ⊕ M ⊕ M → ℝ ↦ at_ (η (Sum.inl m)))
          (((ContinuousLinearMap.id ℝ ℝ).smulRight (dat m)).comp p_inlm) ξ :=
        h1.comp ξ p_inlm.hasFDerivAt
      have hat_eta : HasFDerivAt (fun η : M ⊕ M ⊕ M → ℝ ↦ at_ (η (Sum.inl m)) t)
          (p_inlm.smulRight (dat m t)) ξ :=
        (proj_t.hasFDerivAt.comp ξ h2).congr_fderiv (by ext v; rfl)
      exact (starCLM.hasFDerivAt.comp ξ hat_eta).mul_const (X t l)
    refine (((hasFDerivAt_scenarioIIBeta ξ m).mul hconj_ar).mul hsum_at).congr_fderiv ?_
    ext v
    have hstar : ∀ z : ℂ, starCLM z = (starRingEnd ℂ) z := fun _ ↦ rfl
    dsimp only [termCLM, p_inlm, Ar, dAr, At, dAt, β]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, sum_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.smulRight_apply,
      Complex.ofRealCLM_apply, hstar, Pi.mul_apply, Complex.star_def, steeringMat_apply,
      scenarioIITheta_apply, Matrix.of_apply, smul_eq_mul, Complex.real_smul, map_mul,
      Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  refine (hasFDerivAt_pi.mpr hcomp).congr_fderiv ?_
  ext v ⟨l, r⟩
  have hrhs : (scenarioIIDerivCLM Ar dAr At dAt β X v) (l, r) =
      ∑ m : M, termCLM l r m v := by
    change (∑ k : M ⊕ M ⊕ M, v k • Matrix.vec (scenarioIIDerivMat Ar dAr At dAt β X k)) (l, r) = _
    rw [Finset.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have he1 := rankOneEchoBlock_apply dAr At X m r l
    have he2 := rankOneEchoBlock_apply Ar dAt X m r l
    have he3 := rankOneEchoBlock_apply Ar At X m r l
    dsimp only [rankOneEchoBlock] at he1 he2 he3
    dsimp only [termCLM]
    simp only [Pi.smul_apply, Matrix.vec, scenarioIIDerivMat_inl, scenarioIIDerivMat_inr_inl,
      scenarioIIDerivMat_inr_inr, Matrix.smul_apply, Matrix.add_apply, add_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.smulRight_apply, he1, he2, he3,
      Complex.real_smul, smul_eq_mul]
    ring
  rw [hrhs]
  simp [D_lr]

private lemma trace_conjTranspose_rankOneEchoBlock_mul [Fintype Nr] [Fintype LL]
    (P₁ P₂ : Matrix Nr M ℂ) (Q₁ Q₂ : Matrix Nt M ℂ) (X : Matrix Nt LL ℂ) (i j : M) :
    ((rankOneEchoBlock P₁ Q₁ X i)ᴴ * rankOneEchoBlock P₂ Q₂ X j).trace =
      (P₁ᵀ * matConj P₂) i j * (Q₁ᵀ * (X * Xᴴ)ᵀ * matConj Q₂) i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
    rankOneEchoBlock_apply, matConj_apply, transpose_apply]
  calc ∑ l : LL, ∑ r : Nr,
        star (star (P₁ r i) * ∑ t₁ : Nt, star (Q₁ t₁ i) * X t₁ l) *
          (star (P₂ r j) * ∑ t₂ : Nt, star (Q₂ t₂ j) * X t₂ l)
      = (∑ r : Nr, P₁ r i * star (P₂ r j)) *
          ∑ l : LL, (∑ t₁ : Nt, Q₁ t₁ i * star (X t₁ l)) *
            (∑ t₂ : Nt, star (Q₂ t₂ j) * X t₂ l) := by
        rw [Finset.sum_comm,
          Finset.sum_mul (s := (Finset.univ : Finset Nr))
            (f := fun r : Nr ↦ P₁ r i * star (P₂ r j))]
        refine Finset.sum_congr rfl fun (r : Nr) _ ↦ ?_
        rw [Finset.mul_sum (s := (Finset.univ : Finset LL))]
        refine Finset.sum_congr rfl fun (l : LL) _ ↦ ?_
        simp only [star_mul', star_star, star_sum]
        ring
    _ = (∑ r : Nr, P₁ r i * star (P₂ r j)) *
          ∑ t₁ : Nt, ∑ t₂ : Nt, Q₁ t₁ i * (∑ l : LL, X t₂ l * star (X t₁ l)) * star (Q₂ t₂ j) := by
        congr 1
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun (t₁ : Nt) _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun (t₂ : Nt) _ ↦ ?_
        rw [Finset.sum_mul (f := fun l : LL ↦ Q₁ t₁ i * (X t₂ l * star (X t₁ l)))]
        exact Finset.sum_congr rfl fun (l : LL) _ ↦ by ring
    _ = (∑ r : Nr, P₁ r i * star (P₂ r j)) *
          ∑ t₂ : Nt, (∑ t₁ : Nt, Q₁ t₁ i * ∑ l : LL, X t₂ l * star (X t₁ l)) *
            star (Q₂ t₂ j) := by
        congr 1; rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]

private lemma trace_conjTranspose_rankOneEchoBlock_mul_of_cov [Fintype Nr] [Fintype LL]
    (P₁ P₂ : Matrix Nr M ℂ) (Q₁ Q₂ : Matrix Nt M ℂ) (X : Matrix Nt LL ℂ)
    (L : ℕ) (Sx : Matrix Nt Nt ℂ) (hSx : X * Xᴴ = (L : ℂ) • Sx) (i j : M) :
    ((rankOneEchoBlock P₁ Q₁ X i)ᴴ * rankOneEchoBlock P₂ Q₂ X j).trace =
      (L : ℂ) * ((P₁ᵀ * matConj P₂) ⊙ (Q₁ᵀ * Sxᵀ * matConj Q₂)) i j := by
  rw [trace_conjTranspose_rankOneEchoBlock_mul, hSx, Matrix.transpose_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma star_vec_dotProduct_vec_eq_trace [Fintype Nr] [Fintype LL]
    (U V : Matrix Nr LL ℂ) :
    star (Matrix.vec U) ⬝ᵥ Matrix.vec V = (Uᴴ * V).trace := by
  simp only [dotProduct, Matrix.vec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    conjTranspose_apply, Pi.star_apply, Fintype.sum_prod_type]

private lemma diagonal_conj_mul_sandwich (β : M → ℂ) (A : Matrix M M ℂ) (i j : M) :
    (matConj (Matrix.diagonal β) * A * (Matrix.diagonal β)ᵀ) i j =
      star (β i) * A i j * β j := by
  simp only [matConj_apply, Matrix.diagonal_transpose, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro k _ hk; simp [hk]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma diagonal_conj_mul (β : M → ℂ) (A : Matrix M M ℂ) (i j : M) :
    (matConj (Matrix.diagonal β) * A) i j = star (β i) * A i j := by
  simp only [matConj_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma trace_scenarioIIDerivMat_inl_inl [Fintype Nr] [Fintype LL]
    (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (X : Matrix Nt LL ℂ) (Sx : Matrix Nt Nt ℂ) (hSx : X * Xᴴ = (L : ℂ) • Sx) (i j : M) :
    ((scenarioIIDerivMat Ar dAr At dAt β X (Sum.inl i))ᴴ *
        scenarioIIDerivMat Ar dAr At dAt β X (Sum.inl j)).trace =
      fimBlock11 L Ar dAr At dAt β Sx i j := by
  have h1 := trace_conjTranspose_rankOneEchoBlock_mul_of_cov dAr dAr At At X L Sx hSx i j
  have h2 := trace_conjTranspose_rankOneEchoBlock_mul_of_cov dAr Ar At dAt X L Sx hSx i j
  have h3 := trace_conjTranspose_rankOneEchoBlock_mul_of_cov Ar dAr dAt At X L Sx hSx i j
  have h4 := trace_conjTranspose_rankOneEchoBlock_mul_of_cov Ar Ar dAt dAt X L Sx hSx i j
  have hd1 := diagonal_conj_mul_sandwich β (Atᵀ * Sxᵀ * matConj At) i j
  have hd2 := diagonal_conj_mul_sandwich β (Atᵀ * Sxᵀ * matConj dAt) i j
  have hd3 := diagonal_conj_mul_sandwich β (dAtᵀ * Sxᵀ * matConj At) i j
  have hd4 := diagonal_conj_mul_sandwich β (dAtᵀ * Sxᵀ * matConj dAt) i j
  simp only [scenarioIIDerivMat_inl, rankOneEchoBlock, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_smul, Matrix.trace_add, fimBlock11_def, Matrix.smul_apply, Matrix.add_apply,
    Matrix.hadamard_apply, Matrix.mul_assoc] at h1 h2 h3 h4 hd1 hd2 hd3 hd4 ⊢
  rw [h1, h2, h3, h4, hd1, hd2, hd3, hd4]; simp only [smul_eq_mul]; ring

private lemma trace_scenarioIIDerivMat_inl_inr_inl [Fintype Nr] [Fintype LL]
    (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (X : Matrix Nt LL ℂ) (Sx : Matrix Nt Nt ℂ) (hSx : X * Xᴴ = (L : ℂ) • Sx) (i j : M) :
    ((scenarioIIDerivMat Ar dAr At dAt β X (Sum.inl i))ᴴ *
        scenarioIIDerivMat Ar dAr At dAt β X (Sum.inr (Sum.inl j))).trace =
      fimBlock12 L Ar dAr At dAt β Sx i j := by
  have h1 := trace_conjTranspose_rankOneEchoBlock_mul_of_cov dAr Ar At At X L Sx hSx i j
  have h2 := trace_conjTranspose_rankOneEchoBlock_mul_of_cov Ar Ar dAt At X L Sx hSx i j
  have hd1 := diagonal_conj_mul β (Atᵀ * Sxᵀ * matConj At) i j
  have hd2 := diagonal_conj_mul β (dAtᵀ * Sxᵀ * matConj At) i j
  simp only [scenarioIIDerivMat_inl, scenarioIIDerivMat_inr_inl, rankOneEchoBlock,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.smul_mul, Matrix.add_mul,
    Matrix.trace_smul, Matrix.trace_add, fimBlock12_def, Matrix.smul_apply, Matrix.add_apply,
    Matrix.hadamard_apply, Matrix.mul_assoc] at h1 h2 hd1 hd2 ⊢
  rw [h1, h2, hd1, hd2]; simp only [smul_eq_mul]; ring

private lemma trace_scenarioIIDerivMat_inr_inl_inr_inl [Fintype Nr] [Fintype LL]
    (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (X : Matrix Nt LL ℂ) (Sx : Matrix Nt Nt ℂ) (hSx : X * Xᴴ = (L : ℂ) • Sx) (i j : M) :
    ((scenarioIIDerivMat Ar dAr At dAt β X (Sum.inr (Sum.inl i)))ᴴ *
        scenarioIIDerivMat Ar dAr At dAt β X (Sum.inr (Sum.inl j))).trace =
      fimBlock22 L Ar At Sx i j := by
  have h1 := trace_conjTranspose_rankOneEchoBlock_mul_of_cov Ar Ar At At X L Sx hSx i j
  simp only [scenarioIIDerivMat_inr_inl, rankOneEchoBlock, fimBlock22_def,
    Matrix.smul_apply, smul_eq_mul] at h1 ⊢
  exact h1

/-- Under the sample covariance relation `X * Xᴴ = L • S_x` and positive receiver noise variance
`σ_r² > 0`, the CSCG Fisher information matrix of `scenarioIIDerivCLM Ar dAr At dAt β X` equals
`scenarioIIFIM σrSq L Ar dAr At dAt β Sx`. -/
theorem fisherMatrix_scenarioIIDerivCLM_eq_scenarioIIFIM [Fintype Nr] [DecidableEq Nr]
    [Fintype LL] [DecidableEq LL] {σrSq : ℝ} (hσ : 0 < σrSq) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (X : Matrix Nt LL ℂ) (Sx : Matrix Nt Nt ℂ) (hSx : X * Xᴴ = (L : ℂ) • Sx) :
    fisherMatrix
        ((cscgMeanScoreOp ((σrSq : ℂ) • (1 : Matrix (LL × Nr) (LL × Nr) ℂ)) 0).comp
          (scenarioIIDerivCLM Ar dAr At dAt β X)) =
      scenarioIIFIM σrSq L Ar dAr At dAt β Sx := by
  let C : Matrix (LL × Nr) (LL × Nr) ℂ := (σrSq : ℂ) • (1 : Matrix (LL × Nr) (LL × Nr) ℂ)
  have hC : C.PosDef := by
    have hC_eq : C = σrSq • (1 : Matrix (LL × Nr) (LL × Nr) ℂ) := by
      ext i j; simp [C, Complex.real_smul]
    rw [hC_eq]; exact Matrix.PosDef.one.smul hσ
  have hCinv : C⁻¹ = ((σrSq : ℂ)⁻¹) • (1 : Matrix (LL × Nr) (LL × Nr) ℂ) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    simp only [C, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hσ.ne'), one_mul]
  let D := scenarioIIDerivMat Ar dAr At dAt β X
  have hentry : ∀ k₁ k₂ : M ⊕ M ⊕ M,
      fisherMatrix ((cscgMeanScoreOp C 0).comp (scenarioIIDerivCLM Ar dAr At dAt β X)) k₁ k₂ =
        (2 / σrSq) * ((D k₁)ᴴ * D k₂).trace.re := fun k₁ k₂ ↦ by
    rw [cscgFisherMatrix_apply hC, scenarioIIDerivCLM_single, scenarioIIDerivCLM_single, hCinv,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      star_vec_dotProduct_vec_eq_trace, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    dsimp [D]; ring
  have htr_swap : ∀ k₁ k₂ : M ⊕ M ⊕ M, ((D k₂)ᴴ * D k₁).trace = star (((D k₁)ᴴ * D k₂).trace) :=
    fun k₁ k₂ ↦ by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
  have h11 := trace_scenarioIIDerivMat_inl_inl L Ar dAr At dAt β X Sx hSx
  have h12 := trace_scenarioIIDerivMat_inl_inr_inl L Ar dAr At dAt β X Sx hSx
  have h22 := trace_scenarioIIDerivMat_inr_inl_inr_inl L Ar dAr At dAt β X Sx hSx
  have hinr_inr : ∀ m : M, D (Sum.inr (Sum.inr m)) = Complex.I • D (Sum.inr (Sum.inl m)) :=
    fun _ ↦ rfl
  ext k₁ k₂
  rw [hentry k₁ k₂, scenarioIIFIM_def]
  rcases k₁ with i₁ | (i₂ | i₃) <;> rcases k₂ with j₁ | (j₂ | j₃)
  · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.map_apply, smul_eq_mul]
    rw [show ((D (Sum.inl i₁))ᴴ * D (Sum.inl j₁)).trace = _ from h11 i₁ j₁]
  · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromCols_apply_inl,
      Matrix.map_apply, smul_eq_mul]
    rw [show ((D (Sum.inl i₁))ᴴ * D (Sum.inr (Sum.inl j₂))).trace = _ from h12 i₁ j₂]
  · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromCols_apply_inr,
      Matrix.neg_apply, Matrix.map_apply, smul_eq_mul]
    rw [hinr_inr j₃, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      show ((D (Sum.inl i₁))ᴴ * D (Sum.inr (Sum.inl j₃))).trace = _ from h12 i₁ j₃,
      Complex.I_mul_re]
  · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromRows_apply_inl,
      Matrix.transpose_apply, Matrix.map_apply, smul_eq_mul]
    rw [htr_swap, show ((D (Sum.inl j₁))ᴴ * D (Sum.inr (Sum.inl i₂))).trace = _ from h12 j₁ i₂,
      Complex.star_def, Complex.conj_re]
  · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁,
      Matrix.map_apply, smul_eq_mul]
    rw [show ((D (Sum.inr (Sum.inl i₂)))ᴴ * D (Sum.inr (Sum.inl j₂))).trace = _ from h22 i₂ j₂]
  · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
      Matrix.neg_apply, Matrix.map_apply, smul_eq_mul]
    rw [hinr_inr j₃, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      show ((D (Sum.inr (Sum.inl i₂)))ᴴ * D (Sum.inr (Sum.inl j₃))).trace = _ from h22 i₂ j₃,
      Complex.I_mul_re]
  · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromRows_apply_inr,
      Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply, smul_eq_mul]
    rw [htr_swap, hinr_inr i₃, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      show ((D (Sum.inl j₁))ᴴ * D (Sum.inr (Sum.inl i₃))).trace = _ from h12 j₁ i₃,
      Complex.star_def, Complex.conj_re, Complex.I_mul_re]
  · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁,
      Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply, smul_eq_mul]
    rw [htr_swap, hinr_inr i₃, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      show ((D (Sum.inr (Sum.inl j₂)))ᴴ * D (Sum.inr (Sum.inl i₃))).trace = _ from h22 j₂ i₃,
      Complex.star_def, Complex.conj_re, Complex.I_mul_re]
  · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₂,
      Matrix.map_apply, smul_eq_mul]
    rw [hinr_inr i₃, hinr_inr j₃, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      show ((D (Sum.inr (Sum.inl i₃)))ᴴ * D (Sum.inr (Sum.inl j₃))).trace = _ from h22 i₃ j₃]
    have hII : star Complex.I * Complex.I = 1 := by simp
    rw [← mul_assoc, hII, one_mul]

/-- **Positive semidefiniteness of `scenarioIIFIM`**: for any `σ_r² ≥ 0` and any positive
semidefinite transmit covariance `S_x ⪰ 0`, `scenarioIIFIM σrSq L Ar dAr At dAt β Sx` is
positive semidefinite (proved via spectral factorization `S_x = Q diag(d) Qᴴ` and
`posSemidef_fisherMatrix`). -/
theorem posSemidef_scenarioIIFIM [Fintype Nr] {σrSq : ℝ} (hσ : 0 ≤ σrSq) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    {Sx : Matrix Nt Nt ℂ} (hSx : Sx.PosSemidef) :
    (scenarioIIFIM σrSq L Ar dAr At dAt β Sx).PosSemidef := by
  classical
  by_cases hσ0 : σrSq = 0
  · subst hσ0
    have hzero : scenarioIIFIM 0 L Ar dAr At dAt β Sx = 0 := by rw [scenarioIIFIM_def]; simp
    rw [hzero]; exact Matrix.PosSemidef.zero
  · have hσ_pos : 0 < σrSq := lt_of_le_of_ne hσ (Ne.symm hσ0)
    obtain ⟨Q, d, hd, hSx_eq⟩ := hSx.exists_unitary_mul_diagonal_mul_conjTranspose
    let X : Matrix Nt Nt ℂ :=
      (Q : Matrix Nt Nt ℂ) * Matrix.diagonal fun i ↦ ((Real.sqrt ((L : ℝ) * d i) : ℝ) : ℂ)
    have hXXH : X * Xᴴ = (L : ℂ) • Sx := by
      have hdiagH : (Matrix.diagonal fun i : Nt ↦ ((Real.sqrt ((L : ℝ) * d i) : ℝ) : ℂ))ᴴ =
          Matrix.diagonal fun i : Nt ↦ ((Real.sqrt ((L : ℝ) * d i) : ℝ) : ℂ) := by
        ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      have hdiag_sq :
          (Matrix.diagonal fun i : Nt ↦ ((Real.sqrt ((L : ℝ) * d i) : ℝ) : ℂ)) *
            (Matrix.diagonal fun i : Nt ↦ ((Real.sqrt ((L : ℝ) * d i) : ℝ) : ℂ)) =
          (L : ℂ) • Matrix.diagonal fun i : Nt ↦ (d i : ℂ) := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          have hnn : 0 ≤ (L : ℝ) * d i := mul_nonneg (Nat.cast_nonneg L) (hd i)
          simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn, Complex.ofReal_mul,
            Complex.ofReal_natCast]
        · simp [Matrix.diagonal_apply_ne _ hij]
      dsimp [X]
      rw [Matrix.conjTranspose_mul, hdiagH, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Matrix.diagonal _), hdiag_sq, Matrix.smul_mul, Matrix.mul_smul,
        ← Matrix.mul_assoc (Q : Matrix Nt Nt ℂ)]
      congr 1; exact hSx_eq.symm
    rw [← fisherMatrix_scenarioIIDerivCLM_eq_scenarioIIFIM hσ_pos L Ar dAr At dAt β X Sx hXXH]
    exact posSemidef_fisherMatrix _

/-- **Symmetry of `scenarioIIFIM`**: for any `σ_r² ≥ 0` and `S_x ⪰ 0`, `scenarioIIFIM` is real
symmetric. -/
theorem isSymm_scenarioIIFIM [Fintype Nr] {σrSq : ℝ} (hσ : 0 ≤ σrSq) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    {Sx : Matrix Nt Nt ℂ} (hSx : Sx.PosSemidef) :
    (scenarioIIFIM σrSq L Ar dAr At dAt β Sx).IsSymm :=
  (posSemidef_scenarioIIFIM hσ L Ar dAr At dAt β hSx).isHermitian

/-- When `σ_r² > 0` and `X * Xᴴ = L • S_x`, `scenarioIIFIM σrSq L Ar dAr At dAt β Sx` is strictly
positive definite if and only if `scenarioIIDerivCLM Ar dAr At dAt β X` is injective. -/
theorem posDef_scenarioIIFIM_iff_injective [Fintype Nr] [Fintype LL]
    {σrSq : ℝ} (hσ : 0 < σrSq) (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ)
    (β : M → ℂ) (X : Matrix Nt LL ℂ) (Sx : Matrix Nt Nt ℂ) (hSx : X * Xᴴ = (L : ℂ) • Sx) :
    (scenarioIIFIM σrSq L Ar dAr At dAt β Sx).PosDef ↔
      Function.Injective (scenarioIIDerivCLM Ar dAr At dAt β X) := by
  classical
  let C : Matrix (LL × Nr) (LL × Nr) ℂ := (σrSq : ℂ) • (1 : Matrix (LL × Nr) (LL × Nr) ℂ)
  have hC : C.PosDef := by
    have hC_eq : C = σrSq • (1 : Matrix (LL × Nr) (LL × Nr) ℂ) := by
      ext i j; simp [C, Complex.real_smul]
    rw [hC_eq]; exact Matrix.PosDef.one.smul hσ
  have hinj_op : Function.Injective (cscgMeanScoreOp C (0 : LL × Nr → ℂ)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hinner : ⟪cscgMeanScoreOp C 0 v, cscgMeanScoreOp C 0 v⟫_ℝ = 0 := by
      rw [hv, inner_zero_left]
    rw [inner_cscgMeanScoreOp hC] at hinner
    have hpos : 0 < (star v ⬝ᵥ C⁻¹ *ᵥ v).re := by
      simpa only [RCLike.re_eq_complex_re] using (Matrix.PosDef.inv hC).re_dotProduct_pos hv0
    linarith
  rw [← fisherMatrix_scenarioIIDerivCLM_eq_scenarioIIFIM hσ L Ar dAr At dAt β X Sx hSx,
    posDef_fisherMatrix_iff_injective]
  exact ⟨fun h v w hvw ↦ h (by simp [ContinuousLinearMap.comp_apply, hvw]),
    fun h v w hvw ↦ h (hinj_op hvw)⟩

end MeanAndDerivative

end ScenarioIIFIM

end Papers.arxiv_2307_11337
