module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Zhiyuan Li, David Hall, Percy
   Liang, Tengyu Ma, "Sophia: A Scalable Stochastic Second-order Optimizer for Language Model
   Pre-training", arXiv:2305.14342 (v1), https://arxiv.org/abs/2305.14342v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14342.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Diagonal Hessian Estimators and Clipping Properties for Sophia

Formalizes the clipping rescaling, negative-Hessian SignSGD fallback, Hutchinson diagonal Hessian
estimator, Gauss–Newton decomposition, softmax cross-entropy Bartlett identities, mini-batch
Gauss–Newton–Bartlett (GNB) unbiasedness, and squared-loss Gaussian GNB unbiasedness for *Sophia: A
Scalable Stochastic Second-order Optimizer for Language Model Pre-training* (`arXiv:2305.14342v1`),
under standard Lean axioms.

## Main declarations

* `clipScalar_rescaling`, `sophiaAlgStep_eq_rescaled`, `clipScalar_neg_hessian_eq`,
  `clipScalar_neg_hessian_sign`, `sophiaAlgStep_neg_hessian_fallback`,
  `sophiaAlgStep_neg_hessian_eq_signGDStep`: clipping rescaling and SignSGD fallback.
* `hutchinsonGradVecEst_eq_hutchinsonEst`, `hutchinsonEst_unbiased_coord`,
  `hutchinsonEst_unbiased`, `hutchinsonGradVecEst_unbiased`: Hutchinson estimator unbiasedness.
* `gradient_comp_eq_paramJacobian_mulVec`, `gaussNewton_decomposition`: Gauss–Newton Hessian
  decomposition.
* `contDiff_crossEntropyLoss`, `gradient_crossEntropyLoss`, `hessianMat_crossEntropyLoss`,
  `bartlett_first_identity_softmax`, `bartlett_first_identity_pullback`,
  `bartlett_second_identity_softmax`, `gnbEstSingle_outer_eq_gaussNewtonMatrix`,
  `gnbEstSingle_unbiased_gaussNewton`: softmax cross-entropy Bartlett identities and single-example
  GNB unbiasedness.
* `gnbEstBatch_integral_eq_avg_single`, `gnbEstBatch_unbiased_gaussNewton`,
  `gnbEstBatch_unbiased`, `hessianMat_squaredLoss_eq_one`, `gnb_squaredLoss_gaussian_unbiased`,
  `gaussianNLL`, `hessianMat_gaussianNLL`, `gnb_gaussianNLL_unbiased`: mini-batch GNB and
  squared-loss / Gaussian NLL GNB unbiasedness.

## Source correspondence

* `intro.tex`: `hutchinsonGradVecEst_eq_hutchinsonEst`,
  `hutchinsonGradVecEst_unbiased`, `gnbEstBatch_unbiased`.
* `method.tex`:
  `clipScalar_rescaling`, `sophiaAlgStep_eq_rescaled`, `clipScalar_neg_hessian_eq`,
  `clipScalar_neg_hessian_sign`, `sophiaAlgStep_neg_hessian_fallback`,
  `sophiaAlgStep_neg_hessian_eq_signGDStep`, `hutchinsonEst_unbiased_coord`,
  `hutchinsonEst_unbiased`, `gaussNewton_decomposition`, `gradient_crossEntropyLoss`,
  `hessianMat_crossEntropyLoss`, `bartlett_first_identity_softmax`,
  `bartlett_first_identity_pullback`, `bartlett_second_identity_softmax`,
  `gnbEstSingle_outer_eq_gaussNewtonMatrix`, `gnbEstSingle_unbiased_gaussNewton`,
  `gnbEstBatch_integral_eq_avg_single`, `gnbEstBatch_unbiased_gaussNewton`,
  `gnbEstBatch_unbiased`, `hessianMat_squaredLoss_eq_one`, `gnb_squaredLoss_gaussian_unbiased`,
  `gaussianNLL`, `hessianMat_gaussianNLL`, `gnb_gaussianNLL_unbiased`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix.Norms.Elementwise NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_14342

/-! ### Clipping Rescaling and Negative-Hessian SignSGD Fallback -/

section ClippingProperties

/-- Scalar rescaling identity for per-coordinate clipping:
`η * clip(m / max(γ * h, ε), 1) = (η / γ) * clip(m / max(h, ε / γ), γ)` for `γ > 0`, `ε > 0`. -/
theorem clipScalar_rescaling {η γ ε m h : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    η * clipScalar (m / max (γ * h) ε) 1 = (η / γ) * clipScalar (m / max h (ε / γ)) γ := by
  have hmax : max (γ * h) ε = γ * max h (ε / γ) := by
    rw [mul_max_of_nonneg _ _ hγ.le, mul_div_cancel₀ _ hγ.ne']
  have hmax2 : max h (ε / γ) ≠ 0 := (lt_of_lt_of_le (div_pos hε hγ) (le_max_right _ _)).ne'
  have hdiv : m / max (γ * h) ε = γ⁻¹ * (m / max h (ε / γ)) := by
    rw [hmax]; field_simp [hγ.ne', hmax2]
  have hclip : clipScalar (γ⁻¹ * (m / max h (ε / γ))) 1 =
      γ⁻¹ * clipScalar (m / max h (ε / γ)) γ := by
    rw [clipScalar_def, clipScalar_def, mul_max_of_nonneg _ _ (inv_nonneg.mpr hγ.le),
      mul_min_of_nonneg _ _ (inv_nonneg.mpr hγ.le), inv_mul_cancel₀ hγ.ne', mul_neg,
      inv_mul_cancel₀ hγ.ne']
  rw [hdiv, hclip]; ring

/-- Vector rescaling identity equating unit-threshold `sophiaAlgStep` with the threshold-`γ`
diagonal step `sophiaDiagStep`. -/
theorem sophiaAlgStep_eq_rescaled {ι : Type*} {η γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (θ m h : EuclideanSpace ℝ ι) :
    sophiaAlgStep η γ ε θ m h = sophiaDiagStep (η / γ) γ (ε / γ) θ m h := by
  ext i; rw [sophiaAlgStep_apply, sophiaDiagStep_apply, clipScalar_rescaling hγ hε]

/-- When `h ≤ 0`, `γ > 0`, and `ε > 0`, the denominator clamp selects `ε`:
`clip(m / max(γ * h, ε), 1) = clip(m / ε, 1)`. -/
theorem clipScalar_neg_hessian_eq {γ ε m h : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hh : h ≤ 0) :
    clipScalar (m / max (γ * h) ε) 1 = clipScalar (m / ε) 1 := by
  rw [max_eq_right ((mul_nonpos_of_nonneg_of_nonpos hγ.le hh).trans hε.le)]

/-- When `h ≤ 0` and either `m = 0` or `|m| ≥ ε`, clipping reduces to `Real.sign m`. -/
theorem clipScalar_neg_hessian_sign {γ ε m h : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hh : h ≤ 0)
    (hm : m = 0 ∨ ε ≤ |m|) : clipScalar (m / max (γ * h) ε) 1 = Real.sign m := by
  rw [clipScalar_neg_hessian_eq hγ hε hh, clipScalar_def]
  rcases hm with rfl | habs
  · simp [Real.sign_zero]
  · rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · rw [abs_of_neg hm_neg] at habs
      have hdiv : m / ε ≤ -1 := (div_le_iff₀ hε).mpr (by linarith)
      rw [min_eq_left (hdiv.trans (by norm_num)), max_eq_right hdiv, Real.sign_of_neg hm_neg]
    · simp at habs; linarith
    · rw [abs_of_pos hm_pos] at habs
      have hdiv : 1 ≤ m / ε := (le_div_iff₀ hε).mpr (by linarith)
      rw [min_eq_right hdiv, max_eq_left (by norm_num : (-1 : ℝ) ≤ 1), Real.sign_of_pos hm_pos]

/-- Under nonpositive Hessian entries and `|m_i| ≥ ε` (or `m_i = 0`), `sophiaAlgStep` falls back
to the SignSGD update on `m`. -/
theorem sophiaAlgStep_neg_hessian_fallback {ι : Type*} {η γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    {θ m h : EuclideanSpace ℝ ι} (hh : ∀ i, h.ofLp i ≤ 0)
    (hm : ∀ i, m.ofLp i = 0 ∨ ε ≤ |m.ofLp i|) :
    sophiaAlgStep η γ ε θ m h = θ - η • WithLp.toLp 2 (fun i ↦ Real.sign (m.ofLp i)) := by
  ext i; rw [sophiaAlgStep_apply, clipScalar_neg_hessian_sign hγ hε (hh i) (hm i)]; simp

/-- When `m = gradient L θ`, the negative-Hessian fallback of `sophiaAlgStep` coincides with
`signGDStep η L θ`. -/
theorem sophiaAlgStep_neg_hessian_eq_signGDStep {ι : Type*} [Fintype ι] {η γ ε : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (L : EuclideanSpace ℝ ι → ℝ) {θ h : EuclideanSpace ℝ ι}
    (hh : ∀ i, h.ofLp i ≤ 0)
    (hm : ∀ i, (gradient L θ).ofLp i = 0 ∨ ε ≤ |(gradient L θ).ofLp i|) :
    sophiaAlgStep η γ ε θ (gradient L θ) h = signGDStep η L θ := by
  rw [sophiaAlgStep_neg_hessian_fallback hγ hε hh hm, signGDStep_def]

end ClippingProperties

/-! ### Hutchinson Diagonal Hessian Estimator -/

section HutchinsonEstimator

/-- Equivalence between the gradient-vector-product form `u ⊙ ∇(⟪∇ℓ(θ), u⟫)` and the
Hessian-vector-product form `u ⊙ (∇²ℓ(θ) u)` for `C²` functions `ℓ`. -/
theorem hutchinsonGradVecEst_eq_hutchinsonEst {d : ℕ} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hℓ : ContDiff ℝ 2 ℓ) (θ u : EuclideanSpace ℝ (Fin d)) :
    hutchinsonGradVecEst ℓ θ u = hutchinsonEst ℓ θ u := by
  have hsymm := hℓ.contDiffAt.isSelfAdjoint_hessianOperator (x := θ)
  have hinner : HasFDerivAt (fun x ↦ ⟪gradient ℓ x, u⟫_ℝ)
      ((innerSL ℝ u).comp (TauCeti.hessianOperator ℓ θ)) θ := by
    rw [show (fun x ↦ ⟪gradient ℓ x, u⟫_ℝ) = (innerSL ℝ u) ∘ gradient ℓ from
      funext fun x ↦ real_inner_comm _ _]
    exact (innerSL ℝ u).hasFDerivAt.comp θ hℓ.contDiffAt.hasFDerivAt_gradient
  have hhasGrad : HasGradientAt (fun x ↦ ⟪gradient ℓ x, u⟫_ℝ)
      (TauCeti.hessianOperator ℓ θ u) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]; refine hinner.congr_fderiv ?_; ext v
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, toDual_apply_apply]
    have hadj := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsymm) v u
    calc ⟪u, TauCeti.hessianOperator ℓ θ v⟫_ℝ = ⟪TauCeti.hessianOperator ℓ θ v, u⟫_ℝ :=
          real_inner_comm _ _
      _ = ⟪v, TauCeti.hessianOperator ℓ θ u⟫_ℝ := hadj
      _ = ⟪TauCeti.hessianOperator ℓ θ u, v⟫_ℝ := real_inner_comm _ _
  rw [hutchinsonGradVecEst_def, hutchinsonEst_def, hhasGrad.gradient]
  congr 1; ext i; rw [WithLp.ofLp_toLp, Optimization.hessianMat_mulVec]

/-- Each coordinate of a standard Gaussian random vector on `ℝ^d` has mean zero. -/
theorem integral_coord_stdGaussian {d : ℕ} (i : Fin d) :
    ∫ u : EuclideanSpace ℝ (Fin d), u.ofLp i ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = 0 := by
  simpa [EuclideanSpace.coe_proj] using
    integral_strongDual_stdGaussian (E := EuclideanSpace ℝ (Fin d)) (EuclideanSpace.proj i)

private lemma memLp_coord_stdGaussian {d : ℕ} (i : Fin d) :
    MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp i) 2
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  simpa [EuclideanSpace.coe_proj] using IsGaussian.memLp_dual
    (stdGaussian (EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) 2 (by simp)

/-- Second moments of coordinates of `stdGaussian (EuclideanSpace ℝ (Fin d))`:
`𝔼[u_i u_j] = δ_{ij}`. -/
theorem integral_coord_mul_stdGaussian {d : ℕ} (i j : Fin d) :
    ∫ u : EuclideanSpace ℝ (Fin d), u.ofLp i * u.ofLp j
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = if i = j then 1 else 0 := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hcov_sub : cov[fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp i,
      fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp j; μ] = ∫ u, u.ofLp i * u.ofLp j ∂μ := by
    rw [covariance_eq_sub (memLp_coord_stdGaussian i) (memLp_coord_stdGaussian j),
      integral_coord_stdGaussian i, integral_coord_stdGaussian j, mul_zero, sub_zero]; rfl
  have hcov_gauss : cov[fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp i,
      fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp j; μ] =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    simpa [μ, multivariateGaussian_zero_one] using covariance_eval_multivariateGaussian
      (ι := Fin d) (μ := 0) (S := (1 : Matrix (Fin d) (Fin d) ℝ)) Matrix.PosSemidef.one i j
  rw [← hcov_sub, hcov_gauss, Matrix.one_apply]

/-- Coordinatewise unbiasedness of Hutchinson's diagonal Hessian estimator:
`𝔼[ĥ_i] = (∇²ℓ(θ))_{i,i}`. -/
theorem hutchinsonEst_unbiased_coord {d : ℕ} (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ∫ u, (hutchinsonEst ℓ θ u).ofLp i ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      Optimization.hessianMat ℓ θ i i := by
  have hterm : ∀ u : EuclideanSpace ℝ (Fin d), (hutchinsonEst ℓ θ u).ofLp i =
      ∑ j : Fin d, Optimization.hessianMat ℓ θ i j * (u.ofLp i * u.ofLp j) := fun u ↦ by
    rw [hutchinsonEst_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm]
  rw [integral_finsetSum _ fun j _ ↦ ?_]
  · simp_rw [integral_const_mul, integral_coord_mul_stdGaussian]; simp
  · exact ((memLp_coord_stdGaussian i).integrable_mul (memLp_coord_stdGaussian j)).const_mul _

/-- Vector unbiasedness of Hutchinson's diagonal Hessian estimator:
`𝔼[u ⊙ (∇²ℓ(θ) u)] = diag(∇²ℓ(θ))`. -/
theorem hutchinsonEst_unbiased {d : ℕ} (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ u, hutchinsonEst ℓ θ u ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      WithLp.toLp 2 (fun i ↦ Optimization.hessianMat ℓ θ i i) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hint : Integrable (hutchinsonEst ℓ θ) μ := by
    have hsum : hutchinsonEst ℓ θ = fun u ↦ ∑ i : Fin d,
        (∑ j : Fin d, Optimization.hessianMat ℓ θ i j * (u.ofLp i * u.ofLp j)) •
          EuclideanSpace.single i (1 : ℝ) := by
      ext u i; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one,
          hutchinsonEst_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · intro j _ hj; simp [PiLp.smul_apply, hj.symm]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    rw [hsum]
    refine integrable_finsetSum _ fun i _ ↦ (integrable_finsetSum _ fun j _ ↦ ?_).smul_const _
    exact ((memLp_coord_stdGaussian i).integrable_mul (memLp_coord_stdGaussian j)).const_mul _
  ext i
  have hcomm := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm hint
  simpa [EuclideanSpace.coe_proj] using hcomm.symm.trans (hutchinsonEst_unbiased_coord ℓ θ i)

/-- Vector unbiasedness of the gradient-vector-product Hutchinson estimator `hutchinsonGradVecEst`
for `C²` losses `ℓ`. -/
theorem hutchinsonGradVecEst_unbiased {d : ℕ} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hℓ : ContDiff ℝ 2 ℓ) (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ u, hutchinsonGradVecEst ℓ θ u ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      WithLp.toLp 2 (fun i ↦ Optimization.hessianMat ℓ θ i i) := by
  simp_rw [hutchinsonGradVecEst_eq_hutchinsonEst hℓ]; exact hutchinsonEst_unbiased ℓ θ

end HutchinsonEstimator

/-! ### Chain Rule and Gauss–Newton Decomposition -/

section GaussNewton

private lemma fderiv_coord_eq {d V : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V))
    {θ : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f θ) (k : Fin V)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z ↦ (f z).ofLp k) θ v = (fderiv ℝ f θ v).ofLp k := by
  have hc : (fun z ↦ (f z).ofLp k) =
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin V) →L[ℝ] ℝ) ∘ f := rfl
  rw [hc, ((EuclideanSpace.proj k).hasFDerivAt.comp θ hf.hasFDerivAt).fderiv]; rfl

private lemma hessianMat_eq_fderiv_apply {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (θ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    Optimization.hessianMat φ θ i j =
      fderiv ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single j 1)) θ
        (EuclideanSpace.single i 1) := by
  have hcd := (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) θ
  rw [(hcd.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j 1) θ)).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply, Optimization.hessianMat_apply]
  exact hφ.contDiffAt.isSymmSndFDerivAt (by norm_num) _ _

/-- Chain rule for the gradient of a scalar composition `g ∘ f` in terms of `paramJacobian f θ`:
`∇_θ (g(f(θ))) = J_θ f(θ) · ∇g(f(θ))`. -/
theorem gradient_comp_eq_paramJacobian_mulVec {d V : ℕ} {g : EuclideanSpace ℝ (Fin V) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V)} {θ : EuclideanSpace ℝ (Fin d)}
    (hg : DifferentiableAt ℝ g (f θ)) (hf : DifferentiableAt ℝ f θ) :
    gradient (fun z ↦ g (f z)) θ =
      WithLp.toLp 2 (paramJacobian f θ *ᵥ (gradient g (f θ)).ofLp) := by
  ext i
  have hcomp : HasFDerivAt (fun z ↦ g (f z)) ((fderiv ℝ g (f θ)).comp (fderiv ℝ f θ)) θ :=
    hg.hasFDerivAt.comp θ hf.hasFDerivAt
  have hi : (gradient (fun z ↦ g (f z)) θ).ofLp i =
      fderiv ℝ (fun z ↦ g (f z)) θ (EuclideanSpace.single i (1 : ℝ)) := by
    rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  rw [hi, hcomp.fderiv, ContinuousLinearMap.comp_apply, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct]
  have hexp : ∀ w : EuclideanSpace ℝ (Fin V),
      fderiv ℝ g (f θ) w = ∑ k : Fin V, w.ofLp k * (gradient g (f θ)).ofLp k := fun w ↦ by
    rw [← inner_gradient_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [hexp]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [paramJacobian_apply, fderiv_coord_eq f hf k, mul_comm]

/-- Gauss–Newton decomposition: for `C²` maps `g : ℝ^V → ℝ` and `f : ℝ^d → ℝ^V`,
`∇²_θ (g ∘ f)(θ) = J_θ f(θ) · ∇²g(f(θ)) · J_θ f(θ)ᵀ + ∑ k, (∇g(f(θ)))_k • ∇²_θ(f_k)(θ)`. -/
theorem gaussNewton_decomposition {d V : ℕ} {g : EuclideanSpace ℝ (Fin V) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V)}
    (hg : ContDiff ℝ 2 g) (hf : ContDiff ℝ 2 f) (θ : EuclideanSpace ℝ (Fin d)) :
    Optimization.hessianMat (fun z ↦ g (f z)) θ =
      gaussNewtonMatrix f (Optimization.hessianMat g (f θ)) θ + ∑ k : Fin V,
        (gradient g (f θ)).ofLp k • Optimization.hessianMat (fun z ↦ (f z).ofLp k) θ := by
  have hf_diff := hf.differentiable (by norm_num)
  have hg_diff := hg.differentiable (by norm_num)
  have hf_cd : ∀ k : Fin V, ContDiff ℝ 2 (fun z ↦ (f z).ofLp k) := fun k ↦
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin V) →L[ℝ] ℝ).contDiff.comp hf
  have hg_dcd := hg.fderiv_right (m := 1) (by norm_num)
  ext i j
  let uk : Fin V → EuclideanSpace ℝ (Fin V) := fun k ↦ EuclideanSpace.single k 1
  have hexp_f : ∀ z (v : EuclideanSpace ℝ (Fin d)),
      fderiv ℝ f z v = ∑ k : Fin V, (fderiv ℝ (fun y ↦ (f y).ofLp k) z v) • uk k := by
    intro z v; ext m; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single m]
    · simp [uk, PiLp.smul_apply, fderiv_coord_eq f (hf_diff z)]
    · intro k _ hk; simp [uk, PiLp.smul_apply, hk.symm]
    · intro hmem; exact absurd (Finset.mem_univ m) hmem
  have hcomp_deriv : ∀ z, fderiv ℝ (fun y ↦ g (f y)) z (EuclideanSpace.single j 1) =
      ∑ k : Fin V, fderiv ℝ (fun y ↦ (f y).ofLp k) z (EuclideanSpace.single j 1) *
        fderiv ℝ g (f z) (uk k) := fun z ↦ by
    have hc : HasFDerivAt (fun y ↦ g (f y)) ((fderiv ℝ g (f z)).comp (fderiv ℝ f z)) z :=
      (hg_diff (f z)).hasFDerivAt.comp z (hf_diff z).hasFDerivAt
    rw [hc.fderiv, ContinuousLinearMap.comp_apply, hexp_f z (EuclideanSpace.single j 1), map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
  rw [hessianMat_eq_fderiv_apply (hg.fun_comp hf) θ i j]; simp_rw [hcomp_deriv]
  have ha_diff : ∀ k : Fin V, DifferentiableAt ℝ
      (fun z ↦ fderiv ℝ (fun y ↦ (f y).ofLp k) z (EuclideanSpace.single j 1)) θ :=
    fun k ↦ (((hf_cd k).fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) θ).clm_apply (differentiableAt_const (EuclideanSpace.single j 1))
  have hb_diff : ∀ k : Fin V, DifferentiableAt ℝ (fun z ↦ fderiv ℝ g (f z) (uk k)) θ := fun k ↦
    ((hg_dcd.differentiable (by norm_num) (f θ)).comp θ (hf_diff θ)).clm_apply
      (differentiableAt_const (uk k))
  rw [(HasFDerivAt.fun_sum fun k _ ↦ ((ha_diff k).fun_mul (hb_diff k)).hasFDerivAt).fderiv,
    FunLike.coe_sum, Finset.sum_apply]
  have hterm : ∀ k : Fin V, fderiv ℝ (fun z ↦
      fderiv ℝ (fun y ↦ (f y).ofLp k) z (EuclideanSpace.single j 1) *
        fderiv ℝ g (f z) (uk k)) θ (EuclideanSpace.single i 1) =
      (gradient g (f θ)).ofLp k * Optimization.hessianMat (fun z ↦ (f z).ofLp k) θ i j +
        paramJacobian f θ j k *
          (∑ l : Fin V, paramJacobian f θ i l * Optimization.hessianMat g (f θ) k l) := by
    intro k; rw [((ha_diff k).hasFDerivAt.fun_mul (hb_diff k).hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have ha_val : fderiv ℝ (fun z ↦ (f z).ofLp k) θ (EuclideanSpace.single j 1) =
        paramJacobian f θ j k := (paramJacobian_apply f θ j k).symm
    have ha_deriv : fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ (f y).ofLp k) z
          (EuclideanSpace.single j 1)) θ (EuclideanSpace.single i 1) =
        Optimization.hessianMat (fun z ↦ (f z).ofLp k) θ i j :=
      (hessianMat_eq_fderiv_apply (hf_cd k) θ i j).symm
    have hb_val : fderiv ℝ g (f θ) (uk k) = (gradient g (f θ)).ofLp k := by
      rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    have hb_deriv : fderiv ℝ (fun z ↦ fderiv ℝ g (f z) (uk k)) θ (EuclideanSpace.single i 1) =
        ∑ l : Fin V, paramJacobian f θ i l * Optimization.hessianMat g (f θ) k l := by
      have hdg := hg_dcd.differentiable (by norm_num) (f θ)
      have hdgf : HasFDerivAt (fun z ↦ fderiv ℝ g (f z) (uk k)) _ θ :=
        (hdg.hasFDerivAt.comp θ (hf_diff θ).hasFDerivAt).clm_apply (hasFDerivAt_const (uk k) θ)
      rw [hdgf.fderiv]
      simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add,
        ContinuousLinearMap.flip_apply]
      rw [hexp_f θ (EuclideanSpace.single i 1), map_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul,
        Optimization.hessianMat_apply, paramJacobian_apply, uk]
    rw [ha_val, ha_deriv, hb_val, hb_deriv]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsymm_g := Optimization.isSymm_hessianMat hg.contDiffAt (x := f θ)
  rw [add_comm]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    gaussNewtonMatrix_def, Matrix.mul_apply, Matrix.transpose_apply]
  congr 1; simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← hsymm_g.apply k l]; ring

end GaussNewton

/-! ### Softmax Cross-Entropy, Bartlett Identities, and Single-Example GNB -/

section SoftmaxAndBartlett

private lemma sum_exp_pos {V : ℕ} [NeZero V] (t : EuclideanSpace ℝ (Fin V)) :
    0 < ∑ j : Fin V, Real.exp (t.ofLp j) :=
  Finset.sum_pos (fun j _ ↦ Real.exp_pos (t.ofLp j)) Finset.univ_nonempty

private lemma hasFDerivAt_sum_exp {V : ℕ} (t : EuclideanSpace ℝ (Fin V)) :
    HasFDerivAt (fun s : EuclideanSpace ℝ (Fin V) ↦ ∑ j : Fin V, Real.exp (s.ofLp j))
      (∑ j : Fin V, Real.exp (t.ofLp j) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin V) →L[ℝ] ℝ)) t := by
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  simpa [smul_eq_mul] using
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin V) →L[ℝ] ℝ).hasFDerivAt (x := t)).exp

/-- Softmax cross-entropy loss `t ↦ crossEntropyLoss t y` is `C²` on
`EuclideanSpace ℝ (Fin V)`. -/
theorem contDiff_crossEntropyLoss {V : ℕ} (y : Fin V) :
    ContDiff ℝ 2 (fun t : EuclideanSpace ℝ (Fin V) ↦ crossEntropyLoss t y) := by
  have : NeZero V := ⟨(Fin.pos y).ne'⟩
  rw [show (fun t : EuclideanSpace ℝ (Fin V) ↦ crossEntropyLoss t y) =
      fun t ↦ Real.log (∑ j : Fin V, Real.exp (t.ofLp j)) - t.ofLp y from
    funext fun t ↦ crossEntropyLoss_eq_log_sum_exp_sub t y]
  refine ContDiff.sub ?_ (EuclideanSpace.proj y : EuclideanSpace ℝ (Fin V) →L[ℝ] ℝ).contDiff
  rw [contDiff_iff_contDiffAt]; intro t
  have hsum_cd : ContDiff ℝ 2
      (fun s : EuclideanSpace ℝ (Fin V) ↦ ∑ j : Fin V, Real.exp (s.ofLp j)) :=
    ContDiff.sum fun j _ ↦
      Real.contDiff_exp.comp (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin V) →L[ℝ] ℝ).contDiff
  exact (Real.contDiffAt_log.mpr (sum_exp_pos t).ne').comp t hsum_cd.contDiffAt

/-- Gradient of the softmax cross-entropy loss with respect to logits:
`∇_t ℓ_ce(t, y) = softmax(t) - e_y`. -/
theorem gradient_crossEntropyLoss {V : ℕ} (t : EuclideanSpace ℝ (Fin V)) (y : Fin V) :
    gradient (fun s ↦ crossEntropyLoss s y) t =
      WithLp.toLp 2 (softmaxVec t) - EuclideanSpace.single y 1 := by
  have : NeZero V := ⟨(Fin.pos y).ne'⟩
  let Z : EuclideanSpace ℝ (Fin V) → ℝ := fun s ↦ ∑ j : Fin V, Real.exp (s.ofLp j)
  have hce_deriv : HasFDerivAt (fun s ↦ crossEntropyLoss s y)
      ((Z t)⁻¹ • ∑ j : Fin V, Real.exp (t.ofLp j) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin V) →L[ℝ] ℝ) -
        (EuclideanSpace.proj y : EuclideanSpace ℝ (Fin V) →L[ℝ] ℝ)) t := by
    rw [show (fun s : EuclideanSpace ℝ (Fin V) ↦ crossEntropyLoss s y) =
        fun s ↦ Real.log (Z s) - s.ofLp y from
      funext fun s ↦ crossEntropyLoss_eq_log_sum_exp_sub s y]
    exact ((hasFDerivAt_sum_exp t).log (sum_exp_pos t).ne').sub
      (EuclideanSpace.proj y : EuclideanSpace ℝ (Fin V) →L[ℝ] ℝ).hasFDerivAt
  have hgrad : HasGradientAt (fun s ↦ crossEntropyLoss s y)
      (WithLp.toLp 2 (softmaxVec t) - EuclideanSpace.single y 1) t := by
    rw [hasGradientAt_iff_hasFDerivAt]; refine hce_deriv.congr_fderiv ?_; ext v
    simp only [sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
      EuclideanSpace.coe_proj, toDual_apply_apply, inner_sub_left,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, softmaxVec_def, Z,
      PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact hgrad.gradient

/-- Logit Hessian of the softmax cross-entropy loss:
`∇²_t ℓ_ce(t, y) = diag(softmax(t)) - softmax(t) softmax(t)ᵀ` (independent of `y`). -/
theorem hessianMat_crossEntropyLoss {V : ℕ} (t : EuclideanSpace ℝ (Fin V)) (y : Fin V) :
    Optimization.hessianMat (fun s ↦ crossEntropyLoss s y) t =
      Matrix.diagonal (softmaxVec t) - Matrix.vecMulVec (softmaxVec t) (softmaxVec t) := by
  have : NeZero V := ⟨(Fin.pos y).ne'⟩
  let Z : EuclideanSpace ℝ (Fin V) → ℝ := fun s ↦ ∑ k : Fin V, Real.exp (s.ofLp k)
  ext i j
  have hgrad_eq : ∀ s, fderiv ℝ (fun r ↦ crossEntropyLoss r y) s (EuclideanSpace.single j 1) =
      softmaxVec s j - if j = y then 1 else 0 := fun s ↦ by
    rw [← inner_gradient_left, gradient_crossEntropyLoss s y, inner_sub_left,
      EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right, WithLp.ofLp_toLp,
      one_mul, one_mul, conj_trivial, conj_trivial, PiLp.single_apply]
  rw [hessianMat_eq_fderiv_apply (contDiff_crossEntropyLoss y) t i j]; simp_rw [hgrad_eq]
  have hnum : HasFDerivAt (fun s ↦ Real.exp (s.ofLp j)) (Real.exp (t.ofLp j) •
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin V) →L[ℝ] ℝ)) t := by
    simpa [smul_eq_mul] using
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin V) →L[ℝ] ℝ).hasFDerivAt (x := t)).exp
  have hinv : HasFDerivAt (fun s ↦ (Z s)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ ℝ (Z t)⁻¹ (Z t)⁻¹).comp
        (∑ k : Fin V, Real.exp (t.ofLp k) •
          (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin V) →L[ℝ] ℝ))) t :=
    (hasFDerivAt_inv' (sum_exp_pos t).ne').comp t (hasFDerivAt_sum_exp t)
  have hmul := (hnum.fun_mul hinv).sub_const (if j = y then (1 : ℝ) else 0)
  rw [show (fun s ↦ Real.exp (s.ofLp j) * (Z s)⁻¹ - if j = y then (1 : ℝ) else 0) =
      fun s ↦ softmaxVec s j - if j = y then 1 else 0 from
    funext fun s ↦ by rw [softmaxVec_def, div_eq_mul_inv]] at hmul
  rw [hmul.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    EuclideanSpace.coe_proj, PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
    softmaxVec_def]
  by_cases hij : i = j
  · subst hij; simp [Z]; field_simp [(sum_exp_pos t).ne']; ring
  · simp [hij, Ne.symm hij, Z]; field_simp [(sum_exp_pos t).ne']

/-- Bartlett's first identity in logit coordinates:
`𝔼_{yHat ~ Cat(t)}[∇_t ℓ_ce(t, yHat)] = 0`. -/
theorem bartlett_first_identity_softmax {V : ℕ} [NeZero V] (t : EuclideanSpace ℝ (Fin V)) :
    ∫ yHat : Fin V, gradient (fun s ↦ crossEntropyLoss s yHat) t
      ∂(softmaxPMF t).toMeasure = 0 := by
  rw [PMF.integral_eq_sum]
  have hterm : ∀ yHat : Fin V,
      ((softmaxPMF t) yHat).toReal • gradient (fun s ↦ crossEntropyLoss s yHat) t =
      softmaxVec t yHat • WithLp.toLp 2 (softmaxVec t) -
        softmaxVec t yHat • EuclideanSpace.single yHat 1 := fun yHat ↦ by
    rw [softmaxPMF_apply, ENNReal.toReal_ofReal (softmaxVec_pos t yHat).le,
      gradient_crossEntropyLoss t yHat, smul_sub]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_softmaxVec, one_smul]
  rw [sub_eq_zero]; ext i; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [PiLp.smul_apply]
  · intro y _ hy; simp [PiLp.smul_apply, hy.symm]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

/-- Bartlett's first identity pulled back to parameter space:
`𝔼_{yHat ~ Cat(f(θ))}[∇_θ ℓ_ce(f(θ), yHat)] = 0` when `f` is differentiable at `θ`. -/
theorem bartlett_first_identity_pullback {d V : ℕ} [NeZero V]
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V)} {θ : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f θ) :
    ∫ yHat : Fin V, gradient (fun z ↦ crossEntropyLoss (f z) yHat) θ
      ∂(softmaxPMF (f θ)).toMeasure = 0 := by
  rw [PMF.integral_eq_sum]
  have hcomp : ∀ yHat : Fin V, gradient (fun z ↦ crossEntropyLoss (f z) yHat) θ =
      WithLp.toLp 2 (paramJacobian f θ *ᵥ
        (gradient (fun s ↦ crossEntropyLoss s yHat) (f θ)).ofLp) := fun yHat ↦
    gradient_comp_eq_paramJacobian_mulVec
      ((contDiff_crossEntropyLoss yHat).differentiable (by norm_num) (f θ)) hf
  simp_rw [hcomp, softmaxPMF_apply, ENNReal.toReal_ofReal (softmaxVec_pos (f θ) _).le]
  ext i; rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  have hswap : ∑ yHat : Fin V, softmaxVec (f θ) yHat *
      ∑ j : Fin V, paramJacobian f θ i j *
        (gradient (fun s ↦ crossEntropyLoss s yHat) (f θ)).ofLp j =
      ∑ j : Fin V, paramJacobian f θ i j *
        ∑ yHat : Fin V, softmaxVec (f θ) yHat *
          (gradient (fun s ↦ crossEntropyLoss s yHat) (f θ)).ofLp j := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun yHat _ ↦ by ring
  rw [hswap]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hbart := congrArg (fun v : EuclideanSpace ℝ (Fin V) ↦ v.ofLp j)
    (bartlett_first_identity_softmax (f θ))
  rw [PMF.integral_eq_sum, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero,
    Pi.zero_apply] at hbart
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, softmaxPMF_apply,
    ENNReal.toReal_ofReal (softmaxVec_pos (f θ) _).le] at hbart
  rw [hbart, mul_zero]

/-- Bartlett's second identity in logit coordinates:
`𝔼_{yHat ~ Cat(t)}[∇_t ℓ_ce(t, yHat) ∇_t ℓ_ce(t, yHat)ᵀ] = ∇²_t ℓ_ce(t, y₀)` for any `y₀`. -/
theorem bartlett_second_identity_softmax {V : ℕ} [NeZero V]
    (t : EuclideanSpace ℝ (Fin V)) (y₀ : Fin V) :
    ∫ yHat : Fin V, Matrix.vecMulVec (gradient (fun s ↦ crossEntropyLoss s yHat) t).ofLp
        (gradient (fun s ↦ crossEntropyLoss s yHat) t).ofLp ∂(softmaxPMF t).toMeasure =
      Optimization.hessianMat (fun s ↦ crossEntropyLoss s y₀) t := by
  rw [PMF.integral_eq_sum, hessianMat_crossEntropyLoss t y₀]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    softmaxPMF_apply, ENNReal.toReal_ofReal (softmaxVec_pos t _).le,
    gradient_crossEntropyLoss t _, PiLp.sub_apply, PiLp.single_apply, Matrix.sub_apply,
    Matrix.diagonal_apply]
  have hexp : ∀ yHat : Fin V,
      softmaxVec t yHat * ((softmaxVec t i - if i = yHat then 1 else 0) *
        (softmaxVec t j - if j = yHat then 1 else 0)) =
      softmaxVec t yHat * (softmaxVec t i * softmaxVec t j) -
        softmaxVec t yHat * (softmaxVec t i * (if j = yHat then 1 else 0)) -
        softmaxVec t yHat * ((if i = yHat then 1 else 0) * softmaxVec t j) +
        softmaxVec t yHat * ((if i = yHat then 1 else 0) * (if j = yHat then 1 else 0)) :=
    fun yHat ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_softmaxVec, one_mul]
  have h1 : ∑ yHat : Fin V, softmaxVec t yHat * (softmaxVec t i * (if j = yHat then 1 else 0)) =
      softmaxVec t j * softmaxVec t i := by simp [mul_ite, mul_one, mul_zero]
  have h2 : ∑ yHat : Fin V, softmaxVec t yHat * ((if i = yHat then 1 else 0) * softmaxVec t j) =
      softmaxVec t i * softmaxVec t j := by simp [ite_mul, one_mul, zero_mul, mul_ite]
  have h3 : ∑ yHat : Fin V, softmaxVec t yHat *
      ((if i = yHat then 1 else 0) * (if j = yHat then 1 else 0)) =
      if i = j then softmaxVec t i else 0 := by
    split_ifs with hij
    · subst hij; simp
    · exact Finset.sum_eq_zero fun yHat _ ↦ by
        split_ifs with hi hj
        · exact absurd (hi.trans hj.symm) hij
        all_goals simp
  rw [h1, h2, h3]; ring

/-- Outer-product expectation for a single example:
`𝔼_{yHat ~ Cat(f(θ))}[∇_θ ℓ_ce(f(θ), yHat) ∇_θ ℓ_ce(f(θ), yHat)ᵀ] = J_θ f(θ) · S · J_θ f(θ)ᵀ`. -/
theorem gnbEstSingle_outer_eq_gaussNewtonMatrix {d V : ℕ} [NeZero V]
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V)} {θ : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f θ) (y₀ : Fin V) :
    ∫ yHat : Fin V, Matrix.vecMulVec (gradient (fun z ↦ crossEntropyLoss (f z) yHat) θ).ofLp
        (gradient (fun z ↦ crossEntropyLoss (f z) yHat) θ).ofLp ∂(softmaxPMF (f θ)).toMeasure =
      gaussNewtonMatrix f (Optimization.hessianMat (fun s ↦ crossEntropyLoss s y₀) (f θ)) θ := by
  have houter : ∀ v : Fin V → ℝ,
      Matrix.vecMulVec (paramJacobian f θ *ᵥ v) (paramJacobian f θ *ᵥ v) =
        paramJacobian f θ * Matrix.vecMulVec v v * (paramJacobian f θ)ᵀ := fun v ↦ by
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hcomp : ∀ yHat : Fin V, (gradient (fun z ↦ crossEntropyLoss (f z) yHat) θ).ofLp =
      paramJacobian f θ *ᵥ (gradient (fun s ↦ crossEntropyLoss s yHat) (f θ)).ofLp :=
    fun yHat ↦ by
      rw [gradient_comp_eq_paramJacobian_mulVec
        ((contDiff_crossEntropyLoss yHat).differentiable (by norm_num) (f θ)) hf,
        WithLp.ofLp_toLp]
  simp_rw [hcomp, houter]; rw [PMF.integral_eq_sum, gaussNewtonMatrix_def]
  have hsum : ∑ yHat : Fin V, ((softmaxPMF (f θ)) yHat).toReal •
      (paramJacobian f θ * Matrix.vecMulVec
        (gradient (fun s ↦ crossEntropyLoss s yHat) (f θ)).ofLp
        (gradient (fun s ↦ crossEntropyLoss s yHat) (f θ)).ofLp * (paramJacobian f θ)ᵀ) =
      paramJacobian f θ * (∑ yHat : Fin V, ((softmaxPMF (f θ)) yHat).toReal •
        Matrix.vecMulVec (gradient (fun s ↦ crossEntropyLoss s yHat) (f θ)).ofLp
          (gradient (fun s ↦ crossEntropyLoss s yHat) (f θ)).ofLp) * (paramJacobian f θ)ᵀ := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hsum, ← PMF.integral_eq_sum, bartlett_second_identity_softmax (f θ) y₀]

/-- Single-example GNB unbiasedness:
`𝔼_{yHat ~ Cat(f(θ))}[gnbEstSingle f θ yHat] = diag(J_θ f(θ) · S · J_θ f(θ)ᵀ)`. -/
theorem gnbEstSingle_unbiased_gaussNewton {d V : ℕ} [NeZero V]
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V)} {θ : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f θ) (y₀ : Fin V) :
    ∫ yHat : Fin V, gnbEstSingle f θ yHat ∂(softmaxPMF (f θ)).toMeasure =
      WithLp.toLp 2 (fun i ↦
        gaussNewtonMatrix f (Optimization.hessianMat (fun s ↦ crossEntropyLoss s y₀) (f θ))
          θ i i) := by
  have houter := gnbEstSingle_outer_eq_gaussNewtonMatrix hf y₀
  rw [PMF.integral_eq_sum] at houter ⊢; ext i
  have hi := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i i) houter
  simpa [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, gnbEstSingle_apply, Matrix.vecMulVec_apply, sq] using hi

end SoftmaxAndBartlett

/-! ### Mini-Batch GNB Unbiasedness and Squared Loss Case -/

section MiniBatchAndSquaredLoss

/-- Equality between mini-batch GNB expectation and average single-example GNB expectation. -/
theorem gnbEstBatch_integral_eq_avg_single {d V B : ℕ} [NeZero V] (hB : 0 < B)
    {f : Fin B → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V)}
    {θ : EuclideanSpace ℝ (Fin d)} (hf : ∀ b, DifferentiableAt ℝ (f b) θ) :
    ∫ y : Fin B → Fin V, gnbEstBatch f θ y
        ∂(Measure.pi fun b ↦ (softmaxPMF (f b θ)).toMeasure) =
      ∫ y : Fin B → Fin V, (B : ℝ)⁻¹ • ∑ b : Fin B, gnbEstSingle (f b) θ (y b)
        ∂(Measure.pi fun b ↦ (softmaxPMF (f b θ)).toMeasure) := by
  let μ : Fin B → Measure (Fin V) := fun b ↦ (softmaxPMF (f b θ)).toMeasure
  let μBatch : Measure (Fin B → Fin V) := Measure.pi μ
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hindep : iIndepFun (fun (b : Fin B) (y : Fin B → Fin V) ↦ y b) μBatch :=
    iIndepFun_pi (X := fun _ x ↦ x) (fun _ ↦ measurable_id.aemeasurable)
  let g : Fin B → Fin V → EuclideanSpace ℝ (Fin d) :=
    fun b yHat ↦ gradient (fun z ↦ crossEntropyLoss (f b z) yHat) θ
  have hgrad_batch : ∀ y : Fin B → Fin V,
      gradient (gnbBatchLoss f y) θ = (B : ℝ)⁻¹ • ∑ b : Fin B, g b (y b) := fun y ↦ by
    rw [show gnbBatchLoss f y = fun z ↦ (B : ℝ)⁻¹ * ∑ b : Fin B, crossEntropyLoss (f b z) (y b)
      from funext fun z ↦ gnbBatchLoss_def f y z]
    exact PaperLib.Optimization.gradient_avg (fun b z ↦ crossEntropyLoss (f b z) (y b)) fun b ↦
      ((contDiff_crossEntropyLoss (y b)).differentiable (by norm_num) (f b θ)).comp θ (hf b)
  ext i
  have hlhs_proj := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
    (Integrable.of_finite : Integrable (gnbEstBatch f θ) μBatch)).symm
  have hrhs_proj := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
    (Integrable.of_finite :
      Integrable (fun y : Fin B → Fin V ↦ (B : ℝ)⁻¹ • ∑ b : Fin B, gnbEstSingle (f b) θ (y b))
        μBatch)).symm
  simp only [EuclideanSpace.coe_proj] at hlhs_proj hrhs_proj
  change (∫ y : Fin B → Fin V, gnbEstBatch f θ y ∂μBatch).ofLp i =
    (∫ y : Fin B → Fin V, (B : ℝ)⁻¹ • ∑ b : Fin B, gnbEstSingle (f b) θ (y b) ∂μBatch).ofLp i
  rw [hlhs_proj, hrhs_proj]
  have hlhs_exp : ∀ y : Fin B → Fin V, (gnbEstBatch f θ y).ofLp i =
      (B : ℝ)⁻¹ * ∑ b₁ : Fin B, ∑ b₂ : Fin B, (g b₁ (y b₁)).ofLp i * (g b₂ (y b₂)).ofLp i :=
    fun y ↦ by
      rw [gnbEstBatch_apply, hgrad_batch y, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
        Finset.sum_apply, mul_pow, ← mul_assoc,
        show (B : ℝ) * ((B : ℝ)⁻¹) ^ 2 = (B : ℝ)⁻¹ by field_simp, sq, Finset.sum_mul_sum]
  have hrhs_exp : ∀ y : Fin B → Fin V,
      ((B : ℝ)⁻¹ • ∑ b : Fin B, gnbEstSingle (f b) θ (y b)).ofLp i =
      (B : ℝ)⁻¹ * ∑ b : Fin B, (g b (y b)).ofLp i * (g b (y b)).ofLp i := fun y ↦ by
    simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      gnbEstSingle_apply, sq, g]
  simp_rw [hlhs_exp, hrhs_exp, integral_const_mul]; congr 1
  rw [integral_finsetSum _ fun b₁ _ ↦ Integrable.of_finite (μ := μBatch),
    integral_finsetSum _ fun b _ ↦ Integrable.of_finite (μ := μBatch)]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  rw [integral_finsetSum _ fun b₂ _ ↦ Integrable.of_finite (μ := μBatch), Finset.sum_eq_single b₁]
  · intro b₂ _ hne
    have hind : (fun y : Fin B → Fin V ↦ (g b₁ (y b₁)).ofLp i) ⟂ᵢ[μBatch]
        (fun y : Fin B → Fin V ↦ (g b₂ (y b₂)).ofLp i) :=
      (hindep.indepFun hne.symm).comp
        (measurable_of_finite (f := fun v ↦ (g b₁ v).ofLp i))
        (measurable_of_finite (f := fun v ↦ (g b₂ v).ofLp i))
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind
      (measurable_of_finite _).aestronglyMeasurable
      (measurable_of_finite _).aestronglyMeasurable]
    have hmean : ∫ y : Fin B → Fin V, (g b₁ (y b₁)).ofLp i ∂μBatch = 0 := by
      dsimp only [μBatch]
      rw [integral_comp_eval (μ := μ)
        (measurable_of_finite (f := fun v ↦ (g b₁ v).ofLp i)).aestronglyMeasurable]
      have hproj := ((EuclideanSpace.proj i :
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
            (Integrable.of_finite : Integrable (g b₁) (μ b₁))).symm
      simpa [EuclideanSpace.coe_proj, g, μ, bartlett_first_identity_pullback (hf b₁)]
        using hproj.symm
    rw [hmean, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ b₁) hmem

/-- Mini-batch GNB estimator equals the diagonal of the average Gauss–Newton matrix in
expectation. -/
theorem gnbEstBatch_unbiased_gaussNewton {d V B : ℕ} [NeZero V] (hB : 0 < B)
    {f : Fin B → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V)}
    {θ : EuclideanSpace ℝ (Fin d)} (hf : ∀ b, DifferentiableAt ℝ (f b) θ) (y₀ : Fin V) :
    ∫ y : Fin B → Fin V, gnbEstBatch f θ y
        ∂(Measure.pi fun b ↦ (softmaxPMF (f b θ)).toMeasure) =
      WithLp.toLp 2 (fun i ↦
        ((B : ℝ)⁻¹ • ∑ b : Fin B, gaussNewtonMatrix (f b)
          (Optimization.hessianMat (fun s ↦ crossEntropyLoss s y₀) (f b θ)) θ) i i) := by
  let μ : Fin B → Measure (Fin V) := fun b ↦ (softmaxPMF (f b θ)).toMeasure
  let μBatch : Measure (Fin B → Fin V) := Measure.pi μ
  rw [gnbEstBatch_integral_eq_avg_single hB hf]; ext i
  have hproj := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
    (Integrable.of_finite :
      Integrable (fun y : Fin B → Fin V ↦ (B : ℝ)⁻¹ • ∑ b : Fin B, gnbEstSingle (f b) θ (y b))
        μBatch)).symm
  simp only [EuclideanSpace.coe_proj] at hproj
  change (∫ y : Fin B → Fin V,
      (B : ℝ)⁻¹ • ∑ b : Fin B, gnbEstSingle (f b) θ (y b) ∂μBatch).ofLp i = _
  rw [hproj]
  simp_rw [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    integral_const_mul]
  rw [integral_finsetSum _ fun b _ ↦ Integrable.of_finite (μ := μBatch)]
  have hsingle : ∀ b : Fin B, ∫ y : Fin B → Fin V, (gnbEstSingle (f b) θ (y b)).ofLp i ∂μBatch =
      gaussNewtonMatrix (f b)
        (Optimization.hessianMat (fun s ↦ crossEntropyLoss s y₀) (f b θ)) θ i i := fun b ↦ by
    dsimp only [μBatch]
    rw [integral_comp_eval (μ := μ)
      (measurable_of_finite (f := fun v ↦ (gnbEstSingle (f b) θ v).ofLp i)).aestronglyMeasurable]
    have hp := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
      (Integrable.of_finite : Integrable (gnbEstSingle (f b) θ) (μ b))
    change ∫ v : Fin V, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (gnbEstSingle (f b) θ v) ∂(μ b) = _
    rw [hp, EuclideanSpace.coe_proj]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i)
      (gnbEstSingle_unbiased_gaussNewton (hf b) y₀)
  rw [Finset.sum_congr rfl fun b _ ↦ hsingle b]
  simp [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-- Combined mini-batch GNB unbiasedness: expected `gnbEstBatch` equals both the expected average
single-example GNB estimator and the diagonal of the average Gauss–Newton matrix. -/
theorem gnbEstBatch_unbiased {d V B : ℕ} [NeZero V] (hB : 0 < B)
    {f : Fin B → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V)}
    {θ : EuclideanSpace ℝ (Fin d)} (hf : ∀ b, DifferentiableAt ℝ (f b) θ) (y₀ : Fin V) :
    (∫ y : Fin B → Fin V, gnbEstBatch f θ y
        ∂(Measure.pi fun b ↦ (softmaxPMF (f b θ)).toMeasure) =
      ∫ y : Fin B → Fin V, (B : ℝ)⁻¹ • ∑ b : Fin B, gnbEstSingle (f b) θ (y b)
        ∂(Measure.pi fun b ↦ (softmaxPMF (f b θ)).toMeasure)) ∧
    (∫ y : Fin B → Fin V, gnbEstBatch f θ y
        ∂(Measure.pi fun b ↦ (softmaxPMF (f b θ)).toMeasure) =
      WithLp.toLp 2 (fun i ↦
        ((B : ℝ)⁻¹ • ∑ b : Fin B, gaussNewtonMatrix (f b)
          (Optimization.hessianMat (fun s ↦ crossEntropyLoss s y₀) (f b θ)) θ) i i)) :=
  ⟨gnbEstBatch_integral_eq_avg_single hB hf, gnbEstBatch_unbiased_gaussNewton hB hf y₀⟩

/-- For the half squared loss `ℓ(u, y) = (1 / 2) (u - y)²`, the second derivative with respect to
`u` is the `1 × 1` identity matrix. -/
theorem hessianMat_squaredLoss_eq_one (y : ℝ) (t : EuclideanSpace ℝ (Fin 1)) :
    Optimization.hessianMat (fun u : EuclideanSpace ℝ (Fin 1) ↦ squaredLoss (u.ofLp 0) y) t =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have heq : (fun u : EuclideanSpace ℝ (Fin 1) ↦ squaredLoss (u.ofLp 0) y) =
      (fun r : ℝ ↦ (1 / 2 : ℝ) * (r - y) ^ 2) ∘
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
    funext fun u ↦ squaredLoss_def (u.ofLp 0) y
  have hgrad_all : ∀ s : EuclideanSpace ℝ (Fin 1),
      gradient (fun u ↦ squaredLoss (u.ofLp 0) y) s =
        (s.ofLp 0 - y) • EuclideanSpace.single 0 (1 : ℝ) := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (r - y) ^ 2) (s.ofLp 0 - y) (s.ofLp 0) := by
      simpa using (((hasDerivAt_id (s.ofLp 0)).sub_const y).pow 2).const_mul (1 / 2 : ℝ)
    have hf : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ squaredLoss (u.ofLp 0) y)
        ((s.ofLp 0 - y) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) s := by
      rw [heq]; exact h1.comp_hasFDerivAt s
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
    have hg : HasGradientAt (fun u ↦ squaredLoss (u.ofLp 0) y)
        ((s.ofLp 0 - y) • EuclideanSpace.single 0 (1 : ℝ)) s := by
      rw [hasGradientAt_iff_hasFDerivAt]; refine hf.congr_fderiv ?_
      ext v; simp [EuclideanSpace.inner_single_left]
    exact hg.gradient
  have hop : TauCeti.hessianOperator (fun u ↦ squaredLoss (u.ofLp 0) y) t =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [← TauCeti.fderiv_gradient, funext hgrad_all]
    have hsub := ((EuclideanSpace.proj 0 :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt (x := t)).sub_const y
    refine (hsub.smul_const (EuclideanSpace.single 0 (1 : ℝ))).fderiv.trans ?_
    ext v i; fin_cases i; simp
  ext i j; fin_cases i; fin_cases j
  have hm := congrArg (fun v : Fin 1 → ℝ ↦ v 0)
    (Optimization.hessianMat_mulVec (fun u ↦ squaredLoss (u.ofLp 0) y) t
      (EuclideanSpace.single 0 1))
  rw [hop] at hm; simpa [Matrix.mulVec, dotProduct, PiLp.single_apply] using hm

/-- GNB under squared loss and `y ~ 𝒩(f(θ), 1)` recovers `∇f(θ) ⊙ ∇f(θ)` in expectation. -/
theorem gnb_squaredLoss_gaussian_unbiased {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f θ) (i : Fin d) :
    ∫ y : ℝ, ((gradient (fun z ↦ squaredLoss (f z) y) θ).ofLp i) ^ 2
        ∂(gaussianReal (f θ) 1) =
      ((gradient f θ).ofLp i) ^ 2 := by
  have hgrad : ∀ y : ℝ, gradient (fun z ↦ squaredLoss (f z) y) θ =
      (f θ - y) • gradient f θ := fun y ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (r - y) ^ 2) (f θ - y) (f θ) := by
      simpa using (((hasDerivAt_id (f θ)).sub_const y).pow 2).const_mul (1 / 2 : ℝ)
    have hfg := hd.comp_hasFDerivAt θ hf.hasGradientAt.hasFDerivAt
    have hgr : HasGradientAt (fun z ↦ squaredLoss (f z) y) ((f θ - y) • gradient f θ) θ := by
      rw [hasGradientAt_iff_hasFDerivAt, show (fun z ↦ squaredLoss (f z) y) =
        fun z ↦ (1 / 2 : ℝ) * (f z - y) ^ 2 from funext fun z ↦ squaredLoss_def (f z) y]
      refine hfg.congr_fderiv ?_; ext v; simp
    exact hgr.gradient
  have hsq : ∀ y : ℝ, ((gradient (fun z ↦ squaredLoss (f z) y) θ).ofLp i) ^ 2 =
      (y - f θ) ^ 2 * ((gradient f θ).ofLp i) ^ 2 := fun y ↦ by
    rw [hgrad y, PiLp.smul_apply, smul_eq_mul, mul_pow]; ring
  simp_rw [hsq, integral_mul_const]
  have hvar : ∫ y : ℝ, (y - f θ) ^ 2 ∂(gaussianReal (f θ) 1) = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := f θ) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa using hv
  rw [hvar, one_mul]

/-- Negative log-likelihood loss `(u - y)² / (2 v) + (1 / 2) log(2 π v)` of the univariate Gaussian
model `𝒩(u, v)` at variance `v`. -/
def gaussianNLL (v u y : ℝ) : ℝ :=
  (u - y) ^ 2 / (2 * v) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * v)

/-- Definitional unfolding of `gaussianNLL`. -/
theorem gaussianNLL_def (v u y : ℝ) :
    gaussianNLL v u y = (u - y) ^ 2 / (2 * v) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * v) := by
  rfl

@[simp]
theorem gaussianNLL_self (v u : ℝ) :
    gaussianNLL v u u = (1 / 2 : ℝ) * Real.log (2 * Real.pi * v) := by
  simp [gaussianNLL_def]

/-- Second derivative of `gaussianNLL v` with respect to the mean parameter `u` at nonzero variance
`v : ℝ≥0`: `∇²_u ℓ_NLL(u, y) = v⁻¹ • I_1`. -/
theorem hessianMat_gaussianNLL {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) (t : EuclideanSpace ℝ (Fin 1)) :
    Optimization.hessianMat
        (fun u : EuclideanSpace ℝ (Fin 1) ↦ gaussianNLL v (u.ofLp 0) y) t =
      (v : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  let c : ℝ := (1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ))
  have heq : (fun u : EuclideanSpace ℝ (Fin 1) ↦ gaussianNLL v (u.ofLp 0) y) =
      fun u ↦ (v : ℝ)⁻¹ * squaredLoss (u.ofLp 0) y + c := funext fun u ↦ by
    rw [gaussianNLL_def, squaredLoss_def]; dsimp [c]; field_simp [hv_ne]
  have hgrad_sq : ∀ s : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (fun u ↦ squaredLoss (u.ofLp 0) y)
        ((s.ofLp 0 - y) • EuclideanSpace.single 0 (1 : ℝ)) s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (r - y) ^ 2) (s.ofLp 0 - y) (s.ofLp 0) := by
      simpa using (((hasDerivAt_id (s.ofLp 0)).sub_const y).pow 2).const_mul (1 / 2 : ℝ)
    have hf : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ squaredLoss (u.ofLp 0) y)
        ((s.ofLp 0 - y) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) s := by
      rw [show (fun u : EuclideanSpace ℝ (Fin 1) ↦ squaredLoss (u.ofLp 0) y) =
        (fun r : ℝ ↦ (1 / 2 : ℝ) * (r - y) ^ 2) ∘
          (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) from
        funext fun u ↦ squaredLoss_def (u.ofLp 0) y]
      exact h1.comp_hasFDerivAt s
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]; refine hf.congr_fderiv ?_
    ext w; simp [EuclideanSpace.inner_single_left]
  have hgrad_all : ∀ s : EuclideanSpace ℝ (Fin 1),
      gradient (fun u ↦ gaussianNLL v (u.ofLp 0) y) s =
        ((v : ℝ)⁻¹ * (s.ofLp 0 - y)) • EuclideanSpace.single 0 (1 : ℝ) := fun s ↦ by
    rw [heq]
    have hg : HasGradientAt (fun u : EuclideanSpace ℝ (Fin 1) ↦
        (v : ℝ)⁻¹ * squaredLoss (u.ofLp 0) y + c)
        (((v : ℝ)⁻¹ * (s.ofLp 0 - y)) • EuclideanSpace.single 0 (1 : ℝ)) s := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hfd := (((hgrad_sq s).hasFDerivAt).const_mul (v : ℝ)⁻¹).add_const c
      refine hfd.congr_fderiv ?_; ext w; simp [EuclideanSpace.inner_single_left, mul_assoc]
    exact hg.gradient
  have hop : TauCeti.hessianOperator (fun u ↦ gaussianNLL v (u.ofLp 0) y) t =
      (v : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [← TauCeti.fderiv_gradient, funext hgrad_all]
    have hsub := (((EuclideanSpace.proj 0 :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt (x := t)).sub_const y).const_mul (v : ℝ)⁻¹
    refine (hsub.smul_const (EuclideanSpace.single 0 (1 : ℝ))).fderiv.trans ?_
    ext w i; fin_cases i; simp
  ext i j; fin_cases i; fin_cases j
  have hm := congrArg (fun w : Fin 1 → ℝ ↦ w 0)
    (Optimization.hessianMat_mulVec (fun u ↦ gaussianNLL v (u.ofLp 0) y) t
      (EuclideanSpace.single 0 1))
  rw [hop] at hm; simpa [Matrix.mulVec, dotProduct, PiLp.single_apply] using hm

/-- Under the Gaussian probabilistic model `y ~ 𝒩(f(θ), v)` with nonzero variance `v : ℝ≥0`, the
GNB estimator on `gaussianNLL v` has expectation `v⁻¹ * (∇f(θ)_i)²` (matching the Gaussian-NLL
Gauss–Newton diagonal `v⁻¹ • J_θ f · J_θ fᵀ`), and rescaling by `v` (since
`squaredLoss = v * gaussianNLL - const`) recovers `(∇f(θ)_i)²` for every `v ≠ 0`. -/
theorem gnb_gaussianNLL_unbiased {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f θ) (i : Fin d) :
    (∫ y : ℝ, ((gradient (fun z ↦ gaussianNLL v (f z) y) θ).ofLp i) ^ 2
        ∂(gaussianReal (f θ) v) =
      (v : ℝ)⁻¹ * ((gradient f θ).ofLp i) ^ 2) ∧
    ((v : ℝ) * ∫ y : ℝ, ((gradient (fun z ↦ gaussianNLL v (f z) y) θ).ofLp i) ^ 2
        ∂(gaussianReal (f θ) v) =
      ((gradient f θ).ofLp i) ^ 2) := by
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  let c : ℝ := (1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ))
  have hgrad : ∀ y : ℝ, gradient (fun z ↦ gaussianNLL v (f z) y) θ =
      ((v : ℝ)⁻¹ * (f θ - y)) • gradient f θ := fun y ↦ by
    have hd0 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (r - y) ^ 2) (f θ - y) (f θ) := by
      simpa using (((hasDerivAt_id (f θ)).sub_const y).pow 2).const_mul (1 / 2 : ℝ)
    have hd := (hd0.const_mul (v : ℝ)⁻¹).add_const c
    have hfg := hd.comp_hasFDerivAt θ hf.hasGradientAt.hasFDerivAt
    have hgr : HasGradientAt (fun z ↦ gaussianNLL v (f z) y)
        (((v : ℝ)⁻¹ * (f θ - y)) • gradient f θ) θ := by
      rw [hasGradientAt_iff_hasFDerivAt, show (fun z ↦ gaussianNLL v (f z) y) =
        fun z ↦ (v : ℝ)⁻¹ * ((1 / 2 : ℝ) * (f z - y) ^ 2) + c from funext fun z ↦ by
          rw [gaussianNLL_def]; dsimp [c]; field_simp [hv_ne]]
      refine hfg.congr_fderiv ?_; ext w; simp [mul_assoc]
    exact hgr.gradient
  have hsq : ∀ y : ℝ, ((gradient (fun z ↦ gaussianNLL v (f z) y) θ).ofLp i) ^ 2 =
      (y - f θ) ^ 2 * (((v : ℝ) ^ 2)⁻¹ * ((gradient f θ).ofLp i) ^ 2) := fun y ↦ by
    rw [hgrad y, PiLp.smul_apply, smul_eq_mul, mul_pow]; field_simp [hv_ne]; ring
  have hvar : ∫ y : ℝ, (y - f θ) ^ 2 ∂(gaussianReal (f θ) v) = (v : ℝ) := by
    have hvv := variance_fun_id_gaussianReal (μ := f θ) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvv
    simpa using hvv
  have hint : ∫ y : ℝ, ((gradient (fun z ↦ gaussianNLL v (f z) y) θ).ofLp i) ^ 2
      ∂(gaussianReal (f θ) v) = (v : ℝ)⁻¹ * ((gradient f θ).ofLp i) ^ 2 := by
    simp_rw [hsq, integral_mul_const]
    rw [hvar]; field_simp [hv_ne]
  exact ⟨hint, by rw [hint, ← mul_assoc, mul_inv_cancel₀ hv_ne, one_mul]⟩

end MiniBatchAndSquaredLoss

end Papers.arxiv_2305_14342
