module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Federica Ferrarese, Claudia
   Totzeck, "Kinetic based optimization enhanced by genetic dynamics", arXiv:2306.09199 (v2),
   https://arxiv.org/abs/2306.09199v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09199.QuasiInvariantFollower
public import Papers.arxiv_2306_09199.MeanField
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Chi.Gaussian
public import TauCeti.Probability.Distributions.Chi.Moments

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian Boltzmann Limit, Weak-to-Strong PDE Bridge, and KBO-to-CBO Limit
Section 3 (`\ref{eq:boltz_lin}`–`\ref{eq:boltz_strong_lead_foll}`) and Figure 1 Arrow 2
(`KBO → Mean field CBO` as `ε → 0⁺`) of Albi–Ferrarese–Totzeck (`arXiv:2306.09199v2`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2306_09199

private noncomputable def diffCol {d : ℕ} (kind : DiffusionKind)
    (xHat x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp)

private noncomputable def hessTrace {d : ℕ} (kind : DiffusionKind)
    (xHat x : EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fderiv ℝ φ) x (diffCol kind xHat x i) (diffCol kind xHat x i)

private lemma norm_single_le_one {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by simp [PiLp.norm_single]

private lemma norm_sub_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have := norm_sub_le a b; nlinarith [norm_nonneg (a - b), sq_nonneg (‖a‖ - ‖b‖)]

private lemma abs_clm2_single_le {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (i j : Fin d) :
    |B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤ ‖B‖ :=
  ((Real.norm_eq_abs _).symm.trans_le ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_single_le_one j)))).trans
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_single_le_one i)))

private lemma stdGaussian_map_neg (d : ℕ) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map Neg.neg =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  simpa using ProbabilityTheory.stdGaussian_map
    (LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))

private lemma integrable_norm_pow_stdGaussian (d n : ℕ) : Integrable
    (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ n)
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have h := TauCeti.Probability.integrable_pow_chiMeasure
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) 1 n
  rwa [← TauCeti.Probability.stdGaussian_map_norm (EuclideanSpace ℝ (Fin d)),
    integrable_map_measure (by fun_prop) (by fun_prop)] at h

private lemma integral_coord_mul_stdGaussian {d : ℕ} (i j : Fin d) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ i * ξ j)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
    ∫ ξ : EuclideanSpace ℝ (Fin d), ξ i * ξ j
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) =
      if i = j then 1 else 0 := by
  let E := EuclideanSpace ℝ (Fin d); let μ := ProbabilityTheory.stdGaussian E
  have hLp (k : Fin d) : MemLp (fun ξ : E ↦ ξ k) 2 μ :=
    ProbabilityTheory.IsGaussian.memLp_dual μ (EuclideanSpace.proj k) 2 (by simp)
  refine ⟨(hLp i).integrable_mul (hLp j), ?_⟩
  have h0 (k : Fin d) : ∫ ξ : E, ξ k ∂μ = 0 :=
    ProbabilityTheory.integral_strongDual_stdGaussian (EuclideanSpace.proj k)
  have hcov : ProbabilityTheory.covariance (fun ξ : E ↦ ξ i) (fun ξ : E ↦ ξ j) μ =
      ∫ ξ : E, ξ i * ξ j ∂μ := by
    rw [ProbabilityTheory.covariance_eq_sub (hLp i) (hLp j)]
    change ∫ ξ : E, ξ i * ξ j ∂μ - (∫ ξ : E, ξ i ∂μ) * ∫ ξ : E, ξ j ∂μ = _
    rw [h0 i, h0 j, mul_zero, sub_zero]
  have hmv := ProbabilityTheory.covariance_eval_multivariateGaussian
    (μ := (0 : E)) (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)) i j
  rw [ProbabilityTheory.multivariateGaussian_zero_one] at hmv; rw [← hcov, hmv, Matrix.one_apply]

private lemma diffusionMatrix_mulVec_eq_sum {d : ℕ} (kind : DiffusionKind)
    (y ξ : EuclideanSpace ℝ (Fin d)) : WithLp.toLp 2 (diffusionMatrix kind y *ᵥ ξ.ofLp) =
      ∑ i : Fin d, ξ i • WithLp.toLp 2 (diffusionMatrix kind y *ᵥ
        (EuclideanSpace.single i (1 : ℝ)).ofLp) := by
  ext k
  have hsum : (∑ i : Fin d, ξ i • WithLp.toLp 2 (diffusionMatrix kind y *ᵥ
      (EuclideanSpace.single i (1 : ℝ)).ofLp)) k = ∑ i : Fin d, ξ i *
      (diffusionMatrix kind y *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) k := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, ih]
  rw [hsum]; change (diffusionMatrix kind y *ᵥ ξ.ofLp) k = _
  simp only [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [EuclideanSpace.single, mul_comm]
  · intro j _ hji; simp [PiLp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private noncomputable def abstractStep {d : ℕ} (kind : DiffusionKind)
    (xHat x xStar ξ : EuclideanSpace ℝ (Fin d)) (a b : ℝ) : EuclideanSpace ℝ (Fin d) :=
  x + a • (xStar - x) + b • WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ ξ.ofLp)

private noncomputable def abstractWeakCollision {d : ℕ} {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (kind : DiffusionKind) (η a b : ℝ) (xHat : EuclideanSpace ℝ (Fin d))
    (xOf xStarOf : X → EuclideanSpace ℝ (Fin d)) (w : X → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  η * ∫ z : X, (φ (abstractStep kind xHat (xOf z) (xStarOf z) ξ a b) - φ (xOf z)) * w z ∂ν

private noncomputable def scaledWC {d : ℕ} {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (kind : DiffusionKind) (xHat : EuclideanSpace ℝ (Fin d))
    (xOf xStarOf : X → EuclideanSpace ℝ (Fin d)) (w : X → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c₁ c₂ ε : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  abstractWeakCollision ν kind ε⁻¹ (c₁ * ε) (c₂ * Real.sqrt ε) xHat xOf xStarOf w φ ξ

private lemma norm_abstract_integrand_le {d : ℕ} (kind : DiffusionKind)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (hφ₁ : Differentiable ℝ φ)
    (hbound₁ : ∀ z, ‖fderiv ℝ φ z‖ ≤ M₁) (a b : ℝ) (xHat ξ x xStar : EuclideanSpace ℝ (Fin d))
    {w : ℝ} (hw : 0 ≤ w) : ‖(φ (abstractStep kind xHat x xStar ξ a b) - φ x) * w‖ ≤
      (M₁ * |a| * (‖x‖ + ‖xStar‖)) * w + (M₁ * |b| * (‖xHat‖ + ‖x‖)) * w * ‖ξ‖ := by
  have hM₁ : 0 ≤ M₁ := (norm_nonneg (fderiv ℝ φ 0)).trans (hbound₁ 0)
  have hmv : |φ (abstractStep kind xHat x xStar ξ a b) - φ x| ≤
      M₁ * ‖abstractStep kind xHat x xStar ξ a b - x‖ := by
    simpa using norm_sub_le_of_norm_fderiv_le hφ₁ hbound₁ x (abstractStep kind xHat x xStar ξ a b)
  have hstep : ‖abstractStep kind xHat x xStar ξ a b - x‖ ≤
      |a| * (‖x‖ + ‖xStar‖) + |b| * (‖xHat‖ + ‖x‖) * ‖ξ‖ := by
    rw [abstractStep, add_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left ((norm_sub_le xStar x).trans_eq (add_comm _ _))
      (abs_nonneg _)) ((mul_le_mul_of_nonneg_left ((norm_diffusionMatrix_mulVec_le kind _ ξ).trans
      (mul_le_mul_of_nonneg_right (norm_sub_le xHat x) (norm_nonneg ξ))) (abs_nonneg _)).trans_eq
      (by ring))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  linarith [mul_le_mul_of_nonneg_right (hmv.trans (mul_le_mul_of_nonneg_left hstep hM₁)) hw]

section AbstractEngine
variable {d : ℕ} {X : Type*} [MeasurableSpace X] {ν : Measure X} (kind : DiffusionKind)
  {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M₂ : ℝ} (hφ₁ : Differentiable ℝ φ)
  (hφ₂ : Differentiable ℝ (fderiv ℝ φ)) (hcont₂ : Continuous (fderiv ℝ (fderiv ℝ φ)))
  (hbound₁ : ∀ z, ‖fderiv ℝ φ z‖ ≤ M₁) (hbound₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂)
  (xHat : EuclideanSpace ℝ (Fin d)) {xOf xStarOf : X → EuclideanSpace ℝ (Fin d)} {w : X → ℝ}
  (hx_m : Measurable xOf) (hxs_m : Measurable xStarOf) (hw_nn : ∀ z, 0 ≤ w z)
  (hw_int : Integrable w ν) (hxm1 : Integrable (fun z ↦ ‖xOf z‖ * w z) ν)
  (hxsm1 : Integrable (fun z ↦ ‖xStarOf z‖ * w z) ν)
  (hxm2 : Integrable (fun z ↦ ‖xOf z‖ ^ 2 * w z) ν)
  (hxsm2 : Integrable (fun z ↦ ‖xStarOf z‖ ^ 2 * w z) ν)

include hφ₁ hbound₁ hx_m hxs_m hw_nn hw_int hxm1 hxsm1 in
private lemma integrable_abstract_collision (a b : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : Integrable
    (fun z : X ↦ (φ (abstractStep kind xHat (xOf z) (xStarOf z) ξ a b) - φ (xOf z)) * w z) ν := by
  let E := EuclideanSpace ℝ (Fin d); let A := M₁ * |a|; let B := M₁ * |b| * ‖ξ‖
  have hsc : Continuous (fun p : E × E ↦ abstractStep kind xHat p.1 p.2 ξ a b) :=
    (continuous_fst.add ((continuous_snd.sub continuous_fst).const_smul a)).add
      (((continuous_diffusionMatrix_mulVec kind xHat ξ).comp continuous_fst).const_smul b)
  exact (((hw_int.const_mul (B * ‖xHat‖)).add (hxm1.const_mul (A + B))).add
    (hxsm1.const_mul A)).mono' ((((hφ₁.continuous.comp hsc).aestronglyMeasurable.comp_measurable
      (hx_m.prodMk hxs_m)).sub (hφ₁.continuous.aestronglyMeasurable.comp_measurable hx_m)).mul
      hw_int.aestronglyMeasurable) (ae_of_all _ fun z ↦ (norm_abstract_integrand_le kind hφ₁
      hbound₁ a b xHat ξ (xOf z) (xStarOf z) (hw_nn z)).trans_eq
      (by dsimp [Pi.add_apply, A, B]; ring))

include hφ₁ hbound₁ hx_m hxs_m hw_nn hw_int hxm1 hxsm1 in
private lemma continuous_abstractWeakCollision (η a b : ℝ) : Continuous (fun ξ : EuclideanSpace ℝ
    (Fin d) ↦ abstractWeakCollision ν kind η a b xHat xOf xStarOf w φ ξ) := by
  have hM₁ : 0 ≤ M₁ := (norm_nonneg (fderiv ℝ φ 0)).trans (hbound₁ 0)
  rw [continuous_iff_continuousAt]; intro ξ₀; let A := M₁ * |a|; let B := M₁ * |b| * (‖ξ₀‖ + 1)
  have hcn (y : EuclideanSpace ℝ (Fin d)) : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (diffusionMatrix kind y *ᵥ ξ.ofLp)) := by
    have hc (s : Finset (Fin d)) : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ s, ξ i •
        WithLp.toLp 2 (diffusionMatrix kind y *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp)) := by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact ((EuclideanSpace.proj i).continuous.smul continuous_const).add ih
    rw [show (fun ξ : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (diffusionMatrix kind y *ᵥ ξ.ofLp))
        = _ from funext (diffusionMatrix_mulVec_eq_sum kind y)]; exact hc Finset.univ
  refine continuousAt_const.mul (continuousAt_of_dominated (Eventually.of_forall fun ξ ↦
      (integrable_abstract_collision kind hφ₁ hbound₁ xHat hx_m hxs_m hw_nn hw_int hxm1 hxsm1
        a b ξ).aestronglyMeasurable) ?_
      (((hw_int.const_mul (B * ‖xHat‖)).add (hxm1.const_mul (A + B))).add
        (hxsm1.const_mul A)) (ae_of_all _ fun z ↦ ?_))
  · filter_upwards [Metric.ball_mem_nhds ξ₀ zero_lt_one] with ξ hξ; refine ae_of_all _ fun z ↦ ?_
    have hξn : ‖ξ‖ ≤ ‖ξ₀‖ + 1 := by
      have := norm_sub_norm_le ξ ξ₀; linarith [mem_ball_iff_norm.mp hξ]
    exact (norm_abstract_integrand_le kind hφ₁ hbound₁ a b xHat ξ (xOf z) (xStarOf z)
      (hw_nn z)).trans (le_of_le_of_eq (add_le_add_right (mul_le_mul_of_nonneg_left hξn
        (mul_nonneg (by positivity) (hw_nn z))) _) (by dsimp only [Pi.add_apply, A, B]; ring))
  · exact (((hφ₁.continuous.comp (continuous_const.add ((continuous_const (y := b)).smul
      (hcn (xHat - xOf z))))).sub continuous_const).mul_const _).continuousAt

include hcont₂ hbound₂ hx_m hw_nn hw_int hxm2 in
private lemma integrable_abstract_hessian_ij (i j : Fin d) : Integrable (fun z : X ↦
    fderiv ℝ (fderiv ℝ φ) (xOf z) (diffCol kind xHat (xOf z) i)
      (diffCol kind xHat (xOf z) j) * w z) ν := by
  have hM₂ : 0 ≤ M₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (hbound₂ 0)
  have hc (k : Fin d) := continuous_diffusionMatrix_mulVec kind xHat (EuclideanSpace.single k 1)
  refine ((hw_int.const_mul (2 * M₂ * ‖xHat‖ ^ 2)).add (hxm2.const_mul (2 * M₂))).mono'
    (((((hcont₂.clm_apply (hc i)).clm_apply (hc j)).aestronglyMeasurable).comp_measurable
      hx_m).mul hw_int.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  have hnc (k : Fin d) : ‖diffCol kind xHat (xOf z) k‖ ≤ ‖xHat - xOf z‖ :=
    (norm_diffusionMatrix_mulVec_le kind _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_single_le_one k))
  have hop : ‖fderiv ℝ (fderiv ℝ φ) (xOf z) (diffCol kind xHat (xOf z) i)
      (diffCol kind xHat (xOf z) j)‖ ≤ M₂ * ‖xHat - xOf z‖ ^ 2 :=
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hbound₂ _) (norm_nonneg _))) (norm_nonneg _))).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left (hnc i) hM₂) (hnc j) (norm_nonneg _)
        (by positivity)).trans_eq (by ring))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn z)]
  exact (mul_le_mul_of_nonneg_right (((Real.norm_eq_abs _).symm.trans_le hop).trans
    (mul_le_mul_of_nonneg_left (norm_sub_sq_le xHat (xOf z)) hM₂)) (hw_nn z)).trans_eq
    (by dsimp only [Pi.add_apply]; ring)

include hcont₂ hbound₂ hx_m hw_nn hw_int hxm2 in
private lemma sum_diag_hessian_eq : (∑ i : Fin d, ∫ z : X, fderiv ℝ (fderiv ℝ φ) (xOf z)
      (diffCol kind xHat (xOf z) i) (diffCol kind xHat (xOf z) i) * w z ∂ν) =
    ∫ z : X, hessTrace kind xHat (xOf z) φ * w z ∂ν := by
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_abstract_hessian_ij kind hcont₂ hbound₂ xHat hx_m hw_nn hw_int hxm2 i i]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [hessTrace]; rw [Finset.sum_mul])

include hφ₁ hφ₂ hcont₂ hbound₁ hbound₂ hx_m hxs_m hw_nn hw_int hxm1 hxsm1 hxm2 hxsm2 in
private lemma symm_abstract_slice_bound_and_limit (c₁ c₂ : ℝ) : ∃ K₀ K₁ : ℝ,
    (∀ ξ : EuclideanSpace ℝ (Fin d), ∀ ε ∈ Ioo (0 : ℝ) 1,
      ‖(1 / 2 : ℝ) * (scaledWC ν kind xHat xOf xStarOf w φ c₁ c₂ ε ξ +
        scaledWC ν kind xHat xOf xStarOf w φ c₁ c₂ ε (-ξ))‖ ≤ K₀ + K₁ * ‖ξ‖ ^ 2) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin d), Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * (scaledWC ν kind xHat xOf
        xStarOf w φ c₁ c₂ ε ξ + scaledWC ν kind xHat xOf xStarOf w φ c₁ c₂ ε (-ξ))) (𝓝[>] 0)
      (𝓝 (c₁ * ∫ z : X, fderiv ℝ φ (xOf z) (xStarOf z - xOf z) * w z ∂ν + (c₂ ^ 2 / 2) *
        ∑ i : Fin d, ∑ j : Fin d, (ξ i * ξ j) * ∫ z : X, fderiv ℝ (fderiv ℝ φ) (xOf z)
          (diffCol kind xHat (xOf z) i) (diffCol kind xHat (xOf z) j) * w z ∂ν))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let D : E → E → E := fun x ξ ↦ WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ ξ.ofLp)
  have hM₁ : 0 ≤ M₁ := (norm_nonneg (fderiv ℝ φ 0)).trans (hbound₁ 0)
  have hM₂ : 0 ≤ M₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (hbound₂ 0)
  let C₀ := M₁ * |c₁|; let C₁ := 4 * M₂ * c₁ ^ 2; let C₂ := 4 * M₂ * c₂ ^ 2
  let b₀ : X → ℝ := fun z ↦
    (C₀ * (‖xOf z‖ + ‖xStarOf z‖) + C₁ * (‖xOf z‖ ^ 2 + ‖xStarOf z‖ ^ 2)) * w z
  let b₁ : X → ℝ := fun z ↦ C₂ * (‖xHat‖ ^ 2 + ‖xOf z‖ ^ 2) * w z
  have hb0 : Integrable b₀ ν := (((hxm1.const_mul C₀).add (hxsm1.const_mul C₀)).add
    (hxm2.const_mul C₁)).add (hxsm2.const_mul C₁) |>.congr
      (ae_of_all _ fun z ↦ by dsimp only [b₀, Pi.add_apply]; ring)
  have hb1 : Integrable b₁ ν := ((hw_int.const_mul (C₂ * ‖xHat‖ ^ 2)).add
    (hxm2.const_mul C₂)).congr (ae_of_all _ fun z ↦ by dsimp only [b₁, Pi.add_apply]; ring)
  let F : ℝ → E → X → ℝ := fun ε ξ z ↦ (1 / 2 : ℝ) * (ε⁻¹ * (φ (abstractStep kind xHat (xOf z)
    (xStarOf z) ξ (c₁ * ε) (c₂ * Real.sqrt ε)) - φ (xOf z)) + ε⁻¹ * (φ (abstractStep kind xHat
    (xOf z) (xStarOf z) (-ξ) (c₁ * ε) (c₂ * Real.sqrt ε)) - φ (xOf z))) * w z
  have hint_c (ε : ℝ) (ξ' : E) := integrable_abstract_collision kind hφ₁ hbound₁ xHat hx_m hxs_m
    hw_nn hw_int hxm1 hxsm1 (c₁ * ε) (c₂ * Real.sqrt ε) ξ'
  have hint_F (ε : ℝ) (ξ : E) : Integrable (F ε ξ) ν :=
    ((((hint_c ε ξ).const_mul ε⁻¹).add ((hint_c ε (-ξ)).const_mul ε⁻¹)).const_mul
      (1 / 2 : ℝ)).congr (ae_of_all _ fun z ↦ by dsimp only [Pi.add_apply, F]; ring)
  have hS_rew (ε : ℝ) (ξ : E) : (1 / 2 : ℝ) * (scaledWC ν kind xHat xOf xStarOf w φ c₁ c₂ ε ξ +
      scaledWC ν kind xHat xOf xStarOf w φ c₁ c₂ ε (-ξ)) = ∫ z : X, F ε ξ z ∂ν := by
    dsimp only [scaledWC, abstractWeakCollision]; rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint_c ε ξ).const_mul _) ((hint_c ε (-ξ)).const_mul _), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [F]; ring)
  have hF_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (ξ : E) (z : X) :
      ‖F ε ξ z‖ ≤ b₀ z + ‖ξ‖ ^ 2 * b₁ z := by
    let u := c₁ • (xStarOf z - xOf z); let v := c₂ • D (xOf z) ξ
    have hsp : abstractStep kind xHat (xOf z) (xStarOf z) ξ (c₁ * ε) (c₂ * Real.sqrt ε) =
        xOf z + ε • u + Real.sqrt ε • v := by
      simp only [abstractStep, u, v, D, mul_comm c₁ ε, mul_comm c₂ (Real.sqrt ε), mul_smul]
    have hsm : abstractStep kind xHat (xOf z) (xStarOf z) (-ξ) (c₁ * ε) (c₂ * Real.sqrt ε) =
        xOf z + ε • u - Real.sqrt ε • v := by
      have hn : WithLp.toLp 2 (diffusionMatrix kind (xHat - xOf z) *ᵥ (-ξ).ofLp) =
          -D (xOf z) ξ := by
        dsimp only [D]; rw [WithLp.ofLp_neg, Matrix.mulVec_neg, WithLp.toLp_neg]
      simp only [abstractStep, hn, smul_neg, u, v, mul_comm c₁ ε, mul_comm c₂ (Real.sqrt ε),
        mul_smul, ← sub_eq_add_neg]
    have hun : ‖u‖ ≤ |c₁| * (‖xOf z‖ + ‖xStarOf z‖) := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans_eq (add_comm _ _)) (abs_nonneg _)
    have hus : ‖u‖ ^ 2 ≤ 2 * c₁ ^ 2 * (‖xOf z‖ ^ 2 + ‖xStarOf z‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact (mul_le_mul_of_nonneg_left (norm_sub_sq_le _ _) (sq_nonneg _)).trans_eq (by ring)
    have hvs : ‖v‖ ^ 2 ≤ 2 * c₂ ^ 2 * ‖ξ‖ ^ 2 * (‖xHat‖ ^ 2 + ‖xOf z‖ ^ 2) := by
      have h3 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_diffusionMatrix_mulVec_le kind (xHat - xOf z) ξ) 2
      rw [mul_pow] at h3; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right
        (norm_sub_sq_le xHat (xOf z)) (sq_nonneg _))) (sq_nonneg _)).trans_eq (by ring)
    dsimp only [F]; rw [hsp, hsm, norm_mul, Real.norm_eq_abs (w z), abs_of_nonneg (hw_nn z)]
    have hpre := (norm_symm_follower_increment_le hφ₁ hφ₂ hbound₁ hbound₂ hε0 hε1 (xOf z) u
      v).trans (add_le_add (mul_le_mul_of_nonneg_left hun hM₁) (mul_le_mul_of_nonneg_left
      (add_le_add hus hvs) (by positivity)))
    exact (mul_le_mul_of_nonneg_right hpre (hw_nn z)).trans_eq (by dsimp [b₀, b₁, C₀, C₁, C₂]; ring)
  refine ⟨∫ z : X, b₀ z ∂ν, ∫ z : X, b₁ z ∂ν, fun ξ ε ⟨hε0, hε1⟩ ↦ ?_, fun ξ ↦ ?_⟩
  · rw [hS_rew ε ξ]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (hint_F ε ξ).norm
      (hb0.add (hb1.const_mul _)) (hF_le hε0 hε1 ξ)).trans_eq ?_)
    change ∫ z : X, b₀ z + ‖ξ‖ ^ 2 * b₁ z ∂ν = _
    rw [integral_add hb0 (hb1.const_mul _), integral_const_mul]; ring
  · simp_rw [hS_rew _ ξ]
    have hdrift : Integrable (fun z : X ↦ fderiv ℝ φ (xOf z) (xStarOf z - xOf z) * w z) ν := by
      refine ((hxm1.const_mul M₁).add (hxsm1.const_mul M₁)).mono'
        ((((hφ₂.continuous.comp continuous_fst).clm_apply
          (continuous_snd.sub continuous_fst)).aestronglyMeasurable.comp_measurable
          (hx_m.prodMk hxs_m)).mul hw_int.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn z)]
      have hfd : |fderiv ℝ φ (xOf z) (xStarOf z - xOf z)| ≤ M₁ * (‖xStarOf z‖ + ‖xOf z‖) :=
        ((Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm _ _)).trans
          (mul_le_mul (hbound₁ _) (norm_sub_le _ _) (norm_nonneg _) hM₁)
      exact (mul_le_mul_of_nonneg_right hfd (hw_nn z)).trans_eq (by dsimp only [Pi.add_apply]; ring)
    have hij := integrable_abstract_hessian_ij kind hcont₂ hbound₂ xHat hx_m hw_nn hw_int hxm2
    have hq (z : X) : fderiv ℝ (fderiv ℝ φ) (xOf z) (D (xOf z) ξ) (D (xOf z) ξ) * w z =
        ∑ i : Fin d, ∑ j : Fin d, (ξ i * ξ j) * (fderiv ℝ (fderiv ℝ φ) (xOf z)
          (diffCol kind xHat (xOf z) i) (diffCol kind xHat (xOf z) j) * w z) := by
      dsimp only [D]; rw [diffusionMatrix_mulVec_eq_sum kind (xHat - xOf z) ξ]
      conv_lhs => arg 1; arg 1; rw [map_sum]
      rw [sum_apply]; simp_rw [map_smul, smul_apply, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [diffCol]; ring
    have hint_row (i : Fin d) :=
      integrable_finsetSum Finset.univ fun j _ ↦ ((hij i j).const_mul (ξ i * ξ j))
    have hquad_int : Integrable (fun z ↦ fderiv ℝ (fderiv ℝ φ) (xOf z) (D (xOf z) ξ)
        (D (xOf z) ξ) * w z) ν := by
      simp_rw [hq]; exact integrable_finsetSum Finset.univ fun i _ ↦ hint_row i
    have hquad_sum : ∫ z : X, fderiv ℝ (fderiv ℝ φ) (xOf z) (D (xOf z) ξ) (D (xOf z) ξ) * w z ∂ν
        = ∑ i : Fin d, ∑ j : Fin d, (ξ i * ξ j) * ∫ z : X, fderiv ℝ (fderiv ℝ φ) (xOf z)
          (diffCol kind xHat (xOf z) i) (diffCol kind xHat (xOf z) j) * w z ∂ν := by
      simp_rw [hq, integral_finsetSum Finset.univ fun i _ ↦ hint_row i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦ (hij i j).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    have hdct : Tendsto (fun ε ↦ ∫ z : X, F ε ξ z ∂ν) (𝓝[>] 0)
        (𝓝 (∫ z : X, (c₁ * fderiv ℝ φ (xOf z) (xStarOf z - xOf z) +
          (c₂ ^ 2 / 2) * fderiv ℝ (fderiv ℝ φ) (xOf z) (D (xOf z) ξ) (D (xOf z) ξ)) * w z ∂ν)) :=
      tendsto_integral_filter_of_dominated_convergence (fun z ↦ b₀ z + ‖ξ‖ ^ 2 * b₁ z)
        (Eventually.of_forall fun ε ↦ (hint_F ε ξ).aestronglyMeasurable)
        (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
            exact ae_of_all _ fun z ↦ hF_le hε0 hε1 ξ z)
        (hb0.add (hb1.const_mul _)) (ae_of_all _ fun z ↦ ?_)
    · rw [show (fun z : X ↦ (c₁ * fderiv ℝ φ (xOf z) (xStarOf z - xOf z) + (c₂ ^ 2 / 2) *
            fderiv ℝ (fderiv ℝ φ) (xOf z) (D (xOf z) ξ) (D (xOf z) ξ)) * w z) = fun z ↦
          c₁ * (fderiv ℝ φ (xOf z) (xStarOf z - xOf z) * w z) + (c₂ ^ 2 / 2) *
            (fderiv ℝ (fderiv ℝ φ) (xOf z) (D (xOf z) ξ) (D (xOf z) ξ) * w z) from
        funext fun z ↦ by ring, integral_add (hdrift.const_mul _) (hquad_int.const_mul _),
        integral_const_mul, integral_const_mul, hquad_sum] at hdct; exact hdct
    · have hpt := tendsto_quasiInvariant_follower_symm_pointwise kind hφ₁ hφ₂ hcont₂ zero_lt_one
        c₁ 0 c₂ xHat (xOf z) (xStarOf z) ξ
      simp only [div_one, Real.sqrt_one, mul_one, gkboBinaryStep_follower_leader] at hpt
      simpa only [F, D, abstractStep, mul_assoc] using (hpt.mul_const (w z))

include hφ₁ hφ₂ hcont₂ hbound₁ hbound₂ hx_m hxs_m hw_nn hw_int hxm1 hxsm1 hxm2 hxsm2 in
private lemma tendsto_abstractWeakCollision_gaussian (c₁ c₂ : ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ ξ : EuclideanSpace ℝ (Fin d),
        abstractWeakCollision ν kind ε⁻¹ (c₁ * ε) (c₂ * Real.sqrt ε) xHat xOf xStarOf w φ ξ
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))) (𝓝[>] 0)
      (𝓝 (c₁ * ∫ z : X, fderiv ℝ φ (xOf z) (xStarOf z - xOf z) * w z ∂ν +
        (c₂ ^ 2 / 2) * ∫ z : X, hessTrace kind xHat (xOf z) φ * w z ∂ν)) := by
  let E := EuclideanSpace ℝ (Fin d); let μ := ProbabilityTheory.stdGaussian E
  let W := scaledWC ν kind xHat xOf xStarOf w φ c₁ c₂
  let S : ℝ → E → ℝ := fun ε ξ ↦ (1 / 2 : ℝ) * (W ε ξ + W ε (-ξ))
  have hW_int (ε : ℝ) : Integrable (W ε) μ := by
    let A := M₁ * |c₁ * ε|; let B := M₁ * |c₂ * Real.sqrt ε|
    have h1 : Integrable (fun z : X ↦ (A * (‖xOf z‖ + ‖xStarOf z‖)) * w z) ν :=
      ((hxm1.const_mul A).add (hxsm1.const_mul A)).congr
        (ae_of_all _ fun z ↦ by dsimp only [Pi.add_apply]; ring)
    have h2 : Integrable (fun z : X ↦ (B * (‖xHat‖ + ‖xOf z‖)) * w z) ν :=
      ((hw_int.const_mul (B * ‖xHat‖)).add (hxm1.const_mul B)).congr
        (ae_of_all _ fun z ↦ by dsimp only [Pi.add_apply]; ring)
    have hn1 : Integrable (fun ξ : E ↦ ‖ξ‖) μ := by
      simpa only [pow_one] using integrable_norm_pow_stdGaussian d 1
    refine ((integrable_const (|ε⁻¹| * ∫ z, (A * (‖xOf z‖ + ‖xStarOf z‖)) * w z ∂ν)).add
      (hn1.const_mul (|ε⁻¹| * ∫ z, (B * (‖xHat‖ + ‖xOf z‖)) * w z ∂ν))).mono'
      (continuous_abstractWeakCollision kind hφ₁ hbound₁ xHat hx_m hxs_m hw_nn hw_int hxm1 hxsm1
        ε⁻¹ (c₁ * ε) (c₂ * Real.sqrt ε)).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [W, scaledWC, abstractWeakCollision]; rw [norm_mul, Real.norm_eq_abs]
    have hle : ‖∫ z : X, (φ (abstractStep kind xHat (xOf z) (xStarOf z) ξ (c₁ * ε)
          (c₂ * Real.sqrt ε)) - φ (xOf z)) * w z ∂ν‖ ≤ (∫ z : X, (A * (‖xOf z‖ + ‖xStarOf z‖)) *
          w z ∂ν) + (∫ z : X, (B * (‖xHat‖ + ‖xOf z‖)) * w z ∂ν) * ‖ξ‖ := by
      refine (norm_integral_le_integral_norm _).trans ((integral_mono
        (integrable_abstract_collision kind hφ₁ hbound₁ xHat hx_m hxs_m hw_nn hw_int hxm1 hxsm1
          (c₁ * ε) (c₂ * Real.sqrt ε) ξ).norm (h1.add (h2.mul_const ‖ξ‖))
        (fun z ↦ norm_abstract_integrand_le kind hφ₁ hbound₁ (c₁ * ε) (c₂ * Real.sqrt ε) xHat ξ
          (xOf z) (xStarOf z) (hw_nn z))).trans_eq ?_)
      change ∫ z : X, A * (‖xOf z‖ + ‖xStarOf z‖) * w z +
        B * (‖xHat‖ + ‖xOf z‖) * w z * ‖ξ‖ ∂ν = _
      rw [integral_add h1 (h2.mul_const ‖ξ‖), integral_mul_const]
    exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans_eq (by dsimp [Pi.add_apply]; ring)
  have hsymm (ε : ℝ) : ∫ ξ : E, W ε ξ ∂μ = ∫ ξ : E, S ε ξ ∂μ := by
    have hneg : ∫ ξ : E, W ε (-ξ) ∂μ = ∫ ξ : E, W ε ξ ∂μ := by
      have hm := integral_map (μ := μ) continuous_neg.aemeasurable
        (by rw [stdGaussian_map_neg d]; exact (hW_int ε).aestronglyMeasurable) (f := W ε)
      rwa [stdGaussian_map_neg d, eq_comm] at hm
    have hWn : Integrable (fun ξ : E ↦ W ε (-ξ)) μ :=
      (integrable_map_measure (by rw [stdGaussian_map_neg d]; exact (hW_int ε).aestronglyMeasurable)
        continuous_neg.aemeasurable).mp (by rw [stdGaussian_map_neg d]; exact hW_int ε)
    calc ∫ ξ : E, W ε ξ ∂μ = (1 / 2 : ℝ) * (∫ ξ : E, W ε ξ ∂μ + ∫ ξ : E, W ε (-ξ) ∂μ) := by
          rw [hneg]; ring
      _ = ∫ ξ : E, S ε ξ ∂μ := by rw [← integral_add (hW_int ε) hWn, ← integral_const_mul]
  change Tendsto (fun ε ↦ ∫ ξ : E, W ε ξ ∂μ) _ _
  rw [show (fun ε ↦ ∫ ξ, W ε ξ ∂μ) = fun ε ↦ ∫ ξ, S ε ξ ∂μ from funext hsymm]
  obtain ⟨K₀, K₁, hbd, hlim⟩ := symm_abstract_slice_bound_and_limit kind hφ₁ hφ₂ hcont₂ hbound₁
    hbound₂ xHat hx_m hxs_m hw_nn hw_int hxm1 hxsm1 hxm2 hxsm2 c₁ c₂
  have hS_meas : ∀ᶠ ε : ℝ in 𝓝[>] 0, AEStronglyMeasurable (S ε) μ := Eventually.of_forall fun ε ↦ by
    have hc := continuous_abstractWeakCollision kind hφ₁ hbound₁ xHat hx_m hxs_m hw_nn hw_int hxm1
      hxsm1 ε⁻¹ (c₁ * ε) (c₂ * Real.sqrt ε)
    exact (continuous_const.mul (hc.add (hc.comp continuous_neg))).aestronglyMeasurable
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun ξ : E ↦ K₀ + K₁ * ‖ξ‖ ^ 2)
    hS_meas (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
                exact ae_of_all _ fun ξ ↦ hbd ξ ε hε)
    ((integrable_const K₀).add ((integrable_norm_pow_stdGaussian d 2).const_mul K₁))
    (ae_of_all _ fun ξ ↦ hlim ξ)
  let I : Fin d → Fin d → ℝ := fun i j ↦ ∫ z : X, fderiv ℝ (fderiv ℝ φ) (xOf z)
    (diffCol kind xHat (xOf z) i) (diffCol kind xHat (xOf z) j) * w z ∂ν
  have hsum_μ : Integrable (fun ξ : E ↦ ∑ i : Fin d, ∑ j : Fin d, (ξ i * ξ j) * I i j) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      (integral_coord_mul_stdGaussian i j).1.mul_const _
  have hdiag : (∑ i : Fin d, ∫ ξ : E, ∑ j : Fin d, (ξ i * ξ j) * I i j ∂μ) =
      ∑ i : Fin d, I i i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (integral_coord_mul_stdGaussian i j).1.mul_const _]
    have hterm (j : Fin d) : ∫ ξ : E, (ξ i * ξ j) * I i j ∂μ = if i = j then I i j else 0 := by
      rw [integral_mul_const, (integral_coord_mul_stdGaussian i j).2]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]; simp
  rwa [integral_add (integrable_const _) (hsum_μ.const_mul _), integral_const,
    MeasureTheory.probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      (integral_coord_mul_stdGaussian i j).1.mul_const _, hdiag,
    sum_diag_hessian_eq kind hcont₂ hbound₂ xHat hx_m hw_nn hw_int hxm2] at hdct

include hφ₁ hφ₂ hcont₂ hbound₁ hbound₂ hx_m hxs_m hw_nn hw_int hxm1 hxsm1 hxm2 hxsm2 in
private lemma tendsto_abstractWeakCollision_rademacher (c₁ c₂ : ℝ) :
    Tendsto (fun ε : ℝ ↦ (1 / (2 ^ d : ℝ)) * ∑ s : Fin d → Bool,
        abstractWeakCollision ν kind ε⁻¹ (c₁ * ε) (c₂ * Real.sqrt ε) xHat xOf xStarOf w φ
          (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))))
      (𝓝[>] 0) (𝓝 (c₁ * ∫ z : X, fderiv ℝ φ (xOf z) (xStarOf z - xOf z) * w z ∂ν +
        (c₂ ^ 2 / 2) * ∫ z : X, hessTrace kind xHat (xOf z) φ * w z ∂ν)) := by
  let W := scaledWC ν kind xHat xOf xStarOf w φ c₁ c₂
  let rvec : (Fin d → Bool) → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))
  have hneg (s : Fin d → Bool) : rvec (fun i ↦ !(s i)) = -rvec s := by
    ext j; simp only [rvec, WithLp.ofLp_neg, Pi.neg_apply, ProbabilityTheory.rademacherSign_not]
  have hinv : Function.Involutive (fun (s : Fin d → Bool) i ↦ !(s i)) :=
    fun s ↦ funext fun i ↦ Bool.not_not (s i)
  have havg_symm (ε : ℝ) : (1 / (2 ^ d : ℝ)) * ∑ s : Fin d → Bool, W ε (rvec s) =
      (1 / (2 ^ d : ℝ)) * ∑ s : Fin d → Bool, (1 / 2 : ℝ) * (W ε (rvec s) + W ε (-rvec s)) := by
    have hflip : ∑ s : Fin d → Bool, W ε (-rvec s) = ∑ s : Fin d → Bool, W ε (rvec s) :=
      (Finset.sum_congr rfl fun s _ ↦ congrArg (W ε) (hneg s).symm).trans
        (Equiv.sum_comp hinv.toPerm fun s ↦ W ε (rvec s))
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hflip]; ring
  change Tendsto (fun ε ↦ (1 / (2 ^ d : ℝ)) * ∑ s : Fin d → Bool, W ε (rvec s)) _ _
  simp_rw [havg_symm]
  obtain ⟨_, _, _, hlim⟩ := symm_abstract_slice_bound_and_limit kind hφ₁ hφ₂ hcont₂ hbound₁ hbound₂
    xHat hx_m hxs_m hw_nn hw_int hxm1 hxsm1 hxm2 hxsm2 c₁ c₂
  let I : Fin d → Fin d → ℝ := fun i j ↦ ∫ z : X, fderiv ℝ (fderiv ℝ φ) (xOf z)
    (diffCol kind xHat (xOf z) i) (diffCol kind xHat (xOf z) j) * w z ∂ν
  have hsum_t : Tendsto (fun ε : ℝ ↦ (1 / (2 ^ d : ℝ)) * ∑ s : Fin d → Bool, (1 / 2 : ℝ) *
        (W ε (rvec s) + W ε (-rvec s))) (𝓝[>] 0) (𝓝 ((1 / (2 ^ d : ℝ)) * ∑ s : Fin d → Bool,
        (c₁ * ∫ z : X, fderiv ℝ φ (xOf z) (xStarOf z - xOf z) * w z ∂ν +
          (c₂ ^ 2 / 2) * ∑ i : Fin d, ∑ j : Fin d, (rvec s i * rvec s j) * I i j))) := by
    refine tendsto_const_nhds.mul ?_
    induction (Finset.univ : Finset (Fin d → Bool)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hlim (rvec a)).add ih
  have hcard : (Fintype.card (Fin d → Bool) : ℝ) = (2 ^ d : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  have hrad_avg : (1 / (2 ^ d : ℝ)) * ∑ s : Fin d → Bool, ∑ i : Fin d, ∑ j : Fin d,
      (rvec s i * rvec s j) * I i j = ∫ z : X, hessTrace kind xHat (xOf z) φ * w z ∂ν := by
    rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d → Bool)))]
    rw [Finset.mul_sum]
    have hdiag : (∑ i : Fin d, (1 / (2 ^ d : ℝ)) * ∑ j : Fin d, ∑ s : Fin d → Bool,
        (rvec s i * rvec s j) * I i j) = ∑ i : Fin d, I i i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      have ht (j : Fin d) : (1 / (2 ^ d : ℝ)) * ∑ s : Fin d → Bool,
          (rvec s i * rvec s j) * I i j = if i = j then I i j else 0 := by
        rw [← Finset.sum_mul, ← mul_assoc]
        have hc (s : Fin d → Bool) : rvec s i * rvec s j =
            (if s i then (1 : ℝ) else -1) * (if s j then (1 : ℝ) else -1) := by
          simp [rvec, ProbabilityTheory.rademacherSign_def]
        simp_rw [hc, rademacher_cov_eq i j]; split_ifs <;> simp
      simp_rw [ht]; simp
    rw [hdiag, sum_diag_hessian_eq kind hcont₂ hbound₂ xHat hx_m hw_nn hw_int hxm2]
  rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
    ← Finset.mul_sum, mul_add, show (1 / (2 ^ d : ℝ)) * ((2 ^ d : ℝ) * (c₁ * ∫ z : X,
      fderiv ℝ φ (xOf z) (xStarOf z - xOf z) * w z ∂ν)) = c₁ * ∫ z : X,
      fderiv ℝ φ (xOf z) (xStarOf z - xOf z) * w z ∂ν by field_simp [pow_ne_zero d two_ne_zero],
    show (1 / (2 ^ d : ℝ)) * ((c₂ ^ 2 / 2) * ∑ s : Fin d → Bool, ∑ i : Fin d, ∑ j : Fin d,
        (rvec s i * rvec s j) * I i j) = (c₂ ^ 2 / 2) * ((1 / (2 ^ d : ℝ)) * ∑ s : Fin d → Bool,
        ∑ i : Fin d, ∑ j : Fin d, (rvec s i * rvec s j) * I i j) by ring, hrad_avg] at hsum_t

end AbstractEngine

/-- Faithful Gaussian-averaged weak Boltzmann quasi-invariant follower limit (`λ = 0`, `λ_* = 1`,
`AFT_arxiv.tex:194, 313`) against `stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem tendsto_weakCollisionPair_follower_gaussian {d : ℕ} (kind : DiffusionKind)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M₂ : ℝ} (hφ₁ : Differentiable ℝ φ)
    (hφ₂ : Differentiable ℝ (fderiv ℝ φ)) (hcont₂ : Continuous (fderiv ℝ (fderiv ℝ φ)))
    (hbound₁ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ φ z‖ ≤ M₁)
    (hbound₂ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂)
    {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (ν_F ν_L σ_F : ℝ) (xHat : EuclideanSpace ℝ (Fin d))
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₀_int : Integrable f₀ volume) (hf₁_int : Integrable f₁ volume)
    (hm1₀ : Integrable (fun x ↦ ‖x‖ * f₀ x) volume) (hm1₁ : Integrable (fun x ↦ ‖x‖ * f₁ x) volume)
    (hm2₀ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₀ x) volume)
    (hm2₁ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₁ x) volume) :
    Tendsto (fun ε : ℝ ↦ ∫ ξ : EuclideanSpace ℝ (Fin d), weakCollisionPair ε⁻¹ kind
        ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε) ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ ξ
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))) (𝓝[>] 0)
      (𝓝 ((ν_F / ρ₁) * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            fderiv ℝ φ p.1 (p.2 - p.1) * f₀ p.1 * f₁ p.2 ∂(volume.prod volume) +
        (σ_F ^ 2 / (2 * ρ₁)) * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (∑ i : Fin d, fderiv ℝ (fderiv ℝ φ) p.1
              (WithLp.toLp 2 (diffusionMatrix kind (xHat - p.1) *ᵥ
                (EuclideanSpace.single i (1 : ℝ)).ofLp))
              (WithLp.toLp 2 (diffusionMatrix kind (xHat - p.1) *ᵥ
                (EuclideanSpace.single i (1 : ℝ)).ofLp))) *
              f₀ p.1 * f₁ p.2 ∂(volume.prod volume))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have ht := tendsto_abstractWeakCollision_gaussian (ν := (volume.prod volume : Measure (E × E)))
    kind hφ₁ hφ₂ hcont₂ hbound₁ hbound₂ xHat (xOf := Prod.fst) (xStarOf := Prod.snd)
    (w := fun p : E × E ↦ f₀ p.1 * f₁ p.2) measurable_fst measurable_snd
    (fun p ↦ mul_nonneg (hf₀_nonneg p.1) (hf₁_nonneg p.2)) (hf₀_int.mul_prod hf₁_int)
    ((hm1₀.mul_prod hf₁_int).congr (ae_of_all _ fun p ↦ mul_assoc _ _ _))
    ((hf₀_int.mul_prod hm1₁).congr (ae_of_all _ fun p ↦ by ring))
    ((hm2₀.mul_prod hf₁_int).congr (ae_of_all _ fun p ↦ mul_assoc _ _ _))
    ((hf₀_int.mul_prod hm2₁).congr (ae_of_all _ fun p ↦ by ring)) (ν_F / ρ₁) (σ_F / Real.sqrt ρ₁)
  have hrew (ε : ℝ) (ξ : E) : weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
        ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ ξ =
      abstractWeakCollision (volume.prod volume) kind ε⁻¹ ((ν_F / ρ₁) * ε)
        ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat Prod.fst Prod.snd
        (fun p : E × E ↦ f₀ p.1 * f₁ p.2) φ ξ := by
    have hwc :
        weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
          ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ ξ =
        ε⁻¹ * ∫ p : E × E,
          (φ (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
            ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat p.1 p.2 ξ 0 1).1 - φ p.1) *
            f₀ p.1 * f₁ p.2 ∂(volume.prod volume) := rfl
    rw [hwc]
    simp only [abstractWeakCollision, abstractStep, gkboBinaryStep_follower_leader, mul_assoc]
    rfl
  have hdiv_sq : (σ_F / Real.sqrt ρ₁) ^ 2 / 2 = σ_F ^ 2 / (2 * ρ₁) := by
    rw [div_pow, Real.sq_sqrt hρ₁.le]; ring
  simp_rw [hrew, hdiv_sq] at ht ⊢; simpa only [hessTrace, diffCol, mul_assoc] using ht

private lemma integrable_one_add_pow_of_le {d n : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_poly : ∀ k : ℕ, k ≤ n → Integrable (fun x ↦ ‖x‖ ^ k * f x) volume)
    {m : ℕ} (hm : m ≤ n) : Integrable (fun x ↦ (1 + ‖x‖ ^ m) * |f x|) volume := by
  have h0 := hf_poly 0 (Nat.zero_le n); simp only [pow_zero, one_mul] at h0
  exact (h0.add (hf_poly m hm)).congr
    (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; rw [abs_of_nonneg (hf_nn x)]; ring)

private lemma phi_poly_bounds {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ}
    (hφ₁ : Differentiable ℝ φ) (hbound₁ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ φ z‖ ≤ M₁)
    (x : EuclideanSpace ℝ (Fin d)) :
    |φ x| ≤ (|φ 0| + M₁) * (1 + ‖x‖ ^ 2) ∧ ‖fderiv ℝ φ x‖ ≤ M₁ * (1 + ‖x‖ ^ 2) := by
  have hM₁ : 0 ≤ M₁ := (norm_nonneg (fderiv ℝ φ 0)).trans (hbound₁ 0)
  have hmv := norm_sub_le_of_norm_fderiv_le hφ₁ hbound₁ 0 x; rw [sub_zero, Real.norm_eq_abs] at hmv
  have hx1 := pow_le_one_add_pow (norm_nonneg x) (by norm_num : 1 ≤ 2); rw [pow_one] at hx1
  refine ⟨?_, (hbound₁ x).trans (le_mul_of_one_le_right hM₁ (le_add_of_nonneg_right (sq_nonneg _)))⟩
  have htri : |φ x| ≤ |φ x - φ 0| + |φ 0| := by
    simpa only [sub_add_cancel] using abs_add_le (φ x - φ 0) (φ 0)
  linarith [hmv, mul_le_mul_of_nonneg_left hx1 hM₁,
    le_mul_of_one_le_right (abs_nonneg (φ 0)) (le_add_of_nonneg_right (sq_nonneg ‖x‖))]

private lemma integral_mul_divergence_sub_of_fderiv_bound {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_c1 : ContDiff ℝ 1 f)
    (hp3 : Integrable (fun x ↦ (1 + ‖x‖ ^ 3) * |f x|) volume)
    (hdf3 : Integrable (fun x ↦ (1 + ‖x‖ ^ 3) * ‖fderiv ℝ f x‖) volume)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (hφ₁ : Differentiable ℝ φ)
    (hbound₁ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ φ z‖ ≤ M₁)
    (c : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ φ x * divergenceField (fun y ↦ f y • (c - y)) x) volume ∧
    Integrable (fun x ↦ fderiv ℝ φ x (c - x) * f x) volume ∧
    ∫ x, φ x * divergenceField (fun y ↦ f y • (c - y)) x ∂volume =
      - ∫ x, fderiv ℝ φ x (c - x) * f x ∂volume := by
  let E := EuclideanSpace ℝ (Fin d); let V : E → E := fun y ↦ f y • (c - y)
  have hM₁ : 0 ≤ M₁ := (norm_nonneg (fderiv ℝ φ 0)).trans (hbound₁ 0)
  let C₀ := |φ 0| + M₁; have hC₀ : 0 ≤ C₀ := add_nonneg (abs_nonneg _) hM₁
  have hφ0 (x : E) := (phi_poly_bounds hφ₁ hbound₁ x).1
  have hφ1 (x : E) := (phi_poly_bounds hφ₁ hbound₁ x).2
  have hV_c1 : ContDiff ℝ 1 V := contDiff_smul_sub_const hf_c1 c
  let e : Fin d → E := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have int_V {g : E → ℝ} {C : ℝ} (hC : 0 ≤ C) (hgm : AEStronglyMeasurable g volume)
      (hg : ∀ x, |g x| ≤ C * (1 + ‖x‖ ^ 2)) (i : Fin d) :
      Integrable (fun x ↦ g x * inner ℝ (V x) (e i)) volume := by
    refine (hp3.const_mul (C * (4 * (1 + ‖c‖)))).mono'
      (hgm.mul (hV_c1.continuous.inner continuous_const).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hv := (abs_real_inner_le_norm (V x) (e i)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_single_le_one i))
    exact ((mul_le_mul (hg x) hv (abs_nonneg _) (by positivity)).trans_eq (mul_assoc C _ _)).trans
      ((mul_le_mul_of_nonneg_left (norm_sq_weight_smul_sub_const_le_poly f c x le_rfl) hC).trans_eq
        (by ring))
  have hint₁ := fun i ↦ int_V hC₀ hφ₁.continuous.aestronglyMeasurable hφ0 i
  have hint₃ := fun i ↦ int_V hM₁ (measurable_fderiv_apply_const ℝ φ (e i)).aestronglyMeasurable
    (fun x ↦ (((Real.norm_eq_abs _).symm.trans_le ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_single_le_one i))))).trans (hφ1 x)) i
  have hint₂ (i : Fin d) :
      Integrable (fun x ↦ φ x * inner ℝ (fderiv ℝ V x (e i)) (e i)) volume := by
    refine ((hdf3.const_mul (C₀ * (4 * (1 + ‖c‖)))).add (hp3.const_mul (C₀ * 2))).mono'
      (hφ₁.continuous.mul (((hV_c1.continuous_fderiv (by norm_num)).clm_apply
        continuous_const).inner continuous_const)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hv : |inner ℝ (fderiv ℝ V x (e i)) (e i)| ≤ ‖fderiv ℝ V x‖ :=
      ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (norm_single_le_one i))).trans ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (norm_single_le_one i)))
    have hfp : (1 + ‖x‖ ^ 2) * |f x| ≤ 2 * ((1 + ‖x‖ ^ 3) * |f x|) := by
      have := pow_le_one_add_pow (norm_nonneg x) (by norm_num : 2 ≤ 3)
      nlinarith [abs_nonneg (f x), pow_nonneg (norm_nonneg x) 3]
    exact ((mul_le_mul (hφ0 x) hv (abs_nonneg _) (by positivity)).trans_eq (mul_assoc C₀ _ _)).trans
      ((mul_le_mul_of_nonneg_left ((norm_sq_weight_fderiv_smul_sub_const_le_poly
        ((hf_c1.differentiable (by norm_num)) x) c le_rfl).trans (add_le_add_right hfp _))
        hC₀).trans_eq (by dsimp only [Pi.add_apply]; ring))
  have hint_lhs : Integrable (fun x ↦ φ x * divergenceField V x) volume := by
    rw [show (fun x ↦ φ x * divergenceField V x) = fun x ↦ ∑ i : Fin d,
        φ x * inner ℝ (fderiv ℝ V x (e i)) (e i) from
      funext fun x ↦ by simp only [divergenceField_def, Finset.mul_sum, e]]
    exact integrable_finsetSum Finset.univ fun i _ ↦ hint₂ i
  have hint_rhs : Integrable (fun x ↦ fderiv ℝ φ x (c - x) * f x) volume := by
    refine (hp3.const_mul (4 * M₁ * (1 + ‖c‖))).mono'
      (((continuous_fst.clm_apply continuous_snd).measurable.comp ((measurable_fderiv ℝ φ).prodMk
        (continuous_const.sub continuous_id).measurable)).aestronglyMeasurable.mul
        hf_c1.continuous.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hfd := ((Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm _ _)).trans
      (mul_le_mul_of_nonneg_right (hφ1 x) (norm_nonneg (c - x)))
    have hsm := norm_sq_weight_smul_sub_const_le_poly f c x le_rfl
    rw [norm_smul, Real.norm_eq_abs, mul_comm |f x|] at hsm
    exact ((mul_le_mul_of_nonneg_right hfd (abs_nonneg _)).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left hsm hM₁).trans_eq (by ring))
  have hibp := integral_mul_divergenceField_eq hφ₁ (hV_c1.differentiable (by norm_num))
    hint₁ hint₂ hint₃
  rw [show (fun x ↦ fderiv ℝ φ x (V x)) = fun x ↦ fderiv ℝ φ x (c - x) * f x from
    funext fun x ↦ by dsimp only [V]; rw [map_smul, smul_eq_mul, mul_comm]] at hibp
  exact ⟨hint_lhs, hint_rhs, hibp⟩

private lemma integral_mul_matrixDiffusionLaplacian_follower_of_fderiv_bound {d : ℕ}
    (kind : DiffusionKind) (xHat : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hp4 : Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * |f x|) volume)
    (hd4 : Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * ‖fderiv ℝ f x‖) volume)
    (hdd4 : Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * ‖fderiv ℝ (fderiv ℝ f) x‖) volume)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M₂ : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hbound₁ : ∀ z, ‖fderiv ℝ φ z‖ ≤ M₁) (hbound₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂) :
    Integrable (fun x ↦ φ x * matrixDiffusionLaplacian (followerDiffusionTensor kind xHat f) x)
      volume ∧ Integrable (fun x ↦ f x * hessTrace kind xHat x φ) volume ∧
    ∫ x, φ x * matrixDiffusionLaplacian (followerDiffusionTensor kind xHat f) x ∂volume =
      ∫ x, f x * hessTrace kind xHat x φ ∂volume := by
  let E := EuclideanSpace ℝ (Fin d); let A := followerDiffusionTensor kind xHat f
  let e : Fin d → E := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  have hM₁ : 0 ≤ M₁ := (norm_nonneg (fderiv ℝ φ 0)).trans (hbound₁ 0)
  have hM₂ : 0 ≤ M₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (hbound₂ 0)
  let C₀ := |φ 0| + M₁; have hC₀ : 0 ≤ C₀ := add_nonneg (abs_nonneg _) hM₁
  have hφ₁ : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ0 (x : E) := (phi_poly_bounds hφ₁ hbound₁ x).1
  have hφ1 (x : E) := (phi_poly_bounds hφ₁ hbound₁ x).2
  have hφ2 (x : E) : ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ M₂ * (1 + ‖x‖ ^ 2) :=
    (hbound₂ x).trans (le_mul_of_one_le_right hM₂ (le_add_of_nonneg_right (sq_nonneg _)))
  have hA := contDiff_followerDiffusionTensor_entry kind xHat hf
  have hφ_c1 := hφ.continuous_fderiv (by norm_num)
  have hφ_c2 := (hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous_fderiv
    (by norm_num)
  have int_A {g : E → ℝ} {C : ℝ} (hC : 0 ≤ C) (hg_c : Continuous g)
      (hg : ∀ x, |g x| ≤ C * (1 + ‖x‖ ^ 2)) (i j : Fin d) :
      Integrable (fun x ↦ g x * A x i j) volume := by
    refine (hp4.const_mul (C * (8 * (1 + ‖xHat‖ ^ 2)))).mono'
      (hg_c.mul (hA i j).continuous).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hb := mul_le_mul_of_nonneg_left
      (norm_sq_weight_followerDiffusionTensor_entry_le_poly kind xHat f x i j le_rfl) hC
    rw [Real.norm_eq_abs] at hb
    exact ((mul_le_mul_of_nonneg_right (hg x) (abs_nonneg _)).trans_eq (mul_assoc C _ _)).trans
      (hb.trans_eq (by ring))
  have int_dA {g : E → ℝ} {C : ℝ} (hC : 0 ≤ C) (hg_c : Continuous g)
      (hg : ∀ x, |g x| ≤ C * (1 + ‖x‖ ^ 2)) (i j : Fin d) :
      Integrable (fun x ↦ g x * fderiv ℝ (fun z ↦ A z i j) x (e j)) volume := by
    refine ((hp4.const_mul (C * (8 * (1 + ‖xHat‖)))).add
      (hd4.const_mul (C * (8 * (1 + ‖xHat‖ ^ 2))))).mono'
      (hg_c.mul (((hA i j).continuous_fderiv (by norm_num)).clm_apply
        continuous_const)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hv : |fderiv ℝ (fun z ↦ A z i j) x (e j)| ≤ ‖fderiv ℝ (fun z ↦ A z i j) x‖ :=
      ((Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm _ _)).trans
        (mul_le_of_le_one_right (norm_nonneg _) (norm_single_le_one j))
    have hbd := mul_le_mul_of_nonneg_left (norm_fderiv_followerDiffusionTensor_entry_le kind xHat
      ((hf.differentiable (by norm_num)) x) i j) (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)
    have hsq : (1 + ‖x‖ ^ 2) * ‖xHat - x‖ ^ 2 ≤ 8 * (1 + ‖xHat‖ ^ 2) * (1 + ‖x‖ ^ 4) := by
      have h1 := mul_le_mul_of_nonneg_left (norm_sub_sq_le xHat x) (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)
      have h2 := pow_le_one_add_pow (norm_nonneg x) (by norm_num : 2 ≤ 4)
      nlinarith [sq_nonneg ‖xHat‖, pow_nonneg (norm_nonneg x) 4, sq_nonneg ‖x‖]
    have hw : (1 + ‖x‖ ^ 2) * ‖xHat - x‖ ≤ 4 * (1 + ‖xHat‖) * (1 + ‖x‖ ^ 4) := by
      simpa only [one_smul, norm_smul, Real.norm_eq_abs, abs_one, one_mul, mul_one] using
        norm_sq_weight_smul_sub_const_le_poly (fun _ ↦ (1 : ℝ)) xHat x (by norm_num : 3 ≤ 4)
    have hpt : (1 + ‖x‖ ^ 2) * ‖fderiv ℝ (fun z ↦ A z i j) x‖ ≤
        8 * (1 + ‖xHat‖) * ((1 + ‖x‖ ^ 4) * |f x|) +
          8 * (1 + ‖xHat‖ ^ 2) * ((1 + ‖x‖ ^ 4) * ‖fderiv ℝ f x‖) := by
      nlinarith [hbd, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw zero_le_two)
        (abs_nonneg (f x)), mul_le_mul_of_nonneg_right hsq (norm_nonneg (fderiv ℝ f x))]
    exact ((mul_le_mul (hg x) hv (abs_nonneg _) (by positivity)).trans_eq (mul_assoc C _ _)).trans
      ((mul_le_mul_of_nonneg_left hpt hC).trans_eq (by dsimp only [Pi.add_apply]; ring))
  have hint3 (i j : Fin d) : Integrable
      (fun x ↦ φ x * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y (e j)) x (e i)) volume := by
    have hdiffA2 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y (e j)) :=
      (ContinuousLinearMap.apply ℝ ℝ (e j)).contDiff.comp
        ((hA i j).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
    refine (((hp4.const_mul (C₀ * 4)).add (hd4.const_mul (C₀ * (16 * (1 + ‖xHat‖))))).add
      (hdd4.const_mul (C₀ * (8 * (1 + ‖xHat‖ ^ 2))))).mono'
      (hφ₁.continuous.mul ((hdiffA2.continuous_fderiv (by norm_num)).clm_apply
        continuous_const)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hhas : HasFDerivAt (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y (e j))
        ((ContinuousLinearMap.apply ℝ ℝ (e j)).comp (fderiv ℝ (fderiv ℝ (fun z ↦ A z i j)) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x (((hA i j).contDiffAt.fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2) |>.differentiableAt (by norm_num)).hasFDerivAt)
    rw [Real.norm_eq_abs, abs_mul, hhas.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply]
    exact ((mul_le_mul (hφ0 x) (abs_clm2_single_le _ i j) (abs_nonneg _) (by positivity)).trans_eq
      (mul_assoc C₀ _ _)).trans ((mul_le_mul_of_nonneg_left
        (norm_sq_weight_fderiv2_followerDiffusionTensor_entry_le_poly kind xHat hf x i j le_rfl)
        hC₀).trans_eq (by dsimp only [Pi.add_apply]; ring))
  have hint5 (i j : Fin d) := int_A hM₂ ((hφ_c2.clm_apply continuous_const).clm_apply
    continuous_const) (fun x ↦ (abs_clm2_single_le _ i j).trans (hφ2 x)) i j
  have hint_lhs : Integrable (fun x ↦ φ x * matrixDiffusionLaplacian A x) volume := by
    rw [show (fun x ↦ φ x * matrixDiffusionLaplacian A x) = fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        φ x * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y (e j)) x (e i) from
      funext fun x ↦ by simp only [matrixDiffusionLaplacian_def, Finset.mul_sum, e]]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint3 i j
  have hsum_eq : (fun x ↦ ∑ i : Fin d, ∑ j : Fin d, fderiv ℝ (fderiv ℝ φ) x (e i) (e j) * A x i j) =
      fun x ↦ f x * hessTrace kind xHat x φ :=
    funext fun x ↦ sum_fderiv2_followerDiffusionTensor_eq _ kind xHat f x
  have hint_rhs : Integrable (fun x ↦ f x * hessTrace kind xHat x φ) volume := by
    rw [← hsum_eq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint5 i j
  have hbe (k : Fin d) (x : E) : |fderiv ℝ φ x (e k)| ≤ M₁ * (1 + ‖x‖ ^ 2) :=
    (((Real.norm_eq_abs _).symm.trans_le ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_single_le_one k))))).trans (hφ1 x)
  have hibp := integral_mul_matrixDiffusionLaplacian_eq hφ hA (int_A hC₀ hφ₁.continuous hφ0)
    (int_dA hC₀ hφ₁.continuous hφ0)
    (fun i j ↦ int_A hM₁ (hφ_c1.clm_apply continuous_const) (hbe i) i j) hint3
    (fun i j ↦ int_dA hM₁ (hφ_c1.clm_apply continuous_const) (hbe i) i j) hint5
  rw [hsum_eq] at hibp; exact ⟨hint_lhs, hint_rhs, hibp⟩

private lemma integral_drift_plus_laplacian_eq_strong {d : ℕ} (kind : DiffusionKind)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M₂ : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hbound₁ : ∀ z, ‖fderiv ℝ φ z‖ ≤ M₁) (hbound₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂)
    (ν_F σ_F : ℝ) (xHat c : EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_c2 : ContDiff ℝ 2 f)
    (hm_poly : ∀ k : ℕ, k ≤ 4 → Integrable (fun x ↦ ‖x‖ ^ k * f x) volume)
    (hdf : Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * ‖fderiv ℝ f x‖) volume)
    (hdd : Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * ‖fderiv ℝ (fderiv ℝ f) x‖) volume) :
    ν_F * ∫ x, fderiv ℝ φ x (c - x) * f x ∂volume +
      (σ_F ^ 2 / 2) * ∫ x, hessTrace kind xHat x φ * f x ∂volume =
      ∫ x, φ x * ((σ_F ^ 2 / 2) * matrixDiffusionLaplacian (followerDiffusionTensor kind xHat f) x -
        ν_F * divergenceField (fun y ↦ f y • (c - y)) x) ∂volume := by
  have hdf3 : Integrable (fun x ↦ (1 + ‖x‖ ^ 3) * ‖fderiv ℝ f x‖) volume := by
    refine (hdf.const_mul 2).mono' (((continuous_const.add (continuous_norm.pow 3)).mul
      (hf_c2.continuous_fderiv (by norm_num)).norm).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    have := pow_le_one_add_pow (norm_nonneg x) (by norm_num : 3 ≤ 4)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [pow_nonneg (norm_nonneg x) 4, norm_nonneg (fderiv ℝ f x)]
  obtain ⟨hdiv_int, _, hdiv_eq⟩ := integral_mul_divergence_sub_of_fderiv_bound
    (hf_c2.of_le (by norm_num)) (integrable_one_add_pow_of_le hf_nn hm_poly (by norm_num))
    hdf3 (hφ.differentiable (by norm_num)) hbound₁ c
  obtain ⟨hlap_int, _, hlap_eq⟩ := integral_mul_matrixDiffusionLaplacian_follower_of_fderiv_bound
    kind xHat hf_c2 (integrable_one_add_pow_of_le hf_nn hm_poly le_rfl) hdf hdd hφ hbound₁ hbound₂
  have hdiv_neg : ν_F * ∫ x, fderiv ℝ φ x (c - x) * f x ∂volume =
      -(ν_F * ∫ x, φ x * divergenceField (fun y ↦ f y • (c - y)) x ∂volume) := by rw [hdiv_eq]; ring
  rw [show (fun x ↦ hessTrace kind xHat x φ * f x) = fun x ↦ f x * hessTrace kind xHat x φ from
      funext fun x ↦ mul_comm _ _, hdiv_neg, ← hlap_eq, ← integral_const_mul,
    ← integral_const_mul, add_comm, ← sub_eq_add_neg,
    ← integral_sub (hlap_int.const_mul (σ_F ^ 2 / 2)) (hdiv_int.const_mul ν_F)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

/-- Section 3 weak-to-strong leader bridge (`\ref{eq:boltz_strong_lead_foll}`). -/
theorem tendsto_weakCollisionSum_leader_eq_strong {d : ℕ} (kind : DiffusionKind)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (hφ₁ : Differentiable ℝ φ)
    (hbound₁ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ φ z‖ ≤ M₁)
    {ρ₀ ρ₁ : ℝ} (ν_F ν_L σ_F π_LF π_FL : ℝ) (xHat : EuclideanSpace ℝ (Fin d))
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hnorm : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁)
    (hf₁_c1 : ContDiff ℝ 1 f₁)
    (hm_poly₁ : ∀ k : ℕ, k ≤ 3 → Integrable (fun x ↦ ‖x‖ ^ k * f₁ x) volume)
    (hdf₁ : Integrable (fun x ↦ (1 + ‖x‖ ^ 3) * ‖fderiv ℝ f₁ x‖) volume)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun ε : ℝ ↦ weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
          ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₁ f₀ 1 0 φ ξ +
        weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
          ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₁ f₁ 1 1 φ ξ) (𝓝[>] 0)
      (𝓝 (∫ x, φ x * (leaderRHS (fun _ ↦ π_LF) (fun _ ↦ π_FL) ν_L ρ₁ xHat f₀ f₁ x -
        transitionLeader (fun _ ↦ π_LF) (fun _ ↦ π_FL) f₀ f₁ x) ∂volume)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hm1₁ : Integrable (fun x ↦ ‖x‖ * |f₁ x|) volume := (hm_poly₁ 1 (by norm_num)).congr
    (ae_of_all _ fun x ↦ by dsimp only; rw [pow_one, abs_of_nonneg (hnorm.f₁_nonneg x)])
  have hsum := (tendsto_weakCollisionPair_leader kind hφ₁ hbound₁ ν_F ν_L ρ₁ σ_F xHat
    hnorm.integrable_f₁ hnorm.integrable_f₀ hm1₁ 0 ξ).add (tendsto_weakCollisionPair_leader kind
    hφ₁ hbound₁ ν_F ν_L ρ₁ σ_F xHat hnorm.integrable_f₁ hnorm.integrable_f₁ hm1₁ 1 ξ)
  obtain ⟨_, _, hdiv_eq⟩ := integral_mul_divergence_sub_of_fderiv_bound hf₁_c1
    (integrable_one_add_pow_of_le hnorm.f₁_nonneg hm_poly₁ le_rfl) hdf₁ hφ₁ hbound₁ xHat
  rw [integral_prod_mul (fun x ↦ fderiv ℝ φ x (xHat - x) * f₁ x) f₀,
    show ∫ y, f₀ y ∂volume = ρ₀ from hnorm.mass_f₀_eq,
    integral_prod_mul (fun x ↦ fderiv ℝ φ x (xHat - x) * f₁ x) f₁,
    show ∫ y, f₁ y ∂volume = ρ₁ from hnorm.mass_f₁_eq,
    show (ν_L / ρ₁) * ((∫ x : E, fderiv ℝ φ x (xHat - x) * f₁ x ∂volume) * ρ₀) +
        (ν_L / ρ₁) * ((∫ x : E, fderiv ℝ φ x (xHat - x) * f₁ x ∂volume) * ρ₁) =
      (ν_L / ρ₁) * (∫ x : E, fderiv ℝ φ x (xHat - x) * f₁ x ∂volume) * (ρ₀ + ρ₁) by ring,
    hnorm.sum_eq_one, mul_one] at hsum
  have hlim_eq : (ν_L / ρ₁) * ∫ x : E, fderiv ℝ φ x (xHat - x) * f₁ x ∂volume =
      ∫ x, φ x * (leaderRHS (fun _ ↦ π_LF) (fun _ ↦ π_FL) ν_L ρ₁ xHat f₀ f₁ x -
        transitionLeader (fun _ ↦ π_LF) (fun _ ↦ π_FL) f₀ f₁ x) ∂volume := by
    rw [show (fun x ↦ φ x * (leaderRHS (fun _ ↦ π_LF) (fun _ ↦ π_FL) ν_L ρ₁ xHat f₀ f₁ x -
          transitionLeader (fun _ ↦ π_LF) (fun _ ↦ π_FL) f₀ f₁ x)) =
        fun x ↦ -(ν_L / ρ₁) * (φ x * divergenceField (fun y ↦ f₁ y • (xHat - y)) x) from
      funext fun x ↦ by simp only [leaderRHS_def, transitionLeader_def]; ring,
      integral_const_mul, hdiv_eq]; ring
  rwa [hlim_eq] at hsum

private lemma weakFollowerLimit_eq_strong {d : ℕ} (kind : DiffusionKind)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M₂ : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hbound₁ : ∀ z, ‖fderiv ℝ φ z‖ ≤ M₁) (hbound₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂)
    {ρ₀ ρ₁ : ℝ} (ν_F σ_F π_LF π_FL : ℝ) (xHat : EuclideanSpace ℝ (Fin d))
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hnorm : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁)
    (hf₀_c2 : ContDiff ℝ 2 f₀)
    (hm_poly₀ : ∀ k : ℕ, k ≤ 4 → Integrable (fun x ↦ ‖x‖ ^ k * f₀ x) volume)
    (hm_poly₁ : ∀ k : ℕ, k ≤ 3 → Integrable (fun x ↦ ‖x‖ ^ k * f₁ x) volume)
    (hdf₀ : Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * ‖fderiv ℝ f₀ x‖) volume)
    (hdd₀ : Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * ‖fderiv ℝ (fderiv ℝ f₀) x‖) volume) :
    let M₁ := normFirstMoment ρ₁ f₁
    (ν_F / ρ₁) * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        fderiv ℝ φ p.1 (p.2 - p.1) * f₀ p.1 * f₁ p.2 ∂(volume.prod volume) +
      (σ_F ^ 2 / (2 * ρ₁)) * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        hessTrace kind xHat p.1 φ * f₀ p.1 * f₁ p.2 ∂(volume.prod volume) =
      ∫ x, φ x * (followerRHS kind (fun _ ↦ π_LF) (fun _ ↦ π_FL) ν_F σ_F M₁ xHat f₀ f₁ x -
        transitionFollower (fun _ ↦ π_LF) (fun _ ↦ π_FL) f₀ f₁ x) ∂volume := by
  let E := EuclideanSpace ℝ (Fin d); let M₁_vec := normFirstMoment ρ₁ f₁
  have hm1₁ : Integrable (fun x ↦ ‖x‖ * f₁ x) volume := by
    simpa only [pow_one] using hm_poly₁ 1 (by norm_num)
  have hint_drift := integrable_fderiv_drift_pair
    ((hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num))
    hbound₁ hnorm.f₀_nonneg hnorm.f₁_nonneg hnorm.integrable_f₀ hnorm.integrable_f₁
    (by simpa only [pow_one] using hm_poly₀ 1 (by norm_num)) hm1₁
  have hf₁_vec : Integrable (fun y : E ↦ f₁ y • y) volume :=
    hm1₁.mono' (hnorm.integrable_f₁.aestronglyMeasurable.smul aestronglyMeasurable_id)
      (ae_of_all _ fun y ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnorm.f₁_nonneg y), mul_comm])
  have hM₁_eq : firstMoment f₁ = ρ₁ • M₁_vec := by
    dsimp only [M₁_vec]
    rw [normFirstMoment_def, smul_smul, mul_inv_cancel₀ hnorm.ρ₁_pos.ne', one_smul]
  have hdrift_fub : (ν_F / ρ₁) * ∫ p : E × E, fderiv ℝ φ p.1 (p.2 - p.1) * f₀ p.1 * f₁ p.2
      ∂(volume.prod volume) = ν_F * ∫ x : E, fderiv ℝ φ x (M₁_vec - x) * f₀ x ∂volume := by
    have hinner (x : E) : (∫ y : E, fderiv ℝ φ x (y - x) * f₀ x * f₁ y ∂volume) =
        ρ₁ * (fderiv ℝ φ x (M₁_vec - x) * f₀ x) := by
      rw [show (fun y : E ↦ fderiv ℝ φ x (y - x) * f₀ x * f₁ y) =
          fun y ↦ f₀ x * (fderiv ℝ φ x (f₁ y • y) - fderiv ℝ φ x x * f₁ y) from funext fun y ↦ by
            rw [map_sub, map_smul, smul_eq_mul]; ring, integral_const_mul,
        integral_sub ((fderiv ℝ φ x).integrable_comp hf₁_vec) (hnorm.integrable_f₁.const_mul _),
        (fderiv ℝ φ x).integral_comp_comm hf₁_vec, integral_const_mul, ← firstMoment_def, hM₁_eq,
        show ∫ y, f₁ y ∂volume = ρ₁ from hnorm.mass_f₁_eq, map_smul, map_sub, smul_eq_mul]; ring
    rw [integral_prod _ hint_drift, show (∫ x : E, ∫ y : E, (fun p : E × E ↦
        fderiv ℝ φ p.1 (p.2 - p.1) * f₀ p.1 * f₁ p.2) (x, y) ∂volume ∂volume) =
        ∫ x : E, ρ₁ * (fderiv ℝ φ x (M₁_vec - x) * f₀ x) ∂volume from
      integral_congr_ae (ae_of_all _ hinner), integral_const_mul]; field_simp [hnorm.ρ₁_pos.ne']
  have hdiff_fub : (σ_F ^ 2 / (2 * ρ₁)) * ∫ p : E × E, hessTrace kind xHat p.1 φ * f₀ p.1 * f₁ p.2
      ∂(volume.prod volume) = (σ_F ^ 2 / 2) * ∫ x : E, hessTrace kind xHat x φ * f₀ x ∂volume := by
    rw [integral_prod_mul (fun x : E ↦ hessTrace kind xHat x φ * f₀ x) f₁,
      show ∫ y, f₁ y ∂volume = ρ₁ from hnorm.mass_f₁_eq]; field_simp [hnorm.ρ₁_pos.ne']
  rw [hdrift_fub, hdiff_fub, integral_drift_plus_laplacian_eq_strong kind hφ hbound₁ hbound₂ ν_F
    σ_F xHat M₁_vec hnorm.f₀_nonneg hf₀_c2 hm_poly₀ hdf₀ hdd₀]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp only [followerRHS_def, transitionFollower_def]; ring)

/-- Section 3 Rademacher-averaged weak-to-strong follower bridge
(`\ref{eq:boltz_strong_lead_foll}`) against `followerRHS - transitionFollower`. -/
theorem tendsto_weakCollisionSum_follower_rademacher_eq_strong {d : ℕ} (kind : DiffusionKind)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M₂ : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hbound₁ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ φ z‖ ≤ M₁)
    (hbound₂ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂)
    {ρ₀ ρ₁ : ℝ} (ν_F ν_L σ_F π_LF π_FL : ℝ) (xHat : EuclideanSpace ℝ (Fin d))
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hnorm : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁)
    (hf₀_c2 : ContDiff ℝ 2 f₀)
    (hm_poly₀ : ∀ k : ℕ, k ≤ 4 → Integrable (fun x ↦ ‖x‖ ^ k * f₀ x) volume)
    (hm_poly₁ : ∀ k : ℕ, k ≤ 3 → Integrable (fun x ↦ ‖x‖ ^ k * f₁ x) volume)
    (hdf₀ : Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * ‖fderiv ℝ f₀ x‖) volume)
    (hdd₀ : Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * ‖fderiv ℝ (fderiv ℝ f₀) x‖) volume) :
    let M₁ := normFirstMoment ρ₁ f₁
    Tendsto (fun ε : ℝ ↦ (1 / (2 ^ d : ℝ)) * ∑ s : Fin d → Bool,
        (weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
            ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₀ 0 0 φ
            (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))) +
          weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
            ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
            (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))))) (𝓝[>] 0)
      (𝓝 (∫ x, φ x * (followerRHS kind (fun _ ↦ π_LF) (fun _ ↦ π_FL) ν_F σ_F M₁ xHat f₀ f₁ x -
        transitionFollower (fun _ ↦ π_LF) (fun _ ↦ π_FL) f₀ f₁ x) ∂volume)) := by
  have hφ₂_cd := hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hrad := tendsto_weakCollisionPair_follower_rademacher kind (hφ.differentiable (by norm_num))
    (hφ₂_cd.differentiable (by norm_num)) (hφ₂_cd.continuous_fderiv (by norm_num))
    hbound₁ hbound₂ hnorm.ρ₁_pos ν_F ν_L σ_F xHat hnorm.f₀_nonneg hnorm.f₁_nonneg
    hnorm.integrable_f₀ hnorm.integrable_f₁
    (by simpa only [pow_one] using hm_poly₀ 1 (by norm_num))
    (by simpa only [pow_one] using hm_poly₁ 1 (by norm_num))
    (hm_poly₀ 2 (by norm_num)) (hm_poly₁ 2 (by norm_num))
  simp_rw [weakCollisionPair_follower_follower, zero_add]
  simpa only [hessTrace, diffCol] using
    (weakFollowerLimit_eq_strong kind hφ hbound₁ hbound₂ ν_F σ_F π_LF π_FL xHat hnorm hf₀_c2
      hm_poly₀ hm_poly₁ hdf₀ hdd₀) ▸ hrad

/-- Section 3 Gaussian-averaged weak-to-strong follower bridge
(`\ref{eq:boltz_strong_lead_foll}`) against `stdGaussian` and `followerRHS - transitionFollower`. -/
theorem tendsto_weakCollisionSum_follower_gaussian_eq_strong {d : ℕ} (kind : DiffusionKind)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M₂ : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hbound₁ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ φ z‖ ≤ M₁)
    (hbound₂ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂)
    {ρ₀ ρ₁ : ℝ} (ν_F ν_L σ_F π_LF π_FL : ℝ) (xHat : EuclideanSpace ℝ (Fin d))
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hnorm : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁)
    (hf₀_c2 : ContDiff ℝ 2 f₀)
    (hm_poly₀ : ∀ k : ℕ, k ≤ 4 → Integrable (fun x ↦ ‖x‖ ^ k * f₀ x) volume)
    (hm_poly₁ : ∀ k : ℕ, k ≤ 3 → Integrable (fun x ↦ ‖x‖ ^ k * f₁ x) volume)
    (hdf₀ : Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * ‖fderiv ℝ f₀ x‖) volume)
    (hdd₀ : Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * ‖fderiv ℝ (fderiv ℝ f₀) x‖) volume) :
    let M₁ := normFirstMoment ρ₁ f₁
    Tendsto (fun ε : ℝ ↦ ∫ ξ : EuclideanSpace ℝ (Fin d),
        (weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
            ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₀ 0 0 φ ξ +
          weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
            ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ ξ)
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))) (𝓝[>] 0)
      (𝓝 (∫ x, φ x * (followerRHS kind (fun _ ↦ π_LF) (fun _ ↦ π_FL) ν_F σ_F M₁ xHat f₀ f₁ x -
        transitionFollower (fun _ ↦ π_LF) (fun _ ↦ π_FL) f₀ f₁ x) ∂volume)) := by
  have hφ₂_cd := hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hgauss := tendsto_weakCollisionPair_follower_gaussian kind (hφ.differentiable (by norm_num))
    (hφ₂_cd.differentiable (by norm_num)) (hφ₂_cd.continuous_fderiv (by norm_num))
    hbound₁ hbound₂ hnorm.ρ₁_pos ν_F ν_L σ_F xHat hnorm.f₀_nonneg hnorm.f₁_nonneg
    hnorm.integrable_f₀ hnorm.integrable_f₁
    (by simpa only [pow_one] using hm_poly₀ 1 (by norm_num))
    (by simpa only [pow_one] using hm_poly₁ 1 (by norm_num))
    (hm_poly₀ 2 (by norm_num)) (hm_poly₁ 2 (by norm_num))
  simp_rw [weakCollisionPair_follower_follower, zero_add]
  simpa only [hessTrace, diffCol] using
    (weakFollowerLimit_eq_strong kind hφ hbound₁ hbound₂ ν_F σ_F π_LF π_FL xHat hnorm hf₀_c2
      hm_poly₀ hm_poly₁ hdf₀ hdd₀) ▸ hgauss

/-- Weak one-population KBO collision operator (`AFT_arxiv.tex:139–142`, Figure 1 Arrow 2). -/
noncomputable def kboWeakCollision {d : ℕ} (η : ℝ) (kind : DiffusionKind)
    (ν_F σ_F : ℝ) (xHat : EuclideanSpace ℝ (Fin d))
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  η * ∫ x, (φ (kboBinaryStep ν_F σ_F (diffusionMatrix kind) xHat x ξ) - φ x) * f x ∂volume

/-- Definitional expansion of `kboWeakCollision`. -/
lemma kboWeakCollision_def {d : ℕ} (η : ℝ) (kind : DiffusionKind)
    (ν_F σ_F : ℝ) (xHat : EuclideanSpace ℝ (Fin d))
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    kboWeakCollision η kind ν_F σ_F xHat f φ ξ =
      η * ∫ x, (φ (kboBinaryStep ν_F σ_F (diffusionMatrix kind) xHat x ξ) - φ x) * f x ∂volume :=
  rfl

/-- Figure 1 Arrow 2 (`KBO → Mean field CBO`, Rademacher average). -/
theorem tendsto_kboWeakCollision_rademacher {d : ℕ} (kind : DiffusionKind)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M₂ : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hbound₁ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ φ z‖ ≤ M₁)
    (hbound₂ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂)
    (ν_F σ_F : ℝ) (xHat : EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_c2 : ContDiff ℝ 2 f)
    (hm_poly : ∀ k : ℕ, k ≤ 4 → Integrable (fun x ↦ ‖x‖ ^ k * f x) volume)
    (hdf : Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * ‖fderiv ℝ f x‖) volume)
    (hdd : Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * ‖fderiv ℝ (fderiv ℝ f) x‖) volume) :
    Tendsto (fun ε : ℝ ↦ (1 / (2 ^ d : ℝ)) * ∑ s : Fin d → Bool,
        kboWeakCollision ε⁻¹ kind (ν_F * ε) (σ_F * Real.sqrt ε) xHat f φ
          (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i)))) (𝓝[>] 0)
      (𝓝 (∫ x, φ x * ((σ_F ^ 2 / 2) * matrixDiffusionLaplacian
        (followerDiffusionTensor kind xHat f) x -
        ν_F * divergenceField (fun y ↦ f y • (xHat - y)) x) ∂volume)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hφ₂_cd := hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hf_int : Integrable f volume := by
    simpa only [pow_zero, one_mul] using hm_poly 0 (by norm_num)
  have ht := tendsto_abstractWeakCollision_rademacher (ν := (volume : Measure E)) kind
    (hφ.differentiable (by norm_num)) (hφ₂_cd.differentiable (by norm_num))
    (hφ₂_cd.continuous_fderiv (by norm_num)) hbound₁ hbound₂ xHat
    (xOf := fun x ↦ x) (xStarOf := fun _ ↦ xHat) measurable_id measurable_const hf_nonneg hf_int
    (by simpa only [pow_one] using hm_poly 1 (by norm_num)) (hf_int.const_mul ‖xHat‖)
    (hm_poly 2 (by norm_num)) (hf_int.const_mul (‖xHat‖ ^ 2)) ν_F σ_F
  rwa [integral_drift_plus_laplacian_eq_strong kind hφ hbound₁ hbound₂ ν_F σ_F xHat xHat hf_nonneg
    hf_c2 hm_poly hdf hdd] at ht

/-- Figure 1 Arrow 2 (`KBO → Mean field CBO`, Gaussian average). -/
theorem tendsto_kboWeakCollision_gaussian {d : ℕ} (kind : DiffusionKind)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M₂ : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hbound₁ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ φ z‖ ≤ M₁)
    (hbound₂ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂)
    (ν_F σ_F : ℝ) (xHat : EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_c2 : ContDiff ℝ 2 f)
    (hm_poly : ∀ k : ℕ, k ≤ 4 → Integrable (fun x ↦ ‖x‖ ^ k * f x) volume)
    (hdf : Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * ‖fderiv ℝ f x‖) volume)
    (hdd : Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * ‖fderiv ℝ (fderiv ℝ f) x‖) volume) :
    Tendsto (fun ε : ℝ ↦ ∫ ξ : EuclideanSpace ℝ (Fin d),
        kboWeakCollision ε⁻¹ kind (ν_F * ε) (σ_F * Real.sqrt ε) xHat f φ ξ
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))) (𝓝[>] 0)
      (𝓝 (∫ x, φ x * ((σ_F ^ 2 / 2) * matrixDiffusionLaplacian
        (followerDiffusionTensor kind xHat f) x -
        ν_F * divergenceField (fun y ↦ f y • (xHat - y)) x) ∂volume)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hφ₂_cd := hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hf_int : Integrable f volume := by
    simpa only [pow_zero, one_mul] using hm_poly 0 (by norm_num)
  have ht := tendsto_abstractWeakCollision_gaussian (ν := (volume : Measure E)) kind
    (hφ.differentiable (by norm_num)) (hφ₂_cd.differentiable (by norm_num))
    (hφ₂_cd.continuous_fderiv (by norm_num)) hbound₁ hbound₂ xHat
    (xOf := fun x ↦ x) (xStarOf := fun _ ↦ xHat) measurable_id measurable_const hf_nonneg hf_int
    (by simpa only [pow_one] using hm_poly 1 (by norm_num)) (hf_int.const_mul ‖xHat‖)
    (hm_poly 2 (by norm_num)) (hf_int.const_mul (‖xHat‖ ^ 2)) ν_F σ_F
  rwa [integral_drift_plus_laplacian_eq_strong kind hφ hbound₁ hbound₂ ν_F σ_F xHat xHat hf_nonneg
    hf_c2 hm_poly hdf hdd] at ht

end Papers.arxiv_2306_09199
