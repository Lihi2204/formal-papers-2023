module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Dazhi He, Liang
   Qian, Yin Xu, Meixia Tao, Wenjun Zhang, "CDDM: Channel Denoising Diffusion Models for
   Wireless Communications", arXiv:2305.09161 (v1), https://arxiv.org/abs/2305.09161. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09161.ForwardDiffusion

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# CDDM Exact Markov Bayes Reverse Posterior

This module formalizes the exact Markov Bayes reverse posterior kernel
$q(\mathbf{x}_{t-1} \mid \mathbf{x}_t, \mathbf{x}_0, \mathbf{h_r}) =
\mathcal{N}(\tilde{\mathbf{\mu}}_t(\mathbf{x}_t, \mathbf{x}_0), \tilde{\beta}_t \mathbf{W_n}^2)$
in Section II.B of Tong Wu, Zhiyong Chen, Dazhi He, Liang Qian, Yin Xu, Meixia Tao, and Wenjun
Zhang, *CDDM: Channel Denoising Diffusion Models for Wireless Communications*
(`arXiv:2305.09161v1`), repairing the zero-variance formula in eq. (26) and establishing its
marginal consistency and forward-backward Bayes disintegration symmetry under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_09161.markovPosteriorVar` / `markovPosteriorMean`: exact posterior variance
  factor $\tilde{\beta}_t$ and mean $\tilde{\mathbf{\mu}}_t(\mathbf{x}_t, \mathbf{x}_0)$.
* `Papers.arxiv_2305_09161.markovPosteriorKernel`: Markov kernel for the exact Gaussian Bayes
  posterior $q(\mathbf{x}_{t-1} \mid \mathbf{x}_t, \mathbf{x}_0, \mathbf{h_r})$.
* `Papers.arxiv_2305_09161.bind_forwardMarginalKernel_markovPosteriorKernel`: marginal
  consistency `(forwardMarginalKernel α W_n t x_0).bind (markovPosteriorKernel α W_n t x_0) =
  forwardMarginalKernel α W_n (t - 1) x_0`.
* `Papers.arxiv_2305_09161.compProd_forwardMarginalKernel_forwardTransitionKernel_eq_swap`:
  exact forward-backward Bayes disintegration symmetry.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_09161

open MeasureTheory ProbabilityTheory InformationTheory
open scoped MatrixOrder NNReal BigOperators RealInnerProductSpace

section MarkovPosterior

/-- Scalar posterior variance factor `\tilde{\beta}_t = \frac{1 - \bar{\alpha}_{t-1}}{1 -
\bar{\alpha}_t}(1 - \alpha_t)` of the exact Markov Bayes reverse kernel (`\label{x_t}` + Bayes
rule, repairing the zero variance in eq. (26)). -/
def markovPosteriorVar (α : ℕ → ℝ) (t : ℕ) : ℝ :=
  ((1 - alphaBar α (t - 1)) / (1 - alphaBar α t)) * (1 - α t)

theorem markovPosteriorVar_def (α : ℕ → ℝ) (t : ℕ) :
    markovPosteriorVar α t = ((1 - alphaBar α (t - 1)) / (1 - alphaBar α t)) * (1 - α t) := by
  dsimp [markovPosteriorVar]

@[simp]
theorem markovPosteriorVar_one (α : ℕ → ℝ) : markovPosteriorVar α 1 = 0 := by
  simp [markovPosteriorVar]

theorem markovPosteriorVar_nonneg {α : ℕ → ℝ} {T t : ℕ}
    (hα : IsValidNoiseSchedule α T) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    0 ≤ markovPosteriorVar α t := by
  have hα' := (isValidNoiseSchedule_def α T).mp hα
  have h1 : 0 ≤ 1 - alphaBar α (t - 1) := sub_nonneg.mpr (alphaBar_le_one hα (by omega))
  have h2 : 0 ≤ 1 - alphaBar α t := sub_nonneg.mpr (alphaBar_le_one hα htT)
  have h3 : 0 ≤ 1 - α t := sub_nonneg.mpr (hα' t (Finset.mem_Icc.mpr ⟨ht1, htT⟩)).2.le
  dsimp [markovPosteriorVar]; positivity

theorem markovPosteriorVar_pos {α : ℕ → ℝ} {T t : ℕ}
    (hα : IsValidNoiseSchedule α T) (ht2 : 2 ≤ t) (htT : t ≤ T) :
    0 < markovPosteriorVar α t := by
  have hα' := (isValidNoiseSchedule_def α T).mp hα
  have h1 : 0 < 1 - alphaBar α (t - 1) := sub_pos.mpr (alphaBar_lt_one hα (by omega) (by omega))
  have h2 : 0 < 1 - alphaBar α t := sub_pos.mpr (alphaBar_lt_one hα (by omega) htT)
  have h3 : 0 < 1 - α t := sub_pos.mpr (hα' t (Finset.mem_Icc.mpr ⟨by omega, htT⟩)).2
  dsimp [markovPosteriorVar]; positivity

/-- Exact Bayes posterior mean `\tilde{\mathbf{\mu}}_t(\mathbf{x}_t, \mathbf{x}_0)`. -/
def markovPosteriorMean {κ : Type*}
    (α : ℕ → ℝ) (t : ℕ) (x_t x_0 : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  ((Real.sqrt (α t) * (1 - alphaBar α (t - 1))) / (1 - alphaBar α t)) • x_t +
    ((Real.sqrt (alphaBar α (t - 1)) * (1 - α t)) / (1 - alphaBar α t)) • x_0

theorem markovPosteriorMean_def {κ : Type*}
    (α : ℕ → ℝ) (t : ℕ) (x_t x_0 : EuclideanSpace ℝ κ) :
    markovPosteriorMean α t x_t x_0 =
      ((Real.sqrt (α t) * (1 - alphaBar α (t - 1))) / (1 - alphaBar α t)) • x_t +
        ((Real.sqrt (alphaBar α (t - 1)) * (1 - α t)) / (1 - alphaBar α t)) • x_0 := by
  dsimp [markovPosteriorMean]

/-- Exact Markov Bayes posterior kernel
`q(\mathbf{x}_{t-1} \mid \mathbf{x}_t, \mathbf{x}_0, \mathbf{h_r}) =
\mathcal{N}(\tilde{\mathbf{\mu}}_t(\mathbf{x}_t, \mathbf{x}_0), \tilde{\beta}_t \mathbf{W_n}^2)`
repairing eq. (26). -/
def markovPosteriorKernel {κ : Type*} [Fintype κ] [DecidableEq κ]
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (t : ℕ) (x_0 : EuclideanSpace ℝ κ) :
    Kernel (EuclideanSpace ℝ κ) (EuclideanSpace ℝ κ) where
  toFun x_t :=
    multivariateGaussian (markovPosteriorMean α t x_t x_0) (markovPosteriorVar α t • W_n ^ 2)
  measurable' := by
    have hfun :
        (fun x_t ↦ multivariateGaussian (markovPosteriorMean α t x_t x_0)
          (markovPosteriorVar α t • W_n ^ 2)) =
        (Function.uncurry (multivariateGaussian (ι := κ))) ∘
          fun x_t : EuclideanSpace ℝ κ ↦
            (markovPosteriorMean α t x_t x_0, markovPosteriorVar α t • W_n ^ 2) := rfl
    rw [hfun]
    refine ProbabilityTheory.measurable_multivariateGaussian.comp
      (Measurable.prodMk ?_ measurable_const)
    rw [funext fun x_t ↦ markovPosteriorMean_def α t x_t x_0]
    fun_prop

theorem markovPosteriorKernel_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (t : ℕ) (x_0 : EuclideanSpace ℝ κ) :
    (markovPosteriorKernel α W_n t x_0 : EuclideanSpace ℝ κ → Measure (EuclideanSpace ℝ κ)) =
      fun x_t ↦ multivariateGaussian (markovPosteriorMean α t x_t x_0)
        (markovPosteriorVar α t • W_n ^ 2) := by
  dsimp [markovPosteriorKernel]

@[simp]
theorem markovPosteriorKernel_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (t : ℕ) (x_0 x_t : EuclideanSpace ℝ κ) :
    markovPosteriorKernel α W_n t x_0 x_t =
      multivariateGaussian (markovPosteriorMean α t x_t x_0)
        (markovPosteriorVar α t • W_n ^ 2) := by
  dsimp [markovPosteriorKernel]

theorem measurable_markovPosteriorKernel {κ : Type*} [Fintype κ] [DecidableEq κ]
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (t : ℕ) (x_0 : EuclideanSpace ℝ κ) :
    Measurable (markovPosteriorKernel α W_n t x_0) :=
  (markovPosteriorKernel α W_n t x_0).measurable

instance isMarkovKernel_markovPosteriorKernel {κ : Type*} [Fintype κ] [DecidableEq κ]
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (t : ℕ) (x_0 : EuclideanSpace ℝ κ) :
    IsMarkovKernel (markovPosteriorKernel α W_n t x_0) where
  isProbabilityMeasure x_t := by rw [markovPosteriorKernel_apply]; infer_instance

private lemma posSemidef_smul_sq_of_isSymm' {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W_n : Matrix κ κ ℝ} (hWn : W_n.IsSymm) {c : ℝ} (hc : 0 ≤ c) :
    (c • W_n ^ 2).PosSemidef := by
  have hsq : W_n ^ 2 = W_n.conjTranspose * W_n := by
    rw [sq, Matrix.conjTranspose_eq_transpose_of_trivial, hWn.eq]
  rw [hsq]; exact (Matrix.posSemidef_conjTranspose_mul_self W_n).smul hc

private lemma posterior_mean_coeff_id {α : ℕ → ℝ} {T k : ℕ}
    (hα : IsValidNoiseSchedule α T) (hkT : k + 1 ≤ T) :
    ((Real.sqrt (α (k + 1)) * (1 - alphaBar α k)) / (1 - alphaBar α (k + 1))) *
        Real.sqrt (alphaBar α (k + 1)) +
      ((Real.sqrt (alphaBar α k) * (1 - α (k + 1))) / (1 - alphaBar α (k + 1))) =
    Real.sqrt (alphaBar α k) := by
  have hα' := (isValidNoiseSchedule_def α T).mp hα
  have hα_pos : 0 ≤ α (k + 1) := (hα' (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hkT⟩)).1.le
  have hbar_pos : 0 ≤ alphaBar α k := (alphaBar_pos hα (by omega)).le
  have hne : 1 - alphaBar α (k + 1) ≠ 0 :=
    (sub_pos.mpr (alphaBar_lt_one hα (by omega) hkT)).ne'
  rw [alphaBar_succ, Real.sqrt_mul hbar_pos]
  have hsq : Real.sqrt (α (k + 1)) * (Real.sqrt (alphaBar α k) * Real.sqrt (α (k + 1))) =
      Real.sqrt (alphaBar α k) * α (k + 1) := by
    calc Real.sqrt (α (k + 1)) * (Real.sqrt (alphaBar α k) * Real.sqrt (α (k + 1)))
        = Real.sqrt (alphaBar α k) * (Real.sqrt (α (k + 1)) * Real.sqrt (α (k + 1))) := by ring
      _ = Real.sqrt (alphaBar α k) * α (k + 1) := by rw [Real.mul_self_sqrt hα_pos]
  calc ((Real.sqrt (α (k + 1)) * (1 - alphaBar α k)) / (1 - alphaBar α k * α (k + 1))) *
          (Real.sqrt (alphaBar α k) * Real.sqrt (α (k + 1))) +
        ((Real.sqrt (alphaBar α k) * (1 - α (k + 1))) / (1 - alphaBar α k * α (k + 1)))
      = ((1 - alphaBar α k) * (Real.sqrt (α (k + 1)) *
          (Real.sqrt (alphaBar α k) * Real.sqrt (α (k + 1)))) +
          Real.sqrt (alphaBar α k) * (1 - α (k + 1))) / (1 - alphaBar α k * α (k + 1)) := by ring
    _ = (Real.sqrt (alphaBar α k) * (1 - alphaBar α k * α (k + 1))) /
          (1 - alphaBar α k * α (k + 1)) := by rw [hsq]; ring
    _ = Real.sqrt (alphaBar α k) := by rw [← alphaBar_succ]; exact mul_div_cancel_right₀ _ hne

private lemma posterior_var_coeff_id {α : ℕ → ℝ} {T k : ℕ}
    (hα : IsValidNoiseSchedule α T) (hkT : k + 1 ≤ T) :
    markovPosteriorVar α (k + 1) +
      ((Real.sqrt (α (k + 1)) * (1 - alphaBar α k)) / (1 - alphaBar α (k + 1))) ^ 2 *
        (1 - alphaBar α (k + 1)) =
    1 - alphaBar α k := by
  have hα' := (isValidNoiseSchedule_def α T).mp hα
  have hα_pos : 0 ≤ α (k + 1) := (hα' (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hkT⟩)).1.le
  have hne : 1 - alphaBar α (k + 1) ≠ 0 :=
    (sub_pos.mpr (alphaBar_lt_one hα (by omega) hkT)).ne'
  rw [markovPosteriorVar_def, Nat.succ_sub_one]
  have hsq : Real.sqrt (α (k + 1)) ^ 2 = α (k + 1) := Real.sq_sqrt hα_pos
  calc ((1 - alphaBar α k) / (1 - alphaBar α (k + 1))) * (1 - α (k + 1)) +
        ((Real.sqrt (α (k + 1)) * (1 - alphaBar α k)) / (1 - alphaBar α (k + 1))) ^ 2 *
          (1 - alphaBar α (k + 1))
      = ((1 - alphaBar α k) *
          ((1 - α (k + 1)) + Real.sqrt (α (k + 1)) ^ 2 * (1 - alphaBar α k))) /
          (1 - alphaBar α (k + 1)) := by field_simp
    _ = ((1 - alphaBar α k) * (1 - alphaBar α (k + 1))) / (1 - alphaBar α (k + 1)) := by
          rw [hsq, alphaBar_succ]; ring
    _ = 1 - alphaBar α k := mul_div_cancel_right₀ _ hne

/-- Marginal consistency of the exact Markov Bayes posterior kernel:
`(forwardMarginalKernel α W_n t x_0).bind (markovPosteriorKernel α W_n t x_0) =
forwardMarginalKernel α W_n (t - 1) x_0` for symmetric `W_n` and `1 ≤ t ≤ T`. -/
theorem bind_forwardMarginalKernel_markovPosteriorKernel
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (hWn : W_n.IsSymm)
    {T t : ℕ} (hα : IsValidNoiseSchedule α T) (ht1 : 1 ≤ t) (htT : t ≤ T)
    (x_0 : EuclideanSpace ℝ κ) :
    (forwardMarginalKernel α W_n t x_0).bind (markovPosteriorKernel α W_n t x_0) =
      forwardMarginalKernel α W_n (t - 1) x_0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  have hS_post : (markovPosteriorVar α (k + 1) • W_n ^ 2).PosSemidef :=
    posSemidef_smul_sq_of_isSymm' hWn (markovPosteriorVar_nonneg hα (by omega) htT)
  have hS_curr : ((1 - alphaBar α (k + 1)) • W_n ^ 2).PosSemidef :=
    posSemidef_smul_sq_of_isSymm' hWn (sub_nonneg.mpr (alphaBar_le_one hα htT))
  have hS_prev : ((1 - alphaBar α k) • W_n ^ 2).PosSemidef :=
    posSemidef_smul_sq_of_isSymm' hWn (sub_nonneg.mpr (alphaBar_le_one hα (by omega)))
  have hmeas : AEMeasurable (markovPosteriorKernel α W_n (k + 1) x_0)
      (forwardMarginalKernel α W_n (k + 1) x_0) :=
    (measurable_markovPosteriorKernel α W_n (k + 1) x_0).aemeasurable
  have hprob_curr : IsProbabilityMeasure (forwardMarginalKernel α W_n (k + 1) x_0) := by
    rw [forwardMarginalKernel_def]; infer_instance
  have hprob_prev : IsProbabilityMeasure (forwardMarginalKernel α W_n k x_0) := by
    rw [forwardMarginalKernel_def]; infer_instance
  have hprob_bind : IsProbabilityMeasure
      ((forwardMarginalKernel α W_n (k + 1) x_0).bind (markovPosteriorKernel α W_n (k + 1) x_0)) :=
    MeasureTheory.isProbabilityMeasure_bind hmeas
      (Filter.Eventually.of_forall fun _ ↦ inferInstance)
  let a : ℝ := (Real.sqrt (α (k + 1)) * (1 - alphaBar α k)) / (1 - alphaBar α (k + 1))
  let b : ℝ := (Real.sqrt (alphaBar α k) * (1 - α (k + 1))) / (1 - alphaBar α (k + 1))
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [Measure.charFun_bind _ hmeas]
  have hchar_post : ∀ x : EuclideanSpace ℝ κ,
      charFun (markovPosteriorKernel α W_n (k + 1) x_0 x) u =
        Complex.exp (↑(b * inner ℝ u x_0) * Complex.I -
            ↑(u.ofLp ⬝ᵥ (markovPosteriorVar α (k + 1) • W_n ^ 2).mulVec u.ofLp) / 2) *
          Complex.exp (↑(inner ℝ x (a • u)) * Complex.I) := by
    intro x
    rw [markovPosteriorKernel_apply, ProbabilityTheory.charFun_multivariateGaussian hS_post u,
      ← Complex.exp_add]
    congr 1
    have hmean : inner ℝ u (markovPosteriorMean α (k + 1) x x_0) =
        b * inner ℝ u x_0 + inner ℝ x (a • u) := by
      rw [markovPosteriorMean_def, Nat.succ_sub_one, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, ← real_inner_comm x u]
      dsimp [a, b]; ring
    rw [hmean]; push_cast; ring
  simp_rw [hchar_post]
  rw [MeasureTheory.integral_const_mul, ← MeasureTheory.charFun_apply,
    forwardMarginalKernel_def, ProbabilityTheory.charFun_multivariateGaussian hS_curr,
    forwardMarginalKernel_def, ProbabilityTheory.charFun_multivariateGaussian hS_prev,
    ← Complex.exp_add]
  congr 1
  have hinner_m :
      b * inner ℝ u x_0 + inner ℝ (a • u) (Real.sqrt (alphaBar α (k + 1)) • x_0) =
        inner ℝ u (Real.sqrt (alphaBar α k) • x_0) := by
    have hcoeff : a * Real.sqrt (alphaBar α (k + 1)) + b = Real.sqrt (alphaBar α k) :=
      posterior_mean_coeff_id hα htT
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    linear_combination hcoeff * inner ℝ u x_0
  have hquad :
      (u.ofLp ⬝ᵥ (markovPosteriorVar α (k + 1) • W_n ^ 2).mulVec u.ofLp) +
        ((a • u).ofLp ⬝ᵥ ((1 - alphaBar α (k + 1)) • W_n ^ 2).mulVec (a • u).ofLp) =
      u.ofLp ⬝ᵥ ((1 - alphaBar α k) • W_n ^ 2).mulVec u.ofLp := by
    simp only [WithLp.ofLp_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    have hc := posterior_var_coeff_id hα htT
    calc markovPosteriorVar α (k + 1) * (u.ofLp ⬝ᵥ (W_n ^ 2).mulVec u.ofLp) +
          a * ((1 - alphaBar α (k + 1)) * (a * (u.ofLp ⬝ᵥ (W_n ^ 2).mulVec u.ofLp)))
        = (markovPosteriorVar α (k + 1) + a ^ 2 * (1 - alphaBar α (k + 1))) *
            (u.ofLp ⬝ᵥ (W_n ^ 2).mulVec u.ofLp) := by ring
      _ = (1 - alphaBar α k) * (u.ofLp ⬝ᵥ (W_n ^ 2).mulVec u.ofLp) := by rw [hc]
  have hinner_mC :
      (↑(b * inner ℝ u x_0) : ℂ) +
        ↑(inner ℝ (a • u) (Real.sqrt (alphaBar α (k + 1)) • x_0)) =
      ↑(inner ℝ u (Real.sqrt (alphaBar α k) • x_0)) := by exact_mod_cast hinner_m
  have hquadC :
      (↑(u.ofLp ⬝ᵥ (markovPosteriorVar α (k + 1) • W_n ^ 2).mulVec u.ofLp) : ℂ) +
        ↑((a • u).ofLp ⬝ᵥ ((1 - alphaBar α (k + 1)) • W_n ^ 2).mulVec (a • u).ofLp) =
      ↑(u.ofLp ⬝ᵥ ((1 - alphaBar α k) • W_n ^ 2).mulVec u.ofLp) := by exact_mod_cast hquad
  linear_combination hinner_mC * Complex.I - hquadC / 2

private lemma charFun_compProd_map_sumEquivProd_symm
    {κ : Type*} [Fintype κ]
    (μ : Measure (EuclideanSpace ℝ κ)) [IsProbabilityMeasure μ]
    (K : Kernel (EuclideanSpace ℝ κ) (EuclideanSpace ℝ κ)) [IsMarkovKernel K]
    (u : EuclideanSpace ℝ (κ ⊕ κ)) :
    charFun ((μ ⊗ₘ K).map EuclideanSpace.sumEquivProd.symm) u =
      ∫ x, Complex.exp (↑(inner ℝ x (EuclideanSpace.sumEquivProd u).1) * Complex.I) *
        charFun (K x) (EuclideanSpace.sumEquivProd u).2 ∂μ := by
  let e := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := κ) (κ := κ)).symm
  have hint : Integrable (fun p ↦ Complex.exp (↑(inner ℝ (e p) u) * Complex.I)) (μ ⊗ₘ K) :=
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun p ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  rw [MeasureTheory.charFun_apply, integral_map e.continuous.measurable.aemeasurable (by fun_prop),
    MeasureTheory.Measure.integral_compProd hint]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hinner : ∀ y : EuclideanSpace ℝ κ,
      inner ℝ (e (x, y)) u =
        inner ℝ x (EuclideanSpace.sumEquivProd u).1 +
          inner ℝ y (EuclideanSpace.sumEquivProd u).2 := by
    intro y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fintype.sum_sum_type, e, EuclideanSpace.sumEquivProd]; rfl
  simp_rw [hinner]
  have hexp : ∀ y : EuclideanSpace ℝ κ,
      Complex.exp (↑(inner ℝ x (EuclideanSpace.sumEquivProd u).1 +
          inner ℝ y (EuclideanSpace.sumEquivProd u).2) * Complex.I) =
        Complex.exp (↑(inner ℝ x (EuclideanSpace.sumEquivProd u).1) * Complex.I) *
          Complex.exp (↑(inner ℝ y (EuclideanSpace.sumEquivProd u).2) * Complex.I) := by
    intro y; push_cast; rw [add_mul, Complex.exp_add]
  simp_rw [hexp]; rw [MeasureTheory.integral_const_mul, ← MeasureTheory.charFun_apply]

/-- Exact Bayes disintegration symmetry of the forward-backward Gaussian Markov pair. -/
theorem compProd_forwardMarginalKernel_forwardTransitionKernel_eq_swap
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (hWn : W_n.IsSymm)
    {T k : ℕ} (hα : IsValidNoiseSchedule α T) (hkT : k + 1 ≤ T)
    (x_0 : EuclideanSpace ℝ κ) :
    (forwardMarginalKernel α W_n k x_0).compProd
        ⟨forwardTransitionKernel α W_n (k + 1),
          measurable_forwardTransitionKernel α W_n (k + 1)⟩ =
      ((forwardMarginalKernel α W_n (k + 1) x_0).compProd
        (markovPosteriorKernel α W_n (k + 1) x_0)).map Prod.swap := by
  have hα' := (isValidNoiseSchedule_def α T).mp hα
  let K_fwd : Kernel (EuclideanSpace ℝ κ) (EuclideanSpace ℝ κ) :=
    ⟨forwardTransitionKernel α W_n (k + 1), measurable_forwardTransitionKernel α W_n (k + 1)⟩
  have hK_fwd_prob : IsMarkovKernel K_fwd := ⟨fun x ↦ by
    change IsProbabilityMeasure (forwardTransitionKernel α W_n (k + 1) x)
    rw [forwardTransitionKernel_def]; infer_instance⟩
  have hprob_k : IsProbabilityMeasure (forwardMarginalKernel α W_n k x_0) := by
    rw [forwardMarginalKernel_def]; infer_instance
  have hprob_k1 : IsProbabilityMeasure (forwardMarginalKernel α W_n (k + 1) x_0) := by
    rw [forwardMarginalKernel_def]; infer_instance
  let e := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := κ) (κ := κ)).symm
  suffices hmap : ((forwardMarginalKernel α W_n k x_0).compProd K_fwd).map e =
      (((forwardMarginalKernel α W_n (k + 1) x_0).compProd
        (markovPosteriorKernel α W_n (k + 1) x_0)).map Prod.swap).map e by
    have h1 := congrArg (Measure.map EuclideanSpace.sumEquivProd) hmap
    have hcomp : (⇑EuclideanSpace.sumEquivProd ∘ ⇑e) = id :=
      funext fun p ↦ EuclideanSpace.sumEquivProd.apply_symm_apply p
    rw [Measure.map_map EuclideanSpace.sumEquivProd.continuous.measurable e.continuous.measurable,
      Measure.map_map EuclideanSpace.sumEquivProd.continuous.measurable e.continuous.measurable,
      hcomp] at h1
    simpa only [Measure.map_id] using h1
  rw [Measure.map_map e.continuous.measurable measurable_swap]
  have hS_step : ((1 - α (k + 1)) • W_n ^ 2).PosSemidef := posSemidef_smul_sq_of_isSymm' hWn
    (sub_nonneg.mpr (hα' (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hkT⟩)).2.le)
  have hS_prev : ((1 - alphaBar α k) • W_n ^ 2).PosSemidef :=
    posSemidef_smul_sq_of_isSymm' hWn (sub_nonneg.mpr (alphaBar_le_one hα (by omega)))
  have hS_curr : ((1 - alphaBar α (k + 1)) • W_n ^ 2).PosSemidef :=
    posSemidef_smul_sq_of_isSymm' hWn (sub_nonneg.mpr (alphaBar_le_one hα hkT))
  have hS_post : (markovPosteriorVar α (k + 1) • W_n ^ 2).PosSemidef :=
    posSemidef_smul_sq_of_isSymm' hWn (markovPosteriorVar_nonneg hα (by omega) hkT)
  have hα_pos : 0 ≤ α (k + 1) := (hα' (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hkT⟩)).1.le
  have hbar_pos : 0 ≤ alphaBar α k := (alphaBar_pos hα (by omega)).le
  let a : ℝ := (Real.sqrt (α (k + 1)) * (1 - alphaBar α k)) / (1 - alphaBar α (k + 1))
  let b : ℝ := (Real.sqrt (alphaBar α k) * (1 - α (k + 1))) / (1 - alphaBar α (k + 1))
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  set u₁ := (EuclideanSpace.sumEquivProd u).1
  set u₂ := (EuclideanSpace.sumEquivProd u).2
  have hLHS :
      charFun (((forwardMarginalKernel α W_n k x_0).compProd K_fwd).map e) u =
        charFun (forwardMarginalKernel α W_n k x_0) (u₁ + Real.sqrt (α (k + 1)) • u₂) *
          Complex.exp (-(↑(u₂.ofLp ⬝ᵥ ((1 - α (k + 1)) • W_n ^ 2).mulVec u₂.ofLp) / 2)) := by
    rw [charFun_compProd_map_sumEquivProd_symm]
    have hstep : ∀ x : EuclideanSpace ℝ κ,
        Complex.exp (↑(inner ℝ x u₁) * Complex.I) * charFun (K_fwd x) u₂ =
        Complex.exp (-(↑(u₂.ofLp ⬝ᵥ ((1 - α (k + 1)) • W_n ^ 2).mulVec u₂.ofLp) / 2)) *
          Complex.exp (↑(inner ℝ x (u₁ + Real.sqrt (α (k + 1)) • u₂)) * Complex.I) := by
      intro x
      change Complex.exp (↑(inner ℝ x u₁) * Complex.I) *
        charFun (forwardTransitionKernel α W_n (k + 1) x) u₂ = _
      rw [forwardTransitionKernel_def, ProbabilityTheory.charFun_multivariateGaussian hS_step u₂,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hlin : inner ℝ x u₁ + inner ℝ u₂ (Real.sqrt (α (k + 1)) • x) =
          inner ℝ x (u₁ + Real.sqrt (α (k + 1)) • u₂) := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm u₂ x]
      have hlinC : (↑(inner ℝ x u₁) : ℂ) + ↑(inner ℝ u₂ (Real.sqrt (α (k + 1)) • x)) =
          ↑(inner ℝ x (u₁ + Real.sqrt (α (k + 1)) • u₂)) := by exact_mod_cast hlin
      linear_combination hlinC * Complex.I
    rw [integral_congr_ae (ae_of_all _ hstep),
      MeasureTheory.integral_const_mul, ← MeasureTheory.charFun_apply, mul_comm]
  have hRHS :
      charFun (((forwardMarginalKernel α W_n (k + 1) x_0).compProd
        (markovPosteriorKernel α W_n (k + 1) x_0)).map (e ∘ Prod.swap)) u =
        charFun (forwardMarginalKernel α W_n (k + 1) x_0) (u₂ + a • u₁) *
          Complex.exp (↑(b * inner ℝ u₁ x_0) * Complex.I -
            ↑(u₁.ofLp ⬝ᵥ (markovPosteriorVar α (k + 1) • W_n ^ 2).mulVec u₁.ofLp) / 2) := by
    have hint : Integrable
        (fun p ↦ Complex.exp (↑(inner ℝ ((e ∘ Prod.swap) p) u) * Complex.I))
        ((forwardMarginalKernel α W_n (k + 1) x_0).compProd
          (markovPosteriorKernel α W_n (k + 1) x_0)) :=
      Integrable.of_bound (by fun_prop) 1
        (ae_of_all _ fun p ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    rw [MeasureTheory.charFun_apply,
      integral_map (e.continuous.measurable.comp measurable_swap).aemeasurable (by fun_prop),
      MeasureTheory.Measure.integral_compProd hint]
    have hstep : ∀ y : EuclideanSpace ℝ κ,
        (∫ x, Complex.exp (↑(inner ℝ ((e ∘ Prod.swap) (y, x)) u) * Complex.I)
          ∂(markovPosteriorKernel α W_n (k + 1) x_0 y)) =
        Complex.exp (↑(b * inner ℝ u₁ x_0) * Complex.I -
            ↑(u₁.ofLp ⬝ᵥ (markovPosteriorVar α (k + 1) • W_n ^ 2).mulVec u₁.ofLp) / 2) *
          Complex.exp (↑(inner ℝ y (u₂ + a • u₁)) * Complex.I) := by
      intro y
      have hinner : ∀ x : EuclideanSpace ℝ κ,
          inner ℝ ((e ∘ Prod.swap) (y, x)) u = inner ℝ y u₂ + inner ℝ x u₁ := by
        intro x
        simp only [Function.comp_apply, Prod.swap_prod_mk,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fintype.sum_sum_type]
        rw [add_comm]; rfl
      simp_rw [hinner]
      have hexp : ∀ x : EuclideanSpace ℝ κ,
          Complex.exp (↑(inner ℝ y u₂ + inner ℝ x u₁) * Complex.I) =
            Complex.exp (↑(inner ℝ y u₂) * Complex.I) *
              Complex.exp (↑(inner ℝ x u₁) * Complex.I) := by
        intro x; push_cast; rw [add_mul, Complex.exp_add]
      simp_rw [hexp]
      rw [MeasureTheory.integral_const_mul, ← MeasureTheory.charFun_apply,
        markovPosteriorKernel_apply, ProbabilityTheory.charFun_multivariateGaussian hS_post u₁,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hmean : inner ℝ y u₂ + inner ℝ u₁ (markovPosteriorMean α (k + 1) y x_0) =
          b * inner ℝ u₁ x_0 + inner ℝ y (u₂ + a • u₁) := by
        rw [markovPosteriorMean_def, Nat.succ_sub_one, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_comm u₁ y]
        dsimp [a, b]; ring
      have hmeanC :
          (↑(inner ℝ y u₂) : ℂ) + ↑(inner ℝ u₁ (markovPosteriorMean α (k + 1) y x_0)) =
            ↑(b * inner ℝ u₁ x_0) + ↑(inner ℝ y (u₂ + a • u₁)) := by exact_mod_cast hmean
      linear_combination hmeanC * Complex.I
    simp_rw [hstep]; rw [MeasureTheory.integral_const_mul, ← MeasureTheory.charFun_apply, mul_comm]
  rw [hLHS, hRHS, forwardMarginalKernel_def, forwardMarginalKernel_def,
    ProbabilityTheory.charFun_multivariateGaussian hS_prev,
    ProbabilityTheory.charFun_multivariateGaussian hS_curr, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hmean_eq :
      inner ℝ (u₁ + Real.sqrt (α (k + 1)) • u₂) (Real.sqrt (alphaBar α k) • x_0) =
        inner ℝ (u₂ + a • u₁) (Real.sqrt (alphaBar α (k + 1)) • x_0) + b * inner ℝ u₁ x_0 := by
    have hcoeff : a * Real.sqrt (alphaBar α (k + 1)) + b = Real.sqrt (alphaBar α k) :=
      posterior_mean_coeff_id hα hkT
    rw [alphaBar_succ, Real.sqrt_mul hbar_pos] at hcoeff
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      alphaBar_succ, Real.sqrt_mul hbar_pos]
    linear_combination -hcoeff * inner ℝ u₁ x_0
  let B : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℝ :=
    fun v w ↦ v.ofLp ⬝ᵥ (W_n ^ 2).mulVec w.ofLp
  have hB_symm : ∀ v w, B v w = B w v := by
    intro v w
    have hsq_symm : (W_n ^ 2).transpose = W_n ^ 2 := by rw [sq, Matrix.transpose_mul, hWn.eq]
    dsimp [B]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsq_symm, dotProduct_comm]
  have hquad_eq :
      ((u₁ + Real.sqrt (α (k + 1)) • u₂).ofLp ⬝ᵥ
          ((1 - alphaBar α k) • W_n ^ 2).mulVec (u₁ + Real.sqrt (α (k + 1)) • u₂).ofLp) +
        (u₂.ofLp ⬝ᵥ ((1 - α (k + 1)) • W_n ^ 2).mulVec u₂.ofLp) =
      ((u₂ + a • u₁).ofLp ⬝ᵥ
          ((1 - alphaBar α (k + 1)) • W_n ^ 2).mulVec (u₂ + a • u₁).ofLp) +
        (u₁.ofLp ⬝ᵥ (markovPosteriorVar α (k + 1) • W_n ^ 2).mulVec u₁.ofLp) := by
    have h1 : ((u₁ + Real.sqrt (α (k + 1)) • u₂).ofLp ⬝ᵥ
        ((1 - alphaBar α k) • W_n ^ 2).mulVec (u₁ + Real.sqrt (α (k + 1)) • u₂).ofLp) =
        (1 - alphaBar α k) * B (u₁ + Real.sqrt (α (k + 1)) • u₂)
          (u₁ + Real.sqrt (α (k + 1)) • u₂) := by
      dsimp [B]; simp [Matrix.smul_mulVec, dotProduct_smul]
    have h2 : (u₂.ofLp ⬝ᵥ ((1 - α (k + 1)) • W_n ^ 2).mulVec u₂.ofLp) =
        (1 - α (k + 1)) * B u₂ u₂ := by dsimp [B]; simp [Matrix.smul_mulVec, dotProduct_smul]
    have h3 : ((u₂ + a • u₁).ofLp ⬝ᵥ
        ((1 - alphaBar α (k + 1)) • W_n ^ 2).mulVec (u₂ + a • u₁).ofLp) =
        (1 - alphaBar α (k + 1)) * B (u₂ + a • u₁) (u₂ + a • u₁) := by
      dsimp [B]; simp [Matrix.smul_mulVec, dotProduct_smul]
    have h4 : (u₁.ofLp ⬝ᵥ (markovPosteriorVar α (k + 1) • W_n ^ 2).mulVec u₁.ofLp) =
        markovPosteriorVar α (k + 1) * B u₁ u₁ := by
      dsimp [B]; simp [Matrix.smul_mulVec, dotProduct_smul]
    have hB_bilin : ∀ (c : ℝ) v w,
        B (v + c • w) (v + c • w) = B v v + 2 * c * B v w + c * (c * B w w) := by
      intro c v w
      have hexp : B (v + c • w) (v + c • w) = B v v + c * B w v + c * (B v w + c * B w w) := by
        dsimp [B]
        simp only [add_dotProduct, smul_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul,
          dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [hexp, hB_symm w v]; ring
    rw [h1, h2, h3, h4, hB_bilin, hB_bilin, hB_symm u₂ u₁]
    have hc1 := posterior_var_coeff_id hα hkT
    have hc2 : a * (1 - alphaBar α (k + 1)) = Real.sqrt (α (k + 1)) * (1 - alphaBar α k) := by
      have hne : 1 - alphaBar α (k + 1) ≠ 0 :=
        (sub_pos.mpr (alphaBar_lt_one hα (by omega) hkT)).ne'
      dsimp [a]; exact div_mul_cancel₀ _ hne
    have hc3 : (1 - alphaBar α k) * (Real.sqrt (α (k + 1)) * Real.sqrt (α (k + 1))) +
        (1 - α (k + 1)) = 1 - alphaBar α (k + 1) := by
      rw [Real.mul_self_sqrt hα_pos, alphaBar_succ]; ring
    linear_combination -hc1 * B u₁ u₁ - 2 * hc2 * B u₁ u₂ + hc3 * B u₂ u₂
  have hmean_eqC :
      (↑(inner ℝ (u₁ + Real.sqrt (α (k + 1)) • u₂) (Real.sqrt (alphaBar α k) • x_0)) : ℂ) =
        ↑(inner ℝ (u₂ + a • u₁) (Real.sqrt (alphaBar α (k + 1)) • x_0)) +
          ↑(b * inner ℝ u₁ x_0) := by exact_mod_cast hmean_eq
  have hquad_eqC :
      (↑((u₁ + Real.sqrt (α (k + 1)) • u₂).ofLp ⬝ᵥ
          ((1 - alphaBar α k) • W_n ^ 2).mulVec (u₁ + Real.sqrt (α (k + 1)) • u₂).ofLp) : ℂ) +
        ↑(u₂.ofLp ⬝ᵥ ((1 - α (k + 1)) • W_n ^ 2).mulVec u₂.ofLp) =
      ↑((u₂ + a • u₁).ofLp ⬝ᵥ
          ((1 - alphaBar α (k + 1)) • W_n ^ 2).mulVec (u₂ + a • u₁).ofLp) +
        ↑(u₁.ofLp ⬝ᵥ (markovPosteriorVar α (k + 1) • W_n ^ 2).mulVec u₁.ofLp) := by
    exact_mod_cast hquad_eq
  linear_combination hmean_eqC * Complex.I - hquad_eqC / 2

end MarkovPosterior

end Papers.arxiv_2305_09161
