module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udaya Ghai, Arushi Gupta, Wenhan Xia, Karan
   Singh, Elad Hazan, "Online Nonstochastic Model-Free Reinforcement Learning", arXiv:2305.17552
   (v1), https://arxiv.org/abs/2305.17552. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Disturbance.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Algebra.MvPolynomial.PDeriv
import TauCeti.Probability.Distributions.Gaussian.MomentRecursion
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# MF-GPC Meta-Algorithm, Gaussian Score Derivation, and Discrete DMF-GPC

This module formalizes the Model-Free Gradient Perturbation Controller (MF-GPC) meta-algorithm,
its Gaussian Stein / score gradient derivation, and its discrete-action counterpart (DMF-GPC) with
softmax policies, discrete PD-1 signals, and REINFORCE policy-gradient identities, verified under
standard Lean axioms:

1. **Continuous MF-GPC meta-algorithm (`sec:algs`, `algo:generic`, `sec:grad_deriv`,
   `eq:stoch_grad`)**:
   - `Papers.arxiv_2305_17552.outerProd`: vector outer product `(u ⊗ v)_{i j} = u_i v_j`.
   - `Papers.arxiv_2305_17552.mfgpcAction`: augmented control law
     `πBase x + Optimization.dacControl h M wHat t + n`.
   - `Papers.arxiv_2305_17552.mfgpcGradTerm` and `Papers.arxiv_2305_17552.mfgpcUpdate`:
     outer-product stochastic gradient estimate and one-step parameter update.
   - `Papers.arxiv_2305_17552.gaussianScoreGradient_eq`: multivariate Gaussian Stein / score
     gradient identity for polynomial costs under `ProbabilityTheory.multivariateGaussian 0 S`.
   - `Papers.arxiv_2305_17552.deriv_integral_gaussianReal_eq` and
     `Papers.arxiv_2305_17552.deriv_integral_gaussianReal_eq_of_bound`: scalar 1D `C^1` Gaussian
     score identities via Gaussian integration by parts.
2. **Discrete state and action spaces (`sec:discrete`, `eq:discrete_policy`, `eq:pd1_discrete`,
   `algo:discrete`)**:
   - `Papers.arxiv_2305_17552.actionSimplex`, `Papers.arxiv_2305_17552.mem_actionSimplex_iff`,
     `Papers.arxiv_2305_17552.softmaxPolicy`, `Papers.arxiv_2305_17552.softmaxSimplex`,
     `Papers.arxiv_2305_17552.softmaxPolicy_pos`,
     `Papers.arxiv_2305_17552.softmaxPolicy_mem_stdSimplex`: discrete action probability simplex
     via Mathlib's `Convexity.StdSimplex` and softmax parameterization.
   - `Papers.arxiv_2305_17552.discretePd1Signal` and `Papers.arxiv_2305_17552.dmfgpcUpdate`:
     discrete temporal-difference value-gradient pseudo-disturbance signal and DMF-GPC update.
   - `Papers.arxiv_2305_17552.sum_prob_smul_gradient_log_eq_zero`,
     `Papers.arxiv_2305_17552.sum_cost_mul_prob_smul_gradient_log_eq_gradient`,
     `Papers.arxiv_2305_17552.softmax_reinforce_gradient_eq`,
     `Papers.arxiv_2305_17552.gradient_log_softmaxPolicy_eq`, and
     `Papers.arxiv_2305_17552.sum_prod_prob_smul_sum_gradient_log_eq_gradient`: REINFORCE score
     unbiasedness, single-step and multi-step policy-gradient theorems, and softmax specialization.

## Main declarations

- `Papers.arxiv_2305_17552.outerProd`, `Papers.arxiv_2305_17552.mfgpcAction`,
  `Papers.arxiv_2305_17552.mfgpcGradTerm`, `Papers.arxiv_2305_17552.mfgpcUpdate`,
  `Papers.arxiv_2305_17552.gaussianScoreGradient_eq`,
  `Papers.arxiv_2305_17552.deriv_integral_gaussianReal_eq`,
  `Papers.arxiv_2305_17552.deriv_integral_gaussianReal_eq_of_bound`.
- `Papers.arxiv_2305_17552.actionSimplex`, `Papers.arxiv_2305_17552.mem_actionSimplex_iff`,
  `Papers.arxiv_2305_17552.softmaxPolicy`, `Papers.arxiv_2305_17552.softmaxSimplex`,
  `Papers.arxiv_2305_17552.softmaxPolicy_pos`, `Papers.arxiv_2305_17552.sum_softmaxPolicy`,
  `Papers.arxiv_2305_17552.softmaxPolicy_mem_stdSimplex`,
  `Papers.arxiv_2305_17552.discretePd1Signal`, `Papers.arxiv_2305_17552.dmfgpcUpdate`,
  `Papers.arxiv_2305_17552.sum_prob_smul_gradient_log_eq_zero`,
  `Papers.arxiv_2305_17552.sum_cost_mul_prob_smul_gradient_log_eq_gradient`,
  `Papers.arxiv_2305_17552.softmax_reinforce_gradient_eq`,
  `Papers.arxiv_2305_17552.softmax_sum_prob_smul_gradient_log_eq_zero`,
  `Papers.arxiv_2305_17552.gradient_log_softmaxPolicy_eq`,
  `Papers.arxiv_2305_17552.sum_prod_prob_smul_sum_gradient_log_eq_gradient`.

## Source correspondence

- `algorithm.tex`: `\label{sec:algs}`, `\label{eq:stoch_grad}`.
- `discrete.tex`: `\label{sec:discrete}`, `\label{algo:discrete}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_17552

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal RealInnerProductSpace Topology

/-! ### 1. MF-GPC Meta-Algorithm and Outer-Product Update -/

section ContinuousMFGPC

/-- Outer product `(u ⊗ v)_{i j} = u_i v_j` of two real Euclidean vectors. -/
def outerProd {m n : ℕ} (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ u i * v j

/-- Definitional unfolding of `outerProd`. -/
theorem outerProd_def {m n : ℕ} (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    outerProd u v = Matrix.of fun i j ↦ u i * v j := rfl

/-- Entrywise evaluation of `outerProd`. -/
@[simp, grind =]
theorem outerProd_apply {m n : ℕ} (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n))
    (i : Fin m) (j : Fin n) : outerProd u v i j = u i * v j := rfl

/-- Left scalar homogeneity of `outerProd`. -/
@[simp]
theorem outerProd_smul_left {m n : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) :
    outerProd (c • u) v = c • outerProd u v := by ext i j; simp [mul_assoc]

/-- Right scalar homogeneity of `outerProd`. -/
@[simp]
theorem outerProd_smul_right {m n : ℕ} (u : EuclideanSpace ℝ (Fin m)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    outerProd u (c • v) = c • outerProd u v := by ext i j; simp [mul_left_comm]

/-- Left zero property of `outerProd`. -/
@[simp]
theorem outerProd_zero_left {m n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    outerProd (0 : EuclideanSpace ℝ (Fin m)) v = 0 := by ext i j; simp

/-- Right zero property of `outerProd`. -/
@[simp]
theorem outerProd_zero_right {m n : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    outerProd u (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext i j; simp

/-- Augmented MF-GPC action `πBase x + Optimization.dacControl h M wHat t + n` (`algo:generic`
line 3). -/
noncomputable def mfgpcAction {dx dw du : ℕ} (h : ℕ)
    (πBase : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du))
    (M : Fin h → Matrix (Fin du) (Fin dw) ℝ) (wHat : ℤ → EuclideanSpace ℝ (Fin dw)) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin dx)) (n : EuclideanSpace ℝ (Fin du)) : EuclideanSpace ℝ (Fin du) :=
  πBase x + Optimization.dacControl h M wHat t + n

/-- Definitional unfolding of `mfgpcAction`. -/
theorem mfgpcAction_def {dx dw du : ℕ} (h : ℕ)
    (πBase : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du))
    (M : Fin h → Matrix (Fin du) (Fin dw) ℝ) (wHat : ℤ → EuclideanSpace ℝ (Fin dw)) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin dx)) (n : EuclideanSpace ℝ (Fin du)) :
    mfgpcAction h πBase M wHat t x n = πBase x + Optimization.dacControl h M wHat t + n := rfl

/-- Coordinatewise evaluation of `mfgpcAction`. -/
@[simp, grind =]
theorem mfgpcAction_apply {dx dw du : ℕ} (h : ℕ)
    (πBase : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du))
    (M : Fin h → Matrix (Fin du) (Fin dw) ℝ) (wHat : ℤ → EuclideanSpace ℝ (Fin dw)) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin dx)) (n : EuclideanSpace ℝ (Fin du)) (i : Fin du) :
    mfgpcAction h πBase M wHat t x n i =
      πBase x i + Optimization.dacControl h M wHat t i + n i := rfl

/-- When the DAC parameters and exploration noise vanish, `mfgpcAction` reduces to `πBase x`. -/
@[simp]
theorem mfgpcAction_zero {dx dw du : ℕ} (h : ℕ)
    (πBase : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du))
    (wHat : ℤ → EuclideanSpace ℝ (Fin dw)) (t : ℕ) (x : EuclideanSpace ℝ (Fin dx)) :
    mfgpcAction h πBase (0 : Fin h → Matrix (Fin du) (Fin dw) ℝ) wHat t x 0 = πBase x := by
  ext i; simp [Optimization.dacControl_def]

/-- Single-sample outer-product stochastic gradient estimate for MF-GPC at step `t` (`algo:generic`
line 6, `eq:stoch_grad`). -/
noncomputable def mfgpcGradTerm {dw du : ℕ} (h : ℕ) (Sinv : Matrix (Fin du) (Fin du) ℝ) (c_t : ℝ)
    (n : ℤ → EuclideanSpace ℝ (Fin du)) (wHat : ℤ → EuclideanSpace ℝ (Fin dw)) (t : ℕ) :
    Fin h → Matrix (Fin du) (Fin dw) ℝ :=
  c_t • ∑ j : Fin h, fun k : Fin h ↦
    outerProd (Optimization.matMulVecEuc Sinv (n ((t : ℤ) - (j : ℕ))))
      (wHat ((t : ℤ) - (j : ℕ) - ((k : ℕ) + 1 : ℕ)))

/-- Definitional unfolding of `mfgpcGradTerm`. -/
theorem mfgpcGradTerm_def {dw du : ℕ} (h : ℕ) (Sinv : Matrix (Fin du) (Fin du) ℝ) (c_t : ℝ)
    (n : ℤ → EuclideanSpace ℝ (Fin du)) (wHat : ℤ → EuclideanSpace ℝ (Fin dw)) (t : ℕ) :
    mfgpcGradTerm h Sinv c_t n wHat t = c_t • ∑ j : Fin h, fun k : Fin h ↦
      outerProd (Optimization.matMulVecEuc Sinv (n ((t : ℤ) - (j : ℕ))))
        (wHat ((t : ℤ) - (j : ℕ) - ((k : ℕ) + 1 : ℕ))) := rfl

/-- Entrywise evaluation of `mfgpcGradTerm`. -/
@[simp, grind =]
theorem mfgpcGradTerm_apply {dw du : ℕ} (h : ℕ) (Sinv : Matrix (Fin du) (Fin du) ℝ) (c_t : ℝ)
    (n : ℤ → EuclideanSpace ℝ (Fin du)) (wHat : ℤ → EuclideanSpace ℝ (Fin dw)) (t : ℕ)
    (k : Fin h) (a : Fin du) (b : Fin dw) :
    mfgpcGradTerm h Sinv c_t n wHat t k a b = c_t * ∑ j : Fin h,
      Optimization.matMulVecEuc Sinv (n ((t : ℤ) - (j : ℕ))) a *
        wHat ((t : ℤ) - (j : ℕ) - ((k : ℕ) + 1 : ℕ)) b := by
  rw [mfgpcGradTerm_def, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_apply, Matrix.sum_apply]
  simp only [outerProd_apply]

/-- One-step parameter update `M^{t+1} = M^t - η • mfgpcGradTerm h Sinv c_t n wHat t` of MF-GPC
(`algo:generic` line 6). -/
noncomputable def mfgpcUpdate {dw du : ℕ} (h : ℕ) (η : ℝ) (Sinv : Matrix (Fin du) (Fin du) ℝ)
    (c_t : ℝ) (n : ℤ → EuclideanSpace ℝ (Fin du)) (wHat : ℤ → EuclideanSpace ℝ (Fin dw)) (t : ℕ)
    (M : Fin h → Matrix (Fin du) (Fin dw) ℝ) :
    Fin h → Matrix (Fin du) (Fin dw) ℝ := M - η • mfgpcGradTerm h Sinv c_t n wHat t

/-- Definitional unfolding of `mfgpcUpdate`. -/
theorem mfgpcUpdate_def {dw du : ℕ} (h : ℕ) (η : ℝ) (Sinv : Matrix (Fin du) (Fin du) ℝ)
    (c_t : ℝ) (n : ℤ → EuclideanSpace ℝ (Fin du)) (wHat : ℤ → EuclideanSpace ℝ (Fin dw)) (t : ℕ)
    (M : Fin h → Matrix (Fin du) (Fin dw) ℝ) :
    mfgpcUpdate h η Sinv c_t n wHat t M = M - η • mfgpcGradTerm h Sinv c_t n wHat t := rfl

/-- Entrywise evaluation of `mfgpcUpdate`. -/
@[simp, grind =]
theorem mfgpcUpdate_apply {dw du : ℕ} (h : ℕ) (η : ℝ) (Sinv : Matrix (Fin du) (Fin du) ℝ)
    (c_t : ℝ) (n : ℤ → EuclideanSpace ℝ (Fin du)) (wHat : ℤ → EuclideanSpace ℝ (Fin dw)) (t : ℕ)
    (M : Fin h → Matrix (Fin du) (Fin dw) ℝ) (k : Fin h) (a : Fin du) (b : Fin dw) :
    mfgpcUpdate h η Sinv c_t n wHat t M k a b =
      M k a b - η * mfgpcGradTerm h Sinv c_t n wHat t k a b := rfl

/-- With zero step size `η = 0`, `mfgpcUpdate` leaves `M` unchanged. -/
@[simp]
theorem mfgpcUpdate_zero_step {dw du : ℕ} (h : ℕ) (Sinv : Matrix (Fin du) (Fin du) ℝ)
    (c_t : ℝ) (n : ℤ → EuclideanSpace ℝ (Fin du)) (wHat : ℤ → EuclideanSpace ℝ (Fin dw)) (t : ℕ)
    (M : Fin h → Matrix (Fin du) (Fin dw) ℝ) :
    mfgpcUpdate h 0 Sinv c_t n wHat t M = M := by simp [mfgpcUpdate_def]

end ContinuousMFGPC

/-! ### 2. Multivariate and 1D Gaussian Score Gradient Identities -/

section GaussianScore

private lemma prod_sigma_range_eq_finsupp_prod {n : ℕ} (d : Fin n →₀ ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∏ p ∈ Finset.univ.sigma (fun i : Fin n ↦ Finset.range (d i)), x p.1) =
      d.prod (fun i e ↦ x i ^ e) := by
  rw [Finset.prod_sigma, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun _ _ ↦ pow_zero _)]
  simp [Finset.prod_const]

private lemma prod_sigma_erase_eq {n : ℕ} (d : Fin n →₀ ℕ) (x : EuclideanSpace ℝ (Fin n))
    (l : Fin n) {r : ℕ} (hr : r ∈ Finset.range (d l)) :
    (∏ q ∈ (Finset.univ.sigma fun i : Fin n ↦ Finset.range (d i)).erase ⟨l, r⟩, x q.1) =
      (d - Finsupp.single l 1).prod (fun i e ↦ x i ^ e) := by
  have hset : (Finset.univ.sigma fun i : Fin n ↦ Finset.range (d i)).erase ⟨l, r⟩ =
      Finset.univ.sigma fun i : Fin n ↦ if i = l then (Finset.range (d i)).erase r
        else Finset.range (d i) := by
    ext ⟨i, k⟩
    simp only [Finset.mem_erase, Finset.mem_sigma, Finset.mem_univ, true_and,
      ne_eq, Sigma.mk.inj_iff, heq_eq_eq]
    by_cases hi : i = l <;> simp [hi]
  rw [hset, Finset.prod_sigma, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun _ _ ↦ pow_zero _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i = l
  · subst hi; simp [Finset.prod_const, Finset.card_erase_of_mem hr]
  · simp [hi, Finset.prod_const]

private lemma integrable_eval_mvPolynomial_multivariateGaussian_zero {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) (P : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun k ↦ x k) P)
      (multivariateGaussian 0 S) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have h := (IsGaussian.integrable_prod_clm (multivariateGaussian 0 S)
      (Finset.univ.sigma fun i : Fin n ↦ Finset.range (d i))
      (fun p ↦ EuclideanSpace.proj (𝕜 := ℝ) p.1) 0).const_mul c
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    simp [MvPolynomial.eval_monomial, prod_sigma_range_eq_finsupp_prod]
  | add p q hp hq =>
    exact (hp.add hq).congr (ae_of_all _ fun x ↦ by simp [map_add])

private lemma integral_mul_eval_mvPolynomial_multivariateGaussian_zero {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (a : Fin n) (P : MvPolynomial (Fin n) ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin n), x a * MvPolynomial.eval (fun k ↦ x k) P
        ∂multivariateGaussian 0 S) =
      ∑ l : Fin n, S a l * ∫ x : EuclideanSpace ℝ (Fin n),
        MvPolynomial.eval (fun k ↦ x k) (MvPolynomial.pderiv l P)
        ∂multivariateGaussian 0 S := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have hrec := TauCeti.Probability.integral_eval_mul_prod_multivariateGaussian hS
      (Finset.univ.sigma fun i : Fin n ↦ Finset.range (d i)) (fun p ↦ p.1) a
    have hlhs : (fun x : EuclideanSpace ℝ (Fin n) ↦
        x a * MvPolynomial.eval (fun k ↦ x k) (MvPolynomial.monomial d c)) = fun x ↦
        c * (x a * ∏ p ∈ Finset.univ.sigma fun i : Fin n ↦ Finset.range (d i), x p.1) := by
      ext x; rw [MvPolynomial.eval_monomial, prod_sigma_range_eq_finsupp_prod]; ring
    rw [hlhs, integral_const_mul, hrec, Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hinner : ∑ r ∈ Finset.range (d l), S a l * ∫ x : EuclideanSpace ℝ (Fin n),
          ∏ q ∈ (Finset.univ.sigma fun i : Fin n ↦ Finset.range (d i)).erase ⟨l, r⟩, x q.1
          ∂multivariateGaussian 0 S =
        (d l : ℝ) * (S a l * ∫ x : EuclideanSpace ℝ (Fin n),
          (d - Finsupp.single l 1).prod (fun i e ↦ x i ^ e) ∂multivariateGaussian 0 S) := by
      trans ∑ _r ∈ Finset.range (d l), S a l * ∫ x : EuclideanSpace ℝ (Fin n),
          (d - Finsupp.single l 1).prod (fun i e ↦ x i ^ e) ∂multivariateGaussian 0 S
      · exact Finset.sum_congr rfl fun r hr ↦ by
          congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ prod_sigma_erase_eq d x l hr)
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only; rw [hinner]
    simp only [MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial]
    rw [integral_const_mul]; ring
  | add p q hp hq =>
    have hp' : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        x a * MvPolynomial.eval (fun k ↦ x k) p) (multivariateGaussian 0 S) :=
      (integrable_eval_mvPolynomial_multivariateGaussian_zero S (MvPolynomial.X a * p)).congr
        (ae_of_all _ fun x ↦ by simp [map_mul])
    have hq' : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        x a * MvPolynomial.eval (fun k ↦ x k) q) (multivariateGaussian 0 S) :=
      (integrable_eval_mvPolynomial_multivariateGaussian_zero S (MvPolynomial.X a * q)).congr
        (ae_of_all _ fun x ↦ by simp [map_mul])
    simp only [map_add, mul_add]
    rw [integral_add hp' hq', hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_add (integrable_eval_mvPolynomial_multivariateGaussian_zero S _)
      (integrable_eval_mvPolynomial_multivariateGaussian_zero S _), mul_add]

private noncomputable def shiftMvPoly {du : ℕ} (u : EuclideanSpace ℝ (Fin du))
    (P : MvPolynomial (Fin du) ℝ) : MvPolynomial (Fin du) ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C (fun k ↦ MvPolynomial.C (u k) + MvPolynomial.X k) P

private lemma eval_shiftMvPoly {du : ℕ} (u n : EuclideanSpace ℝ (Fin du))
    (P : MvPolynomial (Fin du) ℝ) :
    MvPolynomial.eval (fun k ↦ n k) (shiftMvPoly u P) =
      MvPolynomial.eval (fun k ↦ (u + n) k) P := by
  dsimp only [shiftMvPoly]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [MvPolynomial.eval₂_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, hp, map_add,
      MvPolynomial.eval_C, MvPolynomial.eval_X, map_mul, MvPolynomial.eval_X]
    simp [PiLp.add_apply]

private lemma pderiv_shiftMvPoly {du : ℕ} (u : EuclideanSpace ℝ (Fin du)) (j : Fin du)
    (P : MvPolynomial (Fin du) ℝ) :
    MvPolynomial.pderiv j (shiftMvPoly u P) = shiftMvPoly u (MvPolynomial.pderiv j P) := by
  dsimp only [shiftMvPoly]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [MvPolynomial.eval₂_add, map_add, map_add, hp, hq, MvPolynomial.eval₂_add]
  | mul_X p i hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp]
    congr 2
    rw [map_add, MvPolynomial.pderiv_C, zero_add, MvPolynomial.pderiv_X]
    by_cases hij : i = j <;> simp [hij]

private noncomputable def splitMvPoly {du : ℕ} (P : MvPolynomial (Fin du) ℝ) :
    MvPolynomial (Fin du) (MvPolynomial (Fin du) ℝ) :=
  MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C)
    (fun k ↦ MvPolynomial.X k + MvPolynomial.C (MvPolynomial.X k)) P

private lemma eval_map_splitMvPoly {du : ℕ} (u n : EuclideanSpace ℝ (Fin du))
    (P : MvPolynomial (Fin du) ℝ) :
    MvPolynomial.eval (fun k ↦ u k)
        (MvPolynomial.map (MvPolynomial.eval (fun k ↦ n k)) (splitMvPoly P)) =
      MvPolynomial.eval (fun k ↦ (u + n) k) P := by
  dsimp only [splitMvPoly]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [MvPolynomial.eval₂_add, map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, map_mul, hp, map_add,
      MvPolynomial.map_X, MvPolynomial.map_C, map_add, MvPolynomial.eval_X,
      MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X]
    simp [PiLp.add_apply]

private lemma eval_pderiv_map_splitMvPoly {du : ℕ} (u n : EuclideanSpace ℝ (Fin du))
    (j : Fin du) (P : MvPolynomial (Fin du) ℝ) :
    MvPolynomial.eval (fun k ↦ u k)
        (MvPolynomial.pderiv j
          (MvPolynomial.map (MvPolynomial.eval (fun k ↦ n k)) (splitMvPoly P))) =
      MvPolynomial.eval (fun k ↦ (u + n) k) (MvPolynomial.pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [splitMvPoly]
  | add p q hp hq =>
    dsimp only [splitMvPoly] at hp hq ⊢
    rw [MvPolynomial.eval₂_add, map_add, map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    have h1 := eval_map_splitMvPoly u n p
    dsimp only [splitMvPoly] at h1 hp ⊢
    have hp1 : MvPolynomial.pderiv j (MvPolynomial.X i +
        MvPolynomial.C ((MvPolynomial.eval fun k ↦ n k) (MvPolynomial.X i))) =
        MvPolynomial.pderiv j (MvPolynomial.X i) := by
      rw [map_add, MvPolynomial.pderiv_C, add_zero]
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.pderiv_mul,
      map_add, map_mul, map_mul, hp, h1, map_add, MvPolynomial.map_X, MvPolynomial.map_C, hp1,
      map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, MvPolynomial.pderiv_mul,
      map_add, map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_X]
    simp only [PiLp.add_apply]
    by_cases hij : i = j <;> simp [hij]

private lemma integral_shift_eq_sum {du : ℕ} (S : Matrix (Fin du) (Fin du) ℝ)
    (P : MvPolynomial (Fin du) ℝ) (u : EuclideanSpace ℝ (Fin du)) :
    (∫ n, MvPolynomial.eval (fun k ↦ (u + n) k) P ∂ProbabilityTheory.multivariateGaussian 0 S) =
      ∑ d ∈ (splitMvPoly P).support,
        (∫ n, MvPolynomial.eval (fun k ↦ n k) ((splitMvPoly P).coeff d)
          ∂ProbabilityTheory.multivariateGaussian 0 S) * ∏ k : Fin du, u k ^ d k := by
  have hpt : (fun n : EuclideanSpace ℝ (Fin du) ↦ MvPolynomial.eval (fun k ↦ (u + n) k) P) =
      fun n ↦ ∑ d ∈ (splitMvPoly P).support,
        MvPolynomial.eval (fun k ↦ n k) ((splitMvPoly P).coeff d) * ∏ k : Fin du, u k ^ d k := by
    ext n
    let Q := MvPolynomial.map (MvPolynomial.eval (fun k ↦ n k)) (splitMvPoly P)
    have hQ : MvPolynomial.eval (fun k ↦ u k) Q =
        ∑ d ∈ (splitMvPoly P).support, Q.coeff d * ∏ k : Fin du, u k ^ d k := by
      rw [MvPolynomial.eval_eq']
      exact Finset.sum_subset (MvPolynomial.support_map_subset _ (splitMvPoly P))
        fun d _ hd ↦ by rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
    rw [← eval_map_splitMvPoly u n P]
    change MvPolynomial.eval (fun k ↦ u k) Q = _
    rw [hQ]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [MvPolynomial.coeff_map]
  rw [hpt, integral_finsetSum (splitMvPoly P).support fun d _ ↦
    (integrable_eval_mvPolynomial_multivariateGaussian_zero S
      ((splitMvPoly P).coeff d)).mul_const _]
  exact Finset.sum_congr rfl fun d _ ↦ integral_mul_const _ _

private lemma hasDerivAt_integral_shift_single {du : ℕ} (S : Matrix (Fin du) (Fin du) ℝ)
    (P : MvPolynomial (Fin du) ℝ) (u : EuclideanSpace ℝ (Fin du)) (j : Fin du) :
    HasDerivAt
      (fun t : ℝ ↦
        ∫ n, MvPolynomial.eval (fun k ↦ (u + t • EuclideanSpace.single j (1 : ℝ) + n) k) P
          ∂ProbabilityTheory.multivariateGaussian 0 S)
      (∫ n, MvPolynomial.eval (fun k ↦ (u + n) k) (MvPolynomial.pderiv j P)
        ∂ProbabilityTheory.multivariateGaussian 0 S) 0 := by
  let e : EuclideanSpace ℝ (Fin du) := EuclideanSpace.single j (1 : ℝ)
  let c : (Fin du →₀ ℕ) → ℝ := fun d ↦
    ∫ n, MvPolynomial.eval (fun k ↦ n k) ((splitMvPoly P).coeff d)
      ∂ProbabilityTheory.multivariateGaussian 0 S
  have hfn :
      (fun t : ℝ ↦ ∫ n, MvPolynomial.eval (fun k ↦ (u + t • e + n) k) P
          ∂ProbabilityTheory.multivariateGaussian 0 S) =
        fun t : ℝ ↦ ∑ d ∈ (splitMvPoly P).support,
          c d * ((u j + t) ^ d j * ∏ k ∈ Finset.univ.erase j, u k ^ d k) := by
    ext t; rw [integral_shift_eq_sum S P (u + t • e)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_; congr 1
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k : Fin du ↦ (u + t • e) k ^ d k) (Finset.mem_univ j)]
    congr 1
    · simp [e]
    · exact Finset.prod_congr rfl fun k hk ↦ by simp [e, (Finset.mem_erase.mp hk).1]
  have hd_sum :
      HasDerivAt (fun t : ℝ ↦ ∑ d ∈ (splitMvPoly P).support,
          c d * ((u j + t) ^ d j * ∏ k ∈ Finset.univ.erase j, u k ^ d k))
        (∑ d ∈ (splitMvPoly P).support,
          c d * (((d j : ℝ) * u j ^ (d j - 1)) * ∏ k ∈ Finset.univ.erase j, u k ^ d k)) 0 := by
    refine HasDerivAt.fun_sum fun d _ ↦ ?_
    have hpow : HasDerivAt (fun t : ℝ ↦ (u j + t) ^ d j)
        ((d j : ℝ) * (u j + 0) ^ (d j - 1) * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (u j)).pow (d j)
    simpa using (hpow.mul_const (∏ k ∈ Finset.univ.erase j, u k ^ d k)).const_mul (c d)
  rw [hfn]; convert hd_sum using 1
  have hrhs_pt :
      (fun n : EuclideanSpace ℝ (Fin du) ↦
        MvPolynomial.eval (fun k ↦ (u + n) k) (MvPolynomial.pderiv j P)) =
        fun n ↦ ∑ d ∈ (splitMvPoly P).support,
          MvPolynomial.eval (fun k ↦ n k) ((splitMvPoly P).coeff d) *
            (((d j : ℝ) * u j ^ (d j - 1)) * ∏ k ∈ Finset.univ.erase j, u k ^ d k) := by
    ext n; rw [← eval_pderiv_map_splitMvPoly u n j P]
    let Q := MvPolynomial.map (MvPolynomial.eval (fun k ↦ n k)) (splitMvPoly P)
    have hmap : Q = ∑ d ∈ (splitMvPoly P).support,
        MvPolynomial.monomial d (MvPolynomial.eval (fun k ↦ n k) ((splitMvPoly P).coeff d)) := by
      rw [Q.as_sum]
      exact Finset.sum_subset (MvPolynomial.support_map_subset _ (splitMvPoly P))
        fun d _ hd ↦ by rw [MvPolynomial.notMem_support_iff.mp hd, MvPolynomial.monomial_zero]
    change MvPolynomial.eval (fun k ↦ u k) (MvPolynomial.pderiv j Q) = _
    rw [hmap, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial]
    have hfinsupp : ((d - Finsupp.single j (1 : ℕ)).prod fun k e ↦ u k ^ e) =
        ∏ k : Fin du, u k ^ ((d - Finsupp.single j (1 : ℕ)) k) :=
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)
    have hprod : (∏ k : Fin du, u k ^ ((d - Finsupp.single j (1 : ℕ)) k)) =
        u j ^ (d j - 1) * ∏ k ∈ Finset.univ.erase j, u k ^ d k := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun k : Fin du ↦ u k ^ ((d - Finsupp.single j (1 : ℕ)) k)) (Finset.mem_univ j)]
      congr 1 <;>
        [simp; exact Finset.prod_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]]
    rw [hfinsupp, hprod]; ring
  rw [hrhs_pt, integral_finsetSum (splitMvPoly P).support fun d _ ↦
    (integrable_eval_mvPolynomial_multivariateGaussian_zero S
      ((splitMvPoly P).coeff d)).mul_const _]
  exact Finset.sum_congr rfl fun d _ ↦ integral_mul_const _ _

/-- **Multivariate Gaussian Stein / Score Gradient Identity** (`sec:grad_deriv`, `eq:stoch_grad`):
for positive-definite covariance `S` and polynomial cost `P`, the gradient of the Gaussian-smoothed
cost `u ↦ ∫ n, P (u + n) ∂N(0, S)` equals `S⁻¹ *ᵥ ∫ n, P (u + n) • n ∂N(0, S)`. -/
theorem gaussianScoreGradient_eq {du : ℕ}
    (S : Matrix (Fin du) (Fin du) ℝ) (hS : S.PosDef)
    (P : MvPolynomial (Fin du) ℝ) (u : EuclideanSpace ℝ (Fin du)) :
    gradient (fun u' : EuclideanSpace ℝ (Fin du) ↦
        ∫ n, MvPolynomial.eval (fun k ↦ (u' + n) k) P
          ∂ProbabilityTheory.multivariateGaussian 0 S) u =
      Optimization.matMulVecEuc S⁻¹
        (∫ n, MvPolynomial.eval (fun k ↦ (u + n) k) P • n
          ∂ProbabilityTheory.multivariateGaussian 0 S) := by
  let μ : Measure (EuclideanSpace ℝ (Fin du)) := ProbabilityTheory.multivariateGaussian 0 S
  let F : EuclideanSpace ℝ (Fin du) → ℝ := fun u' ↦
    ∫ n, MvPolynomial.eval (fun k ↦ (u' + n) k) P ∂μ
  have hF_diff : DifferentiableAt ℝ F u := by
    have hEq : F = fun u' : EuclideanSpace ℝ (Fin du) ↦
        ∑ d ∈ (splitMvPoly P).support,
          (∫ n, MvPolynomial.eval (fun k ↦ n k) ((splitMvPoly P).coeff d) ∂μ) *
            ∏ k : Fin du, (EuclideanSpace.proj (𝕜 := ℝ) k u') ^ d k :=
      funext (integral_shift_eq_sum S P)
    rw [hEq]; fun_prop
  have hgrad_coord (j : Fin du) :
      gradient F u j =
        ∫ n, MvPolynomial.eval (fun k ↦ n k) (MvPolynomial.pderiv j (shiftMvPoly u P)) ∂μ := by
    have hinner : gradient F u j = ⟪gradient F u, EuclideanSpace.single j (1 : ℝ)⟫ := by
      rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    rw [hinner, inner_gradient_left]
    have hline : HasDerivAt (fun t : ℝ ↦ u + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single j (1 : ℝ))).const_add u
    have hcomp : HasDerivAt (fun t : ℝ ↦ F (u + t • EuclideanSpace.single j (1 : ℝ)))
        (fderiv ℝ F u (EuclideanSpace.single j (1 : ℝ))) 0 :=
      hF_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    rw [hcomp.unique (hasDerivAt_integral_shift_single S P u j)]
    refine integral_congr_ae (ae_of_all _ fun n ↦ ?_)
    dsimp only; rw [pderiv_shiftMvPoly, eval_shiftMvPoly]
  have hint_vec :
      Integrable (fun n : EuclideanSpace ℝ (Fin du) ↦
        MvPolynomial.eval (fun k ↦ (u + n) k) P • n) μ := by
    have hexp :
        (fun n : EuclideanSpace ℝ (Fin du) ↦ MvPolynomial.eval (fun k ↦ (u + n) k) P • n) =
          fun n ↦ ∑ i : Fin du,
            (MvPolynomial.eval (fun k ↦ n k) (shiftMvPoly u P * MvPolynomial.X i)) •
              EuclideanSpace.single i (1 : ℝ) := by
      ext n k
      change (MvPolynomial.eval (fun k ↦ (u + n) k) P • n) k = (EuclideanSpace.proj (𝕜 := ℝ) k)
        (∑ i : Fin du, (MvPolynomial.eval (fun k ↦ n k) (shiftMvPoly u P * MvPolynomial.X i)) •
          EuclideanSpace.single i (1 : ℝ))
      rw [map_sum]
      simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, map_mul,
        MvPolynomial.eval_X, eval_shiftMvPoly, mul_comm]
    rw [hexp]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_eval_mvPolynomial_multivariateGaussian_zero S
        (shiftMvPoly u P * MvPolynomial.X i)).smul_const _
  have hS_mul :
      Optimization.matMulVecEuc S (gradient F u) =
        ∫ n, MvPolynomial.eval (fun k ↦ (u + n) k) P • n ∂μ := by
    ext i; rw [Optimization.matMulVecEuc_apply]
    have hproj :
        (∫ n, MvPolynomial.eval (fun k ↦ (u + n) k) P • n ∂μ) i =
          ∫ n, n i * MvPolynomial.eval (fun k ↦ n k) (shiftMvPoly u P) ∂μ := by
      have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_vec
      simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul] at hp
      rw [← hp]
      refine integral_congr_ae (ae_of_all _ fun n ↦ ?_)
      dsimp only; rw [eval_shiftMvPoly, mul_comm]
    rw [hproj, integral_mul_eval_mvPolynomial_multivariateGaussian_zero
      hS.posSemidef i (shiftMvPoly u P)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hgrad_coord j]
  have hSinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (hS.isUnit.map Matrix.detMonoidHom)
  change gradient F u = Optimization.matMulVecEuc S⁻¹
    (∫ n, MvPolynomial.eval (fun k ↦ (u + n) k) P • n ∂μ)
  rw [← hS_mul, ← Optimization.matMulVecEuc_mul, hSinv, Optimization.one_matMulVecEuc]

/-- **Scalar 1D `C^1` Gaussian Score Identity**: for nonzero variance `v : ℝ≥0` (`v ≠ 0`) and `C^1`
function `f : ℝ → ℝ` whose derivative has an integrable local envelope near `u₀` and whose shifted
first moment `x * f (u₀ + x)` is integrable under `gaussianReal 0 v`,
`deriv (fun u ↦ ∫ x, f (u + x) ∂gaussianReal 0 v) u₀ = v⁻¹ * ∫ x, x * f (u₀ + x) ∂gaussianReal 0 v`.
-/
theorem deriv_integral_gaussianReal_eq (v : ℝ≥0) (hv : v ≠ 0) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (u₀ : ℝ) {s : Set ℝ} (hs : s ∈ 𝓝 u₀) {bound : ℝ → ℝ}
    (hbound : MeasureTheory.Integrable bound (ProbabilityTheory.gaussianReal 0 v))
    (hderiv : ∀ x, ∀ u ∈ s, |deriv f (u + x)| ≤ bound x)
    (hxf : MeasureTheory.Integrable (fun x ↦ x * f (u₀ + x))
      (ProbabilityTheory.gaussianReal 0 v)) :
    deriv (fun u : ℝ ↦ ∫ x, f (u + x) ∂ProbabilityTheory.gaussianReal 0 v) u₀ =
      (v : ℝ)⁻¹ * ∫ x, x * f (u₀ + x) ∂ProbabilityTheory.gaussianReal 0 v := by
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hf_cont : Continuous f := hf.continuous
  have hf_int : MeasureTheory.Integrable (fun x ↦ f (u₀ + x))
      (ProbabilityTheory.gaussianReal 0 v) := by
    refine (hf_cont.comp (continuous_const.add continuous_id)).integrable_of_integrable_sub_smul
      (c := 0) ?_
    simpa [sub_zero, smul_eq_mul] using hxf
  have hc_deriv : Continuous (fun x ↦ deriv f (u₀ + x)) :=
    (hf.continuous_deriv le_rfl).comp (continuous_const.add continuous_id)
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ProbabilityTheory.gaussianReal 0 v)
    (F := fun u x ↦ f (u + x)) (F' := fun u x ↦ deriv f (u + x)) (x₀ := u₀) hs
    (Filter.Eventually.of_forall fun u ↦
      (hf_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    hf_int hc_deriv.aestronglyMeasurable
    (ae_of_all _ fun x u hu ↦ by simpa [Real.norm_eq_abs] using hderiv x u hu) hbound
    (ae_of_all _ fun x u _ ↦ by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hf_diff (u + x)).hasDerivAt.comp u ((hasDerivAt_id u).add_const x))
  have hder : deriv (fun x ↦ f (u₀ + x)) = fun x ↦ deriv f (u₀ + x) := funext fun x ↦ by
    simpa only [Function.comp_def, id_eq, mul_one] using
      ((hf_diff (u₀ + x)).hasDerivAt.comp x ((hasDerivAt_id x).const_add u₀)).deriv
  have hibp := TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal
    0 v (fun x ↦ f (u₀ + x)) (hf_diff.comp ((differentiable_const u₀).add differentiable_id))
    (by simpa using hxf) (by rw [hder]; exact hdom.1)
  simp only [sub_zero, hder] at hibp
  rw [hdom.2.deriv, hibp, inv_mul_cancel_left₀ (NNReal.coe_ne_zero.mpr hv)]

/-- Bounded `C^1` specialization of `deriv_integral_gaussianReal_eq`: when `|f x| ≤ A` and
`|deriv f x| ≤ B` globally, no external integrability assumptions are required. -/
theorem deriv_integral_gaussianReal_eq_of_bound (v : ℝ≥0) (hv : v ≠ 0) (f : ℝ → ℝ)
    {A B : ℝ} (hf : ContDiff ℝ 1 f) (hA : ∀ x, |f x| ≤ A) (hB : ∀ x, |deriv f x| ≤ B) (u₀ : ℝ) :
    deriv (fun u : ℝ ↦ ∫ x, f (u + x) ∂ProbabilityTheory.gaussianReal 0 v) u₀ =
      (v : ℝ)⁻¹ * ∫ x, x * f (u₀ + x) ∂ProbabilityTheory.gaussianReal 0 v := by
  refine deriv_integral_gaussianReal_eq v hv f hf u₀ Filter.univ_mem
    (integrable_const B) (fun x u _ ↦ hB (u + x)) ?_
  refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 v).const_mul A).mono'
    (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hA (u₀ + x)) (abs_nonneg x)).trans_eq (mul_comm _ _)

end GaussianScore

/-! ### 3. Discrete State and Action Spaces, Softmax Policy, and REINFORCE -/

section DiscreteControl

/-- Discrete action probability simplex `Δ^U` realized via Mathlib's `Convexity.StdSimplex`
(`Mathlib.Analysis.Convex.StdSimplex`). -/
def actionSimplex (U : Type*) : Set (U → ℝ) :=
  Set.range (fun t : Convexity.StdSimplex ℝ U ↦ (t.weights : U → ℝ))

/-- Definitional unfolding of `actionSimplex`. -/
theorem actionSimplex_def (U : Type*) :
    actionSimplex U = Set.range (fun t : Convexity.StdSimplex ℝ U ↦ (t.weights : U → ℝ)) := rfl

/-- Membership in `actionSimplex U` characterizes nonnegative functions on `U` summing to `1`. -/
@[simp, grind =]
theorem mem_actionSimplex_iff {U : Type*} [Fintype U] {p : U → ℝ} :
    p ∈ actionSimplex U ↔ (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 := by
  rw [actionSimplex_def, Convexity.StdSimplex.range_toFun_comp_weights]; simp

/-- Softmax stochastic policy `π(a | m) = exp(logits m a) / ∑ b, exp(logits m b)` (`sec:discrete`).
-/
noncomputable def softmaxPolicy {H U : Type*} [Fintype U] (logits : H → U → ℝ) (m : H) (a : U) :
    ℝ := Real.exp (logits m a) / ∑ b : U, Real.exp (logits m b)

/-- Definitional unfolding of `softmaxPolicy`. -/
theorem softmaxPolicy_def {H U : Type*} [Fintype U] (logits : H → U → ℝ) (m : H) :
    softmaxPolicy logits m = fun a ↦ Real.exp (logits m a) / ∑ b : U, Real.exp (logits m b) := rfl

/-- Pointwise evaluation of `softmaxPolicy`. -/
@[simp, grind =]
theorem softmaxPolicy_apply {H U : Type*} [Fintype U] (logits : H → U → ℝ) (m : H) (a : U) :
    softmaxPolicy logits m a = Real.exp (logits m a) / ∑ b : U, Real.exp (logits m b) := rfl

private lemma sum_exp_pos {U : Type*} [Fintype U] [Nonempty U] (z : U → ℝ) :
    0 < ∑ b : U, Real.exp (z b) :=
  Finset.sum_pos (fun b _ ↦ Real.exp_pos (z b)) Finset.univ_nonempty

/-- Every action receives strictly positive probability under `softmaxPolicy` when `U` is
nonempty. -/
theorem softmaxPolicy_pos {H U : Type*} [Fintype U] [Nonempty U]
    (logits : H → U → ℝ) (m : H) (a : U) : 0 < softmaxPolicy logits m a :=
  div_pos (Real.exp_pos (logits m a)) (sum_exp_pos (logits m))

/-- The softmax action probabilities sum to `1` over any nonempty finite action space `U`. -/
theorem sum_softmaxPolicy {H U : Type*} [Fintype U] [Nonempty U]
    (logits : H → U → ℝ) (m : H) : ∑ a : U, softmaxPolicy logits m a = 1 := by
  simp_rw [softmaxPolicy_apply, ← Finset.sum_div]
  exact div_self (sum_exp_pos (logits m)).ne'

/-- Bundled `Convexity.StdSimplex ℝ U` element induced by `softmaxPolicy`. -/
noncomputable def softmaxSimplex {H U : Type*} [Fintype U] [Nonempty U]
    (logits : H → U → ℝ) (m : H) : Convexity.StdSimplex ℝ U where
  weights := Finsupp.equivFunOnFinite.symm (softmaxPolicy logits m)
  nonneg a := (softmaxPolicy_pos logits m a).le
  total := by simpa [Finsupp.sum_fintype] using sum_softmaxPolicy logits m

/-- Coordinate evaluation of `softmaxSimplex`. -/
@[simp, grind =]
theorem softmaxSimplex_weights_apply {H U : Type*} [Fintype U] [Nonempty U]
    (logits : H → U → ℝ) (m : H) (a : U) :
    (softmaxSimplex logits m).weights a = softmaxPolicy logits m a := rfl

/-- For any nonempty finite action space `U`, `softmaxPolicy logits m` belongs to the standard
action probability simplex `Set.range (fun t : Convexity.StdSimplex ℝ U ↦ (t.weights : U → ℝ))`. -/
theorem softmaxPolicy_mem_stdSimplex {H U : Type*} [Fintype U] [Nonempty U]
    (logits : H → U → ℝ) (m : H) :
    softmaxPolicy logits m ∈
      Set.range (fun t : Convexity.StdSimplex ℝ U ↦ (t.weights : U → ℝ)) :=
  mem_actionSimplex_iff.mpr ⟨fun a ↦ (softmaxPolicy_pos logits m a).le, sum_softmaxPolicy logits m⟩

/-- Discrete PD-1 pseudo-disturbance signal:
`(c x u + γ * V x_next - Q x u) • ∇_m log π(m, u)`. -/
noncomputable def discretePd1Signal {H X U : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : X → U → ℝ) (γ : ℝ) (V : X → ℝ) (Q : X → U → ℝ)
    (π : H → U → ℝ) (m : H) (x x_next : X) (u : U) : H :=
  (c x u + γ * V x_next - Q x u) • gradient (fun m' ↦ Real.log (π m' u)) m

/-- Definitional unfolding of `discretePd1Signal`. -/
theorem discretePd1Signal_def {H X U : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : X → U → ℝ) (γ : ℝ) (V : X → ℝ) (Q : X → U → ℝ)
    (π : H → U → ℝ) (m : H) (x x_next : X) (u : U) : discretePd1Signal c γ V Q π m x x_next u =
      (c x u + γ * V x_next - Q x u) • gradient (fun m' ↦ Real.log (π m' u)) m := rfl

/-- Unfolding lemma for `discretePd1Signal`. -/
@[simp, grind =]
theorem discretePd1Signal_apply {H X U : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : X → U → ℝ) (γ : ℝ) (V : X → ℝ) (Q : X → U → ℝ)
    (π : H → U → ℝ) (m : H) (x x_next : X) (u : U) : discretePd1Signal c γ V Q π m x x_next u =
      (c x u + γ * V x_next - Q x u) • gradient (fun m' ↦ Real.log (π m' u)) m := rfl

/-- Under deterministic Bellman consistency `Q x u = c x u + γ * V x_next`, `discretePd1Signal`
vanishes identically. -/
theorem discretePd1Signal_eq_zero_of_bellman {H X U : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : X → U → ℝ) (γ : ℝ) (V : X → ℝ) (Q : X → U → ℝ)
    (π : H → U → ℝ) (m : H) (x x_next : X) (u : U) (hBellman : Q x u = c x u + γ * V x_next) :
    discretePd1Signal c γ V Q π m x x_next u = 0 := by simp [hBellman]

/-- Under stochastic Bellman consistency `Q x u = c x u + γ * ∫ x', V x' ∂P` for a probability
measure `P` on `X`, the expected discrete PD-1 signal over `x' ~ P` vanishes. -/
theorem integral_discretePd1Signal_eq_zero_of_bellman {H X U : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (c : X → U → ℝ) (γ : ℝ) (V : X → ℝ) (Q : X → U → ℝ)
    (π : H → U → ℝ) (m : H) (x : X) (u : U) (hV : MeasureTheory.Integrable V P)
    (hBellman : Q x u = c x u + γ * ∫ x', V x' ∂P) :
    ∫ x', discretePd1Signal c γ V Q π m x x' u ∂P = 0 := by
  let g : H := gradient (fun m' ↦ Real.log (π m' u)) m
  have h1 : MeasureTheory.Integrable (fun x' ↦ c x u + γ * V x') P :=
    (integrable_const (c x u)).add (hV.const_mul γ)
  have h2 : MeasureTheory.Integrable (fun _ : X ↦ Q x u) P := integrable_const (Q x u)
  change ∫ x', (c x u + γ * V x' - Q x u) • g ∂P = 0; rw [integral_smul_const]
  have hzero : (∫ x', c x u + γ * V x' - Q x u ∂P) = 0 := by
    rw [integral_sub h1 h2, integral_add (integrable_const (c x u)) (hV.const_mul γ),
      integral_const_mul, integral_const, integral_const, probReal_univ, one_smul, one_smul,
      hBellman]
    ring
  rw [hzero, zero_smul]

/-- DMF-GPC parameter update:
`m - (η * c_t) • ∑ j : Fin h, ∇_m log π(m, uHistory j)`. -/
noncomputable def dmfgpcUpdate {H U : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (h : ℕ) (η c_t : ℝ) (π : H → U → ℝ)
    (uHistory : Fin h → U) (m : H) : H :=
  m - (η * c_t) • ∑ j : Fin h, gradient (fun m' ↦ Real.log (π m' (uHistory j))) m

/-- Definitional unfolding of `dmfgpcUpdate`. -/
theorem dmfgpcUpdate_def {H U : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (h : ℕ) (η c_t : ℝ) (π : H → U → ℝ)
    (uHistory : Fin h → U) (m : H) : dmfgpcUpdate h η c_t π uHistory m =
      m - (η * c_t) • ∑ j : Fin h, gradient (fun m' ↦ Real.log (π m' (uHistory j))) m := rfl

/-- Simplification lemma for `dmfgpcUpdate`. -/
@[simp, grind =]
theorem dmfgpcUpdate_apply {H U : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (h : ℕ) (η c_t : ℝ) (π : H → U → ℝ)
    (uHistory : Fin h → U) (m : H) : dmfgpcUpdate h η c_t π uHistory m =
      m - (η * c_t) • ∑ j : Fin h, gradient (fun m' ↦ Real.log (π m' (uHistory j))) m := rfl

/-- With zero step size `η = 0`, `dmfgpcUpdate` leaves `m` unchanged. -/
theorem dmfgpcUpdate_zero_step {H U : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (h : ℕ) (c_t : ℝ) (π : H → U → ℝ)
    (uHistory : Fin h → U) (m : H) : dmfgpcUpdate h 0 c_t π uHistory m = m := by simp

private lemma prob_smul_gradient_log_eq_gradient {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {m : H} (hf_pos : 0 < f m) (hf_diff : DifferentiableAt ℝ f m) :
    f m • gradient (fun m' ↦ Real.log (f m')) m = gradient f m := by
  have hlog : HasGradientAt (fun m' ↦ Real.log (f m')) ((f m)⁻¹ • gradient f m) m := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_gradient]
    exact hf_diff.hasFDerivAt.log hf_pos.ne'
  rw [hlog.gradient, smul_smul, mul_inv_cancel₀ hf_pos.ne', one_smul]

/-- **REINFORCE Policy-Gradient Theorem**: for any differentiable policy family `π : H → U → ℝ`
positive at `m` and any action cost `cost : U → ℝ`,
`∑ a, (cost a * π m a) • ∇_m log π(m, a) = ∇_m (∑ a, π m a * cost a)`. -/
theorem sum_cost_mul_prob_smul_gradient_log_eq_gradient {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype U]
    (π : H → U → ℝ) (m : H) (cost : U → ℝ)
    (hPos : ∀ a, 0 < π m a) (hDiff : ∀ a, DifferentiableAt ℝ (fun m' ↦ π m' a) m) :
    ∑ a : U, (cost a * π m a) • gradient (fun m' ↦ Real.log (π m' a)) m =
      gradient (fun m' ↦ ∑ a : U, π m' a * cost a) m := by
  have hgrad_sum : HasGradientAt (fun m' ↦ ∑ a : U, π m' a * cost a)
      (∑ a : U, cost a • gradient (fun m' ↦ π m' a) m) m := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]; simp_rw [map_smul, toDual_gradient]
    refine HasFDerivAt.fun_sum fun a _ ↦ ?_
    simpa [smul_comm] using (hDiff a).hasFDerivAt.mul_const (cost a)
  rw [hgrad_sum.gradient]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_smul, @prob_smul_gradient_log_eq_gradient H _ _ _ (fun m' ↦ π m' a) m (hPos a) (hDiff a)]

/-- **REINFORCE Score Unbiasedness**: for any policy family `π : H → U → ℝ` taking values in the
standard probability simplex `Δ^U` (`Convexity.StdSimplex`) with positive probabilities and
differentiable coordinates at `m`, `∑ a, π m a • ∇_m log π(m, a) = 0`. -/
theorem sum_prob_smul_gradient_log_eq_zero {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype U]
    (π : H → U → ℝ) (m : H)
    (hSimplex : ∀ m',
      π m' ∈ Set.range (fun t : Convexity.StdSimplex ℝ U ↦ (t.weights : U → ℝ)))
    (hPos : ∀ a, 0 < π m a) (hDiff : ∀ a, DifferentiableAt ℝ (fun m' ↦ π m' a) m) :
    ∑ a : U, π m a • gradient (fun m' ↦ Real.log (π m' a)) m = 0 := by
  have hpg := sum_cost_mul_prob_smul_gradient_log_eq_gradient π m (fun _ ↦ 1) hPos hDiff
  simp only [one_mul, mul_one] at hpg
  have hconst : (fun m' ↦ ∑ a : U, π m' a) = fun _ ↦ (1 : ℝ) :=
    funext fun m' ↦ (mem_actionSimplex_iff.mp (by rw [actionSimplex_def]; exact hSimplex m')).2
  rw [hpg, hconst, gradient_fun_const]

/-- **REINFORCE Score Unbiasedness on `Convexity.StdSimplex`**: for any policy family
`π : H → Convexity.StdSimplex ℝ U` with positive coordinate weights and differentiable weights at
`m`, `∑ a, (π m).weights a • ∇_m log ((π m).weights a) = 0`. -/
theorem sum_stdSimplex_weights_smul_gradient_log_eq_zero {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype U]
    (π : H → Convexity.StdSimplex ℝ U) (m : H) (hPos : ∀ a, 0 < (π m).weights a)
    (hDiff : ∀ a, DifferentiableAt ℝ (fun m' ↦ (π m').weights a) m) :
    ∑ a : U, (π m).weights a • gradient (fun m' ↦ Real.log ((π m').weights a)) m = 0 :=
  sum_prob_smul_gradient_log_eq_zero (fun m' a ↦ (π m').weights a) m
    (fun m' ↦ ⟨π m', rfl⟩) hPos hDiff

/-- Differentiability of `softmaxPolicy` at `m` from differentiability of its logit functions. -/
theorem differentiableAt_softmaxPolicy {H U : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [Fintype U] [Nonempty U]
    (logits : H → U → ℝ) (m : H) (a : U)
    (hDiff : ∀ b, DifferentiableAt ℝ (fun m' ↦ logits m' b) m) :
    DifferentiableAt ℝ (fun m' ↦ softmaxPolicy logits m' a) m := by
  simp_rw [softmaxPolicy_apply, div_eq_mul_inv]
  exact (hDiff a).exp.mul
    ((DifferentiableAt.fun_sum fun b _ ↦ (hDiff b).exp).fun_inv (sum_exp_pos (logits m)).ne')

/-- **Softmax REINFORCE Policy-Gradient Theorem**: for any differentiable logit family
`logits : H → U → ℝ` over a nonempty finite action space `U`,
`∑ a, (cost a * softmaxPolicy logits m a) • ∇_m log (softmaxPolicy logits m a) =
  ∇_m (∑ a, softmaxPolicy logits m a * cost a)`. -/
theorem softmax_reinforce_gradient_eq {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype U] [Nonempty U]
    (logits : H → U → ℝ) (m : H) (cost : U → ℝ)
    (hDiff : ∀ b, DifferentiableAt ℝ (fun m' ↦ logits m' b) m) :
    ∑ a : U, (cost a * softmaxPolicy logits m a) •
        gradient (fun m' ↦ Real.log (softmaxPolicy logits m' a)) m =
      gradient (fun m' ↦ ∑ a : U, softmaxPolicy logits m' a * cost a) m :=
  sum_cost_mul_prob_smul_gradient_log_eq_gradient (softmaxPolicy logits) m cost
    (softmaxPolicy_pos logits m) (fun a ↦ differentiableAt_softmaxPolicy logits m a hDiff)

/-- **Softmax REINFORCE Policy-Gradient Theorem (`C^1` logits)**: specialization of
`softmax_reinforce_gradient_eq` when `logits` has `ContDiff ℝ 1` coordinates. -/
theorem softmax_reinforce_gradient_eq_of_contDiff {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype U] [Nonempty U]
    (logits : H → U → ℝ) (m : H) (cost : U → ℝ)
    (hCont : ∀ b, ContDiff ℝ 1 (fun m' ↦ logits m' b)) :
    ∑ a : U, (cost a * softmaxPolicy logits m a) •
        gradient (fun m' ↦ Real.log (softmaxPolicy logits m' a)) m =
      gradient (fun m' ↦ ∑ a : U, softmaxPolicy logits m' a * cost a) m :=
  softmax_reinforce_gradient_eq logits m cost (fun b ↦ (hCont b).differentiable one_ne_zero m)

/-- **Softmax Score Unbiasedness**: for any differentiable logit family `logits : H → U → ℝ` over
a nonempty finite action space `U`,
`∑ a, softmaxPolicy logits m a • ∇_m log (softmaxPolicy logits m a) = 0`. -/
theorem softmax_sum_prob_smul_gradient_log_eq_zero {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype U] [Nonempty U]
    (logits : H → U → ℝ) (m : H) (hDiff : ∀ b, DifferentiableAt ℝ (fun m' ↦ logits m' b) m) :
    ∑ a : U, softmaxPolicy logits m a •
        gradient (fun m' ↦ Real.log (softmaxPolicy logits m' a)) m = 0 :=
  sum_prob_smul_gradient_log_eq_zero (softmaxPolicy logits) m
    (softmaxPolicy_mem_stdSimplex logits) (softmaxPolicy_pos logits m)
    (fun a ↦ differentiableAt_softmaxPolicy logits m a hDiff)

/-- Explicit log-softmax score identity:
`∇_m log (softmaxPolicy logits m a) = ∇_m (logits m a) - ∑ b, softmaxPolicy logits m b •
  ∇_m (logits m b)`. -/
theorem gradient_log_softmaxPolicy_eq {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype U] [Nonempty U]
    (logits : H → U → ℝ) (m : H) (a : U)
    (hDiff : ∀ b, DifferentiableAt ℝ (fun m' ↦ logits m' b) m) :
    gradient (fun m' ↦ Real.log (softmaxPolicy logits m' a)) m =
      gradient (fun m' ↦ logits m' a) m -
        ∑ b : U, softmaxPolicy logits m b • gradient (fun m' ↦ logits m' b) m := by
  let Z : H → ℝ := fun m' ↦ ∑ b : U, Real.exp (logits m' b)
  have hZ_pos : ∀ m', 0 < Z m' := fun m' ↦ sum_exp_pos (logits m')
  have hlog_eq :
      (fun m' ↦ Real.log (softmaxPolicy logits m' a)) = fun m' ↦ logits m' a - Real.log (Z m') := by
    ext m'
    rw [softmaxPolicy_apply, Real.log_div (Real.exp_pos _).ne' (hZ_pos m').ne', Real.log_exp]
  have hZ_grad : HasGradientAt (fun m' ↦ Real.log (Z m'))
      (∑ b : U, softmaxPolicy logits m b • gradient (fun m' ↦ logits m' b) m) m := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]; simp_rw [map_smul, toDual_gradient]
    have hZ_fderiv :
        HasFDerivAt Z (∑ b : U, Real.exp (logits m b) • fderiv ℝ (fun m' ↦ logits m' b) m) m :=
      HasFDerivAt.fun_sum fun b _ ↦ (hDiff b).hasFDerivAt.exp
    convert hZ_fderiv.log (hZ_pos m).ne' using 1
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [smul_smul, inv_mul_eq_div, softmaxPolicy_apply]
  have htot : HasGradientAt (fun m' ↦ logits m' a - Real.log (Z m'))
      (gradient (fun m' ↦ logits m' a) m -
        ∑ b : U, softmaxPolicy logits m b • gradient (fun m' ↦ logits m' b) m) m := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub, toDual_gradient]
    exact (hDiff a).hasFDerivAt.sub hZ_grad.hasFDerivAt
  rw [hlog_eq]; exact htot.gradient

/-- **Multi-Step History REINFORCE Identity for DMF-GPC**: over `h`-step action histories
`uHist : Fin h → U` distributed independently according to `π m`, the expected outer-product
score sum matches the gradient of the expected `h`-step cost. -/
theorem sum_prod_prob_smul_sum_gradient_log_eq_gradient {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype U]
    (h : ℕ) (π : H → U → ℝ) (m : H) (cost : (Fin h → U) → ℝ)
    (hPos : ∀ a, 0 < π m a) (hDiff : ∀ a, DifferentiableAt ℝ (fun m' ↦ π m' a) m) :
    ∑ uHist : Fin h → U, (cost uHist * ∏ j : Fin h, π m (uHist j)) •
        (∑ j : Fin h, gradient (fun m' ↦ Real.log (π m' (uHist j))) m) =
      gradient (fun m' ↦ ∑ uHist : Fin h → U, (∏ j : Fin h, π m' (uHist j)) * cost uHist) m := by
  have hprod_grad (uHist : Fin h → U) : HasGradientAt (fun m' ↦ ∏ j : Fin h, π m' (uHist j))
      ((∏ j : Fin h, π m (uHist j)) •
        ∑ j : Fin h, gradient (fun m' ↦ Real.log (π m' (uHist j))) m) m := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, map_sum]; simp_rw [toDual_gradient]
    have hp : HasFDerivAt (fun m' ↦ ∏ j : Fin h, π m' (uHist j))
        (∑ j : Fin h, (∏ k ∈ Finset.univ.erase j, π m (uHist k)) •
          fderiv ℝ (fun m' ↦ π m' (uHist j)) m) m :=
      HasFDerivAt.finsetProd (g := fun j m' ↦ π m' (uHist j))
        fun j _ ↦ (hDiff (uHist j)).hasFDerivAt
    convert hp using 1; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlog_fd : fderiv ℝ (fun m' ↦ Real.log (π m' (uHist j))) m =
        (π m (uHist j))⁻¹ • fderiv ℝ (fun m' ↦ π m' (uHist j)) m :=
      ((hDiff (uHist j)).hasFDerivAt.log (hPos (uHist j)).ne').fderiv
    rw [hlog_fd, smul_smul, ← Finset.mul_prod_erase Finset.univ
      (fun k : Fin h ↦ π m (uHist k)) (Finset.mem_univ j), mul_assoc,
      mul_comm (∏ x ∈ Finset.univ.erase j, π m (uHist x)) _, ← mul_assoc,
      mul_inv_cancel₀ (hPos (uHist j)).ne', one_mul]
  have hsum_grad :
      HasGradientAt (fun m' ↦ ∑ uHist : Fin h → U, (∏ j : Fin h, π m' (uHist j)) * cost uHist)
        (∑ uHist : Fin h → U, cost uHist • ((∏ j : Fin h, π m (uHist j)) •
          ∑ j : Fin h, gradient (fun m' ↦ Real.log (π m' (uHist j))) m)) m := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]; simp_rw [map_smul]
    refine HasFDerivAt.fun_sum fun uHist _ ↦ ?_
    have hmul := (hprod_grad uHist).hasFDerivAt.mul_const (cost uHist)
    rw [map_smul] at hmul; exact hmul
  rw [hsum_grad.gradient]
  exact Finset.sum_congr rfl fun uHist _ ↦ by rw [mul_smul, smul_comm]

end DiscreteControl

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for `gaussianScoreGradient_eq`. -/
theorem witness_gaussianScoreGradient_fin_two (u : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun u' : EuclideanSpace ℝ (Fin 2) ↦
        ∫ n, MvPolynomial.eval (fun k ↦ (u' + n) k) (MvPolynomial.X (0 : Fin 2))
          ∂ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) u =
      Optimization.matMulVecEuc (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
        (∫ n, MvPolynomial.eval (fun k ↦ (u + n) k) (MvPolynomial.X (0 : Fin 2)) • n
          ∂ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  gaussianScoreGradient_eq (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.PosDef.one
    (MvPolynomial.X (0 : Fin 2)) u

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` and binary action space `Fin 2` for
`softmaxPolicy_mem_stdSimplex`, `softmax_sum_prob_smul_gradient_log_eq_zero`, and
`softmax_reinforce_gradient_eq` with coordinate logits `logits m a = m a`. -/
theorem witness_softmax_reinforce_fin_two (m : EuclideanSpace ℝ (Fin 2)) (cost : Fin 2 → ℝ) :
    let logits : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun m' a ↦ m' a
    softmaxPolicy logits m ∈ actionSimplex (Fin 2) ∧
      (∑ a : Fin 2, softmaxPolicy logits m a •
          gradient (fun m' ↦ Real.log (softmaxPolicy logits m' a)) m = 0) ∧
      (∑ a : Fin 2, (cost a * softmaxPolicy logits m a) •
          gradient (fun m' ↦ Real.log (softmaxPolicy logits m' a)) m =
        gradient (fun m' ↦ ∑ a : Fin 2, softmaxPolicy logits m' a * cost a) m) := by
  intro logits
  have hDiff : ∀ b : Fin 2, DifferentiableAt ℝ (fun m' ↦ logits m' b) m :=
    fun b ↦ (EuclideanSpace.proj (𝕜 := ℝ) b).differentiableAt
  exact ⟨softmaxPolicy_mem_stdSimplex logits m,
    softmax_sum_prob_smul_gradient_log_eq_zero logits m hDiff,
    softmax_reinforce_gradient_eq logits m cost hDiff⟩

end Witnesses

end Papers.arxiv_2305_17552
