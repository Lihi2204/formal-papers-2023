module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Wilder Lavington, Sharan Vaswani,
   Reza Babanezhad, Mark Schmidt, Nicolas Le Roux, "Target-based Surrogates for Stochastic
   Optimization", arXiv:2302.02607 (v2), https://arxiv.org/abs/2302.02607v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.EntropicMirror
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2302_02607.Defs
public import TauCeti.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Generalized Linear Logistic Model, Target-Space Online Newton Step, and Mirror Descent

Section 2 logistic regression target model (`L = 1 / 4` smoothness and convexity) and Appendix B
Online Newton Step (B.1) and Stochastic Mirror Descent (B.2) extensions for `arXiv:2302.02607v2`
under standard Lean axioms.

## Main declarations

- `logisticScalarLoss`, `logisticProb`, `logisticScalarGrad`, `logisticTargetLoss`,
  `logisticTargetGrad`, `hasDerivAt_logisticScalarLoss`, `hasDerivAt_logisticScalarGrad`,
  `convexOn_logisticScalarLoss`, `hasLipschitzGrad_logisticScalarLoss`,
  `convexOn_logisticTargetLoss`, `hasLipschitzGrad_logisticTargetLoss`,
  `hasLipschitzGrad_compObjective_logistic`.
- `onlineNewtonHalfStep`, `onlineNewtonSurrogate`, `onlineNewtonSurrogate_eq_inner_add_hessian`,
  `onlineNewton_argmin_eq`, `onlineNewton_squaredLoss_eq`, `logisticNewtonSurrogate`,
  `logisticNewton_argmin_eq`.
- `scalarBregman`, `sepBregman`, `sepBregman_half_sq_eq`, `fsmd_isMinOn_iff`,
  `fsmd_printed_second_arg_counterexample`.
- `negEntropyMap`, `negEntropyBregman`, `negEntropyBregman_eq_sum_klDivergenceScalar`,
  `negEntropyBregman_nonneg`, `negEntropy_bregman_printed_sign_counterexample`,
  `negEntropyBregman_stdSimplex_eq`, `expWeights_update_iff`, `multiclassLogLikelihood`,
  `negEntropy_simplex_proj_isMinOn_iff`.

## Source correspondence & errata

- `Sections/Problem.tex` (`sec:problem`, line 5) and `Appendix/Algorithms.tex` (`app:newton`,
  `app:smd`). Two compiled display typos in `Appendix/Algorithms.tex:31, 37` (`arXiv:2302.02607v2`)
  are repaired alongside genuine-carrier counterexamples; see `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2302_02607

open Convexity Filter Set Topology TauCeti
open scoped BigOperators InnerProductSpace

/-! ### Section 2 & Appendix B.1: Logistic regression target loss and `1 / 4`-smoothness -/

/-- Scalar logistic loss `ℓ(z) = log(1 + exp(-y z))` (`Sections/Problem.tex:5`). -/
def logisticScalarLoss (y z : ℝ) : ℝ := Real.log (1 + Real.exp (-y * z))

lemma logisticScalarLoss_def (y z : ℝ) :
    logisticScalarLoss y z = Real.log (1 + Real.exp (-y * z)) := by rfl

/-- Positive-margin logistic probability `p_t = 1 / (1 + exp(-y z))`
(`Appendix/Algorithms.tex:19`). -/
def logisticProb (y z : ℝ) : ℝ := 1 / (1 + Real.exp (-y * z))

lemma logisticProb_def (y z : ℝ) : logisticProb y z = 1 / (1 + Real.exp (-y * z)) := by rfl

/-- Scalar derivative `-y / (1 + exp(y z))` of `logisticScalarLoss y`
(`Appendix/Algorithms.tex:17`). -/
def logisticScalarGrad (y z : ℝ) : ℝ := -y / (1 + Real.exp (y * z))

lemma logisticScalarGrad_def (y z : ℝ) :
    logisticScalarGrad y z = -y / (1 + Real.exp (y * z)) := by rfl

private lemma exp_neg_mul_exp (y z : ℝ) : Real.exp (-(y * z)) * Real.exp (y * z) = 1 := by
  rw [← Real.exp_add]; simp

theorem logisticProb_pos (y z : ℝ) : 0 < logisticProb y z := by rw [logisticProb_def]; positivity

theorem logisticProb_lt_one (y z : ℝ) : logisticProb y z < 1 := by
  rw [logisticProb_def, div_lt_one (by positivity)]; linarith [Real.exp_pos (-y * z)]

theorem one_sub_logisticProb_eq (y z : ℝ) :
    1 - logisticProb y z = 1 / (1 + Real.exp (y * z)) := by
  rw [logisticProb_def, neg_mul]
  have h1 : 1 + Real.exp (-(y * z)) ≠ 0 := by positivity
  have h2 : 1 + Real.exp (y * z) ≠ 0 := by positivity
  field_simp [h1, h2]; nlinarith [exp_neg_mul_exp y z]

/-- First derivative of `logisticScalarLoss y` (`Appendix/Algorithms.tex:17`). -/
theorem hasDerivAt_logisticScalarLoss (y z : ℝ) :
    HasDerivAt (logisticScalarLoss y) (-y / (1 + Real.exp (y * z))) z := by
  have hlin : HasDerivAt (fun u : ℝ ↦ -y * u) (-y) z := by
    simpa using (hasDerivAt_id z).const_mul (-y)
  have hexp : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (-y * u)) (Real.exp (-y * z) * (-y)) z := by
    simpa using ((Real.hasDerivAt_exp (-y * z)).comp z hlin).const_add 1
  have hpos : 1 + Real.exp (-y * z) ≠ 0 := by positivity
  have hpos2 : 1 + Real.exp (y * z) ≠ 0 := by positivity
  have hlog : HasDerivAt (logisticScalarLoss y)
      (Real.exp (-y * z) * (-y) / (1 + Real.exp (-y * z))) z := hexp.log hpos
  have heq : Real.exp (-y * z) * (-y) / (1 + Real.exp (-y * z)) = -y / (1 + Real.exp (y * z)) := by
    rw [neg_mul] at hpos ⊢
    field_simp [hpos, hpos2]
    calc
      -(y * Real.exp (-(y * z)) * (1 + Real.exp (y * z)))
          = -(y * (Real.exp (-(y * z)) + Real.exp (-(y * z)) * Real.exp (y * z))) := by ring
      _ = -(y * (1 + Real.exp (-(y * z)))) := by rw [exp_neg_mul_exp]; ring
  rwa [heq] at hlog

/-- Second derivative of `logisticScalarLoss y` for binary labels `y ^ 2 = 1`
(`Appendix/Algorithms.tex:17-19`). -/
theorem hasDerivAt_logisticScalarGrad {y : ℝ} (hy : y ^ 2 = 1) (z : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -y / (1 + Real.exp (y * u)))
      ((1 - logisticProb y z) * logisticProb y z) z := by
  have hlin : HasDerivAt (fun u : ℝ ↦ y * u) y z := by simpa using (hasDerivAt_id z).const_mul y
  have hden : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (y * u)) (Real.exp (y * z) * y) z := by
    simpa using ((Real.hasDerivAt_exp (y * z)).comp z hlin).const_add 1
  have hpos : 1 + Real.exp (y * z) ≠ 0 := by positivity
  have hpos_neg : 1 + Real.exp (-(y * z)) ≠ 0 := by positivity
  have hmul : HasDerivAt (fun u : ℝ ↦ -y * (1 + Real.exp (y * u))⁻¹)
      (-y * (-(Real.exp (y * z) * y) / (1 + Real.exp (y * z)) ^ 2)) z :=
    (hden.inv hpos).const_mul (-y)
  have hfn : (fun u : ℝ ↦ -y * (1 + Real.exp (y * u))⁻¹) =
      fun u : ℝ ↦ -y / (1 + Real.exp (y * u)) := by ext u; ring
  rw [hfn] at hmul
  have hval : -y * (-(Real.exp (y * z) * y) / (1 + Real.exp (y * z)) ^ 2) =
      (1 - logisticProb y z) * logisticProb y z := by
    rw [one_sub_logisticProb_eq, logisticProb_def, neg_mul]
    field_simp [hpos, hpos_neg]
    calc
      y ^ 2 * Real.exp (y * z) * (1 + Real.exp (-(y * z)))
          = Real.exp (y * z) + Real.exp (-(y * z)) * Real.exp (y * z) := by rw [hy]; ring
      _ = 1 + Real.exp (y * z) := by rw [exp_neg_mul_exp]; ring
  rwa [hval] at hmul

/-- The logistic Hessian entry `(1 - p_t) p_t` equals `(1 / (1 + exp(y z))) * (1 / (1 + exp(-y z)))`
and lies strictly in `(0, 1 / 4]` (`Sections/Problem.tex:5` and `Appendix/Algorithms.tex:17`). -/
theorem logisticHessian_eq_and_bounds (y z : ℝ) :
    (1 - logisticProb y z) * logisticProb y z =
      1 / (1 + Real.exp (y * z)) * (1 / (1 + Real.exp (-y * z))) ∧
    0 < (1 - logisticProb y z) * logisticProb y z ∧
    (1 - logisticProb y z) * logisticProb y z ≤ 1 / 4 :=
  ⟨by rw [one_sub_logisticProb_eq, logisticProb_def],
    mul_pos (sub_pos.mpr (logisticProb_lt_one y z)) (logisticProb_pos y z),
    by nlinarith [sq_nonneg (logisticProb y z - 1 / 2)]⟩

/-- Convexity of `logisticScalarLoss y` on `ℝ` for `y ^ 2 = 1`. -/
theorem convexOn_logisticScalarLoss {y : ℝ} (hy : y ^ 2 = 1) :
    ConvexOn ℝ univ (logisticScalarLoss y) := by
  have hd1 : ∀ z : ℝ, HasDerivAt (logisticScalarLoss y) (logisticScalarGrad y z) z :=
    fun z ↦ hasDerivAt_logisticScalarLoss y z
  have hd2 : ∀ z : ℝ, HasDerivAt (logisticScalarGrad y)
      ((1 - logisticProb y z) * logisticProb y z) z := fun z ↦ hasDerivAt_logisticScalarGrad hy z
  have hderiv1 : deriv (logisticScalarLoss y) = logisticScalarGrad y :=
    funext fun z ↦ (hd1 z).deriv
  refine convexOn_univ_of_deriv2_nonneg (fun z ↦ (hd1 z).differentiableAt) ?_ fun z ↦ ?_
  · rw [hderiv1]; exact fun z ↦ (hd2 z).differentiableAt
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply,
      hderiv1, (hd2 z).deriv]
    exact (logisticHessian_eq_and_bounds y z).2.1.le

/-- `(1 / 4)`-smoothness of `logisticScalarLoss y` on `ℝ` for `y ^ 2 = 1`
(`Sections/Problem.tex:5`). -/
theorem hasLipschitzGrad_logisticScalarLoss {y : ℝ} (hy : y ^ 2 = 1) :
    HasLipschitzGrad (1 / 4) (logisticScalarLoss y) (logisticScalarGrad y) := by
  rw [hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun z ↦ ?_, fun x z ↦ ?_⟩
  · have hclm : innerSL ℝ (logisticScalarGrad y z) =
        ContinuousLinearMap.toSpanSingleton ℝ (-y / (1 + Real.exp (y * z))) := by
      ext; simp [logisticScalarGrad_def]
    rw [hclm, ← hasDerivAt_iff_hasFDerivAt]
    exact hasDerivAt_logisticScalarLoss y z
  · have hbound : ∀ u ∈ univ, ‖(1 - logisticProb y u) * logisticProb y u‖ ≤ (1 : ℝ) / 4 := by
      intro u _
      rw [Real.norm_of_nonneg (logisticHessian_eq_and_bounds y u).2.1.le]
      exact (logisticHessian_eq_and_bounds y u).2.2
    have hd2 : ∀ u ∈ univ,
        HasDerivWithinAt (logisticScalarGrad y) ((1 - logisticProb y u) * logisticProb y u)
          univ u := fun u _ ↦ (hasDerivAt_logisticScalarGrad hy u).hasDerivWithinAt
    exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hd2 hbound (mem_univ z)
      (mem_univ x)

/-- Unnormalized `n`-sample logistic target loss `ℓ(z) = ∑_{i=1}^n log(1 + exp(-y_i z_i))` on
`EuclideanSpace ℝ (Fin n)` (`Sections/Problem.tex:5`). -/
def logisticTargetLoss {n : ℕ} (y : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, logisticScalarLoss (y i) (z i)

lemma logisticTargetLoss_def {n : ℕ} (y : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    logisticTargetLoss y z = ∑ i : Fin n, logisticScalarLoss (y i) (z i) := by rfl

/-- Gradient of `logisticTargetLoss y` on `EuclideanSpace ℝ (Fin n)`. -/
def logisticTargetGrad {n : ℕ} (y : Fin n → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin n, sepCoordGrad (fun j ↦ logisticScalarGrad (y j)) i z

lemma logisticTargetGrad_def {n : ℕ} (y : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    logisticTargetGrad y z =
      ∑ i : Fin n, sepCoordGrad (fun j ↦ logisticScalarGrad (y j)) i z := by rfl

@[simp]
theorem logisticTargetGrad_apply {n : ℕ} (y : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : logisticTargetGrad y z i = logisticScalarGrad (y i) (z i) := by
  rw [logisticTargetGrad_def]
  have hsum : (∑ j : Fin n, sepCoordGrad (fun k ↦ logisticScalarGrad (y k)) j z) i =
      ∑ j : Fin n, sepCoordGrad (fun k ↦ logisticScalarGrad (y k)) j z i := by simp
  rw [hsum, Finset.sum_eq_single i]
  · exact sepCoordGrad_apply_same _ i z
  · exact fun j _ hji ↦ sepCoordGrad_apply_ne _ hji.symm z
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Convexity of `logisticTargetLoss y` on `EuclideanSpace ℝ (Fin n)` when `∀ i, (y i) ^ 2 = 1`. -/
theorem convexOn_logisticTargetLoss {n : ℕ} {y : Fin n → ℝ} (hy : ∀ i : Fin n, (y i) ^ 2 = 1) :
    ConvexOn ℝ univ (logisticTargetLoss y) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  simp only [logisticTargetLoss_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa only [smul_eq_mul] using
      (convexOn_logisticScalarLoss (hy i)).2 (mem_univ (x i)) (mem_univ (z i)) ha hb hab

/-- `(1 / 4)`-smoothness of `logisticTargetLoss y` on `EuclideanSpace ℝ (Fin n)` for binary labels
`∀ i, (y i) ^ 2 = 1` (`L = 1 / 4` in `Sections/Problem.tex:5`). -/
theorem hasLipschitzGrad_logisticTargetLoss {n : ℕ} {y : Fin n → ℝ}
    (hy : ∀ i : Fin n, (y i) ^ 2 = 1) :
    HasLipschitzGrad (1 / 4) (logisticTargetLoss y) (logisticTargetGrad y) := by
  rw [hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun z ↦ ?_, fun x z ↦ ?_⟩
  · have hcoord : ∀ i : Fin n,
        HasFDerivAt (sepCoordLoss (fun j ↦ logisticScalarLoss (y j)) i)
          (innerSL ℝ (sepCoordGrad (fun j ↦ logisticScalarGrad (y j)) i z)) z := fun i ↦
      (hasLipschitzGrad_sepCoordLoss (ℓCoord := fun j ↦ logisticScalarLoss (y j))
        (dℓCoord := fun j ↦ logisticScalarGrad (y j)) (i := i)
        (hasLipschitzGrad_logisticScalarLoss (hy i))).hasFDerivAt z
    have hsum : HasFDerivAt
        (fun w ↦ ∑ i : Fin n, sepCoordLoss (fun j ↦ logisticScalarLoss (y j)) i w)
        (∑ i : Fin n, innerSL ℝ (sepCoordGrad (fun j ↦ logisticScalarGrad (y j)) i z)) z := by
      simpa using HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
    have hfn : (fun w ↦ ∑ i : Fin n, sepCoordLoss (fun j ↦ logisticScalarLoss (y j)) i w) =
        logisticTargetLoss y := by ext w; simp [logisticTargetLoss_def]
    rw [hfn] at hsum
    convert hsum using 1; ext v; simp [logisticTargetGrad_def]
  · have hsq : ‖logisticTargetGrad y x - logisticTargetGrad y z‖ ^ 2 ≤
        ((1 / 4 : ℝ) * ‖x - z‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := (hasLipschitzGrad_logisticScalarLoss (hy i)).lipschitz (x i) (z i)
      have hcoord : (logisticTargetGrad y x - logisticTargetGrad y z) i =
          logisticScalarGrad (y i) (x i) - logisticScalarGrad (y i) (z i) := by simp
      rw [hcoord, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hi 2
    exact le_of_sq_le_sq hsq (by positivity)

/-- Composite logistic regression `h(θ) = logisticTargetLoss y (X θ)` for a bounded linear feature
map `X : Θ →L[ℝ] EuclideanSpace ℝ (Fin n)` and binary labels `∀ i, (y i)^2 = 1` is
`(1 / 4 * ‖X‖ ^ 2)`-smooth (and in particular `‖X‖ ^ 2`-smooth) with gradient
`θ ↦ X.adjoint (logisticTargetGrad y (X θ))`. -/
theorem hasLipschitzGrad_compObjective_logistic {Θ : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {n : ℕ} (X : Θ →L[ℝ] EuclideanSpace ℝ (Fin n))
    {y : Fin n → ℝ} (hy : ∀ i : Fin n, (y i) ^ 2 = 1) :
    HasLipschitzGrad (1 / 4 * ‖X‖ ^ 2) (compObjective (logisticTargetLoss y) X)
      (fun θ ↦ X.adjoint (logisticTargetGrad y (X θ))) ∧
    HasLipschitzGrad (‖X‖ ^ 2) (compObjective (logisticTargetLoss y) X)
      (fun θ ↦ X.adjoint (logisticTargetGrad y (X θ))) := by
  have hL := hasLipschitzGrad_logisticTargetLoss hy
  have hmain : HasLipschitzGrad (1 / 4 * ‖X‖ ^ 2) (compObjective (logisticTargetLoss y) X)
      (fun θ ↦ X.adjoint (logisticTargetGrad y (X θ))) := by
    rw [hasLipschitzGrad_iff]
    refine ⟨by positivity, fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
    · have hcomp : HasFDerivAt (compObjective (logisticTargetLoss y) X)
          ((innerSL ℝ (logisticTargetGrad y (X θ))).comp X) θ := by
        rw [compObjective_def]
        exact HasFDerivAt.comp θ (hL.hasFDerivAt (X θ)) X.hasFDerivAt
      have hclm : (innerSL ℝ (logisticTargetGrad y (X θ))).comp X =
          innerSL ℝ (X.adjoint (logisticTargetGrad y (X θ))) := by
        ext v
        rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply,
          ContinuousLinearMap.adjoint_inner_left]
      rwa [hclm] at hcomp
    · rw [← map_sub]
      calc ‖X.adjoint (logisticTargetGrad y (X θ₁) - logisticTargetGrad y (X θ₂))‖
          ≤ ‖X.adjoint‖ * ‖logisticTargetGrad y (X θ₁) - logisticTargetGrad y (X θ₂)‖ :=
            X.adjoint.le_opNorm _
        _ = ‖X‖ * ‖logisticTargetGrad y (X θ₁) - logisticTargetGrad y (X θ₂)‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ ‖X‖ * ((1 / 4 : ℝ) * ‖X θ₁ - X θ₂‖) :=
            mul_le_mul_of_nonneg_left (hL.lipschitz (X θ₁) (X θ₂)) (norm_nonneg X)
        _ = (1 / 4 * ‖X‖) * ‖X (θ₁ - θ₂)‖ := by rw [← map_sub]; ring
        _ ≤ (1 / 4 * ‖X‖) * (‖X‖ * ‖θ₁ - θ₂‖) :=
            mul_le_mul_of_nonneg_left (X.le_opNorm _) (by positivity)
        _ = (1 / 4 * ‖X‖ ^ 2) * ‖θ₁ - θ₂‖ := by ring
  exact ⟨hmain, hmain.mono (by nlinarith [sq_nonneg ‖X‖])⟩

/-! ### Appendix B.1: Target-space Online Newton Step (`eq:online-newton-1`, `eq:online-newton-2`)
-/

/-- Unconstrained target-space Online Newton half-step
`z_{t+1/2} = z_t - (η_t / h_{i_t}) ∇_z ℓ_t(z_t)` (`Appendix/Algorithms.tex:9`). -/
def onlineNewtonHalfStep {n : ℕ} (dℓCoord : Fin n → ℝ → ℝ) (hii η : ℝ)
    (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  zt - (η / hii) • sepCoordGrad dℓCoord i zt

lemma onlineNewtonHalfStep_def {n : ℕ} (dℓCoord : Fin n → ℝ → ℝ) (hii η : ℝ)
    (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    onlineNewtonHalfStep dℓCoord hii η zt i = zt - (η / hii) • sepCoordGrad dℓCoord i zt := by rfl

@[simp]
theorem onlineNewtonHalfStep_apply_same {n : ℕ} (dℓCoord : Fin n → ℝ → ℝ) (hii η : ℝ)
    (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    onlineNewtonHalfStep dℓCoord hii η zt i i = zt i - η / hii * dℓCoord i (zt i) := by
  simp [onlineNewtonHalfStep_def]

theorem onlineNewtonHalfStep_apply_ne {n : ℕ} (dℓCoord : Fin n → ℝ → ℝ) (hii η : ℝ)
    (zt : EuclideanSpace ℝ (Fin n)) {i j : Fin n} (hij : j ≠ i) :
    onlineNewtonHalfStep dℓCoord hii η zt i j = zt j := by
  simp [onlineNewtonHalfStep_def, sepCoordGrad_apply_ne _ hij]

/-- Parameter-space Online Newton surrogate (`Appendix/Algorithms.tex:11`, `eq:online-newton-2`). -/
def onlineNewtonSurrogate {Θ : Type*} {n : ℕ} (dℓCoord : Fin n → ℝ → ℝ) (hii : ℝ)
    (f : Θ → EuclideanSpace ℝ (Fin n)) (η : ℝ) (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (θ : Θ) : ℝ :=
  dℓCoord i (zt i) * (f θ i - zt i) + hii / (2 * η) * (f θ i - zt i) ^ 2

lemma onlineNewtonSurrogate_def {Θ : Type*} {n : ℕ} (dℓCoord : Fin n → ℝ → ℝ) (hii : ℝ)
    (f : Θ → EuclideanSpace ℝ (Fin n)) (η : ℝ) (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (θ : Θ) : onlineNewtonSurrogate dℓCoord hii f η zt i θ =
      dℓCoord i (zt i) * (f θ i - zt i) + hii / (2 * η) * (f θ i - zt i) ^ 2 := by rfl

private lemma inner_sepCoordGrad_sub {p : ℕ} (dℓCoord : Fin p → ℝ → ℝ) (i : Fin p)
    (zt z : EuclideanSpace ℝ (Fin p)) :
    ⟪sepCoordGrad dℓCoord i zt, z - zt⟫_ℝ = dℓCoord i (zt i) * (z i - zt i) := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [mul_comm]
  · exact fun j _ hji ↦ by simp [sepCoordGrad_apply_ne _ hji]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Inner-product and coordinate-Hessian seminorm representation of `onlineNewtonSurrogate`
(`Appendix/Algorithms.tex:11`, `eq:online-newton-2`). -/
theorem onlineNewtonSurrogate_eq_inner_add_hessian {Θ : Type*} {n : ℕ} (dℓCoord : Fin n → ℝ → ℝ)
    (hii : ℝ) (f : Θ → EuclideanSpace ℝ (Fin n)) (η : ℝ) (zt : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (θ : Θ) :
    onlineNewtonSurrogate dℓCoord hii f η zt i θ =
      ⟪sepCoordGrad dℓCoord i zt, f θ - zt⟫_ℝ +
        1 / (2 * η) * (hii * coordProjNormSq i (f θ - zt)) := by
  rw [onlineNewtonSurrogate_def, inner_sepCoordGrad_sub, coordProjNormSq_eq_sq, PiLp.sub_apply]
  ring

private lemma onlineNewton_proj_eq_scale_add {Θ : Type*} {n : ℕ} (dℓCoord : Fin n → ℝ → ℝ)
    {hii η : ℝ} (hhii : hii ≠ 0) (hη : η ≠ 0) (f : Θ → EuclideanSpace ℝ (Fin n))
    (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n) (θ : Θ) :
    1 / 2 * coordProjNormSq i (f θ - onlineNewtonHalfStep dℓCoord hii η zt i) =
      η / hii * onlineNewtonSurrogate dℓCoord hii f η zt i θ +
        1 / 2 * (η / hii * dℓCoord i (zt i)) ^ 2 := by
  rw [coordProjNormSq_eq_sq, PiLp.sub_apply, onlineNewtonHalfStep_apply_same,
    onlineNewtonSurrogate_def]
  field_simp [hhii, hη]; ring

/-- Exact argmin equivalence between the target-space Online Newton Step (`eq:online-newton-1`) and
the parameter-space Online Newton surrogate (`eq:online-newton-2`) for `0 < η` and `0 < hii`. -/
theorem onlineNewton_argmin_eq {Θ : Type*} {n : ℕ} (dℓCoord : Fin n → ℝ → ℝ) {hii η : ℝ}
    (hη : 0 < η) (hhii : 0 < hii) (f : Θ → EuclideanSpace ℝ (Fin n))
    (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    {z | ∃ θ, IsMinOn (onlineNewtonSurrogate dℓCoord hii f η zt i) univ θ ∧ z = f θ} =
      {z ∈ range f | IsMinOn (fun z ↦ 1 / 2 * coordProjNormSq i
        (z - onlineNewtonHalfStep dℓCoord hii η zt i)) (range f) z} := by
  have hscale : 0 < η / hii := div_pos hη hhii
  ext z; simp only [mem_ofPred_eq, mem_range]; constructor
  · rintro ⟨θ, hmin, rfl⟩
    refine ⟨⟨θ, rfl⟩, fun w ⟨θ', hw⟩ ↦ ?_⟩; subst hw
    change 1 / 2 * coordProjNormSq i (f θ - onlineNewtonHalfStep dℓCoord hii η zt i) ≤
      1 / 2 * coordProjNormSq i (f θ' - onlineNewtonHalfStep dℓCoord hii η zt i)
    rw [onlineNewton_proj_eq_scale_add dℓCoord hhii.ne' hη.ne' f zt i θ,
      onlineNewton_proj_eq_scale_add dℓCoord hhii.ne' hη.ne' f zt i θ']
    linarith [mul_le_mul_of_nonneg_left (hmin (mem_univ θ')) hscale.le]
  · rintro ⟨⟨θ, rfl⟩, hmin⟩
    refine ⟨θ, fun θ' _ ↦ ?_, rfl⟩
    have hle : 1 / 2 * coordProjNormSq i (f θ - onlineNewtonHalfStep dℓCoord hii η zt i) ≤
        1 / 2 * coordProjNormSq i (f θ' - onlineNewtonHalfStep dℓCoord hii η zt i) := hmin ⟨θ', rfl⟩
    rw [onlineNewton_proj_eq_scale_add dℓCoord hhii.ne' hη.ne' f zt i θ,
      onlineNewton_proj_eq_scale_add dℓCoord hhii.ne' hη.ne' f zt i θ'] at hle
    exact le_of_mul_le_mul_left (by linarith) hscale

/-- Squared-loss instantiation (`hii = 1`, `Appendix/Algorithms.tex:13`): Online Newton recovers
target-space SGD and matches `stochTargetSurrogate` up to `ℓCoord i (zt i)`. -/
theorem onlineNewton_squaredLoss_eq {Θ : Type*} {n : ℕ} (ℓCoord dℓCoord : Fin n → ℝ → ℝ)
    (f : Θ → EuclideanSpace ℝ (Fin n)) (η : ℝ) (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    onlineNewtonHalfStep dℓCoord 1 η zt i = zt - η • sepCoordGrad dℓCoord i zt ∧
    ∀ θ : Θ, ℓCoord i (zt i) + onlineNewtonSurrogate dℓCoord 1 f η zt i θ =
      stochTargetSurrogate ℓCoord dℓCoord f η zt i θ :=
  ⟨by simp [onlineNewtonHalfStep_def], fun θ ↦ by
    rw [onlineNewtonSurrogate_def, stochTargetSurrogate_def]; ring⟩

/-- Logistic Online Newton surrogate (`eq:logistic-newton-surrogate`,
`Appendix/Algorithms.tex:21`). -/
def logisticNewtonSurrogate {Θ : Type*} {n : ℕ} (y : Fin n → ℝ)
    (f : Θ → EuclideanSpace ℝ (Fin n)) (η : ℝ) (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (θ : Θ) : ℝ :=
  (-y i / (1 + Real.exp (y i * zt i))) * (f θ i - zt i) +
    (1 - logisticProb (y i) (zt i)) * logisticProb (y i) (zt i) / (2 * η) * (f θ i - zt i) ^ 2

lemma logisticNewtonSurrogate_def {Θ : Type*} {n : ℕ} (y : Fin n → ℝ)
    (f : Θ → EuclideanSpace ℝ (Fin n)) (η : ℝ) (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (θ : Θ) : logisticNewtonSurrogate y f η zt i θ =
      (-y i / (1 + Real.exp (y i * zt i))) * (f θ i - zt i) +
        (1 - logisticProb (y i) (zt i)) * logisticProb (y i) (zt i) / (2 * η) *
          (f θ i - zt i) ^ 2 := by rfl

/-- Logistic instantiation of the Online Newton Step (`Appendix/Algorithms.tex:15-23`): for `0 < η`,
`logisticNewtonSurrogate` equals `onlineNewtonSurrogate` with Hessian `(1 - p_t) p_t > 0` and shares
the exact target-space minimizers of `eq:online-newton-1`. -/
theorem logisticNewton_argmin_eq {Θ : Type*} {n : ℕ} (y : Fin n → ℝ)
    (f : Θ → EuclideanSpace ℝ (Fin n)) {η : ℝ} (hη : 0 < η) (zt : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    (∀ θ : Θ, logisticNewtonSurrogate y f η zt i θ =
      onlineNewtonSurrogate (fun j ↦ logisticScalarGrad (y j))
        ((1 - logisticProb (y i) (zt i)) * logisticProb (y i) (zt i)) f η zt i θ) ∧
    {z | ∃ θ, IsMinOn (logisticNewtonSurrogate y f η zt i) univ θ ∧ z = f θ} =
      {z ∈ range f | IsMinOn (fun z ↦ 1 / 2 * coordProjNormSq i
        (z - onlineNewtonHalfStep (fun j ↦ logisticScalarGrad (y j))
          ((1 - logisticProb (y i) (zt i)) * logisticProb (y i) (zt i)) η zt i)) (range f) z} := by
  have hfn : logisticNewtonSurrogate y f η zt i =
      onlineNewtonSurrogate (fun j ↦ logisticScalarGrad (y j))
        ((1 - logisticProb (y i) (zt i)) * logisticProb (y i) (zt i)) f η zt i := by
    ext θ; rw [logisticNewtonSurrogate_def, onlineNewtonSurrogate_def, logisticScalarGrad_def]
  refine ⟨fun θ ↦ congrFun hfn θ, ?_⟩
  rw [hfn]
  exact onlineNewton_argmin_eq _ hη (logisticHessian_eq_and_bounds (y i) (zt i)).2.1 f zt i

/-! ### Appendix B.2: Target-space Stochastic Mirror Descent (`eq:fsmd-1`, `eq:fsmd-2`) -/

/-- Scalar 1D Bregman divergence `D_φ(y, x) = φ(y) - φ(x) - φ'(x)(y - x)`
(`Appendix/Algorithms.tex:28`). -/
def scalarBregman (φ dφ : ℝ → ℝ) (y x : ℝ) : ℝ := φ y - φ x - dφ x * (y - x)

lemma scalarBregman_def (φ dφ : ℝ → ℝ) (y x : ℝ) :
    scalarBregman φ dφ y x = φ y - φ x - dφ x * (y - x) := by rfl

@[simp]
theorem scalarBregman_self (φ dφ : ℝ → ℝ) (x : ℝ) : scalarBregman φ dφ x x = 0 := by
  rw [scalarBregman_def]; ring

/-- Separable Bregman divergence `D_φ(y, x) = ∑_{j=1}^p D_{φ_j}(y^j, x^j)` on
`EuclideanSpace ℝ (Fin p)` (`Appendix/Algorithms.tex:28`). -/
def sepBregman {p : ℕ} (φ dφ : Fin p → ℝ → ℝ) (y x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ j : Fin p, scalarBregman (φ j) (dφ j) (y j) (x j)

lemma sepBregman_def {p : ℕ} (φ dφ : Fin p → ℝ → ℝ) (y x : EuclideanSpace ℝ (Fin p)) :
    sepBregman φ dφ y x = ∑ j : Fin p, scalarBregman (φ j) (dφ j) (y j) (x j) := by rfl

/-- Euclidean mirror-map identity (`Appendix/Algorithms.tex:33`): for `φ_j(u) = (1 / 2) u ^ 2`
with `dφ_j(u) = u`, `sepBregman` equals `(1 / 2) ‖y - x‖ ^ 2`. -/
theorem sepBregman_half_sq_eq {p : ℕ} (y x : EuclideanSpace ℝ (Fin p)) :
    sepBregman (fun _ u ↦ 1 / 2 * u ^ 2) (fun _ u ↦ u) y x = 1 / 2 * ‖y - x‖ ^ 2 := by
  rw [sepBregman_def, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [scalarBregman_def, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring

/-- Repaired Stochastic Mirror Descent equivalence (`Appendix/Algorithms.tex:30-31`, `eq:fsmd-1`
and `eq:fsmd-2`): when `dφ_i(z_{t+1/2}^i) = dφ_i(z_t^i) - η dℓ_i(z_t^i)` and `0 < η`, minimizing
`D_{φ_i}(z^i, z_{t+1/2}^i)` over `ZSet` is equivalent to minimizing
`⟪∇_z ℓ_t(z_t), z - z_t⟫ + (1 / η) D_{φ_i}(z^i, z_t^i)` (with second argument `z_t^i`). -/
theorem fsmd_isMinOn_iff {p : ℕ} (φ dφ dℓCoord : Fin p → ℝ → ℝ) {η : ℝ} (hη : 0 < η)
    {zt zHalf : EuclideanSpace ℝ (Fin p)} {i : Fin p}
    (hdual : dφ i (zHalf i) = dφ i (zt i) - η * dℓCoord i (zt i))
    (ZSet : Set (EuclideanSpace ℝ (Fin p))) (z : EuclideanSpace ℝ (Fin p)) :
    IsMinOn (fun w ↦ scalarBregman (φ i) (dφ i) (w i) (zHalf i)) ZSet z ↔
      IsMinOn (fun w ↦ ⟪sepCoordGrad dℓCoord i zt, w - zt⟫_ℝ +
        1 / η * scalarBregman (φ i) (dφ i) (w i) (zt i)) ZSet z := by
  have hrel : ∀ w : EuclideanSpace ℝ (Fin p),
      scalarBregman (φ i) (dφ i) (w i) (zHalf i) =
        η * (⟪sepCoordGrad dℓCoord i zt, w - zt⟫_ℝ +
          1 / η * scalarBregman (φ i) (dφ i) (w i) (zt i)) +
          scalarBregman (φ i) (dφ i) (zt i) (zHalf i) := fun w ↦ by
    rw [inner_sepCoordGrad_sub, scalarBregman_def, scalarBregman_def, scalarBregman_def, hdual]
    field_simp [hη.ne']; ring
  constructor <;> intro hmin w hw
  · have hle : scalarBregman (φ i) (dφ i) (z i) (zHalf i) ≤
        scalarBregman (φ i) (dφ i) (w i) (zHalf i) := hmin hw
    rw [hrel z, hrel w] at hle; exact le_of_mul_le_mul_left (by linarith) hη
  · have hle : ⟪sepCoordGrad dℓCoord i zt, z - zt⟫_ℝ +
          1 / η * scalarBregman (φ i) (dφ i) (z i) (zt i) ≤
        ⟪sepCoordGrad dℓCoord i zt, w - zt⟫_ℝ +
          1 / η * scalarBregman (φ i) (dφ i) (w i) (zt i) := hmin hw
    change scalarBregman (φ i) (dφ i) (z i) (zHalf i) ≤ scalarBregman (φ i) (dφ i) (w i) (zHalf i)
    rw [hrel z, hrel w]; linarith [mul_le_mul_of_nonneg_left hle hη.le]

private lemma isMinOn_fin1_quad_iff {q : EuclideanSpace ℝ (Fin 1) → ℝ} (c d : ℝ)
    (hq : ∀ w : EuclideanSpace ℝ (Fin 1), q w = 1 / 2 * (w 0 - c) ^ 2 + d)
    (z : EuclideanSpace ℝ (Fin 1)) : IsMinOn q univ z ↔ z = EuclideanSpace.single 0 c := by
  have hs : (EuclideanSpace.single (0 : Fin 1) c) 0 = c := by simp
  constructor
  · intro hmin
    have hle : q z ≤ q (EuclideanSpace.single 0 c) := hmin (mem_univ _)
    rw [hq z, hq (EuclideanSpace.single 0 c), hs] at hle
    have hz0 : z 0 = c := by nlinarith [sq_nonneg (z 0 - c)]
    ext j; fin_cases j; simpa using hz0
  · rintro rfl w _; change q (EuclideanSpace.single 0 c) ≤ q w
    rw [hq (EuclideanSpace.single 0 c), hq w, hs]; nlinarith [sq_nonneg (w 0 - c)]

/-- Genuine-carrier counterexample to the printed second argument `z^j_{t+1/2}` in `eq:fsmd-2`
(`Appendix/Algorithms.tex:31`): on `EuclideanSpace ℝ (Fin 1)` with `φ(u) = (1 / 2) u ^ 2`, `zt = 0`,
`dℓ = -1`, `η = 1`, and `ZSet = univ`, `eq:fsmd-1` has unique minimizer `1` whereas the printed
`eq:fsmd-2` (using `zHalf` in `D_φ`) has unique minimizer `2 ≠ 1`. -/
theorem fsmd_printed_second_arg_counterexample :
    let φ : Fin 1 → ℝ → ℝ := fun _ u ↦ 1 / 2 * u ^ 2
    let dφ : Fin 1 → ℝ → ℝ := fun _ u ↦ u
    let dℓCoord : Fin 1 → ℝ → ℝ := fun _ _ ↦ -1
    let zt : EuclideanSpace ℝ (Fin 1) := 0
    let zHalf : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let η : ℝ := 1
    StrictConvexOn ℝ univ (φ 0) ∧ (∀ u : ℝ, HasDerivAt (φ 0) (dφ 0 u) u) ∧ 0 < η ∧
    dφ 0 (zHalf 0) = dφ 0 (zt 0) - η * dℓCoord 0 (zt 0) ∧
    {z : EuclideanSpace ℝ (Fin 1) |
      IsMinOn (fun w ↦ scalarBregman (φ 0) (dφ 0) (w 0) (zHalf 0)) univ z} =
      {EuclideanSpace.single 0 1} ∧
    {z : EuclideanSpace ℝ (Fin 1) |
      IsMinOn (fun w ↦ ⟪sepCoordGrad dℓCoord 0 zt, w - zt⟫_ℝ +
        1 / η * scalarBregman (φ 0) (dφ 0) (w 0) (zHalf 0)) univ z} =
      {EuclideanSpace.single 0 2} ∧
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≠ EuclideanSpace.single 0 2 := by
  refine ⟨?_, fun u ↦ by simpa using ((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)), one_pos,
    by simp, ?_, ?_, ?_⟩
  · have hsc := strongConvexOn_half_mul_norm_sq (E := ℝ) 1
    have hfn : (fun x : ℝ ↦ (1 : ℝ) / 2 * ‖x‖ ^ 2) = fun u : ℝ ↦ 1 / 2 * u ^ 2 := by
      ext u; simp [Real.norm_eq_abs, sq_abs]
    rw [hfn] at hsc; exact hsc.strictConvexOn one_pos
  · ext z; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact isMinOn_fin1_quad_iff 1 0 (fun w ↦ by rw [scalarBregman_def]; simp; ring) z
  · ext z; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact isMinOn_fin1_quad_iff 2 (-3 / 2)
      (fun w ↦ by rw [inner_sepCoordGrad_sub, scalarBregman_def]; simp; ring) z
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    norm_num at h0

/-! ### Appendix B.2: Negative-entropy mirror map and simplex KL projection -/

/-- Negative-entropy mirror map `φ(x) = ∑_{k=1}^K x^k log(x^k)` (`Appendix/Algorithms.tex:35`). -/
def negEntropyMap {K : ℕ} (x : Fin K → ℝ) : ℝ := ∑ k : Fin K, x k * Real.log (x k)

lemma negEntropyMap_def {K : ℕ} (x : Fin K → ℝ) :
    negEntropyMap x = ∑ k : Fin K, x k * Real.log (x k) := by rfl

/-- Bregman divergence induced by `negEntropyMap` with coordinate derivative `1 + log(y^k)`
(`Appendix/Algorithms.tex:37, 41`). -/
def negEntropyBregman {K : ℕ} (x y : Fin K → ℝ) : ℝ :=
  negEntropyMap x - negEntropyMap y - ∑ k : Fin K, (1 + Real.log (y k)) * (x k - y k)

lemma negEntropyBregman_def {K : ℕ} (x y : Fin K → ℝ) :
    negEntropyBregman x y =
      negEntropyMap x - negEntropyMap y - ∑ k : Fin K, (1 + Real.log (y k)) * (x k - y k) := by rfl

/-- Coordinate derivative `1 + log u` of `u ↦ u * log u` for `0 < u`
(`Appendix/Algorithms.tex:41`). -/
theorem hasDerivAt_mul_log {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun s : ℝ ↦ s * Real.log s) (1 + Real.log u) u := by
  have hd := (hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')
  have hval : 1 * Real.log u + id u * u⁻¹ = 1 + Real.log u := by
    dsimp; field_simp [hu.ne']; ring
  rwa [hval] at hd

/-- Repaired negative-entropy Bregman identity (`Appendix/Algorithms.tex:37`): for `0 < y^k`,
`negEntropyBregman x y` equals `∑_k klDivergenceScalar (x k) (y k)` and expands with `- ∑ x + ∑ y`.
-/
theorem negEntropyBregman_eq_sum_klDivergenceScalar {K : ℕ} {x y : Fin K → ℝ}
    (hy : ∀ k : Fin K, 0 < y k) :
    negEntropyBregman x y = ∑ k : Fin K, Optimization.klDivergenceScalar (x k) (y k) ∧
    ∑ k : Fin K, Optimization.klDivergenceScalar (x k) (y k) =
      (∑ k : Fin K, x k * Real.log (x k / y k)) - (∑ k : Fin K, x k) + ∑ k : Fin K, y k := by
  have hcoord : ∀ k : Fin K,
      x k * Real.log (x k) - y k * Real.log (y k) - (1 + Real.log (y k)) * (x k - y k) =
        Optimization.klDivergenceScalar (x k) (y k) := fun k ↦ by
    rw [Optimization.klDivergenceScalar_def]
    by_cases hxk : x k = 0
    · simp [hxk]; ring
    · rw [Real.log_div hxk (hy k).ne']; ring
  refine ⟨?_, ?_⟩
  · rw [negEntropyBregman_def, negEntropyMap_def, negEntropyMap_def, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hcoord k
  · simp_rw [Optimization.klDivergenceScalar_def]
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring

/-- Nonnegativity of `negEntropyBregman x y` for `0 ≤ x^k` and `0 < y^k`. -/
theorem negEntropyBregman_nonneg {K : ℕ} {x y : Fin K → ℝ}
    (hx : ∀ k : Fin K, 0 ≤ x k) (hy : ∀ k : Fin K, 0 < y k) : 0 ≤ negEntropyBregman x y := by
  rw [(negEntropyBregman_eq_sum_klDivergenceScalar hy).1]
  exact Finset.sum_nonneg fun k _ ↦ Optimization.klDivergenceScalar_nonneg (hx k) (hy k)

/-- Counterexample off the simplex (`K = 1`, `x_0 = 1`, `y_0 = exp 1`) to the printed `+ ∑ x - ∑ y`
sign in `Appendix/Algorithms.tex:37`: the printed expression equals `-exp 1 < 0`, whereas the true
negative-entropy Bregman divergence equals `exp 1 - 2 > 0`. -/
theorem negEntropy_bregman_printed_sign_counterexample :
    let x : Fin 1 → ℝ := fun _ ↦ 1
    let y : Fin 1 → ℝ := fun _ ↦ Real.exp 1
    (∀ k : Fin 1, 0 < x k) ∧ (∀ k : Fin 1, 0 < y k) ∧
    negEntropyBregman x y = Real.exp 1 - 2 ∧ 0 < negEntropyBregman x y ∧
    (∑ k : Fin 1, x k * Real.log (x k / y k)) + (∑ k : Fin 1, x k) - ∑ k : Fin 1, y k =
      -Real.exp 1 ∧
    (∑ k : Fin 1, x k * Real.log (x k / y k)) + (∑ k : Fin 1, x k) - ∑ k : Fin 1, y k < 0 := by
  have he2 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hbreg : negEntropyBregman (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ Real.exp 1) =
      Real.exp 1 - 2 := by
    rw [negEntropyBregman_def, negEntropyMap_def, negEntropyMap_def]
    simp only [Fin.sum_univ_one, Real.log_one, mul_zero, Real.log_exp, mul_one, zero_sub]; ring
  have hprt : (∑ k : Fin 1, (1 : ℝ) * Real.log (1 / Real.exp 1)) + (∑ _k : Fin 1, (1 : ℝ)) -
      ∑ _k : Fin 1, Real.exp 1 = -Real.exp 1 := by simp
  exact ⟨fun _ ↦ one_pos, fun _ ↦ Real.exp_pos 1, hbreg, by linarith, hprt,
    by linarith [Real.exp_pos 1]⟩

/-- On the probability simplex `range (fun s : StdSimplex ℝ (Fin K) ↦ ⇑s.weights)`
(`∑ x = ∑ y = 1`), both `negEntropyBregman` and the printed expression in
`Appendix/Algorithms.tex:37` equal the standard KL divergence `∑_k x^k log(x^k / y^k)`. -/
theorem negEntropyBregman_stdSimplex_eq {K : ℕ} {x y : Fin K → ℝ}
    (hx : x ∈ range fun s : StdSimplex ℝ (Fin K) ↦ ⇑s.weights)
    (hy : y ∈ range fun s : StdSimplex ℝ (Fin K) ↦ ⇑s.weights)
    (hy_pos : ∀ k : Fin K, 0 < y k) :
    negEntropyBregman x y = ∑ k : Fin K, x k * Real.log (x k / y k) ∧
    (∑ k : Fin K, x k * Real.log (x k / y k)) + (∑ k : Fin K, x k) - ∑ k : Fin K, y k =
      ∑ k : Fin K, x k * Real.log (x k / y k) := by
  have hxsum : ∑ k : Fin K, x k = 1 := (StdSimplex.mem_range_toFun_comp_weights_iff.mp hx).2
  have hysum : ∑ k : Fin K, y k = 1 := (StdSimplex.mem_range_toFun_comp_weights_iff.mp hy).2
  obtain ⟨h1, h2⟩ := negEntropyBregman_eq_sum_klDivergenceScalar (x := x) hy_pos
  refine ⟨?_, by linarith⟩
  rw [h1, h2, hxsum, hysum]; ring

/-- Exponentiated-weights mirror-step equivalence (`eq:exp-weights`, `Appendix/Algorithms.tex:43`):
for `0 < z_t^k`, `1 + log(z_{t+1/2}^k) = 1 + log(z_t^k) - η grad_k` with `0 < z_{t+1/2}^k` holds
if and only if `z_{t+1/2}^k = z_t^k exp(-η grad_k)`. -/
theorem expWeights_update_iff {K : ℕ} {zt zHalf grad : Fin K → ℝ} {η : ℝ} {k : Fin K}
    (hzt : 0 < zt k) :
    (0 < zHalf k ∧ 1 + Real.log (zHalf k) = (1 + Real.log (zt k)) - η * grad k) ↔
      zHalf k = zt k * Real.exp (-η * grad k) := by
  constructor
  · rintro ⟨hzHalf, hlog⟩
    have hlog_eq : Real.log (zHalf k) = Real.log (zt k) + (-η * grad k) := by linarith
    calc
      zHalf k = Real.exp (Real.log (zHalf k)) := (Real.exp_log hzHalf).symm
      _ = Real.exp (Real.log (zt k) + (-η * grad k)) := by rw [hlog_eq]
      _ = zt k * Real.exp (-η * grad k) := by rw [Real.exp_add, Real.exp_log hzt]
  · intro heq
    refine ⟨heq ▸ mul_pos hzt (Real.exp_pos _), ?_⟩
    rw [heq, Real.log_mul hzt.ne' (Real.exp_ne_zero _), Real.log_exp]; ring

/-- Multiclass log-likelihood `ℓ(z) = ∑_{i=1}^n ∑_{k=1}^K y_k^i log(z_k^i)`
(`Appendix/Algorithms.tex:48`). -/
def multiclassLogLikelihood {n K : ℕ} (y z : Fin n → Fin K → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ k : Fin K, y i k * Real.log (z i k)

lemma multiclassLogLikelihood_def {n K : ℕ} (y z : Fin n → Fin K → ℝ) :
    multiclassLogLikelihood y z = ∑ i : Fin n, ∑ k : Fin K, y i k * Real.log (z i k) := by rfl

/-- Simplex KL projection equivalence (`Appendix/Algorithms.tex:50-53`): when `f_i θ` maps into the
probability simplex and `0 < zHalf k` for all `k`, minimizing `negEntropyBregman (f_i θ) zHalf`
over `θ` is equivalent to minimizing `∑_k f_i(θ)_k log(f_i(θ)_k / z_{t+1/2, k})`. -/
theorem negEntropy_simplex_proj_isMinOn_iff {Θ : Type*} {K : ℕ} (f_i : Θ → Fin K → ℝ)
    (hf : ∀ θ : Θ, f_i θ ∈ range fun s : StdSimplex ℝ (Fin K) ↦ ⇑s.weights)
    {zHalf : Fin K → ℝ} (hzHalf : ∀ k : Fin K, 0 < zHalf k) :
    (∀ θ : Θ, ∑ k : Fin K, Optimization.klDivergenceScalar (f_i θ k) (zHalf k) =
      (∑ k : Fin K, f_i θ k * Real.log (f_i θ k / zHalf k)) - 1 + ∑ k : Fin K, zHalf k) ∧
    ∀ θ : Θ, IsMinOn (fun θ' ↦ negEntropyBregman (f_i θ') zHalf) univ θ ↔
      IsMinOn (fun θ' ↦ ∑ k : Fin K, f_i θ' k * Real.log (f_i θ' k / zHalf k)) univ θ := by
  have hkl : ∀ θ : Θ, ∑ k : Fin K, Optimization.klDivergenceScalar (f_i θ k) (zHalf k) =
      (∑ k : Fin K, f_i θ k * Real.log (f_i θ k / zHalf k)) - 1 + ∑ k : Fin K, zHalf k := by
    intro θ
    have hsum : ∑ k : Fin K, f_i θ k = 1 :=
      (StdSimplex.mem_range_toFun_comp_weights_iff.mp (hf θ)).2
    rw [(negEntropyBregman_eq_sum_klDivergenceScalar (x := f_i θ) hzHalf).2, hsum]
  have hbreg : ∀ θ : Θ, negEntropyBregman (f_i θ) zHalf =
      (∑ k : Fin K, f_i θ k * Real.log (f_i θ k / zHalf k)) - 1 + ∑ k : Fin K, zHalf k :=
    fun θ ↦ ((negEntropyBregman_eq_sum_klDivergenceScalar (x := f_i θ) hzHalf).1).trans (hkl θ)
  refine ⟨hkl, fun θ ↦ ?_⟩
  constructor <;> intro hmin θ' hθ'
  · have hle : negEntropyBregman (f_i θ) zHalf ≤ negEntropyBregman (f_i θ') zHalf := hmin hθ'
    change ∑ k : Fin K, f_i θ k * Real.log (f_i θ k / zHalf k) ≤
      ∑ k : Fin K, f_i θ' k * Real.log (f_i θ' k / zHalf k)
    rw [hbreg θ, hbreg θ'] at hle; linarith
  · have hle : ∑ k : Fin K, f_i θ k * Real.log (f_i θ k / zHalf k) ≤
        ∑ k : Fin K, f_i θ' k * Real.log (f_i θ' k / zHalf k) := hmin hθ'
    change negEntropyBregman (f_i θ) zHalf ≤ negEntropyBregman (f_i θ') zHalf
    rw [hbreg θ, hbreg θ']; linarith

end Papers.arxiv_2302_02607
