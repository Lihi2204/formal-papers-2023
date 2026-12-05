module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Scagliotti, Piero Colli
   Franzone, "A subgradient method with constant step-size for $\ell_1$-composite optimization",
   arXiv:2302.12105, https://arxiv.org/abs/2302.12105v2, DOI:
   https://doi.org/10.1007/s40574-023-00389-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12105.ExamplesQuad
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Convex.Intrinsic

import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.Smoothness
import PaperLib.Statistics.GeneralizedLinear.BinaryChoice
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Logistic, LogSumExp, and Two-Dimensional Benchmark $\ell_1$-Composite Objectives

This module formalizes the remaining two $\ell_1$-regularized composite optimization problem
families and the two-dimensional boundary-subdifferential benchmark problem of Section 4:

1. **Logistic and LogSumExp smooth terms (`logisticSmooth`, `logSumExpSmooth`)**: $C^1$ regularity,
   closed-form gradients, global convexity, explicit Lipschitz gradient bounds, and failure of
   global $\mu$-strong convexity (`0 < μ`) in positive dimension (`[NeZero n]`).
2. **Two-dimensional benchmark (`benchmark2dSmooth`, `benchmark2dObj`)**: joint verification at
   `c = 17 / 20`, `γ = 1` of $C^1$ smoothness, `(1 / 4)`-strong convexity, and `3`-Lipschitz
   gradient; exact subdifferential `{0} × [0, 2]` and second-coordinate subdifferential `[0, 2]` at
   `benchmark2dMin = (1, 0)`; unique global optimality; proof that `0 ∈ ∂f(x^*)` while
   `0 ∉ intrinsicInterior ℝ (∂f(x^*))`; and `(12 / 13) ^ k` linear convergence at step size `1 / 3`
   for both `subgradIter` and `accPosIter`.

## Main declarations

- **Logistic & LogSumExp**: `Papers.arxiv_2302_12105.logisticSmooth`, `logisticSmooth_def`,
  `logisticSmooth_apply`, `contDiff_logisticSmooth`, `gradient_logisticSmooth`,
  `convexOn_logisticSmooth`, `lipschitzWith_gradient_logisticSmooth`,
  `not_strongConvexOn_logisticSmooth`, `Papers.arxiv_2302_12105.logSumExpSmooth`,
  `logSumExpSmooth_def`, `logSumExpSmooth_apply`, `contDiff_logSumExpSmooth`,
  `gradient_logSumExpSmooth`, `convexOn_logSumExpSmooth`, `lipschitzWith_gradient_logSumExpSmooth`,
  `not_strongConvexOn_logSumExpSmooth`.
- **Two-dimensional benchmark**: `Papers.arxiv_2302_12105.benchmark2dSmooth`,
  `benchmark2dSmooth_def`, `benchmark2dSmooth_apply`, `benchmark2dObj`, `benchmark2dObj_def`,
  `benchmark2dObj_apply`, `benchmark2dMin`, `benchmark2dMin_def`, `benchmark2dMin_apply_zero`,
  `benchmark2dMin_apply_one`, `benchmark2dInit`, `benchmark2dInit_def`,
  `benchmark2dInit_apply_zero`, `benchmark2dInit_apply_one`, `benchmark2dSmooth_contDiff`,
  `gradient_benchmark2dSmooth`, `benchmark2dSmooth_strongConvexOn`,
  `benchmark2dSmooth_lipschitzWith_gradient`, `hilbertSubdiff_benchmark2dObj_min`,
  `coordSubdiff_benchmark2dObj_min_one`, `benchmark2dObj_isMinOn`, `benchmark2dObj_eq_min_iff`,
  `isMinOn_benchmark2dObj_iff`, `zero_mem_and_not_mem_intrinsicInterior_benchmark2dObj`,
  `benchmark2dObj_subgradIter_lin_conv`, `benchmark2dObj_accPosIter_lin_conv`.

## Source correspondence

Anchored to `sub_arxiv_2.tex` (`arXiv:2302.12105v2`, Section 4
, lines 925–990):

- Sparse logistic regression (lines 925–935): `Papers.arxiv_2302_12105.logisticSmooth`,
  `contDiff_logisticSmooth`, `gradient_logisticSmooth`, `convexOn_logisticSmooth`,
  `lipschitzWith_gradient_logisticSmooth`, `not_strongConvexOn_logisticSmooth`.
- LogSumExp $\ell_1$-composite objective (lines 936–944):
  `Papers.arxiv_2302_12105.logSumExpSmooth`, `contDiff_logSumExpSmooth`,
  `gradient_logSumExpSmooth`, `convexOn_logSumExpSmooth`, `lipschitzWith_gradient_logSumExpSmooth`,
  `not_strongConvexOn_logSumExpSmooth`.
- Two-dimensional benchmark  (lines 965–980):
  `Papers.arxiv_2302_12105.benchmark2dSmooth`, `benchmark2dObj`, `benchmark2dMin`,
  `benchmark2dInit`, `benchmark2dSmooth_contDiff`, `benchmark2dSmooth_strongConvexOn`,
  `benchmark2dSmooth_lipschitzWith_gradient`, `hilbertSubdiff_benchmark2dObj_min`,
  `coordSubdiff_benchmark2dObj_min_one`, `benchmark2dObj_isMinOn`, `benchmark2dObj_eq_min_iff`,
  `isMinOn_benchmark2dObj_iff`, `zero_mem_and_not_mem_intrinsicInterior_benchmark2dObj`,
  `benchmark2dObj_subgradIter_lin_conv`, `benchmark2dObj_accPosIter_lin_conv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_12105

open Filter Set PaperLib.Optimization.FirstOrder PaperLib.ProbabilityTheory
open scoped InnerProductSpace Matrix Topology

/-! ### Shared bounded-gradient non-strong-convexity helper -/

private lemma not_strongConvexOn_of_norm_grad_bounded {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {C μ : ℝ} (hμ : 0 < μ) (hC : 0 ≤ C) (hg : ∀ x, HasGradientAt f (g x) x)
    (hbdd : ∀ x, ‖g x‖ ≤ C) : ¬ StrongConvexOn Set.univ μ f := by
  intro hsc
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let t : ℝ := (2 * C + 1) / μ
  have ht : 0 < t := div_pos (by linarith) hμ
  have hmono := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun x _ ↦ hg x)).mp hsc 0 (Set.mem_univ 0) (t • e₀) (Set.mem_univ _)
  have hnorm : ‖t • e₀‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht.le, he₀, mul_one]
  rw [sub_zero, hnorm] at hmono
  have hcs : ⟪g (t • e₀) - g 0, t • e₀⟫_ℝ ≤ 2 * C * t :=
    (real_inner_le_norm _ _).trans (by
      rw [hnorm]
      nlinarith [norm_sub_le (g (t • e₀)) (g 0), hbdd (t • e₀), hbdd 0])
  have hmul : μ * t ≤ 2 * C := le_of_mul_le_mul_right (by nlinarith) ht
  linarith [mul_div_cancel₀ (2 * C + 1) hμ.ne']

/-! ### 3. Logistic regression and LogSumExp smooth regular terms -/

section LogisticAndLogSumExp

variable {m k n : ℕ}

/-- Smooth empirical logistic loss
$g(x) = \sum_{i=1}^m \bigl[(1 - b_i)\langle M_i, x\rangle +
\log(1 + \exp(-\langle M_i, x\rangle))\bigr]$ on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def logisticSmooth (M : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin m, ((1 - b i) * ⟪M i, x⟫_ℝ + Real.log (1 + Real.exp (-⟪M i, x⟫_ℝ)))

/-- Definitional unfolding of `Papers.arxiv_2302_12105.logisticSmooth`. -/
theorem logisticSmooth_def (M : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    logisticSmooth M b x =
      ∑ i : Fin m, ((1 - b i) * ⟪M i, x⟫_ℝ + Real.log (1 + Real.exp (-⟪M i, x⟫_ℝ))) := rfl

@[simp, grind =]
theorem logisticSmooth_apply (M : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    logisticSmooth M b x =
      ∑ i : Fin m, ((1 - b i) * ⟪M i, x⟫_ℝ + Real.log (1 + Real.exp (-⟪M i, x⟫_ℝ))) := rfl

private lemma logisticTerm_eq_bernoulliNLL (y η : ℝ) :
    (1 - y) * η + Real.log (1 + Real.exp (-η)) = bernoulliNLL y η := by
  rw [bernoulliNLL_eq_neg_mul_add_log_one_add_exp]
  have h1 : 1 + Real.exp (-η) = (1 + Real.exp η) / Real.exp η := by
    rw [Real.exp_neg]; field_simp; ring
  rw [h1, Real.log_div (by positivity) (Real.exp_ne_zero η), Real.log_exp]
  ring

private lemma logisticSmooth_eq_sum_bernoulliNLL (M : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    logisticSmooth M b x = ∑ i : Fin m, bernoulliNLL (b i) ⟪M i, x⟫_ℝ :=
  Finset.sum_congr rfl fun i _ ↦ logisticTerm_eq_bernoulliNLL (b i) ⟪M i, x⟫_ℝ

/-- `logisticSmooth M b` is continuously differentiable ($C^1$) on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_logisticSmooth (M : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    ContDiff ℝ 1 (logisticSmooth M b) := by
  rw [funext (logisticSmooth_def M b)]
  refine ContDiff.sum fun i _ ↦ ?_
  have hinner : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪M i, x⟫_ℝ) :=
    contDiff_const.inner ℝ contDiff_id
  exact (contDiff_const.mul hinner).add
    ((contDiff_const.add (Real.contDiff_exp.comp hinner.neg)).log fun x ↦
      ne_of_gt (add_pos zero_lt_one (Real.exp_pos (-⟪M i, x⟫_ℝ))))

private lemma hasGradientAt_logisticSmooth (M : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (logisticSmooth M b)
      (∑ i : Fin m, (1 - b i - (1 + Real.exp ⟪M i, x⟫_ℝ)⁻¹) • M i) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have heq : logisticSmooth M b = ∑ i ∈ (Finset.univ : Finset (Fin m)),
      fun z : EuclideanSpace ℝ (Fin n) ↦ bernoulliNLL (b i) ⟪M i, z⟫_ℝ := by
    ext z; rw [logisticSmooth_eq_sum_bernoulliNLL, Finset.sum_apply]
  rw [heq]
  have hterm : ∀ i : Fin m, HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) ↦ bernoulliNLL (b i) ⟪M i, z⟫_ℝ)
      (innerSL ℝ ((1 - b i - (1 + Real.exp ⟪M i, x⟫_ℝ)⁻¹) • M i)) x := fun i ↦ by
    refine ((hasDerivAt_bernoulliNLL (b i) ⟪M i, x⟫_ℝ).comp_hasFDerivAt x
      (innerSL ℝ (M i)).hasFDerivAt).congr_fderiv ?_
    ext v
    have hsig : Real.sigmoid ⟪M i, x⟫_ℝ - b i = 1 - b i - (1 + Real.exp ⟪M i, x⟫_ℝ)⁻¹ := by
      have hneg := Real.sigmoid_neg ⟪M i, x⟫_ℝ
      rw [Real.sigmoid_def, neg_neg] at hneg; linarith
    change (Real.sigmoid ⟪M i, x⟫_ℝ - b i) * ⟪M i, v⟫_ℝ =
      ⟪(1 - b i - (1 + Real.exp ⟪M i, x⟫_ℝ)⁻¹) • M i, v⟫_ℝ
    rw [inner_smul_left, RCLike.conj_to_real, hsig]
  refine (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i).congr_fderiv ?_
  ext v; rw [sum_apply, innerSL_apply_apply, sum_inner]; simp only [innerSL_apply_apply]

/-- Closed-form gradient of `logisticSmooth M b` at `x`. -/
theorem gradient_logisticSmooth (M : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (logisticSmooth M b) x =
      ∑ i : Fin m, (1 - b i - (1 + Real.exp ⟪M i, x⟫_ℝ)⁻¹) • M i :=
  (hasGradientAt_logisticSmooth M b x).gradient

/-- `logisticSmooth M b` is globally convex on `Set.univ`. -/
theorem convexOn_logisticSmooth (M : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (logisticSmooth M b) := by
  rw [funext (logisticSmooth_eq_sum_bernoulliNLL M b)]
  exact convexOn_univ_sum_bernoulliNLL Finset.univ b M

/-- `gradient (logisticSmooth M b)` is globally Lipschitz with constant
`(1 / 4) * ∑ i : Fin m, ‖M i‖ ^ 2`. -/
theorem lipschitzWith_gradient_logisticSmooth (M : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) :
    LipschitzWith ((1 / 4 : ℝ) * ∑ i : Fin m, ‖M i‖ ^ 2).toNNReal
      (gradient (logisticSmooth M b)) := by
  have hL : 0 ≤ (1 / 4 : ℝ) * ∑ i : Fin m, ‖M i‖ ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ hL, dist_eq_norm, dist_eq_norm, gradient_logisticSmooth,
    gradient_logisticSmooth]
  have hconv : ∀ z : EuclideanSpace ℝ (Fin n),
      (∑ i : Fin m, (1 - b i - (1 + Real.exp ⟪M i, z⟫_ℝ)⁻¹) • M i) =
        (∑ i ∈ (Finset.univ : Finset (Fin m)),
          (Real.sigmoid ⟪M i, z⟫_ℝ - b i) • M i) + (0 : ℝ) • z := fun z ↦ by
    rw [zero_smul, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • M i) ?_
    have hneg := Real.sigmoid_neg ⟪M i, z⟫_ℝ
    rw [Real.sigmoid_def, neg_neg] at hneg; linarith
  rw [hconv x, hconv y]
  simpa using norm_grad_ridgeSumBernoulliNLL_sub_le Finset.univ b M 0 x y

/-- In positive dimension `[NeZero n]`, `logisticSmooth M b` is not globally $\mu$-strongly convex
for `0 < μ`. -/
theorem not_strongConvexOn_logisticSmooth [NeZero n] (M : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ¬ StrongConvexOn Set.univ μ (logisticSmooth M b) := by
  refine not_strongConvexOn_of_norm_grad_bounded hμ (C := ∑ i : Fin m, (|1 - b i| + 1) * ‖M i‖)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (norm_nonneg _))
    (hasGradientAt_logisticSmooth M b) fun x ↦ ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hinv_nn : 0 ≤ (1 + Real.exp ⟪M i, x⟫_ℝ)⁻¹ := by positivity
  have hinv_le : (1 + Real.exp ⟪M i, x⟫_ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Real.exp_pos ⟪M i, x⟫_ℝ])
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg hinv_nn]; linarith)

/-- Smooth scaled log-sum-exp objective
$g(x) = r \log\bigl(\sum_{i=1}^k \exp((\langle M_i, x\rangle - b_i)/r)\bigr)$ on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def logSumExpSmooth (M : Fin k → EuclideanSpace ℝ (Fin n)) (b : Fin k → ℝ)
    (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  r * Real.log (∑ i : Fin k, Real.exp ((⟪M i, x⟫_ℝ - b i) / r))

/-- Definitional unfolding of `Papers.arxiv_2302_12105.logSumExpSmooth`. -/
theorem logSumExpSmooth_def (M : Fin k → EuclideanSpace ℝ (Fin n)) (b : Fin k → ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    logSumExpSmooth M b r x = r * Real.log (∑ i : Fin k, Real.exp ((⟪M i, x⟫_ℝ - b i) / r)) := rfl

@[simp, grind =]
theorem logSumExpSmooth_apply (M : Fin k → EuclideanSpace ℝ (Fin n)) (b : Fin k → ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    logSumExpSmooth M b r x = r * Real.log (∑ i : Fin k, Real.exp ((⟪M i, x⟫_ℝ - b i) / r)) := rfl

/-- For `[NeZero k]`, `logSumExpSmooth M b r` is $C^1$ on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_logSumExpSmooth [NeZero k] (M : Fin k → EuclideanSpace ℝ (Fin n))
    (b : Fin k → ℝ) (r : ℝ) : ContDiff ℝ 1 (logSumExpSmooth M b r) := by
  rw [funext (logSumExpSmooth_def M b r)]
  refine contDiff_const.mul ((ContDiff.sum fun i _ ↦ Real.contDiff_exp.comp
    (((contDiff_const.inner ℝ contDiff_id).sub contDiff_const).div_const r)).log fun x ↦ ?_)
  exact (Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

private lemma hasGradientAt_logSumExpSmooth [NeZero k] (M : Fin k → EuclideanSpace ℝ (Fin n))
    (b : Fin k → ℝ) {r : ℝ} (hr : r ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (logSumExpSmooth M b r)
      (∑ i : Fin k, (Real.exp ((⟪M i, x⟫_ℝ - b i) / r) /
        ∑ j : Fin k, Real.exp ((⟪M j, x⟫_ℝ - b j) / r)) • M i) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  let u : Fin k → EuclideanSpace ℝ (Fin n) → ℝ := fun i z ↦ (⟪M i, z⟫_ℝ - b i) / r
  set S : ℝ := ∑ j : Fin k, Real.exp (u j x)
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hu : ∀ i : Fin k, HasFDerivAt (u i) ((1 / r) • innerSL ℝ (M i)) x := fun i ↦ by
    have hu_eq : u i = fun z ↦ (1 / r) * (⟪M i, z⟫_ℝ - b i) := by ext z; simp [u]; ring
    rw [hu_eq]
    exact (((innerSL ℝ (M i)).hasFDerivAt (x := x)).sub_const (b i)).const_mul (1 / r)
  have hsum_fn := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin k))) fun i _ ↦
    (Real.hasDerivAt_exp (u i x)).comp_hasFDerivAt x (hu i)
  have hfn_eq : (∑ i ∈ (Finset.univ : Finset (Fin k)), Real.exp ∘ u i) =
      fun z ↦ ∑ i : Fin k, Real.exp (u i z) := by ext z; simp
  rw [hfn_eq] at hsum_fn
  refine (((Real.hasDerivAt_log hS_pos.ne').comp_hasFDerivAt x hsum_fn).const_mul r).congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, innerSL_apply_apply, smul_eq_mul, sum_inner, inner_smul_left,
    RCLike.conj_to_real]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change r * (S⁻¹ * (Real.exp (u i x) * (1 / r * ⟪M i, v⟫_ℝ))) = Real.exp (u i x) / S * ⟪M i, v⟫_ℝ
  field_simp [hr, hS_pos.ne']

/-- For `r ≠ 0` and `[NeZero k]`, the gradient of `logSumExpSmooth M b r` at `x` is the
softmax-weighted combination of the rows `M i`. -/
theorem gradient_logSumExpSmooth [NeZero k] (M : Fin k → EuclideanSpace ℝ (Fin n))
    (b : Fin k → ℝ) {r : ℝ} (hr : r ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (logSumExpSmooth M b r) x =
      ∑ i : Fin k, (Real.exp ((⟪M i, x⟫_ℝ - b i) / r) /
        ∑ j : Fin k, Real.exp ((⟪M j, x⟫_ℝ - b j) / r)) • M i :=
  (hasGradientAt_logSumExpSmooth M b hr x).gradient

/-- For `0 < r` and `[NeZero k]`, `logSumExpSmooth M b r` is globally convex on `Set.univ`. -/
theorem convexOn_logSumExpSmooth [NeZero k] (M : Fin k → EuclideanSpace ℝ (Fin n))
    (b : Fin k → ℝ) {r : ℝ} (hr : 0 < r) :
    ConvexOn ℝ Set.univ (logSumExpSmooth M b r) := by
  have hlse : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦
      (Finset.univ : Finset (Fin k)).logSumExp (fun i ↦ (⟪M i, x⟫_ℝ - b i) / r)) := by
    refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
    have haff : (fun i : Fin k ↦ (⟪M i, a • x + c • y⟫_ℝ - b i) / r) =
        a • (fun i : Fin k ↦ (⟪M i, x⟫_ℝ - b i) / r) +
          c • (fun i : Fin k ↦ (⟪M i, y⟫_ℝ - b i) / r) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, inner_add_right, inner_smul_right]
      calc (a * ⟪M i, x⟫_ℝ + c * ⟪M i, y⟫_ℝ - b i) / r
          = (a * ⟪M i, x⟫_ℝ + c * ⟪M i, y⟫_ℝ - (a + c) * b i) / r := by rw [hac, one_mul]
        _ = a * ((⟪M i, x⟫_ℝ - b i) / r) + c * ((⟪M i, y⟫_ℝ - b i) / r) := by ring
    change (Finset.univ : Finset (Fin k)).logSumExp _ ≤ _
    rw [haff]
    exact (Finset.convexOn_univ_logSumExp (Finset.univ_nonempty (α := Fin k))).2
      (Set.mem_univ _) (Set.mem_univ _) ha hc hac
  have heq : logSumExpSmooth M b r = r • fun x : EuclideanSpace ℝ (Fin n) ↦
      (Finset.univ : Finset (Fin k)).logSumExp (fun i ↦ (⟪M i, x⟫_ℝ - b i) / r) := by
    ext x; simp [Finset.logSumExp_def]
  rw [heq]; exact hlse.smul hr.le

private lemma abs_weighted_cov_le {w p q : Fin k → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i : Fin k, w i = 1) :
    |∑ i : Fin k, w i * p i * q i - (∑ i : Fin k, w i * p i) * (∑ i : Fin k, w i * q i)| ≤
      Real.sqrt (∑ i : Fin k, (p i) ^ 2) * Real.sqrt (∑ i : Fin k, (q i) ^ 2) := by
  let mp : ℝ := ∑ i : Fin k, w i * p i
  let mq : ℝ := ∑ i : Fin k, w i * q i
  have hcov : ∑ i : Fin k, w i * p i * q i - mp * mq =
      ∑ i : Fin k, w i * (p i - mp) * (q i - mq) := by
    have hex : ∀ i : Fin k, w i * (p i - mp) * (q i - mq) =
        w i * p i * q i - mq * (w i * p i) - mp * (w i * q i) + mp * mq * w i := fun _ ↦ by ring
    simp_rw [hex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum]; ring
  have hvar : ∀ u : Fin k → ℝ, ∑ i : Fin k, w i * (u i - ∑ j : Fin k, w j * u j) ^ 2 ≤
      ∑ i : Fin k, (u i) ^ 2 := fun u ↦ by
    let mu : ℝ := ∑ j : Fin k, w j * u j
    have hid : ∑ i : Fin k, w i * (u i - mu) ^ 2 = (∑ i : Fin k, w i * (u i) ^ 2) - mu ^ 2 := by
      have hex : ∀ i : Fin k, w i * (u i - mu) ^ 2 =
          w i * (u i) ^ 2 - 2 * mu * (w i * u i) + mu ^ 2 * w i := fun _ ↦ by ring
      simp_rw [hex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum]; ring
    have hle2 : ∑ i : Fin k, w i * (u i) ^ 2 ≤ ∑ i : Fin k, (u i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        have hwi_le : w i ≤ 1 := hw_sum ▸
          Finset.single_le_sum (f := w) (fun j _ ↦ hw_nn j) (Finset.mem_univ i)
        nlinarith [sq_nonneg (u i)]
    linarith [sq_nonneg mu]
  have hcs_sq : (∑ i : Fin k, w i * (p i - mp) * (q i - mq)) ^ 2 ≤
      (∑ i : Fin k, (p i) ^ 2) * (∑ i : Fin k, (q i) ^ 2) := by
    have hrew : ∑ i : Fin k, w i * (p i - mp) * (q i - mq) =
        ∑ i : Fin k, (Real.sqrt (w i) * (p i - mp)) * (Real.sqrt (w i) * (q i - mq)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        calc w i * (p i - mp) * (q i - mq)
            = (Real.sqrt (w i) * Real.sqrt (w i)) * (p i - mp) * (q i - mq) := by
              rw [Real.mul_self_sqrt (hw_nn i)]
          _ = (Real.sqrt (w i) * (p i - mp)) * (Real.sqrt (w i) * (q i - mq)) := by ring
    rw [hrew]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans ?_
    have hsq_w : ∀ (u : Fin k → ℝ) (mu' : ℝ),
        ∑ i : Fin k, (Real.sqrt (w i) * (u i - mu')) ^ 2 =
          ∑ i : Fin k, w i * (u i - mu') ^ 2 := fun u mu' ↦
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_nn i)]
    rw [hsq_w p mp, hsq_w q mq]
    exact mul_le_mul (hvar p) (hvar q)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (sq_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  rw [hcov, ← Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  exact Real.abs_le_sqrt hcs_sq

/-- For `0 < r` and `[NeZero k]`, `gradient (logSumExpSmooth M b r)` is globally Lipschitz with
constant `(∑ i : Fin k, ‖M i‖ ^ 2) / r`. -/
theorem lipschitzWith_gradient_logSumExpSmooth [NeZero k]
    (M : Fin k → EuclideanSpace ℝ (Fin n)) (b : Fin k → ℝ) {r : ℝ} (hr : 0 < r) :
    LipschitzWith ((∑ i : Fin k, ‖M i‖ ^ 2) / r).toNNReal
      (gradient (logSumExpSmooth M b r)) := by
  set K : ℝ := ∑ i : Fin k, ‖M i‖ ^ 2
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (div_nonneg hK_nn hr.le), dist_eq_norm, dist_eq_norm]
  set d : EuclideanSpace ℝ (Fin n) := x - y
  set z : EuclideanSpace ℝ (Fin n) :=
    gradient (logSumExpSmooth M b r) x - gradient (logSumExpSmooth M b r) y
  by_cases hz : ‖z‖ = 0
  · rw [hz]; positivity
  · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
    let α : Fin k → ℝ := fun i ↦ (⟪M i, y⟫_ℝ - b i) / r
    let p : Fin k → ℝ := fun i ↦ ⟪M i, d⟫_ℝ
    let q : Fin k → ℝ := fun i ↦ ⟪M i, z⟫_ℝ
    let E : Fin k → ℝ → ℝ := fun i t ↦ Real.exp (α i + t * (p i / r))
    let S : ℝ → ℝ := fun t ↦ ∑ j : Fin k, E j t
    let φ : ℝ → ℝ := fun t ↦ ∑ i : Fin k, (E i t / S t) * q i
    have hS_pos : ∀ t : ℝ, 0 < S t := fun t ↦
      Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hE_deriv : ∀ (i : Fin k) (t : ℝ), HasDerivAt (E i) (E i t * (p i / r)) t := fun i t ↦
      (Real.hasDerivAt_exp _).comp t
        (by simpa using ((hasDerivAt_id t).mul_const (p i / r)).const_add (α i))
    have hS_deriv : ∀ t : ℝ, HasDerivAt S (∑ j : Fin k, E j t * (p j / r)) t := fun t ↦ by
      have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin k))) fun j _ ↦ hE_deriv j t
      have heq : (∑ j ∈ (Finset.univ : Finset (Fin k)), E j) = S := by ext s; simp [S]
      rwa [heq] at hs
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
        ((∑ i : Fin k, (E i t / S t) * p i * q i -
          (∑ i : Fin k, (E i t / S t) * p i) * (∑ i : Fin k, (E i t / S t) * q i)) / r) t := by
      intro t
      have hterm := HasDerivAt.sum (u := (Finset.univ : Finset (Fin k))) fun i _ ↦
        (((hE_deriv i t).div (hS_deriv t) (hS_pos t).ne').mul_const (q i))
      have heq : (∑ i ∈ (Finset.univ : Finset (Fin k)), fun y ↦ (E i / S) y * q i) = φ := by
        ext s; simp [φ]
      rw [heq] at hterm
      refine hterm.congr_deriv ?_
      have hS_ne : S t ≠ 0 := (hS_pos t).ne'
      simp_rw [div_eq_mul_inv]
      have h1 : ∀ i : Fin k,
          (E i t * (p i * r⁻¹) * S t - E i t * ∑ j : Fin k, E j t * (p j * r⁻¹)) *
            ((S t) ^ 2)⁻¹ * q i =
          (E i t * (S t)⁻¹) * p i * q i * r⁻¹ -
            (∑ j : Fin k, (E j t * (S t)⁻¹) * p j) * ((E i t * (S t)⁻¹) * q i) * r⁻¹ := fun i ↦ by
        have hsum_r : ∑ j : Fin k, E j t * (p j * r⁻¹) =
            S t * (∑ j : Fin k, (E j t * (S t)⁻¹) * p j) * r⁻¹ := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hS_ne]
        rw [hsum_r]; field_simp [hS_ne]
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    have hcs_vec : ∀ v : EuclideanSpace ℝ (Fin n),
        Real.sqrt (∑ i : Fin k, ⟪M i, v⟫_ℝ ^ 2) ≤ Real.sqrt K * ‖v‖ := fun v ↦ by
      rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hK_nn]
      refine Real.sqrt_le_sqrt ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (M i) v) 2
      rwa [sq_abs, mul_pow] at hle
    have hderiv_le : ∀ t : ℝ, ‖deriv φ t‖ ≤ K / r * ‖d‖ * ‖z‖ := fun t ↦ by
      rw [(hφ_deriv t).deriv, Real.norm_eq_abs, abs_div, abs_of_pos hr]
      have hw_nn : ∀ i : Fin k, 0 ≤ E i t / S t :=
        fun i ↦ div_nonneg (Real.exp_nonneg _) (hS_pos t).le
      have hw_sum : ∑ i : Fin k, E i t / S t = 1 := by
        rw [← Finset.sum_div, div_self (hS_pos t).ne']
      have hprod : Real.sqrt (∑ i : Fin k, (p i) ^ 2) * Real.sqrt (∑ i : Fin k, (q i) ^ 2) ≤
          K * ‖d‖ * ‖z‖ := by
        have hm := mul_le_mul (hcs_vec d) (hcs_vec z) (Real.sqrt_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg K) (norm_nonneg d))
        rwa [show (Real.sqrt K * ‖d‖) * (Real.sqrt K * ‖z‖) =
          (Real.sqrt K * Real.sqrt K) * ‖d‖ * ‖z‖ by ring, Real.mul_self_sqrt hK_nn] at hm
      exact (div_le_div_of_nonneg_right ((abs_weighted_cov_le hw_nn hw_sum).trans hprod)
        hr.le).trans_eq (by ring)
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (hφ_deriv t).differentiableAt) (fun t _ ↦ hderiv_le t) convex_univ
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    have hφ10 : φ 1 - φ 0 = ‖z‖ ^ 2 := by
      have hu1 : ∀ i : Fin k, α i + 1 * (p i / r) = (⟪M i, x⟫_ℝ - b i) / r := fun i ↦ by
        simp only [α, p, d, inner_sub_right]; ring
      have hu0 : ∀ i : Fin k, α i + 0 * (p i / r) = (⟪M i, y⟫_ℝ - b i) / r := fun i ↦ by ring
      have hφ1 : φ 1 = ⟪gradient (logSumExpSmooth M b r) x, z⟫_ℝ := by
        simp only [φ, E, S, hu1, q, gradient_logSumExpSmooth M b hr.ne' x, sum_inner,
          inner_smul_left, RCLike.conj_to_real]
      have hφ0 : φ 0 = ⟪gradient (logSumExpSmooth M b r) y, z⟫_ℝ := by
        simp only [φ, E, S, hu0, q, gradient_logSumExpSmooth M b hr.ne' y, sum_inner,
          inner_smul_left, RCLike.conj_to_real]
      rw [hφ1, hφ0, ← inner_sub_left, real_inner_self_eq_norm_sq]
    rw [hφ10, sub_zero, norm_one, mul_one, Real.norm_of_nonneg (sq_nonneg ‖z‖)] at hmvt
    exact le_of_mul_le_mul_right (by rwa [sq] at hmvt) hz_pos

/-- In any positive dimension `[NeZero n]`, `logSumExpSmooth M b r` (`r ≠ 0`, `[NeZero k]`) has
bounded gradient and hence is never globally $\mu$-strongly convex for `0 < μ`. -/
theorem not_strongConvexOn_logSumExpSmooth [NeZero k] [NeZero n]
    (M : Fin k → EuclideanSpace ℝ (Fin n)) (b : Fin k → ℝ) {r μ : ℝ} (hr : r ≠ 0) (hμ : 0 < μ) :
    ¬ StrongConvexOn Set.univ μ (logSumExpSmooth M b r) := by
  refine not_strongConvexOn_of_norm_grad_bounded hμ (C := ∑ i : Fin k, ‖M i‖)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (hasGradientAt_logSumExpSmooth M b hr) fun x ↦ ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have hS_pos : 0 < ∑ j : Fin k, Real.exp ((⟪M j, x⟫_ℝ - b j) / r) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hw_nn : 0 ≤ Real.exp ((⟪M i, x⟫_ℝ - b i) / r) /
      ∑ j : Fin k, Real.exp ((⟪M j, x⟫_ℝ - b j) / r) :=
    div_nonneg (Real.exp_nonneg _) hS_pos.le
  have hw_le : Real.exp ((⟪M i, x⟫_ℝ - b i) / r) /
      ∑ j : Fin k, Real.exp ((⟪M j, x⟫_ℝ - b j) / r) ≤ 1 :=
    div_le_one_of_le₀
      (Finset.single_le_sum (f := fun j : Fin k ↦ Real.exp ((⟪M j, x⟫_ℝ - b j) / r))
        (fun j _ ↦ Real.exp_nonneg _) (Finset.mem_univ i)) hS_pos.le
  rw [abs_of_nonneg hw_nn]
  exact mul_le_of_le_one_left (norm_nonneg _) hw_le

end LogisticAndLogSumExp

/-! ### 4. Two-dimensional boundary-subdifferential benchmark example -/

section Benchmark2D

/-- Smooth quadratic part
$g_c(x_0, x_1) = \frac{1}{2}(x_0^2 + 2 c x_0 x_1 + \frac{3}{2} x_1^2) - 2 x_0 + (1 - c) x_1$
of the two-dimensional benchmark problem on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def benchmark2dSmooth (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 2 * ((x 0) ^ 2 + 2 * c * x 0 * x 1 + (3 / 2 : ℝ) * (x 1) ^ 2) - 2 * x 0 + (1 - c) * x 1

/-- Definitional unfolding of `Papers.arxiv_2302_12105.benchmark2dSmooth`. -/
theorem benchmark2dSmooth_def (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    benchmark2dSmooth c x =
      1 / 2 * ((x 0) ^ 2 + 2 * c * x 0 * x 1 + (3 / 2 : ℝ) * (x 1) ^ 2) -
        2 * x 0 + (1 - c) * x 1 := rfl

@[simp, grind =]
theorem benchmark2dSmooth_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    benchmark2dSmooth c x =
      1 / 2 * ((x 0) ^ 2 + 2 * c * x 0 * x 1 + (3 / 2 : ℝ) * (x 1) ^ 2) -
        2 * x 0 + (1 - c) * x 1 := rfl

/-- Full $\ell_1$-composite two-dimensional benchmark objective
`benchmark2dObj c γ = l1Composite (benchmark2dSmooth c) γ`. -/
@[expose] noncomputable def benchmark2dObj (c γ : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  l1Composite (benchmark2dSmooth c) γ

/-- Definitional unfolding of `Papers.arxiv_2302_12105.benchmark2dObj`. -/
theorem benchmark2dObj_def (c γ : ℝ) : benchmark2dObj c γ = l1Composite (benchmark2dSmooth c) γ :=
  rfl

@[simp, grind =]
theorem benchmark2dObj_apply (c γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    benchmark2dObj c γ x = benchmark2dSmooth c x + γ * (|x 0| + |x 1|) := by
  rw [benchmark2dObj_def, l1Composite_apply, Fin.sum_univ_two]

/-- Unique global minimizer `x^* = (1, 0)` of `benchmark2dObj (17 / 20) 1`. -/
@[expose] noncomputable def benchmark2dMin : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℝ), 0]

/-- Definitional unfolding of `Papers.arxiv_2302_12105.benchmark2dMin`. -/
theorem benchmark2dMin_def : benchmark2dMin = WithLp.toLp 2 ![(1 : ℝ), 0] := rfl

@[simp, grind =] theorem benchmark2dMin_apply_zero : benchmark2dMin 0 = 1 := rfl
@[simp, grind =] theorem benchmark2dMin_apply_one : benchmark2dMin 1 = 0 := rfl

/-- Initial guess `x⁰ = (19 / 20, 1 / 2) = (0.95, 0.5)` for the two-dimensional benchmark. -/
@[expose] noncomputable def benchmark2dInit : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(19 / 20 : ℝ), 1 / 2]

/-- Definitional unfolding of `Papers.arxiv_2302_12105.benchmark2dInit`. -/
theorem benchmark2dInit_def : benchmark2dInit = WithLp.toLp 2 ![(19 / 20 : ℝ), 1 / 2] := rfl

@[simp, grind =] theorem benchmark2dInit_apply_zero : benchmark2dInit 0 = 19 / 20 := rfl
@[simp, grind =] theorem benchmark2dInit_apply_one : benchmark2dInit 1 = 1 / 2 := rfl

private noncomputable def benchmark2dMatrix (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else c) else (if j = 0 then c else 3 / 2)

private noncomputable def benchmark2dVec (c : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(-2 : ℝ), 1 - c]

private lemma isSymm_benchmark2dMatrix (c : ℝ) : (benchmark2dMatrix c).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [benchmark2dMatrix]

private lemma benchmark2dMatrix_toEuclideanLin_apply_zero (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (benchmark2dMatrix c).toEuclideanLin v 0 = v 0 + c * v 1 := by
  simp [benchmark2dMatrix, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

private lemma benchmark2dMatrix_toEuclideanLin_apply_one (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (benchmark2dMatrix c).toEuclideanLin v 1 = c * v 0 + (3 / 2 : ℝ) * v 1 := by
  simp [benchmark2dMatrix, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

private lemma inner_benchmark2dMatrix (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, (benchmark2dMatrix c).toEuclideanLin v⟫_ℝ =
      (v 0) ^ 2 + 2 * c * v 0 * v 1 + (3 / 2 : ℝ) * (v 1) ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, benchmark2dMatrix_toEuclideanLin_apply_zero,
    benchmark2dMatrix_toEuclideanLin_apply_one]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma benchmark2dSmooth_eq_quadSmooth (c : ℝ) :
    benchmark2dSmooth c = quadSmooth (benchmark2dMatrix c) (benchmark2dVec c) := by
  ext x
  rw [benchmark2dSmooth_def, quadSmooth_def, inner_benchmark2dMatrix, PiLp.inner_apply,
    Fin.sum_univ_two]
  simp only [benchmark2dVec, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]; ring

/-- `benchmark2dSmooth (17 / 20)` is $C^1$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem benchmark2dSmooth_contDiff : ContDiff ℝ 1 (benchmark2dSmooth (17 / 20)) := by
  rw [benchmark2dSmooth_eq_quadSmooth]; exact contDiff_quadSmooth _ _

/-- Closed-form gradient of `benchmark2dSmooth c` at `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem gradient_benchmark2dSmooth (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (benchmark2dSmooth c) x =
      WithLp.toLp 2 ![x 0 + c * x 1 - 2, c * x 0 + (3 / 2 : ℝ) * x 1 + (1 - c)] := by
  rw [benchmark2dSmooth_eq_quadSmooth,
    gradient_quadSmooth (isSymm_benchmark2dMatrix c) (benchmark2dVec c) x]
  ext i; fin_cases i
  · change (benchmark2dMatrix c).toEuclideanLin x 0 + benchmark2dVec c 0 = x 0 + c * x 1 - 2
    rw [benchmark2dMatrix_toEuclideanLin_apply_zero]
    simp only [benchmark2dVec, PiLp.toLp_apply, Matrix.cons_val_zero]; ring
  · change (benchmark2dMatrix c).toEuclideanLin x 1 + benchmark2dVec c 1 =
      c * x 0 + (3 / 2 : ℝ) * x 1 + (1 - c)
    rw [benchmark2dMatrix_toEuclideanLin_apply_one]
    simp only [benchmark2dVec, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- At `c = 17 / 20`, `benchmark2dSmooth (17 / 20)` is `(1 / 4)`-strongly convex on `Set.univ`. -/
theorem benchmark2dSmooth_strongConvexOn :
    StrongConvexOn Set.univ (1 / 4) (benchmark2dSmooth (17 / 20)) := by
  rw [benchmark2dSmooth_eq_quadSmooth]
  refine strongConvexOn_quadSmooth (isSymm_benchmark2dMatrix _) _ fun v ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, inner_benchmark2dMatrix]
  nlinarith [sq_nonneg (15 * v 0 + 17 * v 1), sq_nonneg (v 1)]

/-- At `c = 17 / 20`, `gradient (benchmark2dSmooth (17 / 20))` is `3`-Lipschitz. -/
theorem benchmark2dSmooth_lipschitzWith_gradient :
    LipschitzWith (3 : ℝ).toNNReal (gradient (benchmark2dSmooth (17 / 20))) := by
  rw [benchmark2dSmooth_eq_quadSmooth]
  refine lipschitzWith_gradient_quadSmooth (isSymm_benchmark2dMatrix _) _ (by norm_num) fun v ↦ ?_
  have hsq : ‖(benchmark2dMatrix (17 / 20)).toEuclideanLin v‖ ^ 2 ≤ (3 * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two, benchmark2dMatrix_toEuclideanLin_apply_zero,
      benchmark2dMatrix_toEuclideanLin_apply_one]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
  rw [sq, sq] at hsq
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) hsq

/-- Exact Hilbert subdifferential of `benchmark2dObj (17 / 20) 1` at `benchmark2dMin = (1, 0)`:
`Optimization.hilbertSubdiff (benchmark2dObj (17 / 20) 1) benchmark2dMin = {0} × [0, 2]`. -/
theorem hilbertSubdiff_benchmark2dObj_min :
    Optimization.hilbertSubdiff (benchmark2dObj (17 / 20) 1) benchmark2dMin =
      {y : EuclideanSpace ℝ (Fin 2) | y 0 = 0 ∧ y 1 ∈ Set.Icc (0 : ℝ) 2} := by
  have hg_conv : ConvexOn ℝ Set.univ (benchmark2dSmooth (17 / 20)) :=
    strongConvexOn_zero.mp (benchmark2dSmooth_strongConvexOn.mono (by norm_num))
  have hg_diff : Differentiable ℝ (benchmark2dSmooth (17 / 20)) :=
    benchmark2dSmooth_contDiff.differentiable_one
  have hgrad0 : gradient (benchmark2dSmooth (17 / 20)) benchmark2dMin 0 = -1 := by
    rw [gradient_benchmark2dSmooth]; norm_num
  have hgrad1 : gradient (benchmark2dSmooth (17 / 20)) benchmark2dMin 1 = 1 := by
    rw [gradient_benchmark2dSmooth]; norm_num
  ext y
  rw [benchmark2dObj_def,
    mem_hilbertSubdiff_l1Composite_iff hg_conv hg_diff (by norm_num : (0 : ℝ) ≤ 1),
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hne, hzero⟩
    have hy0 : y 0 = 0 := by
      have h0 := hne 0 (by simp)
      rw [hgrad0, benchmark2dMin_apply_zero, Real.sign_one] at h0; linarith
    have hy1 : |y 1 - 1| ≤ 1 := by simpa [hgrad1] using hzero 1 benchmark2dMin_apply_one
    exact ⟨hy0, by linarith [(abs_le.mp hy1).1], by linarith [(abs_le.mp hy1).2]⟩
  · rintro ⟨hy0, hy1_lo, hy1_hi⟩
    refine ⟨fun i hxi ↦ ?_, fun i hxi ↦ ?_⟩
    · fin_cases i
      · change y 0 = gradient (benchmark2dSmooth (17 / 20)) benchmark2dMin 0 +
          1 * Real.sign (benchmark2dMin 0)
        rw [hy0, hgrad0, benchmark2dMin_apply_zero, Real.sign_one]; ring
      · exact absurd benchmark2dMin_apply_one hxi
    · fin_cases i
      · exact absurd hxi (by simp)
      · change |y 1 - gradient (benchmark2dSmooth (17 / 20)) benchmark2dMin 1| ≤ 1
        rw [hgrad1, abs_le]; exact ⟨by linarith, by linarith⟩

/-- Second-coordinate subdifferential of `benchmark2dObj (17 / 20) 1` at `benchmark2dMin = (1, 0)`:
`coordSubdiff (benchmark2dObj (17 / 20) 1) 1 benchmark2dMin = Set.Icc 0 2`. -/
theorem coordSubdiff_benchmark2dObj_min_one :
    coordSubdiff (benchmark2dObj (17 / 20) 1) 1 benchmark2dMin = Set.Icc (0 : ℝ) 2 := by
  ext r
  rw [mem_coordSubdiff_iff, hilbertSubdiff_benchmark2dObj_min]
  exact ⟨fun ⟨_, ⟨_, hy1⟩, hr⟩ ↦ hr ▸ hy1, fun hr ↦ ⟨WithLp.toLp 2 ![0, r], ⟨rfl, hr⟩, rfl⟩⟩

/-- `benchmark2dMin = (1, 0)` is a global minimizer of `benchmark2dObj (17 / 20) 1` on
`Set.univ`. -/
theorem benchmark2dObj_isMinOn :
    IsMinOn (benchmark2dObj (17 / 20) 1) Set.univ benchmark2dMin := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      Optimization.hilbertSubdiff (benchmark2dObj (17 / 20) 1) benchmark2dMin := by
    rw [hilbertSubdiff_benchmark2dObj_min]; exact ⟨rfl, by norm_num, by norm_num⟩
  exact fun y _ ↦ by simpa using Optimization.mem_hilbertSubdiff_iff.mp h0_mem y

/-- `benchmark2dObj (17 / 20) 1` attains its minimum value `benchmark2dObj (17 / 20) 1
benchmark2dMin` at `x` if and only if `x = benchmark2dMin`. -/
theorem benchmark2dObj_eq_min_iff (x : EuclideanSpace ℝ (Fin 2)) :
    benchmark2dObj (17 / 20) 1 x = benchmark2dObj (17 / 20) 1 benchmark2dMin ↔
      x = benchmark2dMin := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hf_sc : StrongConvexOn Set.univ (1 / 4) (benchmark2dObj (17 / 20) 1) :=
    strongConvexOn_l1Composite benchmark2dSmooth_strongConvexOn (by norm_num)
  have hlow := hf_sc.half_mul_norm_sub_sq_le_of_isMin benchmark2dObj_isMinOn x
  rw [heq, sub_self] at hlow
  have hsq0 : ‖x - benchmark2dMin‖ ^ 2 = 0 := by linarith [sq_nonneg ‖x - benchmark2dMin‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- `x` is a global minimizer of `benchmark2dObj (17 / 20) 1` on `Set.univ` if and only if
`x = benchmark2dMin`. -/
theorem isMinOn_benchmark2dObj_iff (x : EuclideanSpace ℝ (Fin 2)) :
    IsMinOn (benchmark2dObj (17 / 20) 1) Set.univ x ↔ x = benchmark2dMin := by
  refine ⟨fun hx ↦ (benchmark2dObj_eq_min_iff x).mp ?_, fun h ↦ h ▸ benchmark2dObj_isMinOn⟩
  exact le_antisymm (hx (Set.mem_univ benchmark2dMin)) (benchmark2dObj_isMinOn (Set.mem_univ x))

/-- Boundary stationarity witness: `(0 : EuclideanSpace ℝ (Fin 2))` belongs to
`Optimization.hilbertSubdiff (benchmark2dObj (17 / 20) 1) benchmark2dMin`, yet does not belong to
its relative interior
`intrinsicInterior ℝ (Optimization.hilbertSubdiff (benchmark2dObj (17 / 20) 1) benchmark2dMin)`. -/
theorem zero_mem_and_not_mem_intrinsicInterior_benchmark2dObj :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
        Optimization.hilbertSubdiff (benchmark2dObj (17 / 20) 1) benchmark2dMin ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉
        intrinsicInterior ℝ
          (Optimization.hilbertSubdiff (benchmark2dObj (17 / 20) 1) benchmark2dMin) := by
  set S := Optimization.hilbertSubdiff (benchmark2dObj (17 / 20) 1) benchmark2dMin
  have hS : S = {y : EuclideanSpace ℝ (Fin 2) | y 0 = 0 ∧ y 1 ∈ Set.Icc (0 : ℝ) 2} :=
    hilbertSubdiff_benchmark2dObj_min
  have h0S : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S := by rw [hS]; exact ⟨rfl, by norm_num, by norm_num⟩
  refine ⟨h0S, fun h0_ri ↦ ?_⟩
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁S : e₁ ∈ S := by rw [hS]; exact ⟨by simp [e₁], by norm_num [e₁], by norm_num [e₁]⟩
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.eventually_nhds_iff.mp (TauCeti.mem_intrinsicInterior_iff_eventually.mp h0_ri).2
  let y : EuclideanSpace ℝ (Fin 2) := (-(δ / 2)) • e₁
  have hy_aff : y ∈ affineSpan ℝ S := by
    simpa [AffineMap.lineMap_apply_module, y] using
      AffineMap.lineMap_mem (-(δ / 2)) (subset_affineSpan ℝ S h0S) (subset_affineSpan ℝ S he₁S)
  have hy_dist : dist y 0 < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ_pos)]
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
    rw [he₁_norm, mul_one]; linarith
  have hyS : y ∈ S := hball hy_dist hy_aff
  rw [hS, Set.mem_ofPred_eq] at hyS
  have hy1 : y 1 = -(δ / 2) := by simp [y, e₁]
  linarith [hyS.2.1, hy1]

/-- Explicit linear convergence of `subgradIter` on `benchmark2dObj (17 / 20) 1` from
`benchmark2dInit = (19 / 20, 1 / 2)` at step size `1 / 3` with geometric rate `(12 / 13) ^ k`. -/
theorem benchmark2dObj_subgradIter_lin_conv (k : ℕ) :
    benchmark2dObj (17 / 20) 1
        (subgradIter (benchmark2dObj (17 / 20) 1) (1 / 3) benchmark2dInit k) -
      benchmark2dObj (17 / 20) 1 benchmark2dMin ≤
      (12 / 13 : ℝ) ^ k *
        (benchmark2dObj (17 / 20) 1 benchmark2dInit -
          benchmark2dObj (17 / 20) 1 benchmark2dMin) := by
  have hconv := l1Composite_subgradIter_sub_le (g := benchmark2dSmooth (17 / 20))
    (γ := 1) (L := 3) (μ := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    benchmark2dSmooth_contDiff benchmark2dSmooth_strongConvexOn
    benchmark2dSmooth_lipschitzWith_gradient benchmark2dObj_isMinOn benchmark2dInit k
  have hrate : subgradRate 3 (1 / 4) = 12 / 13 := by
    rw [subgradRate_eq_inv_one_add (by norm_num) (by norm_num)]; norm_num
  simpa only [← benchmark2dObj_def, hrate] using hconv

/-- Explicit linear convergence of `accPosIter` on `benchmark2dObj (17 / 20) 1` from
`benchmark2dInit = (19 / 20, 1 / 2)` at step size `1 / 3` with geometric rate `(12 / 13) ^ k`. -/
theorem benchmark2dObj_accPosIter_lin_conv (k : ℕ) :
    benchmark2dObj (17 / 20) 1
        (accPosIter (benchmark2dSmooth (17 / 20)) 1 (1 / 3) benchmark2dInit k) -
      benchmark2dObj (17 / 20) 1 benchmark2dMin ≤
      (12 / 13 : ℝ) ^ k *
        (benchmark2dObj (17 / 20) 1 benchmark2dInit -
          benchmark2dObj (17 / 20) 1 benchmark2dMin) := by
  simpa only [← benchmark2dObj_def, subgradRate_eq_inv_one_add (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) < 3), show (1 + 1 / 4 / 3 : ℝ)⁻¹ = 12 / 13 by norm_num] using
    l1Composite_accPosIter_sub_le (g := benchmark2dSmooth (17 / 20)) (γ := 1) (L := 3)
      (μ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) benchmark2dSmooth_contDiff
      benchmark2dSmooth_strongConvexOn benchmark2dSmooth_lipschitzWith_gradient
      benchmark2dObj_isMinOn benchmark2dInit k

end Benchmark2D

end Papers.arxiv_2302_12105
