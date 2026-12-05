module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Gao, Yunfei Qu, Chunfeng Cui, Deren
   Han, "Improving the generalization via coupled tensor norm regularization", arXiv:2302.11780
   (v1), https://arxiv.org/abs/2302.11780v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.VariationalAnalysis.AnalyticKL
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import PaperLib.Optimization.VariationalAnalysis.SeparableKL
public import Papers.arxiv_2302_11780.LinearSmoothness

import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Coupled-Norm Regularized Deep Neural Networks and Alternating Minimization

This module formalizes the coupled tensor-norm regularized deep neural network model, quadratic
penalty variable splitting, sample-separable parameter subproblem, strongly convex auxiliary
subproblem, nonsmooth Kurdyka–Łojasiewicz convergence theory (exact and inexact), unbounded-iterate
counterexample, local ReLU regularity, and concrete multi-class cross-entropy witnesses from
Subsection 3.2 of Ying Gao, Yunfei Qu, Chunfeng Cui, and Deren Han, *"Improving the generalization
via coupled tensor norm regularization"*, `arXiv:2302.11780v1`. All declarations in this module are
proved in Lean with standard Lean axioms.

## Main declarations

- **Regularized DNN, quadratic penalty splitting, and subproblems**:
  `dnnRegularizedObj`, `dnnPenaltyObj`, `dnnPenaltyObj_eq_dnnRegularizedObj_of_eq`,
  `dnnThetaSubproblem`, `dnnThetaSubproblem_eq_sum_samples`, `dnnXiSubproblem`,
  `strictConvexOn_dnnXiSubproblem`, `dnnXiSubproblem_add_quad_le_of_isMinOn`,
  `existsUnique_isMinOn_dnnXiSubproblem`, `dnnXiExactUpdate`, `isMinOn_dnnXiExactUpdate`.
- **Cross-entropy loss, regularity assumptions, and alternating minimization calculus**:
  `crossEntropySampleLoss`, `crossEntropyMatrixLoss`, `analyticOnNhd_crossEntropyMatrixLoss`,
  `SatisfiesDnnAssumptionsOn`, `SatisfiesDnnAssumptions`,
  `satisfiesDnnAssumptions_of_analyticOnNhd`, `IsDnnAltMinSeq`, `isDnnAltMinSeq_of_isMinOn`,
  `hasFDerivAt_bilinear_cross_zero`, `dnnAltMin_sufficient_decrease`,
  `dnnAltMin_subgradient_bound`.

## Source correspondence

- **Subsection 3.2, Regularized DNN & Quadratic Penalty (–)**:
  `dnnRegularizedObj`, `dnnPenaltyObj`, `dnnThetaSubproblem`, `dnnThetaSubproblem_eq_sum_samples`,
  `dnnXiSubproblem`, `strictConvexOn_dnnXiSubproblem`, `existsUnique_isMinOn_dnnXiSubproblem`,
  `dnnXiExactUpdate`.
- **Subsection 3.2, Algorithm 1 & Assumption 3.1**:
  `SatisfiesDnnAssumptionsOn`, `SatisfiesDnnAssumptions`, `IsDnnAltMinSeq`,
  `dnnAltMin_sufficient_decrease`, `dnnAltMin_subgradient_bound`.

## Formalization Notes

- **Subsection 3.2, Theorem 3.4 (`arXiv:2302.11780v1`, `Manuscript.tex`, line 605)**:
  Theorem 3.4 omits boundedness of the parameter iterates $\{\theta^k\}_{k \ge 0}$ from its
  hypotheses, although line 609 of the proof explicitly invokes the conditions of a *bounded*
  approximate gradient-like descent sequence.
-/

@[expose] public section

namespace Papers.arxiv_2302_11780

open Filter Matrix Set Topology
open scoped ContDiff InnerProductSpace NNReal Matrix.Norms.Frobenius

/-! ### 1. Regularized DNN, Quadratic-Penalty Splitting, and Subproblem Theory -/

section Subproblems

noncomputable section

/-- Coupled tensor-norm regularized deep neural network objective
`L(θ) + lam * ‖[X₁, f θ]‖_*`. -/
def dnnRegularizedObj {Θ n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (L : Θ → ℝ) (X₁ : Matrix n m ℝ) (f : Θ → Matrix n c ℝ)
    (lam : ℝ) (θ : Θ) : ℝ :=
  regularizedModelObj L X₁ f lam θ

/-- Definitional expansion of `dnnRegularizedObj`. -/
theorem dnnRegularizedObj_def {Θ n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (L : Θ → ℝ) (X₁ : Matrix n m ℝ) (f : Θ → Matrix n c ℝ)
    (lam : ℝ) (θ : Θ) :
    dnnRegularizedObj L X₁ f lam θ = L θ + lam * concatNuclearFun X₁ (f θ) :=
  rfl

/-- Unconstrained quadratic-penalty splitting objective
`ℒ(θ, ξ) = L(θ) + lam * ‖[X₁, ξ]‖_* + (mu / 2) * ‖f θ - ξ‖_F^2` on `WithLp 2 (Θ × Matrix n c ℝ)`.
-/
def dnnPenaltyObj {Θ n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (L : Θ → ℝ) (X₁ : Matrix n m ℝ) (f : Θ → Matrix n c ℝ)
    (lam mu : ℝ) (u : WithLp 2 (Θ × Matrix n c ℝ)) : ℝ :=
  L u.fst + lam * concatNuclearFun X₁ u.snd + (mu / 2) * ‖f u.fst - u.snd‖ ^ 2

/-- Definitional expansion of `dnnPenaltyObj`. -/
theorem dnnPenaltyObj_def {Θ n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (L : Θ → ℝ) (X₁ : Matrix n m ℝ) (f : Θ → Matrix n c ℝ)
    (lam mu : ℝ) (u : WithLp 2 (Θ × Matrix n c ℝ)) :
    dnnPenaltyObj L X₁ f lam mu u =
      L u.fst + lam * concatNuclearFun X₁ u.snd + (mu / 2) * ‖f u.fst - u.snd‖ ^ 2 :=
  rfl

/-- Evaluation of `dnnPenaltyObj` on `WithLp.toLp 2 (θ, ξ)`. -/
@[simp, grind =]
theorem dnnPenaltyObj_toLp {Θ n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (L : Θ → ℝ) (X₁ : Matrix n m ℝ) (f : Θ → Matrix n c ℝ)
    (lam mu : ℝ) (θ : Θ) (ξ : Matrix n c ℝ) :
    dnnPenaltyObj L X₁ f lam mu (WithLp.toLp 2 (θ, ξ)) =
      L θ + lam * concatNuclearFun X₁ ξ + (mu / 2) * ‖f θ - ξ‖ ^ 2 :=
  rfl

/-- Nonnegativity of `dnnPenaltyObj` when `0 ≤ L u.fst`, `0 ≤ lam`, and `0 ≤ mu`. -/
theorem dnnPenaltyObj_nonneg {Θ n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] {L : Θ → ℝ} {X₁ : Matrix n m ℝ} {f : Θ → Matrix n c ℝ}
    {lam mu : ℝ} {u : WithLp 2 (Θ × Matrix n c ℝ)}
    (hL : 0 ≤ L u.fst) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    0 ≤ dnnPenaltyObj L X₁ f lam mu u :=
  add_nonneg (add_nonneg hL (mul_nonneg hlam (concatNuclearFun_nonneg X₁ u.snd)))
    (mul_nonneg (div_nonneg hmu zero_le_two) (sq_nonneg _))

/-- On the feasible manifold `f θ = ξ`, `dnnPenaltyObj` coincides with `dnnRegularizedObj`. -/
theorem dnnPenaltyObj_eq_dnnRegularizedObj_of_eq {Θ n m c : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] (L : Θ → ℝ) (X₁ : Matrix n m ℝ)
    (f : Θ → Matrix n c ℝ) (lam mu : ℝ) {θ : Θ} {ξ : Matrix n c ℝ} (hfeas : f θ = ξ) :
    dnnPenaltyObj L X₁ f lam mu (WithLp.toLp 2 (θ, ξ)) = dnnRegularizedObj L X₁ f lam θ := by
  simp [dnnRegularizedObj_def, hfeas]

/-- Network parameter subproblem objective `L(θ) + (mu / 2) * ‖f θ - ξ‖_F^2` for fixed `ξ`. -/
def dnnThetaSubproblem {Θ n c : Type*} [Fintype n] [Fintype c] (L : Θ → ℝ)
    (f : Θ → Matrix n c ℝ) (mu : ℝ) (ξ : Matrix n c ℝ) (θ : Θ) : ℝ :=
  L θ + (mu / 2) * ‖f θ - ξ‖ ^ 2

/-- Definitional expansion of `dnnThetaSubproblem`. -/
theorem dnnThetaSubproblem_def {Θ n c : Type*} [Fintype n] [Fintype c] (L : Θ → ℝ)
    (f : Θ → Matrix n c ℝ) (mu : ℝ) (ξ : Matrix n c ℝ) (θ : Θ) :
    dnnThetaSubproblem L f mu ξ θ = L θ + (mu / 2) * ‖f θ - ξ‖ ^ 2 :=
  rfl

/-- Decomposition of `dnnPenaltyObj` into `dnnThetaSubproblem` plus `lam * concatNuclearFun X₁ ξ`.
-/
theorem dnnPenaltyObj_toLp_eq_dnnThetaSubproblem_add {Θ n m c : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] (L : Θ → ℝ) (X₁ : Matrix n m ℝ)
    (f : Θ → Matrix n c ℝ) (lam mu : ℝ) (θ : Θ) (ξ : Matrix n c ℝ) :
    dnnPenaltyObj L X₁ f lam mu (WithLp.toLp 2 (θ, ξ)) =
      dnnThetaSubproblem L f mu ξ θ + lam * concatNuclearFun X₁ ξ := by
  rw [dnnPenaltyObj_toLp, dnnThetaSubproblem_def]
  ring

/-- Sample-wise separability of `dnnThetaSubproblem`: for empirical risk `empiricalLoss` over `k`
training examples, the penalized parameter objective decomposes into a finite sum over individual
samples `i : Fin k`. -/
theorem dnnThetaSubproblem_eq_sum_samples {Θ X Y c : Type*} [Fintype c] {k : ℕ} (hk : 0 < k)
    (samples : Fin k → X) (labels : Fin k → Y) (loss : (c → ℝ) → Y → ℝ)
    (model : Θ → X → (c → ℝ)) (mu : ℝ) (ξ : Matrix (Fin k) c ℝ) (θ : Θ) :
    dnnThetaSubproblem (empiricalLoss samples labels loss model)
      (fun w ↦ Matrix.of fun i j ↦ model w (samples i) j) mu ξ θ =
      (k : ℝ)⁻¹ * ∑ i : Fin k, (loss (model θ (samples i)) (labels i) +
        ((k : ℝ) * mu / 2) * ∑ j : c, (model θ (samples i) j - ξ i j) ^ 2) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hnorm : ‖(Matrix.of fun i j ↦ model θ (samples i) j) - ξ‖ ^ 2 =
      ∑ i : Fin k, ∑ j : c, (model θ (samples i) j - ξ i j) ^ 2 := by
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq]
    simp only [Matrix.frobeniusBilin_apply, Matrix.sub_apply, Matrix.of_apply, sq]
  rw [dnnThetaSubproblem_def, empiricalLoss_def, hnorm, Finset.sum_add_distrib, mul_add]
  congr 1
  rw [← Finset.mul_sum, ← mul_assoc]
  congr 1
  field_simp [hk_ne]

/-- Auxiliary feature subproblem objective `lam * ‖[X₁, ξ]‖_* + (mu / 2) * ‖Z - ξ‖_F^2` for fixed
`Z = f θ`. -/
def dnnXiSubproblem {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X₁ : Matrix n m ℝ) (lam mu : ℝ) (Z ξ : Matrix n c ℝ) : ℝ :=
  lam * concatNuclearFun X₁ ξ + (mu / 2) * ‖Z - ξ‖ ^ 2

/-- Definitional expansion of `dnnXiSubproblem`. -/
theorem dnnXiSubproblem_def {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X₁ : Matrix n m ℝ) (lam mu : ℝ) (Z ξ : Matrix n c ℝ) :
    dnnXiSubproblem X₁ lam mu Z ξ = lam * concatNuclearFun X₁ ξ + (mu / 2) * ‖Z - ξ‖ ^ 2 :=
  rfl

/-- Decomposition of `dnnPenaltyObj` into `L θ` plus `dnnXiSubproblem`. -/
theorem dnnPenaltyObj_toLp_eq_add_dnnXiSubproblem {Θ n m c : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] (L : Θ → ℝ) (X₁ : Matrix n m ℝ)
    (f : Θ → Matrix n c ℝ) (lam mu : ℝ) (θ : Θ) (ξ : Matrix n c ℝ) :
    dnnPenaltyObj L X₁ f lam mu (WithLp.toLp 2 (θ, ξ)) =
      L θ + dnnXiSubproblem X₁ lam mu (f θ) ξ := by
  rw [dnnPenaltyObj_toLp, dnnXiSubproblem_def]
  ring

/-- Canonical linear isometry equivalence between `Matrix n c ℝ` (under the Frobenius norm) and
`EuclideanSpace ℝ (n × c)`. -/
def matrixFrobEquiv (n c : Type*) [Fintype n] [Fintype c] :
    Matrix n c ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (n × c) where
  toFun A := WithLp.toLp 2 (fun p : n × c ↦ A p.1 p.2)
  invFun v := Matrix.of fun i j ↦ v.ofLp (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' A := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, ← Matrix.frobeniusBilin_self_eq_norm_sq, Fintype.sum_prod_type,
      Matrix.frobeniusBilin_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖A i j‖ ^ 2 = A i j * A i j
    rw [Real.norm_eq_abs, sq_abs, sq]

private def mkNormedCLM {M N : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] (f : M → N)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (r : ℝ) x, f (r • x) = r • f x)
    (hcont : Continuous f) : M →L[ℝ] N where
  toFun := f
  map_add' := hadd
  map_smul' := hsmul
  cont := hcont

private def matrixToEucCLM (n c : Type*) [Fintype n] [Fintype c] :=
  mkNormedCLM (M := Matrix n c ℝ) (N := EuclideanSpace ℝ (n × c))
    (matrixFrobEquiv n c) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (matrixFrobEquiv n c).continuous

private lemma norm_sub_combo_sq_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Z x y : H) {a b : ℝ} (hab : a + b = 1) :
    ‖Z - (a • x + b • y)‖ ^ 2 =
      a * ‖Z - x‖ ^ 2 + b * ‖Z - y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  have hsub : Z - (a • x + b • y) = a • (Z - x) + b • (Z - y) := by
    calc Z - (a • x + b • y) = (a + b) • Z - (a • x + b • y) := by rw [hab, one_smul]
      _ = a • (Z - x) + b • (Z - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hdiff : (Z - x) - (Z - y) = y - x := by abel
  have hnorm_yx : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
  have h2inner : 2 * ⟪Z - x, Z - y⟫_ℝ = ‖Z - x‖ ^ 2 + ‖Z - y‖ ^ 2 - ‖x - y‖ ^ 2 := by
    have h := norm_sub_sq_real (Z - x) (Z - y)
    rw [hdiff, hnorm_yx] at h
    linarith
  rw [hsub, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  calc a ^ 2 * ‖Z - x‖ ^ 2 + 2 * (a * (b * ⟪Z - x, Z - y⟫_ℝ)) + b ^ 2 * ‖Z - y‖ ^ 2
      = a ^ 2 * ‖Z - x‖ ^ 2 + a * b * (2 * ⟪Z - x, Z - y⟫_ℝ) + b ^ 2 * ‖Z - y‖ ^ 2 := by ring
    _ = a ^ 2 * ‖Z - x‖ ^ 2 + a * b * (‖Z - x‖ ^ 2 + ‖Z - y‖ ^ 2 - ‖x - y‖ ^ 2) +
          b ^ 2 * ‖Z - y‖ ^ 2 := by rw [h2inner]
    _ = a * (a + b) * ‖Z - x‖ ^ 2 + b * (a + b) * ‖Z - y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by ring
    _ = a * ‖Z - x‖ ^ 2 + b * ‖Z - y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by rw [hab, mul_one, mul_one]

private lemma norm_sub_combo_sq_matrix {n c : Type*} [Fintype n] [Fintype c]
    (Z x y : Matrix n c ℝ) {a b : ℝ} (hab : a + b = 1) :
    ‖Z - (a • x + b • y)‖ ^ 2 =
      a * ‖Z - x‖ ^ 2 + b * ‖Z - y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  let e := matrixFrobEquiv n c
  have h1 : ‖Z - (a • x + b • y)‖ = ‖e Z - (a • e x + b • e y)‖ := by
    rw [← e.norm_map]; simp
  have h2 : ‖Z - x‖ = ‖e Z - e x‖ := by rw [← e.norm_map, map_sub]
  have h3 : ‖Z - y‖ = ‖e Z - e y‖ := by rw [← e.norm_map, map_sub]
  have h4 : ‖x - y‖ = ‖e x - e y‖ := by rw [← e.norm_map, map_sub]
  rw [h1, h2, h3, h4]
  exact norm_sub_combo_sq_hilbert (e Z) (e x) (e y) hab

/-- Strong convexity combination inequality for `dnnXiSubproblem` when `0 ≤ lam`. -/
theorem dnnXiSubproblem_combo_le {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X₁ : Matrix n m ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (mu : ℝ)
    (Z ξ₁ ξ₂ : Matrix n c ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    dnnXiSubproblem X₁ lam mu Z (a • ξ₁ + b • ξ₂) ≤
      a * dnnXiSubproblem X₁ lam mu Z ξ₁ + b * dnnXiSubproblem X₁ lam mu Z ξ₂ -
        (mu / 2) * a * b * ‖ξ₁ - ξ₂‖ ^ 2 := by
  have hconv := (convexOn_concatNuclearFun X₁).2 (mem_univ ξ₁) (mem_univ ξ₂) ha hb hab
  have hmul := mul_le_mul_of_nonneg_left hconv hlam
  simp only [smul_eq_mul] at hmul
  rw [dnnXiSubproblem_def, dnnXiSubproblem_def, dnnXiSubproblem_def,
    norm_sub_combo_sq_matrix Z ξ₁ ξ₂ hab]
  linarith

/-- Strict convexity of `dnnXiSubproblem X₁ lam mu Z` on `Matrix n c ℝ` when `0 ≤ lam` and
`0 < mu`. -/
theorem strictConvexOn_dnnXiSubproblem {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X₁ : Matrix n m ℝ) {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) (Z : Matrix n c ℝ) :
    StrictConvexOn ℝ (Set.univ : Set (Matrix n c ℝ)) (dnnXiSubproblem X₁ lam mu Z) := by
  refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ hne a b ha hb hab ↦ ?_⟩
  have hpos : 0 < (mu / 2) * a * b * ‖ξ₁ - ξ₂‖ ^ 2 :=
    mul_pos (mul_pos (mul_pos (half_pos hmu) ha) hb) (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))
  have hle := dnnXiSubproblem_combo_le X₁ hlam mu Z ξ₁ ξ₂ ha.le hb.le hab
  simp only [smul_eq_mul]
  linarith

/-- Continuity of `dnnXiSubproblem X₁ lam mu Z`. -/
theorem continuous_dnnXiSubproblem {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X₁ : Matrix n m ℝ) (lam mu : ℝ) (Z : Matrix n c ℝ) :
    Continuous (dnnXiSubproblem X₁ lam mu Z) := by
  unfold dnnXiSubproblem
  exact (continuous_const.mul (continuous_concatNuclearFun X₁)).add
    (continuous_const.mul (((continuous_const.sub continuous_id).norm).pow 2))

/-- Exact strong-convexity quadratic growth bound at any global minimizer `ξ_star` of
`dnnXiSubproblem`: `g(ξ_star) + (mu / 2) * ‖ξ - ξ_star‖_F^2 ≤ g(ξ)` for all `ξ`. -/
theorem dnnXiSubproblem_add_quad_le_of_isMinOn {n m c : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] {X₁ : Matrix n m ℝ} {lam mu : ℝ}
    (hlam : 0 ≤ lam) {Z ξ_star : Matrix n c ℝ}
    (hmin : IsMinOn (dnnXiSubproblem X₁ lam mu Z) Set.univ ξ_star) (ξ : Matrix n c ℝ) :
    dnnXiSubproblem X₁ lam mu Z ξ_star + (mu / 2) * ‖ξ - ξ_star‖ ^ 2 ≤
      dnnXiSubproblem X₁ lam mu Z ξ := by
  let g := dnnXiSubproblem X₁ lam mu Z
  have hstep : ∀ k : ℕ,
      g ξ_star + (mu / 2) * (1 - 1 / ((k : ℝ) + 2)) * ‖ξ - ξ_star‖ ^ 2 ≤ g ξ := fun k ↦ by
    let t : ℝ := 1 / ((k : ℝ) + 2)
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_lt : t < 1 := by
      dsimp [t]
      rw [div_lt_one (by positivity)]
      linarith
    have hmin_t : g ξ_star ≤ g ((1 - t) • ξ_star + t • ξ) := hmin (mem_univ _)
    have hcomb := dnnXiSubproblem_combo_le X₁ hlam mu Z ξ_star ξ
      (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
    have hnorm_symm : ‖ξ_star - ξ‖ = ‖ξ - ξ_star‖ := norm_sub_rev ξ_star ξ
    change g ((1 - t) • ξ_star + t • ξ) ≤
      (1 - t) * g ξ_star + t * g ξ - (mu / 2) * (1 - t) * t * ‖ξ_star - ξ‖ ^ 2 at hcomb
    rw [hnorm_symm] at hcomb
    have hmul_t : t * (g ξ_star + (mu / 2) * (1 - t) * ‖ξ - ξ_star‖ ^ 2) ≤ t * g ξ := by
      nlinarith
    exact le_of_mul_le_mul_left hmul_t ht_pos
  have hinv_lim : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact h.congr fun k ↦ by dsimp [Function.comp_def]; push_cast; ring_nf
  have hlim : Tendsto (fun k : ℕ ↦
      g ξ_star + (mu / 2) * (1 - 1 / ((k : ℝ) + 2)) * ‖ξ - ξ_star‖ ^ 2) atTop
      (𝓝 (g ξ_star + (mu / 2) * ‖ξ - ξ_star‖ ^ 2)) := by
    have h0 := (tendsto_const_nhds (x := g ξ_star)).add
      (((tendsto_const_nhds (x := mu / 2)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_lim)).mul
        (tendsto_const_nhds (x := ‖ξ - ξ_star‖ ^ 2)))
    simpa only [sub_zero, mul_one] using h0
  exact le_of_tendsto hlim (Eventually.of_forall hstep)

/-- Existence and uniqueness of the global minimizer of `dnnXiSubproblem X₁ lam mu Z` on
`Matrix n c ℝ` whenever `0 ≤ lam` and `0 < mu`. -/
theorem existsUnique_isMinOn_dnnXiSubproblem {n m c : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] (X₁ : Matrix n m ℝ) (Z : Matrix n c ℝ)
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    ∃! ξ_star : Matrix n c ℝ, IsMinOn (dnnXiSubproblem X₁ lam mu Z) Set.univ ξ_star := by
  let g := dnnXiSubproblem X₁ lam mu Z
  let R : ℝ := Real.sqrt ((2 / mu) * (lam * concatNuclearFun X₁ Z))
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = (2 / mu) * (lam * concatNuclearFun X₁ Z) :=
    Real.sq_sqrt (mul_nonneg (div_nonneg zero_le_two hmu.le)
      (mul_nonneg hlam (concatNuclearFun_nonneg X₁ Z)))
  have hB_ne : (Metric.closedBall Z R).Nonempty := ⟨Z, Metric.mem_closedBall_self hR_nn⟩
  obtain ⟨ξ_star, _, hξ_minB⟩ := (isCompact_closedBall Z R).exists_isMinOn hB_ne
    (continuous_dnnXiSubproblem X₁ lam mu Z).continuousOn
  have hξ_min : IsMinOn g Set.univ ξ_star := by
    intro ξ _
    by_cases hmem : ξ ∈ Metric.closedBall Z R
    · exact hξ_minB hmem
    · have hgt : R < ‖Z - ξ‖ := by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hmem
        exact hmem
      have hsq_gt : R ^ 2 < ‖Z - ξ‖ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (Z - ξ)]) hgt
      have hZ_val : g Z = lam * concatNuclearFun X₁ Z := by simp [g, dnnXiSubproblem_def]
      have hZ_le : g ξ_star ≤ g Z := hξ_minB (Metric.mem_closedBall_self hR_nn)
      have hquad_gt : g Z < g ξ := by
        rw [hZ_val]
        calc lam * concatNuclearFun X₁ Z
            = (mu / 2) * R ^ 2 := by rw [hR_sq]; field_simp [hmu.ne']
          _ < (mu / 2) * ‖Z - ξ‖ ^ 2 := mul_lt_mul_of_pos_left hsq_gt (half_pos hmu)
          _ ≤ lam * concatNuclearFun X₁ ξ + (mu / 2) * ‖Z - ξ‖ ^ 2 :=
              le_add_of_nonneg_left (mul_nonneg hlam (concatNuclearFun_nonneg X₁ ξ))
      exact hZ_le.trans hquad_gt.le
  refine ⟨ξ_star, hξ_min, fun ξ' hξ' ↦ ?_⟩
  have h1 := dnnXiSubproblem_add_quad_le_of_isMinOn hlam hξ_min ξ'
  have h2 : g ξ' ≤ g ξ_star := hξ' (mem_univ ξ_star)
  have hsq0 : ‖ξ' - ξ_star‖ ^ 2 ≤ 0 := by nlinarith [half_pos hmu]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hsq0 (sq_nonneg _))))

/-- Canonical exact auxiliary update `dnnXiExactUpdate X₁ lam mu Z` minimizing
`dnnXiSubproblem X₁ lam mu Z` when `0 ≤ lam` and `0 < mu` (returning `Z` outside that parameter
regime). -/
def dnnXiExactUpdate {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X₁ : Matrix n m ℝ) (lam mu : ℝ) (Z : Matrix n c ℝ) :
    Matrix n c ℝ :=
  if h : 0 ≤ lam ∧ 0 < mu then
    (existsUnique_isMinOn_dnnXiSubproblem X₁ Z h.1 h.2).choose
  else Z

/-- Global optimality of `dnnXiExactUpdate X₁ lam mu Z` when `0 ≤ lam` and `0 < mu`. -/
theorem isMinOn_dnnXiExactUpdate {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X₁ : Matrix n m ℝ) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (Z : Matrix n c ℝ) :
    IsMinOn (dnnXiSubproblem X₁ lam mu Z) Set.univ (dnnXiExactUpdate X₁ lam mu Z) := by
  unfold dnnXiExactUpdate
  split_ifs with h
  · exact (existsUnique_isMinOn_dnnXiSubproblem X₁ Z h.1 h.2).choose_spec.1
  · exact False.elim (h ⟨hlam, hmu⟩)

/-- Uniqueness characterization of `dnnXiExactUpdate`: when `0 ≤ lam` and `0 < mu`, a matrix `ξ`
minimizes `dnnXiSubproblem X₁ lam mu Z` on `Set.univ` if and only if
`ξ = dnnXiExactUpdate X₁ lam mu Z`. -/
theorem isMinOn_dnnXiSubproblem_iff_eq_dnnXiExactUpdate {n m c : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] (X₁ : Matrix n m ℝ) {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (Z ξ : Matrix n c ℝ) :
    IsMinOn (dnnXiSubproblem X₁ lam mu Z) Set.univ ξ ↔ ξ = dnnXiExactUpdate X₁ lam mu Z := by
  refine ⟨fun hmin ↦ ?_, fun heq ↦ heq ▸ isMinOn_dnnXiExactUpdate X₁ hlam hmu Z⟩
  unfold dnnXiExactUpdate
  split_ifs with h
  · exact (existsUnique_isMinOn_dnnXiSubproblem X₁ Z h.1 h.2).choose_spec.2 ξ hmin
  · exact False.elim (h ⟨hlam, hmu⟩)

end

end Subproblems

/-! ### 2. Multi-Class Cross-Entropy, Regularity Assumptions, and Nonsmooth Splitting Calculus -/

section SplittingCalculus

noncomputable section

/-- Per-sample multi-class cross-entropy loss `-(∑ j, y j * z j) + log (∑ j, exp (z j))` for target
distribution `y : c → ℝ` and logit vector `z : c → ℝ`. -/
def crossEntropySampleLoss {c : Type*} [Fintype c] (y z : c → ℝ) : ℝ :=
  -(∑ j : c, y j * z j) + Finset.univ.logSumExp z

/-- Definitional expansion of `crossEntropySampleLoss`. -/
theorem crossEntropySampleLoss_def {c : Type*} [Fintype c] (y z : c → ℝ) :
    crossEntropySampleLoss y z = -(∑ j : c, y j * z j) + Finset.univ.logSumExp z :=
  rfl

/-- Nonnegativity of `crossEntropySampleLoss y z` whenever `y` lies in the probability simplex on
`c`. -/
theorem crossEntropySampleLoss_nonneg {c : Type*} [Fintype c] {y : c → ℝ}
    (hy : Finset.univ.IsSimplexWeightOn y) (z : c → ℝ) :
    0 ≤ crossEntropySampleLoss y z := by
  have hsum : ∑ j : c, y j * z j ≤ Finset.univ.logSumExp z := by
    calc ∑ j : c, y j * z j
        ≤ ∑ j : c, y j * Finset.univ.logSumExp z :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (Finset.le_logSumExp z hj) (hy.1 j hj)
      _ = (∑ j : c, y j) * Finset.univ.logSumExp z := (Finset.sum_mul _ _ _).symm
      _ = Finset.univ.logSumExp z := by rw [hy.2, one_mul]
  rw [crossEntropySampleLoss_def]
  linarith

/-- Matrix-level empirical multi-class cross-entropy loss
`(Fintype.card n)⁻¹ * ∑ i : n, crossEntropySampleLoss (Y i) (Z i)`. -/
def crossEntropyMatrixLoss {n c : Type*} [Fintype n] [Fintype c] (Y Z : Matrix n c ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * ∑ i : n, crossEntropySampleLoss (Y i) (Z i)

/-- Definitional expansion of `crossEntropyMatrixLoss`. -/
theorem crossEntropyMatrixLoss_def {n c : Type*} [Fintype n] [Fintype c]
    (Y Z : Matrix n c ℝ) :
    crossEntropyMatrixLoss Y Z =
      (Fintype.card n : ℝ)⁻¹ * ∑ i : n, crossEntropySampleLoss (Y i) (Z i) :=
  rfl

/-- Nonnegativity of `crossEntropyMatrixLoss Y Z` for simplex/one-hot label rows `Y i`. -/
theorem crossEntropyMatrixLoss_nonneg {n c : Type*} [Fintype n] [Fintype c]
    {Y : Matrix n c ℝ} (hY : ∀ i : n, Finset.univ.IsSimplexWeightOn (Y i))
    (Z : Matrix n c ℝ) :
    0 ≤ crossEntropyMatrixLoss Y Z :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ crossEntropySampleLoss_nonneg (hY i) (Z i))

/-- Global lower boundedness `BddBelow (Set.range (crossEntropyMatrixLoss Y))` for simplex/one-hot
label rows `Y i`. -/
theorem bddBelow_range_crossEntropyMatrixLoss {n c : Type*} [Fintype n] [Fintype c]
    {Y : Matrix n c ℝ} (hY : ∀ i : n, Finset.univ.IsSimplexWeightOn (Y i)) :
    BddBelow (Set.range (crossEntropyMatrixLoss Y)) :=
  ⟨0, by rintro _ ⟨Z, rfl⟩; exact crossEntropyMatrixLoss_nonneg hY Z⟩

private def matrixEntryCLM (n c : Type*) [Fintype n] [Fintype c] (i : n) (j : c) :=
  mkNormedCLM (M := Matrix n c ℝ) (N := ℝ) (fun M ↦ M i j) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    ((continuous_apply j).comp (continuous_apply i))

private lemma matrixEntryCLM_apply {n c : Type*} [Fintype n] [Fintype c] (i : n) (j : c)
    (M : Matrix n c ℝ) : matrixEntryCLM n c i j M = M i j :=
  rfl

private lemma analyticAt_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {g : ι → E → ℝ} {x : E} (hg : ∀ i ∈ s, AnalyticAt ℝ (g i) x) :
    AnalyticAt ℝ (fun z ↦ ∑ i ∈ s, g i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | insert a t ha ih =>
    have h1 := hg a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr (Eventually.of_forall fun z ↦ by simp [Finset.sum_insert ha])

/-- Global real-analyticity of `crossEntropyMatrixLoss Y` on `Matrix n c ℝ` for nonempty `c`. -/
theorem analyticOnNhd_crossEntropyMatrixLoss {n c : Type*} [Fintype n] [Fintype c] [Nonempty c]
    (Y : Matrix n c ℝ) :
    AnalyticOnNhd ℝ (crossEntropyMatrixLoss Y) Set.univ := by
  intro Z _
  have heq : crossEntropyMatrixLoss Y = fun W : Matrix n c ℝ ↦
      (Fintype.card n : ℝ)⁻¹ * ∑ i : n,
        (-(∑ j : c, Y i j * W i j) + Real.log (∑ j : c, Real.exp (W i j))) := by
    ext W; simp [crossEntropyMatrixLoss_def, crossEntropySampleLoss_def, Finset.logSumExp_def]
  rw [heq]
  refine analyticAt_const.mul (analyticAt_finset_sum Finset.univ fun i _ ↦ ?_)
  have hlin : AnalyticAt ℝ (fun W : Matrix n c ℝ ↦ -(∑ j : c, Y i j * W i j)) Z :=
    (analyticAt_finset_sum Finset.univ fun j _ ↦
      analyticAt_const.mul ((matrixEntryCLM n c i j).analyticAt Z)).neg
  have hexp_sum : AnalyticAt ℝ (fun W : Matrix n c ℝ ↦ ∑ j : c, Real.exp (W i j)) Z :=
    analyticAt_finset_sum Finset.univ fun j _ ↦ ((matrixEntryCLM n c i j).analyticAt Z).rexp'
  have hpos : 0 < ∑ j : c, Real.exp (Z i j) :=
    Finset.sum_exp_pos Finset.univ_nonempty (Z i)
  exact hlin.add (AnalyticAt.comp (g := Real.log) (analyticAt_log hpos) hexp_sum)

/-- Global `C^∞` smoothness of `crossEntropyMatrixLoss Y` on `Matrix n c ℝ` for nonempty `c`. -/
theorem contDiff_crossEntropyMatrixLoss {n c : Type*} [Fintype n] [Fintype c] [Nonempty c]
    (Y : Matrix n c ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (crossEntropyMatrixLoss Y) :=
  (analyticOnNhd_crossEntropyMatrixLoss Y).contDiff

/-- Standing regularity, Kurdyka–Łojasiewicz, and bounded generalized-Jacobian conditions on a
subset `U ⊆ WithLp 2 (Θ × Matrix n c ℝ)` for the penalized DNN splitting model with `C^1` output
loss `ℓ`. -/
def SatisfiesDnnAssumptionsOn {Θ n m c : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    (ℓ : Matrix n c ℝ → ℝ) (X₁ : Matrix n m ℝ) (f : Θ → Matrix n c ℝ)
    (lam mu ρ : ℝ) (U : Set (WithLp 2 (Θ × Matrix n c ℝ))) : Prop :=
  ContDiff ℝ 1 ℓ ∧
    (∀ u ∈ U, IsClarkeRegularFunAt (fun w ↦ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu w : EReal)) u) ∧
    VariationalAnalysis.IsSubdiffKLFun (fun w ↦ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu w : EReal)) ∧
    (∀ θ : Θ, ∃ (K : ℝ≥0) (V : Set Θ), V ∈ 𝓝 θ ∧ LipschitzOnWith K f V) ∧
    0 < ρ ∧ ∀ θ : Θ, ∀ J ∈ VariationalAnalysis.clarkeJacobian f θ, ‖J‖ ≤ ρ

/-- Definitional expansion of `SatisfiesDnnAssumptionsOn`. -/
theorem satisfiesDnnAssumptionsOn_def {Θ n m c : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    (ℓ : Matrix n c ℝ → ℝ) (X₁ : Matrix n m ℝ) (f : Θ → Matrix n c ℝ)
    (lam mu ρ : ℝ) (U : Set (WithLp 2 (Θ × Matrix n c ℝ))) :
    SatisfiesDnnAssumptionsOn ℓ X₁ f lam mu ρ U =
      (ContDiff ℝ 1 ℓ ∧
        (∀ u ∈ U,
          IsClarkeRegularFunAt (fun w ↦ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu w : EReal)) u) ∧
        VariationalAnalysis.IsSubdiffKLFun
          (fun w ↦ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu w : EReal)) ∧
        (∀ θ : Θ, ∃ (K : ℝ≥0) (V : Set Θ), V ∈ 𝓝 θ ∧ LipschitzOnWith K f V) ∧
        0 < ρ ∧ ∀ θ : Θ, ∀ J ∈ VariationalAnalysis.clarkeJacobian f θ, ‖J‖ ≤ ρ) :=
  rfl

/-- Logical characterization of `SatisfiesDnnAssumptionsOn`. -/
@[simp, grind =]
theorem satisfiesDnnAssumptionsOn_iff {Θ n m c : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    {ℓ : Matrix n c ℝ → ℝ} {X₁ : Matrix n m ℝ} {f : Θ → Matrix n c ℝ} {lam mu ρ : ℝ}
    {U : Set (WithLp 2 (Θ × Matrix n c ℝ))} :
    SatisfiesDnnAssumptionsOn ℓ X₁ f lam mu ρ U ↔
      ContDiff ℝ 1 ℓ ∧
        (∀ u ∈ U,
          IsClarkeRegularFunAt (fun w ↦ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu w : EReal)) u) ∧
        VariationalAnalysis.IsSubdiffKLFun
          (fun w ↦ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu w : EReal)) ∧
        (∀ θ : Θ, ∃ (K : ℝ≥0) (V : Set Θ), V ∈ 𝓝 θ ∧ LipschitzOnWith K f V) ∧
        0 < ρ ∧ ∀ θ : Θ, ∀ J ∈ VariationalAnalysis.clarkeJacobian f θ, ‖J‖ ≤ ρ :=
  Iff.rfl

/-- Global standing regularity, Kurdyka–Łojasiewicz, and bounded generalized-Jacobian conditions
on `WithLp 2 (Θ × Matrix n c ℝ)` for the penalized DNN splitting model. -/
def SatisfiesDnnAssumptions {Θ n m c : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    (ℓ : Matrix n c ℝ → ℝ) (X₁ : Matrix n m ℝ) (f : Θ → Matrix n c ℝ)
    (lam mu ρ : ℝ) : Prop :=
  SatisfiesDnnAssumptionsOn ℓ X₁ f lam mu ρ Set.univ

/-- Definitional expansion of `SatisfiesDnnAssumptions`. -/
theorem satisfiesDnnAssumptions_def {Θ n m c : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    (ℓ : Matrix n c ℝ → ℝ) (X₁ : Matrix n m ℝ) (f : Θ → Matrix n c ℝ) (lam mu ρ : ℝ) :
    SatisfiesDnnAssumptions ℓ X₁ f lam mu ρ =
      SatisfiesDnnAssumptionsOn ℓ X₁ f lam mu ρ Set.univ :=
  rfl

private def jointFrobEquiv (Θ n c : Type*) [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype n] [Fintype c] :
    WithLp 2 (Θ × Matrix n c ℝ) ≃ₗᵢ[ℝ] WithLp 2 (Θ × EuclideanSpace ℝ (n × c)) :=
  LinearIsometryEquiv.withLpProdCongr 2 (.refl ℝ Θ) (matrixFrobEquiv n c)

private lemma isClarkeRegularFunAt_comp_continuousLinearEquiv {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {g : B → EReal} (e : A ≃L[ℝ] B) {a : A} :
    IsClarkeRegularFunAt (g ∘ e) a ↔ IsClarkeRegularFunAt g (e a) := by
  let E : (A × ℝ) ≃L[ℝ] (B × ℝ) := e.prodCongr (.refl ℝ ℝ)
  let EL : (A × ℝ) →L[ℝ] (B × ℝ) := E.toContinuousLinearMap
  let EL_inv : (B × ℝ) →L[ℝ] (A × ℝ) := E.symm.toContinuousLinearMap
  have hepi_pre : E ⁻¹' VariationalAnalysis.epigraph g = VariationalAnalysis.epigraph (g ∘ e) :=
    rfl
  have hfrech : ∀ (S : Set (B × ℝ)) (x : A × ℝ) (Φ : (B × ℝ) →L[ℝ] ℝ),
      Φ.comp EL ∈ VariationalAnalysis.frechetNormalCone (E ⁻¹' S) x ↔
        Φ ∈ VariationalAnalysis.frechetNormalCone S (E x) := fun S x Φ ↦ by
    rw [← VariationalAnalysis.mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone,
      ← VariationalAnalysis.mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone]
    have hchar : VariationalAnalysis.charIndicator (E ⁻¹' S) =
        VariationalAnalysis.charIndicator S ∘ E := by
      ext z; by_cases hz : E z ∈ S <;> simp [VariationalAnalysis.charIndicator_of_mem,
        VariationalAnalysis.charIndicator_of_notMem, hz]
    rw [hchar]
    exact VariationalAnalysis.mem_frechetSubdiff_comp_continuousLinearEquiv E
  have hlim : ∀ (S : Set (B × ℝ)) (x : A × ℝ) (Φ : (B × ℝ) →L[ℝ] ℝ),
      Φ.comp EL ∈ VariationalAnalysis.limitingNormalCone (E ⁻¹' S) x ↔
        Φ ∈ VariationalAnalysis.limitingNormalCone S (E x) := fun S x Φ ↦ by
    constructor
    · rintro ⟨u, η, hmem, hu, hη⟩
      let preInv := (ContinuousLinearMap.compL ℝ (B × ℝ) (A × ℝ) ℝ).flip EL_inv
      refine ⟨fun k ↦ E (u k), fun k ↦ (η k).comp EL_inv, fun k ↦ ?_,
        (E.continuous.tendsto x).comp hu, ?_⟩
      · refine (hfrech S (u k) _).mp ?_
        have hcomp : ((η k).comp EL_inv).comp EL = η k := by
          apply DFunLike.ext; intro z; simp [EL, EL_inv]
        rw [hcomp]
        exact hmem k
      · have htarget : (Φ.comp EL).comp EL_inv = Φ := by
          apply DFunLike.ext; intro z; simp [EL, EL_inv]
        simpa [preInv, htarget, Function.comp_def] using (preInv.continuous.tendsto _).comp hη
    · rintro ⟨u, η, hmem, hu, hη⟩
      let preFwd := (ContinuousLinearMap.compL ℝ (A × ℝ) (B × ℝ) ℝ).flip EL
      have hu_inv : Tendsto (fun k ↦ E.symm (u k)) atTop (𝓝 x) := by
        simpa [Function.comp_def] using (E.symm.continuous.tendsto (E x)).comp hu
      refine ⟨fun k ↦ E.symm (u k), fun k ↦ (η k).comp EL, fun k ↦ ?_,
        hu_inv, ?_⟩
      · exact (hfrech S (E.symm (u k)) (η k)).mpr (by simpa using hmem k)
      · simpa [preFwd, Function.comp_def] using (preFwd.continuous.tendsto Φ).comp hη
  simp only [isClarkeRegularFunAt_iff, Function.comp_apply,
    VariationalAnalysis.isNormallyRegularAt_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hpt : E (a, (g (e a)).toReal) = (e a, (g (e a)).toReal) := rfl
  rw [← hepi_pre, ← hpt]
  refine ⟨fun ⟨hmem, heq⟩ ↦ ⟨hmem, ?_⟩, fun ⟨hmem, heq⟩ ↦ ⟨hmem, ?_⟩⟩
  · ext Φ
    rw [← hlim _ _ Φ, ← hfrech _ _ Φ, heq]
  · ext Ψ
    have hΨ : Ψ = (Ψ.comp EL_inv).comp EL := by
      apply DFunLike.ext; intro z; simp [EL, EL_inv]
    rw [hΨ, hlim, hfrech, heq]

/-- Every `C^1` scalar function on a finite-dimensional real Hilbert space is epigraphically Clarke
regular at `x`. -/
theorem isClarkeRegularFunAt_coe_of_contDiffAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 1 g x) :
    IsClarkeRegularFunAt (fun y ↦ (g y : EReal)) x := by
  have hstrict : HasStrictFDerivAt g (fderiv ℝ g x) x := hg.hasStrictFDerivAt_fderiv one_ne_zero
  obtain ⟨K, V, hV, hlipV⟩ := hstrict.exists_lipschitzOnWith
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt g x :=
    ⟨K, VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
      ⟨V, hV, hlipV⟩⟩
  rw [isClarkeRegularFunAt_coe_iff_frechetSubdiff_eq_clarkeSubdiff hlip,
    hstrict.clarkeSubdiff_eq_singleton]
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)
  · exact (VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ x).trans_eq
      (VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hg)
  · have hzero : fderiv ℝ g x - fderiv ℝ g x ∈
        VariationalAnalysis.frechetSubdiff (fun _ : H ↦ ((0 : ℝ) : EReal)) x := by
      rw [sub_self]
      exact VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
        EReal.zero_ne_bot EReal.zero_ne_top (Eventually.of_forall fun _ ↦ le_rfl)
    have hmem := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
      hstrict.hasFDerivAt).mpr hzero
    have h0g : (fun y : H ↦ ((0 : ℝ) : EReal) + (g y : EReal)) = fun y ↦ (g y : EReal) := by
      ext y; simp
    rwa [h0g] at hmem

/-- Real-analytic verification criterion for `SatisfiesDnnAssumptions`: if `ℓ`,
`concatNuclearFun X₁`, and `f` are globally real-analytic and `f` is globally Lipschitz with
constant at most `ρ > 0`, then `SatisfiesDnnAssumptions ℓ X₁ f lam mu ρ` holds globally. -/
theorem satisfiesDnnAssumptions_of_analyticOnNhd {Θ n m c : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] {ℓ : Matrix n c ℝ → ℝ} {X₁ : Matrix n m ℝ}
    {f : Θ → Matrix n c ℝ} {lam mu ρ : ℝ} {Kf : ℝ≥0}
    (hℓ : AnalyticOnNhd ℝ ℓ Set.univ)
    (hX₁ : AnalyticOnNhd ℝ (concatNuclearFun (c := c) X₁) Set.univ)
    (hf : AnalyticOnNhd ℝ f Set.univ)
    (hf_lip : LipschitzWith Kf f)
    (hρ_pos : 0 < ρ) (hKf_le : (Kf : ℝ) ≤ ρ) :
    SatisfiesDnnAssumptions ℓ X₁ f lam mu ρ := by
  have hℒ_an : AnalyticOnNhd ℝ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu) Set.univ := by
    intro u _
    have hfst : AnalyticAt ℝ (WithLp.fstL 2 ℝ Θ (Matrix n c ℝ)) u :=
      (WithLp.fstL 2 ℝ Θ (Matrix n c ℝ)).analyticAt u
    have hsnd : AnalyticAt ℝ (WithLp.sndL 2 ℝ Θ (Matrix n c ℝ)) u :=
      (WithLp.sndL 2 ℝ Θ (Matrix n c ℝ)).analyticAt u
    have hf_u : AnalyticAt ℝ (fun w : WithLp 2 (Θ × Matrix n c ℝ) ↦ f w.fst) u :=
      AnalyticAt.comp (hf u.fst (mem_univ _)) hfst
    have h1 : AnalyticAt ℝ (fun w : WithLp 2 (Θ × Matrix n c ℝ) ↦ ℓ (f w.fst)) u :=
      AnalyticAt.comp (hℓ (f u.fst) (mem_univ _)) hf_u
    have h2 : AnalyticAt ℝ (fun w : WithLp 2 (Θ × Matrix n c ℝ) ↦
        lam * concatNuclearFun X₁ w.snd) u :=
      analyticAt_const.mul (AnalyticAt.comp (g := concatNuclearFun (c := c) X₁)
        (hX₁ u.snd (mem_univ _)) hsnd)
    have hdiff : AnalyticAt ℝ (fun w : WithLp 2 (Θ × Matrix n c ℝ) ↦ f w.fst - w.snd) u :=
      hf_u.sub hsnd
    have hsq : AnalyticAt ℝ (fun w : WithLp 2 (Θ × Matrix n c ℝ) ↦ ‖f w.fst - w.snd‖ ^ 2) u := by
      have heq : (fun w : WithLp 2 (Θ × Matrix n c ℝ) ↦ ‖f w.fst - w.snd‖ ^ 2) =
          fun w ↦ ∑ i : n, ∑ j : c,
            (matrixEntryCLM n c i j (f w.fst - w.snd)) ^ 2 := by
        ext w
        rw [← Matrix.frobeniusBilin_self_eq_norm_sq]
        simp only [Matrix.frobeniusBilin_apply, matrixEntryCLM_apply, sq]
      rw [heq]
      exact analyticAt_finset_sum Finset.univ fun i _ ↦
        analyticAt_finset_sum Finset.univ fun j _ ↦
          (AnalyticAt.comp ((matrixEntryCLM n c i j).analyticAt _) hdiff).pow 2
    exact (h1.add h2).add (analyticAt_const.mul hsq)
  let J := (jointFrobEquiv Θ n c).toContinuousLinearEquiv
  have hJ_an : AnalyticOnNhd ℝ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu ∘ J.symm) Set.univ :=
    fun v _ ↦ AnalyticAt.comp (hℒ_an (J.symm v) (mem_univ _))
      (J.symm.toContinuousLinearMap.analyticAt v)
  have hJ_cd : ContDiff ℝ 1 (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu ∘ J.symm) := hJ_an.contDiff
  have hkl_H := VariationalAnalysis.isSubdiffKLFun_of_analyticOnNhd hJ_an
  have hkl : VariationalAnalysis.IsSubdiffKLFun
      (fun w ↦ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu w : EReal)) := by
    have hpull := (VariationalAnalysis.isSubdiffKLFun_comp_continuousLinearEquiv J).mpr hkl_H
    convert hpull using 1
    ext w
    simp [Function.comp_apply]
  have hlip_univ : LipschitzOnWith Kf f Set.univ := hf_lip.lipschitzOnWith
  refine ⟨hℓ.contDiff, fun u _ ↦ ?_, hkl, fun _ ↦ ⟨Kf, Set.univ, univ_mem, hlip_univ⟩,
    hρ_pos, fun _ _ hM ↦
      (VariationalAnalysis.norm_le_of_mem_clarkeJacobian univ_mem hlip_univ hM).trans hKf_le⟩
  have hreg_H := isClarkeRegularFunAt_coe_of_contDiffAt (x := J u) hJ_cd.contDiffAt
  have hpull := (isClarkeRegularFunAt_comp_continuousLinearEquiv
    (g := fun v ↦ ((dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu (J.symm v) : ℝ) : EReal)) J (a := u)).mpr
    hreg_H
  convert hpull using 1
  ext w
  simp [Function.comp_apply]

/-- Alternating minimization iterate predicate for the quadratic-penalty DNN model: initialized at
`ξ 0 = 0`, Step 1 produces a Clarke stationary point `θ (k + 1)` of `dnnThetaSubproblem` no worse
than `θ k`, and Step 2 computes the exact global minimizer `ξ (k + 1)` of `dnnXiSubproblem`. -/
def IsDnnAltMinSeq {Θ n m c : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    (ℓ : Matrix n c ℝ → ℝ) (X₁ : Matrix n m ℝ) (f : Θ → Matrix n c ℝ) (lam mu : ℝ)
    (θ : ℕ → Θ) (ξ : ℕ → Matrix n c ℝ) : Prop :=
  ξ 0 = 0 ∧
    (∀ k : ℕ, dnnThetaSubproblem (ℓ ∘ f) f mu (ξ k) (θ (k + 1)) ≤
      dnnThetaSubproblem (ℓ ∘ f) f mu (ξ k) (θ k)) ∧
    (∀ k : ℕ, (0 : Θ →L[ℝ] ℝ) ∈
      VariationalAnalysis.clarkeSubdiff (dnnThetaSubproblem (ℓ ∘ f) f mu (ξ k)) (θ (k + 1))) ∧
    ∀ k : ℕ, IsMinOn (dnnXiSubproblem X₁ lam mu (f (θ (k + 1)))) Set.univ (ξ (k + 1))

/-- Definitional expansion of `IsDnnAltMinSeq`. -/
theorem isDnnAltMinSeq_def {Θ n m c : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    (ℓ : Matrix n c ℝ → ℝ) (X₁ : Matrix n m ℝ) (f : Θ → Matrix n c ℝ)
    (lam mu : ℝ) (θ : ℕ → Θ) (ξ : ℕ → Matrix n c ℝ) :
    IsDnnAltMinSeq ℓ X₁ f lam mu θ ξ =
      (ξ 0 = 0 ∧
        (∀ k : ℕ, dnnThetaSubproblem (ℓ ∘ f) f mu (ξ k) (θ (k + 1)) ≤
          dnnThetaSubproblem (ℓ ∘ f) f mu (ξ k) (θ k)) ∧
        (∀ k : ℕ, (0 : Θ →L[ℝ] ℝ) ∈
          VariationalAnalysis.clarkeSubdiff (dnnThetaSubproblem (ℓ ∘ f) f mu (ξ k)) (θ (k + 1))) ∧
        ∀ k : ℕ, IsMinOn (dnnXiSubproblem X₁ lam mu (f (θ (k + 1)))) Set.univ (ξ (k + 1))) :=
  rfl

/-- Logical characterization of `IsDnnAltMinSeq`. -/
@[simp, grind =]
theorem isDnnAltMinSeq_iff {Θ n m c : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    {ℓ : Matrix n c ℝ → ℝ} {X₁ : Matrix n m ℝ} {f : Θ → Matrix n c ℝ}
    {lam mu : ℝ} {θ : ℕ → Θ} {ξ : ℕ → Matrix n c ℝ} :
    IsDnnAltMinSeq ℓ X₁ f lam mu θ ξ ↔
      ξ 0 = 0 ∧
        (∀ k : ℕ, dnnThetaSubproblem (ℓ ∘ f) f mu (ξ k) (θ (k + 1)) ≤
          dnnThetaSubproblem (ℓ ∘ f) f mu (ξ k) (θ k)) ∧
        (∀ k : ℕ, (0 : Θ →L[ℝ] ℝ) ∈
          VariationalAnalysis.clarkeSubdiff (dnnThetaSubproblem (ℓ ∘ f) f mu (ξ k)) (θ (k + 1))) ∧
        ∀ k : ℕ, IsMinOn (dnnXiSubproblem X₁ lam mu (f (θ (k + 1)))) Set.univ (ξ (k + 1)) :=
  Iff.rfl

/-- Exact global minimizers of both subproblems automatically satisfy `IsDnnAltMinSeq`. -/
theorem isDnnAltMinSeq_of_isMinOn {Θ n m c : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    {ℓ : Matrix n c ℝ → ℝ} {X₁ : Matrix n m ℝ} {f : Θ → Matrix n c ℝ} {lam mu : ℝ}
    {θ : ℕ → Θ} {ξ : ℕ → Matrix n c ℝ} (hξ0 : ξ 0 = 0)
    (hθ_min : ∀ k : ℕ, IsMinOn (dnnThetaSubproblem (ℓ ∘ f) f mu (ξ k)) Set.univ (θ (k + 1)))
    (hξ_min : ∀ k : ℕ, IsMinOn (dnnXiSubproblem X₁ lam mu (f (θ (k + 1)))) Set.univ (ξ (k + 1))) :
    IsDnnAltMinSeq ℓ X₁ f lam mu θ ξ :=
  ⟨hξ0, fun k ↦ hθ_min k (mem_univ (θ k)),
    fun k ↦ VariationalAnalysis.zero_mem_clarkeSubdiff_of_isLocalMin
      ((hθ_min k).isLocalMin univ_mem),
    hξ_min⟩

/-- Sufficient decrease inequality for alternating minimization iterates:
`ℒ(θ^{k+1}, ξ^{k+1}) + (mu / 2) * ‖ξ^k - ξ^{k+1}‖_F^2 ≤ ℒ(θ^k, ξ^k)`. -/
theorem dnnAltMin_sufficient_decrease {Θ n m c : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    {ℓ : Matrix n c ℝ → ℝ} {X₁ : Matrix n m ℝ} {f : Θ → Matrix n c ℝ} {lam mu : ℝ}
    {θ : ℕ → Θ} {ξ : ℕ → Matrix n c ℝ}
    (hlam : 0 ≤ lam) (hseq : IsDnnAltMinSeq ℓ X₁ f lam mu θ ξ) (k : ℕ) :
    dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu (WithLp.toLp 2 (θ (k + 1), ξ (k + 1))) +
      (mu / 2) * ‖ξ k - ξ (k + 1)‖ ^ 2 ≤
      dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu (WithLp.toLp 2 (θ k, ξ k)) := by
  have h1 := hseq.2.1 k
  have h2 := dnnXiSubproblem_add_quad_le_of_isMinOn hlam (hseq.2.2.2 k) (ξ k)
  rw [dnnPenaltyObj_toLp_eq_add_dnnXiSubproblem,
    dnnPenaltyObj_toLp_eq_dnnThetaSubproblem_add (ℓ ∘ f) X₁ f lam mu (θ k) (ξ k)]
  have hmid : (ℓ ∘ f) (θ (k + 1)) + dnnXiSubproblem X₁ lam mu (f (θ (k + 1))) (ξ k) =
      dnnThetaSubproblem (ℓ ∘ f) f mu (ξ k) (θ (k + 1)) + lam * concatNuclearFun X₁ (ξ k) := by
    rw [dnnXiSubproblem_def, dnnThetaSubproblem_def]
    ring
  linarith

private def frobPairingCLM {n c : Type*} [Fintype n] [Fintype c] (G : Matrix n c ℝ) :=
  mkNormedCLM (M := Matrix n c ℝ) (N := ℝ)
    (fun Δ ↦ ⟪matrixFrobEquiv n c G, matrixFrobEquiv n c Δ⟫_ℝ)
    (fun Δ₁ Δ₂ ↦ by rw [map_add, inner_add_right])
    (fun r Δ ↦ by rw [map_smul, real_inner_smul_right, smul_eq_mul])
    (((innerSL ℝ (matrixFrobEquiv n c G)).continuous).comp (matrixFrobEquiv n c).continuous)

private lemma frobPairingCLM_apply {n c : Type*} [Fintype n] [Fintype c]
    (G Δ : Matrix n c ℝ) :
    frobPairingCLM G Δ = ⟪G, Δ⟫_ℝ := by
  change ⟪matrixFrobEquiv n c G, matrixFrobEquiv n c Δ⟫_ℝ = ⟪G, Δ⟫_ℝ
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    change Δ i j * G i j = G i j * Δ i j
    exact mul_comm _ _

private lemma norm_frobPairingCLM {n c : Type*} [Fintype n] [Fintype c] (G : Matrix n c ℝ) :
    ‖frobPairingCLM G‖ = ‖G‖ := by
  let e := matrixFrobEquiv n c
  refine le_antisymm ?_ ?_
  · refine (frobPairingCLM G).opNorm_le_bound (norm_nonneg G) fun Δ ↦ ?_
    calc ‖frobPairingCLM G Δ‖ = ‖(innerSL ℝ (e G)) (e Δ)‖ := rfl
      _ ≤ ‖innerSL ℝ (e G)‖ * ‖e Δ‖ := (innerSL ℝ (e G)).le_opNorm (e Δ)
      _ = ‖G‖ * ‖Δ‖ := by rw [innerSL_apply_norm, e.norm_map, e.norm_map]
  · by_cases hG : G = 0
    · rw [hG, norm_zero]
      have h0 : frobPairingCLM (0 : Matrix n c ℝ) = 0 := by
        apply DFunLike.ext; intro Δ
        change ⟪e 0, e Δ⟫_ℝ = 0
        rw [map_zero, inner_zero_left]
      rw [h0, norm_zero]
    · have hpos : 0 < ‖G‖ := norm_pos_iff.mpr hG
      have hself : frobPairingCLM G G = ‖G‖ ^ 2 := by
        change ⟪e G, e G⟫_ℝ = ‖G‖ ^ 2
        rw [real_inner_self_eq_norm_sq, e.norm_map]
      have hle := (frobPairingCLM G).le_opNorm G
      have hval : ‖frobPairingCLM G G‖ = ‖G‖ * ‖G‖ := by
        rw [hself, Real.norm_of_nonneg (sq_nonneg _), sq]
      exact le_of_mul_le_mul_right (hval ▸ hle) hpos

private lemma hasFDerivAt_zero_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E → ℝ} {u₀ : E} (h0 : B u₀ = 0)
    (hbd : ∀ ε > 0, ∀ᶠ u in 𝓝 u₀, |B u| ≤ ε * ‖u - u₀‖) :
    HasFDerivAt B (0 : E →L[ℝ] ℝ) u₀ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [hbd ε hε] with u hu
  simpa [h0, Real.norm_eq_abs] using hu

/-- Vanishing Fréchet derivative of the nonsmooth bilinear cross-term
`u ↦ mu * ⟪f u.fst - f θ₀, u.snd - ξ₀⟫_ℝ` at `u₀ = WithLp.toLp 2 (θ₀, ξ₀)` whenever `f` is locally
Lipschitz at `θ₀`. -/
theorem hasFDerivAt_bilinear_cross_zero {Θ F : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : Θ → F} {θ₀ : Θ} (ξ₀ : F)
    (mu : ℝ) {K : ℝ≥0} {V : Set Θ} (hV : V ∈ 𝓝 θ₀) (hlip : LipschitzOnWith K f V) :
    HasFDerivAt (fun u : WithLp 2 (Θ × F) ↦ mu * ⟪f u.fst - f θ₀, u.snd - ξ₀⟫_ℝ)
      (0 : WithLp 2 (Θ × F) →L[ℝ] ℝ) (WithLp.toLp 2 (θ₀, ξ₀)) := by
  let u₀ : WithLp 2 (Θ × F) := WithLp.toLp 2 (θ₀, ξ₀)
  refine hasFDerivAt_zero_of_bound (E := WithLp 2 (Θ × F)) (by simp) fun ε hε ↦ ?_
  by_cases hmu0 : mu = 0
  · subst hmu0
    exact Eventually.of_forall fun _ ↦ by simp only [zero_mul, abs_zero]; positivity
  have hC_pos : 0 < |mu| * ((K : ℝ) + 1) := mul_pos (abs_pos.mpr hmu0) (by positivity)
  have hV_pre : {u : WithLp 2 (Θ × F) | u.fst ∈ V} ∈ 𝓝 u₀ :=
    (WithLp.fstL 2 ℝ Θ F).continuous.continuousAt.preimage_mem_nhds hV
  filter_upwards [hV_pre, Metric.ball_mem_nhds u₀ (div_pos hε hC_pos)] with u huV hub
  have hθ₀V : θ₀ ∈ V := mem_of_mem_nhds hV
  have hf_lip : ‖f u.fst - f θ₀‖ ≤ (K : ℝ) * ‖u.fst - θ₀‖ := by
    simpa only [dist_eq_norm] using hlip.dist_le_mul u.fst huV θ₀ hθ₀V
  have hfst_le : ‖u.fst - θ₀‖ ≤ ‖u - u₀‖ := by simpa [u₀] using WithLp.norm_fst_le Θ (u - u₀)
  have hsnd_le : ‖u.snd - ξ₀‖ ≤ ‖u - u₀‖ := by simpa [u₀] using WithLp.norm_snd_le Θ (u - u₀)
  have hdist_lt : ‖u - u₀‖ ≤ ε / (|mu| * ((K : ℝ) + 1)) :=
    (dist_eq_norm u u₀).symm.trans_le (Metric.mem_ball.mp hub).le
  rw [abs_mul]
  calc |mu| * |⟪f u.fst - f θ₀, u.snd - ξ₀⟫_ℝ|
      ≤ |mu| * (‖f u.fst - f θ₀‖ * ‖u.snd - ξ₀‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg mu)
    _ ≤ |mu| * (((K : ℝ) * ‖u - u₀‖) * ‖u - u₀‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hf_lip.trans (mul_le_mul_of_nonneg_left hfst_le K.coe_nonneg)) hsnd_le
            (norm_nonneg _) (mul_nonneg K.coe_nonneg (norm_nonneg _))) (abs_nonneg mu)
    _ ≤ (|mu| * ((K : ℝ) + 1) * ‖u - u₀‖) * ‖u - u₀‖ := by
        have hnn : 0 ≤ |mu| * (‖u - u₀‖ * ‖u - u₀‖) := by positivity
        nlinarith
    _ ≤ (|mu| * ((K : ℝ) + 1) * (ε / (|mu| * ((K : ℝ) + 1)))) * ‖u - u₀‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdist_lt hC_pos.le) (norm_nonneg _)
    _ = ε * ‖u - u₀‖ := by rw [mul_div_cancel₀ _ hC_pos.ne']

private lemma hasFDerivAt_bilinear_cross_zero_matrix {Θ n c : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [Fintype n] [Fintype c] {f : Θ → Matrix n c ℝ} {θ₀ : Θ}
    (ξ₀ : Matrix n c ℝ) (mu : ℝ) {K : ℝ≥0} {V : Set Θ}
    (hV : V ∈ 𝓝 θ₀) (hlip : LipschitzOnWith K f V) :
    HasFDerivAt (fun u : WithLp 2 (Θ × Matrix n c ℝ) ↦ -mu * ⟪f u.fst - f θ₀, u.snd - ξ₀⟫_ℝ)
      (mkNormedCLM (fun _ ↦ 0) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) continuous_const)
      (WithLp.toLp 2 (θ₀, ξ₀)) := by
  let e := matrixFrobEquiv n c
  let J := (jointFrobEquiv Θ n c).toContinuousLinearEquiv
  have he_lip : LipschitzOnWith (1 * K) (e ∘ f) V := e.lipschitzWith.comp_lipschitzOnWith hlip
  have hE := hasFDerivAt_bilinear_cross_zero (e ξ₀) (-mu) hV he_lip
  have hcomp := hE.comp (WithLp.toLp 2 (θ₀, ξ₀))
    (mkNormedCLM (M := WithLp 2 (Θ × Matrix n c ℝ))
      (N := WithLp 2 (Θ × EuclideanSpace ℝ (n × c))) J (map_add J) (map_smul J)
      J.continuous).hasFDerivAt
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_fderiv ?_
  · change -mu * ⟪f u.fst - f θ₀, u.snd - ξ₀⟫_ℝ =
      -mu * ⟪e (f u.fst) - e (f θ₀), e u.snd - e ξ₀⟫_ℝ
    rw [← map_sub, ← map_sub, ← frobPairingCLM_apply]
    rfl
  · apply DFunLike.ext; intro w; simp [mkNormedCLM]

private lemma isLocallyLipschitzAt_comp_lipschitzOnWith {E : Type*} {F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {G : E → F} {h : F → ℝ} {KG : ℝ≥0} {V : Set E} {x : E}
    (hV : V ∈ 𝓝 x) (hG : LipschitzOnWith KG G V)
    (hh : VariationalAnalysis.IsLocallyLipschitzAt h (G x)) :
    VariationalAnalysis.IsLocallyLipschitzAt (h ∘ G) x := by
  obtain ⟨Kh, hKh_nn, U, hU, hlipU⟩ := hh
  have hpre : G ⁻¹' U ∈ 𝓝 x := (hG.continuousOn.continuousAt hV).preimage_mem_nhds hU
  refine ⟨Kh * (KG : ℝ), mul_nonneg hKh_nn KG.coe_nonneg, V ∩ G ⁻¹' U,
    Filter.inter_mem hV hpre, fun y hy z hz ↦ ?_⟩
  have h1 : |h (G y) - h (G z)| ≤ Kh * ‖G y - G z‖ := hlipU (G y) hy.2 (G z) hz.2
  have h2 : ‖G y - G z‖ ≤ (KG : ℝ) * ‖y - z‖ := by
    simpa only [dist_eq_norm] using hG.dist_le_mul y hy.1 z hz.1
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 hKh_nn).trans_eq (mul_assoc _ _ _).symm)

private lemma isLocallyLipschitzAt_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : E → ℝ} {x : E} (hh : ContDiffAt ℝ 1 h x) :
    VariationalAnalysis.IsLocallyLipschitzAt h x := by
  obtain ⟨K, U, hU, hlip⟩ := (hh.hasStrictFDerivAt_fderiv one_ne_zero).exists_lipschitzOnWith
  exact ⟨K, VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
    ⟨U, hU, hlip⟩⟩

private lemma isLocallyLipschitzAt_dnnPenaltyObj {Θ n m c : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    {ℓ : Matrix n c ℝ → ℝ} (X₁ : Matrix n m ℝ) {f : Θ → Matrix n c ℝ} (lam mu : ℝ)
    (u : WithLp 2 (Θ × Matrix n c ℝ)) (hℓ : ContDiff ℝ 1 ℓ) {Kf : ℝ≥0} {V : Set Θ}
    (hV : V ∈ 𝓝 u.fst) (hf : LipschitzOnWith Kf f V) :
    VariationalAnalysis.IsLocallyLipschitzAt (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu) u := by
  have hfst_lip : LipschitzOnWith 1 (WithLp.fst : WithLp 2 (Θ × Matrix n c ℝ) → Θ) Set.univ := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    simpa [dist_eq_norm] using WithLp.norm_fst_le Θ (x - y)
  have hsnd_lip : LipschitzOnWith 1
      (WithLp.snd : WithLp 2 (Θ × Matrix n c ℝ) → Matrix n c ℝ) Set.univ := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    simpa [dist_eq_norm] using WithLp.norm_snd_le Θ (x - y)
  have hV_u : {w : WithLp 2 (Θ × Matrix n c ℝ) | w.fst ∈ V} ∈ 𝓝 u :=
    (WithLp.fstL 2 ℝ Θ (Matrix n c ℝ)).continuous.continuousAt.preimage_mem_nhds hV
  have hf_fst : LipschitzOnWith (Kf * 1)
      (fun w : WithLp 2 (Θ × Matrix n c ℝ) ↦ f w.fst) {w | w.fst ∈ V} :=
    hf.comp (hfst_lip.mono (subset_univ _)) fun _ hw ↦ hw
  have h1 : VariationalAnalysis.IsLocallyLipschitzAt
      (fun w : WithLp 2 (Θ × Matrix n c ℝ) ↦ ℓ (f w.fst)) u :=
    isLocallyLipschitzAt_comp_lipschitzOnWith (h := ℓ) hV_u hf_fst
      (isLocallyLipschitzAt_of_contDiffAt hℓ.contDiffAt)
  have h_nuc : VariationalAnalysis.IsLocallyLipschitzAt (concatNuclearFun (c := c) X₁) u.snd :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
      (convexOn_concatNuclearFun X₁) (continuous_concatNuclearFun X₁).continuousAt
  have h2_base : VariationalAnalysis.IsLocallyLipschitzAt
      (concatNuclearFun (c := c) X₁ ∘ WithLp.snd) u :=
    isLocallyLipschitzAt_comp_lipschitzOnWith (h := concatNuclearFun (c := c) X₁)
      univ_mem hsnd_lip h_nuc
  have h2 : VariationalAnalysis.IsLocallyLipschitzAt
      (fun w : WithLp 2 (Θ × Matrix n c ℝ) ↦ lam * concatNuclearFun X₁ w.snd) u := by
    obtain ⟨K₂, hK₂_nn, U₂, hU₂, hlip₂⟩ := h2_base
    refine ⟨|lam| * K₂, mul_nonneg (abs_nonneg lam) hK₂_nn, U₂, hU₂, fun x hx y hy ↦ ?_⟩
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlip₂ x hx y hy) (abs_nonneg lam)
  have hsub_lip : LipschitzOnWith (Kf * 1 + 1)
      (fun w : WithLp 2 (Θ × Matrix n c ℝ) ↦ f w.fst - w.snd) {w | w.fst ∈ V} := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have ha : ‖f x.fst - f y.fst‖ ≤ (Kf * 1 : ℝ≥0) * ‖x - y‖ := by
      simpa [dist_eq_norm] using hf_fst.dist_le_mul x hx y hy
    have hb : ‖x.snd - y.snd‖ ≤ ‖x - y‖ := WithLp.norm_snd_le Θ (x - y)
    rw [dist_eq_norm, dist_eq_norm, show (f x.fst - x.snd) - (f y.fst - y.snd) =
      (f x.fst - f y.fst) - (x.snd - y.snd) by abel]
    calc ‖(f x.fst - f y.fst) - (x.snd - y.snd)‖
        ≤ ‖f x.fst - f y.fst‖ + ‖x.snd - y.snd‖ := norm_sub_le _ _
      _ ≤ (Kf * 1 : ℝ≥0) * ‖x - y‖ + ‖x - y‖ := add_le_add ha hb
      _ = ((Kf * 1 + 1 : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring
  have hsq_cd : ContDiff ℝ 1 (fun Z : Matrix n c ℝ ↦ (mu / 2) * ‖Z‖ ^ 2) := by
    have heq : (fun Z : Matrix n c ℝ ↦ (mu / 2) * ‖Z‖ ^ 2) =
        fun Z ↦ (mu / 2) * ∑ i : n, ∑ j : c, (matrixEntryCLM n c i j Z) ^ 2 := by
      ext Z
      rw [← Matrix.frobeniusBilin_self_eq_norm_sq]
      simp only [Matrix.frobeniusBilin_apply, matrixEntryCLM_apply, sq]
    rw [heq]
    exact contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (matrixEntryCLM n c i j).contDiff.pow 2)
  have h3 : VariationalAnalysis.IsLocallyLipschitzAt
      (fun w : WithLp 2 (Θ × Matrix n c ℝ) ↦ (mu / 2) * ‖f w.fst - w.snd‖ ^ 2) u :=
    isLocallyLipschitzAt_comp_lipschitzOnWith (h := fun Z : Matrix n c ℝ ↦ (mu / 2) * ‖Z‖ ^ 2)
      hV_u hsub_lip (isLocallyLipschitzAt_of_contDiffAt hsq_cd.contDiffAt)
  exact (h1.add h2).add h3

private lemma mem_frechetSubdiff_slice_of_clarkeRegular
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {g : WithLp 2 (H₁ × H₂) → ℝ} {φ : H₁ → ℝ} {x₀ : H₁} {y₀ : H₂} {c₀ : ℝ}
    (hslice : ∀ x : H₁, g (WithLp.toLp 2 (x, y₀)) = φ x + c₀)
    (hg_lip : VariationalAnalysis.IsLocallyLipschitzAt g (WithLp.toLp 2 (x₀, y₀)))
    (hg_reg : IsClarkeRegularFunAt (fun w ↦ (g w : EReal)) (WithLp.toLp 2 (x₀, y₀)))
    {w₁ : H₁ →L[ℝ] ℝ} (hw₁ : w₁ ∈ VariationalAnalysis.clarkeSubdiff φ x₀) :
    w₁ ∈ VariationalAnalysis.frechetSubdiff (fun x ↦ (φ x : EReal)) x₀ := by
  let u₀ : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (x₀, y₀)
  have ⟨K, hK⟩ := hg_lip
  have hdir_le : ∀ v : H₁,
      VariationalAnalysis.clarkeDirDeriv φ x₀ v ≤
        VariationalAnalysis.clarkeDirDeriv g u₀ (WithLp.toLp 2 (v, 0)) := fun v ↦ by
    let emb : H₁ × ℝ → WithLp 2 (H₁ × H₂) × ℝ := fun p ↦ (WithLp.toLp 2 (p.1, y₀), p.2)
    have hemb_lim : Tendsto emb (𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 u₀ ×ˢ 𝓝[>] (0 : ℝ)) := by
      rw [tendsto_prod_iff']
      refine ⟨?_, tendsto_snd⟩
      have hc : Continuous (fun x : H₁ ↦ WithLp.toLp 2 (x, y₀)) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.continuous.comp
          (continuous_id.prodMk continuous_const)
      exact (hc.tendsto x₀).comp tendsto_fst
    have hquot : (fun p : H₁ × ℝ ↦ (((φ (p.1 + p.2 • v) - φ p.1) / p.2 : ℝ) : EReal)) =
        fun p : H₁ × ℝ ↦ (((g ((emb p).1 + (emb p).2 • WithLp.toLp 2 (v, 0)) -
          g (emb p).1) / (emb p).2 : ℝ) : EReal) := by
      ext ⟨x, t⟩
      have hpt : emb (x, t) = (WithLp.toLp 2 (x, y₀), t) := rfl
      have hadd : WithLp.toLp 2 (x, y₀) + t • WithLp.toLp 2 (v, (0 : H₂)) =
          WithLp.toLp 2 (x + t • v, y₀) := by
        apply WithLp.ofLp_injective 2
        ext <;> simp
      rw [hpt]
      dsimp only
      rw [hadd, hslice (x + t • v), hslice x, add_sub_add_right_eq_sub]
    rw [VariationalAnalysis.clarkeDirDeriv_def, VariationalAnalysis.clarkeDirDeriv_def, hquot,
      Filter.limsup_eq, Filter.limsup_eq]
    exact sInf_le_sInf fun _ ha ↦ hemb_lim.eventually ha
  let inlLin : H₁ →ₗ[ℝ] WithLp 2 (H₁ × H₂) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toLinearMap).comp (.inl ℝ H₁ H₂)
  let S : Submodule ℝ (WithLp 2 (H₁ × H₂)) := LinearMap.range inlLin
  let fstLin : WithLp 2 (H₁ × H₂) →ₗ[ℝ] H₁ := (WithLp.fstL 2 ℝ H₁ H₂).toLinearMap
  let f₀ : WithLp 2 (H₁ × H₂) →ₗ.[ℝ] ℝ :=
    { domain := S
      toFun := w₁.toLinearMap.comp (fstLin.comp S.subtype) }
  let p : WithLp 2 (H₁ × H₂) → ℝ := fun d ↦ (VariationalAnalysis.clarkeDirDeriv g u₀ d).toReal
  have hf₀_le : ∀ d : S, f₀ d ≤ p d := by
    rintro ⟨d, v, rfl⟩
    change w₁ v ≤ (VariationalAnalysis.clarkeDirDeriv g u₀ (WithLp.toLp 2 (v, 0))).toReal
    exact EReal.coe_le_coe_iff.mp
      (((hw₁ v).trans (hdir_le v)).trans_eq (hK.coe_toReal_clarkeDirDeriv _).symm)
  have hp_smul : ∀ (c : ℝ), 0 < c → ∀ d, p (c • d) = c * p d := fun c hc d ↦ by
    dsimp only [p]
    have hcoe : ((VariationalAnalysis.clarkeDirDeriv g u₀ d).toReal : EReal) =
        VariationalAnalysis.clarkeDirDeriv g u₀ d := hK.coe_toReal_clarkeDirDeriv d
    have h1 := VariationalAnalysis.clarkeDirDeriv_smul_right_of_pos g u₀ d hc
    rw [← hcoe, ← EReal.coe_mul] at h1
    rw [h1, EReal.toReal_coe]
  obtain ⟨ζ_lin, hζ_ext, hζ_le⟩ := exists_extension_of_le_sublinear f₀ p hp_smul
    (fun d₁ d₂ ↦ hK.toReal_clarkeDirDeriv_add_le d₁ d₂) hf₀_le
  let ζ : WithLp 2 (H₁ × H₂) →L[ℝ] ℝ := ζ_lin.mkContinuous K fun d ↦ by
    rw [Real.norm_eq_abs, abs_le]
    have hbd : ∀ z, ζ_lin z ≤ K * ‖z‖ := fun z ↦
      (hζ_le z).trans ((le_abs_self _).trans (hK.abs_toReal_clarkeDirDeriv_le z))
    have hneg := hbd (-d)
    rw [map_neg, norm_neg] at hneg
    exact ⟨by linarith, hbd d⟩
  have hζ_cl : ζ ∈ VariationalAnalysis.clarkeSubdiff g u₀ := fun d ↦ by
    rw [← show ((VariationalAnalysis.clarkeDirDeriv g u₀ d).toReal : EReal) =
        VariationalAnalysis.clarkeDirDeriv g u₀ d from hK.coe_toReal_clarkeDirDeriv d,
      EReal.coe_le_coe_iff]
    exact hζ_le d
  have hζ_fr : ζ ∈ VariationalAnalysis.frechetSubdiff (fun w ↦ (g w : EReal)) u₀ := by
    rwa [(isClarkeRegularFunAt_coe_iff_frechetSubdiff_eq_clarkeSubdiff hg_lip).mp hg_reg]
  have hζ_inl : ∀ v : H₁, ζ (WithLp.toLp 2 (v, 0)) = w₁ v := fun v ↦ by
    simpa [ζ, f₀, inlLin, fstLin] using hζ_ext ⟨inlLin v, ⟨v, rfl⟩⟩
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  have hcont_slice : ContinuousAt (fun x : H₁ ↦ WithLp.toLp 2 (x, y₀)) x₀ :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousAt
  filter_upwards [hcont_slice.eventually (hζ_fr.2.2 ε hε)] with x hx
  have hsub : WithLp.toLp 2 (x, y₀) - u₀ = WithLp.toLp 2 (x - x₀, (0 : H₂)) := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [u₀]
  have hnorm : ‖WithLp.toLp 2 (x - x₀, (0 : H₂))‖ = ‖x - x₀‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  rw [hsub, hnorm, hζ_inl (x - x₀)] at hx
  dsimp only [u₀] at hx ⊢
  rw [EReal.toReal_coe, hslice x₀, hslice x, EReal.coe_le_coe_iff] at hx
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
  linarith

private lemma exists_clarkeSubdiff_shift {Θ F : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {ℓ : F → ℝ} {f : Θ → F} {mu ρ : ℝ} {θ₁ : Θ} {ξ₀ ξ₁ : F} {Kf : ℝ≥0} {V : Set Θ}
    (hℓ : ContDiff ℝ 1 ℓ) (hV : V ∈ 𝓝 θ₁) (hlipV : LipschitzOnWith Kf f V)
    (hρ_bd : ∀ J ∈ VariationalAnalysis.clarkeJacobian f θ₁, ‖J‖ ≤ ρ)
    (pair : F →ₗ[ℝ] F →L[ℝ] ℝ)
    (hpair_norm : ∀ z : F, ‖pair z‖ = ‖z‖)
    (hsq_strict : ∀ z₀ : F, HasStrictFDerivAt (fun z : F ↦ (mu / 2) * ‖z - z₀‖ ^ 2)
      (pair (mu • (f θ₁ - z₀))) (f θ₁))
    (h0_cl : (0 : Θ →L[ℝ] ℝ) ∈ VariationalAnalysis.clarkeSubdiff
      (fun θ ↦ ℓ (f θ) + (mu / 2) * ‖f θ - ξ₀‖ ^ 2) θ₁) :
    ∃ wθ ∈ VariationalAnalysis.clarkeSubdiff
      (fun θ ↦ ℓ (f θ) + (mu / 2) * ‖f θ - ξ₁‖ ^ 2) θ₁,
      ‖wθ‖ ≤ |mu| * ρ * ‖ξ₀ - ξ₁‖ := by
  let Φ : F → F → ℝ := fun z₀ z ↦ ℓ z + (mu / 2) * ‖z - z₀‖ ^ 2
  have hΦ_strict : ∀ z₀ : F,
      HasStrictFDerivAt (Φ z₀) (fderiv ℝ ℓ (f θ₁) + pair (mu • (f θ₁ - z₀))) (f θ₁) :=
    fun z₀ ↦ (hℓ.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero).add (hsq_strict z₀)
  have h0_mem : (0 : Θ →L[ℝ] ℝ) ∈
      (fun M : Θ →L[ℝ] F ↦ (fderiv ℝ ℓ (f θ₁) + pair (mu • (f θ₁ - ξ₀))).comp M) ''
        VariationalAnalysis.clarkeJacobian f θ₁ := by
    rw [← VariationalAnalysis.clarkeSubdiff_comp_eq_of_hasStrictFDerivAt hV hlipV (hΦ_strict ξ₀)]
    exact h0_cl
  obtain ⟨M, hM_jac, hM_eq0⟩ := h0_mem
  let wθ : Θ →L[ℝ] ℝ := (pair (mu • (ξ₀ - ξ₁))).comp M
  refine ⟨wθ, ?_, ?_⟩
  · change wθ ∈ VariationalAnalysis.clarkeSubdiff (Φ ξ₁ ∘ f) θ₁
    rw [VariationalAnalysis.clarkeSubdiff_comp_eq_of_hasStrictFDerivAt hV hlipV (hΦ_strict ξ₁)]
    refine ⟨M, hM_jac, ?_⟩
    have hdiff_vec : mu • (f θ₁ - ξ₁) = mu • (f θ₁ - ξ₀) + mu • (ξ₀ - ξ₁) := by
      rw [← smul_add]; congr 1; abel
    have hlin : (fderiv ℝ ℓ (f θ₁) + pair (mu • (f θ₁ - ξ₁))).comp M =
        (fderiv ℝ ℓ (f θ₁) + pair (mu • (f θ₁ - ξ₀))).comp M + wθ := by
      rw [hdiff_vec, map_add, ← add_assoc, ContinuousLinearMap.add_comp]
    dsimp only at hM_eq0 ⊢
    rw [hlin, hM_eq0, zero_add]
  · calc ‖wθ‖ ≤ ‖pair (mu • (ξ₀ - ξ₁))‖ * ‖M‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖mu • (ξ₀ - ξ₁)‖ * ‖M‖ := by rw [hpair_norm]
      _ = |mu| * ‖ξ₀ - ξ₁‖ * ‖M‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |mu| * ‖ξ₀ - ξ₁‖ * ρ :=
          mul_le_mul_of_nonneg_left (hρ_bd M hM_jac)
            (mul_nonneg (abs_nonneg mu) (norm_nonneg _))
      _ = |mu| * ρ * ‖ξ₀ - ξ₁‖ := by ring

private def mkNormedLinearMap {M N : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] (f : M → N)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (r : ℝ) x, f (r • x) = r • f x) :
    M →ₗ[ℝ] N where
  toFun := f
  map_add' := hadd
  map_smul' := hsmul

/-- Relative subgradient error bound for alternating minimization iterates: at each step `k`,
there exists `W ∈ limitingSubdiff ℒ (θ (k + 1), ξ (k + 1))` satisfying
`‖W‖ ≤ |mu| * ρ * ‖ξ k - ξ (k + 1)‖`. -/
theorem dnnAltMin_subgradient_bound {Θ n m c : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] {ℓ : Matrix n c ℝ → ℝ} {X₁ : Matrix n m ℝ}
    {f : Θ → Matrix n c ℝ} {lam mu ρ : ℝ} {U : Set (WithLp 2 (Θ × Matrix n c ℝ))}
    {θ : ℕ → Θ} {ξ : ℕ → Matrix n c ℝ} {k : ℕ}
    (hass : SatisfiesDnnAssumptionsOn ℓ X₁ f lam mu ρ U)
    (hseq : IsDnnAltMinSeq ℓ X₁ f lam mu θ ξ)
    (hu_mem : WithLp.toLp 2 (θ (k + 1), ξ (k + 1)) ∈ U) :
    ∃ W ∈ VariationalAnalysis.limitingSubdiff
      (fun w ↦ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu w : EReal))
      (WithLp.toLp 2 (θ (k + 1), ξ (k + 1))),
      ‖W‖ ≤ |mu| * ρ * ‖ξ k - ξ (k + 1)‖ := by
  rcases hass with ⟨hℓ, hregU, _, hf_loc, _, hρ_bd⟩
  let θ₁ := θ (k + 1)
  let ξ₁ := ξ (k + 1)
  let ξ₀ := ξ k
  let u₁ : WithLp 2 (Θ × Matrix n c ℝ) := WithLp.toLp 2 (θ₁, ξ₁)
  obtain ⟨Kf, V, hV, hlipV⟩ := hf_loc θ₁
  let em := matrixFrobEquiv n c
  let pairLin := mkNormedLinearMap (M := Matrix n c ℝ) frobPairingCLM
    (fun A B ↦ by
      apply DFunLike.ext; intro Δ
      change ⟪em (A + B), em Δ⟫_ℝ = ⟪em A, em Δ⟫_ℝ + ⟪em B, em Δ⟫_ℝ
      rw [map_add, inner_add_left])
    (fun r A ↦ by
      apply DFunLike.ext; intro Δ
      change ⟪em (r • A), em Δ⟫_ℝ = r * ⟪em A, em Δ⟫_ℝ
      rw [map_smul, real_inner_smul_left])
  have hsq_strict : ∀ Z₀ : Matrix n c ℝ,
      HasStrictFDerivAt (fun Z : Matrix n c ℝ ↦ (mu / 2) * ‖Z - Z₀‖ ^ 2)
        (pairLin (mu • (f θ₁ - Z₀))) (f θ₁) := fun Z₀ ↦ by
    have haff : HasStrictFDerivAt (fun Z : Matrix n c ℝ ↦ em Z - em Z₀)
        (matrixToEucCLM n c) (f θ₁) :=
      (matrixToEucCLM n c).hasStrictFDerivAt.sub_const (em Z₀)
    have h1 := ((hasStrictFDerivAt_norm_sq (em (f θ₁) - em Z₀)).comp (f θ₁) haff).const_mul
      (mu / 2)
    have heq_fn : (fun Z : Matrix n c ℝ ↦ (mu / 2) * ‖Z - Z₀‖ ^ 2) =
        fun Z ↦ (mu / 2) * ‖em Z - em Z₀‖ ^ 2 := by
      ext Z; rw [← em.norm_map (Z - Z₀), map_sub]
    rw [heq_fn]
    refine h1.congr_fderiv ?_
    apply DFunLike.ext; intro Δ
    change (mu / 2) • (2 • ⟪em (f θ₁) - em Z₀, em Δ⟫_ℝ) = ⟪em (mu • (f θ₁ - Z₀)), em Δ⟫_ℝ
    rw [smul_eq_mul, nsmul_eq_mul, map_smul, map_sub, real_inner_smul_left]
    ring
  obtain ⟨wθ, hwθ_cl, hwθ_norm⟩ := exists_clarkeSubdiff_shift (F := Matrix n c ℝ)
    hℓ hV hlipV (hρ_bd θ₁) pairLin norm_frobPairingCLM hsq_strict (hseq.2.2.1 k)
  let J := (jointFrobEquiv Θ n c).toContinuousLinearEquiv
  have hJ_pt : J.symm (WithLp.toLp 2 (θ₁, em ξ₁)) = u₁ := rfl
  let g_H : WithLp 2 (Θ × EuclideanSpace ℝ (n × c)) → ℝ :=
    dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu ∘ J.symm
  have hℒ_lip : VariationalAnalysis.IsLocallyLipschitzAt
      (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu) u₁ :=
    isLocallyLipschitzAt_dnnPenaltyObj X₁ lam mu u₁ hℓ hV hlipV
  have hg_H_lip : VariationalAnalysis.IsLocallyLipschitzAt g_H
      (WithLp.toLp 2 (θ₁, em ξ₁)) := by
    obtain ⟨Kℒ, hKℒ_nn, Uℒ, hUℒ, hlipℒ⟩ := hℒ_lip
    have hpre : J.symm ⁻¹' Uℒ ∈ 𝓝 (WithLp.toLp 2 (θ₁, em ξ₁)) :=
      J.symm.continuous.continuousAt.preimage_mem_nhds (hJ_pt.symm ▸ hUℒ)
    refine ⟨Kℒ, hKℒ_nn, J.symm ⁻¹' Uℒ, hpre, fun x hx y hy ↦ ?_⟩
    have hnorm_J : ‖J.symm x - J.symm y‖ = ‖x - y‖ := by
      simpa [J] using (jointFrobEquiv Θ n c).symm.norm_map (x - y)
    exact (hlipℒ (J.symm x) hx (J.symm y) hy).trans_eq (by rw [hnorm_J])
  have hg_H_reg : IsClarkeRegularFunAt (fun w ↦ (g_H w : EReal))
      (WithLp.toLp 2 (θ₁, em ξ₁)) :=
    (isClarkeRegularFunAt_comp_continuousLinearEquiv
      (g := fun w ↦ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu w : EReal)) J.symm
      (a := WithLp.toLp 2 (θ₁, em ξ₁))).mpr (hJ_pt.symm ▸ hregU u₁ hu_mem)
  have hwθ_fr : wθ ∈ VariationalAnalysis.frechetSubdiff
      (fun θ ↦ (dnnThetaSubproblem (ℓ ∘ f) f mu ξ₁ θ : EReal)) θ₁ :=
    mem_frechetSubdiff_slice_of_clarkeRegular
      (fun θ ↦ by
        change dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu (WithLp.toLp 2 (θ, ξ₁)) = _
        exact dnnPenaltyObj_toLp_eq_dnnThetaSubproblem_add (ℓ ∘ f) X₁ f lam mu θ ξ₁)
      hg_H_lip hg_H_reg hwθ_cl
  let ψ₂ : Matrix n c ℝ → ℝ := fun Z ↦
    dnnXiSubproblem X₁ lam mu (f θ₁) Z - (mu / 2) * ‖f θ₁ - ξ₁‖ ^ 2
  have hψ₂_min : IsLocalMin (fun Z ↦ (ψ₂ Z : EReal)) ξ₁ := by
    refine Eventually.of_forall fun Z ↦ EReal.coe_le_coe_iff.mpr ?_
    have hminZ : dnnXiSubproblem X₁ lam mu (f θ₁) ξ₁ ≤ dnnXiSubproblem X₁ lam mu (f θ₁) Z :=
      hseq.2.2.2 k (mem_univ Z)
    dsimp only [ψ₂]
    linarith
  let zeroMatCLM := mkNormedCLM (M := Matrix n c ℝ) (N := ℝ) (fun _ ↦ 0)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) continuous_const
  have h0_fr₂ : zeroMatCLM ∈
      VariationalAnalysis.frechetSubdiff (fun Z ↦ (ψ₂ Z : EReal)) ξ₁ :=
    VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hψ₂_min
  have hprod_fr := VariationalAnalysis.mem_frechetSubdiff_add_prod hwθ_fr h0_fr₂
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ Θ (Matrix n c ℝ)
  let W := mkNormedCLM (M := WithLp 2 (Θ × Matrix n c ℝ)) (N := ℝ)
    (fun w ↦ wθ w.fst) (fun x y ↦ by simp [map_add]) (fun r x ↦ by simp [map_smul])
    (wθ.continuous.comp (WithLp.fstL 2 ℝ Θ (Matrix n c ℝ)).continuous)
  have hW_pull : W ∈ VariationalAnalysis.frechetSubdiff
      (fun w : WithLp 2 (Θ × Matrix n c ℝ) ↦
        (dnnThetaSubproblem (ℓ ∘ f) f mu ξ₁ w.fst : EReal) + (ψ₂ w.snd : EReal)) u₁ := by
    let p₁ := mkNormedCLM (M := Θ × Matrix n c ℝ) Prod.fst (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      continuous_fst
    let p₂ := mkNormedCLM (M := Θ × Matrix n c ℝ) Prod.snd (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      continuous_snd
    have hpull : (wθ.comp p₁ + zeroMatCLM.comp p₂).comp
        (mkNormedCLM (M := WithLp 2 (Θ × Matrix n c ℝ)) (N := Θ × Matrix n c ℝ)
          e (map_add e) (map_smul e) e.continuous) ∈
        VariationalAnalysis.frechetSubdiff
          (fun w : WithLp 2 (Θ × Matrix n c ℝ) ↦
            (dnnThetaSubproblem (ℓ ∘ f) f mu ξ₁ w.fst : EReal) + (ψ₂ w.snd : EReal)) u₁ :=
      (VariationalAnalysis.mem_frechetSubdiff_comp_continuousLinearEquiv e).mpr hprod_fr
    have hW_eq : (wθ.comp p₁ + zeroMatCLM.comp p₂).comp
        (mkNormedCLM (M := WithLp 2 (Θ × Matrix n c ℝ)) (N := Θ × Matrix n c ℝ)
          e (map_add e) (map_smul e) e.continuous) = W := by
      apply DFunLike.ext; intro w; simp [W, zeroMatCLM, mkNormedCLM, p₁, p₂, e]; rfl
    exact hW_eq ▸ hpull
  let B : WithLp 2 (Θ × Matrix n c ℝ) → ℝ := fun w ↦ -mu * ⟪f w.fst - f θ₁, w.snd - ξ₁⟫_ℝ
  have hB_deriv := hasFDerivAt_bilinear_cross_zero_matrix ξ₁ mu hV hlipV
  have hW_sub : W - mkNormedCLM (M := WithLp 2 (Θ × Matrix n c ℝ)) (N := ℝ) (fun _ ↦ 0)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) continuous_const = W := by
    apply DFunLike.ext; intro w; simp [mkNormedCLM]
  have hW_sum := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
    hB_deriv).mpr (hW_sub.symm ▸ hW_pull)
  have hfun_eq : (fun w : WithLp 2 (Θ × Matrix n c ℝ) ↦
      ((dnnThetaSubproblem (ℓ ∘ f) f mu ξ₁ w.fst : EReal) + (ψ₂ w.snd : EReal)) +
        (B w : EReal)) =
      fun w ↦ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu w : EReal) := by
    ext w
    rw [← EReal.coe_add, ← EReal.coe_add]
    congr 1
    dsimp only [dnnThetaSubproblem, ψ₂, dnnXiSubproblem, B, dnnPenaltyObj, Function.comp_apply]
    let em := matrixFrobEquiv n c
    have hexpand : ‖f w.fst - w.snd‖ ^ 2 =
        ‖f w.fst - ξ₁‖ ^ 2 + ‖f θ₁ - w.snd‖ ^ 2 - ‖f θ₁ - ξ₁‖ ^ 2 -
          2 * ⟪f w.fst - f θ₁, w.snd - ξ₁⟫_ℝ := by
      have hn1 : ‖f w.fst - w.snd‖ ^ 2 = ‖(em (f w.fst) - em (f θ₁)) +
          (em (f θ₁) - em w.snd)‖ ^ 2 := by
        rw [← em.norm_map (f w.fst - w.snd), map_sub]; congr 2; abel
      have hn2 : ‖f w.fst - ξ₁‖ ^ 2 = ‖(em (f w.fst) - em (f θ₁)) +
          (em (f θ₁) - em ξ₁)‖ ^ 2 := by
        rw [← em.norm_map (f w.fst - ξ₁), map_sub]; congr 2; abel
      have hn3 : ‖f θ₁ - w.snd‖ ^ 2 = ‖em (f θ₁) - em w.snd‖ ^ 2 := by
        rw [← em.norm_map (f θ₁ - w.snd), map_sub]
      have hn4 : ‖f θ₁ - ξ₁‖ ^ 2 = ‖em (f θ₁) - em ξ₁‖ ^ 2 := by
        rw [← em.norm_map (f θ₁ - ξ₁), map_sub]
      have hin : ⟪f w.fst - f θ₁, w.snd - ξ₁⟫_ℝ =
          ⟪em (f w.fst) - em (f θ₁), em w.snd - em ξ₁⟫_ℝ := by
        rw [← map_sub, ← map_sub, ← frobPairingCLM_apply]; rfl
      rw [hn1, hn2, hn3, hn4, hin, norm_add_sq_real, norm_add_sq_real]
      have hc : (em (f θ₁) - em w.snd) - (em (f θ₁) - em ξ₁) = -(em w.snd - em ξ₁) := by abel
      have hd : 2 * ⟪em (f w.fst) - em (f θ₁), em (f θ₁) - em w.snd⟫_ℝ -
          2 * ⟪em (f w.fst) - em (f θ₁), em (f θ₁) - em ξ₁⟫_ℝ =
          -2 * ⟪em (f w.fst) - em (f θ₁), em w.snd - em ξ₁⟫_ℝ := by
        rw [← mul_sub, ← inner_sub_right, hc, inner_neg_right]
        ring
      linarith
    rw [hexpand]
    ring
  rw [hfun_eq] at hW_sum
  have hW_norm : ‖W‖ ≤ ‖wθ‖ :=
    W.opNorm_le_bound (norm_nonneg wθ) fun w ↦
      (wθ.le_opNorm w.fst).trans
        (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le Θ w) (norm_nonneg wθ))
  exact ⟨W, VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ u₁ hW_sum,
    hW_norm.trans hwθ_norm⟩

end

end SplittingCalculus

end Papers.arxiv_2302_11780
