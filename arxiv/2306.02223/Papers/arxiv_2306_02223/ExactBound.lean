module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long He, Ho-Yin Mak, "Prescriptive PCA:
   Dimensionality Reduction for Two-stage Stochastic Optimization", arXiv:2306.02223 (v1),
   https://arxiv.org/abs/2306.02223, DOI: https://doi.org/10.1145/3580305.3599474. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02223.ExactBlockCone
public import Papers.arxiv_2306_02223.Transshipment

import Mathlib.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Exact Distributionally Robust Conic Bounds for Recourse Approximation Error

Formalizes the completely-positive-style block conic reformulation and exact distributionally
robust bound on the mean absolute recourse approximation error from Section 2.4 and Appendix A.2
of He and Mak (`arXiv:2306.02223v1`), together with the covariance-parameterized corollary, a
non-degenerate two-node transshipment witness, and genuine-carrier counterexamples for two
source-paper errata. All results are proved under standard Lean axioms.

## Main declarations

- `ExactConicFeasible`, `exactConicFeasible_one_iff`, `ExactConicFeasibleLiteralNeg`,
  `conicErrorBound`, `lemma_feasible_y_s`, `lemma_feasible_w`.
- `exactConicObj_le_exactDirectionalBound`, `bddAbove_conicErrorBound`,
  `conicErrorBound_le_exactDirectionalBound`, `exactDirectionalBound_le_conicErrorBound`,
  `exactDirectionalBound_eq_conicErrorBound`, `exact_mae_bound`, `exact_mae_bound_cov_add_outer`.
- `sampleTransshipmentProblem_exact_mae_bound_witness`,
  `exactConicFeasible_cov_infeasible_counterexample`,
  `exact_bound_neg_literal_unbounded_counterexample`.

## Source correspondence

Formalizes Section 2.4 (`\label{thm:exact}`, `\eqref{eq:Z_C}`) and Appendix A.2
(`\label{lm:relax}`, `\label{lm:feasible_y_s}`, `\label{lm:feasible_w}`) of
`main.tex` (`arXiv:2306.02223v1`):
- `\eqref{eq:Z_C}`: `ExactConicFeasible`, `exactConicFeasible_one_iff`,
  `ExactConicFeasibleLiteralNeg`, `conicErrorBound`.
- Appendix A.2, Lemmas 1–3 (`\label{lm:relax}`, `\label{lm:feasible_y_s}`,
  `\label{lm:feasible_w}`): `exactDirectionalBound_le_conicErrorBound`, `lemma_feasible_y_s`,
  `lemma_feasible_w`.
- Section 2.4, Theorem 1 (`\label{thm:exact}`) and Appendix A.2 tightness proof:
  `conicErrorBound_le_exactDirectionalBound`, `exactDirectionalBound_eq_conicErrorBound`,
  `exact_mae_bound`, `exact_mae_bound_cov_add_outer`,
  `sampleTransshipmentProblem_exact_mae_bound_witness`.

## Formalization notes

- Section 2.4 (`\eqref{eq:Z_C}`, `\label{thm:exact}`) writes the covariance matrix in the `(2, 2)`
  block rather than the raw second-moment matrix `E[z zᵀ] = Cov(z) + μ μᵀ` (witnessed by
  `exactConicFeasible_cov_infeasible_counterexample`); `exact_mae_bound_cov_add_outer` gives the
  exact `(μ, Cov(z))` formula substituting `Cov(z) + μ μᵀ`.
- Section 2.4 and Appendix A.2 define `Z_C^-` over the same feasible set as `Z_C^+` with negated
  objective, which is unbounded along the slack ray `(y, s) = (t, t)` (witnessed by
  `exact_bound_neg_literal_unbounded_counterexample`); swapping the projection matrix into the
  primal constraint yields `conicErrorBound A b 1 (V * Vᵀ) μ S₂`.
-/

public section

open scoped Matrix NNReal
open MeasureTheory

namespace Papers.arxiv_2306_02223

/-! ### 1. Block conic reformulation, rank-one feasibility lemmas, and exact MAE bound -/

section ConicReformulation

open Matrix (SymmFrobenius)

/-- Feasible region of the generalized completely-positive-style block conic program associated
with `exactDirectionalBound A b Qw Qy μ S₂` and raw second-moment block `S₂`. -/
def ExactConicFeasible {m n : Type*} [Fintype m] [Fintype n] (A : Matrix n m ℝ) (b : m → ℝ)
    (Qy : Matrix n n ℝ) (μ : n → ℝ) (S₂ : Matrix n n ℝ)
    (M : SymmFrobenius (ExactBlockIdx m n)) : Prop :=
  M ∈ exactBlockCone m n ∧ blockScalar M = 1 ∧ blockMu M = μ ∧ blockSigma M = S₂ ∧
  (∀ j : m, (Aᵀ *ᵥ blockPw M) j = b j) ∧ (∀ j : m, (Aᵀ * blockXw M * A) j j = b j ^ 2) ∧
  (Aᵀ * A * blockXy M).trace = (A * (blockYy M * Qyᵀ + (blockZsy M)ᵀ)).trace ∧
  (Aᵀ * A * blockXy M).trace =
    (blockXs M).trace + 2 * (Qyᵀ * blockYs M).trace + (Qyᵀ * Qy * S₂).trace

lemma exactConicFeasible_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix n m ℝ) (b : m → ℝ)
    (Qy : Matrix n n ℝ) (μ : n → ℝ) (S₂ : Matrix n n ℝ) (M : SymmFrobenius (ExactBlockIdx m n)) :
    ExactConicFeasible A b Qy μ S₂ M = (M ∈ exactBlockCone m n ∧ blockScalar M = 1 ∧
      blockMu M = μ ∧ blockSigma M = S₂ ∧ (∀ j : m, (Aᵀ *ᵥ blockPw M) j = b j) ∧
      (∀ j : m, (Aᵀ * blockXw M * A) j j = b j ^ 2) ∧
      (Aᵀ * A * blockXy M).trace = (A * (blockYy M * Qyᵀ + (blockZsy M)ᵀ)).trace ∧
      (Aᵀ * A * blockXy M).trace =
        (blockXs M).trace + 2 * (Qyᵀ * blockYs M).trace + (Qyᵀ * Qy * S₂).trace) := by rfl

@[simp, grind =] lemma exactConicFeasible_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} {Qy : Matrix n n ℝ} {μ : n → ℝ} {S₂ : Matrix n n ℝ}
    {M : SymmFrobenius (ExactBlockIdx m n)} : ExactConicFeasible A b Qy μ S₂ M ↔
      M ∈ exactBlockCone m n ∧ blockScalar M = 1 ∧ blockMu M = μ ∧ blockSigma M = S₂ ∧
        (∀ j : m, (Aᵀ *ᵥ blockPw M) j = b j) ∧ (∀ j : m, (Aᵀ * blockXw M * A) j j = b j ^ 2) ∧
        (Aᵀ * A * blockXy M).trace = (A * (blockYy M * Qyᵀ + (blockZsy M)ᵀ)).trace ∧
        (Aᵀ * A * blockXy M).trace =
          (blockXs M).trace + 2 * (Qyᵀ * blockYs M).trace + (Qyᵀ * Qy * S₂).trace := by rfl

/-- Specialization of `ExactConicFeasible` at `Qy = 1` with raw second-moment block `S₂`. -/
lemma exactConicFeasible_one_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix n m ℝ} {b : m → ℝ} {μ : n → ℝ} {S₂ : Matrix n n ℝ}
    {M : SymmFrobenius (ExactBlockIdx m n)} : ExactConicFeasible A b 1 μ S₂ M ↔
      M ∈ exactBlockCone m n ∧ blockScalar M = 1 ∧ blockMu M = μ ∧ blockSigma M = S₂ ∧
        (∀ j : m, (Aᵀ *ᵥ blockPw M) j = b j) ∧ (∀ j : m, (Aᵀ * blockXw M * A) j j = b j ^ 2) ∧
        (Aᵀ * A * blockXy M).trace = (A * (blockYy M + (blockZsy M)ᵀ)).trace ∧
        (Aᵀ * A * blockXy M).trace =
          (blockXs M).trace + 2 * (blockYs M).trace + S₂.trace := by simp [ExactConicFeasible]

/-- Unswapped constraint set keeping `Qy = 1` in the primal recourse equations rather than
substituting the projection matrix. -/
def ExactConicFeasibleLiteralNeg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix n m ℝ) (b : m → ℝ) (μ : n → ℝ) (S₂ : Matrix n n ℝ)
    (M : SymmFrobenius (ExactBlockIdx m n)) : Prop := ExactConicFeasible A b 1 μ S₂ M

lemma exactConicFeasibleLiteralNeg_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix n m ℝ) (b : m → ℝ) (μ : n → ℝ) (S₂ : Matrix n n ℝ)
    (M : SymmFrobenius (ExactBlockIdx m n)) :
    ExactConicFeasibleLiteralNeg A b μ S₂ M = ExactConicFeasible A b 1 μ S₂ M := by rfl

@[simp, grind =] lemma exactConicFeasibleLiteralNeg_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n m ℝ} {b : m → ℝ} {μ : n → ℝ} {S₂ : Matrix n n ℝ}
    {M : SymmFrobenius (ExactBlockIdx m n)} :
    ExactConicFeasibleLiteralNeg A b μ S₂ M ↔ ExactConicFeasible A b 1 μ S₂ M := by rfl

/-- Generalized conic optimal value
`sSup { (Qwᵀ * blockYw M).trace - b ⬝ᵥ blockPy M | ExactConicFeasible A b Qy μ S₂ M }`. -/
noncomputable def conicErrorBound {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (Qw Qy : Matrix n n ℝ) (μ : n → ℝ) (S₂ : Matrix n n ℝ) : ℝ :=
  sSup {v : ℝ | ∃ M : SymmFrobenius (ExactBlockIdx m n),
    ExactConicFeasible A b Qy μ S₂ M ∧ (Qwᵀ * blockYw M).trace - b ⬝ᵥ blockPy M = v}

lemma conicErrorBound_def {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (Qw Qy : Matrix n n ℝ) (μ : n → ℝ) (S₂ : Matrix n n ℝ) :
    conicErrorBound A b Qw Qy μ S₂ = sSup {v : ℝ | ∃ M : SymmFrobenius (ExactBlockIdx m n),
      ExactConicFeasible A b Qy μ S₂ M ∧ (Qwᵀ * blockYw M).trace - b ⬝ᵥ blockPy M = v} := by rfl

@[simp, grind =] lemma conicErrorBound_apply {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (Qw Qy : Matrix n n ℝ) (μ : n → ℝ) (S₂ : Matrix n n ℝ) :
    conicErrorBound A b Qw Qy μ S₂ = sSup {v : ℝ | ∃ M : SymmFrobenius (ExactBlockIdx m n),
      ExactConicFeasible A b Qy μ S₂ M ∧ (Qwᵀ * blockYw M).trace - b ⬝ᵥ blockPy M = v} := by rfl

private lemma mulVec_toLp_clm {n : Type*} [Fintype n] (Q : Matrix n n ℝ) :
    ∃ L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n,
      (fun z : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (Q *ᵥ z.ofLp)) = L := by
  classical exact ⟨Q.toEuclideanLin.toContinuousLinearMap, by ext; simp [Matrix.toLpLin_apply]⟩

private lemma trace_ata_mul_vecMulVec {m n : Type*} [Fintype m] [Fintype n] (A : Matrix n m ℝ)
    (y : m → ℝ) : (Aᵀ * A * Matrix.vecMulVec y y).trace = (A *ᵥ y) ⬝ᵥ (A *ᵥ y) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]; arg 2; ext j; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trace_transpose_mul_vecMulVec {n : Type*} [Fintype n]
    (Q : Matrix n n ℝ) (w β : n → ℝ) : (Qᵀ * Matrix.vecMulVec w β).trace = w ⬝ᵥ (Q *ᵥ β) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trace_a_mul_vecMulVec_add {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n m ℝ) (Qy : Matrix n n ℝ) (y : m → ℝ) (β s : n → ℝ) :
    (A * (Matrix.vecMulVec y β * Qyᵀ + (Matrix.vecMulVec s y)ᵀ)).trace =
      (A *ᵥ y) ⬝ᵥ (Qy *ᵥ β + s) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply, Pi.add_apply,
    Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun _ _ ↦ by ring); rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trace_ys_sigma_vecMulVec {n : Type*} [Fintype n] (Qy : Matrix n n ℝ) (β s : n → ℝ) :
    (Matrix.vecMulVec s s).trace + 2 * (Qyᵀ * Matrix.vecMulVec s β).trace +
        (Qyᵀ * Qy * Matrix.vecMulVec β β).trace = (Qy *ᵥ β + s) ⬝ᵥ (Qy *ᵥ β + s) := by
  rw [show (Matrix.vecMulVec s s).trace = s ⬝ᵥ s by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct],
    trace_transpose_mul_vecMulVec Qy s β, trace_ata_mul_vecMulVec Qy β,
    dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm (Qy *ᵥ β) s]; ring

private lemma transpose_mul_vecMulVec_mul_self {m n : Type*} [Fintype n]
    (A : Matrix n m ℝ) (w : n → ℝ) (j : m) :
    (Aᵀ * Matrix.vecMulVec w w * A) j j = (Aᵀ *ᵥ w) j ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
    dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every finite rank-one decomposition `M = ∑ l, outerSelf (u l)` satisfying the primal-slack
trace equations satisfies `A *ᵥ vecGammaY (u l) - vecGammaS (u l) = Qy *ᵥ vecBeta (u l)` for
each summand `l`. -/
theorem lemma_feasible_y_s {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    {A : Matrix n m ℝ} {Qy : Matrix n n ℝ} {u : r → EuclideanSpace ℝ (ExactBlockIdx m n)}
    (M : SymmFrobenius (ExactBlockIdx m n)) (hM : M = ∑ l : r, SymmFrobenius.outerSelf (u l))
    (h1 : (Aᵀ * A * blockXy M).trace = (A * (blockYy M * Qyᵀ + (blockZsy M)ᵀ)).trace)
    (h2 : (Aᵀ * A * blockXy M).trace =
      (blockXs M).trace + 2 * (Qyᵀ * blockYs M).trace + (Qyᵀ * Qy * blockSigma M).trace)
    (l : r) : A *ᵥ vecGammaY (u l) - vecGammaS (u l) = Qy *ᵥ vecBeta (u l) := by
  subst hM
  have hlhs : (Aᵀ * A * blockXy (∑ l : r, SymmFrobenius.outerSelf (u l))).trace =
      ∑ l : r, (A *ᵥ vecGammaY (u l)) ⬝ᵥ (A *ᵥ vecGammaY (u l)) := by
    simp only [blockXy_sum, blockXy_outerSelf, Matrix.mul_sum, Matrix.trace_sum,
      trace_ata_mul_vecMulVec]
  have hrhs1 : (A * (blockYy (∑ l : r, SymmFrobenius.outerSelf (u l)) * Qyᵀ +
        (blockZsy (∑ l : r, SymmFrobenius.outerSelf (u l)))ᵀ)).trace =
      ∑ l : r, (A *ᵥ vecGammaY (u l)) ⬝ᵥ (Qy *ᵥ vecBeta (u l) + vecGammaS (u l)) := by
    simp only [blockYy_sum, blockYy_outerSelf, blockZsy_sum, blockZsy_outerSelf, Matrix.sum_mul,
      Matrix.transpose_sum, ← Finset.sum_add_distrib, Matrix.mul_sum, Matrix.trace_sum,
      trace_a_mul_vecMulVec_add]
  have hrhs2 : (blockXs (∑ l : r, SymmFrobenius.outerSelf (u l))).trace +
        2 * (Qyᵀ * blockYs (∑ l : r, SymmFrobenius.outerSelf (u l))).trace +
        (Qyᵀ * Qy * blockSigma (∑ l : r, SymmFrobenius.outerSelf (u l))).trace =
      ∑ l : r, (Qy *ᵥ vecBeta (u l) + vecGammaS (u l)) ⬝ᵥ
        (Qy *ᵥ vecBeta (u l) + vecGammaS (u l)) := by
    simp only [blockXs_sum, blockXs_outerSelf, blockYs_sum, blockYs_outerSelf, blockSigma_sum,
      blockSigma_outerSelf, Matrix.trace_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ trace_ys_sigma_vecMulVec Qy _ _
  let d : r → n → ℝ := fun k ↦ A *ᵥ vecGammaY (u k) - (Qy *ᵥ vecBeta (u k) + vecGammaS (u k))
  have hsum_zero : ∑ k : r, d k ⬝ᵥ d k = 0 := by
    simp_rw [show ∀ k : r, d k ⬝ᵥ d k = (A *ᵥ vecGammaY (u k)) ⬝ᵥ (A *ᵥ vecGammaY (u k)) -
        2 * ((A *ᵥ vecGammaY (u k)) ⬝ᵥ (Qy *ᵥ vecBeta (u k) + vecGammaS (u k))) +
        (Qy *ᵥ vecBeta (u k) + vecGammaS (u k)) ⬝ᵥ (Qy *ᵥ vecBeta (u k) + vecGammaS (u k)) from
      fun k ↦ by simp only [d, dotProduct_sub, sub_dotProduct,
        dotProduct_comm (Qy *ᵥ vecBeta (u k) + vecGammaS (u k))]; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hlhs, ← hrhs1, ← hrhs2]
    linarith [h1, h2]
  have hdl : d l ⬝ᵥ d l = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (d k i)).mp hsum_zero l (Finset.mem_univ l)
  ext i; have hdi : d l i = 0 := mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_self_nonneg (d l j)).mp hdl i (Finset.mem_univ i))
  simp only [d, Pi.sub_apply, Pi.add_apply] at hdi; simp only [Pi.sub_apply]; linarith

/-- Under complete recourse, for any finite rank-one decomposition `M = ∑ l, outerSelf (u l)`
with `0 ≤ vecGammaW (u l)`, `blockScalar M = 1`, `Aᵀ *ᵥ blockPw M = b`, and
`(Aᵀ * blockXw M * A) j j = b j ^ 2`, we have `Aᵀ *ᵥ ((vecAlpha (u l))⁻¹ • vecGammaW (u l)) = b`
whenever `0 < vecAlpha (u l)`, and `vecGammaW (u l) = 0` whenever `vecAlpha (u l) = 0`. -/
theorem lemma_feasible_w {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    {u : r → EuclideanSpace ℝ (ExactBlockIdx m n)} (huw : ∀ l i, 0 ≤ vecGammaW (u l) i)
    (M : SymmFrobenius (ExactBlockIdx m n)) (hM : M = ∑ l : r, SymmFrobenius.outerSelf (u l))
    (h1 : blockScalar M = 1) (hpw : ∀ j : m, (Aᵀ *ᵥ blockPw M) j = b j)
    (hXw : ∀ j : m, (Aᵀ * blockXw M * A) j j = b j ^ 2) :
    (∀ l, 0 < vecAlpha (u l) → Aᵀ *ᵥ ((vecAlpha (u l))⁻¹ • vecGammaW (u l)) = b) ∧
      (∀ l, vecAlpha (u l) = 0 → vecGammaW (u l) = 0) := by
  subst hM
  have hα_sum : ∑ l : r, vecAlpha (u l) ^ 2 = 1 := by
    simpa [blockScalar_sum, blockScalar_outerSelf] using h1
  have hcol (l : r) (j : m) : (Aᵀ *ᵥ vecGammaW (u l)) j = b j * vecAlpha (u l) := by
    have hpwj : ∑ k : r, vecAlpha (u k) * (Aᵀ *ᵥ vecGammaW (u k)) j = b j := by
      simpa [blockPw_sum, blockPw_outerSelf, Matrix.mulVec_sum, Matrix.mulVec_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hpw j
    have hXwj : ∑ k : r, (Aᵀ *ᵥ vecGammaW (u k)) j ^ 2 = b j ^ 2 := by
      simpa [blockXw_sum, blockXw_outerSelf, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.sum_apply, transpose_mul_vecMulVec_mul_self] using hXw j
    have hsq_sum : ∑ k : r, ((Aᵀ *ᵥ vecGammaW (u k)) j - b j * vecAlpha (u k)) ^ 2 = 0 := by
      simp_rw [show ∀ k : r, ((Aᵀ *ᵥ vecGammaW (u k)) j - b j * vecAlpha (u k)) ^ 2 =
          (Aᵀ *ᵥ vecGammaW (u k)) j ^ 2 - 2 * b j * (vecAlpha (u k) * (Aᵀ *ᵥ vecGammaW (u k)) j)
            + b j ^ 2 * vecAlpha (u k) ^ 2 from fun _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hXwj, hpwj, hα_sum]; ring
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsq_sum l (Finset.mem_univ l)))
  refine ⟨fun l hl ↦ funext fun j ↦ ?_, fun l hl ↦ eq_zero_of_transpose_mulVec_eq_zero_of_nonneg
    hcr (funext fun j ↦ by simp [hcol l j, hl]) (huw l)⟩
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hcol l j, mul_comm (b j),
    inv_mul_cancel_left₀ hl.ne']

private noncomputable def finWeightedDirac {n ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (x : ι → EuclideanSpace ℝ n) : Measure (EuclideanSpace ℝ n) :=
  ∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)

private lemma memLp_id_finWeightedDirac {n ι : Type*} [Fintype n] (s : Finset ι) (w : ι → ℝ)
    (x : ι → EuclideanSpace ℝ n) :
    MemLp (id : EuclideanSpace ℝ n → EuclideanSpace ℝ n) 2 (finWeightedDirac s w x) := by
  classical induction s using Finset.induction_on with
  | empty => simp [finWeightedDirac]
  | @insert a s ha ih =>
    rw [finWeightedDirac, Finset.sum_insert ha]
    exact ((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih

private lemma integral_finWeightedDirac {n ι E : Type*} [Finite n] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s : Finset ι} {w : ι → ℝ} (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (x : ι → EuclideanSpace ℝ n) (f : EuclideanSpace ℝ n → E) :
    ∫ z, f z ∂(finWeightedDirac s w x) = ∑ i ∈ s, w i • f (x i) := by
  cases nonempty_fintype n
  rw [finWeightedDirac, integral_finsetSum_measure
    fun _ _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  simp only [integral_smul_measure, integral_dirac]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [ENNReal.toReal_ofReal (hw0 i hi)]

private lemma hasSecondMomentDist_finWeightedDirac {n ι : Type*} [Fintype n] {s : Finset ι}
    {w : ι → ℝ} (hw0 : ∀ i ∈ s, 0 ≤ w i) (x : ι → EuclideanSpace ℝ n) (μ : n → ℝ)
    (S₂ : Matrix n n ℝ) (hw : ∑ i ∈ s, w i = 1) (hmean : ∑ i ∈ s, w i • (x i).ofLp = μ)
    (hmom : ∀ i₁ i₂ : n, ∑ i ∈ s, w i * ((x i).ofLp i₁ * (x i).ofLp i₂) = S₂ i₁ i₂) :
    HasSecondMomentDist (finWeightedDirac s w x) μ S₂ := by
  have hprob : IsProbabilityMeasure (finWeightedDirac s w x) := ⟨by
    rw [← ENNReal.ofReal_one, ← hw, ENNReal.ofReal_sum_of_nonneg hw0]; simp [finWeightedDirac]⟩
  rw [hasSecondMomentDist_iff]; refine ⟨hprob, memLp_id_finWeightedDirac s w x, ?_, ?_⟩
  · rw [integral_finWeightedDirac hw0 x (fun z : EuclideanSpace ℝ n ↦ z), ← hmean]
    ext k; simp [Finset.sum_apply]
  · ext i₁ i₂; simp only [ProbabilityTheory.secondMomentMatrix_apply, id_eq]
    rw [integral_finWeightedDirac hw0 x (fun z : EuclideanSpace ℝ n ↦ z i₁ * z i₂)]
    simpa [smul_eq_mul] using hmom i₁ i₂

private lemma sum_filter_pos_eq {ι E : Type*} [Fintype ι] [AddCommMonoid E] (p : ι → Prop)
    [DecidablePred p] (f : ι → E) (hz : ∀ l, ¬ p l → f l = 0) :
    ∑ l : ι, f l = ∑ l ∈ Finset.univ.filter p, f l := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p f,
    Finset.sum_eq_zero (fun l hl ↦ hz l (Finset.mem_filter.mp hl).2), add_zero]

private lemma sub_eps_le_perturbed {S₀ R₁ R₂ K₁ K₂ ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hR1 : |R₁| ≤ ε * K₁) (hR2 : |R₂| ≤ ε * K₂) :
    S₀ - ε * (|S₀| + K₁ + K₂) ≤ (1 - ε ^ 2) * S₀ + R₁ + R₂ := by
  have hS0 : |ε ^ 2 * S₀| ≤ ε * |S₀| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg S₀)
  linarith [(abs_le.mp hS0).2, (abs_le.mp hR1).1, (abs_le.mp hR2).1]

private lemma exists_hasSecondMomentDist_of_exactConicFeasible {m n : Type*} [Fintype m]
    [Fintype n] {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (Qw Qy : Matrix n n ℝ) {μ : n → ℝ} {S₂ : Matrix n n ℝ}
    {M : SymmFrobenius (ExactBlockIdx m n)} (hM : ExactConicFeasible A b Qy μ S₂ M) :
    ∃ (S₀ K : ℝ), 0 ≤ K ∧ (Qwᵀ * blockYw M).trace - b ⬝ᵥ blockPy M ≤ S₀ ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ ℙ : Measure (EuclideanSpace ℝ n),
        HasSecondMomentDist ℙ μ S₂ ∧ S₀ - ε * K ≤ ∫ z, approxError A b Qw Qy z ∂ℙ := by
  classical
  rcases hM with ⟨hMcone, h1, hμ, hS2, hpw, hXw, hys1, hys2⟩
  obtain ⟨r, u, hu, hM_eq⟩ := mem_exactBlockCone_iff_exists_fin.mp hMcone
  have huw (l i) : 0 ≤ vecGammaW (u l) i := (hu l).2.1 i
  have hys_lem := fun l ↦ lemma_feasible_y_s M hM_eq hys1 (hS2 ▸ hys2) l
  have hw_lem := lemma_feasible_w hcr huw M hM_eq h1 hpw hXw
  let pPos : Fin r → Prop := fun l ↦ 0 < vecAlpha (u l)
  let Lplus : Finset (Fin r) := Finset.univ.filter pPos
  let Lzero : Finset (Fin r) := Finset.univ.filter (fun l ↦ ¬ pPos l)
  have hL0 (l) (hl : ¬ pPos l) : vecAlpha (u l) = 0 := le_antisymm (not_lt.mp hl) (hu l).1
  let α2 : Fin r → ℝ := fun l ↦ vecAlpha (u l) ^ 2
  let zHat : Fin r → EuclideanSpace ℝ n :=
    fun l ↦ WithLp.toLp 2 ((vecAlpha (u l))⁻¹ • vecBeta (u l))
  have hα_sum : ∑ l ∈ Lplus, α2 l = 1 := by
    have htot : ∑ l : Fin r, α2 l = 1 := by simpa [α2, hM_eq] using h1
    rw [← htot]; exact (sum_filter_pos_eq pPos _ fun l hl ↦ by simp [α2, hL0 l hl]).symm
  have hmean_Lp : ∑ l ∈ Lplus, α2 l • (zHat l).ofLp = μ := by
    have htot : ∑ l : Fin r, vecAlpha (u l) • vecBeta (u l) = μ := by simpa [hM_eq] using hμ
    rw [← htot, sum_filter_pos_eq pPos _ fun l hl ↦ by simp [hL0 l hl]]
    refine Finset.sum_congr rfl fun l hl ↦ funext fun i ↦ ?_
    have hp : 0 < vecAlpha (u l) := (Finset.mem_filter.mp hl).2
    simp only [α2, zHat, Pi.smul_apply, smul_eq_mul]; field_simp [hp.ne']
  have hS₂_eq : ∑ l : Fin r, Matrix.vecMulVec (vecBeta (u l)) (vecBeta (u l)) = S₂ := by
    simpa [hM_eq] using hS2
  have hmom_Lp (l) (hl : l ∈ Lplus) (i₁ i₂) :
      α2 l * ((zHat l).ofLp i₁ * (zHat l).ofLp i₂) = vecBeta (u l) i₁ * vecBeta (u l) i₂ := by
    have hp : 0 < vecAlpha (u l) := (Finset.mem_filter.mp hl).2
    simp [α2, zHat, sq]; field_simp [hp.ne']
  let S₀ : ℝ := ∑ l ∈ Lplus, α2 l * approxError A b Qw Qy (zHat l)
  have hobj_le : (Qwᵀ * blockYw M).trace - b ⬝ᵥ blockPy M ≤ S₀ := by
    have hYw : (Qwᵀ * blockYw M).trace = ∑ l, vecGammaW (u l) ⬝ᵥ (Qw *ᵥ vecBeta (u l)) := by
      simp only [hM_eq, blockYw_sum, blockYw_outerSelf, Matrix.mul_sum, Matrix.trace_sum,
        trace_transpose_mul_vecMulVec]
    have hpy : b ⬝ᵥ blockPy M = ∑ l, vecAlpha (u l) * (b ⬝ᵥ vecGammaY (u l)) := by
      simp only [hM_eq, blockPy_sum, blockPy_outerSelf, dotProduct_sum, dotProduct_smul,
        smul_eq_mul]
    rw [hYw, hpy, ← Finset.sum_sub_distrib, sum_filter_pos_eq pPos _ fun l hl ↦ by
      rw [hw_lem.2 l (hL0 l hl), hL0 l hl, zero_dotProduct, zero_mul, sub_self]]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hp : 0 < vecAlpha (u l) := (Finset.mem_filter.mp hl).2
    let wHat := (vecAlpha (u l))⁻¹ • vecGammaW (u l)
    let yHat := (vecAlpha (u l))⁻¹ • vecGammaY (u l)
    have hw_feas : wHat ∈ dualPolyhedron A b := by
      rw [mem_dualPolyhedron_iff, LinearProgramming.isUnrestrictedIneqDualFeasible_iff]
      exact ⟨hw_lem.1 l hp, fun i ↦ mul_nonneg (inv_nonneg.mpr hp.le) (huw l i)⟩
    have hy_feas : yHat ∈ recoursePrimalFeasible A (WithLp.toLp 2 (Qy *ᵥ (zHat l).ofLp)) := by
      rw [mem_recoursePrimalFeasible_iff, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
      intro i; have hm := congrArg ((vecAlpha (u l))⁻¹ * ·) (congrFun (hys_lem l) i)
      have hs0 : 0 ≤ (vecAlpha (u l))⁻¹ * vecGammaS (u l) i :=
        mul_nonneg (inv_nonneg.mpr hp.le) ((hu l).2.2 i)
      simp only [yHat, zHat, Pi.sub_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hm ⊢
      linarith
    have hd_le := recourseDualObj_le_recourseValue (z := WithLp.toLp 2 (Qw *ᵥ (zHat l).ofLp))
      hcr hw_feas
    have hp_ge := recourseValue_le_recoursePrimalObj (z := WithLp.toLp 2 (Qy *ᵥ (zHat l).ofLp))
      hd hy_feas
    rw [show vecGammaW (u l) ⬝ᵥ (Qw *ᵥ vecBeta (u l)) - vecAlpha (u l) * (b ⬝ᵥ vecGammaY (u l)) =
        α2 l * (wHat ⬝ᵥ (Qw *ᵥ (zHat l).ofLp) - b ⬝ᵥ yHat) by
      simp only [α2, wHat, yHat, zHat, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]; field_simp [hp.ne']]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [recourseDualObj_apply, WithLp.ofLp_toLp] at hd_le
    rw [recoursePrimalObj_apply] at hp_ge; rw [approxError_apply]; linarith
  by_cases hL0_empty : Lzero = ∅
  · have huniv : Lplus = Finset.univ := Finset.eq_univ_iff_forall.mpr fun l ↦ by
      by_contra hnl
      exact Finset.eq_empty_iff_forall_notMem.mp hL0_empty l (Finset.mem_filter.mpr
        ⟨Finset.mem_univ l, fun hpos ↦ hnl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hpos⟩)⟩)
    have hS₂₀ (i₁ i₂ : n) : ∑ l, α2 l * ((zHat l).ofLp i₁ * (zHat l).ofLp i₂) = S₂ i₁ i₂ := by
      simpa [← congrFun (congrFun hS₂_eq i₁) i₂, Matrix.sum_apply, Matrix.vecMulVec_apply] using
        Finset.sum_congr rfl fun l _ ↦ hmom_Lp l (huniv ▸ Finset.mem_univ l) i₁ i₂
    let ℙ₀ := finWeightedDirac Finset.univ α2 zHat
    have hℙ₀ := hasSecondMomentDist_finWeightedDirac (fun l _ ↦ sq_nonneg (vecAlpha (u l)))
      zHat μ S₂ (by rw [← huniv, hα_sum]) (by rw [← huniv, hmean_Lp]) hS₂₀
    have hint₀ : ∫ z, approxError A b Qw Qy z ∂ℙ₀ = S₀ := by
      rw [integral_finWeightedDirac (fun l _ ↦ sq_nonneg (vecAlpha (u l)))]; simp_rw [smul_eq_mul]
      rw [← huniv]
    exact ⟨S₀, 0, le_rfl, hobj_le, fun ε _ ↦ ⟨ℙ₀, hℙ₀, by rw [hint₀, mul_zero, sub_zero]⟩⟩
  · let N : ℝ := (Lzero.card : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hL0_empty).card_pos
    let μVec : EuclideanSpace ℝ n := WithLp.toLp 2 μ
    let βVec : Fin r → EuclideanSpace ℝ n := fun l ↦ WithLp.toLp 2 (vecBeta (u l))
    obtain ⟨C, hC0, hC⟩ := exists_abs_approxError_le hcr hd Qw Qy
    let K₁ : ℝ := ∑ l ∈ Lplus, α2 l * |approxError A b Qw Qy (μVec + √2 • (zHat l - μVec))|
    let K₂ : ℝ := ∑ l ∈ Lzero, (C * ‖μVec‖ + C * √(2 * N) * ‖βVec l‖) / (2 * N)
    have hK0 : 0 ≤ |S₀| + K₁ + K₂ := add_nonneg (add_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _)))
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
    refine ⟨S₀, |S₀| + K₁ + K₂, hK0, hobj_le, fun ε ⟨hε0, hε1⟩ ↦ ?_⟩
    let c : ℝ := √(2 * N) / ε
    let w₁ : Fin r → ℝ := fun l ↦ (1 - ε ^ 2) * α2 l
    let w₂ : Fin r → ℝ := fun l ↦ (ε ^ 2 / 2) * α2 l
    let w₃ : Fin r → ℝ := fun _ ↦ ε ^ 2 / (4 * N)
    let x₂ : Fin r → EuclideanSpace ℝ n := fun l ↦ μVec + √2 • (zHat l - μVec)
    let x₃ : Fin r → EuclideanSpace ℝ n := fun l ↦ μVec + c • βVec l
    let x₄ : Fin r → EuclideanSpace ℝ n := fun l ↦ μVec - c • βVec l
    let s := (Lplus.disjSum Lplus).disjSum (Lzero.disjSum Lzero)
    let w := Sum.elim (Sum.elim w₁ w₂) (Sum.elim w₃ w₃)
    let x := Sum.elim (Sum.elim zHat x₂) (Sum.elim x₃ x₄)
    let ℙε := finWeightedDirac s w x
    have hw0 : ∀ p ∈ s, 0 ≤ w p := by
      rintro ((l | l) | (l | l)) _ <;> dsimp only [w, w₁, w₂, w₃, Sum.elim_inl, Sum.elim_inr]
      · exact mul_nonneg (by nlinarith) (sq_nonneg _)
      · exact mul_nonneg (by positivity) (sq_nonneg _)
      all_goals positivity
    have hx₂ (l i) : (x₂ l).ofLp i = μ i + √2 * ((zHat l).ofLp i - μ i) := by simp [x₂, μVec]
    have hx₃ (l i) : (x₃ l).ofLp i = μ i + c * vecBeta (u l) i := by simp [x₃, μVec, βVec]
    have hx₄ (l i) : (x₄ l).ofLp i = μ i - c * vecBeta (u l) i := by simp [x₄, μVec, βVec]
    have hw_sum : ∑ p ∈ s, w p = 1 := by
      simp only [s, w, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, w₁, w₂, w₃,
        ← Finset.mul_sum, hα_sum, mul_one, Finset.sum_const, nsmul_eq_mul]
      change (1 - ε ^ 2) + ε ^ 2 / 2 + (N * (ε ^ 2 / (4 * N)) + N * (ε ^ 2 / (4 * N))) = 1
      field_simp [hN_pos.ne']; ring
    have hμ_coord (i : n) : ∑ l ∈ Lplus, α2 l * (zHat l).ofLp i = μ i := by
      simpa [Finset.sum_apply, smul_eq_mul] using congrFun hmean_Lp i
    have hm_sum : ∑ p ∈ s, w p • (x p).ofLp = μ := by
      ext i; simp only [s, w, x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_disjSum,
        Sum.elim_inl, Sum.elim_inr, hx₂, hx₃, hx₄, w₁, w₂, w₃]
      have h1_part : ∑ l ∈ Lplus, (1 - ε ^ 2) * α2 l * (zHat l).ofLp i +
          ∑ l ∈ Lplus, ε ^ 2 / 2 * α2 l * (μ i + √2 * ((zHat l).ofLp i - μ i)) =
          (1 - ε ^ 2 / 2) * μ i := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun l _ ↦ show
            (1 - ε ^ 2) * α2 l * (zHat l).ofLp i +
              ε ^ 2 / 2 * α2 l * (μ i + √2 * ((zHat l).ofLp i - μ i)) =
              (1 - ε ^ 2 + ε ^ 2 * √2 / 2) * (α2 l * (zHat l).ofLp i) +
                (ε ^ 2 / 2 - ε ^ 2 * √2 / 2) * μ i * α2 l by ring,
          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ_coord i, hα_sum]; ring
      have h2_part : ∑ l ∈ Lzero, ε ^ 2 / (4 * N) * (μ i + c * vecBeta (u l) i) +
          ∑ l ∈ Lzero, ε ^ 2 / (4 * N) * (μ i - c * vecBeta (u l) i) = ε ^ 2 / 2 * μ i := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun l _ ↦ show
            ε ^ 2 / (4 * N) * (μ i + c * vecBeta (u l) i) +
              ε ^ 2 / (4 * N) * (μ i - c * vecBeta (u l) i) = ε ^ 2 / (2 * N) * μ i by ring,
          Finset.sum_const, nsmul_eq_mul]
        change N * (ε ^ 2 / (2 * N) * μ i) = ε ^ 2 / 2 * μ i; field_simp [hN_pos.ne']
      rw [h1_part, h2_part]; ring
    have hS₂_sum (i₁ i₂ : n) : ∑ p ∈ s, w p * ((x p).ofLp i₁ * (x p).ofLp i₂) = S₂ i₁ i₂ := by
      have hsqrt2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hc2 : ε ^ 2 / (2 * N) * c ^ 2 = 1 := by
        dsimp only [c]; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hN_pos.ne', hε0.ne']
      simp only [s, w, x, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]
      have h1_part : ∑ l ∈ Lplus, w₁ l * ((zHat l).ofLp i₁ * (zHat l).ofLp i₂) +
          ∑ l ∈ Lplus, w₂ l * ((x₂ l).ofLp i₁ * (x₂ l).ofLp i₂) =
          (∑ l ∈ Lplus, vecBeta (u l) i₁ * vecBeta (u l) i₂) - (ε ^ 2 / 2) * (μ i₁ * μ i₂) := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun l _ ↦ show
          w₁ l * ((zHat l).ofLp i₁ * (zHat l).ofLp i₂) + w₂ l * ((x₂ l).ofLp i₁ * (x₂ l).ofLp i₂) =
            α2 l * ((zHat l).ofLp i₁ * (zHat l).ofLp i₂) +
              (ε ^ 2 / 2 * (1 - √2) ^ 2 * (μ i₁ * μ i₂)) * α2 l +
              (ε ^ 2 / 2 * √2 * (1 - √2) * μ i₁) * (α2 l * (zHat l).ofLp i₂) +
              (ε ^ 2 / 2 * √2 * (1 - √2) * μ i₂) * (α2 l * (zHat l).ofLp i₁) by
          simp only [w₁, w₂, hx₂]; ring_nf; rw [hsqrt2]; ring,
          Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_congr rfl fun l hl ↦ hmom_Lp l hl i₁ i₂, hα_sum, hμ_coord i₂, hμ_coord i₁]
        ring_nf; rw [hsqrt2]; ring
      have h2_part : ∑ l ∈ Lzero, w₃ l * ((x₃ l).ofLp i₁ * (x₃ l).ofLp i₂) +
          ∑ l ∈ Lzero, w₃ l * ((x₄ l).ofLp i₁ * (x₄ l).ofLp i₂) =
          (ε ^ 2 / 2) * (μ i₁ * μ i₂) + ∑ l ∈ Lzero, vecBeta (u l) i₁ * vecBeta (u l) i₂ := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun l _ ↦ show
          w₃ l * ((x₃ l).ofLp i₁ * (x₃ l).ofLp i₂) + w₃ l * ((x₄ l).ofLp i₁ * (x₄ l).ofLp i₂) =
            ε ^ 2 / (2 * N) * (μ i₁ * μ i₂) + vecBeta (u l) i₁ * vecBeta (u l) i₂ by
          simp only [w₃, hx₃, hx₄]; linear_combination (vecBeta (u l) i₁ * vecBeta (u l) i₂) * hc2,
          Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        change N * (ε ^ 2 / (2 * N) * (μ i₁ * μ i₂)) + _ = _
        rw [show N * (ε ^ 2 / (2 * N) * (μ i₁ * μ i₂)) = (ε ^ 2 / 2) * (μ i₁ * μ i₂) by
          field_simp [hN_pos.ne']]
      have hS₂_entry := congrFun (congrFun hS₂_eq i₁) i₂
      simp only [Matrix.sum_apply, Matrix.vecMulVec_apply] at hS₂_entry
      rw [h1_part, h2_part, ← hS₂_entry, ← Finset.sum_filter_add_sum_filter_not Finset.univ pPos]
      ring
    have hℙε := hasSecondMomentDist_finWeightedDirac hw0 x μ S₂ hw_sum hm_sum hS₂_sum
    let R₁ : ℝ := ∑ l ∈ Lplus, w₂ l * approxError A b Qw Qy (x₂ l)
    let R₂ : ℝ := (∑ l ∈ Lzero, w₃ l * approxError A b Qw Qy (x₃ l)) +
      ∑ l ∈ Lzero, w₃ l * approxError A b Qw Qy (x₄ l)
    have hintε : ∫ z, approxError A b Qw Qy z ∂ℙε = (1 - ε ^ 2) * S₀ + R₁ + R₂ := by
      rw [integral_finWeightedDirac hw0]
      simp only [s, w, x, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, smul_eq_mul]
      rw [show ∑ l ∈ Lplus, w₁ l * approxError A b Qw Qy (zHat l) = (1 - ε ^ 2) * S₀ by
        simp_rw [w₁, mul_assoc, ← Finset.mul_sum, S₀]]
    have hR1 : |R₁| ≤ ε * K₁ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ ↦ ?_).trans_eq
        (Finset.mul_sum _ _ _).symm)
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _)), mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have hR2 : |R₂| ≤ ε * K₂ := by
      have hterm (l : Fin r) (z : EuclideanSpace ℝ n) (hzn : ‖z‖ ≤ ‖μVec‖ + c * ‖βVec l‖) :
          |w₃ l * approxError A b Qw Qy z| ≤
            ε * ((C * ‖μVec‖ + C * √(2 * N) * ‖βVec l‖) / (4 * N)) := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ w₃ l by dsimp only [w₃]; positivity)]
        have h1 : ε ^ 2 / (4 * N) * (C * ‖μVec‖) ≤ ε * (C * ‖μVec‖ / (4 * N)) := by
          have := mul_le_mul_of_nonneg_right (show ε ^ 2 ≤ ε by nlinarith)
            (by positivity : 0 ≤ C * ‖μVec‖ / (4 * N))
          linarith [show ε ^ 2 / (4 * N) * (C * ‖μVec‖) = ε ^ 2 * (C * ‖μVec‖ / (4 * N)) by ring]
        have h2 : ε ^ 2 / (4 * N) * (C * c * ‖βVec l‖) =
            ε * (C * √(2 * N) * ‖βVec l‖ / (4 * N)) := by
          dsimp only [c]; field_simp [hN_pos.ne', hε0.ne']
        refine (mul_le_mul_of_nonneg_left ((hC z).trans (mul_le_mul_of_nonneg_left hzn hC0))
          (by dsimp only [w₃]; positivity)).trans ?_
        dsimp only [w₃]
        linarith [show ε ^ 2 / (4 * N) * (C * (‖μVec‖ + c * ‖βVec l‖)) =
            ε ^ 2 / (4 * N) * (C * ‖μVec‖) + ε ^ 2 / (4 * N) * (C * c * ‖βVec l‖) by ring,
          show ε * ((C * ‖μVec‖ + C * √(2 * N) * ‖βVec l‖) / (4 * N)) =
            ε * (C * ‖μVec‖ / (4 * N)) + ε * (C * √(2 * N) * ‖βVec l‖ / (4 * N)) by ring]
      have hc0 : 0 ≤ c := by dsimp only [c]; positivity
      refine ((abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
        (Finset.abs_sum_le_sum_abs _ _))).trans ?_
      rw [← Finset.sum_add_distrib, show ε * K₂ = ∑ l ∈ Lzero,
        ε * ((C * ‖μVec‖ + C * √(2 * N) * ‖βVec l‖) / (2 * N)) from Finset.mul_sum _ _ _]
      exact Finset.sum_le_sum fun l _ ↦ (add_le_add
        (hterm l (x₃ l) ((norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hc0])))
        (hterm l (x₄ l) ((norm_sub_le _ _).trans
          (by rw [norm_smul, Real.norm_of_nonneg hc0])))).trans_eq (by ring)
    exact ⟨ℙε, hℙε, hintε ▸ sub_eps_le_perturbed hε0.le hε1.le hR1 hR2⟩

/-- Every feasible conic matrix has objective at most `exactDirectionalBound A b Qw Qy μ S₂`. -/
theorem exactConicObj_le_exactDirectionalBound {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (Qw Qy : Matrix n n ℝ) {μ : n → ℝ}
    {S₂ : Matrix n n ℝ} {M : SymmFrobenius (ExactBlockIdx m n)}
    (hM : ExactConicFeasible A b Qy μ S₂ M) :
    (Qwᵀ * blockYw M).trace - b ⬝ᵥ blockPy M ≤ exactDirectionalBound A b Qw Qy μ S₂ := by
  obtain ⟨S₀, K, _, hobj, hpert⟩ :=
    exists_hasSecondMomentDist_of_exactConicFeasible hcr hd Qw Qy hM
  have hbdd := bddAbove_exactDirectionalBound hcr hd Qw Qy μ S₂
  by_contra hgt; push Not at hgt
  set δ := ((Qwᵀ * blockYw M).trace - b ⬝ᵥ blockPy M) - exactDirectionalBound A b Qw Qy μ S₂
  let ε : ℝ := min (1 / 2) (δ / (2 * (K + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hgt) (by linarith))
  obtain ⟨ℙ, hℙ, hI⟩ := hpert ε ⟨hε_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
  have hI_le : ∫ z, approxError A b Qw Qy z ∂ℙ ≤ exactDirectionalBound A b Qw Qy μ S₂ := by
    rw [exactDirectionalBound_def]; exact le_csSup hbdd ⟨ℙ, hℙ, rfl⟩
  have hK1 : K + 1 ≠ 0 := by linarith
  have h2 : ε * (K + 1) ≤ δ / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (by linarith)).trans_eq (by field_simp [hK1])
  nlinarith

/-- The conic objective set in `conicErrorBound` is bounded above under complete recourse and
dual feasibility. -/
theorem bddAbove_conicErrorBound {m n : Type*} [Fintype m] [Fintype n] {A : Matrix n m ℝ}
    {b : m → ℝ} (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty)
    (Qw Qy : Matrix n n ℝ) (μ : n → ℝ) (S₂ : Matrix n n ℝ) :
    BddAbove {v : ℝ | ∃ M : SymmFrobenius (ExactBlockIdx m n),
      ExactConicFeasible A b Qy μ S₂ M ∧ (Qwᵀ * blockYw M).trace - b ⬝ᵥ blockPy M = v} :=
  ⟨exactDirectionalBound A b Qw Qy μ S₂, fun _ ⟨_, hM, hv⟩ ↦
    hv ▸ exactConicObj_le_exactDirectionalBound hcr hd Qw Qy hM⟩

private lemma trace_mul_of_integral_vecMulVec {Ω α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace Ω] {ℙ : Measure Ω} (C : Matrix α β ℝ) (X : Matrix β α ℝ)
    (f : Ω → β → ℝ) (g : Ω → α → ℝ) (hf : ∀ j, MemLp (fun ω ↦ f ω j) 2 ℙ)
    (hg : ∀ i, MemLp (fun ω ↦ g ω i) 2 ℙ) (hX : ∀ j i, X j i = ∫ ω, f ω j * g ω i ∂ℙ) :
    Integrable (fun ω ↦ (C * Matrix.vecMulVec (f ω) (g ω)).trace) ℙ ∧
      (C * X).trace = ∫ ω, (C * Matrix.vecMulVec (f ω) (g ω)).trace ∂ℙ := by
  have hint (j i) : Integrable (fun ω ↦ f ω j * g ω i) ℙ := (hf j).integrable_mul (hg i)
  refine ⟨?_, ?_⟩
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
    exact integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ (hint _ _).const_mul _
  · calc (C * X).trace = ∑ i, ∑ j, ∫ ω, C i j * (f ω j * g ω i) ∂ℙ := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hX, integral_const_mul]
      _ = ∑ i, ∫ ω, ∑ j, C i j * (f ω j * g ω i) ∂ℙ := Finset.sum_congr rfl fun i _ ↦
          (integral_finsetSum _ fun j _ ↦ (hint j i).const_mul (C i j)).symm
      _ = ∫ ω, ∑ i, ∑ j, C i j * (f ω j * g ω i) ∂ℙ := (integral_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ (hint j i).const_mul (C i j)).symm
      _ = ∫ ω, (C * Matrix.vecMulVec (f ω) (g ω)).trace ∂ℙ := integral_congr_ae
          (Filter.Eventually.of_forall fun _ ↦ by
            simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply])

private lemma exists_exactConicFeasible_of_hasSecondMomentDist {m n : Type*} [Fintype m]
    [Fintype n] {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (Qw Qy : Matrix n n ℝ)
    {ℙ : Measure (EuclideanSpace ℝ n)} {μ : n → ℝ} {S₂ : Matrix n n ℝ}
    (hℙ : HasSecondMomentDist ℙ μ S₂) :
    ∃ M : SymmFrobenius (ExactBlockIdx m n), ExactConicFeasible A b Qy μ S₂ M ∧
      (Qwᵀ * blockYw M).trace - b ⬝ᵥ blockPy M = ∫ z, approxError A b Qw Qy z ∂ℙ := by
  classical
  rw [hasSecondMomentDist_iff] at hℙ; have : IsProbabilityMeasure ℙ := hℙ.1
  obtain ⟨y_sel, _, _, hy_meas, hy_opt, hy_bd⟩ := exists_measurable_primal_selector hcr hd
  obtain ⟨w_sel, hw_meas, hw_opt⟩ := exists_measurable_dual_selector_id hcr hd
  obtain ⟨Rw, _, hRw⟩ := exists_norm_le_of_mem_dualPolyhedron hcr b
  obtain ⟨Lw, hLw⟩ := mulVec_toLp_clm Qw; obtain ⟨Ly, hLy⟩ := mulVec_toLp_clm Qy
  let Tw (z : EuclideanSpace ℝ n) : EuclideanSpace ℝ n := WithLp.toLp 2 (Qw *ᵥ z.ofLp)
  let Ty (z : EuclideanSpace ℝ n) : EuclideanSpace ℝ n := WithLp.toLp 2 (Qy *ᵥ z.ofLp)
  let wFun (z : EuclideanSpace ℝ n) : n → ℝ := w_sel (Tw z); let yFun z : m → ℝ := y_sel (Ty z)
  let sFun (z : EuclideanSpace ℝ n) : n → ℝ := A *ᵥ yFun z - Qy *ᵥ z.ofLp
  have hTw_mem : MemLp Tw 2 ℙ := by simpa [Tw, congrFun hLw] using Lw.comp_memLp' hℙ.2.1
  have hTy_mem : MemLp Ty 2 ℙ := by simpa [Ty, congrFun hLy] using Ly.comp_memLp' hℙ.2.1
  have hw_mem : MemLp wFun 2 ℙ := memLp_two_of_measurable_norm_le hw_meas
    (fun z ↦ hRw (w_sel z) (hw_opt z).1) hTw_mem.aestronglyMeasurable.aemeasurable
  have hy_mem : MemLp yFun 2 ℙ := memLp_two_of_measurable_norm_le_mul hy_meas hy_bd hTy_mem
  let v (z : EuclideanSpace ℝ n) := packBlockVec 1 z.ofLp (wFun z) (yFun z) (sFun z)
  have hz_coord (k : n) : MemLp (fun z : EuclideanSpace ℝ n ↦ z.ofLp k) 2 ℙ := by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj, id_eq] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hℙ.2.1
  have hw_coord (i : n) : MemLp (fun z ↦ wFun z i) 2 ℙ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).comp_memLp' hw_mem
  have hy_coord (j : m) : MemLp (fun z ↦ yFun z j) 2 ℙ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) j).comp_memLp' hy_mem
  have hs_coord (i : n) : MemLp (fun z ↦ sFun z i) 2 ℙ := by
    rw [show (fun z ↦ sFun z i) = (fun z ↦ ∑ j, A i j * yFun z j) - fun z ↦ ∑ k, Qy i k * z.ofLp k
      from funext fun z ↦ by simp [sFun, Matrix.mulVec, dotProduct]]
    exact (memLp_finsetSum Finset.univ fun j _ ↦ (hy_coord j).const_mul (A i j)).sub
      (memLp_finsetSum Finset.univ fun k _ ↦ (hz_coord k).const_mul (Qy i k))
  have hcoord : ∀ idx : ExactBlockIdx m n, MemLp (fun z ↦ (v z).ofLp idx) 2 ℙ
    | .inl () => by
        rw [show (fun z ↦ (v z).ofLp (.inl ())) = fun _ ↦ (1 : ℝ) from funext fun z ↦ by simp [v]]
        exact memLp_const (1 : ℝ)
    | .inr (.inl i) => by simp only [v, ofLp_packBlockVec_beta]; exact hz_coord i
    | .inr (.inr (.inl i)) => by simp only [v, ofLp_packBlockVec_gammaW]; exact hw_coord i
    | .inr (.inr (.inr (.inl j))) => by simp only [v, ofLp_packBlockVec_gammaY]; exact hy_coord j
    | .inr (.inr (.inr (.inr i))) => by simp only [v, ofLp_packBlockVec_gammaS]; exact hs_coord i
  have hv_mem : MemLp v 2 ℙ := by
    rw [show v = fun z ↦ ∑ idx : ExactBlockIdx m n,
        (v z).ofLp idx • EuclideanSpace.single idx (1 : ℝ) from funext fun z ↦ by
      ext (⟨⟩ | i | i | j | i) <;> simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]]
    exact memLp_finsetSum Finset.univ fun idx _ ↦ by
      simpa only [Function.comp_def, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply] using ((ContinuousLinearMap.id ℝ ℝ).smulRight
          (EuclideanSpace.single idx (1 : ℝ))).comp_memLp' (hcoord idx)
  let M : SymmFrobenius (ExactBlockIdx m n) :=
    SymmFrobenius.ofIsSymm (ProbabilityTheory.secondMomentMatrix ℙ v)
      (ProbabilityTheory.secondMomentMatrix_transpose ℙ v)
  have hcone : M ∈ exactBlockCone m n := integral_outerSelf_mem_exactBlockCone v hv_mem
    (Filter.Eventually.of_forall fun z ↦ by simp [v])
    (Filter.Eventually.of_forall fun z i ↦ by
      have hw0 := (hw_opt (Tw z)).1
      rw [mem_dualPolyhedron_iff, LinearProgramming.isUnrestrictedIneqDualFeasible_iff] at hw0
      simp only [v, vecGammaW_packBlockVec]; exact hw0.2 i)
    (Filter.Eventually.of_forall fun z i ↦ by
      have hy0 := (hy_opt (Ty z)).1
      rw [mem_recoursePrimalFeasible_iff,
        LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff] at hy0
      have hyi := hy0 i; simp only [Ty] at hyi
      simp only [v, vecGammaS_packBlockVec, sFun, Pi.sub_apply]; linarith)
  have hM_entry (p q : ExactBlockIdx m n) :
      M.toMatrix p q = ∫ z, (v z).ofLp p * (v z).ofLp q ∂ℙ := rfl
  have h1 : blockScalar M = 1 := by rw [blockScalar_def, hM_entry]; simp [v]
  have hμ : blockMu M = μ := by
    ext i; rw [blockMu_apply, hM_entry, ← hℙ.2.2.1]
    simpa [v, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hℙ.2.1.integrable one_le_two)
  have hS2 : blockSigma M = S₂ := by
    ext i j; rw [blockSigma_apply, hM_entry]
    simpa [v, ProbabilityTheory.secondMomentMatrix_apply] using congrFun (congrFun hℙ.2.2.2 i) j
  have hpw (j : m) : (Aᵀ *ᵥ blockPw M) j = b j := by
    have hsum : (Aᵀ *ᵥ blockPw M) j = ∑ i : n, ∫ z, A i j * wFun z i ∂ℙ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, blockPw_apply, hM_entry, v,
        ofLp_packBlockVec_gammaW, ofLp_packBlockVec_inl, mul_one]
      exact Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm
    rw [hsum, ← integral_finsetSum _ fun i _ ↦ ((hw_coord i).integrable one_le_two).const_mul _]
    have hpt (z) : (∑ i : n, A i j * wFun z i) = b j := by
      have hw0 := (hw_opt (Tw z)).1
      rw [mem_dualPolyhedron_iff, LinearProgramming.isUnrestrictedIneqDualFeasible_iff] at hw0
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, wFun] using congrFun hw0.1 j
    simp [hpt]
  have hXw (j : m) : (Aᵀ * blockXw M * A) j j = b j ^ 2 := by
    let aj : Matrix n n ℝ := Matrix.vecMulVec (fun i ↦ A i j) (fun i ↦ A i j)
    have htr (X : Matrix n n ℝ) : (Aᵀ * X * A) j j = (aj * X).trace := by
      simp only [aj, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.vecMulVec_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [htr, (trace_mul_of_integral_vecMulVec aj (blockXw M) wFun wFun hw_coord hw_coord
      (fun _ _ ↦ by rw [blockXw_apply, hM_entry]; simp [v])).2]
    have hpt (z) : (aj * Matrix.vecMulVec (wFun z) (wFun z)).trace = b j ^ 2 := by
      have hw0 := (hw_opt (Tw z)).1
      rw [mem_dualPolyhedron_iff, LinearProgramming.isUnrestrictedIneqDualFeasible_iff] at hw0
      rw [← htr, transpose_mul_vecMulVec_mul_self, congrFun hw0.1 j]
    simp [hpt]
  have hint_eq (z) : A *ᵥ yFun z = Qy *ᵥ z.ofLp + sFun z := by dsimp only [sFun]; abel
  have hxy_int : (Aᵀ * A * blockXy M).trace = ∫ z, (A *ᵥ yFun z) ⬝ᵥ (A *ᵥ yFun z) ∂ℙ := by
    rw [(trace_mul_of_integral_vecMulVec (Aᵀ * A) (blockXy M) yFun yFun hy_coord hy_coord
      (fun _ _ ↦ by rw [blockXy_apply, hM_entry]; simp [v])).2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ trace_ata_mul_vecMulVec A _)
  have hys1 : (Aᵀ * A * blockXy M).trace = (A * (blockYy M * Qyᵀ + (blockZsy M)ᵀ)).trace := by
    have htr1 (Y : Matrix m n ℝ) : (A * (Y * Qyᵀ)).trace = (Qyᵀ * A * Y).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle A Y Qyᵀ]
    have htr2 (Z : Matrix n m ℝ) : (A * Zᵀ).trace = (Aᵀ * Z).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.trace_mul_comm]
    obtain ⟨hi1, hA1'⟩ := trace_mul_of_integral_vecMulVec (Qyᵀ * A) (blockYy M) yFun
      (fun z ↦ z.ofLp) hy_coord hz_coord (fun _ _ ↦ by rw [blockYy_apply, hM_entry]; simp [v])
    obtain ⟨hi2, hA2'⟩ := trace_mul_of_integral_vecMulVec Aᵀ (blockZsy M) sFun yFun
      hs_coord hy_coord (fun _ _ ↦ by rw [blockZsy_apply, hM_entry]; simp [v])
    rw [Matrix.mul_add, Matrix.trace_add, htr1, htr2, hA1', hA2', ← integral_add hi1 hi2, hxy_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); dsimp only
    rw [← htr1, ← htr2, ← Matrix.trace_add, ← Matrix.mul_add,
      trace_a_mul_vecMulVec_add A Qy (yFun z) z.ofLp (sFun z), hint_eq z]
  have hys2 : (Aᵀ * A * blockXy M).trace =
      (blockXs M).trace + 2 * (Qyᵀ * blockYs M).trace + (Qyᵀ * Qy * S₂).trace := by
    rw [← hS2, ← Matrix.one_mul (blockXs M)]
    obtain ⟨hi1, h1_int⟩ := trace_mul_of_integral_vecMulVec (1 : Matrix n n ℝ) (blockXs M)
      sFun sFun hs_coord hs_coord (fun _ _ ↦ by rw [blockXs_apply, hM_entry]; simp [v])
    obtain ⟨hi2', h2_int'⟩ := trace_mul_of_integral_vecMulVec Qyᵀ (blockYs M) sFun
      (fun z ↦ z.ofLp) hs_coord hz_coord (fun _ _ ↦ by rw [blockYs_apply, hM_entry]; simp [v])
    obtain ⟨hi3, h3_int⟩ := trace_mul_of_integral_vecMulVec (Qyᵀ * Qy) (blockSigma M)
      (fun z : EuclideanSpace ℝ n ↦ z.ofLp) (fun z : EuclideanSpace ℝ n ↦ z.ofLp)
      hz_coord hz_coord (fun _ _ ↦ by rw [blockSigma_apply, hM_entry]; simp [v])
    have hi12 : Integrable (fun z ↦ ((1 : Matrix n n ℝ) * Matrix.vecMulVec (sFun z) (sFun z)).trace
        + 2 * (Qyᵀ * Matrix.vecMulVec (sFun z) z.ofLp).trace) ℙ := hi1.add (hi2'.const_mul 2)
    have h2_int : 2 * (Qyᵀ * blockYs M).trace =
        ∫ z, 2 * (Qyᵀ * Matrix.vecMulVec (sFun z) z.ofLp).trace ∂ℙ := by
      rw [h2_int', ← integral_const_mul]
    rw [h1_int, h2_int, h3_int, ← integral_add hi1 (hi2'.const_mul 2), ← integral_add hi12 hi3,
      hxy_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); dsimp only
    rw [hint_eq z, Matrix.one_mul]; exact (trace_ys_sigma_vecMulVec Qy z.ofLp (sFun z)).symm
  have hobj : (Qwᵀ * blockYw M).trace - b ⬝ᵥ blockPy M = ∫ z, approxError A b Qw Qy z ∂ℙ := by
    have h1_int : (Qwᵀ * blockYw M).trace = ∫ z, recourseValue A b (Tw z) ∂ℙ := by
      rw [(trace_mul_of_integral_vecMulVec Qwᵀ (blockYw M) wFun (fun z ↦ z.ofLp)
        hw_coord hz_coord (fun _ _ ↦ by rw [blockYw_apply, hM_entry]; simp [v])).2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); dsimp only
      have hval := (hw_opt (Tw z)).2; rw [recourseDualObj_apply] at hval
      rw [trace_transpose_mul_vecMulVec, ← hval]
    have h2_int : b ⬝ᵥ blockPy M = ∫ z, recourseValue A b (Ty z) ∂ℙ := by
      rw [show b ⬝ᵥ blockPy M = ∑ j : m, ∫ z, b j * yFun z j ∂ℙ by
        simp [dotProduct, blockPy_apply, hM_entry, v, integral_const_mul],
        ← integral_finsetSum _ fun j _ ↦ ((hy_coord j).integrable one_le_two).const_mul _]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); dsimp only
      have hval := (hy_opt (Ty z)).2; rw [recoursePrimalObj_apply] at hval
      rw [← hval]; simp [yFun, dotProduct]
    rw [h1_int, h2_int, ← integral_sub (integrable_recourseValue hcr hd
        (hTw_mem.integrable one_le_two)) (integrable_recourseValue hcr hd
        (hTy_mem.integrable one_le_two))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ (approxError_apply _ _ _ _ z).symm)
  exact ⟨M, ⟨hcone, h1, hμ, hS2, hpw, hXw, hys1, hys2⟩, hobj⟩

/-- Tightness (`conicErrorBound ≤ exactDirectionalBound`): every conic optimal value is bounded
above by the worst-case expected recourse approximation error. -/
theorem conicErrorBound_le_exactDirectionalBound {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (Qw Qy : Matrix n n ℝ) (μ : n → ℝ) (S₂ : Matrix n n ℝ) :
    conicErrorBound A b Qw Qy μ S₂ ≤ exactDirectionalBound A b Qw Qy μ S₂ := by
  by_cases hne : {v : ℝ | ∃ M : SymmFrobenius (ExactBlockIdx m n),
      ExactConicFeasible A b Qy μ S₂ M ∧ (Qwᵀ * blockYw M).trace - b ⬝ᵥ blockPy M = v}.Nonempty
  · rw [conicErrorBound_def]; exact csSup_le hne fun _ ⟨M, hM, hv⟩ ↦
      hv ▸ exactConicObj_le_exactDirectionalBound hcr hd Qw Qy hM
  · have hP_empty : ¬ {v : ℝ | ∃ ℙ : Measure (EuclideanSpace ℝ n),
        HasSecondMomentDist ℙ μ S₂ ∧ (∫ z, approxError A b Qw Qy z ∂ℙ) = v}.Nonempty := by
      rintro ⟨_, ℙ, hℙ, rfl⟩
      obtain ⟨M, hM, _⟩ := exists_exactConicFeasible_of_hasSecondMomentDist hcr hd Qw Qy hℙ
      exact hne ⟨_, M, hM, rfl⟩
    rw [conicErrorBound_def, exactDirectionalBound_def,
      Set.not_nonempty_iff_eq_empty.mp hne, Set.not_nonempty_iff_eq_empty.mp hP_empty]

/-- Conic relaxation bound: `exactDirectionalBound A b Qw Qy μ S₂ ≤
conicErrorBound A b Qw Qy μ S₂`. -/
theorem exactDirectionalBound_le_conicErrorBound {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (Qw Qy : Matrix n n ℝ) (μ : n → ℝ) (S₂ : Matrix n n ℝ) :
    exactDirectionalBound A b Qw Qy μ S₂ ≤ conicErrorBound A b Qw Qy μ S₂ := by
  by_cases hne : {v : ℝ | ∃ ℙ : Measure (EuclideanSpace ℝ n),
      HasSecondMomentDist ℙ μ S₂ ∧ (∫ z, approxError A b Qw Qy z ∂ℙ) = v}.Nonempty
  · rw [exactDirectionalBound_def]; refine csSup_le hne fun _ ⟨ℙ, hℙ, hv⟩ ↦ ?_
    obtain ⟨M, hM, hobj⟩ := exists_exactConicFeasible_of_hasSecondMomentDist hcr hd Qw Qy hℙ
    rw [← hv, ← hobj]; exact le_csSup (bddAbove_conicErrorBound hcr hd Qw Qy μ S₂) ⟨M, hM, rfl⟩
  · have hC_empty : ¬ {v : ℝ | ∃ M : SymmFrobenius (ExactBlockIdx m n),
        ExactConicFeasible A b Qy μ S₂ M ∧ (Qwᵀ * blockYw M).trace - b ⬝ᵥ blockPy M = v}.Nonempty :=
      fun ⟨_, M, hM, _⟩ ↦ by
        obtain ⟨_, _, _, _, hpert⟩ :=
          exists_hasSecondMomentDist_of_exactConicFeasible hcr hd Qw Qy hM
        obtain ⟨ℙ, hℙ, _⟩ := hpert (1 / 2) ⟨by norm_num, by norm_num⟩; exact hne ⟨_, ℙ, hℙ, rfl⟩
    rw [exactDirectionalBound_def, conicErrorBound_def,
      Set.not_nonempty_iff_eq_empty.mp hne, Set.not_nonempty_iff_eq_empty.mp hC_empty]

/-- Exact conic equality for the directional worst-case approximation error bound:
`exactDirectionalBound A b Qw Qy μ S₂ = conicErrorBound A b Qw Qy μ S₂`. -/
theorem exactDirectionalBound_eq_conicErrorBound {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (Qw Qy : Matrix n n ℝ) (μ : n → ℝ) (S₂ : Matrix n n ℝ) :
    exactDirectionalBound A b Qw Qy μ S₂ = conicErrorBound A b Qw Qy μ S₂ :=
  le_antisymm (exactDirectionalBound_le_conicErrorBound hcr hd Qw Qy μ S₂)
    (conicErrorBound_le_exactDirectionalBound hcr hd Qw Qy μ S₂)

/-- Under complete recourse and dual feasibility, the exact distributionally robust bound on the
mean absolute recourse approximation error equals the maximum of the two directional conic bounds
`conicErrorBound A b (V * Vᵀ) 1 μ S₂` and `conicErrorBound A b 1 (V * Vᵀ) μ S₂`. -/
theorem exact_mae_bound {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype k]
    {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (V : Matrix n k ℝ) (μ : n → ℝ) (S₂ : Matrix n n ℝ) :
    exactMaeBound A b V μ S₂ =
      max (conicErrorBound A b (V * Vᵀ) 1 μ S₂) (conicErrorBound A b 1 (V * Vᵀ) μ S₂) := by
  by_cases hdist : ∃ ℙ₀ : Measure (EuclideanSpace ℝ n), HasSecondMomentDist ℙ₀ μ S₂
  · rw [exactMaeBound_eq_max hcr hd V μ S₂ hdist,
      exactDirectionalBound_eq_conicErrorBound hcr hd (V * Vᵀ) 1 μ S₂,
      exactDirectionalBound_eq_conicErrorBound hcr hd 1 (V * Vᵀ) μ S₂]
  · have hP : exactMaeBound A b V μ S₂ = 0 := by
      have hempty : {v : ℝ | ∃ ℙ : Measure (EuclideanSpace ℝ n),
          HasSecondMomentDist ℙ μ S₂ ∧ |∫ z, approxError A b (V * Vᵀ) 1 z ∂ℙ| = v} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨ℙ, hℙ, _⟩ ↦ hdist ⟨ℙ, hℙ⟩
      rw [exactMaeBound_def, hempty, Real.sSup_empty]
    have hDir (Qw Qy : Matrix n n ℝ) : exactDirectionalBound A b Qw Qy μ S₂ = 0 := by
      have hempty : {v : ℝ | ∃ ℙ : Measure (EuclideanSpace ℝ n),
          HasSecondMomentDist ℙ μ S₂ ∧ (∫ z, approxError A b Qw Qy z ∂ℙ) = v} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨ℙ, hℙ, _⟩ ↦ hdist ⟨ℙ, hℙ⟩
      rw [exactDirectionalBound_def, hempty, Real.sSup_empty]
    rw [hP, ← exactDirectionalBound_eq_conicErrorBound hcr hd (V * Vᵀ) 1 μ S₂,
      ← exactDirectionalBound_eq_conicErrorBound hcr hd 1 (V * Vᵀ) μ S₂,
      hDir (V * Vᵀ) 1, hDir 1 (V * Vᵀ), max_self]

/-- Covariance-parameterized exact distributionally robust MAE bound: over probability measures
`ℙ` on `EuclideanSpace ℝ n` with finite second moments, mean `μ`, and covariance matrix
`TauCeti.covMatrix ℙ = S_cov`, the worst-case mean absolute approximation error equals
`max (conicErrorBound A b (V * Vᵀ) 1 μ (S_cov + Matrix.vecMulVec μ μ))
  (conicErrorBound A b 1 (V * Vᵀ) μ (S_cov + Matrix.vecMulVec μ μ))`. -/
theorem exact_mae_bound_cov_add_outer {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype k] {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (V : Matrix n k ℝ) (μ : n → ℝ) (S_cov : Matrix n n ℝ) :
    sSup {v : ℝ | ∃ ℙ : Measure (EuclideanSpace ℝ n),
      IsProbabilityMeasure ℙ ∧ MemLp id 2 ℙ ∧ (∫ z : EuclideanSpace ℝ n, z ∂ℙ).ofLp = μ ∧
      TauCeti.covMatrix ℙ = S_cov ∧ |∫ z, approxError A b (V * Vᵀ) 1 z ∂ℙ| = v} =
    max (conicErrorBound A b (V * Vᵀ) 1 μ (S_cov + Matrix.vecMulVec μ μ))
      (conicErrorBound A b 1 (V * Vᵀ) μ (S_cov + Matrix.vecMulVec μ μ)) := by
  rw [← exact_mae_bound hcr hd V μ (S_cov + Matrix.vecMulVec μ μ), exactMaeBound_def]
  congr 1; ext v; simp only [hasSecondMomentDist_iff_covMatrix, and_assoc]
  exact exists_congr fun ℙ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_left fun _ ↦
      ⟨fun hcov ↦ by rw [hcov], fun hS ↦ (add_right_cancel hS).symm⟩

/-- Non-degenerate intended-domain instantiation on the two-node joint production-inventory
transshipment network `sampleTransshipmentProblem`: exhibits a non-Dirac two-point demand
distribution `ℙ` with nonzero covariance matrix and an orthonormal rank-one projection `V` such
that complete recourse, dual feasibility, `HasSecondMomentDist ℙ μ S₂`, `TauCeti.covMatrix ℙ ≠ 0`,
`Vᵀ * V = 1`, conic feasibility, and the exact conic MAE bound equality hold simultaneously. -/
theorem sampleTransshipmentProblem_exact_mae_bound_witness :
    let A₂ := transshipmentMatrix (Fin 2)
    let b := transshipmentCost sampleTransshipmentProblem.cbar sampleTransshipmentProblem.p
    let Row := Fin 2 ⊕ ((Fin 2 × Fin 2) ⊕ Fin 2)
    ∃ (ℙ : Measure (EuclideanSpace ℝ Row)) (μ : Row → ℝ) (S₂ : Matrix Row Row ℝ)
      (V : Matrix Row (Fin 1) ℝ), IsCompleteRecourse A₂ ∧ (dualPolyhedron A₂ b).Nonempty ∧
      HasSecondMomentDist ℙ μ S₂ ∧ TauCeti.covMatrix ℙ ≠ 0 ∧ Vᵀ * V = 1 ∧
      (∃ M, ExactConicFeasible A₂ b 1 μ S₂ M) ∧ (∃ M, ExactConicFeasible A₂ b (V * Vᵀ) μ S₂ M) ∧
      exactMaeBound A₂ b V μ S₂ =
        max (conicErrorBound A₂ b (V * Vᵀ) 1 μ S₂) (conicErrorBound A₂ b 1 (V * Vᵀ) μ S₂) := by
  intro A₂ b Row
  let x₀ := transshipmentRhs (0 : Fin 2 → Fin 2 → ℝ) ![0, 2]
  let x₁ := transshipmentRhs (0 : Fin 2 → Fin 2 → ℝ) ![2, 0]
  let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let x : Fin 2 → EuclideanSpace ℝ Row := ![x₀, x₁]
  let ℙ := finWeightedDirac Finset.univ w x
  let μ : Row → ℝ := Sum.elim (fun _ ↦ 1) 0
  let S₂ : Matrix Row Row ℝ := Matrix.of fun r₁ r₂ ↦ match r₁, r₂ with
    | .inl i, .inl j => if i = j then 2 else 0
    | _, _ => 0
  let V : Matrix Row (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = Sum.inl 0 then 1 else 0
  have hℙ : HasSecondMomentDist ℙ μ S₂ := by
    refine hasSecondMomentDist_finWeightedDirac (fun _ _ ↦ by norm_num [w]) x μ S₂ (by simp [w])
      ?_ ?_
    · ext (i | _)
      · fin_cases i <;> simp [Fin.sum_univ_two, Finset.sum_apply, w, x, x₀, x₁, μ]
      · simp [Fin.sum_univ_two, Finset.sum_apply, w, x, x₀, x₁, μ]
    · rintro (i₁ | _) (i₂ | _)
      · fin_cases i₁ <;> fin_cases i₂ <;> simp [Fin.sum_univ_two, w, x, x₀, x₁, S₂]
      all_goals simp [Fin.sum_univ_two, w, x, x₀, x₁, S₂]
  have hcov_ne : TauCeti.covMatrix ℙ ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun (hasSecondMomentDist_iff_covMatrix.mp hℙ).2.2.2 (Sum.inl 0))
      (Sum.inl 0)
    rw [h0] at h00; simp [S₂, μ, Matrix.vecMulVec_apply] at h00
  have hV : Vᵀ * V = 1 := by ext i j; fin_cases i; fin_cases j; simp [V, Matrix.mul_apply]
  have hcr := isCompleteRecourse_sampleTransshipmentProblem
  have hd := nonempty_dualPolyhedron_sampleTransshipmentProblem
  obtain ⟨M₁, hM₁, _⟩ := exists_exactConicFeasible_of_hasSecondMomentDist hcr hd (V * Vᵀ) 1 hℙ
  obtain ⟨M₂, hM₂, _⟩ := exists_exactConicFeasible_of_hasSecondMomentDist hcr hd 1 (V * Vᵀ) hℙ
  exact ⟨ℙ, μ, S₂, V, hcr, hd, hℙ, hcov_ne, hV, ⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩,
    exact_mae_bound hcr hd V μ S₂⟩

end ConicReformulation

/-! ### 2. Source discrepancy counterexamples -/

section Counterexamples

private lemma isCompleteRecourse_one_fin1 :
    IsCompleteRecourse (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [isCompleteRecourse_iff]; intro z; refine ⟨z.ofLp, ?_⟩
  rw [mem_recoursePrimalFeasible_iff, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
  intro _; simp

private lemma nonempty_dualPolyhedron_one_fin1 :
    (dualPolyhedron (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1]).Nonempty := ⟨![1], by
  rw [mem_dualPolyhedron_iff, LinearProgramming.isUnrestrictedIneqDualFeasible_iff]
  exact ⟨by simp, fun i ↦ by fin_cases i; norm_num⟩⟩

/-- Counterexample showing covariance versus raw second moment in the `(2, 2)` moment block: on
`n = m = Fin 1` with `A = 1`, `b = ![1]`, and `ℙ = (1/2) δ_{1/2} + (1/2) δ_{3/2}` of mean
`μ = ![1]`, `IsCompleteRecourse A` and `(dualPolyhedron A b).Nonempty` hold, `ℙ` satisfies
`HasSecondMomentDist ℙ μ S₂` with `S₂ = ![![5 / 4]]` (making `ExactConicFeasible A b 1 μ S₂`
feasible), whereas substituting `TauCeti.covMatrix ℙ = ![![1 / 4]]` renders `ExactConicFeasible`
infeasible. -/
theorem exactConicFeasible_cov_infeasible_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (b μ : Fin 1 → ℝ) (S₂ : Matrix (Fin 1) (Fin 1) ℝ)
      (ℙ : Measure (EuclideanSpace ℝ (Fin 1))),
      IsCompleteRecourse A ∧ (dualPolyhedron A b).Nonempty ∧ HasSecondMomentDist ℙ μ S₂ ∧
      (∃ M, ExactConicFeasible A b 1 μ S₂ M) ∧ TauCeti.covMatrix ℙ = ![![(1 / 4 : ℝ)]] ∧
      ¬ ∃ M, ExactConicFeasible A b 1 μ (TauCeti.covMatrix ℙ) M := by
  let S₂ : Matrix (Fin 1) (Fin 1) ℝ := ![![(5 / 4 : ℝ)]]
  let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1 / 2], WithLp.toLp 2 ![3 / 2]]
  let ℙ : Measure (EuclideanSpace ℝ (Fin 1)) := finWeightedDirac Finset.univ w x
  have hℙ : HasSecondMomentDist ℙ ![1] S₂ :=
    hasSecondMomentDist_finWeightedDirac (fun _ _ ↦ by norm_num [w]) x ![1] S₂ (by simp [w])
      (by ext i; fin_cases i; simp [Fin.sum_univ_two, Finset.sum_apply, w, x]; norm_num)
      (fun i j ↦ by fin_cases i; fin_cases j; simp [Fin.sum_univ_two, w, x, S₂]; norm_num)
  have hcov : TauCeti.covMatrix ℙ = ![![(1 / 4 : ℝ)]] := by
    have h00 := congrFun (congrFun (hasSecondMomentDist_iff_covMatrix.mp hℙ).2.2.2 0) 0
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, S₂, Matrix.cons_val_fin_one] at h00
    ext i j; fin_cases i; fin_cases j; change TauCeti.covMatrix ℙ 0 0 = 1 / 4; linarith
  obtain ⟨M₀, hM₀, _⟩ := exists_exactConicFeasible_of_hasSecondMomentDist
    isCompleteRecourse_one_fin1 nonempty_dualPolyhedron_one_fin1 1 1 hℙ
  refine ⟨1, ![1], ![1], S₂, ℙ, isCompleteRecourse_one_fin1, nonempty_dualPolyhedron_one_fin1,
    hℙ, ⟨M₀, hM₀⟩, hcov, fun ⟨M, hMcone, h1, hμ, hS2, _⟩ ↦ ?_⟩
  let q : ExactBlockIdx (Fin 1) (Fin 1) → ℝ :=
    Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ -1) (fun _ ↦ 0))
  have hq := (exactBlockCone_le_psdCone (Fin 1) (Fin 1) hMcone).dotProduct_mulVec_nonneg q
  have hcalc : q ⬝ᵥ M.toMatrix *ᵥ q = blockScalar M - 2 * blockMu M 0 + blockSigma M 0 0 := by
    have h01 := M.toMatrix_apply_comm (.inl ()) (.inr (.inl 0))
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, Fin.default_eq_zero, q, Sum.elim_inl,
      Sum.elim_inr, mul_one, mul_neg, mul_zero, add_zero, neg_mul, one_mul, zero_mul]
    simp only [blockScalar_def, blockMu_apply, blockSigma_apply] at h01 ⊢; linarith
  rw [star_trivial, hcalc, h1, hμ, hS2, hcov] at hq
  simp only [Matrix.cons_val_fin_one] at hq; norm_num at hq

/-- Counterexample showing unboundedness of the negated conic objective over the unswapped
constraint set: on `n = m = Fin 1` with `A = 1`, `b = ![1]`, `V = 1`, `μ = 0`, and `S₂ = 0`,
`IsCompleteRecourse A` and `(dualPolyhedron A b).Nonempty` hold, `ℙ = δ_0` satisfies
`HasSecondMomentDist ℙ μ S₂`, and both `exactDirectionalBound A b 1 (V * Vᵀ) μ S₂` and
`conicErrorBound A b 1 (V * Vᵀ) μ S₂` vanish, whereas `ExactConicFeasibleLiteralNeg A b μ S₂`
attains `b ⬝ᵥ blockPy M - (V * Vᵀ * blockYw M).trace = t` for every `t ≥ 0`. -/
theorem exact_bound_neg_literal_unbounded_counterexample :
    ∃ (A V : Matrix (Fin 1) (Fin 1) ℝ) (b μ : Fin 1 → ℝ) (S₂ : Matrix (Fin 1) (Fin 1) ℝ),
      IsCompleteRecourse A ∧ (dualPolyhedron A b).Nonempty ∧ (∃ ℙ, HasSecondMomentDist ℙ μ S₂) ∧
      exactDirectionalBound A b 1 (V * Vᵀ) μ S₂ = 0 ∧
      conicErrorBound A b 1 (V * Vᵀ) μ S₂ = 0 ∧
      ∀ t : ℝ, 0 ≤ t → ∃ M : Matrix.SymmFrobenius (ExactBlockIdx (Fin 1) (Fin 1)),
        ExactConicFeasibleLiteralNeg A b μ S₂ M ∧
        b ⬝ᵥ blockPy M - (V * Vᵀ * blockYw M).trace = t := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let ℙ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    finWeightedDirac Finset.univ (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 0)
  have hℙ : HasSecondMomentDist ℙ 0 0 := hasSecondMomentDist_finWeightedDirac
    (fun _ _ ↦ by norm_num) (fun _ ↦ 0) 0 0 (by simp) (by simp) (fun _ _ ↦ by simp)
  have hdir : exactDirectionalBound A ![1] 1 (A * Aᵀ) 0 0 = 0 := by
    have herr (z : EuclideanSpace ℝ (Fin 1)) : approxError A ![1] 1 (A * Aᵀ) z = 0 := by
      simp [A, approxError_apply]
    have hset : {v : ℝ | ∃ ℙ' : Measure (EuclideanSpace ℝ (Fin 1)),
        HasSecondMomentDist ℙ' 0 0 ∧ (∫ z, approxError A ![1] 1 (A * Aᵀ) z ∂ℙ') = v} = {0} := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, herr, integral_zero]
      exact ⟨fun ⟨_, _, hv⟩ ↦ hv.symm, fun hv ↦ ⟨ℙ, hℙ, hv.symm⟩⟩
    rw [exactDirectionalBound_def, hset, csSup_singleton]
  have hconic : conicErrorBound A ![1] 1 (A * Aᵀ) 0 0 = 0 := by
    rw [← exactDirectionalBound_eq_conicErrorBound isCompleteRecourse_one_fin1
      nonempty_dualPolyhedron_one_fin1 1 (A * Aᵀ) 0 0, hdir]
  refine ⟨A, A, ![1], 0, 0, isCompleteRecourse_one_fin1, nonempty_dualPolyhedron_one_fin1,
    ⟨ℙ, hℙ⟩, hdir, hconic, fun t ht ↦ ?_⟩
  let u := packBlockVec (1 : ℝ) (0 : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) (![t] : Fin 1 → ℝ)
    (![t] : Fin 1 → ℝ)
  let M := Matrix.SymmFrobenius.outerSelf u
  have hcone : M ∈ exactBlockCone (Fin 1) (Fin 1) :=
    outerSelf_mem_exactBlockCone (by simp [u]) (fun i ↦ by fin_cases i; simp [u])
      (fun i ↦ by fin_cases i; simp [u, ht])
  refine ⟨M, ?_, by simp [A, M, u, dotProduct]⟩
  rw [exactConicFeasibleLiteralNeg_iff, exactConicFeasible_one_iff]
  refine ⟨hcone, by simp [M, u], by simp [M, u], by simp [M, u],
    fun j ↦ by fin_cases j; simp [A, M, u], fun j ↦ by fin_cases j; simp [A, M, u], ?_, ?_⟩
  all_goals simp [A, M, u, Matrix.trace, Matrix.diag_apply, Function.swap]

end Counterexamples

end Papers.arxiv_2306_02223
