module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Zappala, Daniel Levine, Sizhuang
   He, Syed Rizvi, Sacha Levy, David van Dijk, "Operator Learning Meets Numerical Analysis:
   Improving Neural Networks through Iterative Methods", arXiv:2310.01618 (v1),
   https://arxiv.org/abs/2310.01618. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2310_01618.OperatorDifferentiation
public import Papers.arxiv_2310_01618.OperatorIteration

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Iterative Transformer Operators and Neural Operator Formulations

This module formalizes Appendix A.2 (`\label{subsec:Transformers}`, `main.tex:691-750`, including
`\label{lem:Trans_Frechet}`, the transformer iteration convergence theorem `main.tex:720-722`, and
`\label{algo:Transformer}`) together with the mathematical operator formulations of Appendix B
(`\label{sec:app_Examples}`, `main.tex:822-940`: AlphaFold `\label{subsec:app_Alpha}`, Neural
Integral Equations `\label{subsec:app_ANIE}`, and Autoregressive Models
`\label{subsec:app_Autoregressive}`) of Emanuele Zappala, Daniel Levine, Sizhuang He, Syed Rizvi,
Sacha Levy, and David van Dijk, *Operator Learning Meets Numerical Analysis: Improving Neural
Networks through Iterative Methods* (`arXiv:2310.01618v1`), proved under standard Lean axioms.

Discretized feature sequences of length `N` and channel dimension `d` are represented on the
canonical Mathlib carrier `Matrix (Fin N) (Fin d) ℝ` equipped with the elementwise supremum Banach
space norm (`Matrix.Norms.Elementwise`), which directly restricts on scalar functions (`d = 1`) to
the discretized supremum norm on `C([0, 1], ℝ)` (`norm_gridDiscretizeScalar_le`) while supporting
general multi-channel feature spaces (`d ≥ 1`) and query/key inner dimensions `k`.

## Main declarations

* `Papers.«arxiv-2310.01618».gridDiscretize` and `Papers.«arxiv-2310.01618».gridDiscretizeScalar`:
  evaluation of continuous functions on `[0, 1]` at a finite grid `pts : Fin N → Set.Icc 0 1`,
  together with `norm_gridDiscretizeScalar_le`.
* `Papers.«arxiv-2310.01618».selfAttentionOp`: single-layer self-attention operator
  `T(y) = (y * WQ) * (y * WK)ᵀ * (y * WV)` on `Matrix (Fin N) (Fin d) ℝ`.
* `Papers.«arxiv-2310.01618».selfAttentionDeriv1`, `selfAttentionDeriv2`, `selfAttentionDeriv3`,
  `selfAttentionFDeriv`, and `selfAttentionRemainder`: explicit trilinear directional derivative
  components, continuous linear Fréchet derivative, quadratic-plus-cubic remainder, and exact
  expansion `selfAttentionOp_add_eq`.
* `Papers.«arxiv-2310.01618».lemma_trans_frechet`: Fréchet differentiability, Gâteaux
  differentiability, and continuity of the Fréchet derivative of `selfAttentionOp` everywhere.
* `Papers.«arxiv-2310.01618».theorem_transformer_iteration_convergence` and
  `Papers.«arxiv-2310.01618».theorem_transformer_unitBall_convergence`: local existence,
  uniqueness, closed-ball invariance, and convergence of both `picardIterate` and smoothed
  `dampedPicardIterate` when `‖selfAttentionFDeriv WQ WK WV y‖ ≤ M` on the open ball
  `Metric.ball 0 r`, `|lam| * M < 1`, and `‖f‖ ≤ (1 - |lam| * M) * r`.
* `Papers.«arxiv-2310.01618».transformer_unbounded_init_counterexample` and
  `Papers.«arxiv-2310.01618».transformer_iteration_nonvacuous`: genuine cubic `N = 2` grid
  transformer witnesses demonstrating divergence for large initialization `f` outside the invariant
  ball and simultaneous satisfiability of all hypotheses on a nonzero `N = 2` transformer.
* `Papers.«arxiv-2310.01618».alphaFoldCycle`, `Papers.«arxiv-2310.01618».urysohnOp`,
  `Papers.«arxiv-2310.01618».theorem_nie_urysohn_convergence`, and
  `Papers.«arxiv-2310.01618».autoregressiveOp` / `theorem_autoregressive_finite_convergence`:
  operator formulations for AlphaFold cycles, Urysohn Neural Integral Equations on `C(Ω, ℝ)`, and
  exact `n`-step fixed-point convergence of triangular autoregressive operators.

## Source correspondence

* Grid discretization (`main.tex:701`) → `gridDiscretize`, `gridDiscretizeScalar`,
  `norm_gridDiscretizeScalar_le`
* `\label{lem:Trans_Frechet}` and trilinear expansion (`main.tex:703-718`) →
  `selfAttentionOp`, `selfAttentionDeriv1`, `selfAttentionDeriv2`, `selfAttentionDeriv3`,
  `selfAttentionFDeriv`, `selfAttentionRemainder`, `selfAttentionOp_add_eq`, `lemma_trans_frechet`
* Transformer convergence theorem (`main.tex:720-725`) and `\label{algo:Transformer}`
  (`main.tex:731-749`) → `dampedPicardIterate_converges_closedBall`,
  `theorem_transformer_iteration_convergence`, `theorem_transformer_unitBall_convergence`,
  `transformer_unbounded_init_counterexample`, `transformer_iteration_nonvacuous`
* `\label{subsec:app_Alpha}` (`main.tex:847-866`) → `alphaFoldCycle`,
  `alphaFoldCycle_tendsto_of_contractingWith`
* `\label{subsec:app_ANIE}`, `\label{eqn:IE}`, `\label{eqn:NIE}` (`main.tex:893-908`) →
  `urysohnOp`, `norm_urysohnOp_sub_le`, `theorem_nie_urysohn_convergence`
* `\label{subsec:app_Autoregressive}` (`main.tex:919-940`) →
  `autoregressiveOp`, `autoregressiveFixedPoint`, `theorem_autoregressive_finite_convergence`

## Formalization notes

* In Theorem 3 (unlabeled in TeX, `subsec:Transformers`, `main.tex:720-722`), bounding the Fréchet
  derivative norm `‖T'(y)‖ ≤ M` with `lam * M < 1` only on the open unit ball `U` around `0` implies
  local `M`-Lipschitz continuity of the cubic operator `T(y) = (y W^Q)(y W^K)^T (y W^V)` on `U`
  (and by continuity on its closure), not global contractivity on `X`. Without an initialization
  bound keeping `f + lam • T(y)` inside the ball, Picard iterates `y_k = f + T(y_{k-1})` for large
  discretized initializations `f` on `[0, 1]` escape `U` and diverge to infinity
  (`transformer_unbounded_init_counterexample`). Requiring the closed-ball invariance condition
  `‖f‖ ≤ (1 - |lam| * M) * r` under the open-ball derivative bound `∀ y ∈ Metric.ball 0 r,
  ‖T'(y)‖ ≤ M` (in particular `‖f‖ ≤ 1 - M` for `r = 1, lam = 1`) restores forward invariance,
  unique solvability in `Metric.closedBall 0 r`, and convergence of both Picard and smoothed Picard
  iterations (`theorem_transformer_iteration_convergence`,
  `theorem_transformer_unitBall_convergence`).
-/

public section

namespace Papers.arxiv_2310_01618

open Filter Function MeasureTheory Metric Set
open scoped Topology NNReal Matrix Matrix.Norms.Elementwise

/-- Topology underlying the elementwise supremum norm `Matrix.seminormedAddCommGroup` on finite
matrices. -/
noncomputable abbrev matrixElemTopologicalSpace (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [SeminormedAddCommGroup α] : TopologicalSpace (Matrix m n α) :=
  (Matrix.seminormedAddCommGroup (m := m) (n := n) (α := α)).toPseudoMetricSpace
    |>.toUniformSpace |>.toTopologicalSpace

attribute [scoped instance] matrixElemTopologicalSpace

/-! ### Grid Discretization of Continuous Functions on `[0, 1]` -/

section GridDiscretization

/-- Evaluation of a vector-valued continuous function `g : C([0, 1], Fin d → ℝ)` on an `N`-point
grid `pts : Fin N → [0, 1]`, producing a discretized feature matrix in
`Matrix (Fin N) (Fin d) ℝ`. -/
def gridDiscretize {N d : ℕ} (pts : Fin N → Set.Icc (0 : ℝ) 1)
    (g : C(Set.Icc (0 : ℝ) 1, Fin d → ℝ)) : Matrix (Fin N) (Fin d) ℝ :=
  Matrix.of fun i j ↦ g (pts i) j

/-- Unapplied definitional equality for `gridDiscretize`. -/
theorem gridDiscretize_def {N d : ℕ} (pts : Fin N → Set.Icc (0 : ℝ) 1) :
    gridDiscretize (d := d) pts = fun g ↦ Matrix.of fun i j ↦ g (pts i) j := by rfl

/-- Entrywise evaluation of `gridDiscretize`. -/
@[simp, grind =]
theorem gridDiscretize_apply {N d : ℕ} (pts : Fin N → Set.Icc (0 : ℝ) 1)
    (g : C(Set.Icc (0 : ℝ) 1, Fin d → ℝ)) (i : Fin N) (j : Fin d) :
    gridDiscretize pts g i j = g (pts i) j := by rfl

/-- Evaluation of a scalar continuous function `g : C([0, 1], ℝ)` on an `N`-point grid
`pts : Fin N → [0, 1]`, viewed as a single-column matrix in `Matrix (Fin N) (Fin 1) ℝ`. -/
def gridDiscretizeScalar {N : ℕ} (pts : Fin N → Set.Icc (0 : ℝ) 1)
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) : Matrix (Fin N) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ g (pts i)

/-- Unapplied definitional equality for `gridDiscretizeScalar`. -/
theorem gridDiscretizeScalar_def {N : ℕ} (pts : Fin N → Set.Icc (0 : ℝ) 1) :
    gridDiscretizeScalar pts = fun g ↦ Matrix.of fun i _ ↦ g (pts i) := by rfl

/-- Entrywise evaluation of `gridDiscretizeScalar`. -/
@[simp, grind =]
theorem gridDiscretizeScalar_apply {N : ℕ} (pts : Fin N → Set.Icc (0 : ℝ) 1)
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (i : Fin N) (j : Fin 1) :
    gridDiscretizeScalar pts g i j = g (pts i) := by rfl

/-- Grid discretization of a scalar continuous function on `[0, 1]` is norm-nonexpansive with
respect to the supremum norm on `C([0, 1], ℝ)`. -/
theorem norm_gridDiscretizeScalar_le {N : ℕ} (pts : Fin N → Set.Icc (0 : ℝ) 1)
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ‖gridDiscretizeScalar pts g‖ ≤ ‖g‖ :=
  (Matrix.norm_le_iff (norm_nonneg g)).mpr fun i j ↦ by
    rw [gridDiscretizeScalar_apply]
    exact ContinuousMap.norm_coe_le_norm g (pts i)

end GridDiscretization

/-! ### Single-Layer Self-Attention Operator and Fréchet Differentiability -/

section SelfAttentionCalculus

variable {N d k : ℕ}

/-- Single-layer unnormalized self-attention operator `T(y) = (y * WQ) * (y * WK)ᵀ * (y * WV)`
acting on discretized feature matrices `Matrix (Fin N) (Fin d) ℝ` with query and key weight
matrices `WQ WK : Matrix (Fin d) (Fin k) ℝ` and value weight matrix
`WV : Matrix (Fin d) (Fin d) ℝ`. -/
def selfAttentionOp (WQ WK : Matrix (Fin d) (Fin k) ℝ) (WV : Matrix (Fin d) (Fin d) ℝ)
    (y : Matrix (Fin N) (Fin d) ℝ) : Matrix (Fin N) (Fin d) ℝ :=
  (y * WQ) * (y * WK)ᵀ * (y * WV)

/-- Unapplied definitional equality for `selfAttentionOp`. -/
theorem selfAttentionOp_def (WQ WK : Matrix (Fin d) (Fin k) ℝ) (WV : Matrix (Fin d) (Fin d) ℝ) :
    selfAttentionOp (N := N) WQ WK WV = fun y ↦ (y * WQ) * (y * WK)ᵀ * (y * WV) := by rfl

/-- Evaluation of `selfAttentionOp` at `y`. -/
@[simp, grind =]
theorem selfAttentionOp_apply (WQ WK : Matrix (Fin d) (Fin k) ℝ) (WV : Matrix (Fin d) (Fin d) ℝ)
    (y : Matrix (Fin N) (Fin d) ℝ) :
    selfAttentionOp WQ WK WV y = (y * WQ) * (y * WK)ᵀ * (y * WV) := by rfl

/-- `selfAttentionOp` maps `0` to `0`. -/
theorem selfAttentionOp_zero (WQ WK : Matrix (Fin d) (Fin k) ℝ) (WV : Matrix (Fin d) (Fin d) ℝ) :
    selfAttentionOp (N := N) WQ WK WV 0 = 0 := by
  simp [selfAttentionOp_apply]

/-- `selfAttentionOp` is homogeneous of degree `3` under scalar multiplication. -/
theorem selfAttentionOp_smul (WQ WK : Matrix (Fin d) (Fin k) ℝ) (WV : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (y : Matrix (Fin N) (Fin d) ℝ) :
    selfAttentionOp WQ WK WV (c • y) = (c ^ 3) • selfAttentionOp WQ WK WV y := by
  simp only [selfAttentionOp_apply, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul,
    smul_smul]
  ring_nf

private lemma norm_matrix_mul_le {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) : ‖A * B‖ ≤ m * ‖A‖ * ‖B‖ := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j ↦ ?_
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun _ : Fin m ↦ ‖A‖ * ‖B‖) fun r _ ↦ ?_).trans_eq ?_)
  · rw [norm_mul]
    exact mul_le_mul (Matrix.norm_apply_le_norm A) (Matrix.norm_apply_le_norm B)
      (norm_nonneg _) (norm_nonneg _)
  · simp [Finset.sum_const, mul_assoc]

private def trilinearAttn (WQ WK : Matrix (Fin d) (Fin k) ℝ) (WV : Matrix (Fin d) (Fin d) ℝ)
    (A B C : Matrix (Fin N) (Fin d) ℝ) : Matrix (Fin N) (Fin d) ℝ :=
  (A * WQ) * (B * WK)ᵀ * (C * WV)

private def attnWeightConst (N : ℕ) (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (N : ℝ) * (k : ℝ) * (d : ℝ) ^ 3 * (‖WQ‖ * ‖WK‖ * ‖WV‖)

private lemma attnWeightConst_nonneg (N : ℕ) (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ attnWeightConst N WQ WK WV := by
  unfold attnWeightConst; positivity

private lemma norm_trilinearAttn_le (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (A B C : Matrix (Fin N) (Fin d) ℝ) :
    ‖trilinearAttn WQ WK WV A B C‖ ≤ attnWeightConst N WQ WK WV * ‖A‖ * ‖B‖ * ‖C‖ := by
  have hQ : ‖A * WQ‖ ≤ d * ‖A‖ * ‖WQ‖ := norm_matrix_mul_le A WQ
  have hK : ‖(B * WK)ᵀ‖ ≤ d * ‖B‖ * ‖WK‖ :=
    (Matrix.norm_transpose _).le.trans (norm_matrix_mul_le B WK)
  have hV : ‖C * WV‖ ≤ d * ‖C‖ * ‖WV‖ := norm_matrix_mul_le C WV
  have hQK : ‖(A * WQ) * (B * WK)ᵀ‖ ≤ k * (d * ‖A‖ * ‖WQ‖) * (d * ‖B‖ * ‖WK‖) :=
    (norm_matrix_mul_le _ _).trans <|
      mul_le_mul (mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg k)) hK
        (norm_nonneg _) (by positivity)
  refine (norm_matrix_mul_le _ _).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left hQK (Nat.cast_nonneg N)) hV
    (norm_nonneg _) (by positivity)).trans_eq ?_)
  unfold attnWeightConst; ring

/-- First directional derivative component `h ↦ (h * WQ) * (y * WK)ᵀ * (y * WV)` of
`selfAttentionOp`, linear in the query slot. -/
noncomputable def selfAttentionDeriv1 (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (y : Matrix (Fin N) (Fin d) ℝ) :
    Matrix (Fin N) (Fin d) ℝ →L[ℝ] Matrix (Fin N) (Fin d) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (h * WQ) * (y * WK)ᵀ * (y * WV)
      map_add' := fun _ _ ↦ by simp [Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mul] }
    (attnWeightConst N WQ WK WV * ‖y‖ ^ 2)
    (fun h ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact (norm_trilinearAttn_le WQ WK WV h y y).trans_eq (by ring))

/-- Evaluation of `selfAttentionDeriv1` on a perturbation `h`. -/
@[simp, grind =]
theorem selfAttentionDeriv1_apply (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (y h : Matrix (Fin N) (Fin d) ℝ) :
    selfAttentionDeriv1 WQ WK WV y h = (h * WQ) * (y * WK)ᵀ * (y * WV) := by rfl

/-- Second directional derivative component `h ↦ (y * WQ) * (h * WK)ᵀ * (y * WV)` of
`selfAttentionOp`, linear in the key slot. -/
noncomputable def selfAttentionDeriv2 (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (y : Matrix (Fin N) (Fin d) ℝ) :
    Matrix (Fin N) (Fin d) ℝ →L[ℝ] Matrix (Fin N) (Fin d) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (y * WQ) * (h * WK)ᵀ * (y * WV)
      map_add' := fun _ _ ↦ by simp [Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul] }
    (attnWeightConst N WQ WK WV * ‖y‖ ^ 2)
    (fun h ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact (norm_trilinearAttn_le WQ WK WV y h y).trans_eq (by ring))

/-- Evaluation of `selfAttentionDeriv2` on a perturbation `h`. -/
@[simp, grind =]
theorem selfAttentionDeriv2_apply (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (y h : Matrix (Fin N) (Fin d) ℝ) :
    selfAttentionDeriv2 WQ WK WV y h = (y * WQ) * (h * WK)ᵀ * (y * WV) := by rfl

/-- Third directional derivative component `h ↦ (y * WQ) * (y * WK)ᵀ * (h * WV)` of
`selfAttentionOp`, linear in the value slot. -/
noncomputable def selfAttentionDeriv3 (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (y : Matrix (Fin N) (Fin d) ℝ) :
    Matrix (Fin N) (Fin d) ℝ →L[ℝ] Matrix (Fin N) (Fin d) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (y * WQ) * (y * WK)ᵀ * (h * WV)
      map_add' := fun _ _ ↦ by simp [Matrix.add_mul, Matrix.mul_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mul, Matrix.mul_smul] }
    (attnWeightConst N WQ WK WV * ‖y‖ ^ 2)
    (fun h ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact (norm_trilinearAttn_le WQ WK WV y y h).trans_eq (by ring))

/-- Evaluation of `selfAttentionDeriv3` on a perturbation `h`. -/
@[simp, grind =]
theorem selfAttentionDeriv3_apply (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (y h : Matrix (Fin N) (Fin d) ℝ) :
    selfAttentionDeriv3 WQ WK WV y h = (y * WQ) * (y * WK)ᵀ * (h * WV) := by rfl

/-- Continuous linear Fréchet derivative of `selfAttentionOp` at `y`, given by the sum of the
query, key, and value directional derivative operators. -/
noncomputable def selfAttentionFDeriv (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (y : Matrix (Fin N) (Fin d) ℝ) :
    Matrix (Fin N) (Fin d) ℝ →L[ℝ] Matrix (Fin N) (Fin d) ℝ :=
  selfAttentionDeriv1 WQ WK WV y + selfAttentionDeriv2 WQ WK WV y +
    selfAttentionDeriv3 WQ WK WV y

/-- Unapplied definitional equality for `selfAttentionFDeriv`. -/
theorem selfAttentionFDeriv_def (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) :
    selfAttentionFDeriv (N := N) WQ WK WV = fun y ↦
      selfAttentionDeriv1 WQ WK WV y + selfAttentionDeriv2 WQ WK WV y +
        selfAttentionDeriv3 WQ WK WV y := by rfl

/-- Evaluation of `selfAttentionFDeriv` at `(y, h)`. -/
@[simp, grind =]
theorem selfAttentionFDeriv_apply (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (y h : Matrix (Fin N) (Fin d) ℝ) :
    selfAttentionFDeriv WQ WK WV y h =
      (h * WQ) * (y * WK)ᵀ * (y * WV) + (y * WQ) * (h * WK)ᵀ * (y * WV) +
        (y * WQ) * (y * WK)ᵀ * (h * WV) := by rfl

/-- Explicit operator-norm bound on `selfAttentionFDeriv WQ WK WV y` in the elementwise supremum
norm on `Matrix (Fin N) (Fin d) ℝ`. -/
theorem norm_selfAttentionFDeriv_le (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (y : Matrix (Fin N) (Fin d) ℝ) :
    ‖selfAttentionFDeriv WQ WK WV y‖ ≤
      3 * ((N : ℝ) * (k : ℝ) * (d : ℝ) ^ 3 * (‖WQ‖ * ‖WK‖ * ‖WV‖)) * ‖y‖ ^ 2 := by
  have hC0 : 0 ≤ 3 * attnWeightConst N WQ WK WV * ‖y‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (attnWeightConst_nonneg N WQ WK WV)) (sq_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (by simpa [attnWeightConst] using hC0) fun h ↦ ?_
  rw [selfAttentionFDeriv_apply]
  have h1 := norm_trilinearAttn_le WQ WK WV h y y
  have h2 := norm_trilinearAttn_le WQ WK WV y h y
  have h3 := norm_trilinearAttn_le WQ WK WV y y h
  simp only [trilinearAttn] at h1 h2 h3
  have h12 := (norm_add_le _ _).trans (add_le_add h1 h2)
  exact ((norm_add_le _ _).trans (add_le_add h12 h3)).trans_eq (by unfold attnWeightConst; ring)

/-- Nonlinear Taylor remainder of `selfAttentionOp` at `y` in direction `h`, collecting the three
quadratic terms and one cubic term in `h`. -/
def selfAttentionRemainder (WQ WK : Matrix (Fin d) (Fin k) ℝ) (WV : Matrix (Fin d) (Fin d) ℝ)
    (y h : Matrix (Fin N) (Fin d) ℝ) : Matrix (Fin N) (Fin d) ℝ :=
  (h * WQ) * (h * WK)ᵀ * (y * WV) + (h * WQ) * (y * WK)ᵀ * (h * WV) +
    (y * WQ) * (h * WK)ᵀ * (h * WV) + (h * WQ) * (h * WK)ᵀ * (h * WV)

/-- Unapplied definitional equality for `selfAttentionRemainder`. -/
theorem selfAttentionRemainder_def (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (y : Matrix (Fin N) (Fin d) ℝ) :
    selfAttentionRemainder WQ WK WV y = fun h ↦
      (h * WQ) * (h * WK)ᵀ * (y * WV) + (h * WQ) * (y * WK)ᵀ * (h * WV) +
        (y * WQ) * (h * WK)ᵀ * (h * WV) + (h * WQ) * (h * WK)ᵀ * (h * WV) := by rfl

/-- Evaluation of `selfAttentionRemainder` at `(y, h)`. -/
@[simp, grind =]
theorem selfAttentionRemainder_apply (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (y h : Matrix (Fin N) (Fin d) ℝ) :
    selfAttentionRemainder WQ WK WV y h =
      (h * WQ) * (h * WK)ᵀ * (y * WV) + (h * WQ) * (y * WK)ᵀ * (h * WV) +
        (y * WQ) * (h * WK)ᵀ * (h * WV) + (h * WQ) * (h * WK)ᵀ * (h * WV) := by rfl

/-- Exact algebraic expansion of `selfAttentionOp WQ WK WV (y + h)` into `T(y)`, the three linear
directional derivative terms, and `selfAttentionRemainder`. -/
theorem selfAttentionOp_add_eq (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (y h : Matrix (Fin N) (Fin d) ℝ) :
    selfAttentionOp WQ WK WV (y + h) =
      selfAttentionOp WQ WK WV y + selfAttentionDeriv1 WQ WK WV y h +
        selfAttentionDeriv2 WQ WK WV y h + selfAttentionDeriv3 WQ WK WV y h +
        selfAttentionRemainder WQ WK WV y h := by
  simp only [selfAttentionOp_apply, selfAttentionDeriv1_apply, selfAttentionDeriv2_apply,
    selfAttentionDeriv3_apply, selfAttentionRemainder_apply, Matrix.add_mul,
    Matrix.transpose_add, Matrix.mul_add]
  abel

/-- First-order remainder identity
`T(y + h) - T(y) - T'(y) h = selfAttentionRemainder WQ WK WV y h`. -/
theorem selfAttentionOp_add_sub_fderiv (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (y h : Matrix (Fin N) (Fin d) ℝ) :
    selfAttentionOp WQ WK WV (y + h) - selfAttentionOp WQ WK WV y -
        selfAttentionFDeriv WQ WK WV y h =
      selfAttentionRemainder WQ WK WV y h := by
  rw [selfAttentionOp_add_eq, selfAttentionFDeriv_apply, selfAttentionDeriv1_apply,
    selfAttentionDeriv2_apply, selfAttentionDeriv3_apply]
  abel

/-- Quadratic-plus-cubic norm bound on `selfAttentionRemainder`. -/
theorem norm_selfAttentionRemainder_le (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (y h : Matrix (Fin N) (Fin d) ℝ) :
    ‖selfAttentionRemainder WQ WK WV y h‖ ≤
      ((N : ℝ) * (k : ℝ) * (d : ℝ) ^ 3 * (‖WQ‖ * ‖WK‖ * ‖WV‖)) *
        (3 * ‖y‖ + ‖h‖) * ‖h‖ ^ 2 := by
  rw [selfAttentionRemainder_apply]
  have h1 := norm_trilinearAttn_le WQ WK WV h h y
  have h2 := norm_trilinearAttn_le WQ WK WV h y h
  have h3 := norm_trilinearAttn_le WQ WK WV y h h
  have h4 := norm_trilinearAttn_le WQ WK WV h h h
  simp only [trilinearAttn] at h1 h2 h3 h4
  have h12 := (norm_add_le _ _).trans (add_le_add h1 h2)
  have h123 := (norm_add_le _ _).trans (add_le_add h12 h3)
  exact ((norm_add_le _ _).trans (add_le_add h123 h4)).trans_eq (by unfold attnWeightConst; ring)

/-- `selfAttentionRemainder WQ WK WV y` is `o(‖h‖)` as `h → 0`. -/
theorem isLittleO_selfAttentionRemainder (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (y : Matrix (Fin N) (Fin d) ℝ) :
    selfAttentionRemainder WQ WK WV y =o[𝓝 0] fun h ↦ h := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let C : ℝ := (N : ℝ) * (k : ℝ) * (d : ℝ) ^ 3 * (‖WQ‖ * ‖WK‖ * ‖WV‖)
  have hcont : Continuous (fun h : Matrix (Fin N) (Fin d) ℝ ↦ C * (3 * ‖y‖ + ‖h‖) * ‖h‖) := by
    fun_prop
  have hlim : Tendsto (fun h : Matrix (Fin N) (Fin d) ℝ ↦ C * (3 * ‖y‖ + ‖h‖) * ‖h‖)
      (𝓝 0) (𝓝 0) := by simpa [C] using hcont.tendsto 0
  filter_upwards [(tendsto_order.1 hlim).2 c hc] with h hh
  calc
    ‖selfAttentionRemainder WQ WK WV y h‖ ≤ C * (3 * ‖y‖ + ‖h‖) * ‖h‖ ^ 2 :=
      norm_selfAttentionRemainder_le WQ WK WV y h
    _ = (C * (3 * ‖y‖ + ‖h‖) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

/-- `selfAttentionOp WQ WK WV` has Fréchet derivative `selfAttentionFDeriv WQ WK WV y` at every
`y : Matrix (Fin N) (Fin d) ℝ`. -/
theorem hasFDerivAt_selfAttentionOp (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (y : Matrix (Fin N) (Fin d) ℝ) :
    HasFDerivAt (selfAttentionOp WQ WK WV) (selfAttentionFDeriv WQ WK WV y) y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simpa only [selfAttentionOp_add_sub_fderiv] using isLittleO_selfAttentionRemainder WQ WK WV y

/-- `selfAttentionOp WQ WK WV` is Fréchet differentiable everywhere. -/
theorem differentiable_selfAttentionOp (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) :
    Differentiable ℝ (selfAttentionOp (N := N) WQ WK WV) :=
  fun y ↦ (hasFDerivAt_selfAttentionOp WQ WK WV y).differentiableAt

/-- `selfAttentionOp WQ WK WV` has Gâteaux derivative `selfAttentionFDeriv WQ WK WV y` at every
`y : Matrix (Fin N) (Fin d) ℝ`. -/
theorem hasGateauxDerivAt_selfAttentionOp (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (y : Matrix (Fin N) (Fin d) ℝ) :
    HasGateauxDerivAt (selfAttentionOp WQ WK WV) (selfAttentionFDeriv WQ WK WV y) y :=
  frechet_implies_gateaux (hasFDerivAt_selfAttentionOp WQ WK WV y)

/-- `selfAttentionOp WQ WK WV` is Gâteaux differentiable at every `y`. -/
theorem gateauxDifferentiableAt_selfAttentionOp (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (y : Matrix (Fin N) (Fin d) ℝ) :
    GateauxDifferentiableAt ℝ (selfAttentionOp WQ WK WV) y :=
  (hasGateauxDerivAt_selfAttentionOp WQ WK WV y).gateauxDifferentiableAt

/-- Local Lipschitz bound on the Fréchet derivative map `y ↦ selfAttentionFDeriv WQ WK WV y`. -/
theorem norm_selfAttentionFDeriv_sub_le (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (y₁ y₂ : Matrix (Fin N) (Fin d) ℝ) :
    ‖selfAttentionFDeriv WQ WK WV y₁ - selfAttentionFDeriv WQ WK WV y₂‖ ≤
      3 * ((N : ℝ) * (k : ℝ) * (d : ℝ) ^ 3 * (‖WQ‖ * ‖WK‖ * ‖WV‖)) *
        (‖y₁‖ + ‖y₂‖) * ‖y₁ - y₂‖ := by
  have hC0 : 0 ≤ 3 * attnWeightConst N WQ WK WV * (‖y₁‖ + ‖y₂‖) * ‖y₁ - y₂‖ :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (attnWeightConst_nonneg N WQ WK WV)) (by positivity))
      (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (by simpa [attnWeightConst] using hC0) fun h ↦ ?_
  have hdecomp :
      (selfAttentionFDeriv WQ WK WV y₁ - selfAttentionFDeriv WQ WK WV y₂) h =
        (trilinearAttn WQ WK WV h (y₁ - y₂) y₁ + trilinearAttn WQ WK WV h y₂ (y₁ - y₂)) +
        (trilinearAttn WQ WK WV (y₁ - y₂) h y₁ + trilinearAttn WQ WK WV y₂ h (y₁ - y₂)) +
        (trilinearAttn WQ WK WV (y₁ - y₂) y₁ h + trilinearAttn WQ WK WV y₂ (y₁ - y₂) h) := by
    simp only [sub_apply, selfAttentionFDeriv_apply, trilinearAttn,
      Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]
    abel
  rw [hdecomp]
  have s12 := (norm_add_le _ _).trans
    (add_le_add (norm_trilinearAttn_le WQ WK WV h (y₁ - y₂) y₁)
      (norm_trilinearAttn_le WQ WK WV h y₂ (y₁ - y₂)))
  have s34 := (norm_add_le _ _).trans
    (add_le_add (norm_trilinearAttn_le WQ WK WV (y₁ - y₂) h y₁)
      (norm_trilinearAttn_le WQ WK WV y₂ h (y₁ - y₂)))
  have s56 := (norm_add_le _ _).trans
    (add_le_add (norm_trilinearAttn_le WQ WK WV (y₁ - y₂) y₁ h)
      (norm_trilinearAttn_le WQ WK WV y₂ (y₁ - y₂) h))
  exact ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add s12 s34)) s56)).trans_eq
    (by unfold attnWeightConst; ring)

/-- The Fréchet derivative map `selfAttentionFDeriv WQ WK WV` is continuous. -/
theorem continuous_selfAttentionFDeriv (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (selfAttentionFDeriv (N := N) WQ WK WV) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C : ℝ := 3 * ((N : ℝ) * (k : ℝ) * (d : ℝ) ^ 3 * (‖WQ‖ * ‖WK‖ * ‖WV‖))
  have hC : 0 ≤ C := by positivity
  let B : ℝ := C * (2 * ‖y₀‖ + 1) + 1
  have hB : 0 < B := by positivity
  refine ⟨min 1 (ε / B), lt_min zero_lt_one (div_pos hε hB), fun y hy ↦ ?_⟩
  have hy1 : ‖y - y₀‖ < 1 := (dist_eq_norm y y₀ ▸ hy).trans_le (min_le_left _ _)
  have hyε : ‖y - y₀‖ < ε / B := (dist_eq_norm y y₀ ▸ hy).trans_le (min_le_right _ _)
  have hynorm : ‖y‖ ≤ ‖y₀‖ + 1 := by linarith [norm_le_insert' y y₀]
  rw [dist_eq_norm]
  calc
    ‖selfAttentionFDeriv WQ WK WV y - selfAttentionFDeriv WQ WK WV y₀‖ ≤
        C * (‖y‖ + ‖y₀‖) * ‖y - y₀‖ := norm_selfAttentionFDeriv_sub_le WQ WK WV y y₀
    _ ≤ C * (2 * ‖y₀‖ + 1) * ‖y - y₀‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC) (norm_nonneg _)
    _ ≤ B * ‖y - y₀‖ := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg _)
    _ < B * (ε / B) := mul_lt_mul_of_pos_left hyε hB
    _ = ε := mul_div_cancel₀ ε hB.ne'

/-- Single-layer self-attention differentiability theorem: for any query, key, and value matrices
`WQ, WK, WV`, `selfAttentionOp WQ WK WV` is Fréchet and Gâteaux differentiable everywhere with
continuous derivative `selfAttentionFDeriv WQ WK WV`. -/
theorem lemma_trans_frechet (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) :
    (∀ y : Matrix (Fin N) (Fin d) ℝ,
      HasFDerivAt (selfAttentionOp WQ WK WV) (selfAttentionFDeriv WQ WK WV y) y) ∧
      Differentiable ℝ (selfAttentionOp (N := N) WQ WK WV) ∧
      (∀ y : Matrix (Fin N) (Fin d) ℝ,
        HasGateauxDerivAt (selfAttentionOp WQ WK WV) (selfAttentionFDeriv WQ WK WV y) y) ∧
      (∀ y : Matrix (Fin N) (Fin d) ℝ,
        GateauxDifferentiableAt ℝ (selfAttentionOp WQ WK WV) y) ∧
      Continuous (selfAttentionFDeriv (N := N) WQ WK WV) :=
  ⟨hasFDerivAt_selfAttentionOp WQ WK WV,
    differentiable_selfAttentionOp WQ WK WV,
    hasGateauxDerivAt_selfAttentionOp WQ WK WV,
    gateauxDifferentiableAt_selfAttentionOp WQ WK WV,
    continuous_selfAttentionFDeriv WQ WK WV⟩

end SelfAttentionCalculus

/-! ### Closed-Ball Transformer Iteration Convergence and Smoothed Iteration -/

section ClosedBallDampedIteration

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Local convergence of smoothed Picard iteration `dampedPicardIterate` on a closed ball
`Metric.closedBall 0 r` of a Banach space `X` when `T 0 = 0`, `T` is `k`-Lipschitz on the ball,
`|lam| * k < 1`, `‖f‖ ≤ (1 - |lam| * k) * r`, and `0 ≤ alpha < 1`. -/
theorem dampedPicardIterate_converges_closedBall {T : X → X} {k r : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r)
    (hT0 : T 0 = 0)
    (hT : ∀ x ∈ Metric.closedBall (0 : X) r, ∀ y ∈ Metric.closedBall (0 : X) r,
      ‖T x - T y‖ ≤ k * ‖x - y‖)
    {lam alpha : ℝ} (hlam : |lam| * k < 1) (halpha_nonneg : 0 ≤ alpha) (halpha_lt : alpha < 1)
    {f : X} (hf : ‖f‖ ≤ (1 - |lam| * k) * r) :
    (∀ n : ℕ, dampedPicardIterate T lam alpha f n ∈ Metric.closedBall (0 : X) r) ∧
      ∀ x ∈ Metric.closedBall (0 : X) r, IsOperatorEqnSolution T lam f x →
        Tendsto (dampedPicardIterate T lam alpha f) atTop (𝓝 x) := by
  let s : Set X := Metric.closedBall (0 : X) r
  let P : X → X := affineOperator T lam f
  let Q : X → X := dampedOperator P alpha
  have hf_mem : f ∈ s := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [mul_nonneg (mul_nonneg (abs_nonneg lam) hk) hr]
  have hmapsP : MapsTo P s s := mapsTo_affineOperator_closedBall hk hr hT0 hT hf
  have h1a : 0 < 1 - alpha := sub_pos.mpr halpha_lt
  have hmapsQ : MapsTo Q s s := fun x hx ↦
    (convex_closedBall (0 : X) r) hx (hmapsP hx) halpha_nonneg h1a.le (by ring)
  have hiter_eq : ∀ n, dampedPicardIterate T lam alpha f n = Q^[n] f := fun n ↦ by
    rw [dampedPicardIterate_eq_dampedFixedPointIterate, dampedFixedPointIterate_eq_iterate]
  have hmem : ∀ n, dampedPicardIterate T lam alpha f n ∈ s := fun n ↦
    hiter_eq n ▸ hmapsQ.iterate n hf_mem
  let c : ℝ := |lam| * k
  let q : ℝ := alpha + (1 - alpha) * c
  have hq_nonneg : 0 ≤ q :=
    add_nonneg halpha_nonneg (mul_nonneg h1a.le (mul_nonneg (abs_nonneg _) hk))
  have hq_lt : q < 1 := by
    linarith [show (1 - alpha) * c < (1 - alpha) * 1 from mul_lt_mul_of_pos_left hlam h1a]
  have hK : Real.toNNReal q < 1 := by
    rwa [← NNReal.coe_lt_one, Real.coe_toNNReal q hq_nonneg]
  have hcontr : ContractingWith (Real.toNNReal q) (hmapsQ.restrict Q s s) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Real.coe_toNNReal q hq_nonneg]
    change dist (Q x.1) (Q y.1) ≤ q * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    have hsplit : Q x.1 - Q y.1 = alpha • (x.1 - y.1) + (1 - alpha) • (P x.1 - P y.1) := by
      simp only [Q, dampedOperator_apply, smul_sub, add_sub_add_comm]
    have hPxy : ‖P x.1 - P y.1‖ ≤ c * ‖x.1 - y.1‖ := by
      change ‖affineOperator T lam f x.1 - affineOperator T lam f y.1‖ ≤ (|lam| * k) * ‖x.1 - y.1‖
      rw [norm_affineOperator_sub_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hT x.1 x.2 y.1 y.2) (abs_nonneg lam)
    rw [hsplit]
    calc
      ‖alpha • (x.1 - y.1) + (1 - alpha) • (P x.1 - P y.1)‖ ≤
          ‖alpha • (x.1 - y.1)‖ + ‖(1 - alpha) • (P x.1 - P y.1)‖ := norm_add_le _ _
      _ = alpha * ‖x.1 - y.1‖ + (1 - alpha) * ‖P x.1 - P y.1‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg halpha_nonneg, abs_of_nonneg h1a.le]
      _ ≤ alpha * ‖x.1 - y.1‖ + (1 - alpha) * (c * ‖x.1 - y.1‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hPxy h1a.le)
      _ = q * ‖x.1 - y.1‖ := by ring
  obtain ⟨u, hus, hfpQ, hconvQ, _⟩ :=
    hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmapsQ hf_mem (edist_ne_top f _)
  refine ⟨hmem, fun x hxs hxP ↦ ?_⟩
  have hu_sub : IsFixedPt (hmapsQ.restrict Q s s) ⟨u, hus⟩ := Subtype.ext hfpQ
  have hx_sub : IsFixedPt (hmapsQ.restrict Q s s) ⟨x, hxs⟩ :=
    Subtype.ext ((isFixedPt_dampedOperator_iff halpha_lt.ne x).mpr hxP)
  have hxu : x = u := congrArg Subtype.val (hcontr.fixedPoint_unique' hx_sub hu_sub)
  rw [hxu, funext hiter_eq]
  exact hconvQ

end ClosedBallDampedIteration

section TransformerConvergence

variable {N d k : ℕ}

/-- Quadratic homogeneity `selfAttentionFDeriv WQ WK WV (c • y) =
(c ^ 2) • selfAttentionFDeriv WQ WK WV y` of the Fréchet derivative of `selfAttentionOp`. -/
theorem selfAttentionFDeriv_smul (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (y : Matrix (Fin N) (Fin d) ℝ) :
    selfAttentionFDeriv WQ WK WV (c • y) = (c ^ 2) • selfAttentionFDeriv WQ WK WV y := by
  ext h i j
  simp only [selfAttentionFDeriv_apply, smul_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, smul_eq_mul]
  ring

/-- A norm bound `‖selfAttentionFDeriv WQ WK WV y‖ ≤ M` on the open ball `Metric.ball 0 r` with
`0 < r` implies `0 ≤ M` and extends to the closed ball `Metric.closedBall 0 r`. -/
theorem norm_selfAttentionFDeriv_closedBall_of_ball (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) {r M : ℝ} (hr : 0 < r)
    (hderiv : ∀ y ∈ Metric.ball (0 : Matrix (Fin N) (Fin d) ℝ) r,
      ‖selfAttentionFDeriv WQ WK WV y‖ ≤ M) :
    0 ≤ M ∧ ∀ y ∈ Metric.closedBall (0 : Matrix (Fin N) (Fin d) ℝ) r,
      ‖selfAttentionFDeriv WQ WK WV y‖ ≤ M := by
  have h0_mem : (0 : Matrix (Fin N) (Fin d) ℝ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hM : 0 ≤ M := (norm_nonneg _).trans (hderiv 0 h0_mem)
  refine ⟨hM, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  by_contra hlt
  push Not at hlt
  set A : ℝ := ‖selfAttentionFDeriv WQ WK WV y‖
  have hA_pos : 0 < A := lt_of_le_of_lt hM hlt
  let δ : ℝ := (A - M) / (2 * A)
  let t : ℝ := 1 - δ
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hlt) (by linarith)
  have hδ_le : δ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have ht_nonneg : 0 ≤ t := by linarith
  have ht_lt : t < 1 := by linarith
  have hty_mem : t • y ∈ Metric.ball (0 : Matrix (Fin N) (Fin d) ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg]
    calc
      t * ‖y‖ ≤ t * r := mul_le_mul_of_nonneg_left hy ht_nonneg
      _ < 1 * r := mul_lt_mul_of_pos_right ht_lt hr
      _ = r := one_mul r
  have hty_le : t ^ 2 * A ≤ M := by
    have hb := hderiv (t • y) hty_mem
    rw [selfAttentionFDeriv_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] at hb
    exact hb
  have hident : t ^ 2 * A = M + δ ^ 2 * A := by
    dsimp only [t, δ]
    field_simp [hA_pos.ne']
    ring
  have hgt : M < t ^ 2 * A := by
    rw [hident]
    nlinarith [mul_pos (sq_pos_of_pos hδ_pos) hA_pos]
  linarith

/-- Local `M`-Lipschitz continuity of `selfAttentionOp WQ WK WV` on `Metric.closedBall 0 r` whenever
its Fréchet derivative norm is bounded by `M` on `Metric.closedBall 0 r`. -/
theorem selfAttentionOp_lipschitzOn_closedBall (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) {r M : ℝ}
    (hderiv : ∀ y ∈ Metric.closedBall (0 : Matrix (Fin N) (Fin d) ℝ) r,
      ‖selfAttentionFDeriv WQ WK WV y‖ ≤ M) :
    (∀ u ∈ Metric.closedBall (0 : Matrix (Fin N) (Fin d) ℝ) r,
      ∀ v ∈ Metric.closedBall (0 : Matrix (Fin N) (Fin d) ℝ) r,
        ‖selfAttentionOp WQ WK WV u - selfAttentionOp WQ WK WV v‖ ≤ M * ‖u - v‖) ∧
      LipschitzOnWith M.toNNReal (selfAttentionOp WQ WK WV)
        (Metric.closedBall (0 : Matrix (Fin N) (Fin d) ℝ) r) :=
  lemma_lip_differentiable_frechet
    (convex_closedBall (0 : Matrix (Fin N) (Fin d) ℝ) r)
    (fun y _ ↦ hasFDerivAt_selfAttentionOp WQ WK WV y)
    (continuous_selfAttentionFDeriv WQ WK WV).continuousOn
    hderiv

/-- Transformer iteration convergence theorem on `Metric.closedBall 0 r`: if `0 < r`,
`|lam| * M < 1`, `‖selfAttentionFDeriv WQ WK WV y‖ ≤ M` for all `y` in the open ball
`Metric.ball 0 r`, and the initialization `f` satisfies the ball-invariance bound
`‖f‖ ≤ (1 - |lam| * M) * r`, then:
1. the operator equation `lam • selfAttentionOp WQ WK WV y + f = y` admits a unique solution `y` in
   `Metric.closedBall 0 r`;
2. all Picard iterates `picardIterate (selfAttentionOp WQ WK WV) lam f n` remain in
   `Metric.closedBall 0 r` and converge to `y`;
3. for every smoothing factor `0 ≤ alpha < 1`, all smoothed transformer iterates
   `dampedPicardIterate (selfAttentionOp WQ WK WV) lam alpha f n` remain in
   `Metric.closedBall 0 r` and converge to the same unique solution `y`. -/
theorem theorem_transformer_iteration_convergence (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) {r M lam : ℝ} (hr : 0 < r)
    (hlam : |lam| * M < 1)
    (hderiv : ∀ y ∈ Metric.ball (0 : Matrix (Fin N) (Fin d) ℝ) r,
      ‖selfAttentionFDeriv WQ WK WV y‖ ≤ M)
    {f : Matrix (Fin N) (Fin d) ℝ} (hf : ‖f‖ ≤ (1 - |lam| * M) * r) :
    (∃! y : Matrix (Fin N) (Fin d) ℝ,
      y ∈ Metric.closedBall (0 : Matrix (Fin N) (Fin d) ℝ) r ∧
        IsOperatorEqnSolution (selfAttentionOp WQ WK WV) lam f y) ∧
    (∀ n : ℕ, picardIterate (selfAttentionOp WQ WK WV) lam f n ∈
      Metric.closedBall (0 : Matrix (Fin N) (Fin d) ℝ) r) ∧
    (∀ y ∈ Metric.closedBall (0 : Matrix (Fin N) (Fin d) ℝ) r,
      IsOperatorEqnSolution (selfAttentionOp WQ WK WV) lam f y →
        Tendsto (picardIterate (selfAttentionOp WQ WK WV) lam f) atTop (𝓝 y)) ∧
    (∀ alpha : ℝ, 0 ≤ alpha → alpha < 1 →
      (∀ n : ℕ, dampedPicardIterate (selfAttentionOp WQ WK WV) lam alpha f n ∈
        Metric.closedBall (0 : Matrix (Fin N) (Fin d) ℝ) r) ∧
      ∀ y ∈ Metric.closedBall (0 : Matrix (Fin N) (Fin d) ℝ) r,
        IsOperatorEqnSolution (selfAttentionOp WQ WK WV) lam f y →
          Tendsto (dampedPicardIterate (selfAttentionOp WQ WK WV) lam alpha f) atTop (𝓝 y)) := by
  obtain ⟨hM, hderiv_closed⟩ := norm_selfAttentionFDeriv_closedBall_of_ball WQ WK WV hr hderiv
  let T := selfAttentionOp (N := N) WQ WK WV
  let B := Metric.closedBall (0 : Matrix (Fin N) (Fin d) ℝ) r
  have hlip := (selfAttentionOp_lipschitzOn_closedBall WQ WK WV hderiv_closed).1
  have hT0 : T 0 = 0 := selfAttentionOp_zero WQ WK WV
  have hf_mem : f ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [mul_nonneg (mul_nonneg (abs_nonneg lam) hM) hr.le]
  have hmaps : MapsTo (affineOperator T lam f) B B :=
    mapsTo_affineOperator_closedBall hM hr.le hT0 hlip hf
  obtain ⟨yStar, hyB, hySol, hyConv, hyUniq⟩ :=
    corollary_existence_closedBall hM hr.le hT0 hlip hlam hf
  refine ⟨⟨yStar, ⟨hyB, hySol⟩, fun y ⟨hyB', hySol'⟩ ↦ hyUniq y hyB' hySol'⟩,
    picardIterate_mem_of_mapsTo hf_mem hmaps,
    fun y hyB' hySol' ↦ hyUniq y hyB' hySol' ▸ hyConv,
    fun alpha ha0 ha1 ↦
      dampedPicardIterate_converges_closedBall hM hr.le hT0 hlip hlam ha0 ha1 hf⟩

/-- Unit-ball `lam = 1` specialization `y_{n+1} = f + T(y_n)`: when `M < 1`,
`‖selfAttentionFDeriv WQ WK WV y‖ ≤ M` for all `y` in the open unit ball `Metric.ball 0 1`, and
`‖f‖ ≤ 1 - M`, the equation `f + selfAttentionOp WQ WK WV y = y` has a unique solution in
`Metric.closedBall 0 1` and the Picard iterates converge to it. -/
theorem theorem_transformer_unitBall_convergence (WQ WK : Matrix (Fin d) (Fin k) ℝ)
    (WV : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM_lt : M < 1)
    (hderiv : ∀ y ∈ Metric.ball (0 : Matrix (Fin N) (Fin d) ℝ) 1,
      ‖selfAttentionFDeriv WQ WK WV y‖ ≤ M)
    {f : Matrix (Fin N) (Fin d) ℝ} (hf : ‖f‖ ≤ 1 - M) :
    (∃! y : Matrix (Fin N) (Fin d) ℝ,
      y ∈ Metric.closedBall (0 : Matrix (Fin N) (Fin d) ℝ) 1 ∧
        f + selfAttentionOp WQ WK WV y = y) ∧
    (∀ n : ℕ,
      picardIterate (selfAttentionOp WQ WK WV) 1 f (n + 1) =
        f + selfAttentionOp WQ WK WV (picardIterate (selfAttentionOp WQ WK WV) 1 f n)) ∧
    ∀ y ∈ Metric.closedBall (0 : Matrix (Fin N) (Fin d) ℝ) 1,
      f + selfAttentionOp WQ WK WV y = y →
        Tendsto (picardIterate (selfAttentionOp WQ WK WV) 1 f) atTop (𝓝 y) := by
  have hmain := theorem_transformer_iteration_convergence WQ WK WV (lam := 1) (f := f) zero_lt_one
    (by simpa using hM_lt) hderiv (by simpa using hf)
  have heq : ∀ y : Matrix (Fin N) (Fin d) ℝ,
      IsOperatorEqnSolution (selfAttentionOp WQ WK WV) 1 f y ↔
        f + selfAttentionOp WQ WK WV y = y := fun y ↦ by
    rw [isOperatorEqnSolution_iff, one_smul, add_comm]
  exact ⟨by simpa only [heq] using hmain.1,
    fun n ↦ by rw [picardIterate_succ, one_smul, add_comm],
    fun y hyB hy ↦ hmain.2.2.1 y hyB ((heq y).mpr hy)⟩

/-! ### Counterexample for Unbounded Initialization and Non-Vacuous Sanity Witness -/

/-- Counterexample showing the necessity of the initialization bound `‖f‖ ≤ 1 - M` on a `2`-point
grid discretization `{t₀ = 0, t₁ = 1} ⊂ [0, 1]`: with `WQ = WK = WV = Matrix.of (fun _ _ ↦ 1 / 4)`
on `Matrix (Fin 2) (Fin 1) ℝ`, the Fréchet derivative of `selfAttentionOp` has norm at most
`3 / 32 < 1` on `Metric.ball 0 1`, yet for the discretized constant function `g ≡ 10` (`f =
gridDiscretizeScalar pts g`), the Picard iterates `y_{n+1} = f + T(y_n)` lie outside the unit ball
and diverge to infinity. -/
theorem transformer_unbounded_init_counterexample :
    ∃ (pts : Fin 2 → Set.Icc (0 : ℝ) 1) (g : C(Set.Icc (0 : ℝ) 1, ℝ))
      (WQ WK WV : Matrix (Fin 1) (Fin 1) ℝ),
      (pts 0).val = 0 ∧ (pts 1).val = 1 ∧
      (∀ y ∈ Metric.ball (0 : Matrix (Fin 2) (Fin 1) ℝ) 1,
        ‖selfAttentionFDeriv WQ WK WV y‖ ≤ 3 / 32) ∧
      (3 / 32 : ℝ) < 1 ∧
      picardIterate (selfAttentionOp WQ WK WV) 1 (gridDiscretizeScalar pts g) 0 ∉
        Metric.closedBall (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 ∧
      ¬ ∃ y : Matrix (Fin 2) (Fin 1) ℝ,
        Tendsto (picardIterate (selfAttentionOp WQ WK WV) 1 (gridDiscretizeScalar pts g))
          atTop (𝓝 y) := by
  let pts : Fin 2 → Set.Icc (0 : ℝ) 1 := fun i ↦
    if i = 0 then ⟨0, left_mem_Icc.mpr zero_le_one⟩ else ⟨1, right_mem_Icc.mpr zero_le_one⟩
  let g : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 10
  let f : Matrix (Fin 2) (Fin 1) ℝ := gridDiscretizeScalar pts g
  let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
  have hnormW : ‖W‖ ≤ 1 / 4 := (Matrix.norm_le_iff (by norm_num)).mpr fun _ _ ↦ by simp [W]
  have hnormW3 : ‖W‖ * ‖W‖ * ‖W‖ ≤ 1 / 64 := by
    have hW2 : ‖W‖ * ‖W‖ ≤ 1 / 16 := by nlinarith [norm_nonneg W]
    nlinarith [norm_nonneg W]
  refine ⟨pts, g, W, W, W, rfl, rfl, ?_, by norm_num, ?_, ?_⟩
  · intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    calc
      ‖selfAttentionFDeriv W W W y‖ ≤ 6 * (‖W‖ * ‖W‖ * ‖W‖) * ‖y‖ ^ 2 :=
        (norm_selfAttentionFDeriv_le W W W y).trans_eq (by push_cast; ring)
      _ ≤ 6 * (1 / 64 : ℝ) * 1 := by nlinarith [sq_nonneg ‖y‖, norm_nonneg W]
      _ = 3 / 32 := by norm_num
  · rw [picardIterate_zero, Metric.mem_closedBall, dist_zero_right]
    have h10 : (10 : ℝ) ≤ ‖f‖ := by
      simpa [f, g] using Matrix.norm_apply_le_norm f (i := 0) (j := 0)
    linarith
  · rintro ⟨yLim, hlim⟩
    have hgrowth : ∀ n : ℕ, ∃ a : ℝ, (10 : ℝ) + n ≤ a ∧
        picardIterate (selfAttentionOp W W W) 1 f n = Matrix.of fun _ _ ↦ a := by
      intro n
      induction n with
      | zero =>
        refine ⟨10, by simp, ?_⟩
        ext i j
        simp [f, g]
      | succ n ih =>
        rcases ih with ⟨a, ha_le, ha_eq⟩
        refine ⟨(1 / 32 : ℝ) * a ^ 3 + 10, ?_, ?_⟩
        · rw [Nat.cast_add, Nat.cast_one]
          have ha : 10 ≤ a := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have ha2 : 100 ≤ a ^ 2 := by nlinarith
          have ha3 : 100 * a ≤ a ^ 3 := by nlinarith
          linarith
        · rw [picardIterate_succ, ha_eq]
          ext i j
          fin_cases j
          simp [selfAttentionOp_apply, W, f, g, Matrix.mul_apply]
          ring
    obtain ⟨N₀, hN₀⟩ :=
      eventually_atTop.1 ((tendsto_order.1 hlim.norm).2 (‖yLim‖ + 1) (by linarith))
    let m : ℕ := Nat.ceil (‖yLim‖ + 1)
    let n : ℕ := max N₀ m
    have hn1 : ‖picardIterate (selfAttentionOp W W W) 1 f n‖ < ‖yLim‖ + 1 :=
      hN₀ n (le_max_left _ _)
    rcases hgrowth n with ⟨a, ha_le, ha_eq⟩
    have hn2 : (10 : ℝ) + n ≤ ‖picardIterate (selfAttentionOp W W W) 1 f n‖ := by
      have hpos : 0 ≤ a := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have habs :=
        Matrix.norm_apply_le_norm (picardIterate (selfAttentionOp W W W) 1 f n) (i := 0) (j := 0)
      rw [ha_eq] at habs ⊢
      simp only [Matrix.of_apply, Real.norm_eq_abs, abs_of_nonneg hpos] at habs
      exact ha_le.trans habs
    have hm_le : ‖yLim‖ + 1 ≤ m := Nat.le_ceil _
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast le_max_right N₀ m
    linarith

/-- Non-vacuous `N = 2, d = 1, k = 1` instantiation of `theorem_transformer_iteration_convergence`
with nonzero weights `WQ, WK, WV` and nonzero initialization `f`: `selfAttentionOp` is genuinely
nonlinear (not additive), all open-ball derivative and initialization hypotheses hold with `r = 1`,
`lam = 1`, `M = 3 / 32`, and both Picard and damped Picard (`alpha = 1 / 2`) iterations converge to
a unique nonzero solution in `Metric.closedBall 0 1`. -/
theorem transformer_iteration_nonvacuous :
    ∃ (WQ WK WV : Matrix (Fin 1) (Fin 1) ℝ) (f : Matrix (Fin 2) (Fin 1) ℝ),
      WQ ≠ 0 ∧ f ≠ 0 ∧
      selfAttentionOp WQ WK WV (f + f) ≠
        selfAttentionOp WQ WK WV f + selfAttentionOp WQ WK WV f ∧
      (∀ y ∈ Metric.ball (0 : Matrix (Fin 2) (Fin 1) ℝ) 1,
        ‖selfAttentionFDeriv WQ WK WV y‖ ≤ 3 / 32) ∧
      ‖f‖ ≤ (1 - |(1 : ℝ)| * (3 / 32)) * 1 ∧
      (∃! y : Matrix (Fin 2) (Fin 1) ℝ,
        y ∈ Metric.closedBall (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 ∧
          IsOperatorEqnSolution (selfAttentionOp WQ WK WV) 1 f y) ∧
      ∀ y ∈ Metric.closedBall (0 : Matrix (Fin 2) (Fin 1) ℝ) 1,
        IsOperatorEqnSolution (selfAttentionOp WQ WK WV) 1 f y →
          y ≠ 0 ∧
          Tendsto (picardIterate (selfAttentionOp WQ WK WV) 1 f) atTop (𝓝 y) ∧
          Tendsto (dampedPicardIterate (selfAttentionOp WQ WK WV) 1 (1 / 2) f) atTop (𝓝 y) := by
  let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
  let f : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 / 2 : ℝ) else 0
  have hW_ne : W ≠ 0 := fun h ↦ by simpa [W] using congrArg (fun A ↦ A 0 0) h
  have hf_ne : f ≠ 0 := fun h ↦ by simpa [f] using congrArg (fun A ↦ A 0 0) h
  have hnonlin : selfAttentionOp W W W (f + f) ≠
      selfAttentionOp W W W f + selfAttentionOp W W W f := fun h ↦ by
    have h0 := congrArg (fun A : Matrix (Fin 2) (Fin 1) ℝ ↦ A 0 0) h
    simp [selfAttentionOp_apply, W, f, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] at h0
    norm_num at h0
  have hnormW : ‖W‖ ≤ 1 / 4 := (Matrix.norm_le_iff (by norm_num)).mpr fun _ _ ↦ by simp [W]
  have hnormW3 : ‖W‖ * ‖W‖ * ‖W‖ ≤ 1 / 64 := by
    have hW2 : ‖W‖ * ‖W‖ ≤ 1 / 16 := by nlinarith [norm_nonneg W]
    nlinarith [norm_nonneg W]
  have hnormf : ‖f‖ ≤ 1 / 2 :=
    (Matrix.norm_le_iff (by norm_num)).mpr fun i _ ↦ by fin_cases i <;> simp [f]
  have hderiv : ∀ y ∈ Metric.ball (0 : Matrix (Fin 2) (Fin 1) ℝ) 1,
      ‖selfAttentionFDeriv W W W y‖ ≤ 3 / 32 := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    calc
      ‖selfAttentionFDeriv W W W y‖ ≤ 6 * (‖W‖ * ‖W‖ * ‖W‖) * ‖y‖ ^ 2 :=
        (norm_selfAttentionFDeriv_le W W W y).trans_eq (by push_cast; ring)
      _ ≤ 6 * (1 / 64 : ℝ) * 1 := by nlinarith [sq_nonneg ‖y‖, norm_nonneg W]
      _ = 3 / 32 := by norm_num
  have hf_le : ‖f‖ ≤ (1 - |(1 : ℝ)| * (3 / 32)) * 1 := by
    linarith [show (1 / 2 : ℝ) ≤ (1 - |(1 : ℝ)| * (3 / 32)) * 1 by norm_num]
  have hconv := theorem_transformer_iteration_convergence W W W zero_lt_one
    (by norm_num : |(1 : ℝ)| * (3 / 32) < 1) hderiv hf_le
  refine ⟨W, W, W, f, hW_ne, hf_ne, hnonlin, hderiv, hf_le, hconv.1, fun y hyB hySol ↦ ?_⟩
  have hy_ne : y ≠ 0 := by
    rintro rfl
    rw [isOperatorEqnSolution_iff, selfAttentionOp_zero, smul_zero, zero_add] at hySol
    exact hf_ne hySol
  exact ⟨hy_ne, hconv.2.2.1 y hyB hySol,
    (hconv.2.2.2 (1 / 2) (by norm_num) (by norm_num)).2 y hyB hySol⟩

end TransformerConvergence

/-! ### Appendix B: AlphaFold, Neural Integral Equations, and Autoregressive Operators -/

section AppendixExamples

/-- Single-cycle AlphaFold operator `y ↦ (S^[k] (E y)).2`, composing an Evoformer representation
operator `E` with `k` weight-sharing Structure Module iterations `S^[k]` and projecting onto the
rigid-frame output space `Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ)`. -/
def alphaFoldCycle {X Y : Type*}
    (E : X × Y → X × (Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ)))
    (S : X × (Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ)) →
      X × (Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ)))
    (k : ℕ) (y : X × Y) : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) :=
  (S^[k] (E y)).2

/-- Unapplied definitional equality for `alphaFoldCycle`. -/
theorem alphaFoldCycle_def {X Y : Type*}
    (E : X × Y → X × (Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ)))
    (S : X × (Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ)) →
      X × (Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ))) (k : ℕ) :
    alphaFoldCycle E S k = fun y ↦ (S^[k] (E y)).2 := by rfl

/-- Evaluation of `alphaFoldCycle` at `y`. -/
@[simp, grind =]
theorem alphaFoldCycle_apply {X Y : Type*}
    (E : X × Y → X × (Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ)))
    (S : X × (Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ)) →
      X × (Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ))) (k : ℕ) (y : X × Y) :
    alphaFoldCycle E S k y = (S^[k] (E y)).2 := by rfl

/-- If the weight-sharing Structure Module `S` is a contraction on a nonempty complete metric
space, then `alphaFoldCycle E S k y` converges as `k → ∞` to the rigid-frame component of the
unique fixed point of `S`. -/
theorem alphaFoldCycle_tendsto_of_contractingWith {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] (E : X × Y → X × (Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ)))
    {S : X × (Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ)) →
      X × (Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ))}
    {K : ℝ≥0} (hS : ContractingWith K S) (y : X × Y) :
    Tendsto (fun k ↦ alphaFoldCycle E S k y) atTop (𝓝 (hS.fixedPoint S).2) :=
  continuous_snd.tendsto _ |>.comp (hS.tendsto_iterate_fixedPoint (E y))

private lemma integrable_urysohnSlice {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (G : C(ℝ × Ω × Ω, ℝ)) (y : C(Ω, ℝ)) (x : Ω) :
    Integrable (fun z : Ω ↦ G (y z, x, z)) μ := by
  let g : C(Ω, ℝ) := ⟨fun z ↦ G (y z, x, z), by fun_prop⟩
  exact (integrable_const ‖g‖).mono' g.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm g z)

/-- Nonlinear Urysohn integral operator `(urysohnOp μ G y) x = ∫ z, G (y z, x, z) ∂μ` on `C(Ω, ℝ)`
associated with a continuous kernel `G : C(ℝ × Ω × Ω, ℝ)` on a compact finite-measure space `Ω`. -/
noncomputable def urysohnOp {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (G : C(ℝ × Ω × Ω, ℝ)) (y : C(Ω, ℝ)) : C(Ω, ℝ) where
  toFun x := ∫ z, G (y z, x, z) ∂μ
  continuous_toFun := by
    let F : C(Ω × Ω, ℝ) := ⟨fun p ↦ G (y p.2, p.1, p.2), by fun_prop⟩
    refine MeasureTheory.continuous_of_dominated (bound := fun _ : Ω ↦ ‖F‖) (fun x ↦ ?_)
      (fun x ↦ Filter.Eventually.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm F (x, z))
      (integrable_const ‖F‖) (Filter.Eventually.of_forall fun z ↦ by fun_prop)
    exact (show Continuous fun z : Ω ↦ G (y z, x, z) by fun_prop).aestronglyMeasurable

/-- Pointwise evaluation of `urysohnOp`. -/
@[simp, grind =]
theorem urysohnOp_apply {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (G : C(ℝ × Ω × Ω, ℝ)) (y : C(Ω, ℝ)) (x : Ω) :
    urysohnOp μ G y x = ∫ z, G (y z, x, z) ∂μ := by rfl

/-- Supremum-norm Lipschitz bound
`‖urysohnOp μ G y₁ - urysohnOp μ G y₂‖ ≤ (L * μ.real Set.univ) * ‖y₁ - y₂‖` when the kernel `G` is
`L`-Lipschitz in its state argument. -/
theorem norm_urysohnOp_sub_le {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {G : C(ℝ × Ω × Ω, ℝ)} {L : ℝ} (hL : 0 ≤ L)
    (hG : ∀ u v : ℝ, ∀ x z : Ω, |G (u, x, z) - G (v, x, z)| ≤ L * |u - v|)
    (y₁ y₂ : C(Ω, ℝ)) :
    ‖urysohnOp μ G y₁ - urysohnOp μ G y₂‖ ≤ (L * μ.real Set.univ) * ‖y₁ - y₂‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  rw [ContinuousMap.sub_apply, urysohnOp_apply, urysohnOp_apply,
    ← integral_sub (integrable_urysohnSlice μ G y₁ x) (integrable_urysohnSlice μ G y₂ x)]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const (L * ‖y₁ - y₂‖))
    (Filter.Eventually.of_forall fun z ↦ ?_)).trans_eq ?_)
  · dsimp only
    rw [Real.norm_eq_abs]
    refine (hG (y₁ z) (y₂ z) x z).trans (mul_le_mul_of_nonneg_left ?_ hL)
    simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
      ContinuousMap.norm_coe_le_norm (y₁ - y₂) z
  · rw [integral_const, smul_eq_mul]; ring

/-- Neural Integral Equation Urysohn convergence theorem: for a continuous kernel
`G : C(ℝ × Ω × Ω, ℝ)` that is `L`-Lipschitz in its first variable with
`|lam| * (L * μ.real Set.univ) < 1`, the integral equation `lam • urysohnOp μ G y + f = y` admits a
unique continuous solution `y : C(Ω, ℝ)` for every `f : C(Ω, ℝ)`, and `picardIterate` converges to
`y` in supremum norm. -/
theorem theorem_nie_urysohn_convergence {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {G : C(ℝ × Ω × Ω, ℝ)} {L lam : ℝ} (hL : 0 ≤ L)
    (hG : ∀ u v : ℝ, ∀ x z : Ω, |G (u, x, z) - G (v, x, z)| ≤ L * |u - v|)
    (hlam : |lam| * (L * μ.real Set.univ) < 1) (f : C(Ω, ℝ)) :
    (∃! y : C(Ω, ℝ), IsOperatorEqnSolution (urysohnOp μ G) lam f y) ∧
      ∀ y : C(Ω, ℝ), IsOperatorEqnSolution (urysohnOp μ G) lam f y →
        Tendsto (picardIterate (urysohnOp μ G) lam f) atTop (𝓝 y) :=
  corollary_existence (mul_nonneg hL ENNReal.toReal_nonneg) (norm_urysohnOp_sub_le μ hL hG) hlam f

/-- Strict-prefix triangular autoregressive sequence operator
`(x₀, x₁, ..., x_n) ↦ (x₀, step 0 (x₀), ..., step (n - 1) (x₀, ..., x_{n-1}))` on
`Fin (n + 1) → E`. -/
def autoregressiveOp {n : ℕ} {E : Type*} (step : (i : Fin n) → (Fin (i.val + 1) → E) → E)
    (x : Fin (n + 1) → E) : Fin (n + 1) → E :=
  Fin.cons (x 0) fun i ↦ step i fun j ↦ x (j.castLE (Nat.succ_le_succ i.isLt.le))

/-- Unapplied definitional equality for `autoregressiveOp`. -/
theorem autoregressiveOp_def {n : ℕ} {E : Type*}
    (step : (i : Fin n) → (Fin (i.val + 1) → E) → E) :
    autoregressiveOp step = fun x ↦
      Fin.cons (x 0) fun i ↦ step i fun j ↦ x (j.castLE (Nat.succ_le_succ i.isLt.le)) := by rfl

/-- Initial coordinate `(autoregressiveOp step x) 0 = x 0`. -/
@[simp, grind =]
theorem autoregressiveOp_zero {n : ℕ} {E : Type*}
    (step : (i : Fin n) → (Fin (i.val + 1) → E) → E) (x : Fin (n + 1) → E) :
    autoregressiveOp step x 0 = x 0 := by rfl

/-- Successor coordinate `(autoregressiveOp step x) i.succ` determined by the strict prefix of
`x`. -/
@[simp, grind =]
theorem autoregressiveOp_succ {n : ℕ} {E : Type*}
    (step : (i : Fin n) → (Fin (i.val + 1) → E) → E) (x : Fin (n + 1) → E) (i : Fin n) :
    autoregressiveOp step x i.succ =
      step i (fun j ↦ x (j.castLE (Nat.succ_le_succ i.isLt.le))) :=
  Fin.cons_succ _ _ i

private lemma autoregressiveOp_iterate_zero {n : ℕ} {E : Type*}
    (step : (i : Fin n) → (Fin (i.val + 1) → E) → E) (k : ℕ) (x : Fin (n + 1) → E) :
    ((autoregressiveOp step)^[k] x) 0 = x 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', autoregressiveOp_zero, ih]

private lemma autoregressiveOp_iterate_stabilizes {n : ℕ} {E : Type*}
    (step : (i : Fin n) → (Fin (i.val + 1) → E) → E) :
    ∀ (m : ℕ) (i : Fin (n + 1)), i.val = m →
      ∀ {x y : Fin (n + 1) → E}, x 0 = y 0 →
        ∀ {k₁ k₂ : ℕ}, m ≤ k₁ → m ≤ k₂ →
          ((autoregressiveOp step)^[k₁] x) i = ((autoregressiveOp step)^[k₂] y) i := by
  intro m
  refine Nat.strong_induction_on m fun m ih i hi x y hxy k₁ k₂ hk₁ hk₂ ↦ ?_
  cases i using Fin.cases with
  | zero => rw [autoregressiveOp_iterate_zero, autoregressiveOp_iterate_zero, hxy]
  | succ i' =>
    have hm_eq : i'.val + 1 = m := hi
    obtain ⟨k₁', rfl⟩ : ∃ k₁', k₁ = k₁' + 1 := ⟨k₁ - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    obtain ⟨k₂', rfl⟩ : ∃ k₂', k₂ = k₂' + 1 := ⟨k₂ - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      autoregressiveOp_succ, autoregressiveOp_succ]
    congr 1; ext j
    exact ih j.val (by omega) (j.castLE (Nat.succ_le_succ i'.isLt.le)) rfl hxy
      (by omega) (by omega)

/-- Canonical autoregressive sequence rolled out from initial token `x₀ : E` by `n` applications of
`autoregressiveOp step`. -/
def autoregressiveFixedPoint {n : ℕ} {E : Type*}
    (step : (i : Fin n) → (Fin (i.val + 1) → E) → E) (x₀ : E) : Fin (n + 1) → E :=
  (autoregressiveOp step)^[n] (fun _ ↦ x₀)

/-- Unapplied definitional equality for `autoregressiveFixedPoint`. -/
theorem autoregressiveFixedPoint_def {n : ℕ} {E : Type*}
    (step : (i : Fin n) → (Fin (i.val + 1) → E) → E) :
    autoregressiveFixedPoint step = fun x₀ ↦ (autoregressiveOp step)^[n] (fun _ ↦ x₀) := by rfl

/-- Initial token `(autoregressiveFixedPoint step x₀) 0 = x₀`. -/
@[simp, grind =]
theorem autoregressiveFixedPoint_zero {n : ℕ} {E : Type*}
    (step : (i : Fin n) → (Fin (i.val + 1) → E) → E) (x₀ : E) :
    autoregressiveFixedPoint step x₀ 0 = x₀ :=
  autoregressiveOp_iterate_zero step n (fun _ ↦ x₀)

/-- Exact finite-step convergence of triangular autoregressive operators: for any transition family
`step` (without any Lipschitz or contractivity assumption) and any initial token `x₀ : E`,
`autoregressiveFixedPoint step x₀` is the unique fixed point of `autoregressiveOp step` starting at
`x₀`, and for every sequence `x` with `x 0 = x₀` and every `m ≥ n` (in particular `m = n`), the
`m`-th iterate `(autoregressiveOp step)^[m] x` equals `autoregressiveFixedPoint step x₀`. -/
theorem theorem_autoregressive_finite_convergence {n : ℕ} {E : Type*}
    (step : (i : Fin n) → (Fin (i.val + 1) → E) → E) (x₀ : E) :
    (∃! xStar : Fin (n + 1) → E,
      xStar 0 = x₀ ∧ autoregressiveOp step xStar = xStar) ∧
      ∀ (x : Fin (n + 1) → E), x 0 = x₀ →
        ∀ m : ℕ, n ≤ m → (autoregressiveOp step)^[m] x = autoregressiveFixedPoint step x₀ := by
  have hreach : ∀ (x : Fin (n + 1) → E), x 0 = x₀ →
      ∀ m : ℕ, n ≤ m → (autoregressiveOp step)^[m] x = autoregressiveFixedPoint step x₀ :=
    fun x hx m hm ↦ funext fun i ↦ autoregressiveOp_iterate_stabilizes step i.val i rfl hx
      (Nat.le_trans (Nat.le_of_lt_succ i.isLt) hm) (Nat.le_of_lt_succ i.isLt)
  have hfp : autoregressiveOp step (autoregressiveFixedPoint step x₀) =
      autoregressiveFixedPoint step x₀ :=
    (Function.iterate_succ_apply' (autoregressiveOp step) n (fun _ ↦ x₀)).symm.trans
      (hreach (fun _ ↦ x₀) rfl (n + 1) (Nat.le_succ n))
  refine ⟨⟨autoregressiveFixedPoint step x₀,
    ⟨autoregressiveFixedPoint_zero step x₀, hfp⟩, ?_⟩, hreach⟩
  rintro y ⟨hy0, hyfp⟩
  exact (IsFixedPt.iterate hyfp n).symm.trans (hreach y hy0 n le_rfl)

end AppendixExamples

end Papers.arxiv_2310_01618
