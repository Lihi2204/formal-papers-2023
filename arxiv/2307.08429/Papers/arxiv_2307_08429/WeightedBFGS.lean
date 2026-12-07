/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. F. Prudente, D. R. Souza, "Global
   convergence of a BFGS-type algorithm for nonconvex multiobjective optimization problems",
   arXiv:2307.08429, https://arxiv.org/abs/2307.08429, DOI:
   https://doi.org/10.1007/s10589-024-00571-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2307_08429.BFGSPotential
public import Papers.arxiv_2307_08429.LinearConvergence

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hessian-Weighted BFGS Potential Bounds and Regularization Parameter Choices

This module formalizes under standard Lean axioms the Hessian-weighted BFGS quantities,
relative secant error bound, trace-log-determinant potential inequality, and the summability of
regularization parameters under both steepest-descent and quasi-Newton KKT multiplier choices from
Section 4 and Section 4.1 of L. F. Prudente and D. R. Souza, *Global convergence of a BFGS-type
algorithm for nonconvex multiobjective optimization problems* (`arXiv:2307.08429v2`).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2307_08429`:

- **Hessian-weighted BFGS quantities and potential inequality**:
  `mbfgsSTilde`, `mbfgsYTilde`, `mbfgsGammaTilde`, `mbfgsBTilde`, `mbfgsATilde`,
  `mbfgsBTildeSecant`, `mbfgsCosBetaTilde`, `mbfgsQTilde`, `mbfgsBTilde_succ_eq_bfgsUpdate`,
  `posDef_mbfgsBTilde`, `mbfgsSTilde_ne_zero`, `dotProduct_mbfgsGammaTilde_mbfgsSTilde`,
  `mbfgsGammaTilde_eq_add`, `eventually_inner_mbfgsGammaTilde_div_norm_sq_ge`,
  `exists_mbfgsYTilde_sub_sTilde_bound`, `bfgsPotential_mbfgsBTilde_succ_eq_natalAuxFun`,
  `bfgsPotential_mbfgsBTilde_succ_le`, `weighted_mbfgs_lemma`.
- **Regularization parameter summability choices**:
  `summable_mbfgsRegParam_of_steepestDescentMultiplier`,
  `exists_norm_kkt_grad_le_mul_steepestDescentDirAt`, `summable_mbfgsRegParam_of_kktMultiplier`.

## Source correspondence

Anchored to `BFGS-Global.tex` (`arXiv:2307.08429v2`):

- `\eqref{joaopessoa}` and Section 4 weighted BFGS quantities:
  `mbfgsSTilde`, `mbfgsYTilde`, `mbfgsGammaTilde`, `mbfgsBTilde`, `mbfgsATilde`,
  `mbfgsBTildeSecant`, `mbfgsCosBetaTilde`, `mbfgsQTilde`, `mbfgsBTilde_succ_eq_bfgsUpdate`,
  `posDef_mbfgsBTilde`, `mbfgsSTilde_ne_zero`, `dotProduct_mbfgsGammaTilde_mbfgsSTilde`,
  `mbfgsGammaTilde_eq_add`, `eventually_inner_mbfgsGammaTilde_div_norm_sq_ge`.
- `\label{l:rj}`, `\eqref{brasilia}`, `\eqref{fortaleza}`:
  `exists_mbfgsYTilde_sub_sTilde_bound`, `bfgsPotential_mbfgsBTilde_succ_eq_natalAuxFun`,
  `bfgsPotential_mbfgsBTilde_succ_le`, `weighted_mbfgs_lemma`.
- `\label{sec:rjk}`, `\label{assumption3}`:
  `summable_mbfgsRegParam_of_steepestDescentMultiplier`,
  `exists_norm_kkt_grad_le_mul_steepestDescentDirAt`,
  `summable_mbfgsRegParam_of_kktMultiplier`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_08429

open Multiobjective Filter Matrix Topology
open scoped ContDiff InnerProductSpace Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

private lemma inner_eq_ofLp_dotProduct {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma dotProduct_ofLp_self {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
  rw [← inner_eq_ofLp_dotProduct, real_inner_self_eq_norm_sq]

private lemma norm_toLp_sq_eq_dotProduct {n : ℕ} (u : Fin n → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u :=
  (dotProduct_ofLp_self (WithLp.toLp 2 u)).symm

private lemma norm_mulVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (A *ᵥ z.ofLp)‖ ≤ ‖A‖ * ‖z‖ :=
  A.l2_opNorm_mulVec z

private lemma abs_dotProduct_mulVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    |u.ofLp ⬝ᵥ (A *ᵥ v.ofLp)| ≤ ‖A‖ * ‖u‖ * ‖v‖ := by
  rw [← Matrix.inner_toEuclideanCLM A u v]
  calc |⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫_ℝ|
      ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ := abs_real_inner_le_norm u _
    _ ≤ ‖u‖ * (‖A‖ * ‖v‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg u)
        exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) A) v
    _ = ‖A‖ * ‖u‖ * ‖v‖ := by ring

private lemma abs_quad_le_opNorm_mul_norm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    |z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)| ≤ ‖A‖ * ‖z‖ ^ 2 := by
  simpa only [sq, mul_assoc] using abs_dotProduct_mulVec_le A z z

private lemma contDiff_coord {n m : ℕ} {k : WithTop ℕ∞}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (hF : ContDiff ℝ k F) (j : Fin m) :
    ContDiff ℝ k (fun y ↦ F y j) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).contDiff).comp hF

private lemma exists_pos_quad_bounds_of_posDef {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ z : EuclideanSpace ℝ (Fin n),
        a * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (H *ᵥ z.ofLp) ∧
          z.ofLp ⬝ᵥ (H *ᵥ z.ofLp) ≤ b * ‖z‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, 1, zero_lt_one, le_rfl, fun z ↦ ?_⟩
    rw [Subsingleton.elim z 0]; simp
  · have hpos := exists_pos_forall_mul_norm_sq_le_dotProduct_mulVec
      (B := fun _ : Fin 1 ↦ H) (fun _ ↦ hH)
    obtain ⟨a, ha, ha_le⟩ := hpos
    let b : ℝ := max a ‖H‖
    refine ⟨a, b, ha, le_max_left _ _, fun z ↦ ?_⟩
    refine ⟨ha_le 0 z, ?_⟩
    exact (abs_le.mp (abs_quad_le_opNorm_mul_norm_sq H z)).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

private lemma hasDerivAt_seg_euc {n : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ y₁ + s • (y₂ - y₁)) (y₂ - y₁) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s • (y₂ - y₁)) (y₂ - y₁) t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const (y₂ - y₁)
  exact h1.const_add y₁

private lemma gradient_seg_hasDerivAt {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (y₁ y₂ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gradient φ (y₁ + s • (y₂ - y₁)))
      (fderiv ℝ (gradient φ) (y₁ + t • (y₂ - y₁)) (y₂ - y₁)) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ y₁ + s • (y₂ - y₁)) (y₂ - y₁) t :=
    hasDerivAt_seg_euc y₁ y₂ t
  have hgrad_cd : ContDiff ℝ 1 (gradient φ) := by
    have heq : gradient φ =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ φ := by
      ext y; simp [← toDual_gradient]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hφ.fderiv_right (m := 1) (by norm_num))
  have hdiff : DifferentiableAt ℝ (gradient φ) (y₁ + t • (y₂ - y₁)) :=
    (hgrad_cd.differentiable one_ne_zero) _
  exact hdiff.hasFDerivAt.comp_hasDerivAt t hline

private lemma inner_fderiv_gradient_eq_quad {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (y u v : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ (gradient φ) y u, v⟫_ℝ =
      u.ofLp ⬝ᵥ (Optimization.hessianMatrix φ y *ᵥ v.ofLp) := by
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) y
  have hgrad : gradient φ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ φ := by
    ext z; simp [← toDual_gradient]
  have hfderiv_grad : fderiv ℝ (gradient φ) y =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ φ) y) := by
    rw [hgrad]
    exact ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.hasFDerivAt.comp y
        hdiff_fd.hasFDerivAt).fderiv
  rw [hfderiv_grad, ContinuousLinearMap.comp_apply]
  change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (fderiv ℝ (fderiv ℝ φ) y u), v⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply, Optimization.fderiv_fderiv_eq_dotProduct_mulVec]

/-! ### Weighted BFGS quantities and potential inequality -/

section WeightedBFGS

/-- Hessian-weighted step vector `\tilde{s}_j^k = \nabla^2 F_j(x^*)^{1/2} (x^{k+1} - x^k)`. -/
noncomputable def mbfgsSTilde {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (j : Fin m) : Fin n → ℝ :=
  ((Optimization.hessianMatrix (fun y ↦ F y j) xStar) ^ (1 / 2 : ℝ)) *ᵥ
    (x (k + 1) - x k).ofLp

theorem mbfgsSTilde_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (j : Fin m) :
    mbfgsSTilde F xStar x k j =
      ((Optimization.hessianMatrix (fun y ↦ F y j) xStar) ^ (1 / 2 : ℝ)) *ᵥ
        (x (k + 1) - x k).ofLp := rfl

@[simp, grind =]
theorem mbfgsSTilde_apply {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (j : Fin m) :
    mbfgsSTilde F xStar x k j =
      ((Optimization.hessianMatrix (fun y ↦ F y j) xStar) ^ (1 / 2 : ℝ)) *ᵥ
        (x (k + 1) - x k).ofLp := rfl

/-- Hessian-weighted gradient difference
`\tilde{y}_j^k = \nabla^2 F_j(x^*)^{-1/2} (\nabla F_j(x^{k+1}) - \nabla F_j(x^k))`. -/
noncomputable def mbfgsYTilde {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (j : Fin m) : Fin n → ℝ :=
  ((Optimization.hessianMatrix (fun y ↦ F y j) xStar) ^ (-(1 / 2 : ℝ))) *ᵥ
    (gradient (fun y ↦ F y j) (x (k + 1)) - gradient (fun y ↦ F y j) (x k)).ofLp

theorem mbfgsYTilde_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (j : Fin m) :
    mbfgsYTilde F xStar x k j =
      ((Optimization.hessianMatrix (fun y ↦ F y j) xStar) ^ (-(1 / 2 : ℝ))) *ᵥ
        (gradient (fun y ↦ F y j) (x (k + 1)) - gradient (fun y ↦ F y j) (x k)).ofLp := rfl

@[simp, grind =]
theorem mbfgsYTilde_apply {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (j : Fin m) :
    mbfgsYTilde F xStar x k j =
      ((Optimization.hessianMatrix (fun y ↦ F y j) xStar) ^ (-(1 / 2 : ℝ))) *ᵥ
        (gradient (fun y ↦ F y j) (x (k + 1)) - gradient (fun y ↦ F y j) (x k)).ofLp := rfl

/-- Hessian-weighted modified secant vector
`\tilde{\gamma}_j^k = \nabla^2 F_j(x^*)^{-1/2} \gamma_j^k`. -/
noncomputable def mbfgsGammaTilde {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (μ : ℕ → Fin m → ℝ) (ϑ : ℕ → ℝ)
    (k : ℕ) (j : Fin m) : Fin n → ℝ :=
  ((Optimization.hessianMatrix (fun y ↦ F y j) xStar) ^ (-(1 / 2 : ℝ))) *ᵥ
    (mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j).ofLp

theorem mbfgsGammaTilde_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (μ : ℕ → Fin m → ℝ) (ϑ : ℕ → ℝ)
    (k : ℕ) (j : Fin m) :
    mbfgsGammaTilde F xStar x μ ϑ k j =
      ((Optimization.hessianMatrix (fun y ↦ F y j) xStar) ^ (-(1 / 2 : ℝ))) *ᵥ
        (mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j).ofLp := rfl

@[simp, grind =]
theorem mbfgsGammaTilde_apply {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (μ : ℕ → Fin m → ℝ) (ϑ : ℕ → ℝ)
    (k : ℕ) (j : Fin m) :
    mbfgsGammaTilde F xStar x μ ϑ k j =
      ((Optimization.hessianMatrix (fun y ↦ F y j) xStar) ^ (-(1 / 2 : ℝ))) *ᵥ
        (mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j).ofLp := rfl

/-- Hessian-whitened BFGS approximation
`\tilde{B}_j^k = \nabla^2 F_j(x^*)^{-1/2} B_j^k \nabla^2 F_j(x^*)^{-1/2}`. -/
noncomputable def mbfgsBTilde {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (j : Fin m) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((Optimization.hessianMatrix (fun y ↦ F y j) xStar) ^ (-(1 / 2 : ℝ))) * B k j *
    ((Optimization.hessianMatrix (fun y ↦ F y j) xStar) ^ (-(1 / 2 : ℝ)))

theorem mbfgsBTilde_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (j : Fin m) :
    mbfgsBTilde F xStar B k j =
      ((Optimization.hessianMatrix (fun y ↦ F y j) xStar) ^ (-(1 / 2 : ℝ))) * B k j *
        ((Optimization.hessianMatrix (fun y ↦ F y j) xStar) ^ (-(1 / 2 : ℝ))) := rfl

@[simp, grind =]
theorem mbfgsBTilde_apply {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (j : Fin m) :
    mbfgsBTilde F xStar B k j =
      ((Optimization.hessianMatrix (fun y ↦ F y j) xStar) ^ (-(1 / 2 : ℝ))) * B k j *
        ((Optimization.hessianMatrix (fun y ↦ F y j) xStar) ^ (-(1 / 2 : ℝ))) := rfl

/-- Weighted secant curvature quotient
`\tilde{a}_j^k = \langle \tilde{\gamma}_j^k, \tilde{s}_j^k \rangle / \|\tilde{s}_j^k\|^2`. -/
noncomputable def mbfgsATilde {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (μ : ℕ → Fin m → ℝ) (ϑ : ℕ → ℝ)
    (k : ℕ) (j : Fin m) : ℝ :=
  ((mbfgsGammaTilde F xStar x μ ϑ k j) ⬝ᵥ (mbfgsSTilde F xStar x k j)) /
    ((mbfgsSTilde F xStar x k j) ⬝ᵥ (mbfgsSTilde F xStar x k j))

theorem mbfgsATilde_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (μ : ℕ → Fin m → ℝ) (ϑ : ℕ → ℝ)
    (k : ℕ) (j : Fin m) :
    mbfgsATilde F xStar x μ ϑ k j =
      ((mbfgsGammaTilde F xStar x μ ϑ k j) ⬝ᵥ (mbfgsSTilde F xStar x k j)) /
        ((mbfgsSTilde F xStar x k j) ⬝ᵥ (mbfgsSTilde F xStar x k j)) := rfl

@[simp, grind =]
theorem mbfgsATilde_apply {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (μ : ℕ → Fin m → ℝ) (ϑ : ℕ → ℝ)
    (k : ℕ) (j : Fin m) :
    mbfgsATilde F xStar x μ ϑ k j =
      ((mbfgsGammaTilde F xStar x μ ϑ k j) ⬝ᵥ (mbfgsSTilde F xStar x k j)) /
        ((mbfgsSTilde F xStar x k j) ⬝ᵥ (mbfgsSTilde F xStar x k j)) := rfl

/-- Weighted secant norm ratio
`\tilde{b}_j^k = \|\tilde{\gamma}_j^k\|^2 / \langle \tilde{\gamma}_j^k, \tilde{s}_j^k \rangle`. -/
noncomputable def mbfgsBTildeSecant {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (μ : ℕ → Fin m → ℝ) (ϑ : ℕ → ℝ)
    (k : ℕ) (j : Fin m) : ℝ :=
  ((mbfgsGammaTilde F xStar x μ ϑ k j) ⬝ᵥ (mbfgsGammaTilde F xStar x μ ϑ k j)) /
    ((mbfgsGammaTilde F xStar x μ ϑ k j) ⬝ᵥ (mbfgsSTilde F xStar x k j))

theorem mbfgsBTildeSecant_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (μ : ℕ → Fin m → ℝ) (ϑ : ℕ → ℝ)
    (k : ℕ) (j : Fin m) :
    mbfgsBTildeSecant F xStar x μ ϑ k j =
      ((mbfgsGammaTilde F xStar x μ ϑ k j) ⬝ᵥ (mbfgsGammaTilde F xStar x μ ϑ k j)) /
        ((mbfgsGammaTilde F xStar x μ ϑ k j) ⬝ᵥ (mbfgsSTilde F xStar x k j)) := rfl

@[simp, grind =]
theorem mbfgsBTildeSecant_apply {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (μ : ℕ → Fin m → ℝ) (ϑ : ℕ → ℝ)
    (k : ℕ) (j : Fin m) :
    mbfgsBTildeSecant F xStar x μ ϑ k j =
      ((mbfgsGammaTilde F xStar x μ ϑ k j) ⬝ᵥ (mbfgsGammaTilde F xStar x μ ϑ k j)) /
        ((mbfgsGammaTilde F xStar x μ ϑ k j) ⬝ᵥ (mbfgsSTilde F xStar x k j)) := rfl

/-- Weighted angle cosine `\cos \tilde{\beta}_j^k` between `\tilde{s}_j^k` and
`\tilde{B}_j^k \tilde{s}_j^k`. -/
noncomputable def mbfgsCosBetaTilde {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (j : Fin m) : ℝ :=
  bfgsCosAngle (mbfgsBTilde F xStar B k j) (mbfgsSTilde F xStar x k j)

theorem mbfgsCosBetaTilde_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (j : Fin m) :
    mbfgsCosBetaTilde F xStar x B k j =
      bfgsCosAngle (mbfgsBTilde F xStar B k j) (mbfgsSTilde F xStar x k j) := rfl

@[simp, grind =]
theorem mbfgsCosBetaTilde_apply {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (j : Fin m) :
    mbfgsCosBetaTilde F xStar x B k j =
      bfgsCosAngle (mbfgsBTilde F xStar B k j) (mbfgsSTilde F xStar x k j) := rfl

/-- Weighted Rayleigh quotient `\tilde{q}_j^k` of `\tilde{B}_j^k` along `\tilde{s}_j^k`. -/
noncomputable def mbfgsQTilde {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (j : Fin m) : ℝ :=
  bfgsRayleigh (mbfgsBTilde F xStar B k j) (mbfgsSTilde F xStar x k j)

theorem mbfgsQTilde_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (j : Fin m) :
    mbfgsQTilde F xStar x B k j =
      bfgsRayleigh (mbfgsBTilde F xStar B k j) (mbfgsSTilde F xStar x k j) := rfl

@[simp, grind =]
theorem mbfgsQTilde_apply {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (j : Fin m) :
    mbfgsQTilde F xStar x B k j =
      bfgsRayleigh (mbfgsBTilde F xStar B k j) (mbfgsSTilde F xStar x k j) := rfl

/-- Congruence equivariance of the whitened BFGS update along an MBFGS sequence:
`mbfgsBTilde F xStar B (k + 1) j = Optimization.bfgsUpdate (mbfgsBTilde F xStar B k j) ...`. -/
theorem mbfgsBTilde_succ_eq_bfgsUpdate {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (k : ℕ) (j : Fin m) :
    mbfgsBTilde F xStar B (k + 1) j =
      Optimization.bfgsUpdate (mbfgsBTilde F xStar B k j) (mbfgsSTilde F xStar x k j)
        (mbfgsGammaTilde F xStar x μ ϑ k j) := by
  rw [mbfgsBTilde_def, mbfgsBTilde_def, mbfgsSTilde_def, mbfgsGammaTilde_def, hseq.B_succ k j]
  exact rpow_neg_half_conj_bfgsUpdate (hHess j) (B k j) (x (k + 1) - x k).ofLp
    (mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j).ofLp

/-- Hereditary positive definiteness of `mbfgsBTilde F xStar B k j` along an MBFGS sequence. -/
theorem posDef_mbfgsBTilde {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (k : ℕ) (j : Fin m) :
    (mbfgsBTilde F xStar B k j).PosDef := by
  rw [mbfgsBTilde_def]
  exact posDef_rpow_neg_half_conj (hHess j) (hseq.posDef_B k j)

/-- Nonvanishing of the weighted step vector `mbfgsSTilde F xStar x k j` along an MBFGS sequence. -/
theorem mbfgsSTilde_ne_zero {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (k : ℕ) (j : Fin m) :
    mbfgsSTilde F xStar x k j ≠ 0 := by
  rw [mbfgsSTilde_def]
  intro h0
  have hinj := Matrix.mulVec_injective_of_isUnit ((hHess j).rpow_posDef (1 / 2 : ℝ)).isUnit
  have hs0 : (x (k + 1) - x k).ofLp = 0 := hinj (by simpa only [mulVec_zero] using h0)
  exact hseq.step_ne_zero k (WithLp.ofLp_injective 2 hs0)

/-- Dual invariance identity `mbfgsGammaTilde ⬝ᵥ mbfgsSTilde = ⟪mbfgsGamma, s^k⟫_ℝ` and strict
positivity of the weighted curvature product. -/
theorem dotProduct_mbfgsGammaTilde_mbfgsSTilde {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (k : ℕ) (j : Fin m) :
    mbfgsGammaTilde F xStar x μ ϑ k j ⬝ᵥ mbfgsSTilde F xStar x k j =
        ⟪mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j, x (k + 1) - x k⟫_ℝ ∧
      0 < mbfgsGammaTilde F xStar x μ ϑ k j ⬝ᵥ mbfgsSTilde F xStar x k j := by
  have heq : mbfgsGammaTilde F xStar x μ ϑ k j ⬝ᵥ mbfgsSTilde F xStar x k j =
      ⟪mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j, x (k + 1) - x k⟫_ℝ := by
    rw [mbfgsGammaTilde_def, mbfgsSTilde_def, dotProduct_rpow_neg_half_rpow_half (hHess j),
      ← inner_eq_ofLp_dotProduct]
  exact ⟨heq, heq ▸ hseq.inner_mbfgsGamma_pos k j⟩

private lemma rpow_half_mulVec_dotProduct {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (v : Fin n → ℝ) :
    ((A ^ (1 / 2 : ℝ)) *ᵥ v) ⬝ᵥ ((A ^ (1 / 2 : ℝ)) *ᵥ v) = v ⬝ᵥ (A *ᵥ v) := by
  have hsymm : (A ^ (1 / 2 : ℝ)).IsSymm := isSymm_rpow_of_posDef hA (1 / 2 : ℝ)
  calc ((A ^ (1 / 2 : ℝ)) *ᵥ v) ⬝ᵥ ((A ^ (1 / 2 : ℝ)) *ᵥ v)
      = (v ᵥ* (A ^ (1 / 2 : ℝ))ᵀ) ⬝ᵥ ((A ^ (1 / 2 : ℝ)) *ᵥ v) := by rw [← vecMul_transpose]
    _ = (v ᵥ* (A ^ (1 / 2 : ℝ))) ⬝ᵥ ((A ^ (1 / 2 : ℝ)) *ᵥ v) := by rw [hsymm.eq]
    _ = v ⬝ᵥ ((A ^ (1 / 2 : ℝ)) *ᵥ ((A ^ (1 / 2 : ℝ)) *ᵥ v)) :=
        (dotProduct_mulVec _ _ _).symm
    _ = v ⬝ᵥ (((A ^ (1 / 2 : ℝ)) * (A ^ (1 / 2 : ℝ))) *ᵥ v) := by rw [mulVec_mulVec]
    _ = v ⬝ᵥ (A *ᵥ v) := by rw [rpow_half_mul_rpow_half hA]

private lemma rpow_neg_half_eq_inv_mul_rpow_half {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) :
    A ^ (-(1 / 2 : ℝ)) = A⁻¹ * A ^ (1 / 2 : ℝ) := by
  have h1 : A ^ (-(1 / 2 : ℝ)) * A = A ^ (1 / 2 : ℝ) := by
    conv_lhs => rhs; rw [← rpow_half_mul_rpow_half hA]
    rw [← Matrix.mul_assoc, rpow_neg_half_mul_rpow_half hA, Matrix.one_mul]
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hL : A * A ^ (-(1 / 2 : ℝ)) = A ^ (1 / 2 : ℝ) := by
    have hsymmA : Aᵀ = A := hA.isHermitian.isSymm.eq
    have hsymmR : (A ^ (1 / 2 : ℝ))ᵀ = A ^ (1 / 2 : ℝ) :=
      (isSymm_rpow_of_posDef hA (1 / 2 : ℝ)).eq
    have hsymmL : (A ^ (-(1 / 2 : ℝ)))ᵀ = A ^ (-(1 / 2 : ℝ)) :=
      (isSymm_rpow_of_posDef hA (-(1 / 2 : ℝ))).eq
    have h1t := congrArg Matrix.transpose h1
    rwa [Matrix.transpose_mul, hsymmA, hsymmL, hsymmR] at h1t
  calc A ^ (-(1 / 2 : ℝ))
      = A⁻¹ * (A * A ^ (-(1 / 2 : ℝ))) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = A⁻¹ * A ^ (1 / 2 : ℝ) := by rw [hL]

/-- Decomposition `mbfgsGammaTilde = mbfgsYTilde + r_j^k • (H_j^{-1} *ᵥ mbfgsSTilde)`. -/
theorem mbfgsGammaTilde_eq_add {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (μ : ℕ → Fin m → ℝ) (ϑ : ℕ → ℝ)
    {k : ℕ} {j : Fin m}
    (hHess : (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef) :
    mbfgsGammaTilde F xStar x μ ϑ k j =
      mbfgsYTilde F xStar x k j +
        mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j •
          ((Optimization.hessianMatrix (fun y ↦ F y j) xStar)⁻¹ *ᵥ mbfgsSTilde F xStar x k j) := by
  rw [mbfgsGammaTilde_def, mbfgsYTilde_def, mbfgsSTilde_def]
  have hofLp : (mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j).ofLp =
      (gradient (fun y ↦ F y j) (x (k + 1)) - gradient (fun y ↦ F y j) (x k)).ofLp +
        mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j • (x (k + 1) - x k).ofLp := by
    rw [mbfgsGamma_def]; rfl
  rw [hofLp, mulVec_add, mulVec_smul]
  congr 1
  rw [rpow_neg_half_eq_inv_mul_rpow_half hHess, mulVec_mulVec]

/-- Eventually along any convergent modified BFGS sequence under positive definite coordinate
Hessians at `xStar`, `(\tilde{\gamma}_j^k)^\top \tilde{s}_j^k / \|s^k\|^2 ≥ L_low` holds
uniformly in `j`. -/
theorem eventually_inner_mbfgsGammaTilde_div_norm_sq_ge {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef) :
    ∃ L_low > 0, ∀ᶠ k in atTop, ∀ j,
      L_low ≤ ((mbfgsGammaTilde F xStar x μ ϑ k j) ⬝ᵥ (mbfgsSTilde F xStar x k j)) /
        ‖x (k + 1) - x k‖ ^ 2 := by
  obtain ⟨r₀, hr₀, L_low, hL_low, _, _, _, _, _, hmono, _⟩ := exists_ball_hessian_bounds hF2 hHess
  refine ⟨L_low, hL_low, ?_⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hx_lim.eventually (Metric.ball_mem_nhds xStar hr₀))
  rw [eventually_atTop]
  refine ⟨K₀, fun k hk j ↦ ?_⟩
  have hcurv := (dotProduct_mbfgsGammaTilde_mbfgsSTilde hseq hHess k j).1
  have hs_pos : 0 < ‖x (k + 1) - x k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hseq.step_ne_zero k))
  have hm := hmono j (x (k + 1)) (hK₀ (k + 1) (by omega)) (x k) (hK₀ k hk)
  have hη : L_low ≤ mbfgsEta F (x k) (x (k + 1)) j := by
    rw [mbfgsEta_def, le_div_iff₀ hs_pos]; exact hm
  have hr_nn : 0 ≤ mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j := by
    rw [mbfgsRegParam_def]
    exact add_nonneg (le_max_right _ _)
      (mul_nonneg (hseq.ϑMin_pos.le.trans (hseq.ϑ_mem k).1) (norm_nonneg _))
  have hgamma : L_low * ‖x (k + 1) - x k‖ ^ 2 ≤
      ⟪mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j, x (k + 1) - x k⟫_ℝ := by
    rw [mbfgsGamma_def, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    nlinarith
  rw [hcurv, le_div_iff₀ hs_pos]
  exact hgamma

/-- Relative weighted secant error bound along an MBFGS sequence under Hölder-continuous
Hessians near `xStar`:
`‖ỹ_j^k - s̃_j^k‖ / ‖s̃_j^k‖ ≤ c̄_j max(‖x^{k+1}-x^*‖^ν, ‖x^k-x^*‖^ν)`. -/
theorem exists_mbfgsYTilde_sub_sTilde_bound {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax ν M : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) (hM : 0 < M)
    (hHolder : ∀ᶠ y in 𝓝 xStar, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ M * ‖y - xStar‖ ^ ν) :
    ∀ j, ∃ cBar > 0, ∀ k,
      ‖WithLp.toLp 2 (mbfgsYTilde F xStar x k j - mbfgsSTilde F xStar x k j)‖ /
        ‖WithLp.toLp 2 (mbfgsSTilde F xStar x k j)‖ ≤
          cBar * max (‖x (k + 1) - xStar‖ ^ ν) (‖x k - xStar‖ ^ ν) := by
  intro j
  have hF1 : ContDiff ℝ 1 F := hF2.of_le one_le_two
  have hne : ∀ k, x k ≠ xStar := fun k ↦
    ne_limit_of_isLocallyWeaklyEfficient hseq hF1 hOpt.isLocallyWeaklyEfficient k
  have heps_pos : ∀ k, 0 < max (‖x (k + 1) - xStar‖ ^ ν) (‖x k - xStar‖ ^ ν) := fun k ↦
    lt_max_of_lt_right (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne k))) ν)
  set HStar := Optimization.hessianMatrix (fun y ↦ F y j) xStar
  let S := HStar ^ (-(1 / 2 : ℝ))
  let R := HStar ^ (1 / 2 : ℝ)
  have hS_pos : S.PosDef := (hHess j).rpow_posDef (-(1 / 2 : ℝ))
  have hR_pos : R.PosDef := (hHess j).rpow_posDef (1 / 2 : ℝ)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hHolder
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hx_lim.eventually (Metric.ball_mem_nhds xStar hr₁_pos))
  obtain ⟨aH, bH, haH_pos, _, hH_quad⟩ := exists_pos_quad_bounds_of_posDef (hHess j)
  have haH_norm : ∀ v : EuclideanSpace ℝ (Fin n),
      Real.sqrt aH * ‖v‖ ≤ ‖WithLp.toLp 2 (R *ᵥ v.ofLp)‖ := fun v ↦ by
    have h1 : aH * ‖v‖ ^ 2 ≤ ‖WithLp.toLp 2 (R *ᵥ v.ofLp)‖ ^ 2 := by
      have hLHS : aH * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (HStar *ᵥ v.ofLp) := (hH_quad v).1
      have hRHS : ‖WithLp.toLp 2 (R *ᵥ v.ofLp)‖ ^ 2 = v.ofLp ⬝ᵥ (HStar *ᵥ v.ofLp) := by
        rw [norm_toLp_sq_eq_dotProduct]
        exact rpow_half_mulVec_dotProduct (hHess j) v.ofLp
      exact hLHS.trans_eq hRHS.symm
    have hsqrt := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul haH_pos.le, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      at hsqrt
    exact hsqrt
  have hnorm_diff_tail : ∀ k ≥ K₀,
      ‖WithLp.toLp 2 (mbfgsYTilde F xStar x k j - mbfgsSTilde F xStar x k j)‖ ≤
        (‖S‖ * M / Real.sqrt aH) *
          max (‖x (k + 1) - xStar‖ ^ ν) (‖x k - xStar‖ ^ ν) *
          ‖WithLp.toLp 2 (mbfgsSTilde F xStar x k j)‖ := fun k hk ↦ by
    let sk := x (k + 1) - x k
    let yk := gradient (fun y ↦ F y j) (x (k + 1)) - gradient (fun y ↦ F y j) (x k)
    have hS_R : S *ᵥ (HStar *ᵥ sk.ofLp) = R *ᵥ sk.ofLp := by
      dsimp only [S, R]
      rw [mulVec_mulVec]
      have hmul : HStar ^ (-(1 / 2 : ℝ)) * HStar = HStar ^ (1 / 2 : ℝ) := by
        have hdet : IsUnit HStar.det := isUnit_iff_ne_zero.mpr (hHess j).det_pos.ne'
        have hsq : HStar ^ (1 / 2 : ℝ) * HStar ^ (1 / 2 : ℝ) = HStar :=
          rpow_half_mul_rpow_half (hHess j)
        calc HStar ^ (-(1 / 2 : ℝ)) * HStar
            = HStar⁻¹ * HStar ^ (1 / 2 : ℝ) * HStar := by
              rw [rpow_neg_half_eq_inv_mul_rpow_half (hHess j)]
          _ = HStar⁻¹ * (HStar ^ (1 / 2 : ℝ) * HStar) := by rw [Matrix.mul_assoc]
          _ = HStar⁻¹ * (HStar ^ (1 / 2 : ℝ) * (HStar ^ (1 / 2 : ℝ) * HStar ^ (1 / 2 : ℝ))) := by
              rw [hsq]
          _ = HStar⁻¹ * ((HStar ^ (1 / 2 : ℝ) * HStar ^ (1 / 2 : ℝ)) * HStar ^ (1 / 2 : ℝ)) := by
              rw [Matrix.mul_assoc]
          _ = HStar⁻¹ * (HStar * HStar ^ (1 / 2 : ℝ)) := by rw [hsq]
          _ = (HStar⁻¹ * HStar) * HStar ^ (1 / 2 : ℝ) := by rw [Matrix.mul_assoc]
          _ = HStar ^ (1 / 2 : ℝ) := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      rw [hmul]
    have hdiff_vec : mbfgsYTilde F xStar x k j - mbfgsSTilde F xStar x k j =
        S *ᵥ (yk.ofLp - HStar *ᵥ sk.ofLp) := by
      rw [mbfgsYTilde_def, mbfgsSTilde_def, mulVec_sub, hS_R]
    let dvec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (yk.ofLp - HStar *ᵥ sk.ofLp)
    have hnorm_S : ‖WithLp.toLp 2 (mbfgsYTilde F xStar x k j - mbfgsSTilde F xStar x k j)‖ ≤
        ‖S‖ * ‖dvec‖ := by
      rw [hdiff_vec]
      exact norm_mulVec_le S dvec
    have hFj : ContDiff ℝ 2 (fun y ↦ F y j) := contDiff_coord hF2 j
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x k + t • sk
    let g_err : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
      gradient (fun y ↦ F y j) (γ t) - t • WithLp.toLp 2 (HStar *ᵥ sk.ofLp)
    have hgrad_deriv : ∀ t, HasDerivAt (fun s ↦ gradient (fun y ↦ F y j) (γ s))
        (fderiv ℝ (gradient (fun y ↦ F y j)) (γ t) sk) t := fun t ↦
      gradient_seg_hasDerivAt hFj (x k) (x (k + 1)) t
    have hlin_deriv : ∀ t, HasDerivAt (fun s : ℝ ↦ s • WithLp.toLp 2 (HStar *ᵥ sk.ofLp))
        (WithLp.toLp 2 (HStar *ᵥ sk.ofLp)) t := fun t ↦ by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const (WithLp.toLp 2 (HStar *ᵥ sk.ofLp))
    have hderiv_err : ∀ t, HasDerivAt g_err
        (fderiv ℝ (gradient (fun y ↦ F y j)) (γ t) sk - WithLp.toLp 2 (HStar *ᵥ sk.ofLp)) t :=
      fun t ↦ (hgrad_deriv t).sub (hlin_deriv t)
    have hbound_err : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ (gradient (fun y ↦ F y j)) (γ t) sk - WithLp.toLp 2 (HStar *ᵥ sk.ofLp)‖ ≤
          M * max (‖x (k + 1) - xStar‖ ^ ν) (‖x k - xStar‖ ^ ν) * ‖sk‖ := by
      intro t ht
      have hsymm : (Optimization.hessianMatrix (fun y ↦ F y j) (γ t)).IsSymm :=
        Optimization.hessianMatrix_isSymm hFj.contDiffAt
      have hself : fderiv ℝ (gradient (fun y ↦ F y j)) (γ t) sk =
          WithLp.toLp 2 (Optimization.hessianMatrix (fun y ↦ F y j) (γ t) *ᵥ sk.ofLp) := by
        let err := fderiv ℝ (gradient (fun y ↦ F y j)) (γ t) sk -
          WithLp.toLp 2 (Optimization.hessianMatrix (fun y ↦ F y j) (γ t) *ᵥ sk.ofLp)
        have herr0 : ⟪err, err⟫_ℝ = 0 := by
          have hpair : ∀ u : EuclideanSpace ℝ (Fin n),
              ⟪fderiv ℝ (gradient (fun y ↦ F y j)) (γ t) sk, u⟫_ℝ =
                ⟪WithLp.toLp 2 (Optimization.hessianMatrix (fun y ↦ F y j) (γ t) *ᵥ sk.ofLp),
                  u⟫_ℝ := fun u ↦ by
            rw [inner_fderiv_gradient_eq_quad hFj, inner_eq_ofLp_dotProduct, WithLp.ofLp_toLp,
              hsymm.dotProduct_mulVec_comm, dotProduct_comm]
          rw [inner_sub_left, hpair err, sub_self]
        rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at herr0
        exact sub_eq_zero.mp herr0
      have hvec_sub :
          fderiv ℝ (gradient (fun y ↦ F y j)) (γ t) sk - WithLp.toLp 2 (HStar *ᵥ sk.ofLp) =
            WithLp.toLp 2
              ((Optimization.hessianMatrix (fun y ↦ F y j) (γ t) - HStar) *ᵥ sk.ofLp) := by
        rw [hself]
        apply WithLp.ofLp_injective 2
        simp only [WithLp.ofLp_sub, Matrix.sub_mulVec]
      have hγ_ball : γ t ∈ Metric.ball xStar r₁ :=
        (convex_ball xStar r₁).add_smul_sub_mem (hK₀ k hk) (hK₀ (k + 1) (by omega)) ht
      have hhol := hr₁ hγ_ball j
      have hdist_seg : ‖γ t - xStar‖ ≤ max ‖x (k + 1) - xStar‖ ‖x k - xStar‖ := by
        have hrepr : γ t - xStar = (1 - t) • (x k - xStar) + t • (x (k + 1) - xStar) := by
          dsimp only [γ, sk]; module
        rw [hrepr]
        have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have ht0 : 0 ≤ t := ht.1
        calc ‖(1 - t) • (x k - xStar) + t • (x (k + 1) - xStar)‖
            ≤ ‖(1 - t) • (x k - xStar)‖ + ‖t • (x (k + 1) - xStar)‖ := norm_add_le _ _
          _ = (1 - t) * ‖x k - xStar‖ + t * ‖x (k + 1) - xStar‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg h1mt, Real.norm_of_nonneg ht0]
          _ ≤ (1 - t) * max ‖x (k + 1) - xStar‖ ‖x k - xStar‖ +
                t * max ‖x (k + 1) - xStar‖ ‖x k - xStar‖ := by
              gcongr
              · exact le_max_right _ _
              · exact le_max_left _ _
          _ = max ‖x (k + 1) - xStar‖ ‖x k - xStar‖ := by ring
      have hpow_seg : ‖γ t - xStar‖ ^ ν ≤ max (‖x (k + 1) - xStar‖ ^ ν) (‖x k - xStar‖ ^ ν) := by
        have hrpow := Real.rpow_le_rpow (norm_nonneg _) hdist_seg hν.1.le
        rcases le_total ‖x (k + 1) - xStar‖ ‖x k - xStar‖ with hmax | hmax
        · rw [max_eq_right hmax] at hrpow
          exact hrpow.trans (le_max_right _ _)
        · rw [max_eq_left hmax] at hrpow
          exact hrpow.trans (le_max_left _ _)
      rw [hvec_sub]
      calc ‖WithLp.toLp 2 ((Optimization.hessianMatrix (fun y ↦ F y j) (γ t) - HStar) *ᵥ sk.ofLp)‖
          ≤ ‖Optimization.hessianMatrix (fun y ↦ F y j) (γ t) - HStar‖ * ‖sk‖ :=
            norm_mulVec_le _ sk
        _ ≤ (M * ‖γ t - xStar‖ ^ ν) * ‖sk‖ :=
            mul_le_mul_of_nonneg_right hhol (norm_nonneg _)
        _ ≤ (M * max (‖x (k + 1) - xStar‖ ^ ν) (‖x k - xStar‖ ^ ν)) * ‖sk‖ := by
            gcongr
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hderiv_err t).hasDerivWithinAt) hbound_err
      (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    have hg_diff : g_err 1 - g_err 0 = dvec := by
      apply WithLp.ofLp_injective 2
      simp only [g_err, γ, one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero,
        WithLp.ofLp_sub, dvec, sk, yk]
      abel
    rw [norm_sub_rev, hg_diff, zero_sub, norm_neg, norm_one, mul_one] at hmvt
    have hsk_le : ‖sk‖ ≤ (1 / Real.sqrt aH) * ‖WithLp.toLp 2 (mbfgsSTilde F xStar x k j)‖ := by
      have ha := haH_norm sk
      rw [mbfgsSTilde_def]
      calc ‖sk‖ = (1 / Real.sqrt aH) * (Real.sqrt aH * ‖sk‖) := by
            field_simp [(Real.sqrt_pos.mpr haH_pos).ne']
        _ ≤ (1 / Real.sqrt aH) * ‖WithLp.toLp 2 (R *ᵥ sk.ofLp)‖ :=
            mul_le_mul_of_nonneg_left ha (by positivity)
    calc ‖WithLp.toLp 2 (mbfgsYTilde F xStar x k j - mbfgsSTilde F xStar x k j)‖
        ≤ ‖S‖ * ‖dvec‖ := hnorm_S
      _ ≤ ‖S‖ * (M * max (‖x (k + 1) - xStar‖ ^ ν) (‖x k - xStar‖ ^ ν) * ‖sk‖) :=
          mul_le_mul_of_nonneg_left hmvt (norm_nonneg S)
      _ ≤ ‖S‖ * (M * max (‖x (k + 1) - xStar‖ ^ ν) (‖x k - xStar‖ ^ ν) *
            ((1 / Real.sqrt aH) * ‖WithLp.toLp 2 (mbfgsSTilde F xStar x k j)‖)) := by
          gcongr
      _ = (‖S‖ * M / Real.sqrt aH) *
            max (‖x (k + 1) - xStar‖ ^ ν) (‖x k - xStar‖ ^ ν) *
            ‖WithLp.toLp 2 (mbfgsSTilde F xStar x k j)‖ := by ring
  let cTail : ℝ := max 1 (‖S‖ * M / Real.sqrt aH)
  let cHead : ℝ := ∑ k ∈ Finset.range K₀,
    (‖WithLp.toLp 2 (mbfgsYTilde F xStar x k j - mbfgsSTilde F xStar x k j)‖ /
      ‖WithLp.toLp 2 (mbfgsSTilde F xStar x k j)‖) /
      max (‖x (k + 1) - xStar‖ ^ ν) (‖x k - xStar‖ ^ ν)
  refine ⟨max cTail cHead, lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (le_max_left _ _), fun k ↦ ?_⟩
  by_cases hk : K₀ ≤ k
  · have hs_pos : 0 < ‖WithLp.toLp 2 (mbfgsSTilde F xStar x k j)‖ :=
      norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr (mbfgsSTilde_ne_zero hseq hHess k j))
    rw [div_le_iff₀ hs_pos]
    exact (hnorm_diff_tail k hk).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (heps_pos k).le)
      hs_pos.le)
  · push Not at hk
    have hsingle :
        (‖WithLp.toLp 2 (mbfgsYTilde F xStar x k j - mbfgsSTilde F xStar x k j)‖ /
          ‖WithLp.toLp 2 (mbfgsSTilde F xStar x k j)‖) /
          max (‖x (k + 1) - xStar‖ ^ ν) (‖x k - xStar‖ ^ ν) ≤ cHead :=
      Finset.single_le_sum (f := fun i ↦
        (‖WithLp.toLp 2 (mbfgsYTilde F xStar x i j - mbfgsSTilde F xStar x i j)‖ /
          ‖WithLp.toLp 2 (mbfgsSTilde F xStar x i j)‖) /
          max (‖x (i + 1) - xStar‖ ^ ν) (‖x i - xStar‖ ^ ν))
        (fun i _ ↦ div_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) (heps_pos i).le)
        (Finset.mem_range.mpr hk)
    exact (div_le_iff₀ (heps_pos k)).mp (hsingle.trans (le_max_right _ _))

/-- Exact weighted BFGS potential identity in terms of `natalAuxFun`. -/
theorem bfgsPotential_mbfgsBTilde_succ_eq_natalAuxFun {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (k : ℕ) (j : Fin m) :
    bfgsPotential (mbfgsBTilde F xStar B (k + 1) j) =
      bfgsPotential (mbfgsBTilde F xStar B k j) +
        (mbfgsBTildeSecant F xStar x μ ϑ k j - Real.log (mbfgsATilde F xStar x μ ϑ k j) - 1) +
        natalAuxFun (mbfgsQTilde F xStar x B k j / (mbfgsCosBetaTilde F xStar x B k j) ^ 2) +
        Real.log ((mbfgsCosBetaTilde F xStar x B k j) ^ 2) := by
  rw [mbfgsBTilde_succ_eq_bfgsUpdate hseq hHess k j]
  exact bfgsPotential_bfgsUpdate_eq (posDef_mbfgsBTilde hseq hHess k j)
    (mbfgsSTilde_ne_zero hseq hHess k j)
    (dotProduct_mbfgsGammaTilde_mbfgsSTilde hseq hHess k j).2

/-- One-step weighted BFGS potential inequality. -/
theorem bfgsPotential_mbfgsBTilde_succ_le {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (k : ℕ) (j : Fin m) :
    bfgsPotential (mbfgsBTilde F xStar B (k + 1) j) ≤
      bfgsPotential (mbfgsBTilde F xStar B k j) +
        (mbfgsBTildeSecant F xStar x μ ϑ k j - Real.log (mbfgsATilde F xStar x μ ϑ k j) - 1) +
        (1 - mbfgsQTilde F xStar x B k j / (mbfgsCosBetaTilde F xStar x B k j) ^ 2 +
          Real.log (mbfgsQTilde F xStar x B k j / (mbfgsCosBetaTilde F xStar x B k j) ^ 2)) +
        Real.log ((mbfgsCosBetaTilde F xStar x B k j) ^ 2) := by
  have heq := bfgsPotential_mbfgsBTilde_succ_eq_natalAuxFun hseq hHess k j
  rw [natalAuxFun_def] at heq
  exact heq.le

/-- Combined weighted BFGS bound: relative weighted secant error bound and
one-step potential inequality. -/
theorem weighted_mbfgs_lemma {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax ν M : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) (hM : 0 < M)
    (hHolder : ∀ᶠ y in 𝓝 xStar, ∀ j,
      ‖Optimization.hessianMatrix (fun z ↦ F z j) y -
        Optimization.hessianMatrix (fun z ↦ F z j) xStar‖ ≤ M * ‖y - xStar‖ ^ ν) :
    (∀ j, ∃ cBar > 0, ∀ k,
      ‖WithLp.toLp 2 (mbfgsYTilde F xStar x k j - mbfgsSTilde F xStar x k j)‖ /
        ‖WithLp.toLp 2 (mbfgsSTilde F xStar x k j)‖ ≤
          cBar * max (‖x (k + 1) - xStar‖ ^ ν) (‖x k - xStar‖ ^ ν)) ∧
      (∀ k j,
        bfgsPotential (mbfgsBTilde F xStar B (k + 1) j) ≤
          bfgsPotential (mbfgsBTilde F xStar B k j) +
            (mbfgsBTildeSecant F xStar x μ ϑ k j - Real.log (mbfgsATilde F xStar x μ ϑ k j) - 1) +
            (1 - mbfgsQTilde F xStar x B k j / (mbfgsCosBetaTilde F xStar x B k j) ^ 2 +
              Real.log (mbfgsQTilde F xStar x B k j / (mbfgsCosBetaTilde F xStar x B k j) ^ 2)) +
            Real.log ((mbfgsCosBetaTilde F xStar x B k j) ^ 2)) :=
  ⟨exists_mbfgsYTilde_sub_sTilde_bound hseq hF2 hx_lim hOpt hHess hν hM hHolder,
    bfgsPotential_mbfgsBTilde_succ_le hseq hHess⟩

end WeightedBFGS

/-! ### Regularization parameter summability choices -/

section RegularizationChoices

private lemma summable_mbfgsRegParam_of_grad_bound {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax δ : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hδ_pos : 0 < δ)
    (hbound : ∀ k, ‖∑ i, μ k i • gradient (fun y ↦ F y i) (x k)‖ ≤
      δ * ‖steepestDescentDirAt F (x k)‖) :
    ∀ j, Summable fun k ↦ mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j := by
  intro j
  have hF1 : ContDiff ℝ 1 F := hF2.of_le one_le_two
  have hcrit : IsParetoCritical F xStar :=
    hOpt.isLocallyWeaklyEfficient.isParetoCritical fun i ↦
      ((contDiff_coord hF1 i).differentiable one_ne_zero) xStar
  have hsd_star : steepestDescentDirAt F xStar = 0 :=
    isParetoCritical_iff_steepestDescentDirAt_eq_zero.mp hcrit
  obtain ⟨r₀, hr₀, L_low, _, L_high, hL_high, _, _, _, hmono, hlip⟩ :=
    exists_ball_hessian_bounds hF2 hHess
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hx_lim.eventually (Metric.ball_mem_nhds xStar hr₀))
  have hnorm_sum : Summable fun k ↦ ‖x k - xStar‖ := by
    have hs := summable_norm_sub_rpow_of_isMBFGSSequence hseq hF2 hx_lim hOpt hHess zero_lt_one
    simpa only [Real.rpow_one] using hs
  have hC_sum : Summable fun k ↦ (δ * ϑMax * L_high) * ‖x k - xStar‖ :=
    hnorm_sum.mul_left _
  refine (summable_nat_add_iff K₀).mp ?_
  refine (hC_sum.comp_injective (add_right_injective K₀)).of_nonneg_of_le ?_ ?_
  · intro t
    rw [mbfgsRegParam_def]
    exact add_nonneg (le_max_right _ _)
      (mul_nonneg (hseq.ϑMin_pos.le.trans (hseq.ϑ_mem _).1) (norm_nonneg _))
  · intro t
    let ℓ := t + K₀
    have hℓ : K₀ ≤ ℓ := Nat.le_add_left K₀ t
    have hs_pos : 0 < ‖x (ℓ + 1) - x ℓ‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (hseq.step_ne_zero ℓ))
    have hm := hmono j (x (ℓ + 1)) (hK₀ (ℓ + 1) (by omega)) (x ℓ) (hK₀ ℓ hℓ)
    have hη_nn : 0 ≤ mbfgsEta F (x ℓ) (x (ℓ + 1)) j := by
      rw [mbfgsEta_def]
      exact div_nonneg (le_trans (mul_nonneg (by linarith : 0 ≤ L_low) (sq_nonneg _)) hm) hs_pos.le
    have hmax0 : max (-mbfgsEta F (x ℓ) (x (ℓ + 1)) j) 0 = 0 := max_eq_right (by linarith)
    have hsd_lip := abs_norm_steepestDescentDirAt_sub_le
      (fun a ha b hb i ↦ hlip i a ha b hb) (hK₀ ℓ hℓ) (Metric.mem_ball_self hr₀)
    rw [hsd_star, norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at hsd_lip
    have hϑ_nn : 0 ≤ ϑ ℓ := hseq.ϑMin_pos.le.trans (hseq.ϑ_mem ℓ).1
    have hϑMax_nn : 0 ≤ ϑMax := hϑ_nn.trans (hseq.ϑ_mem ℓ).2
    rw [mbfgsRegParam_def, hmax0, zero_add]
    calc ϑ ℓ * ‖∑ i, μ ℓ i • gradient (fun y ↦ F y i) (x ℓ)‖
        ≤ ϑMax * (δ * ‖steepestDescentDirAt F (x ℓ)‖) :=
          mul_le_mul (hseq.ϑ_mem ℓ).2 (hbound ℓ) (norm_nonneg _) hϑMax_nn
      _ ≤ ϑMax * (δ * (L_high * ‖x ℓ - xStar‖)) := by gcongr
      _ = ((fun k ↦ (δ * ϑMax * L_high) * ‖x k - xStar‖) ∘ fun s ↦ K₀ + s) t := by
          simp only [Function.comp_apply, ℓ, Nat.add_comm K₀ t]; ring

/-- When `μ k` equals a steepest-descent Lagrange multiplier
`-(∑ i, μ k i • ∇F_i(x^k)) = steepestDescentDirAt F (x k)`, the regularization parameters
`mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j` are summable for every `j`. -/
theorem summable_mbfgsRegParam_of_steepestDescentMultiplier {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hChoice1 : ∀ k,
      -(∑ i, μ k i • gradient (fun y ↦ F y i) (x k)) = steepestDescentDirAt F (x k)) :
    ∀ j, Summable fun k ↦ mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j := by
  refine summable_mbfgsRegParam_of_grad_bound hseq hF2 hx_lim hOpt hHess zero_lt_one fun k ↦ ?_
  have h1 : ∑ i, μ k i • gradient (fun y ↦ F y i) (x k) = -steepestDescentDirAt F (x k) := by
    rw [← hChoice1 k, neg_neg]
  rw [h1, norm_neg, one_mul]

/-- Norm bound comparing the KKT gradient combination to the steepest-descent direction when
both `{B k j}` and `{(B k j)⁻¹}` are uniformly bounded across `k` and `j`. -/
theorem exists_norm_kkt_grad_le_mul_steepestDescentDirAt {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ)
    (hChoice2 : ∀ k, IsQuasiNewtonKKTMultiplier F (B k) (x k) (μ k))
    (hB_bdd : ∀ j, Bornology.IsBounded (Set.range fun k ↦ B k j))
    (hBinv_bdd : ∀ j, Bornology.IsBounded (Set.range fun k ↦ (B k j)⁻¹)) :
    ∃ δ > 0, ∀ k,
      ‖∑ i, μ k i • gradient (fun y ↦ F y i) (x k)‖ ≤
        δ * ‖steepestDescentDirAt F (x k)‖ := by
  have hex_B : ∀ j : Fin m, ∃ M1j > 0, ∀ k, ‖B k j‖ ≤ M1j := fun j ↦ by
    obtain ⟨C, hC⟩ := (hB_bdd j).exists_norm_le
    refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun k ↦ ?_⟩
    exact (hC (B k j) ⟨k, rfl⟩).trans (le_max_left _ _)
  have hex_Binv : ∀ j : Fin m, ∃ M2j > 0, ∀ k, ‖(B k j)⁻¹‖ ≤ M2j := fun j ↦ by
    obtain ⟨C, hC⟩ := (hBinv_bdd j).exists_norm_le
    refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun k ↦ ?_⟩
    exact (hC (B k j)⁻¹ ⟨k, rfl⟩).trans (le_max_left _ _)
  choose M1j hM1j_pos hM1j_le using hex_B
  choose M2j hM2j_pos hM2j_le using hex_Binv
  let M1 : ℝ := Finset.univ.sup' Finset.univ_nonempty M1j
  let M2 : ℝ := Finset.univ.sup' Finset.univ_nonempty M2j
  have hM1_pos : 0 < M1 :=
    (hM1j_pos ⟨0, NeZero.pos m⟩).trans_le (Finset.le_sup' M1j (Finset.mem_univ _))
  have hM2_pos : 0 < M2 :=
    (hM2j_pos ⟨0, NeZero.pos m⟩).trans_le (Finset.le_sup' M2j (Finset.mem_univ _))
  have hB_upp : ∀ k j (z : EuclideanSpace ℝ (Fin n)),
      z.ofLp ⬝ᵥ (B k j *ᵥ z.ofLp) ≤ M1 * ‖z‖ ^ 2 := fun k j z ↦ by
    have hle := (abs_le.mp (abs_quad_le_opNorm_mul_norm_sq (B k j) z)).2
    have hnorm : ‖B k j‖ ≤ M1 := (hM1j_le j k).trans (Finset.le_sup' M1j (Finset.mem_univ j))
    exact hle.trans (mul_le_mul_of_nonneg_right hnorm (sq_nonneg _))
  have hB_low : ∀ k j (z : EuclideanSpace ℝ (Fin n)),
      (1 / M2) * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (B k j *ᵥ z.ofLp) := fun k j z ↦ by
    have hBpd : (B k j).PosDef := hseq.posDef_B k j
    have hdet : IsUnit (B k j).det := isUnit_iff_ne_zero.mpr hBpd.det_pos.ne'
    have hinv_norm : ‖(B k j)⁻¹‖ ≤ M2 :=
      (hM2j_le j k).trans (Finset.le_sup' M2j (Finset.mem_univ j))
    have hsymmR : ((B k j) ^ (1 / 2 : ℝ)).IsSymm := isSymm_rpow_of_posDef hBpd (1 / 2 : ℝ)
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((B k j) ^ (1 / 2 : ℝ) *ᵥ z.ofLp)
    have hw_sq : ‖w‖ ^ 2 = z.ofLp ⬝ᵥ (B k j *ᵥ z.ofLp) := by
      rw [norm_toLp_sq_eq_dotProduct]
      exact rpow_half_mulVec_dotProduct hBpd z.ofLp
    have hconj : (B k j) ^ (1 / 2 : ℝ) * (B k j)⁻¹ * (B k j) ^ (1 / 2 : ℝ) = 1 := by
      have hmid : (B k j)⁻¹ * (B k j) ^ (1 / 2 : ℝ) = (B k j) ^ (-(1 / 2 : ℝ)) :=
        (rpow_neg_half_eq_inv_mul_rpow_half hBpd).symm
      rw [Matrix.mul_assoc, hmid, rpow_half_mul_rpow_neg_half hBpd]
    have hnorm_w_inv : w.ofLp ⬝ᵥ ((B k j)⁻¹ *ᵥ w.ofLp) = ‖z‖ ^ 2 := by
      have hw_z : w.ofLp = (B k j) ^ (1 / 2 : ℝ) *ᵥ z.ofLp := rfl
      rw [hw_z]
      calc ((B k j) ^ (1 / 2 : ℝ) *ᵥ z.ofLp) ⬝ᵥ
            ((B k j)⁻¹ *ᵥ ((B k j) ^ (1 / 2 : ℝ) *ᵥ z.ofLp))
          = (z.ofLp ᵥ* ((B k j) ^ (1 / 2 : ℝ))ᵀ) ⬝ᵥ
              ((B k j)⁻¹ *ᵥ ((B k j) ^ (1 / 2 : ℝ) *ᵥ z.ofLp)) := by
            rw [← vecMul_transpose]
        _ = (z.ofLp ᵥ* ((B k j) ^ (1 / 2 : ℝ))) ⬝ᵥ
              ((B k j)⁻¹ *ᵥ ((B k j) ^ (1 / 2 : ℝ) *ᵥ z.ofLp)) := by
            rw [hsymmR.eq]
        _ = z.ofLp ⬝ᵥ ((B k j) ^ (1 / 2 : ℝ) *ᵥ ((B k j)⁻¹ *ᵥ ((B k j) ^ (1 / 2 : ℝ) *ᵥ z.ofLp))) :=
            (dotProduct_mulVec _ _ _).symm
        _ = z.ofLp ⬝ᵥ (((B k j) ^ (1 / 2 : ℝ) * (B k j)⁻¹ * (B k j) ^ (1 / 2 : ℝ)) *ᵥ z.ofLp) := by
            rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
        _ = z.ofLp ⬝ᵥ (1 *ᵥ z.ofLp) := by rw [hconj]
        _ = ‖z‖ ^ 2 := by rw [one_mulVec, dotProduct_ofLp_self]
    have hsub := (abs_le.mp (abs_quad_le_opNorm_mul_norm_sq (B k j)⁻¹ w)).2
    rw [hnorm_w_inv, hw_sq] at hsub
    have hle : ‖z‖ ^ 2 ≤ M2 * (z.ofLp ⬝ᵥ (B k j *ᵥ z.ofLp)) :=
      hsub.trans (mul_le_mul_of_nonneg_right hinv_norm (by
        rw [← hw_sq]; exact sq_nonneg _))
    rw [one_div_mul_eq_div, div_le_iff₀ hM2_pos]
    linarith
  refine ⟨2 * M1 * M2, by positivity, fun k ↦ ?_⟩
  let dk := quasiNewtonDir F (B k) (x k)
  let dSD := steepestDescentDirAt F (x k)
  obtain ⟨hμ_mem, hstat, -⟩ := isQuasiNewtonKKTMultiplier_iff.mp (hChoice2 k)
  obtain ⟨hμ_nn, hμ_sum⟩ := mem_stdSimplexSet_iff.mp hμ_mem
  have hval_le_zero : quasiNewtonSubObj F (B k) (x k) dk ≤ 0 := by
    have hmin := isMinOn_quasiNewtonSubObj (F := F) (x := x k) (hseq.posDef_B k) (Set.mem_univ 0)
    have hzero : quasiNewtonSubObj F (B k) (x k) 0 = 0 := by
      simp [quasiNewtonSubObj_apply]
    exact hmin.trans_eq hzero
  obtain ⟨lamSD, hlamSD_mem, hdirSD⟩ := (exists_stdSimplexSet_steepestDescentDirAt F (x k)).2.1
  obtain ⟨hlamSD_nn, hlamSD_sum⟩ := mem_stdSimplexSet_iff.mp hlamSD_mem
  have hsub_j : ∀ j, ⟪gradient (fun y ↦ F y j) (x k), dk⟫_ℝ +
      (1 / 2 : ℝ) * (dk.ofLp ⬝ᵥ (B k j *ᵥ dk.ofLp)) ≤ 0 := fun j ↦
    (Finset.le_sup' (f := fun i ↦ ⟪gradient (fun y ↦ F y i) (x k), dk⟫_ℝ +
      (1 / 2 : ℝ) * (dk.ofLp ⬝ᵥ (B k i *ᵥ dk.ofLp))) (Finset.mem_univ j)).trans
      (by simpa only [quasiNewtonSubObj_apply] using hval_le_zero)
  have hsum_lamSD : ∑ j, lamSD j * (⟪gradient (fun y ↦ F y j) (x k), dk⟫_ℝ +
      (1 / 2 : ℝ) * (dk.ofLp ⬝ᵥ (B k j *ᵥ dk.ofLp))) ≤ 0 :=
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hsub_j j) (hlamSD_nn j)).trans_eq
      (by simp)
  have hinner_dSD : ∑ j, lamSD j * ⟪gradient (fun y ↦ F y j) (x k), dk⟫_ℝ = -⟪dSD, dk⟫_ℝ := by
    calc ∑ j, lamSD j * ⟪gradient (fun y ↦ F y j) (x k), dk⟫_ℝ
        = ⟪∑ j, lamSD j • gradient (fun y ↦ F y j) (x k), dk⟫_ℝ := by
          rw [sum_inner]
          exact Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_left _ _ _).symm
      _ = ⟪-dSD, dk⟫_ℝ := by
          dsimp only [dSD]; rw [hdirSD, neg_neg]
      _ = -⟪dSD, dk⟫_ℝ := inner_neg_left _ _
  have hquad_lamSD : (1 / (2 * M2)) * ‖dk‖ ^ 2 ≤
      ∑ j, lamSD j * ((1 / 2 : ℝ) * (dk.ofLp ⬝ᵥ (B k j *ᵥ dk.ofLp))) := by
    calc (1 / (2 * M2)) * ‖dk‖ ^ 2
        = ∑ j, lamSD j * ((1 / 2 : ℝ) * ((1 / M2) * ‖dk‖ ^ 2)) := by
          rw [← Finset.sum_mul, hlamSD_sum, one_mul]; ring
      _ ≤ ∑ j, lamSD j * ((1 / 2 : ℝ) * (dk.ofLp ⬝ᵥ (B k j *ᵥ dk.ofLp))) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hlamSD_nn j)
          exact mul_le_mul_of_nonneg_left (hB_low k j dk) (by norm_num)
  have hdk_le_dSD : ‖dk‖ ≤ (2 * M2) * ‖dSD‖ := by
    by_cases hdk0 : dk = 0
    · simp only [hdk0, norm_zero]
      exact mul_nonneg (by positivity) (norm_nonneg dSD)
    · have hdk_pos : 0 < ‖dk‖ := norm_pos_iff.mpr hdk0
      have hcs : ⟪dSD, dk⟫_ℝ ≤ ‖dSD‖ * ‖dk‖ := real_inner_le_norm _ _
      simp only [mul_add, Finset.sum_add_distrib, hinner_dSD] at hsum_lamSD
      have h1 : (1 / (2 * M2)) * ‖dk‖ ^ 2 ≤ ‖dSD‖ * ‖dk‖ := by
        linarith [hsum_lamSD, hquad_lamSD, hcs]
      have h2 : (1 / (2 * M2)) * ‖dk‖ * ‖dk‖ ≤ ‖dSD‖ * ‖dk‖ := by
        simpa only [sq, mul_assoc] using h1
      have h3 : (1 / (2 * M2)) * ‖dk‖ ≤ ‖dSD‖ := le_of_mul_le_mul_right h2 hdk_pos
      calc ‖dk‖ = (2 * M2) * ((1 / (2 * M2)) * ‖dk‖) := by field_simp [hM2_pos.ne']
        _ ≤ (2 * M2) * ‖dSD‖ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hgrad_le_dk : ‖∑ i, μ k i • gradient (fun y ↦ F y i) (x k)‖ ≤ M1 * ‖dk‖ := by
    have hvec : ∑ i, μ k i • (gradient (fun y ↦ F y i) (x k)).ofLp =
        -(∑ i, μ k i • (B k i *ᵥ dk.ofLp)) := by
      have h1 : (∑ i, μ k i • B k i) *ᵥ dk.ofLp = ∑ i, μ k i • (B k i *ᵥ dk.ofLp) := by
        rw [sum_mulVec]
        exact Finset.sum_congr rfl fun i _ ↦ smul_mulVec _ _ _
      exact neg_eq_iff_eq_neg.mp (by rw [← h1]; exact hstat.symm)
    have hlp : ∑ i, μ k i • gradient (fun y ↦ F y i) (x k) =
        -(∑ i, μ k i • WithLp.toLp 2 (B k i *ᵥ dk.ofLp)) := by
      apply WithLp.ofLp_injective 2
      simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_neg, WithLp.ofLp_toLp] using hvec
    rw [hlp, norm_neg]
    calc ‖∑ i, μ k i • WithLp.toLp 2 (B k i *ᵥ dk.ofLp)‖
        ≤ ∑ i, ‖μ k i • WithLp.toLp 2 (B k i *ᵥ dk.ofLp)‖ := norm_sum_le _ _
      _ = ∑ i, μ k i * ‖WithLp.toLp 2 (B k i *ᵥ dk.ofLp)‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hμ_nn i)]
      _ ≤ ∑ i, μ k i * (M1 * ‖dk‖) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hμ_nn i)
          exact (norm_mulVec_le (B k i) dk).trans (mul_le_mul_of_nonneg_right
            ((hM1j_le i k).trans (Finset.le_sup' M1j (Finset.mem_univ i))) (norm_nonneg dk))
      _ = M1 * ‖dk‖ := by rw [← Finset.sum_mul, hμ_sum, one_mul]
  calc ‖∑ i, μ k i • gradient (fun y ↦ F y i) (x k)‖
      ≤ M1 * ‖dk‖ := hgrad_le_dk
    _ ≤ M1 * ((2 * M2) * ‖dSD‖) := mul_le_mul_of_nonneg_left hdk_le_dSD hM1_pos.le
    _ = (2 * M1 * M2) * ‖dSD‖ := by ring

/-- When `μ k` is a quasi-Newton KKT multiplier for `(B k, x k)`
and both `{B k j}` and `{(B k j)⁻¹}` are bounded for all `j`, the regularization parameters
`mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j` are summable for every `j`. -/
theorem summable_mbfgsRegParam_of_kktMultiplier {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hChoice2 : ∀ k, IsQuasiNewtonKKTMultiplier F (B k) (x k) (μ k))
    (hB_bdd : ∀ j, Bornology.IsBounded (Set.range fun k ↦ B k j))
    (hBinv_bdd : ∀ j, Bornology.IsBounded (Set.range fun k ↦ (B k j)⁻¹)) :
    ∀ j, Summable fun k ↦ mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j := by
  obtain ⟨δ, hδ_pos, hbound⟩ :=
    exists_norm_kkt_grad_le_mul_steepestDescentDirAt hseq hChoice2 hB_bdd hBinv_bdd
  exact summable_mbfgsRegParam_of_grad_bound hseq hF2 hx_lim hOpt hHess hδ_pos hbound

end RegularizationChoices
end Papers.arxiv_2307_08429
