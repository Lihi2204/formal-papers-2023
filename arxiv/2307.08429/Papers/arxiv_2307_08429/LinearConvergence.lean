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

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2307_08429.Preliminaries

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2307_08429.BFGSPotential

/-!
# Local Strong Convexity and R-Linear Convergence of Modified BFGS

This module formalizes under standard Lean axioms the local strong-convexity and smoothness
neighborhood bounds, steepest-descent error bound, and R-linear convergence and Hölder-power
summability of iterates from Section 4 of L. F. Prudente and D. R. Souza, *Global convergence of a
BFGS-type algorithm for nonconvex multiobjective optimization problems* (`arXiv:2307.08429v2`).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2307_08429`:

- **Local strong convexity, Lipschitz gradients, and steepest-descent error bound**:
  `exists_ball_hessian_bounds`, `forall_obj_lt_of_tendsto_isMBFGSSequence`,
  `ne_limit_of_isLocallyWeaklyEfficient`, `norm_sub_le_div_steepestDescentDirAt_of_quad_lower`,
  `eventually_norm_sub_le_div_steepestDescentDirAt`.
- **R-linear convergence and Hölder-power summability**:
  `exists_rLinear_convergence_of_isMBFGSSequence`, `summable_norm_sub_rpow_of_isMBFGSSequence`,
  `summable_norm_sub_rpow_of_mem_Ioc`.

## Source correspondence

Anchored to `BFGS-Global.tex` (`arXiv:2307.08429v2`):

- `\label{sec:superlinear}`, `\eqref{sconvex}`:
  `exists_ball_hessian_bounds`, `forall_obj_lt_of_tendsto_isMBFGSSequence`,
  `ne_limit_of_isLocallyWeaklyEfficient`, `norm_sub_le_div_steepestDescentDirAt_of_quad_lower`,
  `eventually_norm_sub_le_div_steepestDescentDirAt`.
- `\label{prop:linear}`, `\eqref{argentina}`:
  `exists_rLinear_convergence_of_isMBFGSSequence`,
  `summable_norm_sub_rpow_of_isMBFGSSequence`,
  `summable_norm_sub_rpow_of_mem_Ioc`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_08429

open Multiobjective Filter Matrix Topology
open scoped ContDiff InnerProductSpace Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

/-! ### Local strong convexity, Lipschitz gradients, and steepest-descent error bound -/

section LocalStrongConvexity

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

private lemma continuous_fderiv_two {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 2 φ) :
    Continuous (fderiv ℝ (fderiv ℝ φ)) :=
  (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero

private lemma l2_opNorm_le_card_mul_of_abs_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hA : ∀ i j, |A i j| ≤ ε) :
    ‖A‖ ≤ (n : ℝ) * ε := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg n) hε) fun z ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A z‖ ^ 2 ≤ ((n : ℝ) * ε * ‖z‖) ^ 2 := by
    rw [← dotProduct_ofLp_self]
    have hmul : (Matrix.toEuclideanCLM (𝕜 := ℝ) A z).ofLp ⬝ᵥ
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A z).ofLp =
        ∑ i : Fin n, (∑ j : Fin n, A i j * z.ofLp j) ^ 2 := by
      simp only [dotProduct, Matrix.ofLp_toEuclideanCLM, mulVec, sq]
    rw [hmul]
    have hrow : ∀ i : Fin n, (∑ j : Fin n, A i j * z.ofLp j) ^ 2 ≤
        (n : ℝ) * ε ^ 2 * ‖z‖ ^ 2 := fun i ↦ by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun j ↦ A i j) (fun j ↦ z.ofLp j)
      have hA_sq : ∑ j : Fin n, (A i j) ^ 2 ≤ (n : ℝ) * ε ^ 2 := by
        calc ∑ j : Fin n, (A i j) ^ 2
            ≤ ∑ _j : Fin n, ε ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [← sq_abs (A i j)]
              exact sq_le_sq' (by linarith [abs_nonneg (A i j), hA i j]) (hA i j)
          _ = (n : ℝ) * ε ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      have hz_sq : ∑ j : Fin n, (z.ofLp j) ^ 2 = ‖z‖ ^ 2 := by
        rw [← dotProduct_ofLp_self]
        simp [dotProduct, sq]
      rw [hz_sq] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hA_sq (sq_nonneg ‖z‖))
    calc ∑ i : Fin n, (∑ j : Fin n, A i j * z.ofLp j) ^ 2
        ≤ ∑ _i : Fin n, (n : ℝ) * ε ^ 2 * ‖z‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = ((n : ℝ) * ε * ‖z‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A z),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hε) (norm_nonneg z)]

private lemma continuous_hessianMatrix_entry {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (j k : Fin n) :
    Continuous (fun y ↦ Optimization.hessianMatrix φ y j k) := by
  have h1 : Continuous (fun y ↦
      fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single j (1 : ℝ))) :=
    (continuous_fderiv_two hφ).clm_apply continuous_const
  exact h1.clm_apply continuous_const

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

private lemma inner_gradient_seg_hasDerivAt {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (y₁ y₂ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ φ (y₁ + s • (y₂ - y₁)))
      ⟪gradient φ (y₁ + t • (y₂ - y₁)), y₂ - y₁⟫_ℝ t := by
  have hline : HasDerivAt (fun s : ℝ ↦ y₁ + s • (y₂ - y₁)) (y₂ - y₁) t :=
    hasDerivAt_seg_euc y₁ y₂ t
  have hdiff : DifferentiableAt ℝ φ (y₁ + t • (y₂ - y₁)) :=
    (hφ.differentiable (by norm_num)) _
  have hfderiv : HasFDerivAt φ (innerSL ℝ (gradient φ (y₁ + t • (y₂ - y₁))))
      (y₁ + t • (y₂ - y₁)) := by
    convert hdiff.hasGradientAt.hasFDerivAt using 1
    ext v; simp [toDual_gradient]
  simpa only [Function.comp_def, innerSL_apply_apply] using hfderiv.comp_hasDerivAt t hline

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

private lemma continuous_gradient_of_contDiff {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) : Continuous (gradient φ) := by
  have heq : gradient φ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ φ := by
    ext y; simp [← toDual_gradient]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    (hφ.continuous_fderiv one_ne_zero)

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

private lemma l2_opNorm_le_of_symm_quad_bounds {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hsymm : A.IsSymm) {L_high : ℝ} (hL_high : 0 ≤ L_high)
    (hquad : ∀ u : EuclideanSpace ℝ (Fin n),
      0 ≤ u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) ∧ u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) ≤ L_high * ‖u‖ ^ 2) :
    ‖A‖ ≤ L_high := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hL_high fun z ↦ ?_
  let w : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanCLM (𝕜 := ℝ) A z
  have hw_norm_sq : ‖w‖ ^ 2 = w.ofLp ⬝ᵥ (A *ᵥ z.ofLp) := by
    rw [← dotProduct_ofLp_self]
    rfl
  have hAw : z.ofLp ⬝ᵥ (A *ᵥ w.ofLp) = ‖w‖ ^ 2 := by
    rw [hsymm.dotProduct_mulVec_comm, hw_norm_sq]
  by_cases hw : w = 0
  · rw [show Matrix.toEuclideanCLM (𝕜 := ℝ) A z = 0 from hw, norm_zero]
    exact mul_nonneg hL_high (norm_nonneg z)
  · have hcs : ∀ α : ℝ, 0 ≤ (z + α • w).ofLp ⬝ᵥ (A *ᵥ (z + α • w).ofLp) := fun α ↦
      (hquad (z + α • w)).1
    have hpoly : ∀ α : ℝ,
        0 ≤ z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) + 2 * α * ‖w‖ ^ 2 +
          α ^ 2 * (w.ofLp ⬝ᵥ (A *ᵥ w.ofLp)) := fun α ↦ by
      have hexp := hcs α
      have hz_w : (z + α • w).ofLp = z.ofLp + α • w.ofLp := rfl
      rw [hz_w, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul] at hexp
      have hwAz : w.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = ‖w‖ ^ 2 := hw_norm_sq.symm
      rw [hAw, hwAz] at hexp
      linarith
    have hAz := (hquad z).2
    have hAw2 := (hquad w).2
    have hw2_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    by_cases hAw_zero : w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) = 0
    · have hlin := hpoly (-(z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) + 1) / (2 * ‖w‖ ^ 2))
      rw [hAw_zero, mul_zero, add_zero] at hlin
      have hval : 2 * (-(z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) + 1) / (2 * ‖w‖ ^ 2)) * ‖w‖ ^ 2 =
          -(z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) + 1) := by
        field_simp [hw2_pos.ne']
      rw [hval] at hlin
      linarith
    · have hAw_pos : 0 < w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) :=
        lt_of_le_of_ne (hquad w).1 (Ne.symm hAw_zero)
      let α₀ : ℝ := -(‖w‖ ^ 2) / (w.ofLp ⬝ᵥ (A *ᵥ w.ofLp))
      have hquad_min := hpoly α₀
      have hsimp : 2 * α₀ * ‖w‖ ^ 2 + α₀ ^ 2 * (w.ofLp ⬝ᵥ (A *ᵥ w.ofLp)) =
          -(‖w‖ ^ 4) / (w.ofLp ⬝ᵥ (A *ᵥ w.ofLp)) := by
        dsimp only [α₀]
        field_simp [hAw_pos.ne']
        ring
      have hquad_min' :
          0 ≤ z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) - (‖w‖ ^ 4) / (w.ofLp ⬝ᵥ (A *ᵥ w.ofLp)) := by
        rw [neg_div] at hsimp
        linarith [hquad_min, hsimp]
      have h4 : (‖w‖ ^ 2) ^ 2 ≤ (z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)) * (w.ofLp ⬝ᵥ (A *ᵥ w.ofLp)) := by
        have h1 : ‖w‖ ^ 4 / (w.ofLp ⬝ᵥ (A *ᵥ w.ofLp)) ≤ z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) := by linarith
        rw [div_le_iff₀ hAw_pos] at h1
        linarith [show ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 by ring]
      have h4_le : (‖w‖ ^ 2) ^ 2 ≤ (L_high * ‖z‖ ^ 2) * (L_high * ‖w‖ ^ 2) :=
        h4.trans (mul_le_mul hAz hAw2 (hquad w).1 (mul_nonneg hL_high (sq_nonneg _)))
      have hw_sq_le : ‖w‖ ^ 2 ≤ (L_high * ‖z‖) ^ 2 := by
        have : (L_high * ‖z‖ ^ 2) * (L_high * ‖w‖ ^ 2) = (L_high * ‖z‖) ^ 2 * ‖w‖ ^ 2 := by ring
        rw [this, sq] at h4_le
        exact le_of_mul_le_mul_right h4_le hw2_pos
      exact show ‖w‖ ≤ L_high * ‖z‖ by nlinarith [norm_nonneg w, mul_nonneg hL_high (norm_nonneg z)]

/-- Local uniform positive-definite Hessian bounds on a ball around `xStar`, together with the
implied local strong convexity, gradient monotonicity, and gradient Lipschitz bounds for every
objective component `F · j`. -/
theorem exists_ball_hessian_bounds {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hF2 : ContDiff ℝ 2 F)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef) :
    ∃ r₀ > 0, ∃ L_low > 0, ∃ L_high > 0, L_low ≤ L_high ∧
      (∀ j, ∀ y ∈ Metric.ball xStar r₀, ∀ z : EuclideanSpace ℝ (Fin n),
        L_low * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun w ↦ F w j) y *ᵥ z.ofLp) ∧
          z.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun w ↦ F w j) y *ᵥ z.ofLp) ≤
            L_high * ‖z‖ ^ 2) ∧
      (∀ j, ∀ y₁ ∈ Metric.ball xStar r₀, ∀ y₂ ∈ Metric.ball xStar r₀,
        F y₁ j + ⟪gradient (fun w ↦ F w j) y₁, y₂ - y₁⟫_ℝ +
          (L_low / 2) * ‖y₂ - y₁‖ ^ 2 ≤ F y₂ j) ∧
      (∀ j, ∀ y₁ ∈ Metric.ball xStar r₀, ∀ y₂ ∈ Metric.ball xStar r₀,
        L_low * ‖y₁ - y₂‖ ^ 2 ≤
          ⟪gradient (fun w ↦ F w j) y₁ - gradient (fun w ↦ F w j) y₂, y₁ - y₂⟫_ℝ) ∧
      (∀ j, ∀ y₁ ∈ Metric.ball xStar r₀, ∀ y₂ ∈ Metric.ball xStar r₀,
        ‖gradient (fun w ↦ F w j) y₁ - gradient (fun w ↦ F w j) y₂‖ ≤
          L_high * ‖y₁ - y₂‖) := by
  have hex_j : ∀ j : Fin m, ∃ a_j b_j : ℝ, 0 < a_j ∧ a_j ≤ b_j ∧
      ∀ z : EuclideanSpace ℝ (Fin n),
        a_j * ‖z‖ ^ 2 ≤
          z.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun w ↦ F w j) xStar *ᵥ z.ofLp) ∧
          z.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun w ↦ F w j) xStar *ᵥ z.ofLp) ≤
            b_j * ‖z‖ ^ 2 := fun j ↦
    exists_pos_quad_bounds_of_posDef (hHess j)
  choose a_j b_j ha_pos hab hquad_star using hex_j
  set a₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty a_j
  set b₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty b_j
  have ha₀_pos : 0 < a₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ ha_pos j
  have ha₀_le_b₀ : a₀ ≤ b₀ := by
    obtain ⟨j₀⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (Fin m)).Nonempty)
    exact (Finset.inf'_le a_j (Finset.mem_univ j₀)).trans
      ((hab j₀).trans (Finset.le_sup' b_j (Finset.mem_univ j₀)))
  have hb₀_pos : 0 < b₀ := ha₀_pos.trans_le ha₀_le_b₀
  set L_low : ℝ := a₀ / 2
  set L_high : ℝ := b₀ + a₀ / 2
  have hL_low_pos : 0 < L_low := half_pos ha₀_pos
  have hL_high_pos : 0 < L_high := by dsimp [L_high]; linarith
  have hL_le : L_low ≤ L_high := by dsimp [L_low, L_high]; linarith
  have hnear : ∀ᶠ y in 𝓝 xStar, ∀ j : Fin m,
      ‖Optimization.hessianMatrix (fun w ↦ F w j) y -
        Optimization.hessianMatrix (fun w ↦ F w j) xStar‖ < a₀ / 2 := by
    let δ : ℝ := a₀ / (4 * ((n : ℝ) + 1))
    have hδ_pos : 0 < δ := by positivity
    have hev_entry : ∀ᶠ y in 𝓝 xStar, ∀ (j : Fin m) (k ℓ : Fin n),
        |Optimization.hessianMatrix (fun w ↦ F w j) y k ℓ -
          Optimization.hessianMatrix (fun w ↦ F w j) xStar k ℓ| < δ := by
      rw [Filter.eventually_all]
      intro j
      rw [Filter.eventually_all]
      intro k
      rw [Filter.eventually_all]
      intro ℓ
      have hcont := continuous_hessianMatrix_entry (contDiff_coord hF2 j) k ℓ
      simpa only [Real.dist_eq] using hcont.continuousAt.eventually
        (Metric.ball_mem_nhds (Optimization.hessianMatrix (fun w ↦ F w j) xStar k ℓ) hδ_pos)
    refine hev_entry.mono fun y hy j ↦ ?_
    have hnorm_le : ‖Optimization.hessianMatrix (fun w ↦ F w j) y -
        Optimization.hessianMatrix (fun w ↦ F w j) xStar‖ ≤ (n : ℝ) * δ :=
      l2_opNorm_le_card_mul_of_abs_le _ hδ_pos.le fun k ℓ ↦ by
        simpa only [Matrix.sub_apply] using (hy j k ℓ).le
    have hmul_lt : (n : ℝ) * δ < a₀ / 2 := by
      dsimp only [δ]
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc (n : ℝ) * (a₀ / (4 * ((n : ℝ) + 1)))
          = (a₀ / 4) * ((n : ℝ) / ((n : ℝ) + 1)) := by field_simp [hn1.ne']
        _ ≤ (a₀ / 4) * 1 := by
            gcongr
            rw [div_le_one hn1]
            linarith
        _ < a₀ / 2 := by linarith
    exact hnorm_le.trans_lt hmul_lt
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hnear
  have hhess : ∀ j, ∀ y ∈ Metric.ball xStar r₀, ∀ z : EuclideanSpace ℝ (Fin n),
      L_low * ‖z‖ ^ 2 ≤
        z.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun w ↦ F w j) y *ᵥ z.ofLp) ∧
        z.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun w ↦ F w j) y *ᵥ z.ofLp) ≤
          L_high * ‖z‖ ^ 2 := by
    intro j y hy z
    have hdist : ‖Optimization.hessianMatrix (fun w ↦ F w j) y -
        Optimization.hessianMatrix (fun w ↦ F w j) xStar‖ < a₀ / 2 := hr₀ hy j
    have hdiff_quad : |z.ofLp ⬝ᵥ ((Optimization.hessianMatrix (fun w ↦ F w j) y -
        Optimization.hessianMatrix (fun w ↦ F w j) xStar) *ᵥ z.ofLp)| ≤
        (a₀ / 2) * ‖z‖ ^ 2 := by
      calc |z.ofLp ⬝ᵥ ((Optimization.hessianMatrix (fun w ↦ F w j) y -
              Optimization.hessianMatrix (fun w ↦ F w j) xStar) *ᵥ z.ofLp)|
          ≤ ‖Optimization.hessianMatrix (fun w ↦ F w j) y -
              Optimization.hessianMatrix (fun w ↦ F w j) xStar‖ * ‖z‖ ^ 2 :=
            abs_quad_le_opNorm_mul_norm_sq _ z
        _ ≤ (a₀ / 2) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hdist.le (sq_nonneg _)
    have hexp : z.ofLp ⬝ᵥ ((Optimization.hessianMatrix (fun w ↦ F w j) y -
        Optimization.hessianMatrix (fun w ↦ F w j) xStar) *ᵥ z.ofLp) =
        z.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun w ↦ F w j) y *ᵥ z.ofLp) -
        z.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun w ↦ F w j) xStar *ᵥ z.ofLp) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
    rw [hexp, abs_le] at hdiff_quad
    have ha_j : a₀ ≤ a_j j := Finset.inf'_le a_j (Finset.mem_univ j)
    have hb_j : b_j j ≤ b₀ := Finset.le_sup' b_j (Finset.mem_univ j)
    have hstar := hquad_star j z
    have hlow_star : a₀ * ‖z‖ ^ 2 ≤
        z.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun w ↦ F w j) xStar *ᵥ z.ofLp) :=
      (mul_le_mul_of_nonneg_right ha_j (sq_nonneg _)).trans hstar.1
    have hupp_star :
        z.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun w ↦ F w j) xStar *ᵥ z.ofLp) ≤ b₀ * ‖z‖ ^ 2 :=
      hstar.2.trans (mul_le_mul_of_nonneg_right hb_j (sq_nonneg _))
    dsimp [L_low, L_high]
    exact ⟨by linarith, by linarith⟩
  have hsc : ∀ j, ∀ y₁ ∈ Metric.ball xStar r₀, ∀ y₂ ∈ Metric.ball xStar r₀,
      F y₁ j + ⟪gradient (fun w ↦ F w j) y₁, y₂ - y₁⟫_ℝ +
        (L_low / 2) * ‖y₂ - y₁‖ ^ 2 ≤ F y₂ j := by
    intro j y₁ hy₁ y₂ hy₂
    have hFj : ContDiff ℝ 2 (fun w ↦ F w j) := contDiff_coord hF2 j
    let g : ℝ → ℝ := fun t ↦ F (y₁ + t • (y₂ - y₁)) j
    let g' : ℝ → ℝ := fun t ↦ ⟪gradient (fun w ↦ F w j) (y₁ + t • (y₂ - y₁)), y₂ - y₁⟫_ℝ
    have hg_deriv : ∀ t, HasDerivAt g (g' t) t := fun t ↦
      inner_gradient_seg_hasDerivAt hFj y₁ y₂ t
    have hgrad_cont : Continuous (gradient (fun w ↦ F w j)) :=
      continuous_gradient_of_contDiff (hFj.of_le (by norm_num))
    have hg'_cont : Continuous g' := by
      dsimp only [g']
      exact (hgrad_cont.comp (by fun_prop)).inner continuous_const
    have hg_ftc : F y₂ j - F y₁ j = ∫ t in (0 : ℝ)..1, g' t := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hg_deriv t) (hg'_cont.intervalIntegrable 0 1)
      simpa [g] using h.symm
    have hg'_deriv : ∀ t, HasDerivAt g'
        ((y₂ - y₁).ofLp ⬝ᵥ
          (Optimization.hessianMatrix (fun w ↦ F w j) (y₁ + t • (y₂ - y₁)) *ᵥ (y₂ - y₁).ofLp))
        t := fun t ↦ by
      have h1 : HasDerivAt (fun s ↦ gradient (fun w ↦ F w j) (y₁ + s • (y₂ - y₁)))
          (fderiv ℝ (gradient (fun w ↦ F w j)) (y₁ + t • (y₂ - y₁)) (y₂ - y₁)) t :=
        gradient_seg_hasDerivAt hFj y₁ y₂ t
      have h2 := h1.inner ℝ (hasDerivAt_const t (y₂ - y₁))
      simp only [inner_zero_right, zero_add] at h2
      rwa [inner_fderiv_gradient_eq_quad hFj] at h2
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, y₁ + t • (y₂ - y₁) ∈ Metric.ball xStar r₀ := fun t ht ↦
      (convex_ball xStar r₀).add_smul_sub_mem hy₁ hy₂ ht
    have hg'_low : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        g' 0 + L_low * t * ‖y₂ - y₁‖ ^ 2 ≤ g' t := fun t ht ↦ by
      let ψ : ℝ → ℝ := fun s ↦ g' s - L_low * s * ‖y₂ - y₁‖ ^ 2
      have hψ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt ψ
          ((y₂ - y₁).ofLp ⬝ᵥ
            (Optimization.hessianMatrix (fun w ↦ F w j) (y₁ + s • (y₂ - y₁)) *ᵥ (y₂ - y₁).ofLp) -
            L_low * ‖y₂ - y₁‖ ^ 2) s := fun s _ ↦ by
        have hlin : HasDerivAt (fun r : ℝ ↦ L_low * r * ‖y₂ - y₁‖ ^ 2)
            (L_low * ‖y₂ - y₁‖ ^ 2) s := by
          simpa using ((hasDerivAt_id s).const_mul L_low).mul_const (‖y₂ - y₁‖ ^ 2)
        exact (hg'_deriv s).sub hlin
      have hψ_mono : ψ 0 ≤ ψ t := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
        · exact (hg'_cont.sub (by fun_prop)).continuousOn
        · intro s hs
          exact (hψ_deriv s (interior_subset hs)).hasDerivWithinAt
        · intro s hs
          have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
            have := interior_subset hs
            exact ⟨this.1, this.2.trans ht.2⟩
          have hlow := (hhess j _ (hseg s hs_mem) (y₂ - y₁)).1
          linarith
        · exact ⟨le_rfl, ht.1⟩
        · exact ⟨ht.1, le_rfl⟩
        · exact ht.1
      dsimp only [ψ] at hψ_mono
      simp only [mul_zero, zero_mul, sub_zero] at hψ_mono
      linarith
    have hint_lin : IntervalIntegrable
        (fun t : ℝ ↦ g' 0 + L_low * t * ‖y₂ - y₁‖ ^ 2) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hint_g' : IntervalIntegrable g' MeasureTheory.volume 0 1 := hg'_cont.intervalIntegrable 0 1
    have hint_le : ∫ t in (0 : ℝ)..1, (g' 0 + L_low * t * ‖y₂ - y₁‖ ^ 2) ≤
        ∫ t in (0 : ℝ)..1, g' t :=
      intervalIntegral.integral_mono_on zero_le_one hint_lin hint_g' hg'_low
    have hcalc : ∫ t in (0 : ℝ)..1, (g' 0 + L_low * t * ‖y₂ - y₁‖ ^ 2) =
        g' 0 + (L_low / 2) * ‖y₂ - y₁‖ ^ 2 := by
      have hint_term : IntervalIntegrable (fun t : ℝ ↦ L_low * ‖y₂ - y₁‖ ^ 2 * t)
          MeasureTheory.volume 0 1 :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 1
      have hcongr : ∫ t in (0 : ℝ)..1, (g' 0 + L_low * t * ‖y₂ - y₁‖ ^ 2) =
          ∫ t in (0 : ℝ)..1, (g' 0 + L_low * ‖y₂ - y₁‖ ^ 2 * t) :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hint_term,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
      norm_num; ring
    have hg'0 : g' 0 = ⟪gradient (fun w ↦ F w j) y₁, y₂ - y₁⟫_ℝ := by simp [g']
    linarith
  have hmono : ∀ j, ∀ y₁ ∈ Metric.ball xStar r₀, ∀ y₂ ∈ Metric.ball xStar r₀,
      L_low * ‖y₁ - y₂‖ ^ 2 ≤
        ⟪gradient (fun w ↦ F w j) y₁ - gradient (fun w ↦ F w j) y₂, y₁ - y₂⟫_ℝ := by
    intro j y₁ hy₁ y₂ hy₂
    have h1 := hsc j y₁ hy₁ y₂ hy₂
    have h2 := hsc j y₂ hy₂ y₁ hy₁
    rw [show y₁ - y₂ = -(y₂ - y₁) by abel, inner_neg_right, norm_neg] at h2
    rw [show y₁ - y₂ = -(y₂ - y₁) by abel, inner_neg_right, inner_sub_left, norm_neg]
    linarith
  have hlip : ∀ j, ∀ y₁ ∈ Metric.ball xStar r₀, ∀ y₂ ∈ Metric.ball xStar r₀,
      ‖gradient (fun w ↦ F w j) y₁ - gradient (fun w ↦ F w j) y₂‖ ≤
        L_high * ‖y₁ - y₂‖ := by
    intro j y₁ hy₁ y₂ hy₂
    have hFj : ContDiff ℝ 2 (fun w ↦ F w j) := contDiff_coord hF2 j
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y₂ + t • (y₁ - y₂)
    have hderiv_γ : ∀ t, HasDerivAt (fun s ↦ gradient (fun w ↦ F w j) (γ s))
        (fderiv ℝ (gradient (fun w ↦ F w j)) (γ t) (y₁ - y₂)) t := fun t ↦
      gradient_seg_hasDerivAt hFj y₂ y₁ t
    have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ (gradient (fun w ↦ F w j)) (γ t) (y₁ - y₂)‖ ≤ L_high * ‖y₁ - y₂‖ := by
      intro t ht
      have hγ_mem : γ t ∈ Metric.ball xStar r₀ :=
        (convex_ball xStar r₀).add_smul_sub_mem hy₂ hy₁ ht
      have hsymm : (Optimization.hessianMatrix (fun w ↦ F w j) (γ t)).IsSymm :=
        Optimization.hessianMatrix_isSymm hFj.contDiffAt
      have hnorm_H : ‖Optimization.hessianMatrix (fun w ↦ F w j) (γ t)‖ ≤ L_high :=
        l2_opNorm_le_of_symm_quad_bounds hsymm hL_high_pos.le fun u ↦
          ⟨(mul_nonneg hL_low_pos.le (sq_nonneg _)).trans (hhess j (γ t) hγ_mem u).1,
            (hhess j (γ t) hγ_mem u).2⟩
      have hself : fderiv ℝ (gradient (fun w ↦ F w j)) (γ t) (y₁ - y₂) =
          WithLp.toLp 2 (Optimization.hessianMatrix (fun w ↦ F w j) (γ t) *ᵥ (y₁ - y₂).ofLp) := by
        let err := fderiv ℝ (gradient (fun w ↦ F w j)) (γ t) (y₁ - y₂) -
          WithLp.toLp 2 (Optimization.hessianMatrix (fun w ↦ F w j) (γ t) *ᵥ (y₁ - y₂).ofLp)
        have herr_zero : ⟪err, err⟫_ℝ = 0 := by
          have hpair : ∀ u : EuclideanSpace ℝ (Fin n),
              ⟪fderiv ℝ (gradient (fun w ↦ F w j)) (γ t) (y₁ - y₂), u⟫_ℝ =
                ⟪WithLp.toLp 2
                  (Optimization.hessianMatrix (fun w ↦ F w j) (γ t) *ᵥ (y₁ - y₂).ofLp),
                  u⟫_ℝ := fun u ↦ by
            rw [inner_fderiv_gradient_eq_quad hFj, inner_eq_ofLp_dotProduct, WithLp.ofLp_toLp,
              hsymm.dotProduct_mulVec_comm, dotProduct_comm]
          rw [inner_sub_left, hpair err, sub_self]
        rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at herr_zero
        exact sub_eq_zero.mp herr_zero
      rw [hself]
      exact (norm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right hnorm_H (norm_nonneg _))
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ gradient (fun w ↦ F w j) (γ t))
      (f' := fun t ↦ fderiv ℝ (gradient (fun w ↦ F w j)) (γ t) (y₁ - y₂))
      (fun t _ ↦ (hderiv_γ t).hasDerivWithinAt)
      hbound
      (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    have hmvt' : ‖gradient (fun w ↦ F w j) y₂ - gradient (fun w ↦ F w j) y₁‖ ≤
        L_high * ‖y₁ - y₂‖ := by
      simpa only [γ, one_smul, add_sub_cancel, zero_smul, add_zero, zero_sub, norm_neg, norm_one,
        mul_one] using hmvt
    rwa [norm_sub_rev] at hmvt'
  exact ⟨r₀, hr₀_pos, L_low, hL_low_pos, L_high, hL_high_pos, hL_le, hhess, hsc, hmono, hlip⟩

/-- Along any convergent modified BFGS sequence, every coordinate objective value strictly dominates
its limit: `F xStar j < F (x k) j` for all `k` and `j`. -/
theorem forall_obj_lt_of_tendsto_isMBFGSSequence {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF1 : ContDiff ℝ 1 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar)) (k : ℕ) (j : Fin m) :
    F xStar j < F (x k) j := by
  have hcont : Continuous (fun y ↦ F y j) := (contDiff_coord hF1 j).continuous
  have hlim : Tendsto (fun ℓ ↦ F (x ℓ) j) atTop (𝓝 (F xStar j)) :=
    (hcont.tendsto xStar).comp hx_lim
  have hle : F xStar j ≤ F (x (k + 1)) j :=
    le_of_tendsto hlim ((eventually_ge_atTop (k + 1)).mono fun ℓ hℓ ↦
      (hseq.obj_strictAnti j).antitone hℓ)
  exact hle.trans_lt (hseq.obj_strictAnti j (Nat.lt_succ_self k))

/-- If a modified BFGS sequence converges to a locally weakly Pareto efficient point `xStar`, then
no iterate equals `xStar`. -/
theorem ne_limit_of_isLocallyWeaklyEfficient {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF1 : ContDiff ℝ 1 F)
    (hOpt : IsLocallyWeaklyEfficient Set.univ F xStar) (k : ℕ) :
    x k ≠ xStar := by
  have hdiff : ∀ j, DifferentiableAt ℝ (fun y ↦ F y j) xStar := fun j ↦
    ((contDiff_coord hF1 j).differentiable one_ne_zero) xStar
  have hcrit : IsParetoCritical F xStar := hOpt.isParetoCritical hdiff
  intro hEq
  exact hseq.not_isParetoCritical k (hEq ▸ hcrit)

/-- Explicit quadratic-growth steepest-descent error bound on a neighborhood `U`:
if every coordinate `F · j` satisfies the tangent quadratic lower bound with `L_low > 0` on `U`,
`xStar ∈ U`, `y ∈ U`, and `F xStar j ≤ F y j` for all `j`, then
`‖y - xStar‖ ≤ (2 / L_low) * ‖steepestDescentDirAt F y‖`. -/
theorem norm_sub_le_div_steepestDescentDirAt_of_quad_lower {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {xStar : EuclideanSpace ℝ (Fin n)} {L_low : ℝ}
    (hL_low : 0 < L_low) (hxStar : xStar ∈ U)
    (hsc : ∀ j, ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      F y₁ j + ⟪gradient (fun w ↦ F w j) y₁, y₂ - y₁⟫_ℝ +
        (L_low / 2) * ‖y₂ - y₁‖ ^ 2 ≤ F y₂ j)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ U) (hle : ∀ j, F xStar j ≤ F y j) :
    ‖y - xStar‖ ≤ (2 / L_low) * ‖steepestDescentDirAt F y‖ := by
  by_cases hyx : y = xStar
  · simp only [hyx, sub_self, norm_zero]
    positivity
  · obtain ⟨lamY, hlamY_mem, hdirY⟩ := (exists_stdSimplexSet_steepestDescentDirAt F y).2.1
    obtain ⟨hlamY_nn, hlamY_sum⟩ := mem_stdSimplexSet_iff.mp hlamY_mem
    have h_quad : ∑ j, lamY j * (F y j + ⟪gradient (fun w ↦ F w j) y, xStar - y⟫_ℝ +
        (L_low / 2) * ‖xStar - y‖ ^ 2) ≤ ∑ j, lamY j * F xStar j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hsc j y hy xStar hxStar) (hlamY_nn j)
    have h_val_le : ∑ j, lamY j * F xStar j ≤ ∑ j, lamY j * F y j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle j) (hlamY_nn j)
    have hinner_dSD : ∑ j, lamY j * ⟪gradient (fun w ↦ F w j) y, xStar - y⟫_ℝ =
        ⟪steepestDescentDirAt F y, y - xStar⟫_ℝ := by
      calc ∑ j, lamY j * ⟪gradient (fun w ↦ F w j) y, xStar - y⟫_ℝ
          = ⟪∑ j, lamY j • gradient (fun w ↦ F w j) y, xStar - y⟫_ℝ := by
            rw [sum_inner]
            exact Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_left _ _ _).symm
        _ = ⟪-steepestDescentDirAt F y, xStar - y⟫_ℝ := by rw [hdirY, neg_neg]
        _ = ⟪steepestDescentDirAt F y, y - xStar⟫_ℝ := by
            rw [show xStar - y = -(y - xStar) by abel, inner_neg_left, inner_neg_right, neg_neg]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hlamY_sum, one_mul,
      hinner_dSD, norm_sub_rev xStar y] at h_quad
    have h_cs : -⟪steepestDescentDirAt F y, y - xStar⟫_ℝ ≤
        ‖steepestDescentDirAt F y‖ * ‖y - xStar‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hnorm_pos : 0 < ‖y - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    have h_mul : (L_low / 2) * ‖y - xStar‖ * ‖y - xStar‖ ≤
        ‖steepestDescentDirAt F y‖ * ‖y - xStar‖ := by
      have h1 : (L_low / 2) * ‖y - xStar‖ ^ 2 ≤ ‖steepestDescentDirAt F y‖ * ‖y - xStar‖ := by
        linarith
      simpa only [sq, mul_assoc] using h1
    have h_le : (L_low / 2) * ‖y - xStar‖ ≤ ‖steepestDescentDirAt F y‖ :=
      le_of_mul_le_mul_right h_mul hnorm_pos
    calc ‖y - xStar‖ = (2 / L_low) * ((L_low / 2) * ‖y - xStar‖) := by
          field_simp [hL_low.ne']
      _ ≤ (2 / L_low) * ‖steepestDescentDirAt F y‖ :=
          mul_le_mul_of_nonneg_left h_le (by positivity)

/-- Eventually along any convergent modified BFGS sequence, the distance to the limit is bounded
above by `(2 / L_low) * ‖steepestDescentDirAt F (x k)‖`. -/
theorem eventually_norm_sub_le_div_steepestDescentDirAt {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef) :
    ∃ L_low > 0, ∀ᶠ k in atTop,
      ‖x k - xStar‖ ≤ (2 / L_low) * ‖steepestDescentDirAt F (x k)‖ := by
  obtain ⟨r₀, hr₀, L_low, hL_low, _, _, _, _, hsc, _, _⟩ := exists_ball_hessian_bounds hF2 hHess
  refine ⟨L_low, hL_low, ?_⟩
  filter_upwards [hx_lim.eventually (Metric.ball_mem_nhds xStar hr₀)] with k hk
  exact norm_sub_le_div_steepestDescentDirAt_of_quad_lower hL_low (Metric.mem_ball_self hr₀) hsc
    hk fun j ↦ (forall_obj_lt_of_tendsto_isMBFGSSequence hseq (hF2.of_le one_le_two) hx_lim k j).le

end LocalStrongConvexity

/-! ### R-linear convergence and Hölder-power summability -/

section RLinearConvergence

private lemma quad_upper_of_lipschitzGrad_on_ball {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {xStar : EuclideanSpace ℝ (Fin n)} {r₀ L_high : ℝ}
    (hlip : ∀ y₁ ∈ Metric.ball xStar r₀, ∀ y₂ ∈ Metric.ball xStar r₀,
      ‖gradient φ y₁ - gradient φ y₂‖ ≤ L_high * ‖y₁ - y₂‖)
    {y₁ y₂ : EuclideanSpace ℝ (Fin n)}
    (hy₁ : y₁ ∈ Metric.ball xStar r₀) (hy₂ : y₂ ∈ Metric.ball xStar r₀) :
    φ y₂ ≤ φ y₁ + ⟪gradient φ y₁, y₂ - y₁⟫_ℝ + (L_high / 2) * ‖y₂ - y₁‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ φ (y₁ + t • (y₂ - y₁))
  let g' : ℝ → ℝ := fun t ↦ ⟪gradient φ (y₁ + t • (y₂ - y₁)), y₂ - y₁⟫_ℝ
  have hgrad_cont : Continuous (gradient φ) :=
    continuous_gradient_of_contDiff (hφ.of_le (by norm_num))
  have hg'_cont : Continuous g' := (hgrad_cont.comp (by fun_prop)).inner continuous_const
  have hftc : φ y₂ - φ y₁ = ∫ t in (0 : ℝ)..1, g' t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ inner_gradient_seg_hasDerivAt hφ y₁ y₂ t) (hg'_cont.intervalIntegrable 0 1)
    simpa only [g, one_smul, add_sub_cancel, zero_smul, add_zero] using h.symm
  have hupp : ∀ t ∈ Set.Icc (0 : ℝ) 1, g' t ≤ g' 0 + L_high * t * ‖y₂ - y₁‖ ^ 2 := fun t ht ↦ by
    have hseg : y₁ + t • (y₂ - y₁) ∈ Metric.ball xStar r₀ :=
      (convex_ball xStar r₀).add_smul_sub_mem hy₁ hy₂ ht
    have hdiff : g' t - g' 0 = ⟪gradient φ (y₁ + t • (y₂ - y₁)) - gradient φ y₁, y₂ - y₁⟫_ℝ := by
      dsimp only [g']
      simp only [zero_smul, add_zero, inner_sub_left]
    have hcs : ⟪gradient φ (y₁ + t • (y₂ - y₁)) - gradient φ y₁, y₂ - y₁⟫_ℝ ≤
        ‖gradient φ (y₁ + t • (y₂ - y₁)) - gradient φ y₁‖ * ‖y₂ - y₁‖ :=
      real_inner_le_norm _ _
    have hl := hlip (y₁ + t • (y₂ - y₁)) hseg y₁ hy₁
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at hl
    have hmul : ‖gradient φ (y₁ + t • (y₂ - y₁)) - gradient φ y₁‖ * ‖y₂ - y₁‖ ≤
        (L_high * (t * ‖y₂ - y₁‖)) * ‖y₂ - y₁‖ :=
      mul_le_mul_of_nonneg_right hl (norm_nonneg _)
    linarith [show (L_high * (t * ‖y₂ - y₁‖)) * ‖y₂ - y₁‖ = L_high * t * ‖y₂ - y₁‖ ^ 2 by ring]
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ g' 0 + L_high * t * ‖y₂ - y₁‖ ^ 2) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hint_le : ∫ t in (0 : ℝ)..1, g' t ≤
      ∫ t in (0 : ℝ)..1, (g' 0 + L_high * t * ‖y₂ - y₁‖ ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one (hg'_cont.intervalIntegrable 0 1) hint_rhs hupp
  have hcalc : ∫ t in (0 : ℝ)..1, (g' 0 + L_high * t * ‖y₂ - y₁‖ ^ 2) =
      g' 0 + (L_high / 2) * ‖y₂ - y₁‖ ^ 2 := by
    have hint_term : IntervalIntegrable (fun t : ℝ ↦ L_high * ‖y₂ - y₁‖ ^ 2 * t)
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    have hcongr : ∫ t in (0 : ℝ)..1, (g' 0 + L_high * t * ‖y₂ - y₁‖ ^ 2) =
        ∫ t in (0 : ℝ)..1, (g' 0 + L_high * ‖y₂ - y₁‖ ^ 2 * t) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hint_term,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num; ring
  have hg'0 : g' 0 = ⟪gradient φ y₁, y₂ - y₁⟫_ℝ := by simp [g']
  linarith

private lemma rLinear_tail_decay {φ : ℕ → ℝ} {P : ℕ → Prop} [DecidablePred P]
    {θ₀ : ℝ} (hθ_nn : 0 ≤ θ₀)
    (h_mono : ∀ t, φ (t + 1) ≤ φ t)
    (h_good : ∀ t, P t → φ (t + 1) ≤ θ₀ * φ t) :
    ∀ n : ℕ, φ n ≤ θ₀ ^ (((Finset.range n).filter P).card) * φ 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hPn : P n
    · rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hPn]
      have hnot : n ∉ (Finset.range n).filter P := by simp
      rw [Finset.card_insert_of_notMem hnot, pow_succ']
      calc φ (n + 1) ≤ θ₀ * φ n := h_good n hPn
        _ ≤ θ₀ * (θ₀ ^ ((Finset.range n).filter P).card * φ 0) :=
            mul_le_mul_of_nonneg_left ih hθ_nn
        _ = (θ₀ * θ₀ ^ ((Finset.range n).filter P).card) * φ 0 := by ring
    · rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hPn]
      exact (h_mono n).trans ih

/-- R-linear convergence of iterates along a modified BFGS sequence converging to a locally
Pareto efficient point `xStar` with positive definite coordinate Hessians at `xStar`. -/
theorem exists_rLinear_convergence_of_isMBFGSSequence {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef) :
    ∃ C > 0, ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ k, ‖x k - xStar‖ ≤ C * q ^ k := by
  have hF1 : ContDiff ℝ 1 F := hF2.of_le one_le_two
  have hdiff_star : ∀ j, DifferentiableAt ℝ (fun y ↦ F y j) xStar := fun j ↦
    ((contDiff_coord hF1 j).differentiable one_ne_zero) xStar
  have hcrit : IsParetoCritical F xStar :=
    hOpt.isLocallyWeaklyEfficient.isParetoCritical hdiff_star
  obtain ⟨lamStar, hlam_nn, hlam_sum, hlam_grad⟩ := isParetoCritical_iff_gradient.mp hcrit
  let fStar : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ j, lamStar j * F y j
  obtain ⟨r₀, hr₀, L_low, hL_low, L_high, hL_high, _, _, hsc, hmono, hlip⟩ :=
    exists_ball_hessian_bounds hF2 hHess
  have hfStar_bounds : ∀ y ∈ Metric.ball xStar r₀,
      (L_low / 2) * ‖y - xStar‖ ^ 2 ≤ fStar y - fStar xStar ∧
        fStar y - fStar xStar ≤ (L_high / 2) * ‖y - xStar‖ ^ 2 := by
    intro y hy
    have hxStar_mem : xStar ∈ Metric.ball xStar r₀ := Metric.mem_ball_self hr₀
    have hgrad_sum : ∑ j, lamStar j * ⟪gradient (fun w ↦ F w j) xStar, y - xStar⟫_ℝ = 0 := by
      calc ∑ j, lamStar j * ⟪gradient (fun w ↦ F w j) xStar, y - xStar⟫_ℝ
          = ⟪∑ j, lamStar j • gradient (fun w ↦ F w j) xStar, y - xStar⟫_ℝ := by
            rw [sum_inner]
            exact Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_left _ _ _).symm
        _ = 0 := by rw [hlam_grad, inner_zero_left]
    have hlow_sum : ∑ j, lamStar j * (F xStar j +
        ⟪gradient (fun w ↦ F w j) xStar, y - xStar⟫_ℝ + (L_low / 2) * ‖y - xStar‖ ^ 2) ≤
        fStar y :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hsc j xStar hxStar_mem y hy) (hlam_nn j)
    have hupp_sum : fStar y ≤ ∑ j, lamStar j * (F xStar j +
        ⟪gradient (fun w ↦ F w j) xStar, y - xStar⟫_ℝ + (L_high / 2) * ‖y - xStar‖ ^ 2) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (quad_upper_of_lipschitzGrad_on_ball (contDiff_coord hF2 j) (hlip j)
          hxStar_mem hy) (hlam_nn j)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hlam_sum, one_mul,
      hgrad_sum, add_zero] at hlow_sum hupp_sum
    exact ⟨by dsimp [fStar]; linarith, by dsimp [fStar]; linarith⟩
  have hfStar_pos : ∀ k, 0 < fStar (x k) - fStar xStar := fun k ↦ by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, 0 < lamStar j₀ := by
      by_contra hall; push Not at hall
      have hz : ∑ j, lamStar j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hlam_nn j)
      linarith
    have hlt_j : ∀ j, F xStar j < F (x k) j :=
      forall_obj_lt_of_tendsto_isMBFGSSequence hseq hF1 hx_lim k
    have hsum_lt : ∑ j, lamStar j * F xStar j < ∑ j, lamStar j * F (x k) j :=
      Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hlt_j j).le (hlam_nn j))
        ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left (hlt_j j₀) hj₀⟩
    dsimp [fStar]
    linarith
  have hfStar_step_le : ∀ ℓ,
      fStar (x (ℓ + 1)) ≤ fStar (x ℓ) + ρ * α ℓ *
        maxDirDeriv F (x ℓ) (quasiNewtonDir F (B ℓ) (x ℓ)) := fun ℓ ↦ by
    have harm := fun j ↦ (hseq.wolfeStep ℓ).2.1 j
    dsimp only [fStar]
    calc ∑ j, lamStar j * F (x (ℓ + 1)) j
        ≤ ∑ j, lamStar j * (F (x ℓ) j + ρ * α ℓ *
            maxDirDeriv F (x ℓ) (quasiNewtonDir F (B ℓ) (x ℓ))) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam_nn j)
          rw [hseq.x_succ ℓ]
          exact harm j
      _ = ∑ j, lamStar j * F (x ℓ) j + ρ * α ℓ *
            maxDirDeriv F (x ℓ) (quasiNewtonDir F (B ℓ) (x ℓ)) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hlam_sum, one_mul]
  have hfStar_anti : ∀ ℓ, fStar (x (ℓ + 1)) - fStar xStar ≤ fStar (x ℓ) - fStar xStar := fun ℓ ↦ by
    have hstep := hfStar_step_le ℓ
    have hneg : ρ * α ℓ * maxDirDeriv F (x ℓ) (quasiNewtonDir F (B ℓ) (x ℓ)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hseq.ρ_mem.1 (hseq.wolfeStep ℓ).1) (hseq.maxDirDeriv_lt_zero ℓ)
    linarith
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hx_lim.eventually (Metric.ball_mem_nhds xStar hr₀))
  let G₀ : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun i ↦
      ‖gradient (fun w ↦ F w i) xStar‖) + L_high * r₀
  have hG₀_nn : 0 ≤ G₀ := add_nonneg
    ((norm_nonneg _).trans (Finset.le_sup' (f := fun i ↦ ‖gradient (fun w ↦ F w i) xStar‖)
      (Finset.mem_univ ⟨0, NeZero.pos m⟩)))
    (mul_nonneg hL_high.le hr₀.le)
  let B' : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ := fun k j ↦ B (K₀ + k) j
  let s' : ℕ → Fin n → ℝ := fun k ↦ (x (K₀ + k + 1) - x (K₀ + k)).ofLp
  let γ' : ℕ → Fin m → Fin n → ℝ := fun k j ↦
    (mbfgsGamma F (x (K₀ + k)) (x (K₀ + k + 1)) (μ (K₀ + k)) (ϑ (K₀ + k)) j).ofLp
  have hB'₀ : ∀ j, (B' 0 j).PosDef := fun j ↦ by
    simpa [B'] using hseq.posDef_B K₀ j
  have hs' : ∀ k, s' k ≠ 0 := fun k h0 ↦
    hseq.step_ne_zero (K₀ + k) (WithLp.ofLp_injective 2 h0)
  have hUpd' : ∀ k j, B' (k + 1) j = Optimization.bfgsUpdate (B' k j) (s' k) (γ' k j) := by
    intro k j
    dsimp only [B', s', γ']
    rw [show K₀ + (k + 1) = (K₀ + k) + 1 by omega]
    exact hseq.B_succ (K₀ + k) j
  let C₁ : ℝ := L_low
  let C₂ : ℝ := max 1 ((L_high + ϑMax * G₀) ^ 2 / L_low)
  have hC₁ : 0 < C₁ := hL_low
  have hC₂ : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hEta_ge : ∀ ℓ ≥ K₀, ∀ j,
      L_low ≤ mbfgsEta F (x ℓ) (x (ℓ + 1)) j := fun ℓ hℓ j ↦ by
    have hm := hmono j (x (ℓ + 1)) (hK₀ (ℓ + 1) (by omega)) (x ℓ) (hK₀ ℓ hℓ)
    have hs_pos : 0 < ‖x (ℓ + 1) - x ℓ‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (hseq.step_ne_zero ℓ))
    rw [mbfgsEta_def, le_div_iff₀ hs_pos]
    exact hm
  have hr_bounds : ∀ ℓ ≥ K₀, ∀ j,
      0 ≤ mbfgsRegParam F (x ℓ) (x (ℓ + 1)) (μ ℓ) (ϑ ℓ) j ∧
        mbfgsRegParam F (x ℓ) (x (ℓ + 1)) (μ ℓ) (ϑ ℓ) j ≤ ϑMax * G₀ := fun ℓ hℓ j ↦ by
    have hη_ge := hEta_ge ℓ hℓ j
    have hmax0 : max (-mbfgsEta F (x ℓ) (x (ℓ + 1)) j) 0 = 0 :=
      max_eq_right (by linarith)
    have hgrad_sum : ‖∑ i, μ ℓ i • gradient (fun w ↦ F w i) (x ℓ)‖ ≤ G₀ := by
      obtain ⟨hμ_nn, hμ_sum⟩ := mem_stdSimplexSet_iff.mp (hseq.μ_mem ℓ)
      have hgrad_i : ∀ i, ‖gradient (fun w ↦ F w i) (x ℓ)‖ ≤ G₀ := fun i ↦ by
        have htri : ‖gradient (fun w ↦ F w i) (x ℓ)‖ ≤
            ‖gradient (fun w ↦ F w i) xStar‖ +
              ‖gradient (fun w ↦ F w i) (x ℓ) - gradient (fun w ↦ F w i) xStar‖ := by
          calc ‖gradient (fun w ↦ F w i) (x ℓ)‖
              = ‖gradient (fun w ↦ F w i) xStar +
                  (gradient (fun w ↦ F w i) (x ℓ) - gradient (fun w ↦ F w i) xStar)‖ := by
                congr 1; abel
            _ ≤ _ := norm_add_le _ _
        have hdist : ‖x ℓ - xStar‖ < r₀ := by
          simpa only [dist_eq_norm] using hK₀ ℓ hℓ
        have hl := hlip i (x ℓ) (hK₀ ℓ hℓ) xStar (Metric.mem_ball_self hr₀)
        have hstar : ‖gradient (fun w ↦ F w i) xStar‖ ≤
            Finset.univ.sup' Finset.univ_nonempty fun k ↦ ‖gradient (fun w ↦ F w k) xStar‖ :=
          Finset.le_sup' (f := fun k ↦ ‖gradient (fun w ↦ F w k) xStar‖) (Finset.mem_univ i)
        have hl' : ‖gradient (fun w ↦ F w i) (x ℓ) - gradient (fun w ↦ F w i) xStar‖ ≤
            L_high * r₀ := hl.trans (mul_le_mul_of_nonneg_left hdist.le hL_high.le)
        dsimp only [G₀]
        linarith
      calc ‖∑ i, μ ℓ i • gradient (fun w ↦ F w i) (x ℓ)‖
          ≤ ∑ i, ‖μ ℓ i • gradient (fun w ↦ F w i) (x ℓ)‖ := norm_sum_le _ _
        _ = ∑ i, μ ℓ i * ‖gradient (fun w ↦ F w i) (x ℓ)‖ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hμ_nn i)]
        _ ≤ ∑ i, μ ℓ i * G₀ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hgrad_i i) (hμ_nn i)
        _ = G₀ := by rw [← Finset.sum_mul, hμ_sum, one_mul]
    rw [mbfgsRegParam_def, hmax0, zero_add]
    have hϑ_nonneg : 0 ≤ ϑ ℓ := hseq.ϑMin_pos.le.trans (hseq.ϑ_mem ℓ).1
    exact ⟨mul_nonneg hϑ_nonneg (norm_nonneg _),
      mul_le_mul (hseq.ϑ_mem ℓ).2 hgrad_sum (norm_nonneg _) (hϑ_nonneg.trans (hseq.ϑ_mem ℓ).2)⟩
  have hCurv' : ∀ j k, C₁ ≤ ((γ' k j) ⬝ᵥ (s' k)) / ((s' k) ⬝ᵥ (s' k)) := fun j k ↦ by
    let ℓ := K₀ + k
    have hℓ : K₀ ≤ ℓ := Nat.le_add_right K₀ k
    have hs_sq : (s' k) ⬝ᵥ (s' k) = ‖x (ℓ + 1) - x ℓ‖ ^ 2 := dotProduct_ofLp_self _
    have hinner_eq : (γ' k j) ⬝ᵥ (s' k) =
        ⟪mbfgsGamma F (x ℓ) (x (ℓ + 1)) (μ ℓ) (ϑ ℓ) j, x (ℓ + 1) - x ℓ⟫_ℝ :=
      (inner_eq_ofLp_dotProduct _ _).symm
    have hs_pos : 0 < ‖x (ℓ + 1) - x ℓ‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (hseq.step_ne_zero ℓ))
    have hcalc : ⟪mbfgsGamma F (x ℓ) (x (ℓ + 1)) (μ ℓ) (ϑ ℓ) j, x (ℓ + 1) - x ℓ⟫_ℝ =
        (mbfgsEta F (x ℓ) (x (ℓ + 1)) j + mbfgsRegParam F (x ℓ) (x (ℓ + 1)) (μ ℓ) (ϑ ℓ) j) *
          ‖x (ℓ + 1) - x ℓ‖ ^ 2 := by
      rw [mbfgsGamma_def, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        mbfgsEta_def, div_add', div_mul_cancel₀ _ hs_pos.ne']
      exact hs_pos.ne'
    rw [hinner_eq, hs_sq, hcalc, mul_div_cancel_right₀ _ hs_pos.ne']
    linarith [hEta_ge ℓ hℓ j, (hr_bounds ℓ hℓ j).1]
  have hSec' : ∀ j k, ((γ' k j) ⬝ᵥ (γ' k j)) / ((γ' k j) ⬝ᵥ (s' k)) ≤ C₂ := fun j k ↦ by
    let ℓ := K₀ + k
    have hℓ : K₀ ≤ ℓ := Nat.le_add_right K₀ k
    have hs_pos : 0 < ‖x (ℓ + 1) - x ℓ‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (hseq.step_ne_zero ℓ))
    have hs_sq : (s' k) ⬝ᵥ (s' k) = ‖x (ℓ + 1) - x ℓ‖ ^ 2 := dotProduct_ofLp_self _
    have hcurv_low : L_low * ‖x (ℓ + 1) - x ℓ‖ ^ 2 ≤ (γ' k j) ⬝ᵥ (s' k) := by
      have h1 := hCurv' j k
      rw [hs_sq, le_div_iff₀ hs_pos] at h1
      exact h1
    have hcurv_pos : 0 < (γ' k j) ⬝ᵥ (s' k) := (mul_pos hL_low hs_pos).trans_le hcurv_low
    have hγ_norm : ‖mbfgsGamma F (x ℓ) (x (ℓ + 1)) (μ ℓ) (ϑ ℓ) j‖ ≤
        (L_high + ϑMax * G₀) * ‖x (ℓ + 1) - x ℓ‖ := by
      have hy_norm : ‖gradient (fun w ↦ F w j) (x (ℓ + 1)) - gradient (fun w ↦ F w j) (x ℓ)‖ ≤
          L_high * ‖x (ℓ + 1) - x ℓ‖ :=
        hlip j (x (ℓ + 1)) (hK₀ (ℓ + 1) (by omega)) (x ℓ) (hK₀ ℓ hℓ)
      have hreg := hr_bounds ℓ hℓ j
      rw [mbfgsGamma_def]
      calc ‖(gradient (fun w ↦ F w j) (x (ℓ + 1)) - gradient (fun w ↦ F w j) (x ℓ)) +
              mbfgsRegParam F (x ℓ) (x (ℓ + 1)) (μ ℓ) (ϑ ℓ) j • (x (ℓ + 1) - x ℓ)‖
          ≤ ‖gradient (fun w ↦ F w j) (x (ℓ + 1)) - gradient (fun w ↦ F w j) (x ℓ)‖ +
              ‖mbfgsRegParam F (x ℓ) (x (ℓ + 1)) (μ ℓ) (ϑ ℓ) j • (x (ℓ + 1) - x ℓ)‖ :=
            norm_add_le _ _
        _ = ‖gradient (fun w ↦ F w j) (x (ℓ + 1)) - gradient (fun w ↦ F w j) (x ℓ)‖ +
              mbfgsRegParam F (x ℓ) (x (ℓ + 1)) (μ ℓ) (ϑ ℓ) j * ‖x (ℓ + 1) - x ℓ‖ := by
            rw [norm_smul, Real.norm_of_nonneg hreg.1]
        _ ≤ L_high * ‖x (ℓ + 1) - x ℓ‖ + (ϑMax * G₀) * ‖x (ℓ + 1) - x ℓ‖ := by
            gcongr; exact hreg.2
        _ = (L_high + ϑMax * G₀) * ‖x (ℓ + 1) - x ℓ‖ := by ring
    have hγ_sq : (γ' k j) ⬝ᵥ (γ' k j) ≤
        (L_high + ϑMax * G₀) ^ 2 * ‖x (ℓ + 1) - x ℓ‖ ^ 2 := by
      have heq : (γ' k j) ⬝ᵥ (γ' k j) = ‖mbfgsGamma F (x ℓ) (x (ℓ + 1)) (μ ℓ) (ϑ ℓ) j‖ ^ 2 :=
        dotProduct_ofLp_self _
      rw [heq]
      have hsq : ‖mbfgsGamma F (x ℓ) (x (ℓ + 1)) (μ ℓ) (ϑ ℓ) j‖ ^ 2 ≤
          ((L_high + ϑMax * G₀) * ‖x (ℓ + 1) - x ℓ‖) ^ 2 := by
        rw [sq, sq]
        exact mul_self_le_mul_self (norm_nonneg _) hγ_norm
      exact hsq.trans_eq (by ring)
    calc ((γ' k j) ⬝ᵥ (γ' k j)) / ((γ' k j) ⬝ᵥ (s' k))
        ≤ ((L_high + ϑMax * G₀) ^ 2 * ‖x (ℓ + 1) - x ℓ‖ ^ 2) /
            (L_low * ‖x (ℓ + 1) - x ℓ‖ ^ 2) :=
          div_le_div₀ (by positivity) hγ_sq (mul_pos hL_low hs_pos) hcurv_low
      _ = (L_high + ϑMax * G₀) ^ 2 / L_low := by
          rw [mul_div_mul_right _ _ hs_pos.ne']
      _ ≤ C₂ := le_max_right _ _
  obtain ⟨δ, hδ_pos, hgood⟩ := exists_good_bfgsCosAngle_fraction hB'₀ hs' hUpd' hC₁ hC₂
    hCurv' hSec' (p := (1 / 2 : ℝ)) (by constructor <;> norm_num)
  let c₀ : ℝ := (ρ * (1 - σ) / L_high) * ((δ * L_low / 4) ^ 2 * (2 / L_high))
  have hc₀_pos : 0 < c₀ := by
    have hρ_pos : 0 < ρ := hseq.ρ_mem.1
    have h1mσ_pos : 0 < 1 - σ := sub_pos.mpr hseq.σ_mem.2
    positivity
  let θ₀ : ℝ := 1 - c₀
  let P : ℕ → Prop := fun t ↦ ∀ j, δ ≤ bfgsCosAngle (B' t j) (s' t)
  have hgood_contract : ∀ t : ℕ, P t →
      fStar (x (K₀ + t + 1)) - fStar xStar ≤ θ₀ * (fStar (x (K₀ + t)) - fStar xStar) := by
    intro t hPt
    let ℓ := K₀ + t
    have hℓ : K₀ ≤ ℓ := Nat.le_add_right K₀ t
    let dℓ := quasiNewtonDir F (B ℓ) (x ℓ)
    have hdℓ_ne : dℓ ≠ 0 := hseq.dir_ne_zero ℓ
    have hdℓ_pos : 0 < ‖dℓ‖ := norm_pos_iff.mpr hdℓ_ne
    have hα_pos : 0 < α ℓ := (hseq.wolfeStep ℓ).1
    have hcos_d : ∀ j, δ ≤ bfgsCosAngle (B ℓ j) dℓ.ofLp := fun j ↦ by
      have h1 := hPt j
      have hs_eq : s' t = α ℓ • dℓ.ofLp := by
        dsimp only [s', ℓ, dℓ]
        rw [hseq.step_eq (K₀ + t)]
        rfl
      rwa [hs_eq, bfgsCosAngle_smul_pos hα_pos] at h1
    have hwolfe_curv : σ * maxDirDeriv F (x ℓ) dℓ ≤ maxDirDeriv F (x (ℓ + 1)) dℓ := by
      have hw := (hseq.wolfeStep ℓ).2.2
      rwa [← hseq.x_succ ℓ] at hw
    have hmax_upp : maxDirDeriv F (x (ℓ + 1)) dℓ ≤
        maxDirDeriv F (x ℓ) dℓ + L_high * α ℓ * ‖dℓ‖ ^ 2 := by
      rw [maxDirDeriv_apply, Finset.sup'_le_iff]
      intro j _
      have hsplit : ⟪gradient (fun w ↦ F w j) (x (ℓ + 1)), dℓ⟫_ℝ =
          ⟪gradient (fun w ↦ F w j) (x ℓ), dℓ⟫_ℝ +
            ⟪gradient (fun w ↦ F w j) (x (ℓ + 1)) - gradient (fun w ↦ F w j) (x ℓ), dℓ⟫_ℝ := by
        rw [inner_sub_left]; ring
      have hcs : ⟪gradient (fun w ↦ F w j) (x (ℓ + 1)) - gradient (fun w ↦ F w j) (x ℓ), dℓ⟫_ℝ ≤
          ‖gradient (fun w ↦ F w j) (x (ℓ + 1)) - gradient (fun w ↦ F w j) (x ℓ)‖ * ‖dℓ‖ :=
        real_inner_le_norm _ _
      have hl := hlip j (x (ℓ + 1)) (hK₀ (ℓ + 1) (by omega)) (x ℓ) (hK₀ ℓ hℓ)
      have hstep_norm : ‖x (ℓ + 1) - x ℓ‖ = α ℓ * ‖dℓ‖ := by
        rw [hseq.step_eq ℓ, norm_smul, Real.norm_of_nonneg hα_pos.le]
      rw [hstep_norm] at hl
      have hgrad_le := inner_gradient_le_maxDirDeriv F (x ℓ) dℓ j
      have hmul : ‖gradient (fun w ↦ F w j) (x (ℓ + 1)) - gradient (fun w ↦ F w j) (x ℓ)‖ *
          ‖dℓ‖ ≤ (L_high * (α ℓ * ‖dℓ‖)) * ‖dℓ‖ :=
        mul_le_mul_of_nonneg_right hl hdℓ_pos.le
      linarith [show (L_high * (α ℓ * ‖dℓ‖)) * ‖dℓ‖ = L_high * α ℓ * ‖dℓ‖ ^ 2 by ring]
    have hα_low : ((1 - σ) / L_high) * ((-maxDirDeriv F (x ℓ) dℓ) / ‖dℓ‖ ^ 2) ≤ α ℓ := by
      have h1 : (1 - σ) * (-maxDirDeriv F (x ℓ) dℓ) ≤ L_high * α ℓ * ‖dℓ‖ ^ 2 := by linarith
      rw [div_mul_div_comm, div_le_iff₀ (mul_pos hL_high (sq_pos_of_pos hdℓ_pos))]
      linarith
    have harm_fStar : fStar (x (ℓ + 1)) - fStar xStar ≤ (fStar (x ℓ) - fStar xStar) -
        (ρ * (1 - σ) / L_high) * (maxDirDeriv F (x ℓ) dℓ ^ 2 / ‖dℓ‖ ^ 2) := by
      have hstep := hfStar_step_le ℓ
      have hD_neg : maxDirDeriv F (x ℓ) dℓ < 0 := hseq.maxDirDeriv_lt_zero ℓ
      have hmul_le : ((1 - σ) / L_high) * ((-maxDirDeriv F (x ℓ) dℓ) / ‖dℓ‖ ^ 2) *
          (-maxDirDeriv F (x ℓ) dℓ) ≤ α ℓ * (-maxDirDeriv F (x ℓ) dℓ) :=
        mul_le_mul_of_nonneg_right hα_low (neg_nonneg.mpr hD_neg.le)
      have hmul_ρ := mul_le_mul_of_nonneg_left hmul_le hseq.ρ_mem.1.le
      have halg : ρ * (((1 - σ) / L_high) * ((-maxDirDeriv F (x ℓ) dℓ) / ‖dℓ‖ ^ 2) *
          (-maxDirDeriv F (x ℓ) dℓ)) =
          (ρ * (1 - σ) / L_high) * (maxDirDeriv F (x ℓ) dℓ ^ 2 / ‖dℓ‖ ^ 2) := by ring
      linarith
    obtain ⟨lamℓ, hKKT⟩ := exists_isQuasiNewtonKKTMultiplier F (x ℓ) (hseq.posDef_B ℓ)
    have hval_eq := quasiNewtonVal_eq_neg_half_quad hKKT
    obtain ⟨hlamℓ_mem, hstat, -⟩ := isQuasiNewtonKKTMultiplier_iff.mp hKKT
    obtain ⟨hlamℓ_nn, hlamℓ_sum⟩ := mem_stdSimplexSet_iff.mp hlamℓ_mem
    have hD_lt_val : maxDirDeriv F (x ℓ) dℓ < quasiNewtonVal F (B ℓ) (x ℓ) :=
      (not_isParetoCritical_quasiNewton_bounds (hseq.posDef_B ℓ) (hseq.not_isParetoCritical ℓ)).2.1
    have hquad_exp : dℓ.ofLp ⬝ᵥ ((∑ j, lamℓ j • B ℓ j) *ᵥ dℓ.ofLp) =
        ∑ j, lamℓ j * (dℓ.ofLp ⬝ᵥ (B ℓ j *ᵥ dℓ.ofLp)) := by
      rw [sum_mulVec, dotProduct_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hcos_ineq : ∀ j, δ * ‖dℓ‖ * ‖WithLp.toLp 2 (B ℓ j *ᵥ dℓ.ofLp)‖ ≤
        dℓ.ofLp ⬝ᵥ (B ℓ j *ᵥ dℓ.ofLp) := fun j ↦ by
      have hc := hcos_d j
      rw [bfgsCosAngle_def] at hc
      have hden_pos : 0 < Real.sqrt (dℓ.ofLp ⬝ᵥ dℓ.ofLp) *
          Real.sqrt ((B ℓ j *ᵥ dℓ.ofLp) ⬝ᵥ (B ℓ j *ᵥ dℓ.ofLp)) := by
        have h1 : 0 < dℓ.ofLp ⬝ᵥ dℓ.ofLp := by
          rw [dotProduct_ofLp_self]; exact sq_pos_of_pos hdℓ_pos
        have hBne : B ℓ j *ᵥ dℓ.ofLp ≠ 0 := fun h0 ↦ by
          have hpd : 0 < dℓ.ofLp ⬝ᵥ (B ℓ j *ᵥ dℓ.ofLp) := by
            simpa only [star_trivial] using (hseq.posDef_B ℓ j).dotProduct_mulVec_pos
              (fun h0' ↦ hdℓ_ne (WithLp.ofLp_injective 2 h0'))
          rw [h0, dotProduct_zero] at hpd
          exact lt_irrefl 0 hpd
        have h2 : 0 < (B ℓ j *ᵥ dℓ.ofLp) ⬝ᵥ (B ℓ j *ᵥ dℓ.ofLp) := by
          rw [← norm_toLp_sq_eq_dotProduct]
          exact sq_pos_of_pos (norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hBne))
        exact mul_pos (Real.sqrt_pos.mpr h1) (Real.sqrt_pos.mpr h2)
      rw [le_div_iff₀ hden_pos] at hc
      have hs1 : Real.sqrt (dℓ.ofLp ⬝ᵥ dℓ.ofLp) = ‖dℓ‖ := by
        rw [dotProduct_ofLp_self, Real.sqrt_sq hdℓ_pos.le]
      have hs2 : Real.sqrt ((B ℓ j *ᵥ dℓ.ofLp) ⬝ᵥ (B ℓ j *ᵥ dℓ.ofLp)) =
          ‖WithLp.toLp 2 (B ℓ j *ᵥ dℓ.ofLp)‖ := by
        rw [← norm_toLp_sq_eq_dotProduct, Real.sqrt_sq (norm_nonneg _)]
      rw [hs1, hs2] at hc
      linarith
    have hD_low : (δ / 2) * ‖dℓ‖ * ‖steepestDescentDirAt F (x ℓ)‖ ≤
        -maxDirDeriv F (x ℓ) dℓ := by
      have h1 : (δ / 2) * ‖dℓ‖ * ∑ j, lamℓ j * ‖WithLp.toLp 2 (B ℓ j *ᵥ dℓ.ofLp)‖ ≤
          (1 / 2 : ℝ) * ∑ j, lamℓ j * (dℓ.ofLp ⬝ᵥ (B ℓ j *ᵥ dℓ.ofLp)) := by
        calc (δ / 2) * ‖dℓ‖ * ∑ j, lamℓ j * ‖WithLp.toLp 2 (B ℓ j *ᵥ dℓ.ofLp)‖
            = (1 / 2 : ℝ) * ∑ j, lamℓ j * (δ * ‖dℓ‖ * ‖WithLp.toLp 2 (B ℓ j *ᵥ dℓ.ofLp)‖) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ (1 / 2 : ℝ) * ∑ j, lamℓ j * (dℓ.ofLp ⬝ᵥ (B ℓ j *ᵥ dℓ.ofLp)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num)
              exact mul_le_mul_of_nonneg_left (hcos_ineq j) (hlamℓ_nn j)
      have htri : ‖∑ j, lamℓ j • gradient (fun w ↦ F w j) (x ℓ)‖ ≤
          ∑ j, lamℓ j * ‖WithLp.toLp 2 (B ℓ j *ᵥ dℓ.ofLp)‖ := by
        have hvec : ∑ j, lamℓ j • (gradient (fun w ↦ F w j) (x ℓ)).ofLp =
            -(∑ j, lamℓ j • (B ℓ j *ᵥ dℓ.ofLp)) := by
          have h1 : (∑ j, lamℓ j • B ℓ j) *ᵥ dℓ.ofLp =
              ∑ j, lamℓ j • (B ℓ j *ᵥ dℓ.ofLp) := by
            rw [sum_mulVec]
            exact Finset.sum_congr rfl fun j _ ↦ smul_mulVec _ _ _
          have hstat' : -(∑ j, lamℓ j • (gradient (fun w ↦ F w j) (x ℓ)).ofLp) =
              ∑ j, lamℓ j • (B ℓ j *ᵥ dℓ.ofLp) := by
            rw [← h1]
            exact hstat.symm
          exact neg_eq_iff_eq_neg.mp hstat'
        have heq_lp : ∑ j, lamℓ j • gradient (fun w ↦ F w j) (x ℓ) =
            -(∑ j, lamℓ j • WithLp.toLp 2 (B ℓ j *ᵥ dℓ.ofLp)) := by
          apply WithLp.ofLp_injective 2
          simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_neg,
            WithLp.ofLp_toLp] using hvec
        rw [heq_lp, norm_neg]
        calc ‖∑ j, lamℓ j • WithLp.toLp 2 (B ℓ j *ᵥ dℓ.ofLp)‖
            ≤ ∑ j, ‖lamℓ j • WithLp.toLp 2 (B ℓ j *ᵥ dℓ.ofLp)‖ := norm_sum_le _ _
          _ = ∑ j, lamℓ j * ‖WithLp.toLp 2 (B ℓ j *ᵥ dℓ.ofLp)‖ :=
              Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hlamℓ_nn j)]
      have hsd_le : ‖steepestDescentDirAt F (x ℓ)‖ ≤
          ∑ j, lamℓ j * ‖WithLp.toLp 2 (B ℓ j *ᵥ dℓ.ofLp)‖ :=
        (norm_steepestDescentDirAt_le_norm_sum_smul F (x ℓ) hlamℓ_mem).trans htri
      have hmul_sd := mul_le_mul_of_nonneg_left hsd_le (mul_nonneg (half_pos hδ_pos).le hdℓ_pos.le)
      linarith [hD_lt_val, hval_eq, hquad_exp]
    have herr_sd : ‖x ℓ - xStar‖ ≤ (2 / L_low) * ‖steepestDescentDirAt F (x ℓ)‖ :=
      norm_sub_le_div_steepestDescentDirAt_of_quad_lower hL_low (Metric.mem_ball_self hr₀) hsc
        (hK₀ ℓ hℓ) fun j ↦ (forall_obj_lt_of_tendsto_isMBFGSSequence hseq hF1 hx_lim ℓ j).le
    have hD_err : (δ * L_low / 4) * ‖x ℓ - xStar‖ ≤ (-maxDirDeriv F (x ℓ) dℓ) / ‖dℓ‖ := by
      have h1 : (L_low / 2) * ‖x ℓ - xStar‖ ≤ ‖steepestDescentDirAt F (x ℓ)‖ := by
        have := mul_le_mul_of_nonneg_left herr_sd (half_pos hL_low).le
        have hcalc : (L_low / 2) * ((2 / L_low) * ‖steepestDescentDirAt F (x ℓ)‖) =
            ‖steepestDescentDirAt F (x ℓ)‖ := by field_simp [hL_low.ne']
        linarith
      have h2 : (δ / 2) * ‖dℓ‖ * ((L_low / 2) * ‖x ℓ - xStar‖) ≤ -maxDirDeriv F (x ℓ) dℓ :=
        (mul_le_mul_of_nonneg_left h1 (mul_nonneg (half_pos hδ_pos).le hdℓ_pos.le)).trans hD_low
      rw [le_div_iff₀ hdℓ_pos]
      linarith
    have hD_sq : (δ * L_low / 4) ^ 2 * ‖x ℓ - xStar‖ ^ 2 ≤
        maxDirDeriv F (x ℓ) dℓ ^ 2 / ‖dℓ‖ ^ 2 := by
      have hsq : ((δ * L_low / 4) * ‖x ℓ - xStar‖) ^ 2 ≤
          ((-maxDirDeriv F (x ℓ) dℓ) / ‖dℓ‖) ^ 2 := by
        rw [sq, sq]
        exact mul_self_le_mul_self (by positivity) hD_err
      simpa only [mul_pow, div_pow, neg_sq] using hsq
    have hfStar_upp : (2 / L_high) * (fStar (x ℓ) - fStar xStar) ≤ ‖x ℓ - xStar‖ ^ 2 := by
      have hu := (hfStar_bounds (x ℓ) (hK₀ ℓ hℓ)).2
      have hmul := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 / L_high)
      have hcalc : (2 / L_high) * ((L_high / 2) * ‖x ℓ - xStar‖ ^ 2) = ‖x ℓ - xStar‖ ^ 2 := by
        field_simp [hL_high.ne']
      linarith
    have hc₀_bound : c₀ * (fStar (x ℓ) - fStar xStar) ≤
        (ρ * (1 - σ) / L_high) * (maxDirDeriv F (x ℓ) dℓ ^ 2 / ‖dℓ‖ ^ 2) := by
      have h1 : (δ * L_low / 4) ^ 2 * ((2 / L_high) * (fStar (x ℓ) - fStar xStar)) ≤
          maxDirDeriv F (x ℓ) dℓ ^ 2 / ‖dℓ‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left hfStar_upp (sq_nonneg _)).trans hD_sq
      have h2 := mul_le_mul_of_nonneg_left h1
        (div_nonneg (mul_nonneg hseq.ρ_mem.1.le (sub_pos.mpr hseq.σ_mem.2).le) hL_high.le)
      dsimp only [c₀]
      linarith
    dsimp only [θ₀]
    linarith
  have hP0 : P 0 := by
    have hg0 := hgood 0
    have hceil1 : Nat.ceil ((1 / 2 : ℝ) * ((0 : ℕ) + 1)) = 1 :=
      Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
    rw [hceil1] at hg0
    have hcard_pos : 0 < ((Finset.range 1).filter P).card := lt_of_lt_of_le zero_lt_one hg0
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hcard_pos
    rw [Finset.mem_filter, Finset.mem_range, Nat.lt_one_iff] at ht
    exact ht.1 ▸ ht.2
  have hθ₀_pos : 0 < θ₀ := by
    have hc := hgood_contract 0 hP0
    have hp1 : 0 < fStar (x (K₀ + 0 + 1)) - fStar xStar := hfStar_pos _
    have hp0 : 0 < fStar (x (K₀ + 0)) - fStar xStar := hfStar_pos _
    nlinarith
  have hθ₀_lt_one : θ₀ < 1 := by dsimp only [θ₀]; linarith
  have hφ_tail : ∀ t : ℕ, fStar (x (K₀ + t)) - fStar xStar ≤
      (θ₀ ^ (1 / 2 : ℝ)) ^ t * (fStar (x K₀) - fStar xStar) := fun t ↦ by
    cases t with
    | zero => simp
    | succ m' =>
      classical
      have hdec := rLinear_tail_decay (φ := fun s ↦ fStar (x (K₀ + s)) - fStar xStar)
        (P := P) hθ₀_pos.le
        (fun s ↦ by simpa only [Nat.add_assoc] using hfStar_anti (K₀ + s))
        (fun s hs ↦ by simpa only [Nat.add_assoc] using hgood_contract s hs)
        (m' + 1)
      have hg := hgood m'
      have hceil : (1 / 2 : ℝ) * ((m' : ℝ) + 1) ≤
          (((Finset.range (m' + 1)).filter P).card : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hg)
      have hpow_le : θ₀ ^ (((Finset.range (m' + 1)).filter P).card) ≤
          (θ₀ ^ (1 / 2 : ℝ)) ^ (m' + 1) := by
        have h1 : θ₀ ^ (((((Finset.range (m' + 1)).filter P).card : ℕ) : ℝ)) ≤
            θ₀ ^ ((1 / 2 : ℝ) * ((m' : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_ge hθ₀_pos hθ₀_lt_one.le hceil
        rw [Real.rpow_natCast] at h1
        have h2 : θ₀ ^ ((1 / 2 : ℝ) * ((m' : ℝ) + 1)) = (θ₀ ^ (1 / 2 : ℝ)) ^ (m' + 1) := by
          rw [Real.rpow_mul hθ₀_pos.le, ← Nat.cast_add_one m', Real.rpow_natCast]
        exact h1.trans_eq h2
      calc fStar (x (K₀ + (m' + 1))) - fStar xStar
          ≤ θ₀ ^ ((Finset.range (m' + 1)).filter P).card * (fStar (x (K₀ + 0)) - fStar xStar) :=
            hdec
        _ ≤ (θ₀ ^ (1 / 2 : ℝ)) ^ (m' + 1) * (fStar (x K₀) - fStar xStar) := by
            rw [Nat.add_zero]
            exact mul_le_mul_of_nonneg_right hpow_le (hfStar_pos K₀).le
  let q : ℝ := θ₀ ^ (1 / 4 : ℝ)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hθ₀_pos _
  have hq_lt_one : q < 1 := Real.rpow_lt_one hθ₀_pos.le hθ₀_lt_one (by norm_num)
  have hq_sq : q ^ 2 = θ₀ ^ (1 / 2 : ℝ) := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ₀_pos.le]
    norm_num
  let C_tail : ℝ := Real.sqrt (2 * (fStar (x K₀) - fStar xStar) / L_low) * (q⁻¹) ^ K₀
  have htail_norm : ∀ k ≥ K₀, ‖x k - xStar‖ ≤ C_tail * q ^ k := fun k hk ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hlow : (L_low / 2) * ‖x (K₀ + t) - xStar‖ ^ 2 ≤ fStar (x (K₀ + t)) - fStar xStar :=
      (hfStar_bounds (x (K₀ + t)) (hK₀ (K₀ + t) hk)).1
    have hφ := hφ_tail t
    have hsq_le : ‖x (K₀ + t) - xStar‖ ^ 2 ≤
        (2 * (fStar (x K₀) - fStar xStar) / L_low) * (q ^ t) ^ 2 := by
      have h1 : (L_low / 2) * ‖x (K₀ + t) - xStar‖ ^ 2 ≤
          (q ^ 2) ^ t * (fStar (x K₀) - fStar xStar) := by
        rw [hq_sq]; exact hlow.trans hφ
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / L_low)
      have halg1 : (2 / L_low) * ((L_low / 2) * ‖x (K₀ + t) - xStar‖ ^ 2) =
          ‖x (K₀ + t) - xStar‖ ^ 2 := by field_simp [hL_low.ne']
      have halg2 : (2 / L_low) * ((q ^ 2) ^ t * (fStar (x K₀) - fStar xStar)) =
          (2 * (fStar (x K₀) - fStar xStar) / L_low) * (q ^ t) ^ 2 := by
        rw [← pow_mul, mul_comm 2 t, pow_mul]; ring
      linarith
    have hnorm_le_t : ‖x (K₀ + t) - xStar‖ ≤
        Real.sqrt (2 * (fStar (x K₀) - fStar xStar) / L_low) * q ^ t := by
      have hsqrt := Real.sqrt_le_sqrt hsq_le
      have hfpos : 0 ≤ 2 * (fStar (x K₀) - fStar xStar) / L_low :=
        div_nonneg (mul_nonneg (by norm_num) (hfStar_pos K₀).le) hL_low.le
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hfpos,
        Real.sqrt_sq (pow_nonneg hq_pos.le t)] at hsqrt
      exact hsqrt
    have hq_eq : q ^ t = (q⁻¹) ^ K₀ * q ^ (K₀ + t) := by
      rw [pow_add, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero K₀ hq_pos.ne'), one_mul]
    rw [hq_eq] at hnorm_le_t
    dsimp only [C_tail]
    linarith
  let C : ℝ := max 1 (max C_tail (∑ k ∈ Finset.range K₀, ‖x k - xStar‖ / q ^ k))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, q, ⟨hq_pos, hq_lt_one⟩, fun k ↦ ?_⟩
  by_cases hk : K₀ ≤ k
  · exact (htail_norm k hk).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (pow_nonneg hq_pos.le k))
  · push Not at hk
    have hq_k : 0 < q ^ k := pow_pos hq_pos k
    have hsingle : ‖x k - xStar‖ / q ^ k ≤
        ∑ j ∈ Finset.range K₀, ‖x j - xStar‖ / q ^ j :=
      Finset.single_le_sum (f := fun j ↦ ‖x j - xStar‖ / q ^ j)
        (fun j _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hq_pos.le j))
        (Finset.mem_range.mpr hk)
    have hleC : ‖x k - xStar‖ / q ^ k ≤ C :=
      hsingle.trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (div_le_iff₀ hq_k).mp hleC

/-- Summability of `‖x k - xStar‖ ^ ν` for every positive exponent `ν > 0` along a convergent
modified BFGS sequence with locally Pareto efficient limit `xStar` and positive definite
coordinate Hessians at `xStar`. -/
theorem summable_norm_sub_rpow_of_isMBFGSSequence {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} {ν : ℝ}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hν : 0 < ν) :
    Summable fun k ↦ ‖x k - xStar‖ ^ ν := by
  obtain ⟨C, hC_pos, q, ⟨hq_pos, hq_lt_one⟩, hdecay⟩ :=
    exists_rLinear_convergence_of_isMBFGSSequence hseq hF2 hx_lim hOpt hHess
  have hgeom : Summable fun k : ℕ ↦ C ^ ν * (q ^ ν) ^ k :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg hq_pos.le ν)
      (Real.rpow_lt_one hq_pos.le hq_lt_one hν)).mul_left (C ^ ν)
  refine hgeom.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (norm_nonneg _) ν) fun k ↦ ?_
  calc ‖x k - xStar‖ ^ ν
      ≤ (C * q ^ k) ^ ν := Real.rpow_le_rpow (norm_nonneg _) (hdecay k) hν.le
    _ = C ^ ν * (q ^ k) ^ ν := Real.mul_rpow hC_pos.le (pow_nonneg hq_pos.le k)
    _ = C ^ ν * (q ^ ν) ^ k := by
        congr 1
        rw [← Real.rpow_natCast q k, ← Real.rpow_mul hq_pos.le, mul_comm,
          Real.rpow_mul hq_pos.le, Real.rpow_natCast]

/-- Specialization of `summable_norm_sub_rpow_of_isMBFGSSequence` to Hölder exponents
`ν ∈ Set.Ioc 0 1`. -/
theorem summable_norm_sub_rpow_of_mem_Ioc {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} {ν : ℝ}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (hF2 : ContDiff ℝ 2 F)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hOpt : IsLocallyEfficient Set.univ F xStar)
    (hHess : ∀ j, (Optimization.hessianMatrix (fun y ↦ F y j) xStar).PosDef)
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) :
    Summable fun k ↦ ‖x k - xStar‖ ^ ν :=
  summable_norm_sub_rpow_of_isMBFGSSequence hseq hF2 hx_lim hOpt hHess hν.1

end RLinearConvergence

end Papers.arxiv_2307_08429
