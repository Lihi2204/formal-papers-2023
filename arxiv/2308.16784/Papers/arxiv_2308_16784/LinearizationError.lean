module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuigen Liu, Sebastian Reich, and Xin T. Tong, "Dropout ensemble Kalman inversion for high
dimensional inverse problems", arXiv:2308.16784, https://arxiv.org/abs/2308.16784 (published in
SIAM J. Numer. Anal., 2025, https://doi.org/10.1137/23m159860x). Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2308_16784.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2308_16784.MatrixAnalysis
import TauCeti.Analysis.Matrix.Trace.Rank

/-!
# Dimension-Free Linearization Error and Mean Stability for DEKI

Formalization of the dimension-free Gauss–Newton linearization error bound (Proposition 3.3 and
Appendix A.1), step-increment estimates (`eq:pfincrebound`), and the mean stability analysis
(Appendix A.5 / Lemma A.1, including a concrete counterexample without the `M`-Lipschitz
hypothesis on `H` and the repaired stability bound) from Shuigen Liu, Sebastian Reich, and
Xin T. Tong, *Dropout ensemble Kalman inversion for high dimensional inverse problems*
(`arXiv:2308.16784`, SIAM J. Numer. Anal., 2025).

## Main declarations

* **Vector Taylor remainder under bounded Hessian**:
  `Papers.arxiv_2308_16784.taylor_remainder_bound_of_hasBoundedHessian`.
* **Deviation-matrix factorizations and ridge-gain Lipschitz bound**:
  `Papers.arxiv_2308_16784.dropCovUZ_eq_devMatrix_mul_transpose`,
  `Papers.arxiv_2308_16784.dropCovZZ_eq_devMatrix_mul_transpose`,
  `Papers.arxiv_2308_16784.dekiMeanStep_eq_devMatrix_form`,
  `Papers.arxiv_2308_16784.gaussNewtonStep_eq_devMatrix_form`,
  `Papers.arxiv_2308_16784.l2_opNorm_ridgeGain_sub_le`,
  `Papers.arxiv_2308_16784.l2_opNorm_devMatrix_ensDev_sub_jacMatrix_mul_le`.
* **Dimension-free Gauss–Newton linearization error**:
  `Papers.arxiv_2308_16784.norm_dekiMeanStep_sub_gaussNewtonStep_le_sqrt`,
  `Papers.arxiv_2308_16784.norm_dekiMeanStep_sub_gaussNewtonStep_le`.
* **Step-increment bounds and mean stability**:
  `Papers.arxiv_2308_16784.norm_dekiMeanStep_sub_le_of_nonneg`,
  `Papers.arxiv_2308_16784.norm_dekiMeanStep_sub_le`,
  `Papers.arxiv_2308_16784.norm_gaussNewtonStep_sub_le_of_nonneg`,
  `Papers.arxiv_2308_16784.norm_gaussNewtonStep_sub_le`,
  `Papers.arxiv_2308_16784.not_lem_meanstab_without_lipschitz`,
  `Papers.arxiv_2308_16784.mean_stability`,
  `Papers.arxiv_2308_16784.norm_res_dekiMeanSeq_le`.

## Source correspondence

From `DEKI.tex` (`arXiv:2308.16784`):
* Section 3.3 (`\label{prop:LinearErr}`, lines 447–455) and Appendix A.1
  (`\label{app:linerr}`, lines 758–859):
  `taylor_remainder_bound_of_hasBoundedHessian`, `dekiMeanStep_eq_devMatrix_form`,
  `gaussNewtonStep_eq_devMatrix_form`, `l2_opNorm_ridgeGain_sub_le`,
  `l2_opNorm_devMatrix_ensDev_sub_jacMatrix_mul_le`,
  `norm_dekiMeanStep_sub_gaussNewtonStep_le_sqrt`, `norm_dekiMeanStep_sub_gaussNewtonStep_le`.
* Appendix A.2 (`\label{eq:pfincrebound}`, lines 938–953):
  `norm_gaussNewtonStep_sub_le_of_nonneg`, `norm_gaussNewtonStep_sub_le`.
* Appendix A.5 (`\label{lem:meanstab}`, lines 1168–1209):
  `norm_dekiMeanStep_sub_le_of_nonneg`, `norm_dekiMeanStep_sub_le`,
  `not_lem_meanstab_without_lipschitz`, `mean_stability`, `norm_res_dekiMeanSeq_le`.

## Formalization Notes

* Lemma A.1 (`\label{lem:meanstab}`, lines 1170–1175): the lemma statement claims
  `‖z - H (uBar_{n+1})‖ ≤ (1 + M * √(μ / 2)) * ‖z - H (uBar_n)‖` under the adaptive step size
  `h̃_n = μ * ‖C_n^{uu}‖⁻¹`, invoking on line 1202 that `H` is `M`-Lipschitz without stating this
  hypothesis (`M` in `\label{asm:main}` bounds only the truncated linearizations `H_n`, not `∇H`).
  `not_lem_meanstab_without_lipschitz` exhibits a smooth Tikhonov-regularized problem
  satisfying every standing assumption of `\label{asm:main}` and `0 < μ ≤ L⁻¹` on which the stated
  inequality fails, while `norm_dekiMeanStep_sub_le` proves the unconditional parameter
  increment bound and `mean_stability` proves the repaired residual bound under `M`-Lipschitz
  `H`.
-/

public section

namespace Papers.arxiv_2308_16784

noncomputable section

open Finset
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Vector Taylor Remainder under Bounded Hessian -/

section TaylorRemainder

/-- First-order Taylor remainder bound for a vector-valued map with uniformly bounded coordinate
Hessians: `‖H (u + v) - H u - fderiv ℝ H u v‖ ≤ (1 / 2) * Hbound * ‖v‖ ^ 2`. -/
theorem taylor_remainder_bound_of_hasBoundedHessian {d_u d_z : ℕ}
    {H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)} {Hbound : ℝ}
    (hHess : HasBoundedHessian H Hbound) (u v : EuclideanSpace ℝ (Fin d_u)) :
    ‖H (u + v) - H u - fderiv ℝ H u v‖ ≤ (1 / 2 : ℝ) * Hbound * ‖v‖ ^ 2 := by
  rcases hHess with ⟨hC2, hHpos, hHessBound⟩
  let Hs : Fin d_z → EuclideanSpace ℝ (Fin d_u) → ℝ := fun s x ↦ (H x).ofLp s
  have hHs_c2 : ∀ s : Fin d_z, ContDiff ℝ 2 (Hs s) := fun s ↦
    (EuclideanSpace.proj (𝕜 := ℝ) s).contDiff.comp hC2
  have hH_diff : Differentiable ℝ H := hC2.differentiable (by decide)
  have hHs_diff : ∀ s : Fin d_z, Differentiable ℝ (Hs s) := fun s ↦
    (hHs_c2 s).differentiable (by decide)
  have hDHs_diff : ∀ s : Fin d_z, Differentiable ℝ (fderiv ℝ (Hs s)) := fun s ↦
    ((hHs_c2 s).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hfderiv_coord : ∀ (x : EuclideanSpace ℝ (Fin d_u)) (s : Fin d_z),
      (fderiv ℝ H x v).ofLp s = fderiv ℝ (Hs s) x v := fun x s ↦ by
    have hcomp :=
      ((EuclideanSpace.proj (𝕜 := ℝ) s).hasFDerivAt.comp x (hH_diff x).hasFDerivAt).fderiv
    simpa only [Hs, Function.comp_def, ContinuousLinearMap.comp_apply,
      EuclideanSpace.coe_proj] using (DFunLike.congr_fun hcomp v).symm
  let W : EuclideanSpace ℝ (Fin d_z) := H (u + v) - H u - fderiv ℝ H u v
  let F : ℝ → ℝ := fun t ↦
    ∑ s : Fin d_z, W.ofLp s * (Hs s (u + t • v) - Hs s u - t * fderiv ℝ (Hs s) u v)
  let F1 : ℝ → ℝ := fun t ↦
    ∑ s : Fin d_z, W.ofLp s * (fderiv ℝ (Hs s) (u + t • v) v - fderiv ℝ (Hs s) u v)
  let F2 : ℝ → ℝ := fun t ↦
    ∑ s : Fin d_z, W.ofLp s * fderiv ℝ (fderiv ℝ (Hs s)) (u + t • v) v v
  have hline : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ u + r • v) v t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const v).const_add u
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F1 t) t := fun t ↦ by
    refine HasDerivAt.fun_sum fun s _ ↦ ?_
    have h1 : HasDerivAt (fun r : ℝ ↦ Hs s (u + r • v)) (fderiv ℝ (Hs s) (u + t • v) v) t := by
      simpa only [Function.comp_def] using
        (hHs_diff s (u + t • v)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h2 : HasDerivAt (fun r : ℝ ↦ r * fderiv ℝ (Hs s) u v) (fderiv ℝ (Hs s) u v) t := by
      simpa using (hasDerivAt_id t).mul_const (fderiv ℝ (Hs s) u v)
    exact ((h1.sub_const (Hs s u)).fun_sub h2).const_mul (W.ofLp s)
  have hF1_deriv : ∀ t : ℝ, HasDerivAt F1 (F2 t) t := fun t ↦ by
    refine HasDerivAt.fun_sum fun s _ ↦ ?_
    let ev : (EuclideanSpace ℝ (Fin d_u) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ v
    have h1 : HasDerivAt (fun r : ℝ ↦ fderiv ℝ (Hs s) (u + r • v) v)
        (fderiv ℝ (fderiv ℝ (Hs s)) (u + t • v) v v) t := by
      simpa only [ev, Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply] using
        (ev.hasFDerivAt.comp (u + t • v)
          (hDHs_diff s (u + t • v)).hasFDerivAt).comp_hasDerivAt t (hline t)
    exact (h1.sub_const (fderiv ℝ (Hs s) u v)).const_mul (W.ofLp s)
  let C : ℝ := ‖W‖ * Hbound * ‖v‖ ^ 2
  have hC_nonneg : 0 ≤ C := by positivity
  have hF2_le : ∀ t : ℝ, F2 t ≤ C := fun t ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun s : Fin d_z ↦ W.ofLp s)
      (fun s : Fin d_z ↦ fderiv ℝ (fderiv ℝ (Hs s)) (u + t • v) v v)
    have hWsq : ∑ s : Fin d_z, W.ofLp s ^ 2 = ‖W‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact sum_congr rfl fun s _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hD2sq : ∑ s : Fin d_z, (fderiv ℝ (fderiv ℝ (Hs s)) (u + t • v) v v) ^ 2 ≤
        Hbound ^ 2 * (‖v‖ ^ 2) ^ 2 := by
      have hterm : ∀ s : Fin d_z, (fderiv ℝ (fderiv ℝ (Hs s)) (u + t • v) v v) ^ 2 ≤
          ‖fderiv ℝ (fderiv ℝ (Hs s)) (u + t • v)‖ ^ 2 * (‖v‖ ^ 2) ^ 2 := fun s ↦ by
        let D2 := fderiv ℝ (fderiv ℝ (Hs s)) (u + t • v)
        have hb : |D2 v v| ≤ (‖D2‖ * ‖v‖ ^ 2) := by
          calc |D2 v v| = ‖D2 v v‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖D2 v‖ * ‖v‖ := (D2 v).le_opNorm v
            _ ≤ (‖D2‖ * ‖v‖) * ‖v‖ :=
                mul_le_mul_of_nonneg_right (D2.le_opNorm v) (norm_nonneg v)
            _ = ‖D2‖ * ‖v‖ ^ 2 := by ring
        have hsq := sq_le_sq.mpr (hb.trans_eq (abs_of_nonneg (by positivity)).symm)
        linarith [show (‖D2‖ * ‖v‖ ^ 2) ^ 2 = ‖D2‖ ^ 2 * (‖v‖ ^ 2) ^ 2 by ring]
      have hsum_le : ∑ s : Fin d_z, (fderiv ℝ (fderiv ℝ (Hs s)) (u + t • v) v v) ^ 2 ≤
          (∑ s : Fin d_z, ‖fderiv ℝ (fderiv ℝ (Hs s)) (u + t • v)‖ ^ 2) * (‖v‖ ^ 2) ^ 2 := by
        rw [sum_mul]
        exact sum_le_sum fun s _ ↦ hterm s
      have hHsq : ∑ s : Fin d_z, ‖fderiv ℝ (fderiv ℝ (Hs s)) (u + t • v)‖ ^ 2 ≤ Hbound ^ 2 := by
        have hsqrt := hHessBound (u + t • v)
        have hpos_sum : 0 ≤ ∑ s : Fin d_z, ‖fderiv ℝ (fderiv ℝ (Hs s)) (u + t • v)‖ ^ 2 :=
          sum_nonneg fun s _ ↦ sq_nonneg _
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
        rwa [Real.sq_sqrt hpos_sum] at hsq
      exact hsum_le.trans (mul_le_mul_of_nonneg_right hHsq (sq_nonneg _))
    have hF2sq : (F2 t) ^ 2 ≤ C ^ 2 := by
      calc (F2 t) ^ 2
          ≤ (∑ s : Fin d_z, W.ofLp s ^ 2) *
              (∑ s : Fin d_z, (fderiv ℝ (fderiv ℝ (Hs s)) (u + t • v) v v) ^ 2) := hcs
        _ ≤ ‖W‖ ^ 2 * (Hbound ^ 2 * (‖v‖ ^ 2) ^ 2) := by
            rw [hWsq]; exact mul_le_mul_of_nonneg_left hD2sq (sq_nonneg _)
        _ = C ^ 2 := by dsimp [C]; ring
    exact (le_abs_self _).trans ((sq_le_sq.mp hF2sq).trans_eq (abs_of_nonneg hC_nonneg))
  have hF1_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, F1 t ≤ C * t := by
    intro t ht
    have hmono : MonotoneOn (fun r : ℝ ↦ C * r - F1 r) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun r _ ↦ (((hasDerivAt_id r).const_mul C).fun_sub (hF1_deriv r)).continuousAt
          |>.continuousWithinAt)
        (fun r _ ↦ (((hasDerivAt_id r).const_mul C).fun_sub (hF1_deriv r)).differentiableAt
          |>.differentiableWithinAt)
        fun r _ ↦ ?_
      have hd : HasDerivAt (fun x : ℝ ↦ C * x - F1 x) (C - F2 r) r := by
        simpa using ((hasDerivAt_id r).const_mul C).fun_sub (hF1_deriv r)
      rw [hd.deriv]; linarith [hF2_le r]
    have h0 := hmono (Set.left_mem_Icc.mpr zero_le_one) ht ht.1
    simp only [F1, zero_smul, add_zero, sub_self, mul_zero, sum_const_zero] at h0
    linarith
  have hmono2 : MonotoneOn (fun r : ℝ ↦ (1 / 2 : ℝ) * C * r ^ 2 - F r) (Set.Icc 0 1) := by
    let Q : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * C * r ^ 2
    have hQ : ∀ r : ℝ, HasDerivAt Q (C * r) r := fun r ↦
      (((hasDerivAt_id r).pow 2).const_mul ((1 / 2 : ℝ) * C)).congr_deriv (by simp; ring)
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun r _ ↦ ((hQ r).fun_sub (hF_deriv r)).continuousAt.continuousWithinAt)
      (fun r _ ↦ ((hQ r).fun_sub (hF_deriv r)).differentiableAt.differentiableWithinAt)
      fun r hr ↦ ?_
    rw [((hQ r).fun_sub (hF_deriv r)).deriv]
    linarith [hF1_le r (interior_subset hr)]
  have h01 := hmono2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = ‖W‖ ^ 2 := by
    dsimp only [F]
    rw [EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun s _ ↦ ?_
    simp only [one_smul, one_mul, Real.norm_eq_abs, sq_abs]
    have hWs : W.ofLp s = Hs s (u + v) - Hs s u - fderiv ℝ (Hs s) u v := by
      simp [W, Hs, hfderiv_coord u s]
    rw [← hWs, sq]
  dsimp only at h01
  rw [hF0, hF1] at h01
  by_cases hW0 : ‖W‖ = 0
  · rw [hW0]; positivity
  · have hWpos : 0 < ‖W‖ := lt_of_le_of_ne (norm_nonneg W) (Ne.symm hW0)
    dsimp [C] at h01
    nlinarith

end TaylorRemainder

/-! ### 2. Deviation-Matrix Factorizations and Dimension-Free Linearization Error -/

section LinearizationError

private lemma dropCovUZ_eq {d_u d_z J : ℕ}
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (uBar : EuclideanSpace ℝ (Fin d_u)) (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    (ρ : Fin d_u → ℝ) :
    dropCovUZ H uBar τ ρ =
      empCov (fun j ↦ dropVec ρ (τ j)) (fun j ↦ ensDev (fun k ↦ H (dropEns uBar τ ρ k)) j) :=
  rfl

private lemma dropCovZZ_eq {d_u d_z J : ℕ}
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (uBar : EuclideanSpace ℝ (Fin d_u)) (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    (ρ : Fin d_u → ℝ) :
    dropCovZZ H uBar τ ρ =
      empCov (fun j ↦ ensDev (fun k ↦ H (dropEns uBar τ ρ k)) j)
        (fun j ↦ ensDev (fun k ↦ H (dropEns uBar τ ρ k)) j) :=
  rfl

private lemma dekiMeanStep_eq {d_u d_z J : ℕ}
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (z : EuclideanSpace ℝ (Fin d_z)) (hTilde : ℝ)
    (uBar : EuclideanSpace ℝ (Fin d_u)) (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    (ρ : Fin d_u → ℝ) :
    dekiMeanStep H z hTilde uBar τ ρ = uBar + WithLp.toLp 2
      ((hTilde • dropCovUZ H uBar τ ρ * (1 + hTilde • dropCovZZ H uBar τ ρ)⁻¹) *ᵥ
        (z - H uBar).ofLp) :=
  rfl

private lemma gaussNewtonStep_eq {d_u d_z J : ℕ}
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (z : EuclideanSpace ℝ (Fin d_z)) (hTilde : ℝ)
    (uBar : EuclideanSpace ℝ (Fin d_u)) (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    (ρ : Fin d_u → ℝ) :
    gaussNewtonStep H z hTilde uBar τ ρ = uBar + WithLp.toLp 2
      ((hTilde • dropCovUU τ ρ * (jacMatrix H uBar)ᵀ *
        (1 + hTilde • (jacMatrix H uBar * dropCovUU τ ρ * (jacMatrix H uBar)ᵀ))⁻¹) *ᵥ
        (z - H uBar).ofLp) :=
  rfl

/-- Factorization of the dropout parameter-data cross-covariance `dropCovUZ` into normalized
deviation matrices for `2 ≤ J`. -/
theorem dropCovUZ_eq_devMatrix_mul_transpose {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (uBar : EuclideanSpace ℝ (Fin d_u)) (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    (ρ : Fin d_u → ℝ) :
    dropCovUZ H uBar τ ρ =
      devMatrix (fun j ↦ dropVec ρ (τ j)) *
        (devMatrix (fun j ↦ ensDev (fun k ↦ H (dropEns uBar τ ρ k)) j))ᵀ := by
  rw [dropCovUZ_eq]
  exact empCov_eq_devMatrix_mul_transpose_right hJ _ _

/-- Factorization of the dropout data covariance `dropCovZZ` into normalized deviation matrices
for `2 ≤ J`. -/
theorem dropCovZZ_eq_devMatrix_mul_transpose {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (uBar : EuclideanSpace ℝ (Fin d_u)) (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    (ρ : Fin d_u → ℝ) :
    dropCovZZ H uBar τ ρ =
      devMatrix (fun j ↦ ensDev (fun k ↦ H (dropEns uBar τ ρ k)) j) *
        (devMatrix (fun j ↦ ensDev (fun k ↦ H (dropEns uBar τ ρ k)) j))ᵀ := by
  rw [dropCovZZ_eq]
  exact empCov_eq_devMatrix_mul_transpose hJ _

/-- Normalized deviation-matrix representation of `dekiMeanStep` for `2 ≤ J`. -/
theorem dekiMeanStep_eq_devMatrix_form {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (z : EuclideanSpace ℝ (Fin d_z)) (hTilde : ℝ)
    (uBar : EuclideanSpace ℝ (Fin d_u)) (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    (ρ : Fin d_u → ℝ) :
    let T := devMatrix (fun j ↦ dropVec ρ (τ j))
    let Y := devMatrix (fun j ↦ ensDev (fun k ↦ H (dropEns uBar τ ρ k)) j)
    dekiMeanStep H z hTilde uBar τ ρ =
      uBar + WithLp.toLp 2 ((hTilde • (T * Yᵀ) * (1 + hTilde • (Y * Yᵀ))⁻¹) *ᵥ
        (z - H uBar).ofLp) := by
  intro T Y
  rw [dekiMeanStep_eq, dropCovUZ_eq_devMatrix_mul_transpose hJ,
    dropCovZZ_eq_devMatrix_mul_transpose hJ]

/-- Normalized deviation-matrix representation of `gaussNewtonStep` for `2 ≤ J`. -/
theorem gaussNewtonStep_eq_devMatrix_form {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (z : EuclideanSpace ℝ (Fin d_z)) (hTilde : ℝ)
    (uBar : EuclideanSpace ℝ (Fin d_u)) (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    (ρ : Fin d_u → ℝ) :
    let T := devMatrix (fun j ↦ dropVec ρ (τ j))
    let Yhat := jacMatrix H uBar * T
    gaussNewtonStep H z hTilde uBar τ ρ =
      uBar + WithLp.toLp 2 ((hTilde • (T * Yhatᵀ) * (1 + hTilde • (Yhat * Yhatᵀ))⁻¹) *ᵥ
        (z - H uBar).ofLp) := by
  intro T Yhat
  have hC : dropCovUU τ ρ = T * Tᵀ := by
    rw [dropCovUU_def, empCov_eq_devMatrix_mul_transpose hJ]
  have hCG : dropCovUU τ ρ * (jacMatrix H uBar)ᵀ = T * Yhatᵀ := by
    rw [hC, Matrix.mul_assoc, ← Matrix.transpose_mul]
  have hGCG : jacMatrix H uBar * dropCovUU τ ρ * (jacMatrix H uBar)ᵀ = Yhat * Yhatᵀ := by
    rw [hC]
    simp only [Yhat, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [gaussNewtonStep_eq, Matrix.smul_mul, hCG, hGCG]

/-- Operator-norm Lipschitz bound for the ridge-regularized gain map
`Z ↦ Zᵀ * (1 + hTilde • (Z * Zᵀ))⁻¹`: for any `A, B` and `0 ≤ hTilde`,
`‖Bᵀ * (1 + hTilde • (B * Bᵀ))⁻¹ - Aᵀ * (1 + hTilde • (A * Aᵀ))⁻¹‖ ≤ 2 * ‖B - A‖`. -/
theorem l2_opNorm_ridgeGain_sub_le {d_z J : ℕ} (A B : Matrix (Fin d_z) (Fin J) ℝ)
    {hTilde : ℝ} (hh : 0 ≤ hTilde) :
    ‖Bᵀ * (1 + hTilde • (B * Bᵀ))⁻¹ - Aᵀ * (1 + hTilde • (A * Aᵀ))⁻¹‖ ≤ 2 * ‖B - A‖ := by
  have hTnorm : ∀ X : Matrix (Fin d_z) (Fin J) ℝ, ‖Xᵀ‖ = ‖X‖ := fun X ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose X
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · simp only [zero_smul, add_zero, inv_one, Matrix.mul_one, ← Matrix.transpose_sub, hTnorm]
    linarith [norm_nonneg (B - A)]
  · let MA : Matrix (Fin d_z) (Fin d_z) ℝ := 1 + hTilde • (A * Aᵀ)
    let MB : Matrix (Fin d_z) (Fin d_z) ℝ := 1 + hTilde • (B * Bᵀ)
    have hAAt : (A * Aᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose A
    have hBBt : (B * Bᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose B
    have hBtB : (Bᵀ * B).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self B
    have hMA_unit : IsUnit MA := isUnit_one_add_smul_of_posSemidef hAAt hh_pos.le
    have hMB_unit : IsUnit MB := isUnit_one_add_smul_of_posSemidef hBBt hh_pos.le
    let _ : Invertible MA := hMA_unit.invertible
    let _ : Invertible MB := hMB_unit.invertible
    have hinv_diff : MB⁻¹ - MA⁻¹ =
        -(hTilde • (MB⁻¹ * (B * (B - A)ᵀ + (B - A) * Aᵀ) * MA⁻¹)) := by
      have hmid : MB * (MB⁻¹ - MA⁻¹) * MA = -(hTilde • (B * (B - A)ᵀ + (B - A) * Aᵀ)) := by
        have h1 : MB * (MB⁻¹ - MA⁻¹) * MA = MA - MB := by
          calc MB * (MB⁻¹ - MA⁻¹) * MA
              = (MB * MB⁻¹ - MB * MA⁻¹) * MA := by rw [Matrix.mul_sub]
            _ = (1 - MB * MA⁻¹) * MA := by rw [Matrix.mul_inv_of_invertible]
            _ = MA - MB * (MA⁻¹ * MA) := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
            _ = MA - MB := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]
        have h2 : B * (B - A)ᵀ + (B - A) * Aᵀ = B * Bᵀ - A * Aᵀ := by
          rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel]
        rw [h1, h2]
        dsimp [MA, MB]
        rw [add_sub_add_left_eq_sub, ← smul_sub, ← smul_neg, neg_sub]
      calc MB⁻¹ - MA⁻¹
          = MB⁻¹ * (MB * (MB⁻¹ - MA⁻¹) * MA) * MA⁻¹ := by
              simp only [Matrix.mul_assoc]
              rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, ← Matrix.mul_assoc,
                Matrix.inv_mul_of_invertible, Matrix.one_mul]
        _ = -(hTilde • (MB⁻¹ * (B * (B - A)ᵀ + (B - A) * Aᵀ) * MA⁻¹)) := by
              rw [hmid, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hsmw : 1 - hTilde • (Bᵀ * MB⁻¹ * B) = (1 + hTilde • (Bᵀ * B))⁻¹ := by
      simpa only [MB, Matrix.mul_one] using
        one_sub_transpose_kalmanGain_eq_inv (Matrix.PosDef.one (n := Fin J) (R := ℝ)).posSemidef
          B hh_pos.le
    have hident : Bᵀ * MB⁻¹ - Aᵀ * MA⁻¹ =
        (1 + hTilde • (Bᵀ * B))⁻¹ * (B - A)ᵀ * MA⁻¹ -
          hTilde • ((Bᵀ * MB⁻¹) * (B - A) * (Aᵀ * MA⁻¹)) := by
      have hsplit : Bᵀ * MB⁻¹ - Aᵀ * MA⁻¹ = (B - A)ᵀ * MA⁻¹ + Bᵀ * (MB⁻¹ - MA⁻¹) := by
        rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel']
      rw [hsplit, hinv_diff, Matrix.mul_neg, Matrix.mul_smul, ← sub_eq_add_neg, ← hsmw]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
        smul_add, Matrix.smul_mul, Matrix.mul_assoc, sub_add_eq_sub_sub]
    change ‖Bᵀ * MB⁻¹ - Aᵀ * MA⁻¹‖ ≤ 2 * ‖B - A‖
    rw [hident]
    have hterm1 : ‖(1 + hTilde • (Bᵀ * B))⁻¹ * (B - A)ᵀ * MA⁻¹‖ ≤ ‖B - A‖ := by
      have hL : ‖(1 + hTilde • (Bᵀ * B))⁻¹‖ ≤ 1 :=
        l2_opNorm_inv_one_add_posSemidef_le_one (hBtB.smul hh_pos.le)
      have hR : ‖MA⁻¹‖ ≤ 1 := l2_opNorm_inv_one_add_posSemidef_le_one (hAAt.smul hh_pos.le)
      calc ‖(1 + hTilde • (Bᵀ * B))⁻¹ * (B - A)ᵀ * MA⁻¹‖
          ≤ ‖(1 + hTilde • (Bᵀ * B))⁻¹‖ * ‖(B - A)ᵀ‖ * ‖MA⁻¹‖ :=
            (Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ 1 * ‖(B - A)ᵀ‖ * 1 := by gcongr
        _ = ‖B - A‖ := by rw [one_mul, mul_one, hTnorm]
    have hterm2 : ‖hTilde • ((Bᵀ * MB⁻¹) * (B - A) * (Aᵀ * MA⁻¹))‖ ≤ ‖B - A‖ := by
      have hLB : ‖Bᵀ * MB⁻¹‖ ≤ (Real.sqrt hTilde)⁻¹ :=
        l2_opNorm_transpose_mul_inv_one_add_le B hh_pos
      have hRA : ‖Aᵀ * MA⁻¹‖ ≤ (Real.sqrt hTilde)⁻¹ :=
        l2_opNorm_transpose_mul_inv_one_add_le A hh_pos
      have hprod : ‖(Bᵀ * MB⁻¹) * (B - A) * (Aᵀ * MA⁻¹)‖ ≤
          (Real.sqrt hTilde)⁻¹ * ‖B - A‖ * (Real.sqrt hTilde)⁻¹ := by
        calc ‖(Bᵀ * MB⁻¹) * (B - A) * (Aᵀ * MA⁻¹)‖
            ≤ ‖Bᵀ * MB⁻¹‖ * ‖B - A‖ * ‖Aᵀ * MA⁻¹‖ :=
              (Matrix.l2_opNorm_mul _ _).trans
                (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
          _ ≤ (Real.sqrt hTilde)⁻¹ * ‖B - A‖ * (Real.sqrt hTilde)⁻¹ := by gcongr
      rw [norm_smul, Real.norm_of_nonneg hh_pos.le]
      calc hTilde * ‖(Bᵀ * MB⁻¹) * (B - A) * (Aᵀ * MA⁻¹)‖
          ≤ hTilde * ((Real.sqrt hTilde)⁻¹ * ‖B - A‖ * (Real.sqrt hTilde)⁻¹) :=
            mul_le_mul_of_nonneg_left hprod hh_pos.le
        _ = hTilde * ((Real.sqrt hTilde)⁻¹ ^ 2) * ‖B - A‖ := by ring
        _ = ‖B - A‖ := by
            rw [inv_pow, Real.sq_sqrt hh_pos.le, mul_inv_cancel₀ hh_pos.ne', one_mul]
    exact (norm_sub_le _ _).trans (by linarith)

private lemma l2_opNorm_devMatrix_le_frobenius {d J : ℕ} (hJ : 2 ≤ J)
    (x : Fin J → EuclideanSpace ℝ (Fin d)) :
    ‖devMatrix x‖ ≤ (Real.sqrt ((J : ℝ) - 1))⁻¹ * Real.sqrt (∑ j : Fin J, ‖x j‖ ^ 2) := by
  have hJpos : (0 : ℝ) < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hact : (LinearEquiv.trans Matrix.toEuclideanLin LinearMap.toContinuousLinearMap)
      (devMatrix x) v = (Real.sqrt ((J : ℝ) - 1))⁻¹ • ∑ j : Fin J, v.ofLp j • x j := by
    ext s
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_sum, mul_comm, mul_left_comm]
  rw [hact, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have htri : ‖∑ j : Fin J, v.ofLp j • x j‖ ≤ ∑ j : Fin J, |v.ofLp j| * ‖x j‖ :=
    (norm_sum_le univ _).trans (sum_le_sum fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j : Fin J ↦ |v.ofLp j|)
    (fun j : Fin J ↦ ‖x j‖)
  have hvsq : ∑ j : Fin J, |v.ofLp j| ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs]
  rw [hvsq] at hcs
  have hsum_nonneg : 0 ≤ ∑ j : Fin J, |v.ofLp j| * ‖x j‖ := sum_nonneg fun j _ ↦ by positivity
  have hsqrt : ∑ j : Fin J, |v.ofLp j| * ‖x j‖ ≤
      Real.sqrt (∑ j : Fin J, ‖x j‖ ^ 2) * ‖v‖ := by
    have htarget_nonneg : 0 ≤ Real.sqrt (∑ j : Fin J, ‖x j‖ ^ 2) * ‖v‖ := by positivity
    rw [← Real.sqrt_sq hsum_nonneg, ← Real.sqrt_sq htarget_nonneg]
    refine Real.sqrt_le_sqrt (hcs.trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt (sum_nonneg fun j _ ↦ sq_nonneg _), mul_comm]
  exact htri.trans hsqrt

private lemma sum_norm_ensDev_sq_le {d J : ℕ} (hJ : 0 < J)
    (r : Fin J → EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin J, ‖ensDev r j‖ ^ 2 ≤ ∑ j : Fin J, ‖r j‖ ^ 2 := by
  have hdecomp : ∀ j : Fin J,
      ‖r j‖ ^ 2 = ‖ensDev r j‖ ^ 2 + 2 * ⟪ensDev r j, ensMean r⟫_ℝ + ‖ensMean r‖ ^ 2 := fun j ↦ by
    have hrj : r j = ensDev r j + ensMean r := by rw [ensDev_def, sub_add_cancel]
    rw [hrj, norm_add_sq_real]
  have hsum : ∑ j : Fin J, ‖r j‖ ^ 2 =
      ∑ j : Fin J, ‖ensDev r j‖ ^ 2 +
        2 * ⟪∑ j : Fin J, ensDev r j, ensMean r⟫_ℝ + (J : ℝ) * ‖ensMean r‖ ^ 2 := by
    simp_rw [hdecomp, sum_add_distrib, ← mul_sum, ← sum_inner, sum_const, card_fin, nsmul_eq_mul]
  rw [sum_ensDev_eq_zero hJ r, inner_zero_left, mul_zero, add_zero] at hsum
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) J) (sq_nonneg ‖ensMean r‖)]

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hsum_s : 0 ≤ ∑ i ∈ s, f i := sum_nonneg hfs
    rw [sum_insert ha, sum_insert ha]
    nlinarith [ih hfs, mul_nonneg hfa hsum_s]

private lemma mul_sqrt_eq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x * Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
  calc x * Real.sqrt x
      = x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
    _ = x ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add' hx (by norm_num)).symm
    _ = x ^ ((3 : ℝ) / 2) := by norm_num

/-- Dimension-free Frobenius and trace-rank bound on `‖Y_n - jacMatrix H uBar * T_n‖` under a
bounded Hessian and zero-sum deviations (`2 ≤ J`). -/
theorem l2_opNorm_devMatrix_ensDev_sub_jacMatrix_mul_le {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    {H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)} {Hbound : ℝ}
    (hHess : HasBoundedHessian H Hbound) (uBar : EuclideanSpace ℝ (Fin d_u))
    {τ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hτ : ∑ j : Fin J, τ j = 0)
    (ρ : Fin d_u → ℝ) :
    ‖devMatrix (fun j ↦ ensDev (fun k ↦ H (dropEns uBar τ ρ k)) j) -
        jacMatrix H uBar * devMatrix (fun j ↦ dropVec ρ (τ j))‖ ≤
      (1 / 2 : ℝ) * ((J : ℝ) - 1) ^ ((3 : ℝ) / 2) * Hbound * ‖dropCovUU τ ρ‖ := by
  have hJpos_nat : 0 < J := by omega
  have hJne : (J : ℝ) ≠ 0 := by positivity
  have hJsub_pos : (0 : ℝ) < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  have hHpos : 0 < Hbound := hHess.2.1
  let τTilde : Fin J → EuclideanSpace ℝ (Fin d_u) := fun j ↦ dropVec ρ (τ j)
  let r : Fin J → EuclideanSpace ℝ (Fin d_z) :=
    fun j ↦ H (uBar + τTilde j) - H uBar - fderiv ℝ H uBar (τTilde j)
  have hsum_τTilde : ∑ j : Fin J, τTilde j = 0 := sum_dropVec_eq_zero ρ hτ
  have hsum_lin : ∑ j : Fin J, fderiv ℝ H uBar (τTilde j) = 0 := by
    rw [← map_sum, hsum_τTilde, map_zero]
  have hmean_r : ensMean r = ensMean (fun k ↦ H (dropEns uBar τ ρ k)) - H uBar := by
    simp only [ensMean_def, r, dropEns_def, τTilde, sum_sub_distrib, hsum_lin, sub_zero,
      sum_const, card_fin]
    rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ J, smul_smul, inv_mul_cancel₀ hJne, one_smul]
  have hdiff_eq : devMatrix (fun j ↦ ensDev (fun k ↦ H (dropEns uBar τ ρ k)) j) -
      jacMatrix H uBar * devMatrix τTilde = devMatrix (fun j ↦ ensDev r j) := by
    ext s j
    have hmul : (jacMatrix H uBar * devMatrix τTilde) s j =
        (Real.sqrt ((J : ℝ) - 1))⁻¹ * (fderiv ℝ H uBar (τTilde j)).ofLp s := by
      have hvec := congrFun (jacMatrix_mulVec H uBar (τTilde j)) s
      simp only [Matrix.mulVec, dotProduct] at hvec
      rw [Matrix.mul_apply, ← hvec, mul_sum]
      exact sum_congr rfl fun t _ ↦ by rw [devMatrix_apply]; ring
    rw [Matrix.sub_apply, hmul, devMatrix_apply, devMatrix_apply, ← mul_sub]
    congr 1
    have hens : ensDev r j =
        ensDev (fun k ↦ H (dropEns uBar τ ρ k)) j - fderiv ℝ H uBar (τTilde j) := by
      rw [ensDev_def, hmean_r, ensDev_def]
      simp only [r, dropEns_def, τTilde]
      abel
    simp [hens]
  change ‖devMatrix (fun j ↦ ensDev (fun k ↦ H (dropEns uBar τ ρ k)) j) -
      jacMatrix H uBar * devMatrix τTilde‖ ≤ _
  rw [hdiff_eq]
  have hrem : ∀ j : Fin J, ‖r j‖ ≤ (1 / 2 : ℝ) * Hbound * ‖τTilde j‖ ^ 2 := fun j ↦
    taylor_remainder_bound_of_hasBoundedHessian hHess uBar (τTilde j)
  have hsum_r_sq : ∑ j : Fin J, ‖r j‖ ^ 2 ≤
      ((1 / 2 : ℝ) * Hbound * ∑ j : Fin J, ‖τTilde j‖ ^ 2) ^ 2 := by
    have h1 : ∑ j : Fin J, ‖r j‖ ^ 2 ≤
        ((1 / 2 : ℝ) * Hbound) ^ 2 * ∑ j : Fin J, (‖τTilde j‖ ^ 2) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun j _ ↦ ?_
      have hj := pow_le_pow_left₀ (norm_nonneg _) (hrem j) 2
      linarith [show ((1 / 2 : ℝ) * Hbound * ‖τTilde j‖ ^ 2) ^ 2 =
        ((1 / 2 : ℝ) * Hbound) ^ 2 * (‖τTilde j‖ ^ 2) ^ 2 by ring]
    have h2 := sum_sq_le_sq_sum_of_nonneg univ (f := fun j : Fin J ↦ ‖τTilde j‖ ^ 2)
      fun j _ ↦ sq_nonneg _
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (mul_pow _ _ 2).symm)
  have hsqrt_r : Real.sqrt (∑ j : Fin J, ‖ensDev r j‖ ^ 2) ≤
      (1 / 2 : ℝ) * Hbound * ∑ j : Fin J, ‖τTilde j‖ ^ 2 := by
    have htarget_nonneg : 0 ≤ (1 / 2 : ℝ) * Hbound * ∑ j : Fin J, ‖τTilde j‖ ^ 2 :=
      mul_nonneg (by positivity) (sum_nonneg fun j _ ↦ sq_nonneg _)
    rw [← Real.sqrt_sq htarget_nonneg]
    exact Real.sqrt_le_sqrt ((sum_norm_ensDev_sq_le hJpos_nat r).trans hsum_r_sq)
  have hsum_eq_trace : ∑ j : Fin J, ‖τTilde j‖ ^ 2 = ((J : ℝ) - 1) * (dropCovUU τ ρ).trace := by
    rw [dropCovUU_def, trace_empCov_self τTilde, ← mul_assoc, mul_inv_cancel₀ hJsub_pos.ne',
      one_mul]
  have htrace_le : (dropCovUU τ ρ).trace ≤ ((J : ℝ) - 1) * ‖dropCovUU τ ρ‖ := by
    have h1 : (dropCovUU τ ρ).trace ≤ ‖(dropCovUU τ ρ).trace‖ := by
      rw [Real.norm_eq_abs]; exact le_abs_self _
    have h2 := Matrix.norm_trace_le_rank_mul_l2_opNorm (dropCovUU τ ρ)
    have hrank : ((dropCovUU τ ρ).rank : ℝ) ≤ (J : ℝ) - 1 := by
      have hr : ((dropCovUU τ ρ).rank : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := by
        exact_mod_cast rank_dropCovUU_le hJ ρ hτ
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at hr
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hrank (norm_nonneg _)))
  calc ‖devMatrix (fun j ↦ ensDev r j)‖
      ≤ (Real.sqrt ((J : ℝ) - 1))⁻¹ * Real.sqrt (∑ j : Fin J, ‖ensDev r j‖ ^ 2) :=
        l2_opNorm_devMatrix_le_frobenius hJ _
    _ ≤ (Real.sqrt ((J : ℝ) - 1))⁻¹ * ((1 / 2 : ℝ) * Hbound * ∑ j : Fin J, ‖τTilde j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsqrt_r (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (1 / 2 : ℝ) * Real.sqrt ((J : ℝ) - 1) * Hbound * (dropCovUU τ ρ).trace := by
        rw [hsum_eq_trace]
        have hsqrt_ne : Real.sqrt ((J : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hJsub_pos).ne'
        field_simp [hsqrt_ne]
        rw [Real.sq_sqrt hJsub_pos.le]
    _ ≤ (1 / 2 : ℝ) * Real.sqrt ((J : ℝ) - 1) * Hbound * (((J : ℝ) - 1) * ‖dropCovUU τ ρ‖) :=
        mul_le_mul_of_nonneg_left htrace_le (by positivity)
    _ = (1 / 2 : ℝ) * (((J : ℝ) - 1) * Real.sqrt ((J : ℝ) - 1)) * Hbound * ‖dropCovUU τ ρ‖ := by
        ring
    _ = (1 / 2 : ℝ) * ((J : ℝ) - 1) ^ ((3 : ℝ) / 2) * Hbound * ‖dropCovUU τ ρ‖ := by
        rw [mul_sqrt_eq_rpow_three_halves hJsub_pos.le]

/-- Dimension-free Gauss–Newton linearization error bound in algebraic `Real.sqrt` form: for
`2 ≤ J`, `0 ≤ hTilde`, `HasBoundedHessian H Hbound`, and zero-sum deviations `τ`,
`‖dekiMeanStep - gaussNewtonStep‖` is bounded by
`(J - 1) * √(J - 1) * Hbound * hTilde * (‖dropCovUU τ ρ‖ * √‖dropCovUU τ ρ‖) * ‖z - H uBar‖`. -/
theorem norm_dekiMeanStep_sub_gaussNewtonStep_le_sqrt {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    {H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)}
    (z : EuclideanSpace ℝ (Fin d_z)) {hTilde Hbound : ℝ} (hh : 0 ≤ hTilde)
    (hHess : HasBoundedHessian H Hbound) (uBar : EuclideanSpace ℝ (Fin d_u))
    {τ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hτ : ∑ j : Fin J, τ j = 0)
    (ρ : Fin d_u → ℝ) :
    ‖dekiMeanStep H z hTilde uBar τ ρ - gaussNewtonStep H z hTilde uBar τ ρ‖ ≤
      ((J : ℝ) - 1) * Real.sqrt ((J : ℝ) - 1) * Hbound * hTilde *
        (‖dropCovUU τ ρ‖ * Real.sqrt ‖dropCovUU τ ρ‖) * ‖z - H uBar‖ := by
  have hJsub_pos : (0 : ℝ) < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  let T := devMatrix (fun j ↦ dropVec ρ (τ j))
  let Y := devMatrix (fun j ↦ ensDev (fun k ↦ H (dropEns uBar τ ρ k)) j)
  let Yhat := jacMatrix H uBar * T
  let S0 : Matrix (Fin J) (Fin d_z) ℝ := Yᵀ * (1 + hTilde • (Y * Yᵀ))⁻¹
  let S1 : Matrix (Fin J) (Fin d_z) ℝ := Yhatᵀ * (1 + hTilde • (Yhat * Yhatᵀ))⁻¹
  have hdiff : dekiMeanStep H z hTilde uBar τ ρ - gaussNewtonStep H z hTilde uBar τ ρ =
      WithLp.toLp 2 ((hTilde • (T * (S0 - S1))) *ᵥ (z - H uBar).ofLp) := by
    rw [dekiMeanStep_eq_devMatrix_form hJ, gaussNewtonStep_eq_devMatrix_form hJ]
    change (uBar + WithLp.toLp 2 ((hTilde • (T * Yᵀ) * (1 + hTilde • (Y * Yᵀ))⁻¹) *ᵥ
        (z - H uBar).ofLp)) -
      (uBar + WithLp.toLp 2 ((hTilde • (T * Yhatᵀ) * (1 + hTilde • (Yhat * Yhatᵀ))⁻¹) *ᵥ
        (z - H uBar).ofLp)) = _
    rw [add_sub_add_left_eq_sub]
    have hmat : hTilde • (T * Yᵀ) * (1 + hTilde • (Y * Yᵀ))⁻¹ -
        hTilde • (T * Yhatᵀ) * (1 + hTilde • (Yhat * Yhatᵀ))⁻¹ =
        hTilde • (T * (S0 - S1)) := by
      simp only [S0, S1, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_assoc, smul_sub]
    ext s
    rw [PiLp.sub_apply, ← Pi.sub_apply, ← Matrix.sub_mulVec, hmat]
  have hTnorm : ‖T‖ = Real.sqrt ‖dropCovUU τ ρ‖ := by
    have hsq : ‖T‖ ^ 2 = ‖dropCovUU τ ρ‖ := by
      rw [dropCovUU_def]
      exact l2_opNorm_devMatrix_sq hJ _
    rw [← hsq, Real.sqrt_sq (norm_nonneg T)]
  have hSdiff : ‖S0 - S1‖ ≤
      ((J : ℝ) - 1) * Real.sqrt ((J : ℝ) - 1) * Hbound * ‖dropCovUU τ ρ‖ := by
    calc ‖S0 - S1‖
        ≤ 2 * ‖Y - Yhat‖ := l2_opNorm_ridgeGain_sub_le Yhat Y hh
      _ ≤ 2 * ((1 / 2 : ℝ) * ((J : ℝ) - 1) ^ ((3 : ℝ) / 2) * Hbound * ‖dropCovUU τ ρ‖) :=
          mul_le_mul_of_nonneg_left
            (l2_opNorm_devMatrix_ensDev_sub_jacMatrix_mul_le hJ hHess uBar hτ ρ) (by norm_num)
      _ = ((J : ℝ) - 1) * Real.sqrt ((J : ℝ) - 1) * Hbound * ‖dropCovUU τ ρ‖ := by
          rw [← mul_sqrt_eq_rpow_three_halves hJsub_pos.le]; ring
  rw [hdiff]
  calc ‖WithLp.toLp 2 ((hTilde • (T * (S0 - S1))) *ᵥ (z - H uBar).ofLp)‖
      ≤ ‖hTilde • (T * (S0 - S1))‖ * ‖z - H uBar‖ :=
        Matrix.l2_opNorm_mulVec (hTilde • (T * (S0 - S1))) (z - H uBar)
    _ ≤ (hTilde * (‖T‖ * ‖S0 - S1‖)) * ‖z - H uBar‖ := by
        rw [norm_smul, Real.norm_of_nonneg hh]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul T (S0 - S1)) hh) (norm_nonneg _)
    _ ≤ (hTilde * (Real.sqrt ‖dropCovUU τ ρ‖ *
          (((J : ℝ) - 1) * Real.sqrt ((J : ℝ) - 1) * Hbound * ‖dropCovUU τ ρ‖))) *
          ‖z - H uBar‖ := by
        rw [hTnorm]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hSdiff (Real.sqrt_nonneg _)) hh) (norm_nonneg _)
    _ = ((J : ℝ) - 1) * Real.sqrt ((J : ℝ) - 1) * Hbound * hTilde *
          (‖dropCovUU τ ρ‖ * Real.sqrt ‖dropCovUU τ ρ‖) * ‖z - H uBar‖ := by ring

/-- Dimension-free Gauss–Newton linearization error bound: for `2 ≤ J`, `0 ≤ hTilde`,
`HasBoundedHessian H Hbound`, and zero-sum deviations `τ`,
`‖dekiMeanStep H z hTilde uBar τ ρ - gaussNewtonStep H z hTilde uBar τ ρ‖` is at most
`(J - 1) ^ (3 / 2) * Hbound * hTilde * ‖dropCovUU τ ρ‖ ^ (3 / 2) * ‖z - H uBar‖`. -/
theorem norm_dekiMeanStep_sub_gaussNewtonStep_le {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    {H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)}
    (z : EuclideanSpace ℝ (Fin d_z)) {hTilde Hbound : ℝ} (hh : 0 ≤ hTilde)
    (hHess : HasBoundedHessian H Hbound) (uBar : EuclideanSpace ℝ (Fin d_u))
    {τ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hτ : ∑ j : Fin J, τ j = 0)
    (ρ : Fin d_u → ℝ) :
    ‖dekiMeanStep H z hTilde uBar τ ρ - gaussNewtonStep H z hTilde uBar τ ρ‖ ≤
      ((J : ℝ) - 1) ^ ((3 : ℝ) / 2) * Hbound * hTilde *
        ‖dropCovUU τ ρ‖ ^ ((3 : ℝ) / 2) * ‖z - H uBar‖ := by
  have hJsub_pos : (0 : ℝ) < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  rw [← mul_sqrt_eq_rpow_three_halves hJsub_pos.le,
    ← mul_sqrt_eq_rpow_three_halves (norm_nonneg (dropCovUU τ ρ))]
  exact norm_dekiMeanStep_sub_gaussNewtonStep_le_sqrt hJ z hh hHess uBar hτ ρ

end LinearizationError

/-! ### 3. Step-Increment Bounds, Stability Counterexample, and Repaired Mean Stability -/

section Stability

private lemma norm_kalmanIncrement_le {d_u d_z J : ℕ} (T : Matrix (Fin d_u) (Fin J) ℝ)
    (Z : Matrix (Fin d_z) (Fin J) ℝ) (r : EuclideanSpace ℝ (Fin d_z))
    {hTilde : ℝ} (hh : 0 ≤ hTilde) :
    ‖WithLp.toLp 2 ((hTilde • (T * Zᵀ) * (1 + hTilde • (Z * Zᵀ))⁻¹) *ᵥ r.ofLp)‖ ≤
      Real.sqrt (hTilde * ‖T‖ ^ 2 / 4) * ‖r‖ := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · simp
  · let W : Matrix (Fin J) (Fin d_z) ℝ := Zᵀ * (1 + hTilde • (Z * Zᵀ))⁻¹
    have hZZt : (Z * Zᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose Z
    have hinv_symm : ((1 + hTilde • (Z * Zᵀ))⁻¹)ᵀ = (1 + hTilde • (Z * Zᵀ))⁻¹ :=
      (posDef_one_add_smul_of_posSemidef hZZt hh_pos.le).inv.isHermitian.eq
    have hWtW : Wᴴ * W =
        (1 + hTilde • (Z * Zᵀ))⁻¹ * (Z * Zᵀ) * (1 + hTilde • (Z * Zᵀ))⁻¹ := by
      simp only [W, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose, hinv_symm, Matrix.mul_assoc]
    have hWsq : ‖W‖ ^ 2 ≤ (4 * hTilde)⁻¹ := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self W, hWtW]
      exact l2_opNorm_inv_one_add_mul_transpose_mul_inv_le Z hh_pos
    have hgain_sq : ‖hTilde • (T * W)‖ ^ 2 ≤ hTilde * ‖T‖ ^ 2 / 4 := by
      have h1 : ‖hTilde • (T * W)‖ ≤ hTilde * (‖T‖ * ‖W‖) := by
        rw [norm_smul, Real.norm_of_nonneg hh_pos.le]
        exact mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul T W) hh_pos.le
      calc ‖hTilde • (T * W)‖ ^ 2
          ≤ (hTilde * (‖T‖ * ‖W‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = hTilde ^ 2 * ‖T‖ ^ 2 * ‖W‖ ^ 2 := by ring
        _ ≤ hTilde ^ 2 * ‖T‖ ^ 2 * (4 * hTilde)⁻¹ :=
            mul_le_mul_of_nonneg_left hWsq (by positivity)
        _ = hTilde * ‖T‖ ^ 2 / 4 := by
            field_simp [hh_pos.ne']
    have hgain : ‖hTilde • (T * W)‖ ≤ Real.sqrt (hTilde * ‖T‖ ^ 2 / 4) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hgain_sq
    have hmat : hTilde • (T * Zᵀ) * (1 + hTilde • (Z * Zᵀ))⁻¹ = hTilde • (T * W) := by
      simp only [W, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hmat]
    exact (Matrix.l2_opNorm_mulVec _ r).trans (mul_le_mul_of_nonneg_right hgain (norm_nonneg r))

/-- General step-increment bound for `dekiMeanStep` (`2 ≤ J`, `0 ≤ hTilde`):
`‖dekiMeanStep H z hTilde uBar τ ρ - uBar‖ ≤ √(hTilde * ‖dropCovUU τ ρ‖ / 2) * ‖z - H uBar‖`. -/
theorem norm_dekiMeanStep_sub_le_of_nonneg {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (z : EuclideanSpace ℝ (Fin d_z)) {hTilde : ℝ} (hh : 0 ≤ hTilde)
    (uBar : EuclideanSpace ℝ (Fin d_u)) (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    (ρ : Fin d_u → ℝ) :
    ‖dekiMeanStep H z hTilde uBar τ ρ - uBar‖ ≤
      Real.sqrt (hTilde * ‖dropCovUU τ ρ‖ / 2) * ‖z - H uBar‖ := by
  let T := devMatrix (fun j ↦ dropVec ρ (τ j))
  let Y := devMatrix (fun j ↦ ensDev (fun k ↦ H (dropEns uBar τ ρ k)) j)
  rw [dekiMeanStep_eq_devMatrix_form hJ, add_sub_cancel_left]
  have hTsq : ‖T‖ ^ 2 = ‖dropCovUU τ ρ‖ := by
    rw [dropCovUU_def]; exact l2_opNorm_devMatrix_sq hJ _
  refine (norm_kalmanIncrement_le T Y (z - H uBar) hh).trans ?_
  rw [hTsq]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg _)
  have hprod : 0 ≤ hTilde * ‖dropCovUU τ ρ‖ := mul_nonneg hh (norm_nonneg _)
  linarith

/-- Adaptive-stepsize parameter increment bound for `dekiMeanStep` (`2 ≤ J`, `0 ≤ μ`, and
`|ρ s| ≤ 1`):
`‖dekiMeanStep H z (μ * ‖empCov τ τ‖⁻¹) uBar τ ρ - uBar‖ ≤ √(μ / 2) * ‖z - H uBar‖`. -/
theorem norm_dekiMeanStep_sub_le {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (z : EuclideanSpace ℝ (Fin d_z)) {μ : ℝ} (hμ : 0 ≤ μ)
    (uBar : EuclideanSpace ℝ (Fin d_u)) (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    {ρ : Fin d_u → ℝ} (hρ : ∀ s : Fin d_u, |ρ s| ≤ 1) :
    ‖dekiMeanStep H z (μ * ‖empCov τ τ‖⁻¹) uBar τ ρ - uBar‖ ≤
      Real.sqrt (μ / 2) * ‖z - H uBar‖ := by
  have hh : 0 ≤ μ * ‖empCov τ τ‖⁻¹ := mul_nonneg hμ (inv_nonneg.mpr (norm_nonneg _))
  refine (norm_dekiMeanStep_sub_le_of_nonneg hJ H z hh uBar τ ρ).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg _)
  have hdrop : (μ * ‖empCov τ τ‖⁻¹) * ‖dropCovUU τ ρ‖ ≤ μ := by
    by_cases hC0 : ‖empCov τ τ‖ = 0
    · rw [hC0, inv_zero, mul_zero, zero_mul]; exact hμ
    · calc (μ * ‖empCov τ τ‖⁻¹) * ‖dropCovUU τ ρ‖
          ≤ (μ * ‖empCov τ τ‖⁻¹) * ‖empCov τ τ‖ :=
            mul_le_mul_of_nonneg_left (l2_opNorm_dropCovUU_le τ hρ) hh
        _ = μ := by rw [mul_assoc, inv_mul_cancel₀ hC0, mul_one]
  linarith

/-- General step-increment bound for `gaussNewtonStep` (`2 ≤ J`, `0 ≤ hTilde`):
`‖gaussNewtonStep H z hTilde uBar τ ρ - uBar‖ ≤ √(hTilde * ‖dropCovUU τ ρ‖) * ‖z - H uBar‖`. -/
theorem norm_gaussNewtonStep_sub_le_of_nonneg {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (z : EuclideanSpace ℝ (Fin d_z)) {hTilde : ℝ} (hh : 0 ≤ hTilde)
    (uBar : EuclideanSpace ℝ (Fin d_u)) (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    (ρ : Fin d_u → ℝ) :
    ‖gaussNewtonStep H z hTilde uBar τ ρ - uBar‖ ≤
      Real.sqrt (hTilde * ‖dropCovUU τ ρ‖) * ‖z - H uBar‖ := by
  let T := devMatrix (fun j ↦ dropVec ρ (τ j))
  let Yhat := jacMatrix H uBar * T
  rw [gaussNewtonStep_eq_devMatrix_form hJ, add_sub_cancel_left]
  have hTsq : ‖T‖ ^ 2 = ‖dropCovUU τ ρ‖ := by
    rw [dropCovUU_def]; exact l2_opNorm_devMatrix_sq hJ _
  refine (norm_kalmanIncrement_le T Yhat (z - H uBar) hh).trans ?_
  rw [hTsq]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg _)
  have hprod : 0 ≤ hTilde * ‖dropCovUU τ ρ‖ := mul_nonneg hh (norm_nonneg _)
  linarith

/-- Adaptive-stepsize parameter increment bound for `gaussNewtonStep` (`2 ≤ J`, `0 ≤ μ`, and
`|ρ s| ≤ 1`):
`‖gaussNewtonStep H z (μ * ‖empCov τ τ‖⁻¹) uBar τ ρ - uBar‖ ≤ √μ * ‖z - H uBar‖`. -/
theorem norm_gaussNewtonStep_sub_le {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (z : EuclideanSpace ℝ (Fin d_z)) {μ : ℝ} (hμ : 0 ≤ μ)
    (uBar : EuclideanSpace ℝ (Fin d_u)) (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    {ρ : Fin d_u → ℝ} (hρ : ∀ s : Fin d_u, |ρ s| ≤ 1) :
    ‖gaussNewtonStep H z (μ * ‖empCov τ τ‖⁻¹) uBar τ ρ - uBar‖ ≤
      Real.sqrt μ * ‖z - H uBar‖ := by
  have hh : 0 ≤ μ * ‖empCov τ τ‖⁻¹ := mul_nonneg hμ (inv_nonneg.mpr (norm_nonneg _))
  refine (norm_gaussNewtonStep_sub_le_of_nonneg hJ H z hh uBar τ ρ).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg _)
  by_cases hC0 : ‖empCov τ τ‖ = 0
  · rw [hC0, inv_zero, mul_zero, zero_mul]; exact hμ
  · calc (μ * ‖empCov τ τ‖⁻¹) * ‖dropCovUU τ ρ‖
        ≤ (μ * ‖empCov τ τ‖⁻¹) * ‖empCov τ τ‖ :=
          mul_le_mul_of_nonneg_left (l2_opNorm_dropCovUU_le τ hρ) hh
      _ = μ := by rw [mul_assoc, inv_mul_cancel₀ hC0, mul_one]

/-- Repaired residual stability bound for `dekiMeanStep`: if `2 ≤ J`, `0 ≤ μ`, `0 ≤ M`, `H` is
`M`-Lipschitz, and `|ρ s| ≤ 1`, then
`‖z - H (dekiMeanStep H z (μ * ‖empCov τ τ‖⁻¹) uBar τ ρ)‖ ≤ (1 + M * √(μ / 2)) * ‖z - H uBar‖`. -/
theorem mean_stability {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    {H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)}
    (z : EuclideanSpace ℝ (Fin d_z)) {μ M : ℝ} (hμ : 0 ≤ μ) (hM : 0 ≤ M)
    (hLip : ∀ u v : EuclideanSpace ℝ (Fin d_u), ‖H u - H v‖ ≤ M * ‖u - v‖)
    (uBar : EuclideanSpace ℝ (Fin d_u)) (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    {ρ : Fin d_u → ℝ} (hρ : ∀ s : Fin d_u, |ρ s| ≤ 1) :
    ‖z - H (dekiMeanStep H z (μ * ‖empCov τ τ‖⁻¹) uBar τ ρ)‖ ≤
      (1 + M * Real.sqrt (μ / 2)) * ‖z - H uBar‖ := by
  let uBar' := dekiMeanStep H z (μ * ‖empCov τ τ‖⁻¹) uBar τ ρ
  have hsplit : z - H uBar' = (z - H uBar) - (H uBar' - H uBar) := by abel
  calc ‖z - H uBar'‖
      ≤ ‖z - H uBar‖ + ‖H uBar' - H uBar‖ := hsplit ▸ norm_sub_le _ _
    _ ≤ ‖z - H uBar‖ + M * ‖uBar' - uBar‖ :=
        add_le_add_right (hLip uBar' uBar) _
    _ ≤ ‖z - H uBar‖ + M * (Real.sqrt (μ / 2) * ‖z - H uBar‖) :=
        add_le_add_right (mul_le_mul_of_nonneg_left
          (norm_dekiMeanStep_sub_le hJ H z hμ uBar τ hρ) hM) _
    _ = (1 + M * Real.sqrt (μ / 2)) * ‖z - H uBar‖ := by ring

/-- Multi-step residual stability bound for `dekiMeanSeq` under `M`-Lipschitz `H` and bounded
dropout masks `|ρ k s| ≤ 1` for `k < n`. -/
theorem norm_res_dekiMeanSeq_le {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    {H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)}
    (z : EuclideanSpace ℝ (Fin d_z)) (Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ)
    (θ : ℝ) {μ M : ℝ} (hμ : 0 ≤ μ) (hM : 0 ≤ M)
    (hLip : ∀ u v : EuclideanSpace ℝ (Fin d_u), ‖H u - H v‖ ≤ M * ‖u - v‖)
    (uBar₀ : EuclideanSpace ℝ (Fin d_u)) (τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u))
    {ρ : ℕ → Fin d_u → ℝ} {n : ℕ} (hρ : ∀ k < n, ∀ s : Fin d_u, |ρ k s| ≤ 1) :
    ‖z - H (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ρ n)‖ ≤
      (1 + M * Real.sqrt (μ / 2)) ^ n * ‖z - H uBar₀‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dekiMeanSeq_succ, pow_succ']
    have hstep := mean_stability hJ z hμ hM hLip (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ρ n)
      (dekiDevSeq Hlin θ τ₀ n) (hρ n (Nat.lt_succ_self n))
    have hprev := ih fun k hk ↦ hρ k (Nat.lt_succ_of_lt hk)
    calc ‖z - H (dekiMeanStep H z
            (μ * ‖empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)‖⁻¹)
            (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ρ n) (dekiDevSeq Hlin θ τ₀ n) (ρ n))‖
        ≤ (1 + M * Real.sqrt (μ / 2)) * ‖z - H (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ρ n)‖ := hstep
      _ ≤ (1 + M * Real.sqrt (μ / 2)) * ((1 + M * Real.sqrt (μ / 2)) ^ n * ‖z - H uBar₀‖) :=
          mul_le_mul_of_nonneg_left hprev (by positivity)
      _ = (1 + M * Real.sqrt (μ / 2)) * (1 + M * Real.sqrt (μ / 2)) ^ n * ‖z - H uBar₀‖ := by
          ring

end Stability

/-! ### 4. Counterexample to Mean Stability Without Lipschitzness of `H` -/

section Counterexample

private def ceForward (u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sin (u.ofLp 0), 2 * u.ofLp 0]

private def cePriorInvSqrt : Matrix (Fin 1) (Fin 1) ℝ :=
  (1 / 100 : ℝ) • 1

private def ceRegForward : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (2 + 1)) :=
  regForward ceForward cePriorInvSqrt

private def ceData : EuclideanSpace ℝ (Fin (2 + 1)) :=
  regData (d_u := 1) (WithLp.toLp 2 ![-2, 2 * Real.pi - 1 / 2])

private def ceHlin : ℕ → Matrix (Fin (2 + 1)) (Fin 1) ℝ :=
  fun _ ↦ Matrix.of ![![(0 : ℝ)], ![0], ![1 / 100]]

private lemma ceRegForward_apply_0 (u : EuclideanSpace ℝ (Fin 1)) :
    (ceRegForward u).ofLp 0 = Real.sin (u.ofLp 0) :=
  Fin.append_left ![Real.sin (u.ofLp 0), 2 * u.ofLp 0] (cePriorInvSqrt *ᵥ u.ofLp) (0 : Fin 2)

private lemma ceRegForward_apply_1 (u : EuclideanSpace ℝ (Fin 1)) :
    (ceRegForward u).ofLp 1 = 2 * u.ofLp 0 :=
  Fin.append_left ![Real.sin (u.ofLp 0), 2 * u.ofLp 0] (cePriorInvSqrt *ᵥ u.ofLp) (1 : Fin 2)

private lemma ceRegForward_apply_2 (u : EuclideanSpace ℝ (Fin 1)) :
    (ceRegForward u).ofLp 2 = (1 / 100 : ℝ) * u.ofLp 0 := by
  have h := Fin.append_right ![Real.sin (u.ofLp 0), 2 * u.ofLp 0] (cePriorInvSqrt *ᵥ u.ofLp)
    (0 : Fin 1)
  change Fin.append ![Real.sin (u.ofLp 0), 2 * u.ofLp 0] (cePriorInvSqrt *ᵥ u.ofLp) 2 = _ at h ⊢
  rw [h]
  simp [cePriorInvSqrt, Matrix.mulVec, dotProduct]

private lemma norm_fin1 (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u.ofLp 0| := by
  have hsq : ‖u‖ ^ 2 = |u.ofLp 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
  exact (sq_eq_sq₀ (norm_nonneg u) (abs_nonneg _)).mp hsq

private lemma clm_norm_le_of_fin1 {L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h1 : |L (EuclideanSpace.single 0 1)| ≤ B) : ‖L‖ ≤ B := by
  refine L.opNorm_le_bound hB fun v ↦ ?_
  have hv : v = v.ofLp 0 • EuclideanSpace.single 0 (1 : ℝ) := by
    ext i; fin_cases i; simp [EuclideanSpace.single]
  conv_lhs => rw [hv]
  rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, ← norm_fin1 v, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg v)

private lemma hasBoundedHessian_ceRegForward : HasBoundedHessian ceRegForward 1 := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let e3 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (2 + 1) ↦ ℝ)
  have hcont : ContDiff ℝ 2 ceRegForward := by
    have hcoord : ContDiff ℝ 2
        (fun u : EuclideanSpace ℝ (Fin 1) ↦ ((ceRegForward u).ofLp : Fin 3 → ℝ)) := by
      rw [contDiff_pi]
      intro i; fin_cases i
      · change ContDiff ℝ 2 (fun u ↦ (ceRegForward u).ofLp 0)
        have hfn : (fun u ↦ (ceRegForward u).ofLp 0) = Real.sin ∘ p0 := by
          ext u; exact ceRegForward_apply_0 u
        rw [hfn]; exact Real.contDiff_sin.comp p0.contDiff
      · change ContDiff ℝ 2 (fun u ↦ (ceRegForward u).ofLp 1)
        have hfn : (fun u ↦ (ceRegForward u).ofLp 1) = fun u ↦ 2 * p0 u := by
          ext u; exact ceRegForward_apply_1 u
        rw [hfn]; exact contDiff_const.mul p0.contDiff
      · change ContDiff ℝ 2 (fun u ↦ (ceRegForward u).ofLp 2)
        have hfn : (fun u ↦ (ceRegForward u).ofLp 2) = fun u ↦ (1 / 100 : ℝ) * p0 u := by
          ext u; exact ceRegForward_apply_2 u
        rw [hfn]; exact contDiff_const.mul p0.contDiff
    exact e3.symm.contDiff.comp hcoord
  refine ⟨hcont, zero_lt_one, fun u ↦ ?_⟩
  have hf0 : fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ (ceRegForward w).ofLp 0) v) u =
      (-Real.sin (p0 u)) • p0.smulRight p0 := by
    have hd1 : (fun v ↦ fderiv ℝ (fun w ↦ (ceRegForward w).ofLp 0) v) =
        fun v ↦ Real.cos (p0 v) • p0 := by
      ext v x
      have hfn : (fun w : EuclideanSpace ℝ (Fin 1) ↦ (ceRegForward w).ofLp 0) =
          Real.sin ∘ p0 := by ext w; exact ceRegForward_apply_0 w
      rw [hfn, ((Real.hasDerivAt_sin (p0 v)).comp_hasFDerivAt v p0.hasFDerivAt).fderiv]
    rw [hd1]
    have hd2 :=
      (((Real.hasDerivAt_cos (p0 u)).comp_hasFDerivAt u p0.hasFDerivAt).smul_const p0).fderiv
    have hfun : (fun y ↦ (Real.cos ∘ p0) y • p0) = fun v ↦ Real.cos (p0 v) • p0 := rfl
    rw [hfun] at hd2
    rw [hd2]
    ext v x
    simp [mul_assoc]
  have hf1 : fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ (ceRegForward w).ofLp 1) v) u = 0 := by
    have hd1 : (fun v ↦ fderiv ℝ (fun w ↦ (ceRegForward w).ofLp 1) v) =
        fun _ ↦ (2 : ℝ) • p0 := by
      ext v x
      have hfn : (fun w : EuclideanSpace ℝ (Fin 1) ↦ (ceRegForward w).ofLp 1) =
          ⇑((2 : ℝ) • p0) := by ext w; exact ceRegForward_apply_1 w
      rw [hfn, ((2 : ℝ) • p0).fderiv]
    rw [hd1]; exact (hasFDerivAt_const _ u).fderiv
  have hf2 : fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ (ceRegForward w).ofLp 2) v) u = 0 := by
    have hd1 : (fun v ↦ fderiv ℝ (fun w ↦ (ceRegForward w).ofLp 2) v) =
        fun _ ↦ (1 / 100 : ℝ) • p0 := by
      ext v x
      have hfn : (fun w : EuclideanSpace ℝ (Fin 1) ↦ (ceRegForward w).ofLp 2) =
          ⇑((1 / 100 : ℝ) • p0) := by ext w; exact ceRegForward_apply_2 w
      rw [hfn, ((1 / 100 : ℝ) • p0).fderiv]
    rw [hd1]; exact (hasFDerivAt_const _ u).fderiv
  have hnorm0 : ‖(-Real.sin (p0 u)) • p0.smulRight p0‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    refine clm_norm_le_of_fin1 (norm_nonneg v) ?_
    have hs1 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 1 := by
      simp [EuclideanSpace.single]
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, p0,
      EuclideanSpace.coe_proj, smul_eq_mul, hs1, mul_one]
    calc |-Real.sin (u.ofLp 0) * v.ofLp 0|
        = |Real.sin (u.ofLp 0)| * |v.ofLp 0| := by rw [abs_mul, abs_neg]
      _ ≤ 1 * ‖v‖ := by
          rw [norm_fin1 v]
          exact mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = ‖v‖ := one_mul _
  change Real.sqrt (∑ s : Fin 3,
      ‖fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ (ceRegForward w).ofLp s) v) u‖ ^ 2) ≤ 1
  rw [Fin.sum_univ_three, hf0, hf1, hf2, norm_zero]
  have hsq : ‖(-Real.sin (p0 u)) • p0.smulRight p0‖ ^ 2 + 0 ^ 2 + 0 ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg ((-Real.sin (p0 u)) • p0.smulRight p0)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one

private lemma hasBoundedLinearizations_ceHlin :
    HasBoundedLinearizations ceHlin (1 / 100) (1 / 50) := by
  refine ⟨by norm_num, by norm_num, fun n ↦ ?_⟩
  have hmul : (ceHlin n)ᵀ * ceHlin n = ((1 / 100 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    change ∑ k : Fin 3, (ceHlin n) k 0 * (ceHlin n) k 0 = _
    rw [Fin.sum_univ_three]
    simp [ceHlin]; norm_num
  rw [hmul]
  refine ⟨le_rfl, ?_⟩
  rw [Matrix.le_iff]
  have hsub : ((1 / 50 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
      ((1 / 100 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.diagonal ![(3 / 10000 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  rw [hsub]
  exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i; norm_num

private def ceScalarLoss (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((-2 - Real.sin t) ^ 2 + (2 * Real.pi - 1 / 2 - 2 * t) ^ 2 +
    ((1 / 100 : ℝ) * t) ^ 2)

private def ceScalarGrad (t : ℝ) : ℝ :=
  (2 + Real.sin t) * Real.cos t + 2 * (2 * t - (2 * Real.pi - 1 / 2)) + (1 / 10000 : ℝ) * t

private def ceScalarHess (t : ℝ) : ℝ :=
  Real.cos t ^ 2 - (2 + Real.sin t) * Real.sin t + 4 + 1 / 10000

private lemma ceData_apply_0 : ceData.ofLp 0 = -2 :=
  Fin.append_left ![-2, 2 * Real.pi - 1 / 2] (0 : Fin 1 → ℝ) (0 : Fin 2)

private lemma ceData_apply_1 : ceData.ofLp 1 = 2 * Real.pi - 1 / 2 :=
  Fin.append_left ![-2, 2 * Real.pi - 1 / 2] (0 : Fin 1 → ℝ) (1 : Fin 2)

private lemma ceData_apply_2 : ceData.ofLp 2 = 0 :=
  Fin.append_right ![-2, 2 * Real.pi - 1 / 2] (0 : Fin 1 → ℝ) (0 : Fin 1)

private lemma loss_ce_eq_scalar (u : EuclideanSpace ℝ (Fin 1)) :
    loss ceRegForward ceData u = ceScalarLoss (u.ofLp 0) := by
  rw [loss_def, EuclideanSpace.norm_sq_eq]
  change (1 / 2 : ℝ) * ∑ s : Fin 3, ‖(ceData - ceRegForward u).ofLp s‖ ^ 2 = _
  rw [Fin.sum_univ_three]
  simp only [PiLp.sub_apply, ceData_apply_0, ceData_apply_1, ceData_apply_2,
    ceRegForward_apply_0, ceRegForward_apply_1, ceRegForward_apply_2, zero_sub,
    Real.norm_eq_abs, sq_abs, ceScalarLoss]
  ring

private lemma hasDerivAt_ceScalarLoss (t : ℝ) :
    HasDerivAt ceScalarLoss (ceScalarGrad t) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (-2 - Real.sin x) ^ 2)
      (2 * (-2 - Real.sin t) * (-Real.cos t)) t := by
    simpa using (((hasDerivAt_const t (-2 : ℝ)).fun_sub (Real.hasDerivAt_sin t)).fun_pow 2)
  have h2 : HasDerivAt (fun x : ℝ ↦ (2 * Real.pi - 1 / 2 - 2 * x) ^ 2)
      (2 * (2 * Real.pi - 1 / 2 - 2 * t) * (-2)) t := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi - 1 / 2 - 2 * x) (-2) t := by
      simpa using (hasDerivAt_const t (2 * Real.pi - 1 / 2)).fun_sub
        ((hasDerivAt_id t).const_mul 2)
    simpa using hlin.fun_pow 2
  have h3 : HasDerivAt (fun x : ℝ ↦ ((1 / 100 : ℝ) * x) ^ 2)
      (2 * ((1 / 100 : ℝ) * t) * (1 / 100 : ℝ)) t := by
    simpa using (((hasDerivAt_id t).const_mul (1 / 100 : ℝ)).fun_pow 2)
  exact (((h1.fun_add h2).fun_add h3).const_mul (1 / 2 : ℝ)).congr_deriv
    (by dsimp [ceScalarGrad]; ring)

private lemma hasDerivAt_ceScalarGrad (t : ℝ) :
    HasDerivAt ceScalarGrad (ceScalarHess t) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (2 + Real.sin x) * Real.cos x)
      (Real.cos t * Real.cos t + (2 + Real.sin t) * (-Real.sin t)) t := by
    simpa using
      (((hasDerivAt_const t (2 : ℝ)).fun_add (Real.hasDerivAt_sin t)).fun_mul
        (Real.hasDerivAt_cos t))
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * (2 * x - (2 * Real.pi - 1 / 2))) 4 t := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x - (2 * Real.pi - 1 / 2)) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (2 * Real.pi - 1 / 2)
    exact (hlin.const_mul 2).congr_deriv (by ring)
  have h3 : HasDerivAt (fun x : ℝ ↦ (1 / 10000 : ℝ) * x) (1 / 10000 : ℝ) t := by
    simpa using (hasDerivAt_id t).const_mul (1 / 10000 : ℝ)
  exact (((h1.fun_add h2).fun_add h3)).congr_deriv (by dsimp [ceScalarHess]; ring)

private lemma ceScalarHess_bounds (t : ℝ) : 1 ≤ ceScalarHess t ∧ ceScalarHess t ≤ 8 := by
  dsimp [ceScalarHess]
  have hc : 0 ≤ Real.cos t ^ 2 ∧ Real.cos t ^ 2 ≤ 1 :=
    ⟨sq_nonneg _, by nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]⟩
  have hs1 : -1 ≤ Real.sin t := Real.neg_one_le_sin t
  have hs2 : Real.sin t ≤ 1 := Real.sin_le_one t
  have hssq : Real.sin t ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.cos t)]
  constructor <;> nlinarith

private lemma single_fin1_apply (c : ℝ) :
    (EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 1)).ofLp 0 = c := by
  simp [EuclideanSpace.single]

private lemma gradient_loss_ce (u : EuclideanSpace ℝ (Fin 1)) :
    gradient (loss ceRegForward ceData) u =
      EuclideanSpace.single 0 (ceScalarGrad (u.ofLp 0)) := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hloss_eq : loss ceRegForward ceData = ceScalarLoss ∘ p0 := by
    ext v; exact loss_ce_eq_scalar v
  have hfderiv : HasFDerivAt (loss ceRegForward ceData)
      (ceScalarGrad (u.ofLp 0) • p0) u := by
    rw [hloss_eq]
    exact (hasDerivAt_ceScalarLoss (p0 u)).comp_hasFDerivAt u p0.hasFDerivAt
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  convert hfderiv using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, p0, mul_comm]

private lemma isLSmooth_loss_ce : IsLSmooth (loss ceRegForward ceData) 8 := by
  have hdiff : Differentiable ℝ (loss ceRegForward ceData) := fun u ↦ by
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
    have hloss_eq : loss ceRegForward ceData = ceScalarLoss ∘ p0 := by
      ext v; exact loss_ce_eq_scalar v
    rw [hloss_eq]
    exact ((hasDerivAt_ceScalarLoss (p0 u)).differentiableAt).comp u p0.differentiableAt
  refine ⟨hdiff, by norm_num, fun u v ↦ ?_⟩
  rw [gradient_loss_ce u, gradient_loss_ce v, norm_fin1, norm_fin1]
  simp only [PiLp.sub_apply, single_fin1_apply]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
    (fun t _ ↦ (hasDerivAt_ceScalarGrad t).hasDerivWithinAt)
    (fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(ceScalarHess_bounds t).1], (ceScalarHess_bounds t).2⟩)
    convex_univ (Set.mem_univ (v.ofLp 0)) (Set.mem_univ (u.ofLp 0))
  simpa only [Real.norm_eq_abs] using hmvt

private lemma ceScalarLoss_strong_convex (t s : ℝ) :
    ceScalarLoss t + ceScalarGrad t * (s - t) + (1 / 2 : ℝ) * (s - t) ^ 2 ≤ ceScalarLoss s := by
  let d : ℝ := s - t
  let φ : ℝ → ℝ := fun r ↦ ceScalarLoss (t + r * d) - ceScalarLoss t -
    r * (ceScalarGrad t * d) - (1 / 2 : ℝ) * r ^ 2 * d ^ 2
  let φ' : ℝ → ℝ := fun r ↦ (ceScalarGrad (t + r * d) - ceScalarGrad t) * d - r * d ^ 2
  have hφ_deriv : ∀ r : ℝ, HasDerivAt φ (φ' r) r := fun r ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ t + x * d) d r := by
      simpa using ((hasDerivAt_id r).mul_const d).const_add t
    have h1 := (hasDerivAt_ceScalarLoss (t + r * d)).comp r hlin
    have h2 : HasDerivAt (fun x : ℝ ↦ x * (ceScalarGrad t * d)) (ceScalarGrad t * d) r := by
      simpa using (hasDerivAt_id r).mul_const (ceScalarGrad t * d)
    have h3 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 * d ^ 2) (r * d ^ 2) r :=
      ((((hasDerivAt_id r).fun_pow 2).const_mul (1 / 2 : ℝ)).mul_const (d ^ 2)).congr_deriv
        (by simp)
    exact (((h1.sub_const _).fun_sub h2).fun_sub h3).congr_deriv (by dsimp [φ']; ring)
  have hφ'_deriv : ∀ r : ℝ, HasDerivAt φ' ((ceScalarHess (t + r * d) - 1) * d ^ 2) r := fun r ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ t + x * d) d r := by
      simpa using ((hasDerivAt_id r).mul_const d).const_add t
    have h1 := (((hasDerivAt_ceScalarGrad (t + r * d)).comp r hlin).sub_const
      (ceScalarGrad t)).mul_const d
    have h2 : HasDerivAt (fun x : ℝ ↦ x * d ^ 2) (d ^ 2) r := by
      simpa using (hasDerivAt_id r).mul_const (d ^ 2)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hφ'_nonneg : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ' r := by
    intro r hr
    have hmono : MonotoneOn φ' (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun x _ ↦ (hφ'_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hφ'_deriv x).differentiableAt.differentiableWithinAt) fun x _ ↦ ?_
      rw [(hφ'_deriv x).deriv]
      exact mul_nonneg (sub_nonneg.mpr (ceScalarHess_bounds (t + x * d)).1) (sq_nonneg d)
    have h0 := hmono (Set.left_mem_Icc.mpr zero_le_one) hr hr.1
    simpa [φ'] using h0
  have hmono2 : MonotoneOn φ (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x _ ↦ (hφ_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hφ_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hφ_deriv x).deriv]
    exact hφ'_nonneg x (interior_subset hx)
  have h01 := hmono2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = ceScalarLoss s - ceScalarLoss t - ceScalarGrad t * (s - t) -
      (1 / 2 : ℝ) * (s - t) ^ 2 := by
    simp [φ, d, add_sub_cancel]
  rw [hφ0, hφ1] at h01
  linarith

private lemma exists_satisfiesPL_loss_ce :
    ∃ lMin : ℝ, SatisfiesPL (loss ceRegForward ceData) lMin 2 := by
  have hdiff : Differentiable ℝ ceScalarGrad := fun t ↦
    (hasDerivAt_ceScalarGrad t).differentiableAt
  have hcont : Continuous ceScalarGrad := hdiff.continuous
  have h0_le : 0 ≤ 2 * Real.pi := by positivity
  have hg0 : ceScalarGrad 0 ≤ 0 := by
    simp only [ceScalarGrad, Real.sin_zero, Real.cos_zero, mul_one, mul_zero, zero_sub, add_zero]
    linarith [Real.pi_gt_three]
  have hg2pi : 0 ≤ ceScalarGrad (2 * Real.pi) := by
    simp only [ceScalarGrad, Real.sin_two_pi, Real.cos_two_pi, mul_one, add_zero]
    nlinarith [Real.pi_gt_three]
  obtain ⟨tStar, _, htStar⟩ := intermediate_value_Icc h0_le hcont.continuousOn ⟨hg0, hg2pi⟩
  refine ⟨ceScalarLoss tStar, by norm_num, fun u ↦ ?_,
    ⟨EuclideanSpace.single 0 tStar, ?_⟩, fun u ↦ ?_⟩
  · rw [loss_ce_eq_scalar]
    have hsc := ceScalarLoss_strong_convex tStar (u.ofLp 0)
    rw [htStar, zero_mul, add_zero] at hsc
    linarith [sq_nonneg (u.ofLp 0 - tStar)]
  · rw [loss_ce_eq_scalar, single_fin1_apply]
  · rw [loss_ce_eq_scalar, gradient_loss_ce u, norm_fin1, single_fin1_apply, sq_abs]
    have hsc := ceScalarLoss_strong_convex (u.ofLp 0) tStar
    nlinarith [sq_nonneg ((tStar - u.ofLp 0) + ceScalarGrad (u.ofLp 0))]

/-- Counterexample showing that the residual stability bound
`‖z - H (dekiMeanStep H z (μ * ‖empCov τ₀ τ₀‖⁻¹) uBar₀ τ₀ ρ₀)‖ ≤ (1 + M * √(μ / 2)) * ‖z - H uBar₀‖`
fails without assuming that `H` itself is `M`-Lipschitz, even on a smooth Tikhonov-regularized
inverse problem (`H = regForward G C0InvSqrt`, `z = regData y`) satisfying every standing
regularity assumption (`HasBoundedHessian`, `HasBoundedLinearizations`, `IsLSmooth`,
`SatisfiesPL`), `0 < μ ≤ L⁻¹`, zero-sum deviations, and a `{0, 1}` dropout mask. -/
theorem not_lem_meanstab_without_lipschitz :
    ∃ (H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3))
      (z : EuclideanSpace ℝ (Fin 3))
      (Hlin : ℕ → Matrix (Fin 3) (Fin 1) ℝ)
      (uBar₀ : EuclideanSpace ℝ (Fin 1))
      (τ₀ : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (ρ₀ : Fin 1 → ℝ) (lMin : ℝ),
      (∃ (G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
        (C0InvSqrt : Matrix (Fin 1) (Fin 1) ℝ) (y : EuclideanSpace ℝ (Fin 2)),
        H = regForward G C0InvSqrt ∧ z = regData (d_u := 1) y) ∧
      HasBoundedHessian H 1 ∧
      HasBoundedLinearizations Hlin (1 / 100) (1 / 50) ∧
      IsLSmooth (loss H z) 8 ∧
      SatisfiesPL (loss H z) lMin 2 ∧
      ((0 : ℝ) < 1 / 8 ∧ (1 / 8 : ℝ) ≤ (8 : ℝ)⁻¹) ∧
      ∑ j : Fin 2, τ₀ j = 0 ∧
      empCov τ₀ τ₀ ≠ 0 ∧
      (∀ s : Fin 1, ρ₀ s = 0 ∨ ρ₀ s = 1) ∧
      ¬ (‖z - H (dekiMeanStep H z ((1 / 8 : ℝ) * ‖empCov τ₀ τ₀‖⁻¹) uBar₀ τ₀ ρ₀)‖ ≤
          (1 + (1 / 50 : ℝ) * Real.sqrt ((1 / 8 : ℝ) / 2)) * ‖z - H uBar₀‖) := by
  obtain ⟨lMin, hPL⟩ := exists_satisfiesPL_loss_ce
  let uBar₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 Real.pi
  let τ₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    ![EuclideanSpace.single 0 Real.pi, EuclideanSpace.single 0 (-Real.pi)]
  let ρ₀ : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨ceRegForward, ceData, ceHlin, uBar₀, τ₀, ρ₀, lMin,
    ⟨ceForward, cePriorInvSqrt, WithLp.toLp 2 ![-2, 2 * Real.pi - 1 / 2], rfl, rfl⟩,
    hasBoundedHessian_ceRegForward, hasBoundedLinearizations_ceHlin, isLSmooth_loss_ce, hPL,
    ⟨by norm_num, by norm_num⟩, ?_, ?_, fun _ ↦ Or.inr rfl, ?_⟩
  · ext i; fin_cases i
    simp [τ₀, Fin.sum_univ_two]
  · intro hzero
    have h00 := congrFun (congrFun hzero 0) 0
    simp only [empCov_apply, Fin.sum_univ_two, τ₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      single_fin1_apply, Matrix.zero_apply] at h00
    nlinarith [Real.pi_gt_three]
  · intro hstab
    have hpi_gt : 3 < Real.pi := Real.pi_gt_three
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hCuu : empCov τ₀ τ₀ = Matrix.diagonal ![2 * Real.pi ^ 2] := by
      ext i j; fin_cases i; fin_cases j
      simp [empCov_apply, Fin.sum_univ_two, τ₀]
      ring
    have hCuu_norm : ‖empCov τ₀ τ₀‖ = 2 * Real.pi ^ 2 := by
      rw [hCuu, Matrix.l2_opNorm_diagonal]
      have hconst : (![2 * Real.pi ^ 2] : Fin 1 → ℝ) = fun _ ↦ 2 * Real.pi ^ 2 := by
        ext i; fin_cases i; rfl
      rw [hconst, pi_norm_const (2 * Real.pi ^ 2), Real.norm_of_nonneg (by positivity)]
    let hTilde : ℝ := (1 / 8 : ℝ) * ‖empCov τ₀ τ₀‖⁻¹
    have hhTilde : hTilde = 1 / (16 * Real.pi ^ 2) := by
      dsimp [hTilde]; rw [hCuu_norm]; field_simp [Real.pi_ne_zero]; ring
    have hu_ens0 : dropEns uBar₀ τ₀ ρ₀ 0 = EuclideanSpace.single 0 (2 * Real.pi) := by
      ext i; fin_cases i
      simp [dropEns_def, dropVec_apply, uBar₀, τ₀, ρ₀]
      ring
    have hu_ens1 : dropEns uBar₀ τ₀ ρ₀ 1 = 0 := by
      ext i; fin_cases i
      simp [dropEns_def, dropVec_apply, uBar₀, τ₀, ρ₀]
    have hH_ens0 : (ceRegForward (dropEns uBar₀ τ₀ ρ₀ 0)).ofLp =
        ![0, 4 * Real.pi, (1 / 50 : ℝ) * Real.pi] := by
      rw [hu_ens0]
      ext k; fin_cases k
      · simp [ceRegForward_apply_0]
      · simp [ceRegForward_apply_1]; ring
      · simp [ceRegForward_apply_2]; ring
    have hH_ens1 : (ceRegForward (dropEns uBar₀ τ₀ ρ₀ 1)).ofLp = ![0, 0, 0] := by
      rw [hu_ens1]
      ext k; fin_cases k
      · simp [ceRegForward_apply_0]
      · simp [ceRegForward_apply_1]
      · simp [ceRegForward_apply_2]
    have hensDev0 : (ensDev (fun k ↦ ceRegForward (dropEns uBar₀ τ₀ ρ₀ k)) 0).ofLp =
        ![0, 2 * Real.pi, (1 / 100 : ℝ) * Real.pi] := by
      ext k
      simp only [ensDev_apply, ensMean_apply, Fin.sum_univ_two, hH_ens0, hH_ens1]
      fin_cases k <;> simp <;> ring
    have hensDev1 : (ensDev (fun k ↦ ceRegForward (dropEns uBar₀ τ₀ ρ₀ k)) 1).ofLp =
        ![0, -(2 * Real.pi), -((1 / 100 : ℝ) * Real.pi)] := by
      ext k
      simp only [ensDev_apply, ensMean_apply, Fin.sum_univ_two, hH_ens0, hH_ens1]
      fin_cases k <;> simp <;> ring
    have hCuz : dropCovUZ ceRegForward uBar₀ τ₀ ρ₀ =
        Matrix.of ![![0, 4 * Real.pi ^ 2, (1 / 50 : ℝ) * Real.pi ^ 2]] := by
      ext i k; fin_cases i
      rw [dropCovUZ_eq, empCov_apply]
      simp only [Fin.sum_univ_two, dropVec_apply, ρ₀, one_mul, τ₀, Matrix.cons_val_zero,
        Matrix.cons_val_one, hensDev0, hensDev1]
      fin_cases k <;> simp <;> ring
    have hCzz : dropCovZZ ceRegForward uBar₀ τ₀ ρ₀ =
        Matrix.of ![![0, 0, 0],
          ![0, 8 * Real.pi ^ 2, (1 / 25 : ℝ) * Real.pi ^ 2],
          ![0, (1 / 25 : ℝ) * Real.pi ^ 2, (1 / 5000 : ℝ) * Real.pi ^ 2]] := by
      ext i k
      rw [dropCovZZ_eq, empCov_apply]
      simp only [Fin.sum_univ_two, hensDev0, hensDev1]
      fin_cases i <;> fin_cases k <;> simp <;> ring
    have hres0 : (ceData - ceRegForward uBar₀).ofLp =
        ![-2, -(1 / 2 : ℝ), -((1 / 100 : ℝ) * Real.pi)] := by
      ext k; fin_cases k
      · simp [ceData_apply_0, ceRegForward_apply_0, uBar₀]
      · simp [ceData_apply_1, ceRegForward_apply_1, uBar₀]
      · simp [ceData_apply_2, ceRegForward_apply_2, uBar₀]
    let δ : ℝ := (10000 + Real.pi) / 120001
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_lt : δ < 1 / 10 := by dsimp [δ]; linarith
    have hinv_vec : (1 + hTilde • dropCovZZ ceRegForward uBar₀ τ₀ ρ₀)⁻¹ *ᵥ
        (ceData - ceRegForward uBar₀).ofLp =
        ![-2, -(1 / 2 : ℝ) + 2 * δ, -((1 / 100 : ℝ) * Real.pi) + (1 / 100 : ℝ) * δ] := by
      let A : Matrix (Fin 3) (Fin 3) ℝ := 1 + hTilde • dropCovZZ ceRegForward uBar₀ τ₀ ρ₀
      let v : Fin 3 → ℝ :=
        ![-2, -(1 / 2 : ℝ) + 2 * δ, -((1 / 100 : ℝ) * Real.pi) + (1 / 100 : ℝ) * δ]
      have hAv : A *ᵥ v = (ceData - ceRegForward uBar₀).ofLp := by
        rw [hres0]
        ext k
        simp only [A, hhTilde, hCzz, v, δ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        fin_cases k <;> simp <;> field_simp [Real.pi_ne_zero] <;> ring
      have hZZ_psd : (dropCovZZ ceRegForward uBar₀ τ₀ ρ₀).PosSemidef := by
        rw [dropCovZZ_eq]; exact posSemidef_empCov_self (by decide) _
      have hA_unit : IsUnit A :=
        isUnit_one_add_smul_of_posSemidef hZZ_psd (by rw [hhTilde]; positivity)
      let _ : Invertible A := hA_unit.invertible
      change A⁻¹ *ᵥ (ceData - ceRegForward uBar₀).ofLp = v
      rw [← hAv, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
    have hu1 : dekiMeanStep ceRegForward ceData hTilde uBar₀ τ₀ ρ₀ =
        EuclideanSpace.single 0 (Real.pi - δ) := by
      rw [dekiMeanStep_eq, ← Matrix.mulVec_mulVec, hinv_vec, hhTilde, hCuz]
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      change uBar₀.ofLp 0 +
        (((1 / (16 * Real.pi ^ 2) : ℝ) •
            (Matrix.of ![![0, 4 * Real.pi ^ 2, (1 / 50 : ℝ) * Real.pi ^ 2]] :
              Matrix (Fin 1) (Fin 3) ℝ)) *ᵥ
          ![-2, -(1 / 2 : ℝ) + 2 * δ, -((1 / 100 : ℝ) * Real.pi) + (1 / 100 : ℝ) * δ]) 0 =
        (EuclideanSpace.single 0 (Real.pi - δ) : EuclideanSpace ℝ (Fin 1)).ofLp 0
      simp only [uBar₀, single_fin1_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, δ]
      dsimp
      field_simp [Real.pi_ne_zero]
      ring
    have hnorm0_sq : ‖ceData - ceRegForward uBar₀‖ ^ 2 =
        4 + 1 / 4 + (1 / 10000 : ℝ) * Real.pi ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      change ∑ s : Fin 3, ‖(ceData - ceRegForward uBar₀).ofLp s‖ ^ 2 = _
      rw [Fin.sum_univ_three, hres0]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp; ring
    have hnorm0_lt : ‖ceData - ceRegForward uBar₀‖ ^ 2 < 4262 / 1000 := by
      rw [hnorm0_sq]; nlinarith [hpi_gt, hpi_lt]
    have hsin_pi_sub : Real.sin (Real.pi - δ) = Real.sin δ := Real.sin_pi_sub δ
    have hsin_gt : 2 / 25 < Real.sin δ := by
      have hcube := Real.sin_gt_sub_cube hδ_pos
      have hδ_gt : (10003 : ℝ) / 120001 < δ := by dsimp [δ]; linarith
      have hδ3 : δ ^ 3 < (1 / 10 : ℝ) ^ 3 := pow_lt_pow_left₀ hδ_lt hδ_pos.le (by decide)
      linarith
    have hres1_0 : (ceData - ceRegForward (EuclideanSpace.single 0 (Real.pi - δ))).ofLp 0 =
        -2 - Real.sin δ := by
      simp [ceData_apply_0, ceRegForward_apply_0, hsin_pi_sub]
    have hres1_1 : (ceData - ceRegForward (EuclideanSpace.single 0 (Real.pi - δ))).ofLp 1 =
        -(1 / 2 : ℝ) + 2 * δ := by
      simp [ceData_apply_1, ceRegForward_apply_1]
      ring
    have hnorm1_gt : 440 / 100 <
        ‖ceData - ceRegForward (EuclideanSpace.single 0 (Real.pi - δ))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      change 440 / 100 <
        ∑ s : Fin 3, ‖(ceData - ceRegForward (EuclideanSpace.single 0 (Real.pi - δ))).ofLp s‖ ^ 2
      rw [Fin.sum_univ_three, hres1_0, hres1_1]
      simp only [Real.norm_eq_abs, sq_abs]
      have hδ_gt : (10003 : ℝ) / 120001 < δ := by dsimp [δ]; linarith
      have ht2 : 0 ≤ |(ceData - ceRegForward (EuclideanSpace.single 0 (Real.pi - δ))).ofLp 2| ^ 2 :=
        sq_nonneg _
      nlinarith [hsin_gt, hδ_gt, hδ_lt, ht2]
    have hfactor : 1 + (1 / 50 : ℝ) * Real.sqrt ((1 / 8 : ℝ) / 2) = 201 / 200 := by
      have hsqrt : Real.sqrt ((1 / 8 : ℝ) / 2) = 1 / 4 := by
        rw [show ((1 / 8 : ℝ) / 2) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsqrt]; norm_num
    change ‖ceData - ceRegForward (dekiMeanStep ceRegForward ceData hTilde uBar₀ τ₀ ρ₀)‖ ≤ _
      at hstab
    rw [hu1, hfactor] at hstab
    have hstab_sq : ‖ceData - ceRegForward (EuclideanSpace.single 0 (Real.pi - δ))‖ ^ 2 ≤
        (201 / 200 : ℝ) ^ 2 * ‖ceData - ceRegForward uBar₀‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hstab 2
      rwa [mul_pow] at hsq
    nlinarith [hnorm1_gt, hnorm0_lt, hstab_sq]

end Counterexample

end

end Papers.arxiv_2308_16784
