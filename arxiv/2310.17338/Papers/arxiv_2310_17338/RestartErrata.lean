/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lionel Tondji, Ion Necoara, Dirk A. Lorenz,
   "Acceleration and restart for the randomized Bregman-Kaczmarz method", arXiv:2310.17338,
   https://arxiv.org/abs/2310.17338, DOI: https://doi.org/10.1016/j.laa.2024.07.009. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2310_17338.LinearRestartRates

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Errata Counterexamples for Restarted ARBK Rates

Compiling counterexamples on genuine `(PB)` / `(DP)` instances satisfying every standing and local
assumption of Tondji, Necoara, and Lorenz, *Acceleration and restart for the randomized
Bregman-Kaczmarz method* (`arXiv:2310.17338`), refuting literal discrepancies in Section 4.3:

1. `Papers.arxiv_2310_17338.not_lm_cond_restart_literal`: on a consistent `2 × 2` system
   (`M = 2`, `A = !![1, 0; 1, 1/10]`, `b = ![0, 1/10]`, `γ = 201 / 2`), the literal
   conditional-restart bound `\label{eq:cond_restart_inq}`, step threshold `\label{eq:nb_of_steps}`
   (`ζ = 9 / 10`, `k = 2`), and restart period `K*` with `L_max / γ` fail (`r = 1` gives
   `𝔼[D] ≥ 5000 / 10201 > exp(-2) * D_0`), and placing `e` outside `√· - 1` strictly
   underestimates the repaired restart period.
2. `Papers.arxiv_2310_17338.not_th_linear_convergence_restart_without_i_le_p`: on the same
   `2 × 2` system with `K₀ = 1`, `p = 0`, `K = fun _ ↦ 1`, `\label{th:linear_convergence_restart}`
   fails without `i ≤ p` for both the repaired `i = 8` and the printed `i = 1`.

## Main declarations

- `Papers.arxiv_2310_17338.not_lm_cond_restart_literal`
- `Papers.arxiv_2310_17338.not_th_linear_convergence_restart_without_i_le_p`

## Source correspondence

Refutes literal statements in `arbk_new.tex`:
- Section 4.3 `\label{lm:cond_rest}` (`\label{eq:cond_restart_inq}`,
  lines 783–820), `\label{th:restart_lin_conv}` (lines 822–839), `\label{eq:nb_of_steps1}` (line
  842), `\label{th:linear_convergence_restart}` (lines 851–890), Remark 4.13(2)-(3) (lines
  899–905)
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2310_17338

section Helpers

private lemma conjGrad_sparseZero {n : ℕ} :
    conjGrad (sparseBregmanObj 0 : EuclideanSpace ℝ (Fin n) → ℝ) = id := by
  rw [conjGrad_sparseBregmanObj le_rfl]
  ext w j
  simp

private lemma conjReal_sparseZero {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    conjReal (sparseBregmanObj 0) w = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
  rw [conjReal_sparseBregmanObj le_rfl]
  have hid : EuclideanSpace.softThreshold 0 w = w := by
    ext j; simp
  rw [hid]

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

end Helpers

section ErratumSection43

private noncomputable def sys2A : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![1, 1 / 10]]

private noncomputable def sys2B : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1 / 10]

private lemma sys2_row_ne_zero : ∀ r : Fin 2, ∃ c : Fin 2, sys2A r c ≠ 0 := fun r ↦ by
  fin_cases r <;> exact ⟨0, by norm_num [sys2A]⟩

private lemma sys2_cons : ∃ x₀, matrixCLM sys2A x₀ = sys2B := by
  refine ⟨WithLp.toLp 2 ![0, 1], ?_⟩
  ext i; fin_cases i <;> simp [sys2A, sys2B, matrixCLM_apply]

private lemma sys2_primalSol :
    primalSol sys2A sys2B (sparseBregmanObj 0) = WithLp.toLp 2 ![0, 1] := by
  symm
  rw [← primalSol_eq_iff zero_lt_one sys2_cons (strongConvexOn_sparseBregmanObj le_rfl)]
  have hfeas : matrixCLM sys2A (WithLp.toLp 2 ![0, 1]) = sys2B := by
    ext i; fin_cases i <;> simp [sys2A, sys2B, matrixCLM_apply]
  refine ⟨hfeas, fun z hz ↦ ?_⟩
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hz
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hz
  simp only [sys2A, sys2B, matrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  norm_num at h0 h1
  have hz0 : z 0 = 0 := by linarith
  have hz1 : z 1 = 1 := by linarith
  have hz_eq : z = WithLp.toLp 2 ![0, 1] := by ext j; fin_cases j <;> simp [hz0, hz1]
  rw [hz_eq]

private lemma sys2_blockLip : blockLip sys2A id = ![1, 101 / 100] := by
  have hsum_blk : ∀ (i : Fin 2) (g : Fin 2 → ℝ),
      (∑ r : Optimization.partitionBlockIndex id i, g r.1) = g i := fun i g ↦ by
    rw [Finset.sum_eq_single ⟨i, rfl⟩]
    · intro b _ hb; exact absurd (Subtype.ext b.2) hb
    · intro hi; exact absurd (Finset.mem_univ (⟨i, rfl⟩ : Optimization.partitionBlockIndex id i)) hi
  have heval : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      ‖blockMatrixCLM sys2A id i x‖ ^ 2 = ((matrixCLM sys2A x) i) ^ 2 := fun i x ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsq : ∀ r : Optimization.partitionBlockIndex id i,
        ((blockMatrixCLM sys2A id i x) r) ^ 2 = ((matrixCLM sys2A x) r.1) ^ 2 := fun r ↦ by
      rw [blockMatrixCLM_apply]
    simp_rw [hsq]
    exact hsum_blk i (fun r ↦ ((matrixCLM sys2A x) r) ^ 2)
  have h0 : ‖blockMatrixCLM sys2A id 0‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      have hsq : ‖blockMatrixCLM sys2A id 0 x‖ ^ 2 ≤ (1 * ‖x‖) ^ 2 := by
        rw [heval 0 x, one_mul, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [sys2A, matrixCLM_apply, dotProduct, Fin.sum_univ_two]
        nlinarith [sq_nonneg (x 1)]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))).mp hsq
    · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have hv : ‖v‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [v]
      have hTv : ‖blockMatrixCLM sys2A id 0 v‖ = 1 := by
        have hsq : ‖blockMatrixCLM sys2A id 0 v‖ ^ 2 = 1 ^ 2 := by
          rw [heval 0 v]; simp [v, sys2A, matrixCLM_apply]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
      have hop := (blockMatrixCLM sys2A id 0).le_opNorm v
      rwa [hv, mul_one, hTv] at hop
  have h1 : ‖blockMatrixCLM sys2A id 1‖ = Real.sqrt (101 / 100) := by
    have hnn : 0 ≤ Real.sqrt (101 / 100) := Real.sqrt_nonneg _
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ hnn fun x ↦ ?_
      have hsq : ‖blockMatrixCLM sys2A id 1 x‖ ^ 2 ≤ (Real.sqrt (101 / 100) * ‖x‖) ^ 2 := by
        rw [heval 1 x, mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two]
        simp [sys2A, matrixCLM_apply, dotProduct, Fin.sum_univ_two]
        nlinarith [sq_nonneg (x 0 / 10 - x 1)]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hnn (norm_nonneg _))).mp hsq
    · let v : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 ![1 / Real.sqrt (101 / 100), (1 / 10) / Real.sqrt (101 / 100)]
      have hsq_pos : (0 : ℝ) < 101 / 100 := by norm_num
      have hv0 : v 0 = 1 / Real.sqrt (101 / 100) := rfl
      have hv1 : v 1 = (1 / 10) / Real.sqrt (101 / 100) := rfl
      have hv : ‖v‖ = 1 := by
        have hsq : ‖v‖ ^ 2 = 1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hv0, hv1, div_pow, div_pow,
            one_pow, Real.sq_sqrt hsq_pos.le]
          ring
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
      have hTv : ‖blockMatrixCLM sys2A id 1 v‖ = Real.sqrt (101 / 100) := by
        have hsq : ‖blockMatrixCLM sys2A id 1 v‖ ^ 2 = Real.sqrt (101 / 100) ^ 2 := by
          rw [heval 1 v, Real.sq_sqrt hsq_pos.le, matrixCLM_apply]
          have hmul : (sys2A *ᵥ v.ofLp) 1 = v 0 + (1 / 10 : ℝ) * v 1 := by
            simp [sys2A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          change ((sys2A *ᵥ v.ofLp) 1) ^ 2 = 101 / 100
          rw [hmul, hv0, hv1]
          have hne : Real.sqrt (101 / 100) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
          field_simp [hne]
          rw [Real.sq_sqrt hsq_pos.le]
          ring
        exact (sq_eq_sq₀ (norm_nonneg _) hnn).mp hsq
      have hop := (blockMatrixCLM sys2A id 1).le_opNorm v
      rwa [hv, mul_one, hTv] at hop
  ext i
  fin_cases i
  · simp [blockLip_def, h0]
  · change ‖blockMatrixCLM sys2A id 1‖ ^ 2 = 101 / 100
    rw [h1, Real.sq_sqrt (by norm_num)]

private lemma sys2_maxBlockLip :
    Optimization.maxBlockLip (blockLip sys2A id) = 101 / 100 := by
  rw [Optimization.maxBlockLip_def, sys2_blockLip]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i <;> norm_num
  · exact Finset.le_sup' (![1, 101 / 100] : Fin 2 → ℝ) (Finset.mem_univ 1)

private lemma sys2_dualObj_apply_val (y : EuclideanSpace ℝ (Fin 2)) :
    dualObj sys2A sys2B (sparseBregmanObj 0) y =
      (1 / 2 : ℝ) * ((y 0 + y 1) ^ 2 + ((1 / 10 : ℝ) * y 1 - 1) ^ 2) - 1 / 2 := by
  rw [dualObj_apply, conjReal_sparseZero]
  have hAdj : (matrixCLM sys2A).adjoint y = WithLp.toLp 2 ![y 0 + y 1, (1 / 10 : ℝ) * y 1] := by
    rw [matrixCLM_adjoint, matrixCLM_apply]
    ext j; fin_cases j <;> simp [sys2A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hAdj, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
  simp [sys2B]
  ring

private lemma sys2_dualGrad_apply_val (y : EuclideanSpace ℝ (Fin 2)) :
    dualGrad sys2A sys2B (sparseBregmanObj 0) y =
      WithLp.toLp 2 ![y 0 + y 1, (y 0 + y 1) + (1 / 10 : ℝ) * ((1 / 10 : ℝ) * y 1 - 1)] := by
  rw [dualGrad_apply, conjGrad_sparseZero, id_eq]
  have hAdj : (matrixCLM sys2A).adjoint y = WithLp.toLp 2 ![y 0 + y 1, (1 / 10 : ℝ) * y 1] := by
    rw [matrixCLM_adjoint, matrixCLM_apply]
    ext j; fin_cases j <;> simp [sys2A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hAdj]
  ext i
  fin_cases i <;> simp [sys2A, sys2B, matrixCLM_apply]; ring

private lemma sys2_error_bound :
    let γ : ℝ := 201 / 2
    IsPolyakLojasiewiczOn (dualObj sys2A sys2B (sparseBregmanObj 0))
      (dualGrad sys2A sys2B (sparseBregmanObj 0)) Set.univ
      (dualOptVal sys2A sys2B (sparseBregmanObj 0)) (1 / (2 * γ)) ∧
    ∀ (x d : EuclideanSpace ℝ (Fin 2)),
      d ∈ Optimization.hilbertSubdiff (sparseBregmanObj 0) x →
      d ∈ LinearMap.range (matrixCLM sys2A).adjoint.toLinearMap →
      Optimization.subgradBregmanDiv (sparseBregmanObj 0) d
        (primalSol sys2A sys2B (sparseBregmanObj 0)) x ≤
        γ * ‖matrixCLM sys2A x - sys2B‖ ^ 2 := by
  intro γ
  have hf := strongConvexOn_sparseBregmanObj (n := 2) le_rfl
  have hopt := exists_dualOpt_and_primalDual_eq zero_lt_one sys2A sys2B sys2_cons hf
  have hval : dualOptVal sys2A sys2B (sparseBregmanObj 0) = -1 / 2 := by
    rw [hopt.2.1, sys2_primalSol, sparseBregmanObj_apply, Optimization.weightedL1_zero_weight,
      zero_add, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hlow : ∀ y, dualOptVal sys2A sys2B (sparseBregmanObj 0) ≤
      dualObj sys2A sys2B (sparseBregmanObj 0) y := fun y ↦ by
    rw [hopt.2.1]
    exact weakDuality_primalDual zero_lt_one hf (primalSol_spec zero_lt_one sys2A sys2B
      sys2_cons hf).1 y
  have hquad_id : ∀ w₀ w₁ : ℝ,
      w₀ ^ 2 + w₁ ^ 2 ≤ 201 * (w₀ ^ 2 + (w₀ + (1 / 10 : ℝ) * w₁) ^ 2) := fun w₀ w₁ ↦ by
    have hs1 := sq_nonneg (401 * w₀ + (201 / 10 : ℝ) * w₁)
    have hs2 := sq_nonneg w₁
    nlinarith
  obtain ⟨yOpt, hyOpt⟩ := hopt.1
  have hyOpt_val : dualObj sys2A sys2B (sparseBregmanObj 0) yOpt =
      dualOptVal sys2A sys2B (sparseBregmanObj 0) := by
    rw [hopt.2.1]; exact (hopt.2.2.1 yOpt).mp hyOpt
  refine ⟨⟨by norm_num [γ], ⟨yOpt, Set.mem_univ yOpt, hyOpt_val⟩, fun y _ ↦ hlow y,
    hasFDerivAt_dualObj zero_lt_one sys2A sys2B hf, fun y _ ↦ ?_⟩, fun x d hd _ ↦ ?_⟩
  · have hden : 1 / (2 * (1 / (2 * γ))) = γ := by norm_num [γ]
    rw [hden, hval, sys2_dualObj_apply_val, sys2_dualGrad_apply_val,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hkey := hquad_id (y 0 + y 1) ((1 / 10 : ℝ) * y 1 - 1)
    dsimp only [γ]
    linarith
  · have hdx : d = x := by
      have h := (mem_hilbertSubdiff_iff_conjGrad_eq zero_lt_one hf d x).mp hd
      rwa [conjGrad_sparseZero] at h
    subst hdx
    rw [sys2_primalSol, Optimization.subgradBregmanDiv_def]
    simp only [sparseBregmanObj_apply, Optimization.weightedL1_zero_weight, zero_add]
    have hbg : (1 / 2 : ℝ) * ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 -
        (1 / 2 : ℝ) * ‖d‖ ^ 2 -
        ⟪d, (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) - d⟫_ℝ =
        (1 / 2 : ℝ) * ((d 0) ^ 2 + (d 1 - 1) ^ 2) := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp; ring
    have hres : ‖matrixCLM sys2A d - sys2B‖ ^ 2 =
        (d 0) ^ 2 + (d 0 + (1 / 10 : ℝ) * (d 1 - 1)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [sys2A, sys2B, matrixCLM_apply, dotProduct, Fin.sum_univ_two]
      ring
    rw [hbg, hres]
    have hkey := hquad_id (d 0) (d 1 - 1)
    dsimp only [γ]
    linarith

private lemma sys2_D0 :
    Optimization.subgradBregmanDiv (sparseBregmanObj 0 : EuclideanSpace ℝ (Fin 2) → ℝ)
      0 (primalSol sys2A sys2B (sparseBregmanObj 0)) 0 = 1 / 2 := by
  rw [sys2_primalSol, subgradBregmanDiv_sparseBregmanObj_zero, zero_sub, norm_neg,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num

private lemma sys2_KStarLit_eq_two :
    let Lmax := Optimization.maxBlockLip (blockLip sys2A id)
    let γ : ℝ := 201 / 2
    Nat.ceil (2 * Real.exp 1 * 2 * (Real.sqrt ((Lmax + γ) / γ) - 1) + 1) = 2 := by
  intro Lmax γ
  have hLmax : Lmax = 101 / 100 := sys2_maxBlockLip
  have hsqrt_le : Real.sqrt ((Lmax + γ) / γ) - 1 ≤ 101 / 20100 := by
    rw [hLmax]
    have hsq : Real.sqrt ((101 / 100 + γ) / γ) ≤ 1 + 101 / 20100 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      dsimp only [γ]; norm_num
    linarith
  have hsqrt_gt : (0 : ℝ) < Real.sqrt ((Lmax + γ) / γ) - 1 := by
    rw [hLmax]
    have h1 : 1 < Real.sqrt ((101 / 100 + γ) / γ) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      dsimp only [γ]; norm_num
    linarith
  refine Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨?_, ?_⟩
  · have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hprod : 0 < 2 * Real.exp 1 * 2 * (Real.sqrt ((Lmax + γ) / γ) - 1) := by positivity
    rw [Nat.cast_sub (by decide), Nat.cast_two, Nat.cast_one]
    linarith
  · have hexp_lt : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hmul : 2 * Real.exp 1 * 2 * (Real.sqrt ((Lmax + γ) / γ) - 1) ≤
        2 * 3 * 2 * (101 / 20100 : ℝ) := by
      nlinarith [hsqrt_le, hsqrt_gt, hexp_lt]
    linarith

private lemma sys2_approxStep0 (i : Fin 2) :
    Optimization.approxStep (Optimization.partitionBlockU (id : Fin 2 → Fin 2))
      (blockLip sys2A id) (dualGrad sys2A sys2B (sparseBregmanObj 0)) (2 : ℝ)⁻¹ i (0, 0) =
    if i = 0 then (0, 0)
    else (WithLp.toLp 2 ![0, 10 / 101], WithLp.toLp 2 ![0, 10 / 101]) := by
  rw [Optimization.approxStep_def]
  dsimp only
  have hv : (1 - (2 : ℝ)⁻¹) • (0 : EuclideanSpace ℝ (Fin 2)) + (2 : ℝ)⁻¹ • 0 = 0 := by module
  have hgrad0 : dualGrad sys2A sys2B (sparseBregmanObj 0) 0 = WithLp.toLp 2 ![0, -1 / 10] := by
    rw [sys2_dualGrad_apply_val]; ext r; fin_cases r <;> norm_num
  have hM : ((2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ = 1 := by norm_num
  rw [hv, hgrad0, sub_zero, hM, one_smul, zero_add]
  rcases fin_two_cases i with rfl | rfl
  · have h0 : ((Optimization.partitionBlockU (id : Fin 2 → Fin 2)) 0).adjoint
        (WithLp.toLp 2 ![0, -1 / 10]) = 0 := by
      ext ⟨r, hr⟩
      have hr0 : r = 0 := hr
      rw [Optimization.adjoint_partitionBlockU_apply]
      simp [hr0]
    rw [h0, map_zero, smul_zero, sub_zero]
    rfl
  · have hL1 : blockLip sys2A id 1 = 101 / 100 := by simp [sys2_blockLip]
    rw [hL1, one_mul]
    have hz : (0 : EuclideanSpace ℝ (Fin 2)) - (101 / 100 : ℝ)⁻¹ •
        (Optimization.partitionBlockU (id : Fin 2 → Fin 2) 1)
          ((Optimization.partitionBlockU (id : Fin 2 → Fin 2) 1).adjoint
            (WithLp.toLp 2 ![0, -1 / 10])) =
        WithLp.toLp 2 ![0, 10 / 101] := by
      ext r; fin_cases r
      · simp [Optimization.partitionBlockU_apply]
      · simp [Optimization.partitionBlockU_apply, Optimization.adjoint_partitionBlockU_apply]
        norm_num
    rw [hz]
    rfl

private lemma sys2_cond_restart_k1 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := sparseBregmanObj 0
    let xHat := primalSol sys2A sys2B f
    let yTilde := fun ω ↦ Optimization.monotoneRestartStep (dualObj sys2A sys2B f) 0
      (arbkDualY sys2A sys2B f id 0 0 ω 1)
    let dTilde := fun ω ↦ (matrixCLM sys2A).adjoint (yTilde ω)
    let xTilde := fun ω ↦ conjGrad f (dTilde ω)
    ∫ ω, Optimization.subgradBregmanDiv f (dTilde ω) xHat (xTilde ω)
      ∂Optimization.uniformIidMeasure 2 = 201 / 404 := by
  intro f xHat yTilde dTilde xTilde
  have hf := strongConvexOn_sparseBregmanObj (n := 2) le_rfl
  have hopt := exists_dualOpt_and_primalDual_eq zero_lt_one sys2A sys2B sys2_cons hf
  have hval : dualOptVal sys2A sys2B f = -1 / 2 := by
    dsimp only [f]
    rw [hopt.2.1, sys2_primalSol, sparseBregmanObj_apply, Optimization.weightedL1_zero_weight,
      zero_add, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hpoint : ∀ ω : ℕ → Fin 2,
      Optimization.subgradBregmanDiv f (dTilde ω) xHat (xTilde ω) =
        dualObj sys2A sys2B f (yTilde ω) - dualOptVal sys2A sys2B f := fun ω ↦
    (subgradBregmanDiv_eq_dualObj_sub zero_lt_one sys2_cons hf (yTilde ω)).2
  simp_rw [hpoint]
  let F : (Fin 1 → Fin 2) → ℝ := fun u ↦
    dualObj sys2A sys2B f (Optimization.monotoneRestartStep (dualObj sys2A sys2B f) 0
      (Optimization.approxStep (Optimization.partitionBlockU (id : Fin 2 → Fin 2))
        (blockLip sys2A id) (dualGrad sys2A sys2B f) (2 : ℝ)⁻¹ (u 0) (0, 0)).1) -
      dualOptVal sys2A sys2B f
  have hrew : (fun ω ↦ dualObj sys2A sys2B f (yTilde ω) - dualOptVal sys2A sys2B f) =
      fun ω ↦ F (Optimization.prefixView 1 ω) := by
    ext ω
    dsimp only [yTilde, arbkDualY_def, Optimization.approxY_def, F]
    rw [Optimization.approxIter_succ, Optimization.approxIter_zero, Optimization.tsengTheta_zero,
      show ((2 : ℕ) : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num]
    rfl
  rw [hrew, Optimization.uniformIidMeasure_def, Optimization.iidSampleMeasure_def,
    Optimization.integral_comp_prefixView]
  let e : Fin 2 ≃ (Fin 1 → Fin 2) :=
    { toFun := fun a _ ↦ a
      invFun := fun u ↦ u 0
      left_inv := fun _ ↦ rfl
      right_inv := fun u ↦ by ext i; fin_cases i; rfl }
  rw [← Equiv.sum_comp e, Fin.sum_univ_two]
  have hf0 : dualObj sys2A sys2B f 0 = 0 := by
    dsimp only [f]; rw [sys2_dualObj_apply_val]; norm_num
  have hf1 : dualObj sys2A sys2B f (WithLp.toLp 2 ![0, 10 / 101]) = -1 / 202 := by
    dsimp only [f]; rw [sys2_dualObj_apply_val]; norm_num
  have hF0 : F (e 0) = 1 / 2 := by
    change dualObj sys2A sys2B (sparseBregmanObj 0)
        (Optimization.monotoneRestartStep (dualObj sys2A sys2B (sparseBregmanObj 0)) 0
          (Optimization.approxStep (Optimization.partitionBlockU (id : Fin 2 → Fin 2))
            (blockLip sys2A id) (dualGrad sys2A sys2B (sparseBregmanObj 0))
            (2 : ℝ)⁻¹ 0 (0, 0)).1) -
      dualOptVal sys2A sys2B (sparseBregmanObj 0) = 1 / 2
    rw [sys2_approxStep0 0]
    simp only [↓reduceIte]
    rw [Optimization.monotoneRestartStep_def]
    dsimp only [f] at hf0 hval
    rw [hf0, ite_self, hf0, hval]
    norm_num
  have hF1 : F (e 1) = 50 / 101 := by
    change dualObj sys2A sys2B (sparseBregmanObj 0)
        (Optimization.monotoneRestartStep (dualObj sys2A sys2B (sparseBregmanObj 0)) 0
          (Optimization.approxStep (Optimization.partitionBlockU (id : Fin 2 → Fin 2))
            (blockLip sys2A id) (dualGrad sys2A sys2B (sparseBregmanObj 0))
            (2 : ℝ)⁻¹ 1 (0, 0)).1) -
      dualOptVal sys2A sys2B (sparseBregmanObj 0) = 50 / 101
    rw [sys2_approxStep0 1]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    rw [Optimization.monotoneRestartStep_def]
    dsimp only [f] at hf0 hf1 hval
    rw [hf1, hf0]
    split_ifs with hcond
    · rw [hf1, hval]; norm_num
    · exfalso; norm_num at hcond
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
    Optimization.uniformFinPMF_apply, smul_eq_mul, hF0, hF1]
  norm_num

private lemma sys2_cond_restart_k2_lb :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := sparseBregmanObj 0
    let xHat := primalSol sys2A sys2B f
    let yTilde := fun ω ↦ Optimization.monotoneRestartStep (dualObj sys2A sys2B f) 0
      (arbkDualY sys2A sys2B f id 0 0 ω 2)
    let dTilde := fun ω ↦ (matrixCLM sys2A).adjoint (yTilde ω)
    let xTilde := fun ω ↦ conjGrad f (dTilde ω)
    (5000 / 10201 : ℝ) ≤
      ∫ ω, Optimization.subgradBregmanDiv f (dTilde ω) xHat (xTilde ω)
        ∂Optimization.uniformIidMeasure 2 := by
  intro f xHat yTilde dTilde xTilde
  have hf := strongConvexOn_sparseBregmanObj (n := 2) le_rfl
  have hopt := exists_dualOpt_and_primalDual_eq zero_lt_one sys2A sys2B sys2_cons hf
  have hval : dualOptVal sys2A sys2B f = -1 / 2 := by
    dsimp only [f]
    rw [hopt.2.1, sys2_primalSol, sparseBregmanObj_apply, Optimization.weightedL1_zero_weight,
      zero_add, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hpt : ∀ ω : ℕ → Fin 2,
      (5000 / 10201 : ℝ) ≤ Optimization.subgradBregmanDiv f (dTilde ω) xHat (xTilde ω) := by
    intro ω
    have hdiv := (subgradBregmanDiv_eq_dualObj_sub zero_lt_one sys2_cons hf (yTilde ω)).2
    rw [hdiv, hval]
    have hL0 : blockLip sys2A id 0 = 1 := by simp [sys2_blockLip]
    have hL1 : blockLip sys2A id 1 = 101 / 100 := by simp [sys2_blockLip]
    have hθ1_ne : Optimization.tsengTheta (2 : ℝ)⁻¹ 1 ≠ 0 :=
      (Optimization.tsengTheta_pos (by norm_num) 1).ne'
    have harbk2 : arbkDualY sys2A sys2B f id 0 0 ω 2 =
        Optimization.rbcdStep (Optimization.partitionBlockU (id : Fin 2 → Fin 2))
          (blockLip sys2A id) (dualGrad sys2A sys2B f) (ω 1)
          (Optimization.approxIter (Optimization.partitionBlockU (id : Fin 2 → Fin 2))
            (blockLip sys2A id) (dualGrad sys2A sys2B f) 0 0 ω 1).1 := by
      dsimp only [arbkDualY_def, Optimization.approxY_def]
      rw [Optimization.approxIter_succ, show ((2 : ℕ) : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num,
        Optimization.approxStep_fst_eq_rbcdStep _ _ _ hθ1_ne (ω 1)]
      congr 1
      rw [Optimization.approxIter_succ, Optimization.approxIter_zero,
        Optimization.tsengTheta_zero, show ((2 : ℕ) : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num]
      rcases fin_two_cases (ω 0) with h0 | h0
      · rw [h0]; dsimp only [f]; rw [sys2_approxStep0 0]; simp
      · rw [h0]; dsimp only [f]; rw [sys2_approxStep0 1]; simp; module
    have hy2_cases :
        arbkDualY sys2A sys2B f id 0 0 ω 2 = 0 ∨
        arbkDualY sys2A sys2B f id 0 0 ω 2 = WithLp.toLp 2 ![0, 10 / 101] ∨
        arbkDualY sys2A sys2B f id 0 0 ω 2 = WithLp.toLp 2 ![-10 / 101, 10 / 101] := by
      rw [harbk2, Optimization.approxIter_succ, Optimization.approxIter_zero,
        Optimization.tsengTheta_zero, show ((2 : ℕ) : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num]
      rcases fin_two_cases (ω 0) with h0 | h0 <;>
        rcases fin_two_cases (ω 1) with h1 | h1
      · left
        rw [h0, h1]; dsimp only [f]; rw [sys2_approxStep0 0]
        simp only [↓reduceIte, Optimization.rbcdStep_apply, sys2_dualGrad_apply_val]
        ext r; fin_cases r <;> simp [Optimization.partitionBlockU_apply,
          Optimization.adjoint_partitionBlockU_apply]
      · right; left
        rw [h0, h1]; dsimp only [f]; rw [sys2_approxStep0 0]
        simp only [↓reduceIte, Optimization.rbcdStep_apply, hL1, sys2_dualGrad_apply_val]
        ext r; fin_cases r <;> simp [Optimization.partitionBlockU_apply,
          Optimization.adjoint_partitionBlockU_apply]; norm_num
      · right; right
        rw [h0, h1]; dsimp only [f]; rw [sys2_approxStep0 1]
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Optimization.rbcdStep_apply, hL0,
          sys2_dualGrad_apply_val]
        ext r; fin_cases r <;> simp [Optimization.partitionBlockU_apply,
          Optimization.adjoint_partitionBlockU_apply]; norm_num
      · right; left
        rw [h0, h1]; dsimp only [f]; rw [sys2_approxStep0 1]
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Optimization.rbcdStep_apply, hL1,
          sys2_dualGrad_apply_val]
        ext r; fin_cases r <;> simp [Optimization.partitionBlockU_apply,
          Optimization.adjoint_partitionBlockU_apply]; norm_num
    have hval_ge : ∀ y : EuclideanSpace ℝ (Fin 2),
        (y = 0 ∨ y = WithLp.toLp 2 ![0, 10 / 101] ∨ y = WithLp.toLp 2 ![-10 / 101, 10 / 101]) →
        (5000 / 10201 : ℝ) ≤
          dualObj sys2A sys2B f (Optimization.monotoneRestartStep (dualObj sys2A sys2B f) 0 y) -
            (-1 / 2 : ℝ) := by
      intro y hy
      rw [Optimization.apply_monotoneRestartStep (dualObj sys2A sys2B f)]
      have hf0 : dualObj sys2A sys2B f 0 = 0 := by
        dsimp only [f]; rw [sys2_dualObj_apply_val]; norm_num
      rcases hy with rfl | rfl | rfl
      · rw [hf0, min_self]; norm_num
      · have hy1 : dualObj sys2A sys2B f (WithLp.toLp 2 ![0, 10 / 101]) = -1 / 202 := by
          dsimp only [f]; rw [sys2_dualObj_apply_val]; norm_num
        rw [hf0, hy1, min_eq_left (by norm_num)]; norm_num
      · have hy2 : dualObj sys2A sys2B f (WithLp.toLp 2 ![-10 / 101, 10 / 101]) =
            -201 / 20402 := by
          dsimp only [f]; rw [sys2_dualObj_apply_val]; norm_num
        rw [hf0, hy2, min_eq_left (by norm_num)]; norm_num
    exact hval_ge _ hy2_cases
  have hint_const : ∫ _ω : ℕ → Fin 2, (5000 / 10201 : ℝ) ∂Optimization.uniformIidMeasure 2 =
      5000 / 10201 := by
    rw [integral_const]; simp
  have hi_breg : Integrable (fun ω ↦ Optimization.subgradBregmanDiv f (dTilde ω) xHat (xTilde ω))
      (Optimization.uniformIidMeasure 2) := by
    let U := Optimization.partitionBlockU (id : Fin 2 → Fin 2)
    let L := blockLip sys2A id
    let G : (Fin 2 → Fin 2) → ℝ := fun u ↦
      dualObj sys2A sys2B f (Optimization.monotoneRestartStep (dualObj sys2A sys2B f) 0
        (Optimization.approxIterFin U L (dualGrad sys2A sys2B f) 0 0 2 u).1) -
        dualOptVal sys2A sys2B f
    have hrew : (fun ω ↦ Optimization.subgradBregmanDiv f (dTilde ω) xHat (xTilde ω)) =
        fun ω ↦ G (Optimization.prefixView 2 ω) := by
      ext ω
      rw [(subgradBregmanDiv_eq_dualObj_sub zero_lt_one sys2_cons hf (yTilde ω)).2]
      dsimp only [yTilde, arbkDualY_def, Optimization.approxY_def, G]
      rw [Optimization.approxIter_eq_approxIterFin]
    rw [hrew, Optimization.uniformIidMeasure_def, Optimization.iidSampleMeasure_def]
    exact Optimization.integrable_comp_prefixView (fun _ ↦ Optimization.uniformFinPMF 2) 2 G
  exact hint_const ▸ integral_mono (integrable_const _) hi_breg hpt

/-- **Erratum counterexample for conditional and fixed-period restarted ARBK bounds**: on the
consistent `2 × 2` system `A = !![1, 0; 1, 1/10]`, `b = ![0, 1/10]` (`M = 2`,
`L_max = 101/100`, `γ = 201/2`, `f(x) = (1/2)‖x‖₂²`, `y₀ = 0`):
1. At `k = 1`, the literal `L_max / (γ θ₀²)` conditional-restart bound fails strictly;
2. At `ζ = 9 / 10` and `k = 2` (satisfying the literal step-count inequality) as well as at
   `K*_lit = 2` (with `ζ = exp(-2)` and `r = 1`), `𝔼[D_f^{d̃}(x̃, x̂)] ≥ 5000 / 10201` strictly
   exceeds `ζ · D_f^{d₀}(x₀, x̂)`;
3. Placing `e` outside `√· - 1` strictly underestimates `2 M (e √(2 γ L_max + 1) - 1) + 1`. -/
theorem not_lm_cond_restart_literal :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1 / 10]]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 10]
    let blockOf : Fin 2 → Fin 2 := id
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := sparseBregmanObj 0
    let Lmax := Optimization.maxBlockLip (blockLip A blockOf)
    let γ : ℝ := 201 / 2
    let θ₀ : ℝ := (2 : ℝ)⁻¹
    let μ := Optimization.uniformIidMeasure 2
    let xHat := primalSol A b f
    let yTilde1 := fun ω ↦ Optimization.monotoneRestartStep (dualObj A b f) 0
      (arbkDualY A b f blockOf 0 0 ω 1)
    let dTilde1 := fun ω ↦ (matrixCLM A).adjoint (yTilde1 ω)
    let xTilde1 := fun ω ↦ conjGrad f (dTilde1 ω)
    let KStarLit := Nat.ceil (2 * Real.exp 1 * 2 * (Real.sqrt ((Lmax + γ) / γ) - 1) + 1)
    let yTildeK := fun ω ↦ Optimization.monotoneRestartStep (dualObj A b f) 0
      (arbkDualY A b f blockOf 0 0 ω KStarLit)
    let dTildeK := fun ω ↦ (matrixCLM A).adjoint (yTildeK ω)
    let xTildeK := fun ω ↦ conjGrad f (dTildeK ω)
    (∀ r : Fin 2, ∃ c : Fin 2, A r c ≠ 0) ∧
      (∃ x₀, matrixCLM A x₀ = b) ∧
      IsPolyakLojasiewiczOn (dualObj A b f) (dualGrad A b f) Set.univ
        (dualOptVal A b f) (1 / (2 * γ)) ∧
      (∀ x d, d ∈ Optimization.hilbertSubdiff f x →
        d ∈ LinearMap.range (matrixCLM A).adjoint.toLinearMap →
        Optimization.subgradBregmanDiv f d xHat x ≤ γ * ‖matrixCLM A x - b‖ ^ 2) ∧
      Optimization.tsengTheta θ₀ 0 ^ 2 * ((1 - θ₀) / θ₀ ^ 2 + Lmax / (γ * θ₀ ^ 2)) *
          Optimization.subgradBregmanDiv f 0 xHat 0 <
        ∫ ω, Optimization.subgradBregmanDiv f (dTilde1 ω) xHat (xTilde1 ω) ∂μ ∧
      (2 * (2 : ℝ) * (Real.sqrt ((Lmax + γ) / ((9 / 10 : ℝ) * γ)) - 1) + 1 ≤ (2 : ℕ) ∧
        (9 / 10 : ℝ) * Optimization.subgradBregmanDiv f 0 xHat 0 <
          ∫ ω, Optimization.subgradBregmanDiv f (dTildeK ω) xHat (xTildeK ω) ∂μ) ∧
      (KStarLit = 2 ∧
        Real.exp (-2) * Optimization.subgradBregmanDiv f 0 xHat 0 <
          ∫ ω, Optimization.subgradBregmanDiv f (dTildeK ω) xHat (xTildeK ω) ∂μ) ∧
      2 * Real.exp 1 * 2 * (Real.sqrt (2 * γ * Lmax + 1) - 1) + 1 <
        2 * 2 * (Real.exp 1 * Real.sqrt (2 * γ * Lmax + 1) - 1) + 1 := by
  dsimp only
  let A := sys2A
  let b := sys2B
  let blockOf : Fin 2 → Fin 2 := id
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := sparseBregmanObj 0
  let Lmax := Optimization.maxBlockLip (blockLip A blockOf)
  let γ : ℝ := 201 / 2
  let θ₀ : ℝ := (2 : ℝ)⁻¹
  let μ := Optimization.uniformIidMeasure 2
  let xHat := primalSol A b f
  have hLmax : Lmax = 101 / 100 := sys2_maxBlockLip
  have hD0 : Optimization.subgradBregmanDiv f 0 xHat 0 = 1 / 2 := sys2_D0
  have hKStar_eq : Nat.ceil (2 * Real.exp 1 * 2 * (Real.sqrt ((Lmax + γ) / γ) - 1) + 1) = 2 :=
    sys2_KStarLit_eq_two
  have hk1_lt : Optimization.tsengTheta θ₀ 0 ^ 2 * ((1 - θ₀) / θ₀ ^ 2 + Lmax / (γ * θ₀ ^ 2)) *
      Optimization.subgradBregmanDiv f 0 xHat 0 < 201 / 404 := by
    rw [Optimization.tsengTheta_zero, hD0, hLmax]
    dsimp only [θ₀, γ]; norm_num
  have hthresh_910 : 2 * (2 : ℝ) * (Real.sqrt ((Lmax + γ) / ((9 / 10 : ℝ) * γ)) - 1) + 1 ≤
      (2 : ℕ) := by
    rw [hLmax]
    have hsq : Real.sqrt ((101 / 100 + γ) / ((9 / 10 : ℝ) * γ)) ≤ 5 / 4 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      dsimp only [γ]; norm_num
    have hbd : 2 * (2 : ℝ) * (Real.sqrt ((101 / 100 + γ) / ((9 / 10 : ℝ) * γ)) - 1) + 1 ≤ 2 := by
      linarith
    exact_mod_cast hbd
  have hexp_neg2 : Real.exp (-2) < 1 / 4 := by
    have h2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have he2 : (4 : ℝ) < Real.exp 2 := by
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    rw [Real.exp_neg]
    exact (inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)).mpr (by norm_num at he2 ⊢; exact he2)
  have he_lt_out : 2 * Real.exp 1 * 2 * (Real.sqrt (2 * γ * Lmax + 1) - 1) + 1 <
      2 * 2 * (Real.exp 1 * Real.sqrt (2 * γ * Lmax + 1) - 1) + 1 := by
    have h2 : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_two]
    linarith
  let KStarLit := Nat.ceil (2 * Real.exp 1 * 2 * (Real.sqrt ((Lmax + γ) / γ) - 1) + 1)
  let yTildeK := fun ω ↦ Optimization.monotoneRestartStep (dualObj A b f) 0
    (arbkDualY A b f blockOf 0 0 ω KStarLit)
  let dTildeK := fun ω ↦ (matrixCLM A).adjoint (yTildeK ω)
  let xTildeK := fun ω ↦ conjGrad f (dTildeK ω)
  refine ⟨sys2_row_ne_zero, sys2_cons, sys2_error_bound.1, sys2_error_bound.2,
    hk1_lt.trans_eq sys2_cond_restart_k1.symm, ⟨hthresh_910, ?_⟩, ⟨hKStar_eq, ?_⟩, he_lt_out⟩
  · change (9 / 10 : ℝ) * Optimization.subgradBregmanDiv f 0 xHat 0 <
      ∫ ω, Optimization.subgradBregmanDiv f (dTildeK ω) xHat (xTildeK ω) ∂μ
    dsimp only [dTildeK, xTildeK, yTildeK, KStarLit]
    rw [hKStar_eq, hD0]
    have hk2 := sys2_cond_restart_k2_lb
    dsimp only at hk2
    linarith
  · change Real.exp (-2) * Optimization.subgradBregmanDiv f 0 xHat 0 <
      ∫ ω, Optimization.subgradBregmanDiv f (dTildeK ω) xHat (xTildeK ω) ∂μ
    dsimp only [dTildeK, xTildeK, yTildeK, KStarLit]
    rw [hKStar_eq, hD0]
    have hk2 := sys2_cond_restart_k2_lb
    dsimp only at hk2
    nlinarith [hexp_neg2]

/-- **Erratum counterexample for doubling-schedule restarted ARBK without `i ≤ p`**: on the
consistent `2 × 2` system `A = !![1, 0; 1, 1/10]`, `b = ![0, 1/10]` (`M = 2`, `γ = 201/2`,
`K₀ = 1`, `p = 0`, `K = fun _ ↦ 1`), the schedule `K` satisfies all stated doubling-schedule
hypotheses (`K (2^0 - 1) = 2^0 K₀` and vacuously for `j < 0`), yet at `2^p = 1` epoch (`k = 1`),
`𝔼[D_f^{d̃¹}(x̃¹, x̂)] = 201 / 404` strictly exceeds
`exp(-4 / ((p + 2) 2^i K₀))^k · D_f^{d₀}(x₀, x̂)` for both
`i_repaired = ⌈max 0 (log_2 (K*_repaired / K₀))⌉` (`= 8`) and
`i_paper = ⌈max 0 (log_2 (K*_lit / K₀))⌉` (`= 1`). -/
theorem not_th_linear_convergence_restart_without_i_le_p :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1 / 10]]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 10]
    let blockOf : Fin 2 → Fin 2 := id
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := sparseBregmanObj 0
    let Lmax := Optimization.maxBlockLip (blockLip A blockOf)
    let γ : ℝ := 201 / 2
    let K₀ : ℕ := 1
    let p : ℕ := 0
    let K : ℕ → ℕ := fun _ ↦ 1
    let k := Optimization.cumSteps K (2 ^ p)
    let μ := Optimization.uniformIidMeasure 2
    let xHat := primalSol A b f
    let KStarRep := Nat.ceil (2 * 2 * (Real.exp 1 * Real.sqrt (2 * γ * Lmax + 1) - 1) + 1)
    let KStarLit := Nat.ceil (2 * Real.exp 1 * 2 * (Real.sqrt ((Lmax + γ) / γ) - 1) + 1)
    let iRep := Nat.ceil (max 0 (Real.logb 2 ((KStarRep : ℝ) / K₀)))
    let iLit := Nat.ceil (max 0 (Real.logb 2 ((KStarLit : ℝ) / K₀)))
    (0 < K₀) ∧
      (K (2 ^ p - 1) = 2 ^ p * K₀) ∧
      (∀ j < p, ({r ∈ Finset.range (2 ^ p - 1) | K r = 2 ^ j * K₀}).card = 2 ^ (p - 1 - j)) ∧
      k = 1 ∧
      iRep = 8 ∧
      iLit = 1 ∧
      Real.exp (-4 / (((p : ℝ) + 2) * (2 : ℝ) ^ iRep * (K₀ : ℝ))) ^ k *
          Optimization.subgradBregmanDiv f 0 xHat 0 <
        ∫ ω, Optimization.subgradBregmanDiv f (rarbkPrimalD A b f blockOf K 0 ω (2 ^ p)) xHat
          (rarbkPrimalX A b f blockOf K 0 ω (2 ^ p)) ∂μ ∧
      Real.exp (-4 / (((p : ℝ) + 2) * (2 : ℝ) ^ iLit * (K₀ : ℝ))) ^ k *
          Optimization.subgradBregmanDiv f 0 xHat 0 <
        ∫ ω, Optimization.subgradBregmanDiv f (rarbkPrimalD A b f blockOf K 0 ω (2 ^ p)) xHat
          (rarbkPrimalX A b f blockOf K 0 ω (2 ^ p)) ∂μ := by
  dsimp only
  let A := sys2A
  let b := sys2B
  let blockOf : Fin 2 → Fin 2 := id
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := sparseBregmanObj 0
  let Lmax := Optimization.maxBlockLip (blockLip A blockOf)
  let γ : ℝ := 201 / 2
  let K₀ : ℕ := 1
  let p : ℕ := 0
  let K : ℕ → ℕ := fun _ ↦ 1
  let k := Optimization.cumSteps K (2 ^ p)
  let μ := Optimization.uniformIidMeasure 2
  let xHat := primalSol A b f
  let KStarRep := Nat.ceil (2 * 2 * (Real.exp 1 * Real.sqrt (2 * γ * Lmax + 1) - 1) + 1)
  let KStarLit := Nat.ceil (2 * Real.exp 1 * 2 * (Real.sqrt ((Lmax + γ) / γ) - 1) + 1)
  let iRep := Nat.ceil (max 0 (Real.logb 2 ((KStarRep : ℝ) / K₀)))
  let iLit := Nat.ceil (max 0 (Real.logb 2 ((KStarLit : ℝ) / K₀)))
  have hLmax : Lmax = 101 / 100 := sys2_maxBlockLip
  have hD0 : Optimization.subgradBregmanDiv f 0 (primalSol A b f) 0 = 1 / 2 := sys2_D0
  have hp_pow : (2 ^ p : ℕ) = 1 := by simp [p]
  have hk_eq : Optimization.cumSteps K (2 ^ p) = 1 := by
    rw [hp_pow, Optimization.cumSteps_succ, Optimization.cumSteps_zero]
    simp [K]
  have hr_eq : ∫ ω, Optimization.subgradBregmanDiv f
      (rarbkPrimalD A b f blockOf K 0 ω (2 ^ p)) (primalSol A b f)
      (rarbkPrimalX A b f blockOf K 0 ω (2 ^ p))
      ∂Optimization.uniformIidMeasure 2 = 201 / 404 := by
    have hrew : ∀ ω : ℕ → Fin 2,
        rarbkDualIter A b f blockOf K 0 ω (2 ^ p) =
          Optimization.monotoneRestartStep (dualObj A b f) 0 (arbkDualY A b f blockOf 0 0 ω 1) :=
      fun ω ↦ by
        rw [hp_pow, rarbkDualIter_def, Optimization.restartedApproxIter_succ,
          Optimization.restartedApproxIter_zero]
        simp [K, arbkDualY_def]
    have hD_rew : ∀ ω : ℕ → Fin 2,
        rarbkPrimalD A b f blockOf K 0 ω (2 ^ p) = (matrixCLM A).adjoint
          (Optimization.monotoneRestartStep (dualObj A b f) 0
            (arbkDualY A b f blockOf 0 0 ω 1)) := fun ω ↦ by rw [rarbkPrimalD_def, hrew ω]
    have hX_rew : ∀ ω : ℕ → Fin 2,
        rarbkPrimalX A b f blockOf K 0 ω (2 ^ p) = conjGrad f ((matrixCLM A).adjoint
          (Optimization.monotoneRestartStep (dualObj A b f) 0
            (arbkDualY A b f blockOf 0 0 ω 1))) := fun ω ↦ by rw [rarbkPrimalX_def, hD_rew ω]
    simp_rw [hD_rew, hX_rew]; exact sys2_cond_restart_k1
  have hiRep_eq : iRep = 8 := by
    have hsqrt_gt : (14 : ℝ) < Real.sqrt (2 * γ * Lmax + 1) := by
      rw [hLmax]; refine Real.lt_sqrt_of_sq_lt ?_; dsimp only [γ]; norm_num
    have hsqrt_lt : Real.sqrt (2 * γ * Lmax + 1) < 15 := by
      refine Real.sqrt_lt' (by norm_num) |>.mpr ?_; rw [hLmax]; dsimp only [γ]; norm_num
    have he_gt := Real.exp_one_gt_d9
    have he_lt := Real.exp_one_lt_d9
    have hK_gt : (128 : ℝ) < KStarRep := by
      have h1 : (128 : ℝ) < 2 * 2 * (Real.exp 1 * Real.sqrt (2 * γ * Lmax + 1) - 1) + 1 := by
        nlinarith
      exact h1.trans_le (Nat.le_ceil _)
    have hK_le : KStarRep ≤ 256 := by
      refine Nat.ceil_le.mpr ?_
      have hprod : Real.exp 1 * Real.sqrt (2 * γ * Lmax + 1) ≤ 3 * 15 := by nlinarith
      have h1 : 2 * 2 * (Real.exp 1 * Real.sqrt (2 * γ * Lmax + 1) - 1) + 1 ≤ 256 := by linarith
      simpa using h1
    have hlog_gt : (7 : ℝ) < Real.logb 2 ((KStarRep : ℝ) / K₀) := by
      have hpos : (0 : ℝ) < (KStarRep : ℝ) / K₀ := by positivity
      rw [Real.lt_logb_iff_rpow_lt one_lt_two hpos, show (2 : ℝ) ^ (7 : ℝ) = 128 by norm_num]
      simpa [K₀] using hK_gt
    have hlog_le : Real.logb 2 ((KStarRep : ℝ) / K₀) ≤ 8 := by
      have hpos : (0 : ℝ) < (KStarRep : ℝ) / K₀ := by positivity
      rw [Real.logb_le_iff_le_rpow one_lt_two hpos, show (2 : ℝ) ^ (8 : ℝ) = 256 by norm_num]
      simpa [K₀] using (by exact_mod_cast hK_le : (KStarRep : ℝ) ≤ 256)
    refine Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨?_, ?_⟩
    · simp only [lt_max_iff]; right; linarith
    · simp only [Nat.cast_ofNat, max_le_iff]; exact ⟨by norm_num, hlog_le⟩
  have hiLit_eq : iLit = 1 := by
    have hKStar_eq : KStarLit = 2 := sys2_KStarLit_eq_two
    simp [iLit, KStarLit, hKStar_eq, K₀]
  have hbd_rep : Real.exp (-4 / (((p : ℝ) + 2) * (2 : ℝ) ^ iRep * (K₀ : ℝ))) ^ 1 *
      (1 / 2 : ℝ) < 201 / 404 := by
    rw [pow_one, hiRep_eq, show -4 / (((p : ℝ) + 2) * (2 : ℝ) ^ (8 : ℕ) * (K₀ : ℝ)) =
      -(1 / 128 : ℝ) by simp [p, K₀]; norm_num, Real.exp_neg]
    have hexp_ge : (129 / 128 : ℝ) ≤ Real.exp (1 / 128) := by
      have h := Real.add_one_lt_exp (by norm_num : (1 / 128 : ℝ) ≠ 0); linarith
    have hinv_le : (Real.exp (1 / 128))⁻¹ ≤ 128 / 129 :=
      (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
    nlinarith
  have hbd_lit : Real.exp (-4 / (((p : ℝ) + 2) * (2 : ℝ) ^ iLit * (K₀ : ℝ))) ^ 1 *
      (1 / 2 : ℝ) < 201 / 404 := by
    rw [pow_one, hiLit_eq, show -4 / (((p : ℝ) + 2) * (2 : ℝ) ^ (1 : ℕ) * (K₀ : ℝ)) = -1 by
      simp [p, K₀]; norm_num]
    linarith [Real.exp_neg_one_lt_half]
  refine ⟨Nat.zero_lt_one, rfl, fun j hj ↦ by simp at hj, hk_eq, hiRep_eq, hiLit_eq, ?_, ?_⟩
  · change Real.exp (-4 / (((p : ℝ) + 2) * (2 : ℝ) ^ iRep * (K₀ : ℝ))) ^ k *
        Optimization.subgradBregmanDiv f 0 xHat 0 <
      ∫ ω, Optimization.subgradBregmanDiv f (rarbkPrimalD A b f blockOf K 0 ω (2 ^ p)) xHat
        (rarbkPrimalX A b f blockOf K 0 ω (2 ^ p)) ∂μ
    dsimp only [k]; rw [hk_eq, hD0, hr_eq]; exact hbd_rep
  · change Real.exp (-4 / (((p : ℝ) + 2) * (2 : ℝ) ^ iLit * (K₀ : ℝ))) ^ k *
        Optimization.subgradBregmanDiv f 0 xHat 0 <
      ∫ ω, Optimization.subgradBregmanDiv f (rarbkPrimalD A b f blockOf K 0 ω (2 ^ p)) xHat
        (rarbkPrimalX A b f blockOf K 0 ω (2 ^ p)) ∂μ
    dsimp only [k]; rw [hk_eq, hD0, hr_eq]; exact hbd_lit

end ErratumSection43

end Papers.arxiv_2310_17338
