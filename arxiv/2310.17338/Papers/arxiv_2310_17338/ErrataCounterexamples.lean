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

public import Papers.arxiv_2310_17338.LinearRestartRates

/-!
# Errata Counterexamples for Dual Formulation and Block BK Rates

Compiling counterexamples on genuine `(PB)` / `(DP)` instances satisfying every standing and local
assumption of Tondji, Necoara, and Lorenz, *Acceleration and restart for the randomized
Bregman-Kaczmarz method* (`arXiv:2310.17338`), refuting literal discrepancies in Sections 3 and
4.2:

1. `Papers.arxiv_2310_17338.not_th_linear_convergence_bk_avg_lip`: on a consistent `6 × 2` system
   (`M = 5`, nonzero rows, `L = ![1, 1, 1, 1, 100]`, `L̄ = 104 / 5`, `α = 0`,
   `tildeSigmaMin A = 1`), the printed `L̄^{1 - α}` factor in `\label{th:linear_convergence_bk}`
   fails both at the explicit `eq:pl_constant` value `γ(x̂) = 1` and at the sharpest error-bound
   constant `γ = 1 / 2`.
2. `Papers.arxiv_2310_17338.not_arbk_primal_only_paper_U`: on `A = 2 I_2`, the literal `U_i`
   update printed in Remark 3.3 diverges from `Aᵀ z^1` and `Aᵀ y^1` after one step.
3. `Papers.arxiv_2310_17338.not_dualObj_neg_sign_prose`: on `A = I_2`, `b = ![1, 0]`, the
   Section 3 prose formula `-f*(Aᵀ y) + bᵀ y` is concave and unbounded below rather than matching
   the dual minimization objective `\label{eq:DP}`.

## Main declarations

- `Papers.arxiv_2310_17338.not_th_linear_convergence_bk_avg_lip`
- `Papers.arxiv_2310_17338.not_arbk_primal_only_paper_U`
- `Papers.arxiv_2310_17338.not_dualObj_neg_sign_prose`

## Source correspondence

Refutes literal statements in `arbk_new.tex`:
- Section 3 prose (line 428) vs `\label{eq:DP}` (line 420)
- Section 3 Remark 3.3 (line 553)
- Section 4.2 `\label{th:linear_convergence_bk}` (`\label{eq:bd_conv}`,
  lines 701–737), Remark 4.9 (line 750), Remark 4.13(1) (line 896)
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

private lemma le_posSingValMin_of_norm_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι κ ℝ} (hInj : Function.Injective A.toEuclideanLin) [Nonempty κ] {c : ℝ}
    (h : ∀ w : EuclideanSpace ℝ κ, c * ‖w‖ ≤ ‖A.toEuclideanLin w‖) :
    c ≤ posSingValMin A := by
  let T := A.toEuclideanLin
  have hrg : Module.finrank ℝ (LinearMap.range T) = Fintype.card κ := by
    rw [LinearMap.finrank_range_of_inj hInj, finrank_euclideanSpace]
  have hsym := T.isSymmetric_adjoint_comp_self
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ κ) = Fintype.card κ := finrank_euclideanSpace
  let b := hsym.eigenvectorBasis hfin
  let k : Fin (Fintype.card κ) := ⟨Fintype.card κ - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  let v : EuclideanSpace ℝ κ := b k
  have hv_norm : ‖v‖ = 1 := b.orthonormal.1 k
  have hTv_sq : ‖T v‖ ^ 2 = posSingValMin A ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪T v, T v⟫_ℝ = posSingValMin A ^ 2
    rw [← LinearMap.adjoint_inner_right]
    have hcomp : LinearMap.adjoint T (T v) = (LinearMap.adjoint T ∘ₗ T) v := rfl
    rw [hcomp]
    have heig : (LinearMap.adjoint T ∘ₗ T) v =
        ((hsym.eigenvalues hfin k : ℝ)) • v := by
      simp [v, b]
    rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one,
      ← T.sq_singularValues_fin hfin k, posSingValMin_def]
    dsimp only [T]
    rw [hrg]
  have hTv : ‖T v‖ = posSingValMin A := by
    have hpos : 0 ≤ posSingValMin A := T.singularValues_nonneg _
    exact (sq_eq_sq₀ (norm_nonneg _) hpos).mp hTv_sq
  have hv_bd := h v
  rw [hv_norm, mul_one, hTv] at hv_bd
  exact hv_bd

end Helpers

section ErratumBKAvgLip

private noncomputable def sys1A : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![1, 0], ![1, 0], ![1, 0], ![10, 0], ![0, 1]]

private noncomputable def sys1B : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![0, 0, 0, 0, 0, 1]

private def sys1BlockOf : Fin 6 → Fin 5 :=
  ![0, 1, 2, 3, 4, 4]

private lemma sys1_row_ne_zero : ∀ r : Fin 6, ∃ c : Fin 2, sys1A r c ≠ 0 :=
  fun r ↦ ⟨if r = 5 then 1 else 0, by fin_cases r <;> simp [sys1A]⟩

private lemma sys1_cons : ∃ x₀, matrixCLM sys1A x₀ = sys1B := by
  refine ⟨WithLp.toLp 2 ![0, 1], ?_⟩
  ext i; fin_cases i <;> simp [sys1A, sys1B, matrixCLM_apply]

private lemma sys1_surj : Function.Surjective sys1BlockOf :=
  fun j ↦ ⟨⟨j.1, by omega⟩, by fin_cases j <;> rfl⟩

private lemma sys1_primalSol :
    primalSol sys1A sys1B (sparseBregmanObj 0) = WithLp.toLp 2 ![0, 1] := by
  symm
  rw [← primalSol_eq_iff zero_lt_one sys1_cons (strongConvexOn_sparseBregmanObj le_rfl)]
  have hfeas : matrixCLM sys1A (WithLp.toLp 2 ![0, 1]) = sys1B := by
    ext i; fin_cases i <;> simp [sys1A, sys1B, matrixCLM_apply]
  refine ⟨hfeas, fun z hz ↦ ?_⟩
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 6) ↦ u 0) hz
  have h5 := congrArg (fun u : EuclideanSpace ℝ (Fin 6) ↦ u 5) hz
  simp only [sys1A, sys1B, matrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h5
  norm_num at h0 h5
  have hz_eq : z = WithLp.toLp 2 ![0, 1] := by
    ext j; fin_cases j <;> simp [h0, h5]
  rw [hz_eq]

private lemma sys1_blockLip :
    blockLip sys1A sys1BlockOf = ![1, 1, 1, 1, 100] := by
  have hsum_blk : ∀ (i : Fin 5) (g : Fin 6 → ℝ),
      (∑ r : Optimization.partitionBlockIndex sys1BlockOf i, g r.1) =
        ∑ r : Fin 6, if sys1BlockOf r = i then g r else 0 := fun i g ↦ by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter (fun r : Fin 6 ↦ sys1BlockOf r = i))
      (p := fun r : Fin 6 ↦ sys1BlockOf r = i) (fun _ ↦ by simp) g).symm
  have heval : ∀ (i : Fin 5) (x : EuclideanSpace ℝ (Fin 2)),
      ‖blockMatrixCLM sys1A sys1BlockOf i x‖ ^ 2 =
        if i = 4 then 100 * (x 0) ^ 2 + (x 1) ^ 2 else (x 0) ^ 2 := fun i x ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsq : ∀ r : Optimization.partitionBlockIndex sys1BlockOf i,
        ((blockMatrixCLM sys1A sys1BlockOf i x) r) ^ 2 = ((matrixCLM sys1A x) r.1) ^ 2 :=
      fun r ↦ by rw [blockMatrixCLM_apply]
    simp_rw [hsq]
    rw [hsum_blk i (fun r : Fin 6 ↦ ((matrixCLM sys1A x) r) ^ 2), Fin.sum_univ_six]
    simp only [sys1A, matrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp [sys1BlockOf]; ring
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hv : ‖v‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [v]
  have hnorm_lt4 : ∀ (i : Fin 5), i ≠ 4 → ‖blockMatrixCLM sys1A sys1BlockOf i‖ = 1 :=
    fun i hi ↦ by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
        have hsq : ‖blockMatrixCLM sys1A sys1BlockOf i x‖ ^ 2 ≤ (1 * ‖x‖) ^ 2 := by
          rw [heval i x]; simp only [hi, ↓reduceIte]
          rw [one_mul, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          nlinarith [sq_nonneg (x 1)]
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))).mp hsq
      · have hTv : ‖blockMatrixCLM sys1A sys1BlockOf i v‖ = 1 := by
          have hsq : ‖blockMatrixCLM sys1A sys1BlockOf i v‖ ^ 2 = 1 ^ 2 := by
            rw [heval i v]; simp only [hi, ↓reduceIte]; simp [v]
          exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
        have hop := (blockMatrixCLM sys1A sys1BlockOf i).le_opNorm v
        rwa [hv, mul_one, hTv] at hop
  have hnorm_4 : ‖blockMatrixCLM sys1A sys1BlockOf 4‖ = 10 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
      have hsq : ‖blockMatrixCLM sys1A sys1BlockOf 4 x‖ ^ 2 ≤ (10 * ‖x‖) ^ 2 := by
        rw [heval 4 x]; simp only [↓reduceIte]
        rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        nlinarith [sq_nonneg (x 1)]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp hsq
    · have hTv : ‖blockMatrixCLM sys1A sys1BlockOf 4 v‖ = 10 := by
        have hsq : ‖blockMatrixCLM sys1A sys1BlockOf 4 v‖ ^ 2 = 10 ^ 2 := by
          rw [heval 4 v]; simp only [↓reduceIte]; simp [v]; norm_num
        exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
      have hop := (blockMatrixCLM sys1A sys1BlockOf 4).le_opNorm v
      rwa [hv, mul_one, hTv] at hop
  ext i
  fin_cases i <;>
    simp [blockLip_def, hnorm_4, hnorm_lt4 0 (by decide), hnorm_lt4 1 (by decide),
      hnorm_lt4 2 (by decide), hnorm_lt4 3 (by decide)];
    norm_num

private lemma sys1_tildeSigmaMin : tildeSigmaMin sys1A = 1 := by
  let AJ (J : Finset (Fin 2)) : Matrix (Fin 6) J ℝ :=
    sys1A.submatrix id (fun j : J ↦ j.1)
  have hlower : ∀ J : Finset (Fin 2), AJ J ≠ 0 → 1 ≤ posSingValMin (AJ J) := fun J hJ ↦ by
    have hJne : J.Nonempty := by
      by_contra hJe
      rw [Finset.not_nonempty_iff_eq_empty] at hJe
      apply hJ; ext i j; exfalso; have hj := j.2; simp [hJe] at hj
    have : Nonempty J := hJne.to_subtype
    have hnorm_lb : ∀ w : EuclideanSpace ℝ J, 1 * ‖w‖ ≤ ‖(AJ J).toEuclideanLin w‖ := fun w ↦ by
      have hsq : (1 * ‖w‖) ^ 2 ≤ ‖(AJ J).toEuclideanLin w‖ ^ 2 := by
        rw [one_mul, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        have hcol_orth : ∀ (i : Fin 6) {j₁ j₂ : Fin 2}, j₁ ≠ j₂ →
            sys1A i j₁ * sys1A i j₂ = 0 := fun i j₁ j₂ hne ↦ by
          fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all [sys1A]
        have hcol_ge : ∀ j : Fin 2, 1 ≤ ∑ i : Fin 6, sys1A i j ^ 2 := fun j ↦ by
          fin_cases j <;> (rw [Fin.sum_univ_six]; simp [sys1A]); norm_num
        have hcoord : ∀ i : Fin 6,
            ((AJ J).toEuclideanLin w) i = ∑ j : J, sys1A i j.1 * w j := fun i ↦ by
          simp [AJ, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        have hrow_sq : ∀ i : Fin 6,
            (((AJ J).toEuclideanLin w) i) ^ 2 = ∑ j : J, sys1A i j.1 ^ 2 * (w j) ^ 2 :=
          fun i ↦ by
            rw [hcoord i, sq, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single j]
            · ring
            · intro k _ hkj
              have hk : j.1 ≠ k.1 := fun heq ↦ hkj (Subtype.ext heq.symm)
              calc (sys1A i j.1 * w j) * (sys1A i k.1 * w k)
                  = (sys1A i j.1 * sys1A i k.1) * (w j * w k) := by ring
                _ = 0 * (w j * w k) := by rw [hcol_orth i hk]
                _ = 0 := zero_mul _
            · intro hj; exact absurd (Finset.mem_univ j) hj
        simp_rw [hrow_sq]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← Finset.sum_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcol_ge j.1) (sq_nonneg (w j))
      exact (sq_le_sq₀ (mul_nonneg zero_le_one (norm_nonneg _)) (norm_nonneg _)).mp hsq
    have hInj : Function.Injective (AJ J).toEuclideanLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      have hbd := hnorm_lb w
      rw [hw, norm_zero, one_mul] at hbd
      exact norm_eq_zero.mp (le_antisymm hbd (norm_nonneg _))
    exact le_posSingValMin_of_norm_le hInj hnorm_lb
  refine le_antisymm ?_ ?_
  · rw [tildeSigmaMin_def]
    let J1 : Finset (Fin 2) := {1}
    have hJ1_ne : AJ J1 ≠ 0 := by
      intro h0
      have h5 := congrArg (fun M : Matrix (Fin 6) J1 ℝ ↦ M 5 ⟨1, by simp [J1]⟩) h0
      simp [AJ, sys1A] at h5
    have hJ1_sum : ∀ g : J1 → ℝ, (∑ j : J1, g j) = g ⟨1, by simp [J1]⟩ := fun g ↦ by
      rw [Finset.sum_eq_single ⟨1, by simp [J1]⟩]
      · intro ⟨k, hk⟩ _ hne
        exact absurd (Subtype.ext (Finset.mem_singleton.mp
          (show k ∈ ({1} : Finset (Fin 2)) from hk))) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    have hJ1_inj : Function.Injective (AJ J1).toEuclideanLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      have h5 := congrArg (fun z : EuclideanSpace ℝ (Fin 6) ↦ z 5) hw
      have heq : (AJ J1).toEuclideanLin w 5 = w ⟨1, by simp [J1]⟩ := by
        simp only [AJ, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.submatrix_apply, id_eq]
        rw [hJ1_sum]; simp [sys1A]
      rw [heq] at h5
      simp only [WithLp.ofLp_zero, Pi.zero_apply] at h5
      ext ⟨j, hj⟩
      have hj1 : j = 1 := Finset.mem_singleton.mp hj
      subst hj1; exact h5
    have : Nonempty J1 := ⟨1, by simp [J1]⟩
    let w1 : EuclideanSpace ℝ J1 := WithLp.toLp 2 (fun _ ↦ 1)
    have hmul := posSingValMin_mul_norm_le (AJ J1) hJ1_inj w1
    have hw1_norm : ‖w1‖ = 1 := by
      rw [EuclideanSpace.norm_eq, hJ1_sum]; simp [w1]
    have hTw1_norm : ‖(AJ J1).toEuclideanLin w1‖ = 1 := by
      have hsq : ‖(AJ J1).toEuclideanLin w1‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_six]
        have hrow : ∀ i : Fin 6, ((AJ J1).toEuclideanLin w1) i = sys1A i 1 := fun i ↦ by
          simp only [AJ, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Matrix.submatrix_apply, id_eq]
          rw [hJ1_sum]; simp [w1]
        simp_rw [hrow, sys1A]; norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    rw [hw1_norm, mul_one, hTw1_norm] at hmul
    have hbd : BddBelow ((fun J : Finset (Fin 2) ↦ posSingValMin (AJ J)) ''
        {J : Finset (Fin 2) | AJ J ≠ 0}) :=
      ⟨0, by rintro _ ⟨J, _, rfl⟩; exact LinearMap.singularValues_nonneg _ _⟩
    exact (csInf_le hbd ⟨J1, hJ1_ne, rfl⟩).trans hmul
  · rw [tildeSigmaMin_def]
    have hne : ({J : Finset (Fin 2) | AJ J ≠ 0}).Nonempty := by
      refine ⟨{1}, fun h0 ↦ ?_⟩
      have h5 := congrArg (fun M : Matrix (Fin 6) ({1} : Finset (Fin 2)) ℝ ↦
        M 5 ⟨1, by simp⟩) h0
      simp [AJ, sys1A] at h5
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨J, hJ, rfl⟩
    exact hlower J hJ

private lemma sys1_dualObj_val (y : EuclideanSpace ℝ (Fin 6)) :
    dualObj sys1A sys1B (sparseBregmanObj 0) y =
      (1 / 2 : ℝ) * ((y 0 + y 1 + y 2 + y 3 + 10 * y 4) ^ 2 + (y 5 - 1) ^ 2) - 1 / 2 := by
  rw [dualObj_apply, conjReal_sparseZero]
  have hAdj : (matrixCLM sys1A).adjoint y =
      WithLp.toLp 2 ![y 0 + y 1 + y 2 + y 3 + 10 * y 4, y 5] := by
    rw [matrixCLM_adjoint, matrixCLM_apply]
    ext j
    fin_cases j <;> simp [sys1A, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  have hnorm : ‖(matrixCLM sys1A).adjoint y‖ ^ 2 =
      (y 0 + y 1 + y 2 + y 3 + 10 * y 4) ^ 2 + (y 5) ^ 2 := by
    rw [hAdj, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  have hin : ⟪sys1B, y⟫_ℝ = y 5 := by
    rw [PiLp.inner_apply, Fin.sum_univ_six]; simp [sys1B]
  rw [hnorm, hin]
  ring

private lemma sys1_dualGrad_val (y : EuclideanSpace ℝ (Fin 6)) :
    let s := y 0 + y 1 + y 2 + y 3 + 10 * y 4
    dualGrad sys1A sys1B (sparseBregmanObj 0) y =
      WithLp.toLp 2 ![s, s, s, s, 10 * s, y 5 - 1] := by
  intro s
  rw [dualGrad_apply, conjGrad_sparseZero, id_eq]
  have hAdj : (matrixCLM sys1A).adjoint y = WithLp.toLp 2 ![s, y 5] := by
    rw [matrixCLM_adjoint, matrixCLM_apply]
    ext j
    fin_cases j <;> simp [sys1A, Matrix.mulVec, dotProduct, Fin.sum_univ_six, s]
  rw [hAdj]
  ext i
  fin_cases i <;> simp [sys1A, sys1B, matrixCLM_apply]; ring

private lemma sys1_error_bound (γ : ℝ) (hγ : 1 / 2 ≤ γ) :
    IsPolyakLojasiewiczOn (dualObj sys1A sys1B (sparseBregmanObj 0))
      (dualGrad sys1A sys1B (sparseBregmanObj 0)) Set.univ
      (dualOptVal sys1A sys1B (sparseBregmanObj 0)) (1 / (2 * γ)) ∧
    ∀ (x d : EuclideanSpace ℝ (Fin 2)),
      d ∈ Optimization.hilbertSubdiff (sparseBregmanObj 0) x →
      d ∈ LinearMap.range (matrixCLM sys1A).adjoint.toLinearMap →
      Optimization.subgradBregmanDiv (sparseBregmanObj 0) d
        (primalSol sys1A sys1B (sparseBregmanObj 0)) x ≤ γ * ‖matrixCLM sys1A x - sys1B‖ ^ 2 := by
  have hf := strongConvexOn_sparseBregmanObj (n := 2) le_rfl
  have hopt := exists_dualOpt_and_primalDual_eq zero_lt_one sys1A sys1B sys1_cons hf
  have hval : dualOptVal sys1A sys1B (sparseBregmanObj 0) = -1 / 2 := by
    rw [hopt.2.1, sys1_primalSol, sparseBregmanObj_apply, Optimization.weightedL1_zero_weight,
      zero_add, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hlow : ∀ y, dualOptVal sys1A sys1B (sparseBregmanObj 0) ≤
      dualObj sys1A sys1B (sparseBregmanObj 0) y := fun y ↦ by
    rw [hopt.2.1]
    exact weakDuality_primalDual zero_lt_one hf (primalSol_spec zero_lt_one sys1A sys1B
      sys1_cons hf).1 y
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by norm_num) hγ
  have hden : 1 / (2 * (1 / (2 * γ))) = γ := by field_simp [hγ_pos.ne']
  obtain ⟨yOpt, hyOpt⟩ := hopt.1
  have hyOpt_val : dualObj sys1A sys1B (sparseBregmanObj 0) yOpt =
      dualOptVal sys1A sys1B (sparseBregmanObj 0) := by
    rw [hopt.2.1]; exact (hopt.2.2.1 yOpt).mp hyOpt
  refine ⟨⟨by positivity, ⟨yOpt, Set.mem_univ yOpt, hyOpt_val⟩, fun y _ ↦ hlow y,
    hasFDerivAt_dualObj zero_lt_one sys1A sys1B hf, fun y _ ↦ ?_⟩, fun x d hd _ ↦ ?_⟩
  · rw [hden, hval, sys1_dualObj_val, sys1_dualGrad_val]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_six]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    set s := y 0 + y 1 + y 2 + y 3 + 10 * y 4
    have hpl1 : (1 / 2 : ℝ) * (s ^ 2 + (y 5 - 1) ^ 2) ≤
        (1 / 2 : ℝ) * (104 * s ^ 2 + (y 5 - 1) ^ 2) := by
      nlinarith [sq_nonneg s]
    have hnorm_sum : (s ^ 2 + (s ^ 2 + (s ^ 2 + (s ^ 2 + ((10 * s) ^ 2 + (y 5 - 1) ^ 2))))) =
        104 * s ^ 2 + (y 5 - 1) ^ 2 := by ring
    have hpos_sum : 0 ≤ 104 * s ^ 2 + (y 5 - 1) ^ 2 := by positivity
    nlinarith
  · have hdx : d = x := by
      have h := (mem_hilbertSubdiff_iff_conjGrad_eq zero_lt_one hf d x).mp hd
      rwa [conjGrad_sparseZero] at h
    subst hdx
    rw [sys1_primalSol, subgradBregmanDiv_sparseBregmanObj_zero]
    have hbg : (1 / 2 : ℝ) * ‖d - WithLp.toLp 2 ![0, 1]‖ ^ 2 =
        (1 / 2 : ℝ) * ((d 0) ^ 2 + (d 1 - 1) ^ 2) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    have hres : ‖matrixCLM sys1A d - sys1B‖ ^ 2 = 104 * (d 0) ^ 2 + (d 1 - 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_six]
      simp [sys1A, sys1B, matrixCLM_apply, dotProduct, Fin.sum_univ_two]
      ring
    rw [hbg, hres]
    nlinarith [sq_nonneg (d 0), sq_nonneg (d 1 - 1)]

/-- **Erratum counterexample for `th:linear_convergence_bk` (`eq:bd_conv`, `eq:it_conv`)**: on a
consistent `6 × 2` system with nonzero rows, `M = 5`, `L = ![1, 1, 1, 1, 100]` (`L̄ = 104 / 5`),
`α = 0`, `f(x) = (1/2)‖x‖₂²`, and `y₀ = 0`, the exact `eq:pl_constant` constant equals `γ = 1`
(and the sharpest error-bound constant is `γ = 1/2`). For both `γ = 1` and `γ = 1/2`, after one
step of `BK`, `𝔼[D_f^{d¹}(x¹, x̂)] = 49801 / 100000`, strictly exceeding the printed
`(1 - (2 M γ L̄_α L̄^{1 - α})⁻¹) D_f^{d₀}(x₀, x̂)` bound (and likewise for `‖x¹ - x̂‖₂²`). -/
theorem not_th_linear_convergence_bk_avg_lip :
    let A : Matrix (Fin 6) (Fin 2) ℝ :=
      Matrix.of ![![1, 0], ![1, 0], ![1, 0], ![1, 0], ![10, 0], ![0, 1]]
    let b : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, 0, 0, 0, 0, 1]
    let blockOf : Fin 6 → Fin 5 := ![0, 1, 2, 3, 4, 4]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := sparseBregmanObj 0
    let L := blockLip A blockOf
    let hL := blockLip_pos A (fun r ↦ ⟨if r = 5 then 1 else 0, by fin_cases r <;> simp [A]⟩)
      blockOf (fun j ↦ ⟨⟨j.1, by omega⟩, by fin_cases j <;> rfl⟩)
    let μ := Optimization.iidSampleMeasure (Optimization.alphaBlockPMF L hL 0)
    let xHat := primalSol A b f
    let γExp := (tildeSigmaMin A ^ 2)⁻¹ * ((absMinNz xHat + 2 * 0) / absMinNz xHat)
    (∀ r : Fin 6, ∃ c : Fin 2, A r c ≠ 0) ∧
      (∃ x₀, matrixCLM A x₀ = b) ∧
      Function.Surjective blockOf ∧
      StrongConvexOn Set.univ (1 : ℝ) f ∧
      IsSubdiffCalmAt f xHat ∧
      HasLinearSubdiffGrowth f ∧
      IsLinearlyRegular (Optimization.hilbertSubdiff f xHat)
        (LinearMap.range (matrixCLM A).adjoint.toLinearMap : Set (EuclideanSpace ℝ (Fin 2))) ∧
      γExp = 1 ∧
      (∀ γ ∈ ({(1 / 2 : ℝ), 1} : Set ℝ),
        IsPolyakLojasiewiczOn (dualObj A b f) (dualGrad A b f) Set.univ
          (dualOptVal A b f) (1 / (2 * γ)) ∧
        (1 - 1 / (2 * (5 : ℝ) * γ * Optimization.meanBlockLip L 0 *
            Optimization.meanBlockLip L 1 ^ (1 - (0 : ℝ)))) *
          Optimization.subgradBregmanDiv f 0 xHat 0 <
          ∫ ω, Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf 0 ω 1) xHat
            (bkPrimalX A b f blockOf 0 ω 1) ∂μ ∧
        2 * (1 - 1 / (2 * (5 : ℝ) * γ * Optimization.meanBlockLip L 0 *
            Optimization.meanBlockLip L 1 ^ (1 - (0 : ℝ)))) ^ 1 *
          Optimization.subgradBregmanDiv f 0 xHat 0 <
          ∫ ω, ‖bkPrimalX A b f blockOf 0 ω 1 - xHat‖ ^ 2 ∂μ) := by
  dsimp only
  let A := sys1A
  let b := sys1B
  let blockOf := sys1BlockOf
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := sparseBregmanObj 0
  let L := blockLip A blockOf
  let hL : ∀ i, 0 < blockLip A blockOf i := blockLip_pos A sys1_row_ne_zero blockOf sys1_surj
  let μ := Optimization.iidSampleMeasure (Optimization.alphaBlockPMF L hL 0)
  let xHat := primalSol A b f
  have hopt := exists_dualOpt_and_primalDual_eq zero_lt_one A b sys1_cons
    (strongConvexOn_sparseBregmanObj le_rfl)
  obtain ⟨yOpt, hyOpt⟩ := hopt.1
  have hreg : IsLinearlyRegular (Optimization.hilbertSubdiff f xHat)
      (LinearMap.range (matrixCLM A).adjoint.toLinearMap : Set (EuclideanSpace ℝ (Fin 2))) :=
    isLinearlyRegular_subdiff_sparseBregmanObj_range_adjoint le_rfl (matrixCLM A)
      ⟨(matrixCLM A).adjoint yOpt, (hopt.2.2.2 yOpt hyOpt).2, yOpt, rfl⟩
  have hx_val : xHat = WithLp.toLp 2 ![0, 1] := sys1_primalSol
  have hγ_exp : (tildeSigmaMin A ^ 2)⁻¹ * ((absMinNz xHat + 2 * 0) / absMinNz xHat) = 1 := by
    have hx_ne : xHat ≠ 0 := by
      intro h0
      have h5 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
      rw [hx_val] at h5
      simp at h5
    have hxmin : 0 < absMinNz xHat := absMinNz_pos hx_ne
    rw [sys1_tildeSigmaMin, mul_zero, add_zero, div_self hxmin.ne']
    norm_num
  have hD0 : Optimization.subgradBregmanDiv f 0 xHat 0 = 1 / 2 := by
    dsimp only [f]
    rw [hx_val, subgradBregmanDiv_sparseBregmanObj_zero, zero_sub, norm_neg,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hpmf : Optimization.alphaBlockPMF L hL 0 = Optimization.uniformFinPMF 5 :=
    Optimization.alphaBlockPMF_zero L hL
  have hint_eq : ∫ ω, Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf 0 ω 1) xHat
      (bkPrimalX A b f blockOf 0 ω 1) ∂μ = 49801 / 100000 := by
    have hpoint : ∀ ω : ℕ → Fin 5,
        Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf 0 ω 1) xHat
          (bkPrimalX A b f blockOf 0 ω 1) =
        dualObj A b f (bkDualIter A b f blockOf 0 ω 1) - dualOptVal A b f := fun ω ↦ by
      have h0d : (0 : EuclideanSpace ℝ (Fin 2)) = (matrixCLM A).adjoint 0 := by simp
      obtain ⟨hd, hx⟩ := bkPrimal_eq_dual A b f blockOf 0 ω 1
      rw [h0d, hd, hx]
      exact (subgradBregmanDiv_eq_dualObj_sub zero_lt_one sys1_cons
        (strongConvexOn_sparseBregmanObj le_rfl) _).2
    simp_rw [hpoint]
    let U := Optimization.partitionBlockU blockOf
    let F : (Fin 1 → Fin 5) → ℝ := fun u ↦
      dualObj A b f (Optimization.rbcdStep U L (dualGrad A b f) (u 0) 0) - dualOptVal A b f
    have hrew : (fun ω ↦ dualObj A b f (bkDualIter A b f blockOf 0 ω 1) - dualOptVal A b f) =
        fun ω ↦ F (Optimization.prefixView 1 ω) := by
      ext ω; rfl
    rw [hrew]
    dsimp only [μ]
    rw [Optimization.iidSampleMeasure_def, hpmf, Optimization.integral_comp_prefixView]
    let e : Fin 5 ≃ (Fin 1 → Fin 5) :=
      { toFun := fun a _ ↦ a
        invFun := fun u ↦ u 0
        left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ by ext i; fin_cases i; rfl }
    rw [← Equiv.sum_comp e, Fin.sum_univ_five]
    have hstep_lt : ∀ i : Fin 5, i ≠ 4 →
        Optimization.rbcdStep U L (dualGrad A b f) i 0 = 0 := fun i hi ↦ by
      have hgrad0 : dualGrad A b f 0 = WithLp.toLp 2 ![0, 0, 0, 0, 0, -1] := by
        rw [sys1_dualGrad_val]; ext r; fin_cases r <;> simp
      rw [Optimization.rbcdStep_apply, hgrad0]
      have hadj0 : (U i).adjoint (WithLp.toLp 2 ![0, 0, 0, 0, 0, -1]) = 0 := by
        ext ⟨r, hr⟩
        rw [Optimization.adjoint_partitionBlockU_apply]
        have hr5 : r ≠ 5 := fun h5 ↦ hi (by subst h5; simpa [blockOf, sys1BlockOf] using hr.symm)
        fin_cases r <;> simp_all
      rw [hadj0, map_zero, smul_zero, sub_zero]
    have hstep_4 : Optimization.rbcdStep U L (dualGrad A b f) 4 0 =
        WithLp.toLp 2 ![0, 0, 0, 0, 0, 1 / 100] := by
      have hgrad0 : dualGrad A b f 0 = WithLp.toLp 2 ![0, 0, 0, 0, 0, -1] := by
        rw [sys1_dualGrad_val]; ext r; fin_cases r <;> simp
      have hL4 : L 4 = 100 := by dsimp only [L, A, blockOf]; rw [sys1_blockLip]; rfl
      rw [Optimization.rbcdStep_apply, hL4, hgrad0]
      ext r
      change (0 : EuclideanSpace ℝ (Fin 6)) r -
          (100 : ℝ)⁻¹ * Optimization.partitionBlockU blockOf 4
            ((Optimization.partitionBlockU blockOf 4).adjoint (WithLp.toLp 2 ![0, 0, 0, 0, 0, -1]))
            r = (WithLp.toLp 2 ![0, 0, 0, 0, 0, 1 / 100] : EuclideanSpace ℝ (Fin 6)) r
      rw [Optimization.partitionBlockU_apply]
      fin_cases r
      · simp [blockOf, sys1BlockOf]
      · simp [blockOf, sys1BlockOf]
      · simp [blockOf, sys1BlockOf]
      · simp [blockOf, sys1BlockOf]
      · split_ifs with hr
        · rw [Optimization.adjoint_partitionBlockU_apply]; simp
        · exact absurd rfl hr
      · split_ifs with hr
        · rw [Optimization.adjoint_partitionBlockU_apply]; simp
        · exact absurd rfl hr
    have hval_opt : dualOptVal A b f = -1 / 2 := by
      dsimp only [A, b, f]
      rw [hopt.2.1, sys1_primalSol, sparseBregmanObj_apply, Optimization.weightedL1_zero_weight,
        zero_add, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num
    have hlt_val : ∀ i : Fin 5, i ≠ 4 → F (e i) = 1 / 2 := fun i hi ↦ by
      change dualObj sys1A sys1B (sparseBregmanObj 0)
          (Optimization.rbcdStep U L (dualGrad A b f) i 0) - dualOptVal A b f = 1 / 2
      rw [hstep_lt i hi, hval_opt, sys1_dualObj_val]; norm_num
    have h4_val : F (e 4) = 9801 / 20000 := by
      change dualObj sys1A sys1B (sparseBregmanObj 0)
          (Optimization.rbcdStep U L (dualGrad A b f) 4 0) - dualOptVal A b f = 9801 / 20000
      rw [hstep_4, hval_opt, sys1_dualObj_val]; norm_num
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
      Optimization.uniformFinPMF_apply, smul_eq_mul, hlt_val 0 (by decide), hlt_val 1 (by decide),
      hlt_val 2 (by decide), hlt_val 3 (by decide), h4_val]
    norm_num
  have hnorm_eq : ∫ ω, ‖bkPrimalX A b f blockOf 0 ω 1 - xHat‖ ^ 2 ∂μ = 2 * (49801 / 100000) := by
    have hpt : ∀ ω : ℕ → Fin 5,
        ‖bkPrimalX A b f blockOf 0 ω 1 - xHat‖ ^ 2 =
          2 * Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf 0 ω 1) xHat
            (bkPrimalX A b f blockOf 0 ω 1) := fun ω ↦ by
      have hdx : bkPrimalD A b f blockOf 0 ω 1 = bkPrimalX A b f blockOf 0 ω 1 := by
        rw [bkPrimalX_apply, conjGrad_sparseZero, id_eq]
      rw [hdx, subgradBregmanDiv_sparseBregmanObj_zero]; ring
    simp_rw [hpt, integral_const_mul, hint_eq]
  have hmean0 : Optimization.meanBlockLip L 0 = 1 := Optimization.meanBlockLip_zero L
  have hmean1 : Optimization.meanBlockLip L 1 = 104 / 5 := by
    dsimp only [L]
    rw [Optimization.meanBlockLip_def, sys1_blockLip, Fin.sum_univ_five]
    norm_num
  have hbd1 : ∀ γ ∈ ({(1 / 2 : ℝ), 1} : Set ℝ),
      (1 - 1 / (2 * (5 : ℝ) * γ * Optimization.meanBlockLip L 0 *
          Optimization.meanBlockLip L 1 ^ (1 - (0 : ℝ)))) *
        Optimization.subgradBregmanDiv f 0 xHat 0 <
      ∫ ω, Optimization.subgradBregmanDiv f (bkPrimalD A b f blockOf 0 ω 1) xHat
        (bkPrimalX A b f blockOf 0 ω 1) ∂μ := fun γ hγ ↦ by
    rw [hmean0, hmean1, hD0, hint_eq]
    rcases hγ with rfl | rfl <;> norm_num
  have hbd2 : ∀ γ ∈ ({(1 / 2 : ℝ), 1} : Set ℝ),
      2 * (1 - 1 / (2 * (5 : ℝ) * γ * Optimization.meanBlockLip L 0 *
          Optimization.meanBlockLip L 1 ^ (1 - (0 : ℝ)))) ^ 1 *
        Optimization.subgradBregmanDiv f 0 xHat 0 <
      ∫ ω, ‖bkPrimalX A b f blockOf 0 ω 1 - xHat‖ ^ 2 ∂μ := fun γ hγ ↦ by
    rw [hmean0, hmean1, hD0, hnorm_eq]
    rcases hγ with rfl | rfl <;> norm_num
  refine ⟨sys1_row_ne_zero, sys1_cons, sys1_surj, strongConvexOn_sparseBregmanObj le_rfl,
    isSubdiffCalmAt_sparseBregmanObj le_rfl _, hasLinearSubdiffGrowth_sparseBregmanObj le_rfl,
    hreg, hγ_exp, fun γ hγ ↦ ⟨(sys1_error_bound _ (by
      rcases hγ with rfl | rfl <;> norm_num)).1, hbd1 γ hγ, hbd2 γ hγ⟩⟩

end ErratumBKAvgLip

section ErratumSection3

/-- Literal primal-only `ARBK` step replacing `A_{(i)}ᵀ = Aᵀ U_i` by `U_i` in the update for
`t^{k+1}` when `m = n`. -/
private noncomputable def arbkPrimalOnlyPaperStep {m M : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (blockOf : Fin m → Fin M) (θ : ℝ) (i : Fin M)
    (state : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
  let c := (1 - θ) • state.1 + θ • state.2
  let tNext := state.2 - ((M : ℝ) * θ * blockLip A blockOf i)⁻¹ •
    Optimization.partitionBlockU blockOf i
      (blockMatrixCLM A blockOf i (conjGrad f c) -
        (Optimization.partitionBlockU blockOf i).adjoint b)
  let dNext := c + ((M : ℝ) * θ) • (tNext - state.2)
  (dNext, tNext)

/-- **Erratum counterexample for the literal `U_i` primal-only `ARBK` update**: on `A = 2 I_2`,
`b = ![2, 0]`, `blockOf = id`, `f(x) = (1/2)‖x‖₂²`, starting from `y₀ = z₀ = d₀ = t₀ = 0`, replacing
`A_{(i)}ᵀ = Aᵀ U_i` by `U_i` in `t^{k+1}` violates both `d¹ = Aᵀ y¹` and `t¹ = Aᵀ z¹` after one
step. -/
theorem not_arbk_primal_only_paper_U :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let blockOf : Fin 2 → Fin 2 := id
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := sparseBregmanObj 0
    let ω : ℕ → Fin 2 := fun _ ↦ 0
    let θ₀ : ℝ := (2 : ℝ)⁻¹
    let c : EuclideanSpace ℝ (Fin 2) := (1 - θ₀) • 0 + θ₀ • 0
    let t1 : EuclideanSpace ℝ (Fin 2) := (0 : EuclideanSpace ℝ (Fin 2)) -
      ((2 : ℝ) * θ₀ * blockLip A blockOf (ω 0))⁻¹ •
        Optimization.partitionBlockU blockOf (ω 0)
          (blockMatrixCLM A blockOf (ω 0) (conjGrad f c) -
            (Optimization.partitionBlockU blockOf (ω 0)).adjoint b)
    let d1 : EuclideanSpace ℝ (Fin 2) := c + ((2 : ℝ) * θ₀) • (t1 - 0)
    d1 ≠ (matrixCLM A).adjoint (arbkDualY A b f blockOf 0 0 ω 1) ∧
      t1 ≠ (matrixCLM A).adjoint (arbkDualZ A b f blockOf 0 0 ω 1) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let blockOf : Fin 2 → Fin 2 := id
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := sparseBregmanObj 0
  let ω : ℕ → Fin 2 := fun _ ↦ 0
  have hL0 : blockLip A blockOf 0 = 4 := by
    have hsum : ∀ x : EuclideanSpace ℝ (Fin 2),
        ‖blockMatrixCLM A blockOf 0 x‖ ^ 2 = (2 * x 0) ^ 2 := fun x ↦ by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single ⟨0, rfl⟩]
      · simp [blockMatrixCLM_apply, A, matrixCLM_apply, Matrix.mulVec, dotProduct]
      · intro r _ hr; exact absurd (Subtype.ext r.2) hr
      · intro h; exact absurd (Finset.mem_univ (⟨0, rfl⟩ : Optimization.partitionBlockIndex id 0)) h
    have hnorm : ‖blockMatrixCLM A blockOf 0‖ = 2 := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
        have hsq : ‖blockMatrixCLM A blockOf 0 x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
          rw [hsum x, mul_pow (2 : ℝ) ‖x‖ 2, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          nlinarith [sq_nonneg (x 1)]
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp hsq
      · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
        have hv : ‖v‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [v]
        have hTv : ‖blockMatrixCLM A blockOf 0 v‖ = 2 := by
          have hsq : ‖blockMatrixCLM A blockOf 0 v‖ ^ 2 = 2 ^ 2 := by rw [hsum v]; simp [v]
          exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
        have hop := (blockMatrixCLM A blockOf 0).le_opNorm v
        rwa [hv, mul_one, hTv] at hop
    rw [blockLip_def, hnorm]; norm_num
  have hpaper_t : (arbkPrimalOnlyPaperStep A b f blockOf ((2 : ℝ)⁻¹) (ω 0) (0, 0)).2 =
      WithLp.toLp 2 ![1 / 2, 0] := by
    rw [arbkPrimalOnlyPaperStep]
    have hv : (1 - (2 : ℝ)⁻¹) • (0 : EuclideanSpace ℝ (Fin 2)) + (2 : ℝ)⁻¹ • 0 = 0 := by module
    have hc : conjGrad f 0 = 0 := by dsimp only [f]; rw [conjGrad_sparseZero, id_eq]
    simp only [hv, hc, map_zero, zero_sub, hL0, ω]
    ext r; fin_cases r
    · simp [Optimization.partitionBlockU_apply, Optimization.adjoint_partitionBlockU_apply,
        blockOf, b]
      norm_num
    · simp [Optimization.partitionBlockU_apply, blockOf]
  have hpaper_d : (arbkPrimalOnlyPaperStep A b f blockOf ((2 : ℝ)⁻¹) (ω 0) (0, 0)).1 =
      WithLp.toLp 2 ![1 / 2, 0] := by
    rw [arbkPrimalOnlyPaperStep]
    have hv : (1 - (2 : ℝ)⁻¹) • (0 : EuclideanSpace ℝ (Fin 2)) + (2 : ℝ)⁻¹ • 0 = 0 := by module
    have ht : (0 : EuclideanSpace ℝ (Fin 2)) -
        (((2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ * blockLip A blockOf (ω 0))⁻¹ •
          Optimization.partitionBlockU blockOf (ω 0)
            (blockMatrixCLM A blockOf (ω 0) (conjGrad f 0) -
              (Optimization.partitionBlockU blockOf (ω 0)).adjoint b) =
        WithLp.toLp 2 ![1 / 2, 0] := by
      simpa only [arbkPrimalOnlyPaperStep, hv] using hpaper_t
    simp only [hv]
    rw [ht, sub_zero, zero_add, show ((2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, one_smul]
  have hdual_step : Optimization.approxIter (Optimization.partitionBlockU blockOf)
      (blockLip A blockOf) (dualGrad A b f) 0 0 ω 1 =
      (WithLp.toLp 2 ![1 / 2, 0], WithLp.toLp 2 ![1 / 2, 0]) := by
    rw [Optimization.approxIter_succ, Optimization.approxIter_zero, Optimization.tsengTheta_zero,
      Optimization.approxStep_def]
    dsimp only
    have hv : (1 - ((2 : ℕ) : ℝ)⁻¹) • (0 : EuclideanSpace ℝ (Fin 2)) +
        ((2 : ℕ) : ℝ)⁻¹ • 0 = 0 := by module
    have hgrad0 : dualGrad A b f 0 = WithLp.toLp 2 ![-2, 0] := by
      rw [dualGrad_apply, conjGrad_sparseZero]
      ext r; fin_cases r <;> simp [b]
    rw [hv, hL0, hgrad0]
    have hz : (0 : EuclideanSpace ℝ (Fin 2)) -
        (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)⁻¹ * 4)⁻¹ • Optimization.partitionBlockU blockOf (ω 0)
          ((Optimization.partitionBlockU blockOf (ω 0)).adjoint (WithLp.toLp 2 ![-2, 0])) =
        WithLp.toLp 2 ![1 / 2, 0] := by
      ext r; fin_cases r
      · simp [ω, Optimization.partitionBlockU_apply, Optimization.adjoint_partitionBlockU_apply,
          blockOf]
        norm_num
      · simp [ω, Optimization.partitionBlockU_apply, blockOf]
    rw [hz, sub_zero, show ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)⁻¹ = 1 by norm_num, one_smul, zero_add]
  have hdual_z : (matrixCLM A).adjoint (arbkDualZ A b f blockOf 0 0 ω 1) =
      WithLp.toLp 2 ![1, 0] := by
    rw [arbkDualZ_def, Optimization.approxZ_def, hdual_step, matrixCLM_adjoint, matrixCLM_apply]
    ext r; fin_cases r <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdual_y : (matrixCLM A).adjoint (arbkDualY A b f blockOf 0 0 ω 1) =
      WithLp.toLp 2 ![1, 0] := by
    rw [arbkDualY_def, Optimization.approxY_def, hdual_step, matrixCLM_adjoint, matrixCLM_apply]
    ext r; fin_cases r <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change (arbkPrimalOnlyPaperStep A b f blockOf ((2 : ℝ)⁻¹) (ω 0) (0, 0)).1 ≠
      (matrixCLM A).adjoint (arbkDualY A b f blockOf 0 0 ω 1) ∧
    (arbkPrimalOnlyPaperStep A b f blockOf ((2 : ℝ)⁻¹) (ω 0) (0, 0)).2 ≠
      (matrixCLM A).adjoint (arbkDualZ A b f blockOf 0 0 ω 1)
  refine ⟨?_, ?_⟩
  · rw [hpaper_d, hdual_y]
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    norm_num at h0
  · rw [hpaper_t, hdual_z]
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    norm_num at h0

/-- **Erratum counterexample for the negated dual prose sign**: on `A = I_2`, `b = ![1, 0]`,
`f(x) = (1/2)‖x‖₂²`, the formula `Ψ_neg(y) = -f*(Aᵀ y) + bᵀ y` is strictly concave and unbounded
below (whereas `dualObj A b f` is convex and attains its global minimum `-1 / 2` at `b`). -/
theorem not_dualObj_neg_sign_prose :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := sparseBregmanObj 0
    let psiNeg : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ -conjReal f ((matrixCLM A).adjoint y) + ⟪b, y⟫_ℝ
    ¬ BddBelow (Set.range psiNeg) ∧
      ¬ ConvexOn ℝ Set.univ psiNeg ∧
      psiNeg (WithLp.toLp 2 ![3, 0]) < psiNeg b ∧
      dualOptVal A b f = dualObj A b f b := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := sparseBregmanObj 0
  let psiNeg : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ -conjReal f ((matrixCLM A).adjoint y) + ⟪b, y⟫_ℝ
  have hAdj_id : ∀ y : EuclideanSpace ℝ (Fin 2), (matrixCLM A).adjoint y = y := fun y ↦ by
    rw [matrixCLM_adjoint, matrixCLM_apply]
    ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpsi_val : ∀ t : ℝ, psiNeg (WithLp.toLp 2 ![t, 0]) = -(1 / 2 : ℝ) * t ^ 2 + t := fun t ↦ by
    dsimp only [psiNeg]
    rw [hAdj_id, conjReal_sparseZero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp [b]
  have hnot_bdd : ¬ BddBelow (Set.range psiNeg) := by
    rintro ⟨M, hM⟩
    let t : ℝ := max 2 (|M| + 3)
    have hle := hM ⟨WithLp.toLp 2 ![t, 0], rfl⟩
    rw [hpsi_val t] at hle
    have ht2 : 2 ≤ t := le_max_left _ _
    have htM : |M| + 3 ≤ t := le_max_right _ _
    have hlt : -(1 / 2 : ℝ) * t ^ 2 + t < M := by
      have hsq : t ≤ (1 / 2 : ℝ) * t ^ 2 := by nlinarith
      have hquad : -(1 / 2 : ℝ) * t ^ 2 + t ≤ 2 - t := by nlinarith
      linarith [neg_le_abs M]
    linarith
  have hnot_conv : ¬ ConvexOn ℝ Set.univ psiNeg := by
    intro hconv
    have h := hconv.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
      (Set.mem_univ (WithLp.toLp 2 ![2, 0]))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) +
        (1 / 2 : ℝ) • WithLp.toLp 2 ![2, 0] = WithLp.toLp 2 ![1, 0] := by
      ext i; fin_cases i <;> simp
    have h0 : psiNeg (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
      have hz : (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 0] := by
        ext i; fin_cases i <;> simp
      rw [hz, hpsi_val]; norm_num
    rw [hmid, hpsi_val 1, h0, hpsi_val 2] at h
    norm_num at h
  have hlt_b : psiNeg (WithLp.toLp 2 ![3, 0]) < psiNeg b := by
    have hb_eq : b = WithLp.toLp 2 ![1, 0] := rfl
    rw [hb_eq, hpsi_val 3, hpsi_val 1]
    norm_num
  have hopt_b : dualOptVal A b f = dualObj A b f b := by
    have hcons : ∃ x₀, matrixCLM A x₀ = b :=
      ⟨b, by ext i; fin_cases i <;> simp [A, matrixCLM_apply]⟩
    have hf := strongConvexOn_sparseBregmanObj (n := 2) le_rfl
    have hopt := exists_dualOpt_and_primalDual_eq zero_lt_one A b hcons hf
    have hmin : b ∈ dualOptSet A b f := by
      rw [mem_dualOptSet_iff]
      intro z
      rw [dualObj_apply, dualObj_apply, hAdj_id, hAdj_id, conjReal_sparseZero, conjReal_sparseZero]
      have hid : ∀ u : EuclideanSpace ℝ (Fin 2),
          (1 / 2 : ℝ) * ‖u‖ ^ 2 - ⟪b, u⟫_ℝ = (1 / 2 : ℝ) * ‖u - b‖ ^ 2 - (1 / 2 : ℝ) * ‖b‖ ^ 2 :=
        fun u ↦ by rw [norm_sub_sq_real, real_inner_comm]; ring
      rw [hid b, hid z, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
      linarith [sq_nonneg ‖z - b‖]
    rw [hopt.2.1, ((hopt.2.2.1 b).mp hmin)]
  exact ⟨hnot_bdd, hnot_conv, hlt_b, hopt_b⟩

end ErratumSection3

end Papers.arxiv_2310_17338
