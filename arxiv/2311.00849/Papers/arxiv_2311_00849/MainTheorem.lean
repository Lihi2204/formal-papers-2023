module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Guo, Shanhui Fan, "Winding number
   criterion for the origin to belong to the numerical range of a matrix on a loop of matrices",
   arXiv:2311.00849, https://arxiv.org/abs/2311.00849. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00849.HomotopyBridge

import PaperLib.Analysis.Spectral.AnalyticPerturbation.KatoRoots

/-!
# Main Theorem: Winding Number Criterion for `0 ∈ W(A(φ))`

This module completes the formalization of Cheng Guo and Shanhui Fan,
*Winding number criterion for the origin to belong to the numerical range of a matrix on a loop
of matrices* (`arXiv:2311.00849v1`):

1. `matrixLoopConcat` and its properties (Section 3, Eqs. (479)–(488)): concatenation of two
   matrix paths `A` and `B` on `[0, 1]`, continuity, invertibility, and winding number additivity
   `wn(A ⋆ B) = wn(A) + wn(B)`.
2. `origin_mem_eigenvalueConvexHull_of_not_dvd_winding` and
   `origin_mem_numericalRange_of_not_dvd_winding` (`\label{theorem:COS}`, Theorem 1): for any
   continuous closed loop `A : [0, 1] → GL(n, ℂ)` with `n ∤ wn(A)`, there exists `φ ∈ [0, 1]`
   such that `0 ∈ conv λ(A(φ)) ⊆ W(A(φ))`.
3. `main_theorem_witness_fin_two`: concrete `2 × 2` diagonal loop
   `A(t) = diag(e^{2π i t}, 1)` demonstrating non-vacuity of all hypotheses and conclusions.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open Polynomial Set
open scoped Matrix

namespace Papers.arxiv_2311_00849

section MatrixLoopConcatenation

variable {n : Type*}

/-- Concatenation `A ⋆ B` of two matrix paths `A, B : ℝ → M_n(ℂ)` on `[0, 1]`
(Section 3, Eq. (479) of `arXiv:2311.00849v1`). -/
def matrixLoopConcat (A B : ℝ → Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  if t ≤ 1 / 2 then A (2 * t) else B (2 * t - 1)

theorem matrixLoopConcat_apply_le {A B : ℝ → Matrix n n ℂ} {t : ℝ} (ht : t ≤ 1 / 2) :
    matrixLoopConcat A B t = A (2 * t) :=
  ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht)

theorem matrixLoopConcat_apply_gt {A B : ℝ → Matrix n n ℂ} {t : ℝ} (ht : ¬ t ≤ 1 / 2) :
    matrixLoopConcat A B t = B (2 * t - 1) :=
  ite_eq_right_iff.mpr fun hle ↦ False.elim (ht hle)

@[simp]
theorem matrixLoopConcat_zero (A B : ℝ → Matrix n n ℂ) :
    matrixLoopConcat A B 0 = A 0 := by
  rw [matrixLoopConcat_apply_le (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero]

@[simp]
theorem matrixLoopConcat_one (A B : ℝ → Matrix n n ℂ) :
    matrixLoopConcat A B 1 = B 1 := by
  rw [matrixLoopConcat_apply_gt (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
  norm_num

/-- Continuity of `matrixLoopConcat A B` on `[0, 1]` when `A 1 = B 0`. -/
theorem continuousOn_matrixLoopConcat {A B : ℝ → Matrix n n ℂ}
    (hjoin : A 1 = B 0)
    (hA : ContinuousOn A (Set.Icc (0 : ℝ) 1))
    (hB : ContinuousOn B (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (matrixLoopConcat A B) (Set.Icc (0 : ℝ) 1) := by
  have hleft : ContinuousOn (matrixLoopConcat A B) (Set.Icc (0 : ℝ) (1 / 2)) := by
    have hm : ContinuousOn (fun t : ℝ ↦ A (2 * t)) (Set.Icc (0 : ℝ) (1 / 2)) :=
      hA.comp (continuous_const.mul continuous_id).continuousOn
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine hm.congr fun t ht ↦ ?_
    have hle : t ≤ 1 / 2 := ht.2
    rw [matrixLoopConcat_apply_le hle]
  have hright : ContinuousOn (matrixLoopConcat A B) (Set.Icc (1 / 2 : ℝ) 1) := by
    have hm : ContinuousOn (fun t : ℝ ↦ B (2 * t - 1)) (Set.Icc (1 / 2 : ℝ) 1) :=
      hB.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine hm.congr fun t ht ↦ ?_
    by_cases hle : t ≤ 1 / 2
    · have ht_half : t = 1 / 2 := le_antisymm hle ht.1
      subst ht_half
      rw [matrixLoopConcat_apply_le le_rfl]
      norm_num
      exact hjoin
    · rw [matrixLoopConcat_apply_gt hle]
  rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
  exact ContinuousOn.union_of_isClosed hleft hright isClosed_Icc isClosed_Icc

section InvertibleConcat

variable [Fintype n] [DecidableEq n]

/-- Invertibility of `matrixLoopConcat A B` on `[0, 1]` when `A` and `B` are invertible on
`[0, 1]`. -/
theorem isUnit_matrixLoopConcat {A B : ℝ → Matrix n n ℂ}
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (A t))
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (B t))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsUnit (matrixLoopConcat A B t) := by
  by_cases hle : t ≤ 1 / 2
  · rw [matrixLoopConcat_apply_le hle]
    exact hA (2 * t) ⟨by linarith [ht.1], by linarith [hle]⟩
  · push Not at hle
    rw [matrixLoopConcat_apply_gt (not_le_of_gt hle)]
    exact hB (2 * t - 1) ⟨by linarith [hle], by linarith [ht.2]⟩

/-- Additivity of the matrix loop winding number under loop concatenation
(Section 3, Eq. (488) of `arXiv:2311.00849v1`): `wn(A ⋆ B) = wn(A) + wn(B)`. -/
theorem matrixLoopWinding_matrixLoopConcat {A B : ℝ → Matrix n n ℂ}
    (hA_closed : A 0 = A 1) (hB_closed : B 0 = B 1) (hjoin : A 1 = B 0)
    (hA_cont : ContinuousOn A (Set.Icc (0 : ℝ) 1))
    (hB_cont : ContinuousOn B (Set.Icc (0 : ℝ) 1))
    (hA_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (A t))
    (hB_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (B t)) :
    matrixLoopWinding (matrixLoopConcat A B) 0 1 =
      matrixLoopWinding A 0 1 + matrixLoopWinding B 0 1 := by
  have hdet : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (matrixLoopConcat A B t).det =
        loopConcat (fun s ↦ (A s).det) (fun s ↦ (B s).det) t := by
    intro t _
    by_cases hle : t ≤ 1 / 2
    · rw [matrixLoopConcat_apply_le hle, loopConcat_apply_le hle]
    · rw [matrixLoopConcat_apply_gt hle, loopConcat_apply_gt hle]
  rw [matrixLoopWinding_def, matrixLoopWinding_def, matrixLoopWinding_def,
    loopWinding_congr zero_le_one hdet]
  exact loopWinding_loopConcat
    (congrArg Matrix.det hA_closed)
    (congrArg Matrix.det hB_closed)
    (congrArg Matrix.det hjoin)
    ((continuous_id.matrix_det).comp_continuousOn hA_cont)
    ((continuous_id.matrix_det).comp_continuousOn hB_cont)
    (fun t ht ↦ ((Matrix.isUnit_iff_isUnit_det (A t)).mp (hA_unit t ht)).ne_zero)
    (fun t ht ↦ ((Matrix.isUnit_iff_isUnit_det (B t)).mp (hB_unit t ht)).ne_zero)

end InvertibleConcat

end MatrixLoopConcatenation

section MainTheoremProof

private theorem exists_perm_of_prod_X_sub_C_eq :
    ∀ {n : ℕ} (a b : Fin n → ℂ),
      (∏ j : Fin n, (X - C (a j))) = ∏ j : Fin n, (X - C (b j)) →
      ∃ α : Equiv.Perm (Fin n), ∀ j : Fin n, a j = b (α j)
  | 0, _, _, _ => ⟨Equiv.refl (Fin 0), fun j ↦ Fin.elim0 j⟩
  | n + 1, a, b, hprod => by
      have heval : (∏ j : Fin (n + 1), (X - C (b j))).eval (a 0) = 0 := by
        rw [← hprod, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at heval
      obtain ⟨k, _, hk0⟩ := heval
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk0
      let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k
      have hσ0 : b (σ 0) = a 0 := by
        simp [σ, hk0]
      have hprod_σ : (∏ j : Fin (n + 1), (X - C (b j))) =
          ∏ j : Fin (n + 1), (X - C (b (σ j))) :=
        (Equiv.prod_comp σ fun j ↦ X - C (b j)).symm
      rw [hprod_σ, Fin.prod_univ_succ, Fin.prod_univ_succ, hσ0] at hprod
      have htail : (∏ i : Fin n, (X - C (a i.succ))) =
          ∏ i : Fin n, (X - C (b (σ i.succ))) :=
        mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (a 0)) hprod
      obtain ⟨τ, hτ⟩ :=
        exists_perm_of_prod_X_sub_C_eq (fun i ↦ a i.succ) (fun i ↦ b (σ i.succ)) htail
      let τ' : Equiv.Perm (Fin (n + 1)) :=
        { toFun := Fin.cons 0 fun i ↦ (τ i).succ
          invFun := Fin.cons 0 fun i ↦ (τ.symm i).succ
          left_inv := fun j ↦ Fin.cases (by simp) (fun i ↦ by simp) j
          right_inv := fun j ↦ Fin.cases (by simp) (fun i ↦ by simp) j }
      refine ⟨τ'.trans σ, fun j ↦ ?_⟩
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp [τ', hσ0]
      · simpa [τ', Equiv.Perm.mul_apply] using hτ i

/-- **Main Theorem (Eigenvalue Convex Hull Form on `Fin n`)**
(Section 1, Theorem 1 `\label{theorem:COS}` & Section 3 of `arXiv:2311.00849v1`):
for any continuous closed loop `A : [0, 1] → GL(n, ℂ)` with `n ∤ wn(A)`, there exists `φ ∈ [0, 1]`
such that `0 ∈ conv λ(A(φ))`. -/
theorem origin_mem_eigenvalueConvexHull_of_not_dvd_winding_fin {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hclosed : A 0 = A 1)
    (hcont : ContinuousOn A (Set.Icc (0 : ℝ) 1))
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (A t))
    (hndvd : ¬ ((n : ℤ) ∣ matrixLoopWinding A 0 1)) :
    ∃ φ ∈ Set.Icc (0 : ℝ) 1, (0 : ℂ) ∈ eigenvalueConvexHull (A φ) := by
  by_contra havoid_all
  push Not at havoid_all
  obtain ⟨lam, hlam_cont, hlam_char⟩ :=
    Matrix.exists_continuous_eigenvalues_Icc (a := 0) (b := 1) hcont
  have hlam_avoid : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (0 : ℂ) ∉ convexHull ℝ (Set.range fun j ↦ lam j t) := by
    intro t ht h0
    have hsub : convexHull ℝ (Set.range fun j ↦ lam j t) ⊆ eigenvalueConvexHull (A t) := by
      refine convexHull_mono ?_
      rintro _ ⟨j, rfl⟩
      rw [mem_eigenvalueSet_iff, hlam_char t ht, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    exact havoid_all t ht (hsub h0)
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 1 := Set.left_mem_Icc.mpr zero_le_one
  have h1_mem : (1 : ℝ) ∈ Set.Icc 0 1 := Set.right_mem_Icc.mpr zero_le_one
  have hchar_eq : (∏ j : Fin n, (X - C (lam j 1))) = ∏ j : Fin n, (X - C (lam j 0)) := by
    rw [← hlam_char 1 h1_mem, ← hlam_char 0 h0_mem, hclosed]
  obtain ⟨α, hα⟩ := exists_perm_of_prod_X_sub_C_eq (fun j ↦ lam j 1) (fun j ↦ lam j 0) hchar_eq
  obtain ⟨U, Λ, hU_unit, hΛ_tri, hΛ_diag, hA0_U⟩ :=
    exists_unitary_upperTriangular_of_charpoly_eq_prod_fin (A 0) (fun j ↦ lam j 0)
      (hlam_char 0 h0_mem)
  have hchar_perm : (A 0).charpoly = ∏ j : Fin n, (X - C (lam (α j) 0)) := by
    rw [hlam_char 0 h0_mem]
    exact (Equiv.prod_comp α fun j ↦ X - C (lam j 0)).symm
  obtain ⟨V, Λ', hV_unit, hΛ'_tri, hΛ'_diag, hA0_V⟩ :=
    exists_unitary_upperTriangular_of_charpoly_eq_prod_fin (A 0) (fun j ↦ lam (α j) 0)
      hchar_perm
  obtain ⟨J, hJ_skew, hJ_exp, _⟩ := exists_skewAdjoint_exp_eq_of_mem_unitaryGroup_fin hU_unit
  obtain ⟨K, hK_skew, hK_exp, _⟩ := exists_skewAdjoint_exp_eq_of_mem_unitaryGroup_fin hV_unit
  let lam0 : Fin n → ℂ := fun j ↦ lam j 0
  let A' : ℝ → Matrix (Fin n) (Fin n) ℂ := bridgePath K J Λ' Λ lam0 α
  let A_tilde : ℝ → Matrix (Fin n) (Fin n) ℂ := matrixLoopConcat A A'
  have hA'0 : A' 0 = A 0 := bridgePath_zero hK_skew hK_exp hA0_V
  have hA'1 : A' 1 = A 0 := bridgePath_one hJ_skew hJ_exp hA0_U
  have hA'_closed : A' 0 = A' 1 := hA'0.trans hA'1.symm
  have hjoin : A 1 = A' 0 := hclosed.symm.trans hA'0.symm
  have hA'_cont : ContinuousOn A' (Set.Icc (0 : ℝ) 1) :=
    (continuous_bridgePath K J Λ' Λ lam0 α).continuousOn
  have hA'_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (A' t) := fun t _ ↦
    bridgePath_isUnit hΛ'_tri hΛ'_diag hΛ_tri hΛ_diag (hlam_avoid 0 h0_mem) t
  have hA_tilde_cont : ContinuousOn A_tilde (Set.Icc (0 : ℝ) 1) :=
    continuousOn_matrixLoopConcat hjoin hcont hA'_cont
  have hA_tilde_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (A_tilde t) := fun t ht ↦
    isUnit_matrixLoopConcat hunit hA'_unit ht
  have hwn_tilde : matrixLoopWinding A_tilde 0 1 = matrixLoopWinding A 0 1 := by
    rw [matrixLoopWinding_matrixLoopConcat hclosed hA'_closed hjoin hcont hA'_cont hunit hA'_unit,
      matrixLoopWinding_bridgePath_eq_zero hΛ'_tri hΛ'_diag hΛ_tri hΛ_diag (hlam_avoid 0 h0_mem),
      add_zero]
  let lam_tilde : Fin n → ℝ → ℂ := fun j t ↦
    if t ≤ 1 / 2 then lam j (2 * t) else bridgeEig lam0 α j (2 * t - 1)
  have hlam_tilde_cont : ∀ j : Fin n, ContinuousOn (lam_tilde j) (Set.Icc (0 : ℝ) 1) := by
    intro j
    have hleft : ContinuousOn (lam_tilde j) (Set.Icc (0 : ℝ) (1 / 2)) := by
      have hm : ContinuousOn (fun t : ℝ ↦ lam j (2 * t)) (Set.Icc (0 : ℝ) (1 / 2)) :=
        (hlam_cont j).comp (continuous_const.mul continuous_id).continuousOn
          fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine hm.congr fun t ht ↦ ?_
      have hle : t ≤ 1 / 2 := ht.2
      simp only [lam_tilde, hle, ↓reduceIte]
    have hright : ContinuousOn (lam_tilde j) (Set.Icc (1 / 2 : ℝ) 1) := by
      have hm : ContinuousOn (fun t : ℝ ↦ bridgeEig lam0 α j (2 * t - 1))
          (Set.Icc (1 / 2 : ℝ) 1) :=
        (continuous_bridgeEig lam0 α j).continuousOn.comp
          ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
          fun _ _ ↦ Set.mem_univ _
      refine hm.congr fun t ht ↦ ?_
      by_cases hle : t ≤ 1 / 2
      · have ht_half : t = 1 / 2 := le_antisymm hle ht.1
        subst ht_half
        simp only [lam_tilde, le_refl, ↓reduceIte]
        norm_num [bridgeEig_zero, lam0, hα j]
      · simp only [lam_tilde, hle, ↓reduceIte]
    rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
    exact ContinuousOn.union_of_isClosed hleft hright isClosed_Icc isClosed_Icc
  have hlam_tilde_closed : ∀ j : Fin n, lam_tilde j 1 = lam_tilde j 0 := by
    intro j
    have h0_le : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h1_not_le : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    simp only [lam_tilde, h0_le, h1_not_le, ↓reduceIte, mul_zero]
    norm_num [bridgeEig_one, lam0]
  have hlam_tilde_char : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (A_tilde t).charpoly = ∏ j : Fin n, (X - C (lam_tilde j t)) := by
    intro t ht
    by_cases hle : t ≤ 1 / 2
    · dsimp only [A_tilde]
      rw [matrixLoopConcat_apply_le hle]
      simp only [lam_tilde, hle, ↓reduceIte]
      exact hlam_char (2 * t) ⟨by linarith [ht.1], by linarith [hle]⟩
    · push Not at hle
      dsimp only [A_tilde]
      rw [matrixLoopConcat_apply_gt (not_le_of_gt hle)]
      simp only [lam_tilde, not_le_of_gt hle, ↓reduceIte]
      exact bridgePath_charpoly (K := K) (J := J) hΛ'_tri hΛ'_diag hΛ_tri hΛ_diag (2 * t - 1)
  have hlam_tilde_avoid : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (0 : ℂ) ∉ convexHull ℝ (Set.range fun j ↦ lam_tilde j t) := by
    intro t ht h0
    by_cases hle : t ≤ 1 / 2
    · have heq : (fun j ↦ lam_tilde j t) = fun j ↦ lam j (2 * t) := by
        ext j
        simp only [lam_tilde, hle, ↓reduceIte]
      rw [heq] at h0
      exact hlam_avoid (2 * t) ⟨by linarith [ht.1], by linarith [hle]⟩ h0
    · push Not at hle
      have heq : (fun j ↦ lam_tilde j t) = fun j ↦ bridgeEig lam0 α j (2 * t - 1) := by
        ext j
        simp only [lam_tilde, not_le_of_gt hle, ↓reduceIte]
      rw [heq] at h0
      exact hlam_avoid 0 h0_mem (bridgeEig_convexHull_subset lam0 α (2 * t - 1) h0)
  have hdvd := dvd_matrixLoopWinding_of_closed_eigenvalues_zero_not_mem_convexHull
    hA_tilde_unit hlam_tilde_cont hlam_tilde_closed hlam_tilde_char hlam_tilde_avoid
  rw [Fintype.card_fin, hwn_tilde] at hdvd
  exact hndvd hdvd

/-- **Main Theorem (Eigenvalue Convex Hull Form)**
(Section 1, Theorem 1 `\label{theorem:COS}` of `arXiv:2311.00849v1`):
for any continuous closed loop `A : [0, 1] → GL(n, ℂ)` with `n ∤ wn(A)`, there exists `φ ∈ [0, 1]`
such that `0 ∈ conv λ(A(φ))`. -/
theorem origin_mem_eigenvalueConvexHull_of_not_dvd_winding
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℂ}
    (hclosed : A 0 = A 1)
    (hcont : ContinuousOn A (Set.Icc (0 : ℝ) 1))
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (A t))
    (hndvd : ¬ ((Fintype.card ι : ℤ) ∣ matrixLoopWinding A 0 1)) :
    ∃ φ ∈ Set.Icc (0 : ℝ) 1, (0 : ℂ) ∈ eigenvalueConvexHull (A φ) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let B : ℝ → Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ :=
    fun t ↦ Matrix.reindex e e (A t)
  have hB_closed : B 0 = B 1 := by simp [B, hclosed]
  have hB_cont : ContinuousOn B (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    exact (continuousOn_pi.mp (continuousOn_pi.mp hcont (e.symm i))) (e.symm j)
  have hB_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (B t) := by
    intro t ht
    have h := hunit t ht
    rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
    simpa [B, Matrix.det_reindex_self] using h
  have hB_wn : matrixLoopWinding B 0 1 = matrixLoopWinding A 0 1 := by
    rw [matrixLoopWinding_def, matrixLoopWinding_def]
    exact loopWinding_congr zero_le_one fun t _ ↦ Matrix.det_reindex_self e (A t)
  rw [← hB_wn] at hndvd
  obtain ⟨φ, hφ, h0⟩ :=
    origin_mem_eigenvalueConvexHull_of_not_dvd_winding_fin hB_closed hB_cont hB_unit hndvd
  refine ⟨φ, hφ, ?_⟩
  have hset : eigenvalueSet (B φ) = eigenvalueSet (A φ) := by
    ext μ
    simp only [B, mem_eigenvalueSet_iff, Matrix.charpoly_reindex]
  simpa only [eigenvalueConvexHull_def, hset] using h0

/-- **Main Theorem (`\label{theorem:COS}`, Theorem 1 of `arXiv:2311.00849v1`)**:
for any continuous closed loop `A : [0, 1] → GL(n, ℂ)` with `n ∤ wn(A)`, there exists `φ ∈ [0, 1]`
such that `0 ∈ W(A(φ))` (the origin belongs to the numerical range of `A(φ)`). -/
theorem origin_mem_numericalRange_of_not_dvd_winding
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℂ}
    (hclosed : A 0 = A 1)
    (hcont : ContinuousOn A (Set.Icc (0 : ℝ) 1))
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (A t))
    (hndvd : ¬ ((Fintype.card ι : ℤ) ∣ matrixLoopWinding A 0 1)) :
    ∃ φ ∈ Set.Icc (0 : ℝ) 1, (0 : ℂ) ∈ (A φ).numericalRange := by
  obtain ⟨φ, hφ, h0⟩ :=
    origin_mem_eigenvalueConvexHull_of_not_dvd_winding hclosed hcont hunit hndvd
  exact ⟨φ, hφ, eigenvalueConvexHull_subset_numericalRange (A φ) h0⟩

/-- Contrapositive form of Theorem 1: if `A : [0, 1] → GL(n, ℂ)` is a
continuous closed loop of sectorial matrices (`IsSectorialMatrix (A t)` for all `t ∈ [0, 1]`),
then `n ∣ wn(A)`. -/
theorem dvd_matrixLoopWinding_of_forall_isSectorialMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℂ}
    (hclosed : A 0 = A 1)
    (hcont : ContinuousOn A (Set.Icc (0 : ℝ) 1))
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (A t))
    (hsect : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSectorialMatrix (A t)) :
    (Fintype.card ι : ℤ) ∣ matrixLoopWinding A 0 1 := by
  by_contra hndvd
  obtain ⟨φ, hφ, h0⟩ :=
    origin_mem_numericalRange_of_not_dvd_winding hclosed hcont hunit hndvd
  exact hsect φ hφ h0

end MainTheoremProof

section NonVacuityWitness

/-- Concrete `2 × 2` loop `A(t) = diag(e^{2π i t}, 1)` satisfying all hypotheses of
`origin_mem_numericalRange_of_not_dvd_winding` with `wn(A) = 1` (`2 ∤ 1`) and
`0 ∈ W(A(1/2))`. -/
def halfTurnDiagLoop (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)), 1]

theorem halfTurnDiagLoop_closed : halfTurnDiagLoop 0 = halfTurnDiagLoop 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [halfTurnDiagLoop, Complex.exp_two_pi_mul_I]

theorem continuous_halfTurnDiagLoop : Continuous halfTurnDiagLoop := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · dsimp [halfTurnDiagLoop, Matrix.diagonal]
    fun_prop
  · simpa [halfTurnDiagLoop] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℂ))
  · simpa [halfTurnDiagLoop] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℂ))
  · simpa [halfTurnDiagLoop] using (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℂ))

theorem isUnit_halfTurnDiagLoop (t : ℝ) : IsUnit (halfTurnDiagLoop t) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simp [halfTurnDiagLoop, Matrix.det_diagonal, Complex.exp_ne_zero]

theorem matrixLoopWinding_halfTurnDiagLoop :
    matrixLoopWinding halfTurnDiagLoop 0 1 = 1 := by
  have hdet : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (halfTurnDiagLoop t).det =
        Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ)) := by
    intro t _
    simp only [halfTurnDiagLoop, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, Int.cast_one]
  rw [matrixLoopWinding_def, loopWinding_congr zero_le_one hdet,
    loopWinding_exp_two_pi_mul_I_mul_int 1]

/-- Joint non-vacuity witness for `origin_mem_numericalRange_of_not_dvd_winding` on `Fin 2`:
`halfTurnDiagLoop` is closed, continuous, invertible everywhere, has `wn(A) = 1` (`2 ∤ 1`),
and satisfies `0 ∈ W(A(φ))` both by Theorem 1 and explicitly at `φ = 1 / 2`. -/
theorem main_theorem_witness_fin_two :
    halfTurnDiagLoop 0 = halfTurnDiagLoop 1 ∧
    ContinuousOn halfTurnDiagLoop (Set.Icc (0 : ℝ) 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (halfTurnDiagLoop t)) ∧
    ¬ ((Fintype.card (Fin 2) : ℤ) ∣ matrixLoopWinding halfTurnDiagLoop 0 1) ∧
    (∃ φ ∈ Set.Icc (0 : ℝ) 1, (0 : ℂ) ∈ (halfTurnDiagLoop φ).numericalRange) ∧
    (0 : ℂ) ∈ (halfTurnDiagLoop (1 / 2)).numericalRange := by
  have hndvd : ¬ ((Fintype.card (Fin 2) : ℤ) ∣ matrixLoopWinding halfTurnDiagLoop 0 1) := by
    rw [Fintype.card_fin, matrixLoopWinding_halfTurnDiagLoop]
    norm_num
  refine ⟨halfTurnDiagLoop_closed, continuous_halfTurnDiagLoop.continuousOn,
    fun t _ ↦ isUnit_halfTurnDiagLoop t, hndvd,
    origin_mem_numericalRange_of_not_dvd_winding halfTurnDiagLoop_closed
      continuous_halfTurnDiagLoop.continuousOn (fun t _ ↦ isUnit_halfTurnDiagLoop t) hndvd,
    ?_⟩
  let u : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)]
  have hu : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [u, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two)]
    have hsq : (Real.sqrt 2)⁻¹ ^ 2 + (Real.sqrt 2)⁻¹ ^ 2 = 1 := by
      rw [inv_pow, Real.sq_sqrt zero_le_two]
      norm_num
    rw [hsq, Real.sqrt_one]
  refine Matrix.mem_numericalRange_iff_exists_dotProduct.mpr ⟨u, hu, ?_⟩
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
    have harg : 2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]
  simp only [u, halfTurnDiagLoop, Fin.sum_univ_two, dotProduct, Matrix.mulVec_diagonal,
    Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hexp, Complex.star_def]
  ring

end NonVacuityWitness

end Papers.arxiv_2311_00849
