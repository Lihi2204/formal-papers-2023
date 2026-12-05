/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Yan Li and Liping Zhang, "RIP-based Performance Guarantee for Low Rank Matrix Recovery via
L_{*-F} Minimization", arXiv:2308.03642v1 (2023-08-07), https://arxiv.org/abs/2308.03642v1.
Original paper copyright (c) 2023 the authors, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors or licensor is implied.
See README.md. -/

public import Papers.arxiv_2308_03642.ConstrainedRecovery
public import Papers.arxiv_2308_03642.SimultaneousSVD

/-!
# Counterexamples and Intended-Domain Non-Vacuity Witnesses (`arXiv:2308.03642v1`)

Concrete, machine-checked counterexamples and joint intended-domain witnesses for
Yan Li and Liping Zhang, *RIP-based Performance Guarantee for Low Rank Matrix Recovery via
$L_{*-F}$ Minimization* (`arXiv:2308.03642v1`), inside `namespace LowRankLStarF`:

1. **Counterexample to the unscaled Frobenius-tail bounds** (`N = 484`, `r = 8`, `k = 16`,
   `A = Matrix.traceZeroProjVec 484`, `X⁰ = diag(2 [×8], -1 [×476])`, `b = A X⁰ ≠ 0`,
   `X* = X⁰ + I_{484} = diag(3 [×8], 0 [×476])`):
   - Satisfies every hypothesis of Theorem `\ref{rip_exact}`, the $\delta_{4r}$ Corollary, and
     the noisy Theorem (`ε = 0`) on genuine operators in $\mathbb{R}^{484 \times 484} \to
     \mathbb{R}^{484^2 - 1}$ with $b \ne 0$.
   - `X*` globally minimizes $L_{*-F}$ over `{X | A X = b}`, attains `frobNorm (X⁰ - X*) = 22`,
     and satisfies `α * frobNorm (X⁰ - X⁰_r) < frobNorm (X⁰ - X*)` for every full SVD `D` of
     `X⁰` and both constants `α` and `α̂`, showing the nuclear norm factor
     `Matrix.nuclearNorm (X⁰ - X⁰_r)` is essential when `rank(X⁰) > r`.
2. **Counterexample to the uncoupled column-set simultaneous SVD wording** (`2 × 2`):
   - Explicit `2 × 2` matrices `X = diag(1, 0)`, `Y = E_{01}`, and linear map
     `A(M) = (M 0 0 + M 0 1, M 1 0, M 1 1)`, `b = (1, 0, 0) ≠ 0`, showing that separate
     column-set equalities `{U_{X,i}} = {U_{Y,i}}` and `{V_{X,j}} = {V_{Y,j}}` allow a
     column permutation to place a nonzero off-diagonal singular value outside the main
     diagonal, breaking the `Y = U_X D(π(σ(Y))) V_Xᵀ` claim and the uncoupled locally sparse
     formulation.
3. **Intended-domain non-vacuity witnesses**:
   - Concrete `2 × 2` realization for `IsUniqueMinRankSol` / `IsUniqueExactLStarFSol`.

## Main declarations

* `LowRankLStarF.counterexampleMatX0`, `LowRankLStarF.counterexampleMatXStar`,
  `LowRankLStarF.counterexampleMap`, `LowRankLStarF.counterexampleB`,
  `LowRankLStarF.exists_counterexample_ripExact_frobTail`,
  `LowRankLStarF.exists_counterexample_cor4r_frobTail`.
* `LowRankLStarF.colSetMatX`, `LowRankLStarF.colSetMatY`, `LowRankLStarF.colSetMap`,
  `LowRankLStarF.colSetVecB`, `LowRankLStarF.colSetSimultaneousSVD_disproof`.
* `LowRankLStarF.exists_uniqueMinRank_exact_witness_fin_two`.

## Source correspondence

Corresponds to the verified discrepancies in `README.md#formalization-notes` for
`main.tex` (`arXiv:2308.03642v1`) lines 904, 1034, 1244, 1420,
and 1431.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace LowRankLStarF

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Disproof of the Unscaled Frobenius-Tail Bounds at `N = 484`, `r = 8`, `k = 16` -/

section FrobeniusTailCounterexample

/-- Diagonal entries of `X⁰ = diag(2 [×8], -1 [×476])` in `ℝ^{484 × 484}`. -/
def counterexampleX0Diag (i : Fin 484) : ℝ :=
  if i.1 < 8 then 2 else -1

/-- True matrix `X⁰ = diag(2 [×8], -1 [×476])` in `ℝ^{484 × 484}`. -/
def counterexampleMatX0 : Matrix (Fin 484) (Fin 484) ℝ :=
  Matrix.diagonal counterexampleX0Diag

/-- Candidate perturbation matrix `X* = diag(3 [×8], 0 [×476]) = X⁰ + 1` in `ℝ^{484 × 484}`. -/
def counterexampleMatXStar : Matrix (Fin 484) (Fin 484) ℝ :=
  Matrix.diagonal fun i : Fin 484 ↦ if i.1 < 8 then (3 : ℝ) else 0

/-- Measurement operator `Matrix.traceZeroProjVec 484 : ℝ^{484×484} →ₗ[ℝ] ℝ^{484^2 - 1}`. -/
noncomputable def counterexampleMap :
    Matrix (Fin 484) (Fin 484) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin (484 * 484 - 1)) :=
  Matrix.traceZeroProjVec 484

/-- Measurement vector `b = counterexampleMap counterexampleMatX0 ≠ 0`. -/
noncomputable def counterexampleB : EuclideanSpace ℝ (Fin (484 * 484 - 1)) :=
  counterexampleMap counterexampleMatX0

/-- Identity shift relation `counterexampleMatXStar = counterexampleMatX0 + 1`. -/
lemma counterexampleMatXStar_eq_add_one :
    counterexampleMatXStar = counterexampleMatX0 + 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.1 < 8 <;>
      simp [counterexampleMatXStar, counterexampleMatX0, counterexampleX0Diag, hi]; norm_num
  · simp [counterexampleMatXStar, counterexampleMatX0, Matrix.diagonal_apply_ne _ hij,
      Matrix.one_apply_ne hij]

/-- Feasibility `counterexampleMap counterexampleMatXStar = counterexampleB` of the rank-`8`
perturbation `X* = X⁰ + 1`. -/
theorem counterexampleMap_counterexampleMatXStar :
    counterexampleMap counterexampleMatXStar = counterexampleB := by
  have h1 : Matrix.traceZeroProj 484 (1 : Matrix (Fin 484) (Fin 484) ℝ) = 0 := by
    rw [Matrix.traceZeroProj_apply, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hmap1 : counterexampleMap (1 : Matrix (Fin 484) (Fin 484) ℝ) = 0 := by
    rw [← norm_eq_zero, counterexampleMap, Matrix.norm_traceZeroProjVec, h1, norm_zero]
  rw [counterexampleMatXStar_eq_add_one, map_add, hmap1, add_zero]
  rfl

/-- The measurement right-hand side `counterexampleB` is nonzero. -/
theorem counterexampleB_ne_zero : counterexampleB ≠ 0 := by
  intro h0
  have hnorm0 : ‖counterexampleMap counterexampleMatX0‖ = 0 := by
    rw [← counterexampleB, h0, norm_zero]
  rw [counterexampleMap, Matrix.norm_traceZeroProjVec] at hnorm0
  have hproj0 : Matrix.traceZeroProj 484 counterexampleMatX0 = 0 := norm_eq_zero.mp hnorm0
  have h00 := congrFun (congrFun hproj0 0) 0
  have h88 := congrFun (congrFun hproj0 8) 8
  have hdiff : Matrix.traceZeroProj 484 counterexampleMatX0 0 0 -
      Matrix.traceZeroProj 484 counterexampleMatX0 8 8 = 0 := by
    rw [h00, h88]; simp
  simp only [Matrix.traceZeroProj_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_eq, counterexampleMatX0, Matrix.diagonal_apply_eq,
    counterexampleX0Diag] at hdiff
  norm_num at hdiff

private lemma eq_add_smul_one_of_counterexampleMap_eq {X : Matrix (Fin 484) (Fin 484) ℝ}
    (hX : counterexampleMap X = counterexampleB) :
    ∃ t : ℝ, X = counterexampleMatX0 + t • (1 : Matrix (Fin 484) (Fin 484) ℝ) := by
  have hdiff : counterexampleMap (X - counterexampleMatX0) = 0 := by
    rw [map_sub, hX, counterexampleB, sub_self]
  have hnorm : ‖counterexampleMap (X - counterexampleMatX0)‖ = 0 := by rw [hdiff, norm_zero]
  rw [counterexampleMap, Matrix.norm_traceZeroProjVec] at hnorm
  have hproj : Matrix.traceZeroProj 484 (X - counterexampleMatX0) = 0 := norm_eq_zero.mp hnorm
  refine ⟨(X - counterexampleMatX0).trace / 484, ?_⟩
  have hsub : X - counterexampleMatX0 =
      ((X - counterexampleMatX0).trace / 484) • (1 : Matrix (Fin 484) (Fin 484) ℝ) := by
    have hz : (X - counterexampleMatX0) -
        ((X - counterexampleMatX0).trace / (484 : ℕ)) • (1 : Matrix (Fin 484) (Fin 484) ℝ) = 0 := by
      simpa only [Matrix.traceZeroProj_apply] using hproj
    simpa [Nat.cast_ofNat] using sub_eq_zero.mp hz
  exact eq_add_of_sub_eq' hsub

private lemma sum_fin_484_ite (a b : ℝ) :
    ∑ i : Fin 484, (if i.1 < 8 then a else b) = 8 * a + 476 * b := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin 484 ↦ i.1 < 8)
      (Finset.univ.filter fun i : Fin 484 ↦ ¬ i.1 < 8) := by
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
  have hunion : (Finset.univ.filter fun i : Fin 484 ↦ i.1 < 8) ∪
      (Finset.univ.filter fun i : Fin 484 ↦ ¬ i.1 < 8) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (i.1 < 8)
  have hcard1 : (Finset.univ.filter fun i : Fin 484 ↦ i.1 < 8).card = 8 := by
    rw [Fin.card_filter_val_lt, min_eq_right (by norm_num)]
  have hcard2 : (Finset.univ.filter fun i : Fin 484 ↦ ¬ i.1 < 8).card = 476 := by
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hcard1] at htot
    omega
  rw [← hunion, Finset.sum_union hdisj]
  have hs1 : ∑ i ∈ Finset.univ.filter fun i : Fin 484 ↦ i.1 < 8,
      (if i.1 < 8 then a else b) = 8 * a := by
    have hcon : ∀ i ∈ Finset.univ.filter (fun i : Fin 484 ↦ i.1 < 8),
        (if i.1 < 8 then a else b) = a := fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, hcard1, nsmul_eq_mul]
    norm_num
  have hs2 : ∑ i ∈ Finset.univ.filter fun i : Fin 484 ↦ ¬ i.1 < 8,
      (if i.1 < 8 then a else b) = 476 * b := by
    have hcon : ∀ i ∈ Finset.univ.filter (fun i : Fin 484 ↦ ¬ i.1 < 8),
        (if i.1 < 8 then a else b) = b := fun i hi ↦ ite_eq_right (Finset.mem_filter.mp hi).2
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, hcard2, nsmul_eq_mul]
    norm_num
  rw [hs1, hs2]

private lemma lStarF_counterexample_line (t : ℝ) :
    lStarF (counterexampleMatX0 + t • (1 : Matrix (Fin 484) (Fin 484) ℝ)) =
      (8 * |2 + t| + 476 * |t - 1|) -
        Real.sqrt (8 * (2 + t) ^ 2 + 476 * (t - 1) ^ 2) := by
  have hdiag : counterexampleMatX0 + t • (1 : Matrix (Fin 484) (Fin 484) ℝ) =
      Matrix.diagonal (fun i : Fin 484 ↦ if i.1 < 8 then 2 + t else -1 + t) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i.1 < 8 <;>
        simp [counterexampleMatX0, counterexampleX0Diag, hi]
    · simp [counterexampleMatX0, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hdiag, lStarF_def, Matrix.nuclearNorm_diagonal]
  have hnn : ∑ i : Fin 484, |if i.1 < 8 then 2 + t else -1 + t| =
      8 * |2 + t| + 476 * |t - 1| := by
    have heq : ∑ i : Fin 484, |if i.1 < 8 then 2 + t else -1 + t| =
        ∑ i : Fin 484, (if i.1 < 8 then |2 + t| else |t - 1|) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rfl
      · rw [show (-1 : ℝ) + t = t - 1 by ring]
    rw [heq]
    exact sum_fin_484_ite |2 + t| |t - 1|
  have hfrob : ‖Matrix.diagonal (fun i : Fin 484 ↦ if i.1 < 8 then 2 + t else -1 + t)‖ =
      Real.sqrt (8 * (2 + t) ^ 2 + 476 * (t - 1) ^ 2) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    have hsum : ∑ i : Fin 484, ∑ j : Fin 484,
        (Matrix.diagonal (fun i : Fin 484 ↦ if i.1 < 8 then 2 + t else -1 + t) i j) *
          (Matrix.diagonal (fun i : Fin 484 ↦ if i.1 < 8 then 2 + t else -1 + t) i j) =
        ∑ i : Fin 484, (if i.1 < 8 then (2 + t) ^ 2 else (t - 1) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.diagonal_apply_ne _ hji.symm])
        (by simp)]
      by_cases hi : i.1 < 8
      · simp [hi, sq]
      · simp [hi, sq, show (-1 + t) * (-1 + t) = (t - 1) ^ 2 by ring]
    rw [hsum]
    exact sum_fin_484_ite ((2 + t) ^ 2) ((t - 1) ^ 2)
  rw [hnn, hfrob]

/-- `counterexampleMatXStar` globally minimizes `lStarF` over
`{X | counterexampleMap X = counterexampleB}`. -/
theorem isExactLStarFSol_counterexampleMatXStar :
    IsExactLStarFSol counterexampleMap counterexampleB counterexampleMatXStar := by
  refine ⟨counterexampleMap_counterexampleMatXStar, fun Y hY ↦ ?_⟩
  rcases eq_add_smul_one_of_counterexampleMap_eq hY with ⟨t, rfl⟩
  rw [counterexampleMatXStar_eq_add_one,
    show counterexampleMatX0 + (1 : Matrix (Fin 484) (Fin 484) ℝ) =
      counterexampleMatX0 + (1 : ℝ) • (1 : Matrix (Fin 484) (Fin 484) ℝ) by simp,
    lStarF_counterexample_line 1, lStarF_counterexample_line t]
  have h1_val : (8 * |2 + (1 : ℝ)| + 476 * |(1 : ℝ) - 1|) -
      Real.sqrt (8 * (2 + (1 : ℝ)) ^ 2 + 476 * ((1 : ℝ) - 1) ^ 2) =
      3 * (8 - Real.sqrt 8) := by
    have hsq : Real.sqrt (8 * 9) = 3 * Real.sqrt 8 := by
      rw [show (8 : ℝ) * 9 = 3 ^ 2 * 8 by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    have hrad : (8 : ℝ) * (2 + (1 : ℝ)) ^ 2 + 476 * ((1 : ℝ) - 1) ^ 2 = 8 * 9 := by norm_num
    have hlin : (8 : ℝ) * |2 + (1 : ℝ)| + 476 * |(1 : ℝ) - 1| = 24 := by norm_num
    rw [hrad, hlin, hsq]
    ring
  rw [h1_val]
  have htri : Real.sqrt (8 * (2 + t) ^ 2 + 476 * (t - 1) ^ 2) ≤
      Real.sqrt 8 * |2 + t| + Real.sqrt 476 * |t - 1| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq_exp : (Real.sqrt 8 * |2 + t| + Real.sqrt 476 * |t - 1|) ^ 2 =
        8 * (2 + t) ^ 2 + 476 * (t - 1) ^ 2 +
          2 * (Real.sqrt 8 * |2 + t|) * (Real.sqrt 476 * |t - 1|) := by
      calc (Real.sqrt 8 * |2 + t| + Real.sqrt 476 * |t - 1|) ^ 2
          = (Real.sqrt 8) ^ 2 * |2 + t| ^ 2 + (Real.sqrt 476) ^ 2 * |t - 1| ^ 2 +
              2 * (Real.sqrt 8 * |2 + t|) * (Real.sqrt 476 * |t - 1|) := by ring
        _ = 8 * (2 + t) ^ 2 + 476 * (t - 1) ^ 2 +
              2 * (Real.sqrt 8 * |2 + t|) * (Real.sqrt 476 * |t - 1|) := by
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), sq_abs, sq_abs]
    have hcross : 0 ≤ 2 * (Real.sqrt 8 * |2 + t|) * (Real.sqrt 476 * |t - 1|) := by positivity
    linarith
  have hgap_1 : Real.sqrt 8 ≤ 8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hgap_2 : 8 - Real.sqrt 8 ≤ 476 - Real.sqrt 476 := by
    have h476 : Real.sqrt 476 ≤ 22 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h8 : 0 ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
    linarith
  have habs_sum : 3 ≤ |2 + t| + |t - 1| := by
    have h3 : |(3 : ℝ)| ≤ |2 + t| + |-(t - 1)| := by
      simpa only [show (2 + t) + -(t - 1) = (3 : ℝ) by ring] using abs_add_le (2 + t) (-(t - 1))
    rw [abs_neg] at h3
    linarith [show |(3 : ℝ)| = 3 by norm_num]
  nlinarith [abs_nonneg (2 + t), abs_nonneg (t - 1)]

/-- Exact Frobenius recovery error `frobNorm (counterexampleMatX0 - counterexampleMatXStar) = 22`.
-/
theorem frobNorm_counterexample_sub :
    frobNorm (counterexampleMatX0 - counterexampleMatXStar) = 22 := by
  have hdiff :
      counterexampleMatX0 - counterexampleMatXStar = -(1 : Matrix (Fin 484) (Fin 484) ℝ) := by
    rw [counterexampleMatXStar_eq_add_one]; abel
  rw [hdiff, frobNorm_neg, frobNorm_def]
  refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- Every full SVD `D` of `counterexampleMatX0` has rank-`8` Frobenius tail norm `√476`. -/
theorem counterexample_svd_tail_frob_le {D : Matrix.FullSVD 484 484}
    (hD : D.IsFullSVD counterexampleMatX0) :
    frobNorm (counterexampleMatX0 - svdRankTrunc D 8) = Real.sqrt 476 := by
  have hdiag_sv : ∀ i : Fin 484, singularValuesVec counterexampleMatX0 i =
      if i.1 < 8 then 2 else 1 := by
    let signs : Matrix (Fin 484) (Fin 484) ℝ :=
      Matrix.diagonal fun i : Fin 484 ↦ if i.1 < 8 then (1 : ℝ) else -1
    let sv : Fin 484 → ℝ := fun i : Fin 484 ↦ if i.1 < 8 then 2 else 1
    let D0 : Matrix.FullSVD 484 484 := ⟨signs, sv, 1⟩
    have hD0_is : D0.IsFullSVD counterexampleMatX0 := by
      refine ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mpr ?_, OneMemClass.one_mem _,
        fun i ↦ by change 0 ≤ sv i; dsimp [sv]; split_ifs <;> norm_num,
        fun i j hij ↦ by
          change sv j ≤ sv i
          dsimp [sv]
          split_ifs with hi hj hj <;> norm_num
          exact False.elim (hj (Nat.lt_of_le_of_lt hij hi)), ?_⟩
      · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij; by_cases hi : i.1 < 8 <;> simp [hi]
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      · rw [Matrix.FullSVD.eval_def, Matrix.transpose_one, Matrix.mul_one,
          fullSVD_sigmaMatrix_eq_rectDiag]
        have hdiag_sv_mat : rectDiag 484 484 sv = Matrix.diagonal sv := by
          ext i j
          rw [rectDiag_apply]
          by_cases hij : i = j
          · subst hij; rw [dite_eq_left rfl, Matrix.diagonal_apply_eq]
          · rw [dite_eq_right (Fin.val_ne_of_ne hij), Matrix.diagonal_apply_ne _ hij]
        have hD0s : D0.s = sv := rfl
        have hD0U : D0.U = signs := rfl
        rw [hD0U, hD0s, hdiag_sv_mat, Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          rw [Matrix.diagonal_apply_eq, counterexampleMatX0, Matrix.diagonal_apply_eq,
            counterexampleX0Diag]
          dsimp [signs, sv]
          split_ifs <;> norm_num
        · rw [Matrix.diagonal_apply_ne _ hij, counterexampleMatX0, Matrix.diagonal_apply_ne _ hij]
    intro i
    have heq := fullSVD_s_eq_singularValuesVec hD0_is
    exact congrFun heq.symm i
  rw [frobNorm_sub_svdRankTrunc hD 8]
  have hcon1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (min 484 484) ↦ 8 ≤ i.1),
      singularValuesVec counterexampleMatX0 i ^ 2 =
      ∑ _i ∈ Finset.univ.filter (fun i : Fin (min 484 484) ↦ 8 ≤ i.1), (1 : ℝ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hge : 8 ≤ i.1 := (Finset.mem_filter.mp hi).2
    rw [hdiag_sv i, ite_eq_right (Nat.not_lt.mpr hge), one_pow]
  have hcard_ge :
      (Finset.univ.filter fun i : Fin (min 484 484) ↦ 8 ≤ i.1).card = 476 := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin (min 484 484) ↦ i.1 < 8)
        (Finset.univ.filter fun i : Fin (min 484 484) ↦ 8 ≤ i.1) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
    have hunion : (Finset.univ.filter fun i : Fin (min 484 484) ↦ i.1 < 8) ∪
        (Finset.univ.filter fun i : Fin (min 484 484) ↦ 8 ≤ i.1) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge i.1 8
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, Fin.card_filter_val_lt] at htot
    norm_num at htot
    omega
  rw [hcon1, Finset.sum_const, hcard_ge, nsmul_eq_mul, mul_one]
  norm_num

/-- At `(N, r, k) = (484, 8, 16)`, `counterexampleMap` satisfies `δ_{2r+k} < 1`,
`constrainedBeta < 1`, `constrainedAlpha < 1`, the `δ_{4r}` threshold bound, and `cor4rAlpha < 1`.
-/
theorem counterexample_rip_params_lt_one :
    Matrix.rankIsometryConstant counterexampleMap (2 * 8 + 16) < 1 ∧
      constrainedBeta counterexampleMap 8 16 < 1 ∧
      constrainedAlpha counterexampleMap 8 16 < 1 ∧
      Matrix.rankIsometryConstant counterexampleMap (4 * 8) <
        (Real.sqrt (2 * (8 : ℕ)) - 1) /
          ((Real.sqrt (2 * (8 : ℕ)) - 1) + Real.sqrt 2 * (Real.sqrt (2 * (8 : ℕ)) + 1)) ∧
      cor4rAlpha counterexampleMap 8 < 1 := by
  have hd32 : Matrix.rankIsometryConstant counterexampleMap 32 = (8 : ℝ) / 121 := by
    rw [counterexampleMap, Matrix.rankIsometryConstant_traceZeroProjVec,
      Matrix.rankIsometryConstant_traceZeroProj_of_le (by norm_num) (by norm_num)]
    norm_num
  have h2rk : Matrix.rankIsometryConstant counterexampleMap (2 * 8 + 16) = (8 : ℝ) / 121 :=
    hd32
  have h4r : Matrix.rankIsometryConstant counterexampleMap (4 * 8) = (8 : ℝ) / 121 :=
    hd32
  have hmIdx : Matrix.rankIsometryConstant counterexampleMap
      (max (8 + (3 * 16 + 1) / 2) (2 * 16)) = (8 : ℝ) / 121 := by
    rw [show max (8 + (3 * 16 + 1) / 2) (2 * 16) = 32 by decide]
    exact hd32
  have hsqrt16 : Real.sqrt ((16 : ℕ) : ℝ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt2r : Real.sqrt ((2 : ℝ) * (8 : ℕ)) = 4 := by
    rw [show (2 : ℝ) * ((8 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hbeta_bound : constrainedBeta counterexampleMap 8 16 < 1 / 5 := by
    rw [constrainedBeta_def, hmIdx, h2rk, hsqrt16, hsqrt2r]
    norm_num
    nlinarith
  have hbeta_nonneg : 0 ≤ constrainedBeta counterexampleMap 8 16 :=
    constrainedBeta_nonneg counterexampleMap (by omega) (by linarith)
  have halpha_lt : constrainedAlpha counterexampleMap 8 16 < 1 := by
    rw [constrainedAlpha_def, hsqrt16, hsqrt2r]
    rw [show (4 : ℝ) - 1 = 3 by norm_num, show (4 : ℝ) + 1 = 5 by norm_num]
    have hden : 0 < 3 * (1 - constrainedBeta counterexampleMap 8 16) * 5 := by linarith
    rw [div_lt_one hden]
    linarith
  have hcor_thresh : Matrix.rankIsometryConstant counterexampleMap (4 * 8) <
      (Real.sqrt (2 * (8 : ℕ)) - 1) /
        ((Real.sqrt (2 * (8 : ℕ)) - 1) + Real.sqrt 2 * (Real.sqrt (2 * (8 : ℕ)) + 1)) := by
    rw [h4r, hsqrt2r]
    rw [show (4 : ℝ) - 1 = 3 by norm_num, show (4 : ℝ) + 1 = 5 by norm_num]
    have hden : 0 < 3 + Real.sqrt 2 * 5 := by positivity
    rw [lt_div_iff₀ hden]
    nlinarith
  have hcor_alpha_lt : cor4rAlpha counterexampleMap 8 < 1 := by
    rw [cor4rAlpha_def, h4r, hsqrt2r]
    rw [show (4 : ℝ) - 1 = 3 by norm_num, show (4 : ℝ) + 1 = 5 by norm_num]
    have hden : 0 < 3 - (3 + Real.sqrt 2 * 5) * (8 / 121) := by nlinarith
    rw [div_lt_one hden]
    nlinarith
  exact ⟨by linarith, by linarith, halpha_lt, hcor_thresh, hcor_alpha_lt⟩

/-- Concrete `484 × 484` disproof of the unscaled Frobenius-tail upper bound
`constrainedAlpha A r k * frobNorm (X0 - Xr)`: with `A = Matrix.traceZeroProjVec 484`,
`X⁰ = diag(2 [×8], -1 [×476])`, `b = A X⁰ ≠ 0`, `r = 8`, and `k = 16`, we have `δ_{2r+k} < 1` and
`constrainedBeta A 8 16 < 1`, `X* = X⁰ + I` globally minimizes `lStarF` on `{X | A X = b}`, yet for
every best rank-`8` approximation `Xr` of `X⁰`,
`constrainedAlpha A 8 16 * frobNorm (X⁰ - Xr) < frobNorm (X⁰ - X*)`. -/
theorem exists_counterexample_ripExact_frobTail :
    let m : ℕ := 484
    let n : ℕ := 484
    let l : ℕ := 484 * 484 - 1
    ∃ (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
      (b : EuclideanSpace ℝ (Fin l)) (X0 XStar : Matrix (Fin m) (Fin n) ℝ) (r k : ℕ),
      b ≠ 0 ∧ 1 ≤ r ∧ r ≤ min m n ∧ 2 ≤ k ∧ k ≤ min (m - r) (n - r) ∧
      A X0 = b ∧ Matrix.rankIsometryConstant A (2 * r + k) < 1 ∧
      constrainedBeta A r k < 1 ∧ IsExactLStarFSol A b XStar ∧
      ∀ Xr : Matrix (Fin m) (Fin n) ℝ, IsBestRankApprox X0 Xr r →
        constrainedAlpha A r k * frobNorm (X0 - Xr) < frobNorm (X0 - XStar) := by
  refine ⟨counterexampleMap, counterexampleB, counterexampleMatX0, counterexampleMatXStar,
    8, 16, counterexampleB_ne_zero, by norm_num, by norm_num, by norm_num, by norm_num, rfl,
    counterexample_rip_params_lt_one.1, counterexample_rip_params_lt_one.2.1,
    isExactLStarFSol_counterexampleMatXStar, fun Xr hXr ↦ ?_⟩
  obtain ⟨D, hD, rfl⟩ := (isBestRankApprox_def counterexampleMatX0 Xr 8).mp hXr
  rw [frobNorm_counterexample_sub, counterexample_svd_tail_frob_le hD]
  have hsqrt476 : Real.sqrt 476 < 22 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have halpha_pos : 0 < constrainedAlpha counterexampleMap 8 16 :=
    constrainedAlpha_pos counterexampleMap (by omega) counterexample_rip_params_lt_one.1
      counterexample_rip_params_lt_one.2.1
  nlinarith [counterexample_rip_params_lt_one.2.2.1]

/-- Concrete `484 × 484` disproof of the unscaled Frobenius-tail upper bound
`cor4rAlpha A r * frobNorm (X0 - Xr)` at `k = 2r`: with `r = 8`, `δ_{4r} = 32 / 484` satisfies
`δ_{4r} < (√(2r) - 1) / ((√(2r) - 1) + √2 * (√(2r) + 1))`, yet for every best rank-`8`
approximation `Xr` of `X⁰`, `cor4rAlpha A 8 * frobNorm (X⁰ - Xr) < frobNorm (X⁰ - X*)`. -/
theorem exists_counterexample_cor4r_frobTail :
    let m : ℕ := 484
    let n : ℕ := 484
    let l : ℕ := 484 * 484 - 1
    ∃ (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
      (b : EuclideanSpace ℝ (Fin l)) (X0 XStar : Matrix (Fin m) (Fin n) ℝ) (r : ℕ),
      b ≠ 0 ∧ 1 ≤ r ∧ r ≤ min m n ∧ A X0 = b ∧
      Matrix.rankIsometryConstant A (4 * r) <
        (Real.sqrt (2 * r) - 1) /
          ((Real.sqrt (2 * r) - 1) + Real.sqrt 2 * (Real.sqrt (2 * r) + 1)) ∧
      IsExactLStarFSol A b XStar ∧
      ∀ Xr : Matrix (Fin m) (Fin n) ℝ, IsBestRankApprox X0 Xr r →
        cor4rAlpha A r * frobNorm (X0 - Xr) < frobNorm (X0 - XStar) := by
  refine ⟨counterexampleMap, counterexampleB, counterexampleMatX0, counterexampleMatXStar,
    8, counterexampleB_ne_zero, by norm_num, by norm_num, rfl,
    counterexample_rip_params_lt_one.2.2.2.1, isExactLStarFSol_counterexampleMatXStar,
    fun Xr hXr ↦ ?_⟩
  obtain ⟨D, hD, rfl⟩ := (isBestRankApprox_def counterexampleMatX0 Xr 8).mp hXr
  rw [frobNorm_counterexample_sub, counterexample_svd_tail_frob_le hD]
  have hsqrt476 : Real.sqrt 476 < 22 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ha_nn : 0 ≤ cor4rAlpha counterexampleMap 8 := by
    rw [cor4rAlpha_def]
    have h4r : Matrix.rankIsometryConstant counterexampleMap (4 * 8) = 8 / 121 := by
      rw [show 4 * 8 = 32 by norm_num, counterexampleMap,
        Matrix.rankIsometryConstant_traceZeroProjVec,
        Matrix.rankIsometryConstant_traceZeroProj_of_le (by norm_num) (by norm_num)]
      norm_num
    rw [h4r, show (2 : ℝ) * ((8 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    exact div_nonneg (by nlinarith) (by nlinarith)
  nlinarith [counterexample_rip_params_lt_one.2.2.2.2]

end FrobeniusTailCounterexample

/-! ### 2. Disproof of the Uncoupled Column-Set Simultaneous SVD Wording (`2 × 2`) -/

section ColSetSimultaneousSVDCounterexample

/-- Explicit `2 × 2` rank-`1` matrix `E_{00} = [[1, 0], [0, 0]]`. -/
def colSetMatX : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1

/-- Explicit `2 × 2` rank-`1` matrix `E_{01} = [[0, 1], [0, 0]]`. -/
def colSetMatY : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1

/-- Linear map `M ↦ (M 0 0 + M 0 1, M 1 0, M 1 1)` mapping `E_{00}` and `E_{01}` to `(1, 0, 0)`.
-/
def colSetMap : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun M := WithLp.toLp 2 ![M 0 0 + M 0 1, M 1 0, M 1 1]
  map_add' M N := by
    ext i; fin_cases i <;> simp [Matrix.add_apply]; ring
  map_smul' c M := by
    ext i; fin_cases i <;> simp [Matrix.smul_apply]; ring

/-- Nonzero right-hand side `b = (1, 0, 0)`. -/
def colSetVecB : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]

/-- Concrete `2 × 2` counterexample showing that the uncoupled column-set equality condition
`{U_{X,i}} = {U_{Y,i}}` and `{V_{X,j}} = {V_{Y,j}}` holds for `X = E_{00}` and `Y = E_{01}`, yet
(1) `Y ≠ U_X D(σ(Y) ∘ π) V_Xᵀ` for every permutation `π` when `(U_X, V_X) = (I₂, I₂)` (since
`Y 0 1 = 1 ≠ 0`), and (2) `X = E_{00}` is a global rank-`1` minimizer of `lStarF` (hence in
the coupled `locallySparseSet`) even though `Y ∈ feasibleSet \ {X}` shares column sets and the
same singular value support `{0}`. -/
theorem colSetSimultaneousSVD_disproof :
    colSetVecB ≠ 0 ∧
      colSetMap colSetMatX = colSetVecB ∧
      colSetMap colSetMatY = colSetVecB ∧
      colSetMatY ≠ colSetMatX ∧
      IsExactLStarFSol colSetMap colSetVecB colSetMatX ∧
      colSetMatX ∈ locallySparseSet colSetMap colSetVecB ∧
      HaveColSetSimultaneousSVD colSetMatX colSetMatY ∧
      ∀ π : Equiv.Perm (Fin (min 2 2)),
        colSetMatY ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ) *
          rectDiag 2 2 (singularValuesVec colSetMatY ∘ π) *
          (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
  have hb_ne : colSetVecB ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h0
    norm_num [colSetVecB] at this
  have hAX : colSetMap colSetMatX = colSetVecB := by
    ext i; fin_cases i <;> simp [colSetMap, colSetVecB, colSetMatX, Matrix.single]
  have hAY : colSetMap colSetMatY = colSetVecB := by
    ext i; fin_cases i <;> simp [colSetMap, colSetVecB, colSetMatY, Matrix.single]
  have hYX : colSetMatY ≠ colSetMatX := by
    intro h
    have := congrFun (congrFun h 0) 0
    simp [colSetMatX, colSetMatY, Matrix.single] at this
  have hoptX : IsExactLStarFSol colSetMap colSetVecB colSetMatX := by
    refine ⟨hAX, fun M _ ↦ ?_⟩
    have hr1 : colSetMatX.rank ≤ 1 := by
      have hvec : colSetMatX = Matrix.vecMulVec ![1, 0] ![1, 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [colSetMatX, Matrix.single, Matrix.vecMulVec_apply]
      rw [hvec]
      exact Matrix.rank_vecMulVec_le _ _
    rw [(lStarF_eq_zero_iff_rank_le_one colSetMatX).mpr hr1]
    exact lStarF_nonneg M
  have hlocX : colSetMatX ∈ locallySparseSet colSetMap colSetVecB :=
    mem_locallySparseSet_of_isExactLStarFSol hb_ne hoptX
  let swap2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  have hswap_orth : swap2 ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;> simp [swap2, Matrix.mul_apply, Fin.sum_univ_two]
  let s0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let DX : Matrix.FullSVD 2 2 := ⟨1, s0, 1⟩
  let DY : Matrix.FullSVD 2 2 := ⟨1, s0, swap2⟩
  have hs0_anti : Antitone s0 := by
    intro i j hij
    change s0 j ≤ s0 i
    dsimp [s0]
    split_ifs with hj hi hi
    · exact le_rfl
    · exact absurd (le_antisymm (hj ▸ hij) (Fin.zero_le i)) hi
    · exact zero_le_one
    · exact le_rfl
  have hs0_nn : ∀ i, 0 ≤ s0 i := fun i ↦ by dsimp [s0]; split_ifs <;> norm_num
  have hDX : DX.IsFullSVD colSetMatX := by
    refine ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, hs0_nn, hs0_anti, ?_⟩
    rw [Matrix.FullSVD.eval_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [colSetMatX, DX, s0, Matrix.FullSVD.sigmaMatrix_apply, Matrix.single]
  have hDY : DY.IsFullSVD colSetMatY := by
    refine ⟨OneMemClass.one_mem _, hswap_orth, hs0_nn, hs0_anti, ?_⟩
    rw [Matrix.FullSVD.eval_def, Matrix.one_mul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [colSetMatY, DY, s0, swap2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single]
  have hsX : singularValuesVec colSetMatX = s0 := (fullSVD_s_eq_singularValuesVec hDX).symm
  have hsY : singularValuesVec colSetMatY = s0 := (fullSVD_s_eq_singularValuesVec hDY).symm
  have hX_eval : colSetMatX = DX.U * rectDiag 2 2 (singularValuesVec colSetMatX) * DX.Vᵀ := by
    rw [hsX]
    have h1 := hDX.2.2.2.2
    rw [Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_eq_rectDiag] at h1
    exact h1
  have hY_eval : colSetMatY = DY.U * rectDiag 2 2 (singularValuesVec colSetMatY) * DY.Vᵀ := by
    rw [hsY]
    have h1 := hDY.2.2.2.2
    rw [Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_eq_rectDiag] at h1
    exact h1
  have hcol_U : Set.range (fun j i ↦ DX.U i j) = Set.range (fun j i ↦ DY.U i j) := rfl
  have hcol_V : Set.range (fun j i ↦ DX.V i j) = Set.range (fun j i ↦ DY.V i j) := by
    ext v
    simp only [Set.mem_range, DX, DY]
    have hswap0 :
        (fun i : Fin 2 ↦ swap2 i 0) = fun i : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i 1 := by
      ext i
      by_cases hi : i = 0
      · subst hi; simp [swap2]
      · have hi1 : i = 1 := Fin.ext (by omega)
        subst hi1; simp [swap2]
    have hswap1 :
        (fun i : Fin 2 ↦ swap2 i 1) = fun i : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i 0 := by
      ext i
      by_cases hi : i = 0
      · subst hi; simp [swap2]
      · have hi1 : i = 1 := Fin.ext (by omega)
        subst hi1; simp [swap2]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j = 0
      · subst hj; exact ⟨1, hswap1⟩
      · have hj1 : j = 1 := Fin.ext (by omega)
        subst hj1; exact ⟨0, hswap0⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j = 0
      · subst hj; exact ⟨1, hswap0.symm⟩
      · have hj1 : j = 1 := Fin.ext (by omega)
        subst hj1; exact ⟨0, hswap1.symm⟩
  have hnot_diag : ∀ π : Equiv.Perm (Fin (min 2 2)),
      colSetMatY ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ) *
        rectDiag 2 2 (singularValuesVec colSetMatY ∘ π) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    intro π heq
    have h01 := congrFun (congrFun heq 0) 1
    simp [colSetMatY, Matrix.single, rectDiag_apply] at h01
  exact ⟨hb_ne, hAX, hAY, hYX, hoptX, hlocX,
    ⟨DX.U, DY.U, DX.V, DY.V, hDX.1, hDY.1, hDX.2.1, hDY.2.1, hX_eval, hY_eval, hcol_U, hcol_V⟩,
    hnot_diag⟩

end ColSetSimultaneousSVDCounterexample

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

section IntendedDomainWitnesses

/-- Non-vacuity witness showing the hypotheses of `IsUniqueMinRankSol` and `IsUniqueExactLStarFSol`
are jointly inhabited on a genuine `2 × 2` linear inverse problem with `b ≠ 0` and
non-diagonalizable rank-`1` recovery. -/
theorem exists_uniqueMinRank_exact_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      { toFun := fun M ↦ WithLp.toLp 2 ![M 0 0, M 0 1, M 1 0, M 1 1]
        map_add' := fun M N ↦ by ext i; fin_cases i <;> simp [Matrix.add_apply]
        map_smul' := fun c M ↦ by ext i; fin_cases i <;> simp [Matrix.smul_apply] }
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 2
    let b : EuclideanSpace ℝ (Fin 4) := A X
    b ≠ 0 ∧ Matrix.rankIsometryConstant A 4 = 0 ∧
      IsUniqueMinRankSol A b X ∧ IsUniqueExactLStarFSol A b X := by
  intro A X b
  have hb_ne : b ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 0) h0
    norm_num [b, A, X, Matrix.single] at h00
  have hnorm_A : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, ‖A M‖ = frobNorm M := by
    intro M
    refine (sq_eq_sq₀ (norm_nonneg _) (frobNorm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, frobNorm_def, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp [A, Fin.sum_univ_four, Fin.sum_univ_two, sq]
    ring
  have hrip : Matrix.rankIsometryConstant A 4 = 0 := by
    refine le_antisymm ((Matrix.rankIsometryConstant_le_iff _ 4).mpr ⟨le_rfl, fun M _ ↦ ?_⟩)
      (Matrix.rankIsometryConstant_nonneg _ 4)
    rw [hnorm_A M]
    have hsq : frobNorm M ^ 2 = ‖M‖ ^ 2 := rfl
    exact ⟨by nlinarith [sq_nonneg (frobNorm M)], by nlinarith [sq_nonneg (frobNorm M)]⟩
  have huniq : ∀ Y ∈ feasibleSet A b, Y = X := by
    intro Y hY
    have h0 : A (Y - X) = 0 := by rw [map_sub, hY, sub_self]
    have hn : frobNorm (Y - X) = 0 := by rw [← hnorm_A (Y - X), h0, norm_zero]
    exact sub_eq_zero.mp (frobNorm_eq_zero_iff.mp hn)
  exact ⟨hb_ne, hrip,
    ⟨rfl, fun Y hY hne ↦ False.elim (hne (huniq Y hY))⟩,
    ⟨rfl, fun Y hY hne ↦ False.elim (hne (huniq Y hY))⟩⟩

end IntendedDomainWitnesses

end LowRankLStarF
