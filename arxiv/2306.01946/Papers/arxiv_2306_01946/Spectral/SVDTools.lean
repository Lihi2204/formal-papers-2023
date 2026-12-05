/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk A Lorenz, Felix Schneppe, Lionel
   Tondji, "Linearly convergent adjoint free solution of least squares problems by random
   descent", arXiv:2306.01946v2, https://arxiv.org/abs/2306.01946, DOI:
   https://doi.org/10.1088/1361-6420/ad08ed. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_01946/README.md.
-/

public import Papers.arxiv_2306_01946.Spectral.GramCoercivity

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Rectangular SVD Bases and Singular-Vector Step Recurrences

Canonical rectangular singular-value decomposition bases, concrete `Fin m × Fin d` orthogonal
factorizations, singular-vector projection recurrences, and rank/SVD separation witnesses for
`arXiv:2306.01946v2`.

## Main declarations

- **Rectangular SVD and singular-vector iteration tools**: `rectRightSingularBasis`,
  `rectRightSingularBasis_def`, `exists_svd_bases`, `exists_svd_fin`, `inner_svd_step_recurrence`,
  `svd_affine_recurrence_closed_form`.
- **Witness**: `spectralTools_rect_rank_and_svd_witness`.

## Source correspondence

Supports `ip_article.tex`:
- `\label{lem:ev-estimates-M-normal-dist}`, and
  `\label{thm:conv-singvec-rd}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01946

open Matrix
open scoped InnerProductSpace MatrixOrder

private lemma toEuclideanLin_transpose_eq_adjoint {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
  rw [← conjTranspose_eq_transpose_of_trivial A, toEuclideanLin_conjTranspose_eq_adjoint]

section RectangularSVD

/-- The canonical right singular orthonormal basis of `A : Matrix m n ℝ`, reindexed to
`Fin (Fintype.card n)`. -/
def rectRightSingularBasis {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n) :=
  A.toEuclideanLin.rightSingularBasis.reindex (finCongr finrank_euclideanSpace)

/-- Definitional expansion of `rectRightSingularBasis`. -/
theorem rectRightSingularBasis_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    rectRightSingularBasis A =
      A.toEuclideanLin.rightSingularBasis.reindex (finCongr finrank_euclideanSpace) := by
  rfl

/-- Full singular-system package for any real rectangular matrix `A : Matrix m n ℝ`:
an orthonormal left singular basis `w` of `EuclideanSpace ℝ m` paired with
`u = rectRightSingularBasis A` and `σ = A.toEuclideanLin.singularValues` satisfying the Gram
eigenvector equations and the coupled `A u_i = σ_i w_i` / `Aᵀ w_j = σ_j u_j` relations. -/
theorem exists_svd_bases {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) :
    let u := rectRightSingularBasis A
    let σ := A.toEuclideanLin.singularValues
    ∃ w : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m),
      (∀ i : Fin (Fintype.card n), (Aᵀ * A).toEuclideanLin (u i) = (σ i ^ 2) • u i) ∧
      (∀ j : Fin (Fintype.card m), (A * Aᵀ).toEuclideanLin (w j) = (σ j ^ 2) • w j) ∧
      (∀ (i : Fin (Fintype.card n)) (j : Fin (Fintype.card m)), (i : ℕ) = j →
        A.toEuclideanLin (u i) = σ i • w j ∧ Aᵀ.toEuclideanLin (w j) = σ j • u i) ∧
      (∀ i : Fin (Fintype.card n), Fintype.card m ≤ (i : ℕ) →
        σ i = 0 ∧ A.toEuclideanLin (u i) = 0) ∧
      (∀ j : Fin (Fintype.card m), Fintype.card n ≤ (j : ℕ) →
        σ j = 0 ∧ Aᵀ.toEuclideanLin (w j) = 0) := by
  classical
  dsimp only
  set T := A.toEuclideanLin
  set σ := T.singularValues
  set u := rectRightSingularBasis A
  obtain ⟨w0, hw0⟩ := T.exists_orthonormalBasis_apply_eq_leftSingularVector
  let w : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m) :=
    w0.reindex (finCongr finrank_euclideanSpace)
  have hu_eq (i : Fin (Fintype.card n)) :
      u i = T.rightSingularBasis ((finCongr finrank_euclideanSpace).symm i) := by
    dsimp only [u]; rw [rectRightSingularBasis_def, OrthonormalBasis.reindex_apply]
  have hw_eq (j : Fin (Fintype.card m)) :
      w j = w0 ((finCongr finrank_euclideanSpace).symm j) :=
    OrthonormalBasis.reindex_apply _ _ _
  have hcomp_ATA (v : EuclideanSpace ℝ n) :
      (Aᵀ * A).toEuclideanLin v = (LinearMap.adjoint T ∘ₗ T) v := by
    rw [LinearMap.comp_apply, ← toEuclideanLin_transpose_eq_adjoint]
    ext i; simp [T, Matrix.mulVec_mulVec]
  have hcomp_AAT (r : EuclideanSpace ℝ m) :
      (A * Aᵀ).toEuclideanLin r = (T ∘ₗ LinearMap.adjoint T) r := by
    rw [LinearMap.comp_apply, ← toEuclideanLin_transpose_eq_adjoint]
    ext i; simp [T, Matrix.mulVec_mulVec]
  have hAu_gen (i : Fin (Fintype.card n)) (j : Fin (Fintype.card m)) (hij : (i : ℕ) = j) :
      T (u i) = σ i • w j := by
    let i' := (finCongr (finrank_euclideanSpace (𝕜 := ℝ) (ι := n))).symm i
    let j' := (finCongr (finrank_euclideanSpace (𝕜 := ℝ) (ι := m))).symm j
    have hij' : (i' : ℕ) = j' := by simpa [i', j'] using hij
    rw [hu_eq, hw_eq]
    by_cases hσ : σ i = 0
    · have hσ' : T.singularValues i' = 0 := by simpa [σ, i'] using hσ
      rw [T.apply_rightSingularBasis_eq_zero_iff.mpr hσ', hσ, zero_smul]
    · have hσ' : T.singularValues i' ≠ 0 := by simpa [σ, i'] using hσ
      rw [T.apply_rightSingularBasis i', ← hw0 i' j' hij' hσ']
      rfl
  have hAu_zero (i : Fin (Fintype.card n)) (him : Fintype.card m ≤ (i : ℕ)) :
      σ i = 0 ∧ T (u i) = 0 := by
    have hσ0 : σ i = 0 := T.singularValues_of_finrank_le_right (by simpa [finrank_euclideanSpace])
    exact ⟨hσ0, by rw [hu_eq, T.apply_rightSingularBasis_eq_zero_iff]; exact hσ0⟩
  have hw_ker (j : Fin (Fintype.card m)) (hσj : σ j = 0) : Aᵀ.toEuclideanLin (w j) = 0 := by
    rw [← LinearMap.mem_ker, ← orthogonal_range_toEuclideanLin A, Submodule.mem_orthogonal]
    rintro _ ⟨x, rfl⟩
    let S : Submodule ℝ (EuclideanSpace ℝ m) :=
      Submodule.span ℝ {v : EuclideanSpace ℝ m | ∃ l ≠ j, w l = v}
    have hmem (k : Fin (Fintype.card n)) : T (u k) ∈ S := by
      by_cases hk : (k : ℕ) < Fintype.card m
      · rw [hAu_gen k ⟨k, hk⟩ rfl]
        by_cases hσk : σ k = 0
        · simp [hσk]
        · have hkj : (⟨k, hk⟩ : Fin (Fintype.card m)) ≠ j := fun h ↦ by
            have hk' : (k : ℕ) = (j : ℕ) := congrArg Fin.val h
            exact hσk (by rw [hk']; exact hσj)
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hk⟩, hkj, rfl⟩)
      · rw [(hAu_zero k (not_lt.mp hk)).2]; exact Submodule.zero_mem _
    have hTx : T x ∈ S := by
      rw [← u.sum_repr' x, map_sum]
      exact Submodule.sum_mem _ fun k _ ↦ by
        rw [map_smul]; exact Submodule.smul_mem _ _ (hmem k)
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hTx
    rintro _ ⟨l, hlj, rfl⟩
    rw [orthonormal_iff_ite.mp w.orthonormal l j]
    simp [hlj]
  have hATw_gen (i : Fin (Fintype.card n)) (j : Fin (Fintype.card m)) (hij : (i : ℕ) = j) :
      Aᵀ.toEuclideanLin (w j) = σ j • u i := by
    by_cases hσ : σ j = 0
    · rw [hw_ker j hσ, hσ, zero_smul]
    · have hσ' :
          T.singularValues ((finCongr (finrank_euclideanSpace (𝕜 := ℝ) (ι := n))).symm i) ≠ 0 := by
        simpa [σ, hij] using hσ
      rw [hw_eq, hw0 _ _ hij hσ', hu_eq, toEuclideanLin_transpose_eq_adjoint,
        T.adjoint_leftSingularVector]
      simp [σ, hij]
  refine ⟨w, fun i ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ⟨hAu_gen i j hij, hATw_gen i j hij⟩,
    hAu_zero, fun j hjn ↦ ?_⟩
  · rw [hcomp_ATA, hu_eq]
    simpa [σ] using
      T.adjoint_comp_self_rightSingularBasis ((finCongr finrank_euclideanSpace).symm i)
  · rw [hcomp_AAT]
    by_cases hj : (j : ℕ) < Fintype.card n
    · rw [LinearMap.comp_apply, ← toEuclideanLin_transpose_eq_adjoint, hATw_gen ⟨j, hj⟩ j rfl,
        map_smul, hAu_gen ⟨j, hj⟩ j rfl, smul_smul, ← sq]
    · have hσ0 : σ j = 0 :=
        T.singularValues_of_finrank_le (by simpa [finrank_euclideanSpace] using not_lt.mp hj)
      rw [LinearMap.comp_apply, ← toEuclideanLin_transpose_eq_adjoint, hw_ker j hσ0, map_zero,
        hσ0, sq, mul_zero, zero_smul]
  · have hσ0 : σ j = 0 :=
      T.singularValues_of_finrank_le (by simpa [finrank_euclideanSpace] using hjn)
    exact ⟨hσ0, hw_ker j hσ0⟩

/-- Concrete `Fin m × Fin d` specialization of `exists_svd_bases`, also bundling the
orthogonal eigenvector matrix `U ∈ orthogonalGroup (Fin d) ℝ` with `U.col i = (u i).ofLp` and
`Aᵀ * A = U * diagonal (fun i ↦ σ i ^ 2) * Uᵀ`. -/
theorem exists_svd_fin {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    let σ := A.toEuclideanLin.singularValues
    ∃ (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
      (w : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
      (U : orthogonalGroup (Fin d) ℝ),
      (∀ i : Fin d, (U : Matrix (Fin d) (Fin d) ℝ).col i = (u i).ofLp) ∧
      Aᵀ * A = (U : Matrix (Fin d) (Fin d) ℝ) *
        diagonal (fun i : Fin d ↦ σ i ^ 2) * (U : Matrix (Fin d) (Fin d) ℝ)ᵀ ∧
      (∀ i : Fin d, (Aᵀ * A).toEuclideanLin (u i) = (σ i ^ 2) • u i) ∧
      (∀ j : Fin m, (A * Aᵀ).toEuclideanLin (w j) = (σ j ^ 2) • w j) ∧
      (∀ (i : Fin d) (j : Fin m), (i : ℕ) = j →
        A.toEuclideanLin (u i) = σ i • w j ∧ Aᵀ.toEuclideanLin (w j) = σ j • u i) ∧
      (∀ i : Fin d, m ≤ (i : ℕ) → σ i = 0 ∧ A.toEuclideanLin (u i) = 0) ∧
      (∀ j : Fin m, d ≤ (j : ℕ) → σ j = 0 ∧ Aᵀ.toEuclideanLin (w j) = 0) := by
  classical
  dsimp only
  obtain ⟨w0, hATA, hAAT, hpair, hAu0, hATw0⟩ := exists_svd_bases A
  let ed : Fin (Fintype.card (Fin d)) ≃ Fin d := finCongr (Fintype.card_fin d)
  let em : Fin (Fintype.card (Fin m)) ≃ Fin m := finCongr (Fintype.card_fin m)
  let u := (rectRightSingularBasis A).reindex ed
  let w := w0.reindex em
  let U0 := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.toMatrix u.toBasis
  have hU0_mem : U0 ∈ orthogonalGroup (Fin d) ℝ := by
    rw [mem_orthogonalGroup_iff', ← conjTranspose_eq_transpose_of_trivial U0]
    exact mem_unitaryGroup_iff'.mp
      ((EuclideanSpace.basisFun (Fin d) ℝ).toMatrix_orthonormalBasis_mem_unitary u)
  let U : orthogonalGroup (Fin d) ℝ := ⟨U0, hU0_mem⟩
  have hUcol (i : Fin d) : (U : Matrix (Fin d) (Fin d) ℝ).col i = (u i).ofLp := by
    ext r; simp [U, U0, col_apply, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
  have hu_eig (i : Fin d) :
      (Aᵀ * A).toEuclideanLin (u i) = (A.toEuclideanLin.singularValues i ^ 2) • u i := by
    simpa [u, ed] using hATA (ed.symm i)
  have hATA_diag :
      Aᵀ * A = (U : Matrix (Fin d) (Fin d) ℝ) *
        diagonal (fun i : Fin d ↦ A.toEuclideanLin.singularValues i ^ 2) *
        (U : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
    have hUUT : (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 :=
      (mem_orthogonalGroup_iff (Fin d) ℝ).mp U.2
    have hmul : (Aᵀ * A) * (U : Matrix (Fin d) (Fin d) ℝ) =
        (U : Matrix (Fin d) (Fin d) ℝ) *
          diagonal (fun i : Fin d ↦ A.toEuclideanLin.singularValues i ^ 2) := by
      ext r c
      have hrc := congrFun (congrArg WithLp.ofLp (hu_eig c)) r
      change ((Aᵀ * A) *ᵥ (u c).ofLp) r = (A.toEuclideanLin.singularValues c ^ 2 • (u c).ofLp) r
        at hrc
      rw [← hUcol c] at hrc
      simpa [Matrix.mul_apply, mulVec, dotProduct, diagonal_apply, Finset.sum_ite_eq',
        smul_eq_mul, mul_comm] using hrc
    calc
      Aᵀ * A = ((Aᵀ * A) * (U : Matrix (Fin d) (Fin d) ℝ)) * (U : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
        rw [Matrix.mul_assoc, hUUT, Matrix.mul_one]
      _ = _ := by rw [hmul]
  have hedi (i : Fin d) : ((ed.symm i : Fin (Fintype.card (Fin d))) : ℕ) = i := rfl
  have hemj (j : Fin m) : ((em.symm j : Fin (Fintype.card (Fin m))) : ℕ) = j := rfl
  refine ⟨u, w, U, hUcol, hATA_diag, hu_eig, ?_, ?_, ?_, ?_⟩
  · exact fun j ↦ by simpa [w, em] using hAAT (em.symm j)
  · intro i j hij
    have hij' : ((ed.symm i : Fin (Fintype.card (Fin d))) : ℕ) =
        (em.symm j : Fin (Fintype.card (Fin m))) := by rw [hedi i, hemj j]; exact hij
    simpa [u, w, ed, em] using hpair (ed.symm i) (em.symm j) hij'
  · exact fun i him ↦ by
      simpa [u, ed] using hAu0 (ed.symm i) (by rw [Fintype.card_fin, hedi i]; exact him)
  · exact fun j hjd ↦ by
      simpa [w, em] using hATw0 (em.symm j) (by rw [Fintype.card_fin, hemj j]; exact hjd)

/-- One-step singular-vector projection recurrence for a symmetric preconditioner `M` sharing a
right singular eigenvector `u` (`M u = μ u`) with `Aᵀ A u = σ² u` and `A u = σ w`:
`⟪v - M (Aᵀ (A v - (b + r))) - v̂, u⟫ = (1 - μ * σ ^ 2) * ⟪v - v̂, u⟫ + μ * σ * ⟪r, w⟫`
whenever `A v̂ = b`. -/
theorem inner_svd_step_recurrence {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) {M : Matrix n n ℝ} (hM : M.IsSymm)
    {u : EuclideanSpace ℝ n} {w : EuclideanSpace ℝ m} {σ μ : ℝ}
    (hAu : A.toEuclideanLin u = σ • w)
    (hATA : (Aᵀ * A).toEuclideanLin u = (σ ^ 2) • u)
    (hMu : M.toEuclideanLin u = μ • u)
    {v v_hat : EuclideanSpace ℝ n} {b r : EuclideanSpace ℝ m}
    (hb : A.toEuclideanLin v_hat = b) :
    ⟪v - M.toEuclideanLin (Aᵀ.toEuclideanLin (A.toEuclideanLin v - (b + r))) - v_hat, u⟫_ℝ =
      (1 - μ * σ ^ 2) * ⟪v - v_hat, u⟫_ℝ + μ * σ * ⟪r, w⟫_ℝ := by
  have hMsym : M.toEuclideanLin.IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr hM)
  have hres : A.toEuclideanLin v - (b + r) = A.toEuclideanLin (v - v_hat) - r := by
    rw [← hb, map_sub]; abel
  have hsub : v - M.toEuclideanLin (Aᵀ.toEuclideanLin (A.toEuclideanLin v - (b + r))) - v_hat =
      (v - v_hat) - M.toEuclideanLin (Aᵀ.toEuclideanLin (A.toEuclideanLin (v - v_hat) - r)) := by
    rw [hres]; abel
  have hquad : ⟪A.toEuclideanLin (v - v_hat), A.toEuclideanLin u⟫_ℝ =
      σ ^ 2 * ⟪v - v_hat, u⟫_ℝ := by
    have hmul : (Aᵀ * A).toEuclideanLin u = Aᵀ.toEuclideanLin (A.toEuclideanLin u) := by
      ext i; simp [Matrix.mulVec_mulVec]
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_transpose_eq_adjoint, ← hmul, hATA,
      inner_smul_right]
  have hleft : ⟪A.toEuclideanLin (v - v_hat), A.toEuclideanLin u⟫_ℝ =
      σ * ⟪A.toEuclideanLin (v - v_hat), w⟫_ℝ := by
    rw [hAu, inner_smul_right]
  have hAvw : σ * ⟪A.toEuclideanLin (v - v_hat), w⟫_ℝ = σ ^ 2 * ⟪v - v_hat, u⟫_ℝ :=
    hleft.symm.trans hquad
  rw [hsub, inner_sub_left, hMsym _ u, hMu, inner_smul_right, toEuclideanLin_transpose_eq_adjoint,
    LinearMap.adjoint_inner_left, hAu, inner_smul_right]
  rw [inner_sub_left (A.toEuclideanLin (v - v_hat)) r w]
  linear_combination -μ * hAvw

/-- Closed-form solution of the singular-vector affine scalar recurrence
`seq (k + 1) = (1 - μ * σ ^ 2) * seq k + μ * σ * c` when `σ ≠ 0`. -/
theorem svd_affine_recurrence_closed_form (seq : ℕ → ℝ) (μ σ c : ℝ) (hσ : σ ≠ 0)
    (hstep : ∀ k, seq (k + 1) = (1 - μ * σ ^ 2) * seq k + μ * σ * c) (k : ℕ) :
    seq k = (1 - μ * σ ^ 2) ^ k * seq 0 +
      ((1 - (1 - μ * σ ^ 2) ^ k) / σ) * c := by
  induction k with
  | zero => simp
  | succ k ih => rw [hstep k, ih]; field_simp [hσ]; ring

end RectangularSVD

section Witnesses

/-- Rectangular rank, positive-definite Gram, and singular-value separation witness:
for the `3 × 2` full-column-rank matrix `A = !![1, 0; 0, 2; 0, 0]`, `(Aᵀ * A).PosDef` holds,
`ker A = ⊥`, `range Aᵀ = ⊤`, and `σ_min(A) = σ_min⁺(A) = 1`; whereas for the rank-1 matrix
`B = !![1, 0; 0, 0]`, `¬ (Bᵀ * B).PosDef`, `σ_min(B) = 0 < 1 = σ_min⁺(B)`, and
`(ker B)ᗮ = range Bᵀ`. -/
theorem spectralTools_rect_rank_and_svd_witness :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    (Aᵀ * A).PosDef ∧ LinearMap.ker A.toEuclideanLin = ⊥ ∧
      LinearMap.range Aᵀ.toEuclideanLin = ⊤ ∧ A.toEuclideanLin.singularValues 1 = 1 ∧
      A.toEuclideanLin.singularValues (A.rank - 1) = 1 ∧ ¬ (Bᵀ * B).PosDef ∧
      B.toEuclideanLin.singularValues 1 = 0 ∧ B.toEuclideanLin.singularValues (B.rank - 1) = 1 ∧
      (LinearMap.ker B.toEuclideanLin)ᗮ = LinearMap.range Bᵀ.toEuclideanLin := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2], ![0, 0]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  have hATA : Aᵀ * A = diagonal ![(1 : ℝ), 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hATA_pd : (Aᵀ * A).PosDef := by
    rw [hATA, posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hA_ker : LinearMap.ker A.toEuclideanLin = ⊥ :=
    LinearMap.ker_eq_bot.mpr ((posDef_transpose_mul_self_iff_injective A).mp hATA_pd)
  have hAT_range : LinearMap.range Aᵀ.toEuclideanLin = ⊤ := by
    rw [← orthogonal_ker_toEuclideanLin A, hA_ker, Submodule.bot_orthogonal_eq_top]
  have hA_rank : A.rank = 2 := by
    simpa using (posDef_transpose_mul_self_iff_rank_eq_card A).mp hATA_pd
  let e2 := EuclideanSpace.basisFun (Fin 2) ℝ
  have hA_sv1 : A.toEuclideanLin.singularValues 1 = 1 := by
    have hsq := A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      (e2.reindex Fin.revPerm) (μ := ![(4 : ℝ), 1])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun i ↦ by
        have hcomp : (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin)
            (e2 (Fin.revPerm.symm i)) = (Aᵀ * A).toEuclideanLin (e2 (Fin.revPerm.symm i)) := by
          ext j; simp [← toEuclideanLin_transpose_eq_adjoint, Matrix.mulVec_mulVec]
        rw [OrthonormalBasis.reindex_apply, hcomp, hATA]
        ext j; fin_cases i <;> fin_cases j <;> simp [e2]) ⟨1, by decide⟩
    have hnn := A.toEuclideanLin.singularValues_nonneg 1
    nlinarith [show A.toEuclideanLin.singularValues 1 ^ 2 = 1 from by simpa using hsq]
  have hBTB : Bᵀ * B = diagonal ![(1 : ℝ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hBTB_not_pd : ¬ (Bᵀ * B).PosDef := by
    rw [hBTB, posDef_diagonal_iff]; push Not; exact ⟨1, le_rfl⟩
  have hB_sv : ∀ i : Fin 2, B.toEuclideanLin.singularValues i = ![(1 : ℝ), 0] i := fun i ↦ by
    have hsq := B.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e2
      (μ := ![(1 : ℝ), 0]) (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
      (fun k ↦ by
        have hcomp : (LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin) (e2 k) =
            (Bᵀ * B).toEuclideanLin (e2 k) := by
          ext j; simp [← toEuclideanLin_transpose_eq_adjoint, Matrix.mulVec_mulVec]
        rw [hcomp, hBTB]; ext j; fin_cases k <;> fin_cases j <;> simp [e2]) i
    fin_cases i
    · have hnn := B.toEuclideanLin.singularValues_nonneg 0
      nlinarith [show B.toEuclideanLin.singularValues 0 ^ 2 = 1 from by simpa using hsq]
    · exact sq_eq_zero_iff.mp (by simpa using hsq)
  have hB_rank : B.rank = 1 := by
    rw [B.rank_eq_finrank_range_toEuclideanLin]
    have hrange : LinearMap.range B.toEuclideanLin =
        Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact Submodule.mem_span_singleton.mpr ⟨x 0, by
          ext i; fin_cases i <;> simp [B, toEuclideanLin, toLpLin_apply, dotProduct]⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), by
          ext i; fin_cases i <;> simp [B, toEuclideanLin, toLpLin_apply]⟩
    rw [hrange, finrank_span_singleton (by simp)]
  refine ⟨hATA_pd, hA_ker, hAT_range, hA_sv1, ?_, hBTB_not_pd, hB_sv 1, ?_,
    orthogonal_ker_toEuclideanLin B⟩
  · change A.toEuclideanLin.singularValues (A.rank - 1) = 1; rw [hA_rank]; exact hA_sv1
  · change B.toEuclideanLin.singularValues (B.rank - 1) = 1; rw [hB_rank]; exact hB_sv 0

end Witnesses

end Papers.arxiv_2306_01946

end

end
