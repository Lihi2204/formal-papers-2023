/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2311_12219.JordanSetup

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Subblock Partitioning, Reduced Pencils, and Concrete Jordan Witnesses

This module formalizes the Jordan-chain column subblocks `\Xi_{jl}`, trailing eigenvector and
generalized eigenvector blocks `\wt\Xi_i`, `\wt\Xi_{\rho 2}`, `\wt\Sigma_i`, `D_{11}` subblocks
`B_{lm}^{(ij)}`, Schur-elimination matrices `W_i`, `W_{\rho+1}`, `Z_{\rho+1,j}`, `G_j^{(\rho)}`,
Schur complements `S_j`, modified subblocks `\wh B_{l1}^{(jm)}`, block-companion matrices
`\Theta_\rho`, the reduced pencil `(\ref{pen})` and its factorization
`(\ref{factw})`–`(\ref{epen})`, plus concrete `Fin 2` non-vacuity and sharpness witnesses for
Hongguo Xu's *Invariant subspace perturbation of a matrix with Jordan blocks*
(`main.tex`, `arXiv:2311.12219`, Sections 2–4).

## Main declarations

* `Papers.arxiv_2311_12219.jordanColBlock`, `Papers.arxiv_2311_12219.jordanColGroup`,
  `Papers.arxiv_2311_12219.jordanWtXi`, `Papers.arxiv_2311_12219.jordanWtXiSecond`,
  `Papers.arxiv_2311_12219.jordanSubB`, `Papers.arxiv_2311_12219.jordanWtSigma`,
  `Papers.arxiv_2311_12219.jordanB`, `Papers.arxiv_2311_12219.jordanB_eq_mul`:
  subblock partitioning of `\Xi`, `\Sigma`, and `D_{11}`.
* `Papers.arxiv_2311_12219.jordanW`, `Papers.arxiv_2311_12219.jordanWSucc`,
  `Papers.arxiv_2311_12219.jordanWTopRight`, `Papers.arxiv_2311_12219.jordanZ`,
  `Papers.arxiv_2311_12219.jordanZRight`, `Papers.arxiv_2311_12219.jordanG`,
  `Papers.arxiv_2311_12219.jordanG_eq`, `Papers.arxiv_2311_12219.jordanGBlock`,
  `Papers.arxiv_2311_12219.jordanS`, `Papers.arxiv_2311_12219.jordanHatB`,
  `Papers.arxiv_2311_12219.jordanTheta`, `Papers.arxiv_2311_12219.jordanPenU`:
  Schur-elimination and reduced-pencil building blocks.
* `Papers.arxiv_2311_12219.jordanW_factorization`,
  `Papers.arxiv_2311_12219.isUnit_jordanS_iff_of_isUnit`,
  `Papers.arxiv_2311_12219.isUnit_jordanTheta_of_isUnit_W`,
  `Papers.arxiv_2311_12219.pencilCharPoly_jordanPenU_jordanW`,
  `Papers.arxiv_2311_12219.pencilCharPoly_jordanPenU_jordanW_roots`,
  `Papers.arxiv_2311_12219.jordanPen_mulVec_eq_zero_iff`,
  `Papers.arxiv_2311_12219.isEigenvector_jordanS_of_pencil`:
  block UL factorization, characteristic polynomial, and nullspace characterization.
* `Papers.arxiv_2311_12219.witness_jordan_riccati_fin_two_by_two`,
  `Papers.arxiv_2311_12219.sharpness_jordan_riccati_mem_spectrum`:
  concrete non-vacuity and spectral-disjointness sharpness witnesses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.12219`):
* `(\ref{bkxi})`–`(\ref{defw})` (`lines 376-408`): `jordanColBlock`, `jordanColGroup`,
  `jordanWtXi`, `jordanWtSigma`, `jordanSubB`, `jordanB`, `jordanW`, `jordanWSucc`.
* `(\ref{pen})` (`lines 418-429`): `jordanPenU`, `pencilCharPoly_jordanPenU_jordanW`.
* `(\ref{blks1})`–`(\ref{invw})` (`lines 710-863`, `945-952`, `1166-1170`, `2070`):
  `jordanWTopRight`, `jordanZ`, `jordanZRight`, `jordanG`, `jordanGBlock`, `jordanS`,
  `jordanHatB`, `jordanTheta`, `jordanW_factorization`, `jordanPen_mulVec_eq_zero_iff`,
  `isEigenvector_jordanS_of_pencil`, `jordanWtXiSecond`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_12219

open Matrix Polynomial
open scoped Matrix

/-! ### 1. Column subblocks of `\Xi` and index subblocks of `D₁₁` -/

section RightSubblocks

/-- Individual `(j, l)` subblock `\Xi_{j, l+1}` (`(\ref{bkxi})`) of shape `n × s j`. -/
def jordanColBlock {n : Type*} {k : ℕ} {s : Fin k → ℕ}
    (Ξ : Matrix n (JordanIdx s) ℂ) (j : Fin k) (l : Fin (j.1 + 1)) : Matrix n (Fin (s j)) ℂ :=
  Matrix.of fun r u ↦ Ξ r ⟨j, l, u⟩

/-- Definitional unfolding of `jordanColBlock`. -/
theorem jordanColBlock_def {n : Type*} {k : ℕ} {s : Fin k → ℕ}
    (Ξ : Matrix n (JordanIdx s) ℂ) (j : Fin k) (l : Fin (j.1 + 1)) :
    jordanColBlock Ξ j l = Matrix.of fun r u ↦ Ξ r ⟨j, l, u⟩ := by rfl

/-- Entrywise formula for `jordanColBlock`. -/
@[simp, grind =]
theorem jordanColBlock_apply {n : Type*} {k : ℕ} {s : Fin k → ℕ}
    (Ξ : Matrix n (JordanIdx s) ℂ) (j : Fin k) (l : Fin (j.1 + 1)) (r : n) (u : Fin (s j)) :
    jordanColBlock Ξ j l r u = Ξ r ⟨j, l, u⟩ := by rfl

/-- Full `j`-th Jordan group `\Xi_j = [\Xi_{j1}\ \dots\ \Xi_{j,j+1}]` (`(\ref{bkxi})`). -/
def jordanColGroup {n : Type*} {k : ℕ} {s : Fin k → ℕ}
    (Ξ : Matrix n (JordanIdx s) ℂ) (j : Fin k) : Matrix n (Fin (j.1 + 1) × Fin (s j)) ℂ :=
  Matrix.of fun r lu ↦ Ξ r ⟨j, lu.1, lu.2⟩

/-- Definitional unfolding of `jordanColGroup`. -/
theorem jordanColGroup_def {n : Type*} {k : ℕ} {s : Fin k → ℕ}
    (Ξ : Matrix n (JordanIdx s) ℂ) (j : Fin k) :
    jordanColGroup Ξ j = Matrix.of fun r lu ↦ Ξ r ⟨j, lu.1, lu.2⟩ := by rfl

/-- Entrywise formula for `jordanColGroup`. -/
@[simp, grind =]
theorem jordanColGroup_apply {n : Type*} {k : ℕ} {s : Fin k → ℕ}
    (Ξ : Matrix n (JordanIdx s) ℂ) (j : Fin k) (r : n) (lu : Fin (j.1 + 1) × Fin (s j)) :
    jordanColGroup Ξ j r lu = Ξ r ⟨j, lu.1, lu.2⟩ := by rfl

/-- Trailing eigenvector block `\wt\Xi_i = [\Xi_{i1}\ \Xi_{i+1,1}\ \dots\ \Xi_{k1}]`
(`(\ref{eigspace})`). -/
def jordanWtXi {n : Type*} {k : ℕ} {s : Fin k → ℕ}
    (Ξ : Matrix n (JordanIdx s) ℂ) (i : Fin k) : Matrix n (TailTopIdx s i) ℂ :=
  Matrix.of fun r p ↦ Ξ r ⟨p.1.1, 0, p.2⟩

/-- Definitional unfolding of `jordanWtXi`. -/
theorem jordanWtXi_def {n : Type*} {k : ℕ} {s : Fin k → ℕ}
    (Ξ : Matrix n (JordanIdx s) ℂ) (i : Fin k) :
    jordanWtXi Ξ i = Matrix.of fun r p ↦ Ξ r ⟨p.1.1, 0, p.2⟩ := by rfl

/-- Entrywise formula for `jordanWtXi`. -/
@[simp, grind =]
theorem jordanWtXi_apply {n : Type*} {k : ℕ} {s : Fin k → ℕ}
    (Ξ : Matrix n (JordanIdx s) ℂ) (i : Fin k) (r : n) (p : TailTopIdx s i) :
    jordanWtXi Ξ i r p = Ξ r ⟨p.1.1, 0, p.2⟩ := by rfl

/-- Trailing second-generalized-eigenvector block
`\wt\Xi_{ρ2} = [\Xi_{ρ2}\ \Xi_{ρ+1,2}\ \dots\ \Xi_{k2}]` (valid for `0 < ρ.1`, i.e.,
`ρ ≥ 2` in 1-based indexing; `line 2070`). -/
def jordanWtXiSecond {n : Type*} {k : ℕ} {s : Fin k → ℕ}
    (Ξ : Matrix n (JordanIdx s) ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) : Matrix n (TailTopIdx s ρ) ℂ :=
  Matrix.of fun r p ↦ Ξ r ⟨p.1.1, ⟨1, Nat.succ_lt_succ (lt_of_lt_of_le hρ p.1.2)⟩, p.2⟩

/-- Definitional unfolding of `jordanWtXiSecond`. -/
theorem jordanWtXiSecond_def {n : Type*} {k : ℕ} {s : Fin k → ℕ}
    (Ξ : Matrix n (JordanIdx s) ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) :
    jordanWtXiSecond Ξ ρ hρ =
      Matrix.of fun r p ↦ Ξ r ⟨p.1.1, ⟨1, Nat.succ_lt_succ (lt_of_lt_of_le hρ p.1.2)⟩, p.2⟩ := by
  rfl

/-- Entrywise formula for `jordanWtXiSecond`. -/
@[simp, grind =]
theorem jordanWtXiSecond_apply {n : Type*} {k : ℕ} {s : Fin k → ℕ}
    (Ξ : Matrix n (JordanIdx s) ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) (r : n) (p : TailTopIdx s ρ) :
    jordanWtXiSecond Ξ ρ hρ r p =
      Ξ r ⟨p.1.1, ⟨1, Nat.succ_lt_succ (lt_of_lt_of_le hρ p.1.2)⟩, p.2⟩ := by rfl

/-- `(l, m)` subblock `M_{l+1,m+1}^{(ij)}` of `M : Matrix (JordanIdx s) (JordanIdx s) ℂ`
(`(\ref{blkb})`). -/
def jordanSubB {k : ℕ} {s : Fin k → ℕ}
    (M : Matrix (JordanIdx s) (JordanIdx s) ℂ) (i j : Fin k)
    (l : Fin (i.1 + 1)) (m : Fin (j.1 + 1)) : Matrix (Fin (s i)) (Fin (s j)) ℂ :=
  Matrix.of fun u v ↦ M ⟨i, l, u⟩ ⟨j, m, v⟩

/-- Definitional unfolding of `jordanSubB`. -/
theorem jordanSubB_def {k : ℕ} {s : Fin k → ℕ}
    (M : Matrix (JordanIdx s) (JordanIdx s) ℂ) (i j : Fin k)
    (l : Fin (i.1 + 1)) (m : Fin (j.1 + 1)) :
    jordanSubB M i j l m = Matrix.of fun u v ↦ M ⟨i, l, u⟩ ⟨j, m, v⟩ := by rfl

/-- Entrywise formula for `jordanSubB`. -/
@[simp, grind =]
theorem jordanSubB_apply {k : ℕ} {s : Fin k → ℕ}
    (M : Matrix (JordanIdx s) (JordanIdx s) ℂ) (i j : Fin k)
    (l : Fin (i.1 + 1)) (m : Fin (j.1 + 1)) (u : Fin (s i)) (v : Fin (s j)) :
    jordanSubB M i j l m u v = M ⟨i, l, u⟩ ⟨j, m, v⟩ := by rfl

/-- Leading pencil matrix `diag(I_{s_ρ}, 0)` on `TailTopIdx s ρ` (`(\ref{pen})`). -/
def jordanPenU {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    Matrix (TailTopIdx s ρ) (TailTopIdx s ρ) ℂ :=
  Matrix.of fun p q ↦ if p.1.1 = ρ ∧ q.1.1 = ρ ∧ (p.2 : ℕ) = (q.2 : ℕ) then 1 else 0

/-- Definitional unfolding of `jordanPenU`. -/
theorem jordanPenU_def {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    jordanPenU s ρ =
      Matrix.of fun p q ↦
        if p.1.1 = ρ ∧ q.1.1 = ρ ∧ (p.2 : ℕ) = (q.2 : ℕ) then 1 else 0 := by rfl

/-- Entrywise formula for `jordanPenU`. -/
@[simp, grind =]
theorem jordanPenU_apply {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (p q : TailTopIdx s ρ) :
    jordanPenU s ρ p q =
      if p.1.1 = ρ ∧ q.1.1 = ρ ∧ (p.2 : ℕ) = (q.2 : ℕ) then 1 else 0 := by rfl

/-- Block form of `jordanPenU s ρ` under `tailTopEquivSum s ρ`. -/
theorem jordanPenU_submatrix {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    (jordanPenU s ρ).submatrix (tailTopEquivSum s ρ).symm (tailTopEquivSum s ρ).symm =
      fromBlocks (1 : Matrix (Fin (s ρ)) (Fin (s ρ)) ℂ) 0 0
        (0 : Matrix (TailSuccTopIdx s ρ) (TailSuccTopIdx s ρ) ℂ) := by
  ext (u | p) (v | q)
  · simp [Matrix.one_apply, Fin.ext_iff]
  · simp [q.1.2.ne']
  · simp [p.1.2.ne']
  · simp [p.1.2.ne']

end RightSubblocks

/-! ### 2. `W_i`, `G_j^{(ρ)}`, `S_j`, `\wh B`, `\Theta_ρ`, and pencil factorization -/

section SubblocksAndPencil

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ}

/-- Trailing left-eigenvector block `\wt\Sigma_i = [\Sigma_{i,i+1}\ \dots\ \Sigma_{k,k+1}]`
(`(\ref{eigspace})`). -/
noncomputable def jordanWtSigma (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (i : Fin k) :
    Matrix n (TailTopIdx s i) ℂ :=
  Matrix.of fun r p ↦ jordanSigma Ξ Ξc r ⟨p.1.1, Fin.last p.1.1.1, p.2⟩

/-- Definitional unfolding of `jordanWtSigma`. -/
theorem jordanWtSigma_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (i : Fin k) :
    jordanWtSigma Ξ Ξc i =
      Matrix.of fun r p ↦ jordanSigma Ξ Ξc r ⟨p.1.1, Fin.last p.1.1.1, p.2⟩ := by rfl

/-- Entrywise formula for `jordanWtSigma`. -/
@[simp, grind =]
theorem jordanWtSigma_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (i : Fin k)
    (r : n) (p : TailTopIdx s i) :
    jordanWtSigma Ξ Ξc i r p = jordanSigma Ξ Ξc r ⟨p.1.1, Fin.last p.1.1.1, p.2⟩ := by rfl

/-- Subblock `B_{l+1,m+1}^{(ij)}` of `D₁₁ = \Sigma^* D \Xi` (`(\ref{blkb})`). -/
noncomputable def jordanB (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (i j : Fin k) (l : Fin (i.1 + 1)) (m : Fin (j.1 + 1)) :
    Matrix (Fin (s i)) (Fin (s j)) ℂ :=
  jordanSubB (jordanD11 Ξ Ξc D) i j l m

/-- Definitional unfolding of `jordanB`. -/
theorem jordanB_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (i j : Fin k) (l : Fin (i.1 + 1)) (m : Fin (j.1 + 1)) :
    jordanB Ξ Ξc D i j l m = jordanSubB (jordanD11 Ξ Ξc D) i j l m := by rfl

/-- Entrywise formula for `jordanB`. -/
@[grind =]
theorem jordanB_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (i j : Fin k) (l : Fin (i.1 + 1)) (m : Fin (j.1 + 1)) (u : Fin (s i)) (v : Fin (s j)) :
    jordanB Ξ Ξc D i j l m u v = jordanD11 Ξ Ξc D ⟨i, l, u⟩ ⟨j, m, v⟩ := by rfl

/-- Matrix-product characterization `B_{l+1,m+1}^{(ij)} = \Sigma_{i,l+1}^* D \Xi_{j,m+1}`. -/
theorem jordanB_eq_mul (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (i j : Fin k) (l : Fin (i.1 + 1)) (m : Fin (j.1 + 1)) :
    jordanB Ξ Ξc D i j l m =
      (jordanColBlock (jordanSigma Ξ Ξc) i l)ᴴ * D * jordanColBlock Ξ j m := by
  ext u v
  rw [jordanB_apply, jordanD11_def]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, jordanColBlock_apply]

/-- Leading trailing-block matrix `W_i = \wt\Sigma_i^* D \wt\Xi_i` (`(\ref{defw})`). -/
noncomputable def jordanW (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (i : Fin k) : Matrix (TailTopIdx s i) (TailTopIdx s i) ℂ :=
  (jordanWtSigma Ξ Ξc i)ᴴ * D * jordanWtXi Ξ i

/-- Definitional unfolding of `jordanW`. -/
theorem jordanW_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (i : Fin k) :
    jordanW Ξ Ξc D i = (jordanWtSigma Ξ Ξc i)ᴴ * D * jordanWtXi Ξ i := by rfl

/-- Entrywise formula for `jordanW` in terms of `jordanB`. -/
@[simp, grind =]
theorem jordanW_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (i : Fin k) (p q : TailTopIdx s i) :
    jordanW Ξ Ξc D i p q =
      jordanB Ξ Ξc D p.1.1 q.1.1 (Fin.last p.1.1.1) 0 p.2 q.2 := by
  rw [jordanW_def, jordanB_apply, jordanD11_def]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, jordanWtSigma_apply, jordanWtXi_apply]

/-- Trailing submatrix `W_{ρ+1}` indexed by `TailSuccTopIdx s ρ` (empty when `ρ.1 + 1 = k`). -/
noncomputable def jordanWSucc (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) : Matrix (TailSuccTopIdx s ρ) (TailSuccTopIdx s ρ) ℂ :=
  Matrix.of fun p q ↦ jordanB Ξ Ξc D p.1.1 q.1.1 (Fin.last p.1.1.1) 0 p.2 q.2

/-- Definitional unfolding of `jordanWSucc`. -/
theorem jordanWSucc_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ : Fin k) :
    jordanWSucc Ξ Ξc D ρ =
      Matrix.of fun p q ↦ jordanB Ξ Ξc D p.1.1 q.1.1 (Fin.last p.1.1.1) 0 p.2 q.2 := by rfl

/-- Entrywise formula for `jordanWSucc`. -/
@[simp, grind =]
theorem jordanWSucc_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ : Fin k) (p q : TailSuccTopIdx s ρ) :
    jordanWSucc Ξ Ξc D ρ p q =
      jordanB Ξ Ξc D p.1.1 q.1.1 (Fin.last p.1.1.1) 0 p.2 q.2 := by rfl

/-- Reindexing `jordanW Ξ Ξc D ⟨ρ.1 + 1, hρ⟩` along `tailSuccEquiv s hρ` recovers
`jordanWSucc Ξ Ξc D ρ`. -/
theorem jordanWSucc_submatrix_tailSuccEquiv (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) {ρ : Fin k} (hρ : ρ.1 + 1 < k) :
    (jordanW Ξ Ξc D ⟨ρ.1 + 1, hρ⟩).submatrix (tailSuccEquiv s hρ) (tailSuccEquiv s hρ) =
      jordanWSucc Ξ Ξc D ρ := by
  ext p q
  simp

/-- `jordanWSucc Ξ Ξc D ρ` is a unit if and only if `jordanW Ξ Ξc D ⟨ρ.1 + 1, h⟩` is a unit
whenever `ρ.1 + 1 < k`. -/
theorem isUnit_jordanWSucc_iff (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    IsUnit (jordanWSucc Ξ Ξc D ρ) ↔ ∀ h : ρ.1 + 1 < k, IsUnit (jordanW Ξ Ξc D ⟨ρ.1 + 1, h⟩) := by
  by_cases hρ : ρ.1 + 1 < k
  · have hdet : (jordanWSucc Ξ Ξc D ρ).det = (jordanW Ξ Ξc D ⟨ρ.1 + 1, hρ⟩).det := by
      rw [← jordanWSucc_submatrix_tailSuccEquiv Ξ Ξc D hρ, det_submatrix_equiv_self]
    simp only [isUnit_iff_isUnit_det, hdet]
    exact ⟨fun hd _ ↦ hd, fun h ↦ h hρ⟩
  · have : IsEmpty (TailSuccTopIdx s ρ) :=
      ⟨fun ⟨⟨j, hj⟩, _⟩ ↦ hρ (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj) j.isLt)⟩
    have hunit : IsUnit (jordanWSucc Ξ Ξc D ρ) := by
      rw [Subsingleton.elim (jordanWSucc Ξ Ξc D ρ) 1]
      exact isUnit_one
    exact ⟨fun _ h ↦ absurd h hρ, fun _ ↦ hunit⟩

/-- Top-right block `W_{ρ,ρ+1}` of `W_ρ` (`line 710`). -/
noncomputable def jordanWTopRight (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) : Matrix (Fin (s ρ)) (TailSuccTopIdx s ρ) ℂ :=
  Matrix.of fun u q ↦ jordanB Ξ Ξc D ρ q.1.1 (Fin.last ρ.1) 0 u q.2

/-- Definitional unfolding of `jordanWTopRight`. -/
theorem jordanWTopRight_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ : Fin k) :
    jordanWTopRight Ξ Ξc D ρ =
      Matrix.of fun u q ↦ jordanB Ξ Ξc D ρ q.1.1 (Fin.last ρ.1) 0 u q.2 := by rfl

/-- Entrywise formula for `jordanWTopRight`. -/
@[simp, grind =]
theorem jordanWTopRight_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (u : Fin (s ρ)) (q : TailSuccTopIdx s ρ) :
    jordanWTopRight Ξ Ξc D ρ u q =
      jordanB Ξ Ξc D ρ q.1.1 (Fin.last ρ.1) 0 u q.2 := by rfl

/-- Lower-left elimination column `Z_{ρ+1, j}` (`lines 725–726`). -/
noncomputable def jordanZ (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ j : Fin k) : Matrix (TailSuccTopIdx s ρ) (Fin (s j)) ℂ :=
  Matrix.of fun p v ↦ jordanB Ξ Ξc D p.1.1 j (Fin.last p.1.1.1) 0 p.2 v

/-- Definitional unfolding of `jordanZ`. -/
theorem jordanZ_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ j : Fin k) :
    jordanZ Ξ Ξc D ρ j =
      Matrix.of fun p v ↦ jordanB Ξ Ξc D p.1.1 j (Fin.last p.1.1.1) 0 p.2 v := by rfl

/-- Entrywise formula for `jordanZ`. -/
@[simp, grind =]
theorem jordanZ_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ j : Fin k) (p : TailSuccTopIdx s ρ) (v : Fin (s j)) :
    jordanZ Ξ Ξc D ρ j p v = jordanB Ξ Ξc D p.1.1 j (Fin.last p.1.1.1) 0 p.2 v := by rfl

/-- Elimination block `Z_{ρ+1, j}` for `ρ < j`, holding columns `1 .. j.1 - ρ.1` (0-based,
matching 1-based columns `2 .. j - ρ + 1` in `lines 727–732`). -/
noncomputable def jordanZRight (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (j : { j : Fin k // ρ < j }) :
    Matrix (TailSuccTopIdx s ρ) (Fin (j.1.1 - ρ.1) × Fin (s j.1)) ℂ :=
  Matrix.of fun p mv ↦
    jordanB Ξ Ξc D p.1.1 j.1 (Fin.last p.1.1.1)
      ⟨mv.1.1 + 1, by have := mv.1.2; have := j.2; omega⟩ p.2 mv.2

/-- Definitional unfolding of `jordanZRight`. -/
theorem jordanZRight_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ : Fin k) (j : { j : Fin k // ρ < j }) :
    jordanZRight Ξ Ξc D ρ j =
      Matrix.of fun p mv ↦
        jordanB Ξ Ξc D p.1.1 j.1 (Fin.last p.1.1.1)
          ⟨mv.1.1 + 1, by have := mv.1.2; have := j.2; omega⟩ p.2 mv.2 := by rfl

/-- Entrywise formula for `jordanZRight`. -/
@[simp, grind =]
theorem jordanZRight_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ : Fin k) (j : { j : Fin k // ρ < j })
    (p : TailSuccTopIdx s ρ) (mv : Fin (j.1.1 - ρ.1) × Fin (s j.1)) :
    jordanZRight Ξ Ξc D ρ j p mv =
      jordanB Ξ Ξc D p.1.1 j.1 (Fin.last p.1.1.1)
        ⟨mv.1.1 + 1, by have := mv.1.2; have := j.2; omega⟩ p.2 mv.2 := by rfl

/-- Elimination multiplier `G_j^{(ρ)} = -W_{ρ+1}^{-1} Z_{ρ+1, j}` (`(\ref{blkg})`). -/
noncomputable def jordanG (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ j : Fin k) : Matrix (TailSuccTopIdx s ρ) (Fin (s j)) ℂ :=
  -(jordanWSucc Ξ Ξc D ρ)⁻¹ * jordanZ Ξ Ξc D ρ j

/-- Definitional unfolding of `jordanG`. -/
theorem jordanG_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ j : Fin k) :
    jordanG Ξ Ξc D ρ j = -(jordanWSucc Ξ Ξc D ρ)⁻¹ * jordanZ Ξ Ξc D ρ j := by rfl

/-- Defining linear equation `W_{ρ+1} * G_j^{(ρ)} = -Z_{ρ+1, j}` when `W_{ρ+1}` is a unit. -/
theorem jordanG_eq {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ} {D : Matrix n n ℂ}
    {ρ : Fin k} (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) (j : Fin k) :
    jordanWSucc Ξ Ξc D ρ * jordanG Ξ Ξc D ρ j = -jordanZ Ξ Ξc D ρ j := by
  rw [jordanG_def, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hWSucc), Matrix.one_mul]

/-- Subblock `G_{ij}` (`(\ref{partg})`) extracted from `G_j^{(ρ)}` at block row `i > ρ`. -/
noncomputable def jordanGBlock (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (i : { i : Fin k // ρ < i }) (j : Fin k) :
    Matrix (Fin (s i.1)) (Fin (s j)) ℂ :=
  Matrix.of fun u v ↦ jordanG Ξ Ξc D ρ j ⟨i, u⟩ v

/-- Definitional unfolding of `jordanGBlock`. -/
theorem jordanGBlock_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ : Fin k) (i : { i : Fin k // ρ < i }) (j : Fin k) :
    jordanGBlock Ξ Ξc D ρ i j = Matrix.of fun u v ↦ jordanG Ξ Ξc D ρ j ⟨i, u⟩ v := by rfl

/-- Entrywise formula for `jordanGBlock`. -/
@[simp, grind =]
theorem jordanGBlock_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ : Fin k) (i : { i : Fin k // ρ < i }) (j : Fin k) (u : Fin (s i.1)) (v : Fin (s j)) :
    jordanGBlock Ξ Ξc D ρ i j u v = jordanG Ξ Ξc D ρ j ⟨i, u⟩ v := by rfl

/-- Schur complement block `S_j = B_{ρ1}^{(ρj)} + W_{ρ,ρ+1} G_j^{(ρ)}` (`line 810`). -/
noncomputable def jordanS (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ j : Fin k) : Matrix (Fin (s ρ)) (Fin (s j)) ℂ :=
  jordanB Ξ Ξc D ρ j (Fin.last ρ.1) 0 + jordanWTopRight Ξ Ξc D ρ * jordanG Ξ Ξc D ρ j

/-- Definitional unfolding of `jordanS`. -/
theorem jordanS_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ j : Fin k) :
    jordanS Ξ Ξc D ρ j =
      jordanB Ξ Ξc D ρ j (Fin.last ρ.1) 0 + jordanWTopRight Ξ Ξc D ρ * jordanG Ξ Ξc D ρ j := by
  rfl

/-- Transformed subblock `\wh B_{l+1,1}^{(jm)}` (`line 1166`). -/
noncomputable def jordanHatB (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ j : Fin k) (l : Fin (j.1 + 1)) (m : Fin k) :
    Matrix (Fin (s j)) (Fin (s m)) ℂ :=
  jordanB Ξ Ξc D j m l 0 +
    (Matrix.of fun u (p : TailSuccTopIdx s ρ) ↦ jordanB Ξ Ξc D j p.1.1 l 0 u p.2) *
      jordanG Ξ Ξc D ρ m

/-- Definitional unfolding of `jordanHatB`. -/
theorem jordanHatB_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ j : Fin k) (l : Fin (j.1 + 1)) (m : Fin k) :
    jordanHatB Ξ Ξc D ρ j l m =
      jordanB Ξ Ξc D j m l 0 +
        (Matrix.of fun u (p : TailSuccTopIdx s ρ) ↦ jordanB Ξ Ξc D j p.1.1 l 0 u p.2) *
          jordanG Ξ Ξc D ρ m := by rfl

/-- Entrywise formula for `jordanHatB` expanded via `jordanGBlock`. -/
@[simp, grind =]
theorem jordanHatB_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ j : Fin k) (l : Fin (j.1 + 1)) (m : Fin k) (u : Fin (s j)) (v : Fin (s m)) :
    jordanHatB Ξ Ξc D ρ j l m u v =
      jordanB Ξ Ξc D j m l 0 u v +
        ∑ i : { i : Fin k // ρ < i },
          (jordanB Ξ Ξc D j i.1 l 0 * jordanGBlock Ξ Ξc D ρ i m) u v := by
  simp only [jordanHatB_def, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
    Fintype.sum_sigma, jordanGBlock_apply]

/-- At `j = ρ` and `l = Fin.last ρ.1`, `\wh B_{ρ1}^{(ρm)}` reduces to `S_m`. -/
theorem jordanHatB_rho_last (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ m : Fin k) :
    jordanHatB Ξ Ξc D ρ ρ (Fin.last ρ.1) m = jordanS Ξ Ξc D ρ m := by
  rw [jordanHatB_def, jordanS_def, jordanWTopRight_def]

/-- Block-companion matrix `\Theta_ρ = cyclicBlockCompanion (ρ.1 + 1) S_ρ` (`(\ref{blks2})`). -/
noncomputable def jordanTheta (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    Matrix (Fin (ρ.1 + 1) × Fin (s ρ)) (Fin (ρ.1 + 1) × Fin (s ρ)) ℂ :=
  Matrix.cyclicBlockCompanion (ρ.1 + 1) (jordanS Ξ Ξc D ρ ρ)

/-- Definitional unfolding of `jordanTheta`. -/
theorem jordanTheta_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ : Fin k) :
    jordanTheta Ξ Ξc D ρ = Matrix.cyclicBlockCompanion (ρ.1 + 1) (jordanS Ξ Ξc D ρ ρ) := by rfl

/-- Entrywise formula for `jordanTheta`. -/
@[simp, grind =]
theorem jordanTheta_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ : Fin k) (l l' : Fin (ρ.1 + 1) × Fin (s ρ)) :
    jordanTheta Ξ Ξc D ρ l l' =
      if (l.1 : ℕ) + 1 = (l'.1 : ℕ) then (1 : Matrix (Fin (s ρ)) (Fin (s ρ)) ℂ) l.2 l'.2
      else if (l.1 : ℕ) + 1 = ρ.1 + 1 ∧ (l'.1 : ℕ) = 0 then jordanS Ξ Ξc D ρ ρ l.2 l'.2
      else 0 := by
  rw [jordanTheta_def, cyclicBlockCompanion_apply]

/-- Characteristic polynomial of `\Theta_ρ` is `(S_ρ.charpoly).comp (X ^ (ρ.1 + 1))`. -/
theorem charpoly_jordanTheta (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    (jordanTheta Ξ Ξc D ρ).charpoly =
      (jordanS Ξ Ξc D ρ ρ).charpoly.comp (X ^ (ρ.1 + 1)) := by
  rw [jordanTheta_def, charpoly_cyclicBlockCompanion]

private lemma isUnit_iff_eval_charpoly_zero_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) : IsUnit M ↔ M.charpoly.eval 0 ≠ 0 := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, eval_charpoly]
  simp [Matrix.det_neg]

/-- `\Theta_ρ` is a unit if and only if `S_ρ` is a unit. -/
theorem isUnit_jordanTheta_iff (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    IsUnit (jordanTheta Ξ Ξc D ρ) ↔ IsUnit (jordanS Ξ Ξc D ρ ρ) := by
  have hchar0 : (jordanTheta Ξ Ξc D ρ).charpoly.eval 0 = (jordanS Ξ Ξc D ρ ρ).charpoly.eval 0 := by
    rw [charpoly_jordanTheta, eval_comp, eval_pow, eval_X, zero_pow (Nat.succ_ne_zero _)]
  rw [isUnit_iff_eval_charpoly_zero_ne_zero, isUnit_iff_eval_charpoly_zero_ne_zero, hchar0]

/-- Partitioned block form of `jordanW Ξ Ξc D ρ` under `tailTopEquivSum s ρ`. -/
theorem jordanW_submatrix_tailTopEquivSum (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    (jordanW Ξ Ξc D ρ).submatrix (tailTopEquivSum s ρ).symm (tailTopEquivSum s ρ).symm =
      fromBlocks (jordanB Ξ Ξc D ρ ρ (Fin.last ρ.1) 0) (jordanWTopRight Ξ Ξc D ρ)
        (jordanZ Ξ Ξc D ρ ρ) (jordanWSucc Ξ Ξc D ρ) := by
  ext (u | p) (v | q) <;> simp

/-- Block UL factorization of `W_ρ` (`(\ref{factw})`) under `IsUnit (jordanWSucc Ξ Ξc D ρ)`. -/
theorem jordanW_factorization {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) :
    (jordanW Ξ Ξc D ρ).submatrix (tailTopEquivSum s ρ).symm (tailTopEquivSum s ρ).symm =
      fromBlocks (jordanS Ξ Ξc D ρ ρ) (jordanWTopRight Ξ Ξc D ρ) 0 (jordanWSucc Ξ Ξc D ρ) *
        fromBlocks 1 0 (-jordanG Ξ Ξc D ρ ρ) 1 := by
  rw [jordanW_submatrix_tailTopEquivSum, fromBlocks_multiply]
  simp [jordanS_def, jordanG_eq hWSucc]

/-- `S_ρ` is a unit if and only if `W_ρ` is a unit, provided `W_{ρ+1}` is a unit. -/
theorem isUnit_jordanS_iff_of_isUnit {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) :
    IsUnit (jordanS Ξ Ξc D ρ ρ) ↔ IsUnit (jordanW Ξ Ξc D ρ) := by
  have hW_eq : IsUnit (jordanW Ξ Ξc D ρ) ↔
      IsUnit ((jordanW Ξ Ξc D ρ).submatrix (tailTopEquivSum s ρ).symm
        (tailTopEquivSum s ρ).symm) := by
    simp only [isUnit_iff_isUnit_det, det_submatrix_equiv_self]
  rw [hW_eq, jordanW_factorization hWSucc]
  have hShear : IsUnit (fromBlocks (1 : Matrix (Fin (s ρ)) (Fin (s ρ)) ℂ) 0
      (-jordanG Ξ Ξc D ρ ρ) (1 : Matrix (TailSuccTopIdx s ρ) (TailSuccTopIdx s ρ) ℂ)) :=
    isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
  have hMul : IsUnit (fromBlocks (jordanS Ξ Ξc D ρ ρ) (jordanWTopRight Ξ Ξc D ρ) 0
      (jordanWSucc Ξ Ξc D ρ) *
        fromBlocks 1 0 (-jordanG Ξ Ξc D ρ ρ) 1) ↔
      IsUnit (fromBlocks (jordanS Ξ Ξc D ρ ρ) (jordanWTopRight Ξ Ξc D ρ) 0
        (jordanWSucc Ξ Ξc D ρ)) := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.mul hShear⟩
    simpa [Matrix.mul_assoc] using h.mul (hShear.unit⁻¹).isUnit
  rw [hMul, isUnit_fromBlocks_zero₂₁]
  exact ⟨fun hS ↦ ⟨hS, hWSucc⟩, fun h ↦ h.1⟩

/-- `\Theta_ρ` is a unit whenever both `W_ρ` and `W_{ρ+1}` are units. -/
theorem isUnit_jordanTheta_of_isUnit_W {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} (hW : IsUnit (jordanW Ξ Ξc D ρ))
    (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) :
    IsUnit (jordanTheta Ξ Ξc D ρ) :=
  (isUnit_jordanTheta_iff Ξ Ξc D ρ).mpr ((isUnit_jordanS_iff_of_isUnit hWSucc).mpr hW)

/-- Factorization of the reduced pencil characteristic polynomial (`(\ref{epen})`):
`pencilCharPoly (jordanPenU s ρ) (jordanW Ξ Ξc D ρ)` equals
`C (-jordanWSucc Ξ Ξc D ρ).det * (jordanS Ξ Ξc D ρ ρ).charpoly`. -/
theorem pencilCharPoly_jordanPenU_jordanW {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) :
    pencilCharPoly (jordanPenU s ρ) (jordanW Ξ Ξc D ρ) =
      C (-jordanWSucc Ξ Ξc D ρ).det * (jordanS Ξ Ξc D ρ ρ).charpoly := by
  let e := (tailTopEquivSum s ρ).symm
  have hsub : pencilCharPoly (jordanPenU s ρ) (jordanW Ξ Ξc D ρ) =
      pencilCharPoly ((jordanPenU s ρ).submatrix e e) ((jordanW Ξ Ξc D ρ).submatrix e e) := by
    simp only [pencilCharPoly_def]
    rw [← det_submatrix_equiv_self e]
    congr 1
  let U' : Matrix (Fin (s ρ) ⊕ TailSuccTopIdx s ρ) (Fin (s ρ) ⊕ TailSuccTopIdx s ρ) ℂ :=
    fromBlocks 1 0 0 0
  let V' : Matrix (Fin (s ρ) ⊕ TailSuccTopIdx s ρ) (Fin (s ρ) ⊕ TailSuccTopIdx s ρ) ℂ :=
    fromBlocks (jordanS Ξ Ξc D ρ ρ) (jordanWTopRight Ξ Ξc D ρ) 0 (jordanWSucc Ξ Ξc D ρ)
  let R : Matrix (Fin (s ρ) ⊕ TailSuccTopIdx s ρ) (Fin (s ρ) ⊕ TailSuccTopIdx s ρ) ℂ :=
    fromBlocks 1 0 (-jordanG Ξ Ξc D ρ ρ) 1
  have hU'R : U' * R = U' := by
    simp [U', R, fromBlocks_multiply]
  have hRdet : R.det = 1 := by
    simp [R]
  rw [hsub, jordanPenU_submatrix, jordanW_factorization hWSucc]
  change pencilCharPoly U' (V' * R) = _
  rw [← hU'R, ← Matrix.one_mul (U' * R), ← Matrix.one_mul (V' * R),
    ← Matrix.mul_assoc 1 U' R, ← Matrix.mul_assoc 1 V' R,
    pencilCharPoly_mul_left_right 1 U' V' R, det_one, hRdet, mul_one, C_1, one_mul]
  rw [show pencilCharPoly U' V' =
      pencilCharPoly (1 : Matrix (Fin (s ρ)) (Fin (s ρ)) ℂ) (jordanS Ξ Ξc D ρ ρ) *
        pencilCharPoly 0 (jordanWSucc Ξ Ξc D ρ) from
      pencilCharPoly_fromBlocks_zero _ _ _ _ _ _,
    pencilCharPoly_one, mul_comm]
  congr 1
  simpa [pencilCharPoly_def, Matrix.map_neg] using
    (C.map_det (-jordanWSucc Ξ Ξc D ρ)).symm

/-- Root-multiset equality for the reduced pencil characteristic polynomial (`(\ref{epen})`). -/
theorem pencilCharPoly_jordanPenU_jordanW_roots {Ξ : Matrix n (JordanIdx s) ℂ}
    {Ξc : Matrix n mc ℂ} {D : Matrix n n ℂ} {ρ : Fin k}
    (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) :
    (pencilCharPoly (jordanPenU s ρ) (jordanW Ξ Ξc D ρ)).roots =
      (jordanS Ξ Ξc D ρ ρ).charpoly.roots := by
  have hdet_ne : (-jordanWSucc Ξ Ξc D ρ).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det]
    exact hWSucc.neg
  rw [pencilCharPoly_jordanPenU_jordanW hWSucc, roots_C_mul _ hdet_ne]

/-- Nullspace characterization for the reduced pencil `(γ • jordanPenU s ρ - jordanW Ξ Ξc D ρ)`
(`(\ref{invw})`). -/
theorem jordanPen_mulVec_eq_zero_iff {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) (γ : ℂ)
    (v : TailTopIdx s ρ → ℂ) :
    (γ • jordanPenU s ρ - jordanW Ξ Ξc D ρ) *ᵥ v = 0 ↔
      jordanS Ξ Ξc D ρ ρ *ᵥ (fun u ↦ v ⟨⟨ρ, le_rfl⟩, u⟩) =
        γ • (fun u ↦ v ⟨⟨ρ, le_rfl⟩, u⟩) ∧
      (fun p : TailSuccTopIdx s ρ ↦ v ⟨⟨p.1.1, p.1.2.le⟩, p.2⟩) =
        jordanG Ξ Ξc D ρ ρ *ᵥ (fun u ↦ v ⟨⟨ρ, le_rfl⟩, u⟩) := by
  let e := (tailTopEquivSum s ρ).symm
  let φ : Fin (s ρ) → ℂ := fun u ↦ v ⟨⟨ρ, le_rfl⟩, u⟩
  let ψ : TailSuccTopIdx s ρ → ℂ := fun p ↦ v ⟨⟨p.1.1, p.1.2.le⟩, p.2⟩
  have hve : v ∘ e = Sum.elim φ ψ := by
    ext (u | p) <;> rfl
  have hsub_mv :
      ((γ • jordanPenU s ρ - jordanW Ξ Ξc D ρ).submatrix e e) *ᵥ (v ∘ e) =
        ((γ • jordanPenU s ρ - jordanW Ξ Ξc D ρ) *ᵥ v) ∘ e := by
    rw [submatrix_mulVec_equiv]
    congr 2
    ext x
    simp
  have hmul : (γ • jordanPenU s ρ - jordanW Ξ Ξc D ρ) *ᵥ v = 0 ↔
      ((γ • jordanPenU s ρ - jordanW Ξ Ξc D ρ).submatrix e e) *ᵥ (v ∘ e) = 0 := by
    rw [hsub_mv]
    constructor
    · intro h; simp [h]
    · intro h
      ext j
      simpa using congrFun h (e.symm j)
  have hmat : (γ • jordanPenU s ρ - jordanW Ξ Ξc D ρ).submatrix e e =
      fromBlocks (γ • 1 - jordanS Ξ Ξc D ρ ρ) (-jordanWTopRight Ξ Ξc D ρ) 0
        (-jordanWSucc Ξ Ξc D ρ) *
        fromBlocks 1 0 (-jordanG Ξ Ξc D ρ ρ) 1 := by
    rw [show (γ • jordanPenU s ρ - jordanW Ξ Ξc D ρ).submatrix e e =
        γ • ((jordanPenU s ρ).submatrix e e) - (jordanW Ξ Ξc D ρ).submatrix e e from rfl,
      jordanPenU_submatrix, jordanW_factorization hWSucc]
    simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, zero_add]
    ext (u | p) (v | q) <;> simp [jordanS_def, jordanG_eq hWSucc]
    ring
  rw [hmul, hmat, hve, ← mulVec_mulVec]
  have hshear : fromBlocks (1 : Matrix (Fin (s ρ)) (Fin (s ρ)) ℂ) 0 (-jordanG Ξ Ξc D ρ ρ) 1 *ᵥ
      Sum.elim φ ψ = Sum.elim φ (ψ - jordanG Ξ Ξc D ρ ρ *ᵥ φ) := by
    rw [fromBlocks_mulVec]
    ext (u | p) <;> simp [Matrix.neg_mulVec, sub_eq_neg_add]
  rw [hshear, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  constructor
  · intro h
    have htop : (γ • 1 - jordanS Ξ Ξc D ρ ρ) *ᵥ φ +
        (-jordanWTopRight Ξ Ξc D ρ) *ᵥ (ψ - jordanG Ξ Ξc D ρ ρ *ᵥ φ) = 0 := by
      ext u; simpa using congrFun h (Sum.inl u)
    have hbot : (-jordanWSucc Ξ Ξc D ρ) *ᵥ (ψ - jordanG Ξ Ξc D ρ ρ *ᵥ φ) = 0 := by
      ext p; simpa using congrFun h (Sum.inr p)
    have hdiff : ψ - jordanG Ξ Ξc D ρ ρ *ᵥ φ = 0 := by
      have hdet : IsUnit (-jordanWSucc Ξ Ξc D ρ).det :=
        (isUnit_iff_isUnit_det _).mp hWSucc.neg
      have h' := congrArg ((-jordanWSucc Ξ Ξc D ρ)⁻¹ *ᵥ ·) hbot
      simpa [mulVec_mulVec, nonsing_inv_mul _ hdet] using h'
    rw [hdiff, mulVec_zero, add_zero, sub_mulVec, Matrix.smul_mulVec, one_mulVec,
      sub_eq_zero] at htop
    exact ⟨htop.symm, sub_eq_zero.mp hdiff⟩
  · rintro ⟨hS, hψ⟩
    have hdiff : ψ - jordanG Ξ Ξc D ρ ρ *ᵥ φ = 0 := sub_eq_zero.mpr hψ
    rw [hdiff, mulVec_zero, add_zero, mulVec_zero]
    ext (u | p)
    · have hSu : (jordanS Ξ Ξc D ρ ρ *ᵥ φ) u = γ * φ u := by
        simpa [φ, Pi.smul_apply, smul_eq_mul] using congrFun hS u
      simp [sub_mulVec, Matrix.smul_mulVec, hSu]
    · simp

/-- Any nonzero null vector of `γ • jordanPenU s ρ - jordanW Ξ Ξc D ρ` projects onto a nonzero
eigenvector of `jordanS Ξ Ξc D ρ ρ` with eigenvalue `γ` (`(\ref{invw})`). -/
theorem isEigenvector_jordanS_of_pencil {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) {γ : ℂ}
    {v : TailTopIdx s ρ → ℂ} (hv0 : v ≠ 0)
    (hv : (γ • jordanPenU s ρ - jordanW Ξ Ξc D ρ) *ᵥ v = 0) :
    (fun u ↦ v ⟨⟨ρ, le_rfl⟩, u⟩) ≠ 0 ∧
      jordanS Ξ Ξc D ρ ρ *ᵥ (fun u ↦ v ⟨⟨ρ, le_rfl⟩, u⟩) =
        γ • (fun u ↦ v ⟨⟨ρ, le_rfl⟩, u⟩) := by
  obtain ⟨hS, hψ⟩ := (jordanPen_mulVec_eq_zero_iff hWSucc γ v).mp hv
  refine ⟨fun hφ ↦ hv0 ?_, hS⟩
  ext p
  rcases p with ⟨⟨j, hj⟩, r⟩
  by_cases hjρ : j = ρ
  · subst hjρ; exact congrFun hφ r
  · have hlt : ρ < j := lt_of_le_of_ne hj (Ne.symm hjρ)
    have hzero : jordanG Ξ Ξc D ρ ρ *ᵥ (fun u ↦ v ⟨⟨ρ, le_rfl⟩, u⟩) = 0 := by
      rw [hφ, mulVec_zero]
    exact congrFun (hψ.trans hzero) ⟨⟨j, hlt⟩, r⟩

end SubblocksAndPencil

/-! ### 3. Concrete `Fin 2` Jordan-block non-vacuity and sharpness witnesses -/

section Witnesses

open scoped Matrix.Norms.Elementwise

/-- Concrete `k = 2`, `s = ![1, 1]`, `mc = Fin 1` witness exercising nonzero `jordanNilp`,
bijective `fromCols Ξ Ξc`, invertible `W₀, W₁, S₀, S₁, Θ₀, Θ₁`, and active analytic Riccati
decoupling at `lam₀ = 0` with `deriv P 0 ≠ 0`. -/
theorem witness_jordan_riccati_fin_two_by_two :
    let s : Fin 2 → ℕ := ![1, 1]
    let Ξ : Matrix (JordanIdx s ⊕ Fin 1) (JordanIdx s) ℂ := fromRows 1 0
    let Ξc : Matrix (JordanIdx s ⊕ Fin 1) (Fin 1) ℂ := fromRows 0 1
    let A₂₂ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let A : Matrix (JordanIdx s ⊕ Fin 1) (JordanIdx s ⊕ Fin 1) ℂ :=
      fromBlocks (jordanNilp s) 0 0 A₂₂
    let D₁₁ : Matrix (JordanIdx s) (JordanIdx s) ℂ := Matrix.of fun p q ↦
      if (p.1 = 0 ∧ p.2.1.1 = 0 ∧ q.1 = 0 ∧ q.2.1.1 = 0) ∨
         (p.1 = 1 ∧ p.2.1.1 = 1 ∧ q.1 = 1 ∧ q.2.1.1 = 0) then 1 else 0
    let D₂₁ : Matrix (Fin 1) (JordanIdx s) ℂ := Matrix.of fun _ _ ↦ 1
    let D : Matrix (JordanIdx s ⊕ Fin 1) (JordanIdx s ⊕ Fin 1) ℂ :=
      fromBlocks D₁₁ 0 D₂₁ 0
    jordanNilp s ≠ 0 ∧
      Function.Bijective (fromCols Ξ Ξc).toLin' ∧
      (∀ i : Fin 2, IsUnit (jordanW Ξ Ξc D i) ∧ IsUnit (jordanS Ξ Ξc D i i) ∧
        IsUnit (jordanTheta Ξ Ξc D i)) ∧
      ∃ P : ℂ → Matrix (Fin 1) (JordanIdx s) ℂ,
        AnalyticAt ℂ P 0 ∧ P 0 = 0 ∧ deriv P 0 ≠ 0 ∧
        (∀ᶠ t in nhds 0,
          (A + t • D) * (Ξ + Ξc * P t) =
            (Ξ + Ξc * P t) *
              ((0 : ℂ) • 1 + jordanNilp s + t • (jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P t)) ∧
          Function.Bijective (fromCols (Ξ + Ξc * P t) Ξc).toLin') := by
  intro s Ξ Ξc A₂₂ A D₁₁ D₂₁ D
  have hN0 : jordanNilp s ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h ⟨1, 0, ⟨0, by decide⟩⟩) ⟨1, 1, ⟨0, by decide⟩⟩
    simp at h01
  have hS1 : fromCols Ξ Ξc = 1 := by
    ext (p | c) (q | c') <;> simp [Ξ, Ξc, Matrix.one_apply]
  have hInv : IsUnit (fromCols Ξ Ξc) := by rw [hS1]; exact isUnit_one
  have hBij : Function.Bijective (fromCols Ξ Ξc).toLin' := bijective_toLin'_iff_isUnit.mpr hInv
  have hinvS : jordanInv Ξ Ξc = 1 := by rw [jordanInv_eq_inv hInv, hS1, inv_one]
  have hSig : jordanSigma Ξ Ξc = Ξ := by
    ext (p | c) q <;> simp [jordanSigma_apply, hinvS, Ξ, Matrix.one_apply, eq_comm]
  have hSigC : jordanSigmaC Ξ Ξc = Ξc := by
    ext (p | c) c' <;> simp [jordanSigmaC_apply, hinvS, Ξc, Matrix.one_apply, eq_comm]
  have hD11 : jordanD11 Ξ Ξc D = D₁₁ := by
    rw [jordanD11_def, hSig]
    simp [Ξ, D, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
  have hD21 : jordanD21 Ξ Ξc D = D₂₁ := by
    rw [jordanD21_def, hSigC]
    simp [Ξ, Ξc, D, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
  have hW0_eq : jordanW Ξ Ξc D 0 = 1 := by
    ext ⟨⟨j₁, hj₁⟩, u₁⟩ ⟨⟨j₂, hj₂⟩, u₂⟩
    rw [jordanW_apply, jordanB_apply, hD11]
    fin_cases j₁ <;> fin_cases j₂
    · have hu : u₁ = u₂ := Fin.ext (by have := u₁.isLt; have := u₂.isLt; simp [s] at *; omega)
      subst hu; simp [D₁₁]
    · simp [D₁₁]
    · simp [D₁₁]
    · have hu : u₁ = u₂ := Fin.ext (by have := u₁.isLt; have := u₂.isLt; simp [s] at *; omega)
      subst hu; simp [D₁₁]
  have hW1_eq : jordanW Ξ Ξc D 1 = 1 := by
    ext ⟨⟨j₁, hj₁⟩, u₁⟩ ⟨⟨j₂, hj₂⟩, u₂⟩
    rw [jordanW_apply, jordanB_apply, hD11]
    have hj₁' : j₁ = 1 := Fin.ext (by omega)
    have hj₂' : j₂ = 1 := Fin.ext (by omega)
    subst hj₁' hj₂'
    have hu : u₁ = u₂ := Fin.ext (by have := u₁.isLt; have := u₂.isLt; simp [s] at *; omega)
    subst hu
    simp [D₁₁]
  have hWSucc0 : IsUnit (jordanWSucc Ξ Ξc D 0) :=
    (isUnit_jordanWSucc_iff Ξ Ξc D 0).mpr fun h ↦ by
      rw [show (⟨(0 : Fin 2).1 + 1, h⟩ : Fin 2) = 1 from rfl, hW1_eq]
      exact isUnit_one
  have hWSucc1 : IsUnit (jordanWSucc Ξ Ξc D 1) :=
    (isUnit_jordanWSucc_iff Ξ Ξc D 1).mpr fun h ↦ absurd h (by omega)
  have hAll : ∀ i : Fin 2, IsUnit (jordanW Ξ Ξc D i) ∧ IsUnit (jordanS Ξ Ξc D i i) ∧
      IsUnit (jordanTheta Ξ Ξc D i) := by
    intro i
    fin_cases i
    · have hW0 : IsUnit (jordanW Ξ Ξc D 0) := by rw [hW0_eq]; exact isUnit_one
      exact ⟨hW0, (isUnit_jordanS_iff_of_isUnit hWSucc0).mpr hW0,
        isUnit_jordanTheta_of_isUnit_W hW0 hWSucc0⟩
    · have hW1 : IsUnit (jordanW Ξ Ξc D 1) := by rw [hW1_eq]; exact isUnit_one
      exact ⟨hW1, (isUnit_jordanS_iff_of_isUnit hWSucc1).mpr hW1,
        isUnit_jordanTheta_of_isUnit_W hW1 hWSucc1⟩
  have hA : A * fromCols Ξ Ξc =
      fromCols Ξ Ξc * fromBlocks ((0 : ℂ) • 1 + jordanNilp s) 0 0 A₂₂ := by
    rw [hS1, Matrix.mul_one, Matrix.one_mul, zero_smul, zero_add]
  have hSpec : (0 : ℂ) ∉ spectrum ℂ A₂₂ := by
    rw [show A₂₂ = 1 from rfl, spectrum.one_eq]
    simp
  obtain ⟨P, hP_an, hP0, hP_ev, hP_deriv⟩ :=
    exists_analyticAt_jordan_riccati_decoupling
      (A := A) (D := D) (A₂₂ := A₂₂) (lam₀ := (0 : ℂ)) hBij hA hSpec
  have hderiv_ne : deriv P 0 ≠ 0 := by
    intro h0
    rw [h0, Matrix.mul_zero, Matrix.zero_mul, sub_zero, zero_add, hD21] at hP_deriv
    have hc := congrFun (congrFun hP_deriv 0) ⟨0, 0, ⟨0, by decide⟩⟩
    simp [D₂₁] at hc
  refine ⟨hN0, hBij, hAll, P, hP_an, hP0, hderiv_ne, ?_⟩
  filter_upwards [hP_ev] with t ⟨_, _, hCol, hUt, _⟩
  exact ⟨hCol, hUt⟩

/-- Sharpness witness for `lam₀ ∉ spectrum ℂ A₂₂`: when
`lam₀ = 0 ∈ spectrum ℂ (0 : Matrix (Fin 1) (Fin 1) ℂ)` and `jordanD21 Ξ Ξc D ≠ 0`, the first-order
derivative equation `A₂₂ * P₀ - P₀ * (lam₀ • 1 + jordanNilp s) + jordanD21 Ξ Ξc D = 0` has no
solution `P₀`. -/
theorem sharpness_jordan_riccati_mem_spectrum :
    let s : Fin 2 → ℕ := ![1, 1]
    let Ξ : Matrix (JordanIdx s ⊕ Fin 1) (JordanIdx s) ℂ := fromRows 1 0
    let Ξc : Matrix (JordanIdx s ⊕ Fin 1) (Fin 1) ℂ := fromRows 0 1
    let A₂₂ : Matrix (Fin 1) (Fin 1) ℂ := 0
    let D₂₁ : Matrix (Fin 1) (JordanIdx s) ℂ := Matrix.of fun _ _ ↦ 1
    let D : Matrix (JordanIdx s ⊕ Fin 1) (JordanIdx s ⊕ Fin 1) ℂ :=
      fromBlocks 0 0 D₂₁ 0
    (0 : ℂ) ∈ spectrum ℂ A₂₂ ∧
      ¬ ∃ P₀ : Matrix (Fin 1) (JordanIdx s) ℂ,
        A₂₂ * P₀ - P₀ * ((0 : ℂ) • 1 + jordanNilp s) + jordanD21 Ξ Ξc D = 0 := by
  intro s Ξ Ξc A₂₂ D₂₁ D
  have hSpec : (0 : ℂ) ∈ spectrum ℂ A₂₂ := by
    simp [A₂₂]
  have hS1 : fromCols Ξ Ξc = 1 := by
    ext (p | c) (q | c') <;> simp [Ξ, Ξc, Matrix.one_apply]
  have hInv : IsUnit (fromCols Ξ Ξc) := by rw [hS1]; exact isUnit_one
  have hinvS : jordanInv Ξ Ξc = 1 := by rw [jordanInv_eq_inv hInv, hS1, inv_one]
  have hSigC : jordanSigmaC Ξ Ξc = Ξc := by
    ext (p | c) c' <;> simp [jordanSigmaC_apply, hinvS, Ξc, Matrix.one_apply, eq_comm]
  have hD21 : jordanD21 Ξ Ξc D = D₂₁ := by
    rw [jordanD21_def, hSigC]
    simp [Ξ, Ξc, D, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
  refine ⟨hSpec, ?_⟩
  rintro ⟨P₀, hEq⟩
  rw [show A₂₂ = 0 from rfl, Matrix.zero_mul, zero_smul, zero_add, zero_sub, hD21] at hEq
  have hc := congrFun (congrFun hEq 0) ⟨0, 0, ⟨0, by decide⟩⟩
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.zero_apply] at hc
  have hcol0 : ∀ p : JordanIdx s, jordanNilp s p ⟨0, 0, ⟨0, by decide⟩⟩ = 0 := fun p ↦ by
    simp [jordanNilp_apply]
  simp only [hcol0, mul_zero, Finset.sum_const_zero, neg_zero, zero_add, D₂₁, Matrix.of_apply,
    one_ne_zero] at hc

end Witnesses

end Papers.arxiv_2311_12219
