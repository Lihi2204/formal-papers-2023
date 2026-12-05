module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Minh Nguyen, Iain Weissburg, Haewon
   Jeong, "Coded Computing for Fault-Tolerant Parallel QR Decomposition", arXiv:2311.11943 (v1),
   https://arxiv.org/abs/2311.11943. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2311_11943.EncodingAndMDS

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Sequential Modified Gram-Schmidt Factorization and Row-Projection Analysis

This module formalizes the sequential Modified Gram-Schmidt (MGS) algorithm on real rectangular
matrices, its step-by-step orthogonality and column-decomposition invariants, its unconditional
matrix factorization and full-rank column unitarity, prefix-naturality on leading column blocks,
and the row-projection identity from Quang Minh Nguyen, Iain Weissburg, and Haewon Jeong,
*"Coded Computing for Fault-Tolerant Parallel QR Decomposition"* (`arXiv:2311.11943v1`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_11943.colL2Norm`, `colL2Norm_sq`, `colL2Norm_eq_zero_iff`,
  `colL2Norm_smul_inv_smul`, `colL2Norm_eq_euclideanNorm`: Euclidean column `ℓ₂` norm and its
  agreement with `EuclideanSpace ℝ (Fin M)`.
* `Papers.arxiv_2311_11943.seqMGSU`, `seqMGSQ`, `seqMGSR`, `isUpperTriangular_seqMGSR`,
  `dotProduct_col_seqMGSQ_eq_zero`, `seqMGS_mul_eq`, `isUnit_det_seqMGSR_of_linearIndependent`,
  `seqMGSR_diag_pos_of_linearIndependent`, `isUnitaryCols_seqMGSQ_of_linearIndependent`:
  sequential Modified Gram-Schmidt iterates, unconditional exact QR factorization, and full-rank
  column unitarity.
* `Papers.arxiv_2311_11943.leftCols_seqMGS_of_le`, `topRows_leftCols_seqMGSR_of_le`:
  prefix-naturality of sequential MGS on the leading `n` columns for `t ≤ n`.
* `Papers.arxiv_2311_11943.obs_seqMGS_preserve`, `obs_seqMGS_post_update_counterexample`,
  `obs_seqMGS_post_update_kronecker_counterexample`: pre-update row-projection identity and
  post-update counterexamples on two-way MDS-encoded full-rank matrices.

## Source correspondence

* Section 3 (`sysmod.tex:76-102`, Algorithm 3.1) and Appendix B.1
  (`ex_article.tex:487-514`, Algorithm B.1):
  `colL2Norm`, `seqMGSU`, `seqMGSQ`, `seqMGSR`, `isUpperTriangular_seqMGSR`,
  `dotProduct_col_seqMGSQ_eq_zero`, `seqMGS_mul_eq`, `isUnit_det_seqMGSR_of_linearIndependent`,
  `seqMGSR_diag_pos_of_linearIndependent`, `isUnitaryCols_seqMGSQ_of_linearIndependent`.
* Appendix B.1 (`ex_article.tex:555-563`, Observation B.1,
  `\eqref{R_equation1}`): `obs_seqMGS_preserve`, `dotProduct_col_seqMGSQ_seqMGSU_succ_eq_zero`,
  `obs_seqMGS_post_update_counterexample`, `obs_seqMGS_post_update_kronecker_counterexample`.

## Formalization Notes

In Appendix B.1 (`ex_article.tex:555-563`, Observation B.1, `\eqref{R_equation1}`), the statement
writes $\bm{r}_t^{(t)} = \bm{q}_t^T U^{(t)} = \bm{q}_t^T \widetilde{A}$ "at the end of iteration
$t$." In Algorithm B.1 (`ex_article.tex:507-512`), row $t$ of $R$ is computed on line 8 as
$r_{tj} = \bm{q}_t^T \bm{u}_j$ from the *pre-update* residual matrix $U^{(t-1)}$, before line 9
subtracts $r_{tj} \bm{q}_t$ from trailing columns $j > t$ to produce $U^{(t)}$. With the
pre-update residual `seqMGSU A k.1`, both identities $\bm{r}_t^{(t)} = \bm{q}_t^T U^{(t-1)}$ and
$\bm{r}_t^{(t)} = \bm{q}_t^T \widetilde{A}$ hold unconditionally (`obs_seqMGS_preserve`), and the
latter identity is the one used in the horizontal-checksum proof (`ex_article.tex:589-600`). With
the *post-update* residual `seqMGSU A (k.1 + 1)` at the end of iteration $t$, every trailing entry
$j > t$ of $\bm{q}_t^T U^{(t)}$ vanishes by orthogonal projection
(`dotProduct_col_seqMGSQ_seqMGSU_succ_eq_zero`); `obs_seqMGS_post_update_counterexample` and
`obs_seqMGS_post_update_kronecker_counterexample` exhibit concrete full-rank two-way MDS-encoded
counterexamples (including $(n, p_r, p_c, b, f) = (4, 2, 2, 2, 1)$ satisfying $p_r p_c \le n$,
$2 f \le \min(p_r, p_c)$, and $\widetilde{G}_1 = -\frac{1}{2} \widetilde{V} \widetilde{V}^T$)
where $\bm{q}_1^T U^{(1)} \ne \bm{r}_1^{(1)}$.
-/

public section

namespace Papers.arxiv_2311_11943

open PaperLib.Matrix
open scoped Matrix

/-! ### Euclidean Column Norm and Sequential Modified Gram-Schmidt -/

section SequentialMGS

/-- Euclidean `ℓ₂` norm `√(∑ i, v i ^ 2)` of a column vector `v : Fin M → ℝ`. -/
noncomputable def colL2Norm {M : ℕ} (v : Fin M → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin M, v i ^ 2)

theorem colL2Norm_def {M : ℕ} (v : Fin M → ℝ) :
    colL2Norm v = Real.sqrt (∑ i : Fin M, v i ^ 2) := by rfl

@[simp] theorem colL2Norm_zero {M : ℕ} : colL2Norm (0 : Fin M → ℝ) = 0 := by
  simp [colL2Norm]

theorem colL2Norm_nonneg {M : ℕ} (v : Fin M → ℝ) : 0 ≤ colL2Norm v :=
  Real.sqrt_nonneg _

theorem colL2Norm_sq {M : ℕ} (v : Fin M → ℝ) : colL2Norm v ^ 2 = dotProduct v v := by
  have hnn : 0 ≤ ∑ i : Fin M, v i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)
  rw [colL2Norm, Real.sq_sqrt hnn, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ sq (v i)

theorem colL2Norm_eq_zero_iff {M : ℕ} {v : Fin M → ℝ} : colL2Norm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hsum : ∑ i : Fin M, v i ^ 2 = 0 := by
      have hsq : colL2Norm v ^ 2 = 0 := by rw [h]; ring
      rw [colL2Norm_sq, dotProduct] at hsq
      simpa [sq] using hsq
    ext i
    have hi : v i ^ 2 ≤ 0 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg (v i)))
  · rintro rfl
    exact colL2Norm_zero

theorem colL2Norm_pos_iff {M : ℕ} {v : Fin M → ℝ} : 0 < colL2Norm v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (colL2Norm_nonneg v), ne_comm, Ne, colL2Norm_eq_zero_iff]

/-- Scaling the normalized vector `(colL2Norm v)⁻¹ • v` back by `colL2Norm v` recovers `v`
unconditionally, including when `v = 0`. -/
theorem colL2Norm_smul_inv_smul {M : ℕ} (v : Fin M → ℝ) :
    colL2Norm v • ((colL2Norm v)⁻¹ • v) = v := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hne : colL2Norm v ≠ 0 := mt colL2Norm_eq_zero_iff.mp hv
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Agreement of `colL2Norm` with the canonical norm on `EuclideanSpace ℝ (Fin M)`. -/
theorem colL2Norm_eq_euclideanNorm {M : ℕ} (v : Fin M → ℝ) :
    colL2Norm v = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq, colL2Norm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Intermediate residual-column matrix `U^{(t)}` in sequential Modified Gram-Schmidt after `t`
column-orthogonalization steps on `A : Matrix (Fin M) (Fin N) ℝ`. -/
noncomputable def seqMGSU {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    ℕ → Matrix (Fin M) (Fin N) ℝ
  | 0 => A
  | t + 1 =>
    if ht : t < N then
      let k : Fin N := ⟨t, ht⟩
      let u_k := (seqMGSU A t).col k
      let q_k := (colL2Norm u_k)⁻¹ • u_k
      Matrix.of fun i j ↦
        if k < j then seqMGSU A t i j - dotProduct q_k ((seqMGSU A t).col j) * q_k i
        else seqMGSU A t i j
    else seqMGSU A t

/-- Intermediate orthogonal-column factor `Q^{(t)}` in sequential Modified Gram-Schmidt after `t`
steps on `A : Matrix (Fin M) (Fin N) ℝ`. -/
noncomputable def seqMGSQ {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    ℕ → Matrix (Fin M) (Fin N) ℝ
  | 0 => A
  | t + 1 =>
    if ht : t < N then
      let k : Fin N := ⟨t, ht⟩
      let u_k := (seqMGSU A t).col k
      let q_k := (colL2Norm u_k)⁻¹ • u_k
      Matrix.of fun i j ↦ if j = k then q_k i else seqMGSQ A t i j
    else seqMGSQ A t

/-- Intermediate upper-triangular factor `R^{(t)}` in sequential Modified Gram-Schmidt after `t`
steps on `A : Matrix (Fin M) (Fin N) ℝ`. -/
noncomputable def seqMGSR {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    ℕ → Matrix (Fin N) (Fin N) ℝ
  | 0 => 0
  | t + 1 =>
    if ht : t < N then
      let k : Fin N := ⟨t, ht⟩
      let u_k := (seqMGSU A t).col k
      let r_kk := colL2Norm u_k
      let q_k := r_kk⁻¹ • u_k
      Matrix.of fun i j ↦
        if i = k then
          if j = k then r_kk
          else if k < j then dotProduct q_k ((seqMGSU A t).col j)
          else 0
        else seqMGSR A t i j
    else seqMGSR A t

@[simp] theorem seqMGSU_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    seqMGSU A 0 = A := by rfl
@[simp] theorem seqMGSQ_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    seqMGSQ A 0 = A := by rfl
@[simp] theorem seqMGSR_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    seqMGSR A 0 = 0 := by rfl

theorem seqMGSU_succ_of_lt {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {t : ℕ} (ht : t < N) :
    seqMGSU A (t + 1) =
      let k : Fin N := ⟨t, ht⟩
      let u_k := (seqMGSU A t).col k
      let q_k := (colL2Norm u_k)⁻¹ • u_k
      Matrix.of fun i j ↦
        if k < j then seqMGSU A t i j - dotProduct q_k ((seqMGSU A t).col j) * q_k i
        else seqMGSU A t i j := by
  simp only [seqMGSU, ht, ↓reduceDIte]

theorem seqMGSU_succ_of_ge {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {t : ℕ} (ht : N ≤ t) :
    seqMGSU A (t + 1) = seqMGSU A t := by
  have hlt : ¬ t < N := Nat.not_lt.mpr ht
  simp only [seqMGSU, hlt, ↓reduceDIte]

theorem seqMGSQ_succ_of_lt {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {t : ℕ} (ht : t < N) :
    seqMGSQ A (t + 1) =
      let k : Fin N := ⟨t, ht⟩
      let u_k := (seqMGSU A t).col k
      let q_k := (colL2Norm u_k)⁻¹ • u_k
      Matrix.of fun i j ↦ if j = k then q_k i else seqMGSQ A t i j := by
  simp only [seqMGSQ, ht, ↓reduceDIte]

theorem seqMGSQ_succ_of_ge {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {t : ℕ} (ht : N ≤ t) :
    seqMGSQ A (t + 1) = seqMGSQ A t := by
  have hlt : ¬ t < N := Nat.not_lt.mpr ht
  simp only [seqMGSQ, hlt, ↓reduceDIte]

theorem seqMGSR_succ_of_lt {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {t : ℕ} (ht : t < N) :
    seqMGSR A (t + 1) =
      let k : Fin N := ⟨t, ht⟩
      let u_k := (seqMGSU A t).col k
      let r_kk := colL2Norm u_k
      let q_k := r_kk⁻¹ • u_k
      Matrix.of fun i j ↦
        if i = k then
          if j = k then r_kk
          else if k < j then dotProduct q_k ((seqMGSU A t).col j)
          else 0
        else seqMGSR A t i j := by
  simp only [seqMGSR, ht, ↓reduceDIte]

theorem seqMGSR_succ_of_ge {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {t : ℕ} (ht : N ≤ t) :
    seqMGSR A (t + 1) = seqMGSR A t := by
  have hlt : ¬ t < N := Nat.not_lt.mpr ht
  simp only [seqMGSR, hlt, ↓reduceDIte]

theorem seqMGSR_succ_of_ne {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {t : ℕ} (ht : t < N)
    {i : Fin N} (hi : i ≠ ⟨t, ht⟩) (j : Fin N) :
    seqMGSR A (t + 1) i j = seqMGSR A t i j := by
  rw [seqMGSR_succ_of_lt A ht]
  simp [hi]

@[simp] theorem seqMGSU_zero_matrix {M N : ℕ} (t : ℕ) :
    seqMGSU (0 : Matrix (Fin M) (Fin N) ℝ) t = 0 := by
  induction t with
  | zero => rfl
  | succ s ih =>
    by_cases hs : s < N
    · rw [seqMGSU_succ_of_lt _ hs]
      ext i j
      simp [ih]
    · rw [seqMGSU_succ_of_ge _ (Nat.not_lt.mp hs), ih]

@[simp] theorem seqMGSQ_zero_matrix {M N : ℕ} (t : ℕ) :
    seqMGSQ (0 : Matrix (Fin M) (Fin N) ℝ) t = 0 := by
  induction t with
  | zero => rfl
  | succ s ih =>
    by_cases hs : s < N
    · rw [seqMGSQ_succ_of_lt _ hs]
      ext i j
      simp [ih]
    · rw [seqMGSQ_succ_of_ge _ (Nat.not_lt.mp hs), ih]

@[simp] theorem seqMGSR_zero_matrix {M N : ℕ} (t : ℕ) :
    seqMGSR (0 : Matrix (Fin M) (Fin N) ℝ) t = 0 := by
  have hcol0 : ∀ j : Fin N, (0 : Matrix (Fin M) (Fin N) ℝ).col j = 0 := fun _ ↦ rfl
  induction t with
  | zero => rfl
  | succ s ih =>
    by_cases hs : s < N
    · rw [seqMGSR_succ_of_lt _ hs]
      ext i j
      simp [ih, hcol0]
    · rw [seqMGSR_succ_of_ge _ (Nat.not_lt.mp hs), ih]

theorem seqMGSU_of_ge {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {t : ℕ} (ht : N ≤ t) :
    seqMGSU A t = seqMGSU A N := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ s hs ih => rw [seqMGSU_succ_of_ge A hs, ih]

theorem seqMGSQ_of_ge {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {t : ℕ} (ht : N ≤ t) :
    seqMGSQ A t = seqMGSQ A N := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ s hs ih => rw [seqMGSQ_succ_of_ge A hs, ih]

theorem seqMGSR_of_ge {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {t : ℕ} (ht : N ≤ t) :
    seqMGSR A t = seqMGSR A N := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ s hs ih => rw [seqMGSR_succ_of_ge A hs, ih]

/-- Column `j` of `seqMGSU A t` stabilizes once `j.1 ≤ t`. -/
theorem col_seqMGSU_of_le {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (j : Fin N) {t : ℕ}
    (ht : j.1 ≤ t) : (seqMGSU A t).col j = (seqMGSU A j.1).col j := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    ext m
    by_cases hlt : s < N
    · have hnkj : ¬ (⟨s, hlt⟩ : Fin N) < j := Nat.not_lt.mpr hs
      have h1 : (seqMGSU A (s + 1)).col j m = seqMGSU A s m j := by
        simp [Matrix.col_apply, seqMGSU_succ_of_lt A hlt, hnkj]
      rw [h1]
      exact congrFun ih m
    · rw [seqMGSU_succ_of_ge A (Nat.not_lt.mp hlt), ih]

/-- Column `j` of `seqMGSQ A t` equals `A.col j` prior to step `j.1 + 1`. -/
theorem col_seqMGSQ_of_le {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (j : Fin N) {t : ℕ}
    (ht : t ≤ j.1) : (seqMGSQ A t).col j = A.col j := by
  induction t with
  | zero => rfl
  | succ s ih =>
    have hsN : s < N := Nat.lt_trans (Nat.lt_of_succ_le ht) j.2
    have hjk : j ≠ (⟨s, hsN⟩ : Fin N) := fun h ↦ by
      have : j.1 = s := congrArg Fin.val h
      omega
    ext m
    have h1 : (seqMGSQ A (s + 1)).col j m = seqMGSQ A s m j := by
      simp [Matrix.col_apply, seqMGSQ_succ_of_lt A hsN, hjk]
    rw [h1]
    exact congrFun (ih (Nat.le_of_succ_le ht)) m

/-- At step `k.1 + 1`, column `k` of `seqMGSQ` becomes the normalized `k`-th column of `seqMGSU`. -/
theorem col_seqMGSQ_succ_self {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (k : Fin N) :
    (seqMGSQ A (k.1 + 1)).col k =
      (colL2Norm ((seqMGSU A k.1).col k))⁻¹ • (seqMGSU A k.1).col k := by
  ext m
  have hk : (⟨k.1, k.2⟩ : Fin N) = k := Fin.ext rfl
  simp [Matrix.col_apply, seqMGSQ_succ_of_lt A k.2, hk]

/-- Column `k` of `seqMGSQ A t` stays fixed for all `t ≥ k.1 + 1`. -/
theorem col_seqMGSQ_of_gt {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (k : Fin N) {t : ℕ}
    (ht : k.1 < t) : (seqMGSQ A t).col k = (seqMGSQ A (k.1 + 1)).col k := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    ext m
    by_cases hsN : s < N
    · have hks : k ≠ (⟨s, hsN⟩ : Fin N) := fun h ↦ by
        have : k.1 = s := congrArg Fin.val h
        omega
      have h1 : (seqMGSQ A (s + 1)).col k m = seqMGSQ A s m k := by
        simp [Matrix.col_apply, seqMGSQ_succ_of_lt A hsN, hks]
      rw [h1]
      exact congrFun ih m
    · rw [seqMGSQ_succ_of_ge A (Nat.not_lt.mp hsN), ih]

/-- Row `i` of `seqMGSR A t` is identically zero for `t ≤ i.1`. -/
theorem row_seqMGSR_of_le {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (i : Fin N) {t : ℕ}
    (ht : t ≤ i.1) : seqMGSR A t i = 0 := by
  induction t with
  | zero => rfl
  | succ s ih =>
    have hsN : s < N := Nat.lt_trans (Nat.lt_of_succ_le ht) i.2
    have his : i ≠ (⟨s, hsN⟩ : Fin N) := fun h ↦ by
      have : i.1 = s := congrArg Fin.val h
      omega
    ext j
    rw [seqMGSR_succ_of_ne A hsN his, ih (Nat.le_of_succ_le ht), Pi.zero_apply]

/-- Row `i` of `seqMGSR A t` stays fixed for all `t ≥ i.1 + 1`. -/
theorem row_seqMGSR_of_gt {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (i : Fin N) {t : ℕ}
    (ht : i.1 < t) : seqMGSR A t i = seqMGSR A (i.1 + 1) i := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    ext j
    by_cases hsN : s < N
    · have his : i ≠ (⟨s, hsN⟩ : Fin N) := fun h ↦ by
        have : i.1 = s := congrArg Fin.val h
        omega
      rw [seqMGSR_succ_of_ne A hsN his]
      exact congrFun ih j
    · rw [seqMGSR_succ_of_ge A (Nat.not_lt.mp hsN), ih]

theorem seqMGSR_succ_diag {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (k : Fin N) :
    seqMGSR A (k.1 + 1) k k = colL2Norm ((seqMGSU A k.1).col k) := by
  have hk : (⟨k.1, k.2⟩ : Fin N) = k := Fin.ext rfl
  rw [seqMGSR_succ_of_lt A k.2]
  simp [hk]

theorem seqMGSR_succ_above {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {k j : Fin N} (hkj : k < j) :
    seqMGSR A (k.1 + 1) k j =
      dotProduct ((seqMGSQ A (k.1 + 1)).col k) ((seqMGSU A k.1).col j) := by
  have hk : (⟨k.1, k.2⟩ : Fin N) = k := Fin.ext rfl
  have hjk : j ≠ k := ne_of_gt hkj
  rw [col_seqMGSQ_succ_self, seqMGSR_succ_of_lt A k.2]
  simp [hk, hjk, hkj]

theorem seqMGSR_succ_below {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {k j : Fin N} (hjk : j < k) :
    seqMGSR A (k.1 + 1) k j = 0 := by
  have hk : (⟨k.1, k.2⟩ : Fin N) = k := Fin.ext rfl
  have hne : j ≠ k := ne_of_lt hjk
  have hnlt : ¬ k < j := not_lt_of_gt hjk
  rw [seqMGSR_succ_of_lt A k.2]
  simp [hk, hne, hnlt]

/-- Every iterate `seqMGSR A t` of sequential MGS is upper triangular. -/
theorem isUpperTriangular_seqMGSR {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (t : ℕ) :
    (seqMGSR A t).IsUpperTriangular := by
  intro i j hji
  have hji' : j < i := hji
  by_cases hit : t ≤ i.1
  · exact congrFun (row_seqMGSR_of_le A i hit) j
  · rw [congrFun (row_seqMGSR_of_gt A i (Nat.lt_of_not_ge hit)) j, seqMGSR_succ_below A hji']

/-- Diagonal entries of `seqMGSR A t` are nonnegative at every step `t`. -/
theorem seqMGSR_diag_nonneg {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (t : ℕ) (k : Fin N) :
    0 ≤ seqMGSR A t k k := by
  by_cases hkt : t ≤ k.1
  · rw [congrFun (row_seqMGSR_of_le A k hkt) k]
    exact le_rfl
  · rw [congrFun (row_seqMGSR_of_gt A k (Nat.lt_of_not_ge hkt)) k, seqMGSR_succ_diag]
    exact colL2Norm_nonneg _

/-- Whenever `u_k = (seqMGSU A k.1).col k ≠ 0`, the `k`-th column of `seqMGSQ` at step `k.1 + 1`
has unit Euclidean inner product with itself. -/
theorem dotProduct_col_seqMGSQ_succ_self_eq_one {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {k : Fin N} (hu : (seqMGSU A k.1).col k ≠ 0) :
    dotProduct ((seqMGSQ A (k.1 + 1)).col k) ((seqMGSQ A (k.1 + 1)).col k) = 1 := by
  rw [col_seqMGSQ_succ_self, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← colL2Norm_sq]
  have hpos : colL2Norm ((seqMGSU A k.1).col k) ≠ 0 := mt colL2Norm_eq_zero_iff.mp hu
  field_simp

/-- At the end of step `k.1 + 1`, column `k` of `seqMGSQ` is orthogonal to every trailing column
`j > k` of `seqMGSU A (k.1 + 1)` unconditionally. -/
theorem dotProduct_col_seqMGSQ_seqMGSU_succ_eq_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {k j : Fin N} (hkj : k < j) :
    dotProduct ((seqMGSQ A (k.1 + 1)).col k) ((seqMGSU A (k.1 + 1)).col j) = 0 := by
  let u_k := (seqMGSU A k.1).col k
  let q_k := (colL2Norm u_k)⁻¹ • u_k
  have hqk : (seqMGSQ A (k.1 + 1)).col k = q_k := col_seqMGSQ_succ_self A k
  have huj : (seqMGSU A (k.1 + 1)).col j =
      (seqMGSU A k.1).col j - dotProduct q_k ((seqMGSU A k.1).col j) • q_k := by
    ext m
    have hk : (⟨k.1, k.2⟩ : Fin N) = k := Fin.ext rfl
    simp [Matrix.col_apply, seqMGSU_succ_of_lt A k.2, hk, hkj, q_k, u_k]
  rw [hqk, huj, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  by_cases hu : u_k = 0
  · have hq0 : q_k = 0 := by simp [q_k, hu]
    simp [hq0]
  · have h1 : dotProduct q_k q_k = 1 := by
      rw [← hqk]
      exact dotProduct_col_seqMGSQ_succ_self_eq_one A hu
    rw [h1, mul_one, sub_self]

/-- Inductive orthogonality invariant: for `i.1 < t` and `i < j`, finalized column `i` of `seqMGSQ`
remains orthogonal to column `j` of `seqMGSU A t`. -/
theorem dotProduct_col_seqMGSQ_seqMGSU_eq_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (t : ℕ) {i j : Fin N} (hit : i.1 < t) (hij : i < j) :
    dotProduct ((seqMGSQ A (i.1 + 1)).col i) ((seqMGSU A t).col j) = 0 := by
  induction t generalizing i j with
  | zero => omega
  | succ s ih =>
    by_cases his : i.1 = s
    · rw [← his]
      exact dotProduct_col_seqMGSQ_seqMGSU_succ_eq_zero A hij
    · have hlt : i.1 < s := by omega
      by_cases hsN : s < N
      · let k : Fin N := ⟨s, hsN⟩
        have hik : i < k := hlt
        by_cases hkj : k < j
        · have huj : (seqMGSU A (s + 1)).col j =
              (seqMGSU A s).col j -
                dotProduct ((colL2Norm ((seqMGSU A s).col k))⁻¹ • (seqMGSU A s).col k)
                  ((seqMGSU A s).col j) •
                  ((colL2Norm ((seqMGSU A s).col k))⁻¹ • (seqMGSU A s).col k) := by
            ext m
            simp [Matrix.col_apply, seqMGSU_succ_of_lt A hsN, k, hkj]
          rw [huj, dotProduct_sub, dotProduct_smul, dotProduct_smul, ih hlt hij, ih hlt hik]
          simp
        · have huj : (seqMGSU A (s + 1)).col j = (seqMGSU A s).col j := by
            ext m
            simp [Matrix.col_apply, seqMGSU_succ_of_lt A hsN, k, hkj]
          rw [huj]
          exact ih hlt hij
      · rw [seqMGSU_succ_of_ge A (Nat.not_lt.mp hsN)]
        exact ih hlt hij

/-- Pairwise orthogonality of all columns finalized before `min t N`. -/
theorem dotProduct_col_seqMGSQ_eq_zero_of_lt_min {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {t : ℕ} {i j : Fin N} (hij : i < j) (hjt : j.1 < min t N) :
    dotProduct ((seqMGSQ A t).col i) ((seqMGSQ A t).col j) = 0 := by
  have hj_lt_t : j.1 < t := (lt_min_iff.mp hjt).1
  have hi_lt_t : i.1 < t := lt_trans hij hj_lt_t
  rw [col_seqMGSQ_of_gt A i hi_lt_t, col_seqMGSQ_of_gt A j hj_lt_t,
    col_seqMGSQ_succ_self A j, dotProduct_smul,
    dotProduct_col_seqMGSQ_seqMGSU_eq_zero A j.1 hij hij, smul_zero]

/-- Unconditional pairwise orthogonality of distinct columns of `seqMGSQ A N`. -/
theorem dotProduct_col_seqMGSQ_eq_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {i j : Fin N} (hij : i ≠ j) :
    dotProduct ((seqMGSQ A N).col i) ((seqMGSQ A N).col j) = 0 := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact dotProduct_col_seqMGSQ_eq_zero_of_lt_min A hlt (by simp [j.2])
  · exact absurd rfl hij
  · rw [dotProduct_comm]
    exact dotProduct_col_seqMGSQ_eq_zero_of_lt_min A hgt (by simp [i.2])

/-- Self inner product of column `i` of `seqMGSQ A N` is `1` whenever
`(seqMGSU A i.1).col i ≠ 0`. -/
theorem dotProduct_col_seqMGSQ_self_eq_one {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {i : Fin N} (hu : (seqMGSU A i.1).col i ≠ 0) :
    dotProduct ((seqMGSQ A N).col i) ((seqMGSQ A N).col i) = 1 := by
  rw [col_seqMGSQ_of_gt A i i.2]
  exact dotProduct_col_seqMGSQ_succ_self_eq_one A hu

/-- Any vector `v` orthogonal to every column of `P` remains orthogonal to every column of
`seqMGSU P k` and `seqMGSQ P k` at all steps `k`. -/
theorem dotProduct_vec_seqMGS_eq_zero {M K : ℕ} {v : Fin M → ℝ}
    {P : Matrix (Fin M) (Fin K) ℝ} (hP : ∀ s : Fin K, dotProduct v (P.col s) = 0) (k : ℕ) :
    (∀ s : Fin K, dotProduct v ((seqMGSU P k).col s) = 0) ∧
    (∀ s : Fin K, dotProduct v ((seqMGSQ P k).col s) = 0) := by
  induction k with
  | zero => exact ⟨hP, hP⟩
  | succ r ih =>
    by_cases hr : r < K
    · let p : Fin K := ⟨r, hr⟩
      have hqp :
          dotProduct v ((colL2Norm ((seqMGSU P r).col p))⁻¹ • (seqMGSU P r).col p) = 0 := by
        rw [dotProduct_smul, ih.1 p, smul_zero]
      refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
      · by_cases hps : p < s
        · have hus : (seqMGSU P (r + 1)).col s = (seqMGSU P r).col s -
              dotProduct ((colL2Norm ((seqMGSU P r).col p))⁻¹ • (seqMGSU P r).col p)
                ((seqMGSU P r).col s) •
                ((colL2Norm ((seqMGSU P r).col p))⁻¹ • (seqMGSU P r).col p) := by
            ext m
            simp [Matrix.col_apply, seqMGSU_succ_of_lt P hr, p, hps]
          rw [hus, dotProduct_sub, dotProduct_smul, ih.1 s, hqp]
          simp
        · have hus : (seqMGSU P (r + 1)).col s = (seqMGSU P r).col s := by
            ext m
            simp [Matrix.col_apply, seqMGSU_succ_of_lt P hr, p, hps]
          rw [hus]
          exact ih.1 s
      · by_cases hsp : s = p
        · subst hsp
          have hqs : (seqMGSQ P (r + 1)).col p =
              (colL2Norm ((seqMGSU P r).col p))⁻¹ • (seqMGSU P r).col p := by
            ext m
            simp [Matrix.col_apply, seqMGSQ_succ_of_lt P hr, p]
          rw [hqs]
          exact hqp
        · have hqs : (seqMGSQ P (r + 1)).col s = (seqMGSQ P r).col s := by
            ext m
            simp [Matrix.col_apply, seqMGSQ_succ_of_lt P hr, p, hsp]
          rw [hqs]
          exact ih.2 s
    · rw [seqMGSU_succ_of_ge P (Nat.not_lt.mp hr), seqMGSQ_succ_of_ge P (Nat.not_lt.mp hr)]
      exact ih

/-- Column decomposition invariant of sequential MGS for steps `t ≤ j.1`. -/
theorem col_eq_col_seqMGSU_add_sum {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (j : Fin N)
    {t : ℕ} (ht : t ≤ j.1) :
    A.col j = (seqMGSU A t).col j +
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < t),
        seqMGSR A N i j • (seqMGSQ A N).col i := by
  induction t with
  | zero => simp
  | succ s ih =>
    have hsj : s < j.1 := Nat.lt_of_succ_le ht
    have hsN : s < N := lt_trans hsj j.2
    let k : Fin N := ⟨s, hsN⟩
    have hkj : k < j := hsj
    rw [ih (Nat.le_of_succ_le ht)]
    have hfilt : Finset.univ.filter (fun i : Fin N ↦ i.1 < s + 1) =
        insert k (Finset.univ.filter (fun i : Fin N ↦ i.1 < s)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k, Fin.ext_iff]
      omega
    have hk_not_mem : k ∉ Finset.univ.filter (fun i : Fin N ↦ i.1 < s) := by simp [k]
    rw [hfilt, Finset.sum_insert hk_not_mem]
    have hR : seqMGSR A N k j =
        dotProduct ((seqMGSQ A (k.1 + 1)).col k) ((seqMGSU A s).col j) := by
      have hgt : k.1 < N := hsN
      have hrw := congrFun (row_seqMGSR_of_gt A k hgt) j
      rw [hrw, seqMGSR_succ_above A hkj]
    have hQ : (seqMGSQ A N).col k = (seqMGSQ A (k.1 + 1)).col k := col_seqMGSQ_of_gt A k hsN
    have hU : (seqMGSU A (s + 1)).col j =
        (seqMGSU A s).col j - seqMGSR A N k j • (seqMGSQ A N).col k := by
      rw [hR, hQ, col_seqMGSQ_succ_self A k]
      ext m
      simp [Matrix.col_apply, seqMGSU_succ_of_lt A hsN, k, hkj]
    rw [hU]
    abel

/-- Unconditional exact QR factorization `A = seqMGSQ A N * seqMGSR A N` of sequential Modified
Gram-Schmidt for every real `M × N` matrix `A`. -/
theorem seqMGS_mul_eq {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    A = seqMGSQ A N * seqMGSR A N := by
  ext m j
  have hdecomp := congrFun (col_eq_col_seqMGSU_add_sum A j (le_refl j.1)) m
  have hdiag : (seqMGSU A j.1).col j m = seqMGSR A N j j * (seqMGSQ A N).col j m := by
    have hR : seqMGSR A N j j = colL2Norm ((seqMGSU A j.1).col j) := by
      rw [congrFun (row_seqMGSR_of_gt A j j.2) j, seqMGSR_succ_diag]
    rw [hR, col_seqMGSQ_of_gt A j j.2, col_seqMGSQ_succ_self A j]
    simpa using (congrFun (colL2Norm_smul_inv_smul ((seqMGSU A j.1).col j)) m).symm
  rw [Matrix.mul_apply]
  have hsplit : (∑ i : Fin N, seqMGSQ A N m i * seqMGSR A N i j) =
      seqMGSR A N j j * (seqMGSQ A N).col j m +
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < j.1),
          seqMGSR A N i j * (seqMGSQ A N).col i m := by
    have hzero : ∀ i : Fin N, ¬ (i = j ∨ i.1 < j.1) →
        seqMGSQ A N m i * seqMGSR A N i j = 0 := by
      intro i hi
      push Not at hi
      have hji : j < i := lt_of_le_of_ne hi.2 hi.1.symm
      rw [isUpperTriangular_seqMGSR A N hji, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.filter (fun i : Fin N ↦ i = j ∨ i.1 < j.1)))
      (fun i _ hi ↦ hzero i (by simpa using hi))]
    have hfilt : Finset.univ.filter (fun i : Fin N ↦ i = j ∨ i.1 < j.1) =
        insert j (Finset.univ.filter (fun i : Fin N ↦ i.1 < j.1)) := by
      ext i; simp
    have hj_not_mem : j ∉ Finset.univ.filter (fun i : Fin N ↦ i.1 < j.1) := by simp
    rw [hfilt, Finset.sum_insert hj_not_mem]
    congr 1
    · simp [mul_comm, Matrix.col_apply]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_comm, Matrix.col_apply]
  rw [hsplit, ← hdiag]
  simpa [Matrix.col_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply] using hdecomp

/-- When the columns of `A` are linearly independent, `(seqMGSR A N).det` is a unit. -/
theorem isUnit_det_seqMGSR_of_linearIndependent {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    (hA : LinearIndependent ℝ A.col) : IsUnit (seqMGSR A N).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have hsub : (seqMGSR A N).mulVec (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hAu : A.mulVec (u - v) = 0 := by
    conv_lhs => rw [seqMGS_mul_eq A]
    rw [← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero]
  have hlin : ∑ j : Fin N, (u - v) j • A.col j = 0 := by
    ext m
    simpa [Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm, Matrix.col_apply] using
      congrFun hAu m
  ext j
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hA (u - v) hlin j)

/-- When the columns of `A` are linearly independent, every diagonal entry of `seqMGSR A N` is
strictly positive. -/
theorem seqMGSR_diag_pos_of_linearIndependent {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    (hA : LinearIndependent ℝ A.col) (k : Fin N) : 0 < seqMGSR A N k k := by
  have hdet : (seqMGSR A N).det ≠ 0 := (isUnit_det_seqMGSR_of_linearIndependent hA).ne_zero
  rw [(isUpperTriangular_seqMGSR A N).det_eq_prod_diag Function.injective_id] at hdet
  have hne : seqMGSR A N k k ≠ 0 := fun hk0 ↦
    hdet (Finset.prod_eq_zero (Finset.mem_univ k) hk0)
  exact lt_of_le_of_ne (seqMGSR_diag_nonneg A N k) (Ne.symm hne)

/-- When the columns of `A` are linearly independent, `seqMGSQ A N` has orthonormal columns
(`(seqMGSQ A N).IsUnitaryCols`). -/
theorem isUnitaryCols_seqMGSQ_of_linearIndependent {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    (hA : LinearIndependent ℝ A.col) : (seqMGSQ A N).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff]
  ext i j
  have hdot : ((seqMGSQ A N)ᴴ * seqMGSQ A N) i j =
      dotProduct ((seqMGSQ A N).col i) ((seqMGSQ A N).col j) := by
    simp [Matrix.mul_apply, dotProduct, Matrix.col_apply]
  rw [hdot, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hpos := seqMGSR_diag_pos_of_linearIndependent hA i
    rw [congrFun (row_seqMGSR_of_gt A i i.2) i, seqMGSR_succ_diag] at hpos
    exact dotProduct_col_seqMGSQ_self_eq_one A (colL2Norm_pos_iff.mp hpos)
  · simp [hij, dotProduct_col_seqMGSQ_eq_zero A hij]

/-- Prefix-naturality of `seqMGSU` and `seqMGSQ` on the leading `n` columns for `t ≤ n`. -/
theorem leftCols_seqMGS_of_le {M n d : ℕ} (B : Matrix (Fin M) (Fin (n + d)) ℝ) {t : ℕ}
    (ht : t ≤ n) :
    leftCols (seqMGSU B t) = seqMGSU (leftCols B) t ∧
    leftCols (seqMGSQ B t) = seqMGSQ (leftCols B) t := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ s ih =>
    have hs_n : s < n := Nat.lt_of_succ_le ht
    have hs_nd : s < n + d := by omega
    obtain ⟨ihU, ihQ⟩ := ih (Nat.le_of_succ_le ht)
    have ihU_entry : ∀ m j, seqMGSU B s m (Fin.castAdd d j) = seqMGSU (leftCols B) s m j :=
      fun m j ↦ by simpa only [leftCols_apply] using congrFun (congrFun ihU m) j
    have ihQ_entry : ∀ m j, seqMGSQ B s m (Fin.castAdd d j) = seqMGSQ (leftCols B) s m j :=
      fun m j ↦ by simpa only [leftCols_apply] using congrFun (congrFun ihQ m) j
    have hcol : ∀ j : Fin n,
        (seqMGSU B s).col (Fin.castAdd d j) = (seqMGSU (leftCols B) s).col j := fun j ↦ by
      ext m; exact ihU_entry m j
    have hk_cast : (⟨s, hs_nd⟩ : Fin (n + d)) = Fin.castAdd d ⟨s, hs_n⟩ := rfl
    refine ⟨?_, ?_⟩
    · ext m j
      have hlt_iff : (⟨s, hs_nd⟩ : Fin (n + d)) < Fin.castAdd d j ↔ (⟨s, hs_n⟩ : Fin n) < j :=
        Iff.rfl
      rw [leftCols_apply, seqMGSU_succ_of_lt B hs_nd, seqMGSU_succ_of_lt (leftCols B) hs_n]
      simp only [Matrix.of_apply, hlt_iff]
      split_ifs with hkj
      · rw [hk_cast, hcol ⟨s, hs_n⟩, hcol j, ihU_entry m j]
      · exact ihU_entry m j
    · ext m j
      have heq_iff : Fin.castAdd d j = (⟨s, hs_nd⟩ : Fin (n + d)) ↔ j = ⟨s, hs_n⟩ := by
        simp [Fin.ext_iff]
      rw [leftCols_apply, seqMGSQ_succ_of_lt B hs_nd, seqMGSQ_succ_of_lt (leftCols B) hs_n]
      simp only [Matrix.of_apply, heq_iff]
      split_ifs with hjk
      · rw [hk_cast, hcol ⟨s, hs_n⟩]
      · exact ihQ_entry m j

/-- Prefix-naturality of the top-left `n × n` block of `seqMGSR` for `t ≤ n`. -/
theorem topRows_leftCols_seqMGSR_of_le {M n d : ℕ} (B : Matrix (Fin M) (Fin (n + d)) ℝ) {t : ℕ}
    (ht : t ≤ n) :
    (seqMGSR B t).submatrix (Fin.castAdd d) (Fin.castAdd d) = seqMGSR (leftCols B) t := by
  induction t with
  | zero => rfl
  | succ s ih =>
    have hs_n : s < n := Nat.lt_of_succ_le ht
    have hs_nd : s < n + d := by omega
    have ihU := (leftCols_seqMGS_of_le B (Nat.le_of_succ_le ht)).1
    have hcol : ∀ j : Fin n,
        (seqMGSU B s).col (Fin.castAdd d j) = (seqMGSU (leftCols B) s).col j := fun j ↦ by
      ext m; simpa only [Matrix.col_apply, leftCols_apply] using congrFun (congrFun ihU m) j
    have hk_cast : (⟨s, hs_nd⟩ : Fin (n + d)) = Fin.castAdd d ⟨s, hs_n⟩ := rfl
    ext i j
    have hi_iff : Fin.castAdd d i = (⟨s, hs_nd⟩ : Fin (n + d)) ↔ i = ⟨s, hs_n⟩ := by
      simp [Fin.ext_iff]
    have hj_iff : Fin.castAdd d j = (⟨s, hs_nd⟩ : Fin (n + d)) ↔ j = ⟨s, hs_n⟩ := by
      simp [Fin.ext_iff]
    have hlt_iff : (⟨s, hs_nd⟩ : Fin (n + d)) < Fin.castAdd d j ↔ (⟨s, hs_n⟩ : Fin n) < j :=
      Iff.rfl
    rw [Matrix.submatrix_apply, seqMGSR_succ_of_lt B hs_nd, seqMGSR_succ_of_lt (leftCols B) hs_n]
    simp only [Matrix.of_apply, hi_iff, hj_iff, hlt_iff]
    split_ifs with hik hjk hkj
    · rw [hk_cast, hcol ⟨s, hs_n⟩]
    · rw [hk_cast, hcol ⟨s, hs_n⟩, hcol j]
    · rfl
    · exact congrFun (congrFun (ih (Nat.le_of_succ_le ht)) i) j

end SequentialMGS

/-! ### Row-Projection Identity and Pre/Post-Update Analysis -/

section RowProjection

/-- Unconditional pre-update row-projection identity for sequential MGS: row `k` of
`seqMGSR A (k.1 + 1)` equals both `q_kᵀ U^{(k)}` (using the pre-update residual `seqMGSU A k.1`)
and `q_kᵀ A`, where `q_k = (seqMGSQ A (k.1 + 1)).col k`. -/
theorem obs_seqMGS_preserve {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (k : Fin N) :
    seqMGSR A (k.1 + 1) k = Matrix.vecMul ((seqMGSQ A (k.1 + 1)).col k) (seqMGSU A k.1) ∧
    seqMGSR A (k.1 + 1) k = Matrix.vecMul ((seqMGSQ A (k.1 + 1)).col k) A := by
  let u_k := (seqMGSU A k.1).col k
  let q_k := (seqMGSQ A (k.1 + 1)).col k
  have h1 : seqMGSR A (k.1 + 1) k = Matrix.vecMul q_k (seqMGSU A k.1) := by
    ext j
    have hvm : Matrix.vecMul q_k (seqMGSU A k.1) j = dotProduct q_k ((seqMGSU A k.1).col j) := rfl
    rw [hvm]
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · rw [seqMGSR_succ_below A hjk, col_seqMGSU_of_le A j (le_of_lt hjk)]
      have huj : (seqMGSU A j.1).col j =
          colL2Norm ((seqMGSU A j.1).col j) • (seqMGSQ A (j.1 + 1)).col j := by
        rw [col_seqMGSQ_succ_self A j, colL2Norm_smul_inv_smul]
      have hqj : (seqMGSQ A (j.1 + 1)).col j = (seqMGSQ A N).col j :=
        (col_seqMGSQ_of_gt A j j.2).symm
      have hqk : q_k = (seqMGSQ A N).col k := (col_seqMGSQ_of_gt A k k.2).symm
      rw [huj, dotProduct_smul, hqj, hqk, dotProduct_col_seqMGSQ_eq_zero A (ne_of_gt hjk),
        smul_zero]
    · rw [seqMGSR_succ_diag]
      by_cases hu : u_k = 0
      · have hq0 : q_k = 0 := by simp [q_k, col_seqMGSQ_succ_self, u_k, hu]
        simp [u_k, hu, hq0]
      · have hne : colL2Norm u_k ≠ 0 := mt colL2Norm_eq_zero_iff.mp hu
        change colL2Norm u_k = dotProduct q_k u_k
        rw [show q_k = (colL2Norm u_k)⁻¹ • u_k from col_seqMGSQ_succ_self A j,
          smul_dotProduct, smul_eq_mul, ← colL2Norm_sq]
        field_simp
    · exact seqMGSR_succ_above A hkj
  refine ⟨h1, ?_⟩
  by_cases hu : u_k = 0
  · have hq0 : q_k = 0 := by simp [q_k, col_seqMGSQ_succ_self, u_k, hu]
    rw [h1]
    simp [q_k, hq0]
  · ext j
    have hqkN : q_k = (seqMGSQ A N).col k := (col_seqMGSQ_of_gt A k k.2).symm
    have hmul : Matrix.vecMul q_k A j =
        Matrix.vecMul ((seqMGSQ A N).col k) (seqMGSQ A N * seqMGSR A N) j := by
      rw [← hqkN, ← seqMGS_mul_eq A]
    rw [hmul, ← Matrix.vecMul_vecMul]
    have hunit : Matrix.vecMul ((seqMGSQ A N).col k) (seqMGSQ A N) = Pi.single k 1 := by
      ext i
      change dotProduct ((seqMGSQ A N).col k) ((seqMGSQ A N).col i) =
        (Pi.single k (1 : ℝ) : Fin N → ℝ) i
      by_cases hki : k = i
      · subst hki
        simp [dotProduct_col_seqMGSQ_self_eq_one A hu]
      · rw [dotProduct_col_seqMGSQ_eq_zero A hki, Pi.single_eq_of_ne (Ne.symm hki)]
    rw [hunit, Matrix.single_vecMul, one_smul, Matrix.row_apply]
    exact (congrFun (row_seqMGSR_of_gt A k k.2) j).symm

private lemma isTotallyNonsingular_fin_one_row {d : ℕ} (M : Matrix (Fin 1) (Fin d) ℝ)
    (h : ∀ j : Fin d, M 0 j ≠ 0) : IsTotallyNonsingular M := by
  rw [isTotallyNonsingular_def]
  intro k r c
  have hk : k ≤ 1 := by
    simpa using Fintype.card_le_of_embedding r
  interval_cases k
  · simp
  · rw [Matrix.det_fin_one, Matrix.submatrix_apply, Fin.eq_zero (r 0)]
    exact (h (c 0)).isUnit

/-- Concrete non-degenerate `2 × 2` counterexample demonstrating that replacing the pre-update
matrix `seqMGSU A_tilde 0` by the post-update matrix `seqMGSU A_tilde 1` at the end of iteration `1`
invalidates `q_0ᵀ U^{(1)} = r_0^{(1)}` on a full-rank matrix encoded with MDS vertical and
horizontal checksums. -/
theorem obs_seqMGS_post_update_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j ∨ (i = 0 ∧ j = 1) then 1 else 0
    let Gv : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then -1 / 8 else 1 / 2
    let Gh : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let A_tilde := encodedMatrix A Gv Gh
    IsUnit A.det ∧
    IsTotallyNonsingular Gv ∧
    IsTotallyNonsingular Gh ∧
    Gv 0 0 = -(1 / 2 : ℝ) * Gv 0 1 ^ 2 ∧
    Matrix.vecMul ((seqMGSQ A_tilde 1).col 0) (seqMGSU A_tilde 1) ≠ seqMGSR A_tilde 1 0 := by
  intro A Gv Gh A_tilde
  have hAdet : IsUnit A.det := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  have hGv : IsTotallyNonsingular Gv := by
    refine isTotallyNonsingular_fin_one_row Gv fun j ↦ ?_
    fin_cases j <;> norm_num [Gv]
  have hGh : IsTotallyNonsingular Gh := by
    rw [← isTotallyNonsingular_transpose_iff]
    refine isTotallyNonsingular_fin_one_row Ghᵀ fun j ↦ ?_
    fin_cases j <;> norm_num [Gh]
  have hGv_cond : Gv 0 0 = -(1 / 2 : ℝ) * Gv 0 1 ^ 2 := by norm_num [Gv]
  refine ⟨hAdet, hGv, hGh, hGv_cond, ?_⟩
  intro heq
  have h1 := congrFun heq (1 : Fin (2 + 1))
  have hlhs : Matrix.vecMul ((seqMGSQ A_tilde 1).col 0) (seqMGSU A_tilde 1) (1 : Fin (2 + 1)) =
      0 := by
    change dotProduct ((seqMGSQ A_tilde 1).col (0 : Fin (2 + 1)))
      ((seqMGSU A_tilde 1).col (1 : Fin (2 + 1))) = 0
    exact dotProduct_col_seqMGSQ_seqMGSU_succ_eq_zero A_tilde
      (by decide : (0 : Fin (2 + 1)) < 1)
  have hu0_ne : (seqMGSU A_tilde 0).col (0 : Fin (2 + 1)) ≠ 0 := by
    intro h0
    have h00 : A_tilde (Fin.castAdd 1 (0 : Fin 2)) (Fin.castAdd 1 (0 : Fin 2)) = 0 :=
      congrFun h0 (0 : Fin (2 + 1))
    have hA00 : A_tilde (Fin.castAdd 1 (0 : Fin 2)) (Fin.castAdd 1 (0 : Fin 2)) = 1 := by
      simpa [A] using congrFun (congrFun (topRows_leftCols_encodedMatrix A Gv Gh) 0) 0
    exact one_ne_zero (hA00.symm.trans h00)
  have hpos : 0 < (colL2Norm ((seqMGSU A_tilde 0).col (0 : Fin (2 + 1))))⁻¹ :=
    inv_pos.mpr (colL2Norm_pos_iff.mpr hu0_ne)
  have hdot : dotProduct ((seqMGSU A_tilde 0).col (0 : Fin (2 + 1)))
      ((seqMGSU A_tilde 0).col (1 : Fin (2 + 1))) = 61 / 64 := by
    have ha00 : A_tilde 0 0 = 1 := by
      simpa [A] using congrFun (congrFun (topRows_leftCols_encodedMatrix A Gv Gh) 0) 0
    have ha10 : A_tilde 1 0 = 0 := by
      simpa [A] using congrFun (congrFun (topRows_leftCols_encodedMatrix A Gv Gh) 1) 0
    have ha20 : A_tilde 2 0 = -1 / 8 := by
      have h := congrFun (congrFun (botRows_leftCols_encodedMatrix A Gv Gh) 0) 0
      simp only [botRows_apply, leftCols_apply, Matrix.mul_apply, Fin.sum_univ_two, Gv, A] at h
      exact h.trans (by norm_num)
    have ha01 : A_tilde 0 1 = 1 := by
      simpa [A] using congrFun (congrFun (topRows_leftCols_encodedMatrix A Gv Gh) 0) 1
    have ha11 : A_tilde 1 1 = 1 := by
      simpa [A] using congrFun (congrFun (topRows_leftCols_encodedMatrix A Gv Gh) 1) 1
    have ha21 : A_tilde 2 1 = 3 / 8 := by
      have h := congrFun (congrFun (botRows_leftCols_encodedMatrix A Gv Gh) 0) 1
      simp only [botRows_apply, leftCols_apply, Matrix.mul_apply, Fin.sum_univ_two, Gv, A] at h
      exact h.trans (by norm_num)
    rw [seqMGSU_zero, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_two]
    change A_tilde 0 0 * A_tilde 0 1 + (A_tilde 1 0 * A_tilde 1 1 + A_tilde 2 0 * A_tilde 2 1) =
      61 / 64
    rw [ha00, ha10, ha20, ha01, ha11, ha21]
    norm_num
  have hrhs : 0 < seqMGSR A_tilde 1 (0 : Fin (2 + 1)) (1 : Fin (2 + 1)) := by
    have h01 := seqMGSR_succ_above A_tilde (by decide : (0 : Fin (2 + 1)) < 1)
    rw [col_seqMGSQ_succ_self, smul_dotProduct, smul_eq_mul] at h01
    simp only [Fin.val_zero] at h01
    rw [hdot] at h01
    simpa [h01] using mul_pos hpos (by norm_num : (0 : ℝ) < 61 / 64)
  linarith

/-- Concrete `4 × 4` Kronecker-encoded counterexample with `(n, p_r, p_c, b, f) = (4, 2, 2, 2, 1)`
(satisfying `p_r * p_c ≤ n` and `2 * f ≤ min p_r p_c`) demonstrating that replacing the pre-update
matrix `seqMGSU A_tilde 0` by the post-update matrix `seqMGSU A_tilde 1` invalidates
`q_0ᵀ U^{(1)} = r_0^{(1)}` under Kronecker MDS vertical and horizontal block checksums. -/
theorem obs_seqMGS_post_update_kronecker_counterexample :
    let A : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j ↦ if i = j ∨ (i = 0 ∧ j = 1) then 1 else 0
    let GvTilde : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.of fun _ j ↦ if j = 0 then -1 / 8 else 1 / 2
    let GhTilde : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let Gv : Matrix (Fin 2) (Fin 4) ℝ :=
      (kroneckerVertGen GvTilde 2).reindex finProdFinEquiv finProdFinEquiv
    let Gh : Matrix (Fin 4) (Fin 2) ℝ :=
      (kroneckerHorizGen GhTilde 2).reindex finProdFinEquiv finProdFinEquiv
    let A_tilde := encodedMatrix A Gv Gh
    IsUnit A.det ∧
    IsTotallyNonsingular GvTilde ∧
    IsTotallyNonsingular GhTilde ∧
    GvTilde 0 0 = -(1 / 2 : ℝ) * GvTilde 0 1 ^ 2 ∧
    Matrix.vecMul ((seqMGSQ A_tilde 1).col 0) (seqMGSU A_tilde 1) ≠ seqMGSR A_tilde 1 0 := by
  intro A GvTilde GhTilde Gv Gh A_tilde
  have hAtri : A.IsUpperTriangular := by
    intro i j hji
    have hij : i ≠ j := ne_of_gt hji
    have hi0 : ¬ (i = 0 ∧ j = 1) := by rintro ⟨rfl, _⟩; exact Nat.not_lt_zero _ hji
    simp [A, hij, hi0]
  have hAdet : IsUnit A.det := by
    rw [hAtri.det_eq_prod_diag Function.injective_id]
    have hdiag : ∀ i : Fin 4, A i i = 1 := fun i ↦ by simp [A]
    simp [hdiag]
  have hGv : IsTotallyNonsingular GvTilde := by
    refine isTotallyNonsingular_fin_one_row GvTilde fun j ↦ ?_
    fin_cases j <;> norm_num [GvTilde]
  have hGh : IsTotallyNonsingular GhTilde := by
    rw [← isTotallyNonsingular_transpose_iff]
    refine isTotallyNonsingular_fin_one_row GhTildeᵀ fun j ↦ ?_
    fin_cases j <;> norm_num [GhTilde]
  have hGv_cond : GvTilde 0 0 = -(1 / 2 : ℝ) * GvTilde 0 1 ^ 2 := by norm_num [GvTilde]
  refine ⟨hAdet, hGv, hGh, hGv_cond, ?_⟩
  intro heq
  have h1 := congrFun heq (1 : Fin (4 + 2))
  have hlhs : Matrix.vecMul ((seqMGSQ A_tilde 1).col 0) (seqMGSU A_tilde 1) (1 : Fin (4 + 2)) =
      0 := by
    change dotProduct ((seqMGSQ A_tilde 1).col (0 : Fin (4 + 2)))
      ((seqMGSU A_tilde 1).col (1 : Fin (4 + 2))) = 0
    exact dotProduct_col_seqMGSQ_seqMGSU_succ_eq_zero A_tilde
      (by decide : (0 : Fin (4 + 2)) < 1)
  have hu0_ne : (seqMGSU A_tilde 0).col (0 : Fin (4 + 2)) ≠ 0 := by
    intro h0
    have h00 : A_tilde (Fin.castAdd 2 (0 : Fin 4)) (Fin.castAdd 2 (0 : Fin 4)) = 0 :=
      congrFun h0 (0 : Fin (4 + 2))
    have hA00 : A_tilde (Fin.castAdd 2 (0 : Fin 4)) (Fin.castAdd 2 (0 : Fin 4)) = 1 := by
      simpa [A] using congrFun (congrFun (topRows_leftCols_encodedMatrix A Gv Gh) 0) 0
    exact one_ne_zero (hA00.symm.trans h00)
  have hpos : 0 < (colL2Norm ((seqMGSU A_tilde 0).col (0 : Fin (4 + 2))))⁻¹ :=
    inv_pos.mpr (colL2Norm_pos_iff.mpr hu0_ne)
  have hdot : 0 < dotProduct ((seqMGSU A_tilde 0).col (0 : Fin (4 + 2)))
      ((seqMGSU A_tilde 0).col (1 : Fin (4 + 2))) := by
    have htop0 : ∀ i : Fin 4, A_tilde (Fin.castAdd 2 i) 0 = if i = 0 then 1 else 0 := fun i ↦ by
      have h := congrFun (congrFun (topRows_leftCols_encodedMatrix A Gv Gh) i) 0
      fin_cases i <;> simpa [A] using h
    have htop1 : ∀ i : Fin 4, A_tilde (Fin.castAdd 2 i) 1 =
        if i = 0 ∨ i = 1 then 1 else 0 := fun i ↦ by
      have h := congrFun (congrFun (topRows_leftCols_encodedMatrix A Gv Gh) i) 1
      fin_cases i <;> simpa [A] using h
    have hGv_col0 : ∀ i : Fin 2, |Gv i 0| ≤ 1 / 8 := fun i ↦ by
      have hsymm0 : (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm 0 = (0, 0) := by decide
      rw [show Gv i 0 =
          kroneckerVertGen GvTilde 2 ((finProdFinEquiv : Fin 1 × Fin 2 ≃ Fin 2).symm i)
            ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm 0) from rfl, hsymm0]
      obtain ⟨i1, i2⟩ := (finProdFinEquiv : Fin 1 × Fin 2 ≃ Fin 2).symm i
      rw [kroneckerVertGen_apply]
      fin_cases i1
      split_ifs <;> norm_num [GvTilde]
    have hGv_le : ∀ (i : Fin 2) (j : Fin 4), |Gv i j| ≤ 1 / 2 := fun i j ↦ by
      rw [show Gv i j =
          kroneckerVertGen GvTilde 2 ((finProdFinEquiv : Fin 1 × Fin 2 ≃ Fin 2).symm i)
            ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm j) from rfl]
      obtain ⟨i1, i2⟩ := (finProdFinEquiv : Fin 1 × Fin 2 ≃ Fin 2).symm i
      obtain ⟨j1, j2⟩ := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm j
      rw [kroneckerVertGen_apply]
      fin_cases i1
      split_ifs
      · fin_cases j1 <;> norm_num [GvTilde]
      · norm_num
    have hbot0 : ∀ i : Fin 2, |A_tilde (Fin.natAdd 4 i) 0| ≤ 1 / 8 := fun i ↦ by
      have h := congrFun (congrFun (botRows_leftCols_encodedMatrix A Gv Gh) i) 0
      simp only [botRows_apply, leftCols_apply, Matrix.mul_apply, Fin.sum_univ_four, A] at h
      have h' : A_tilde (Fin.natAdd 4 i) 0 = Gv i 0 := by simpa using h
      rw [h']
      exact hGv_col0 i
    have hbot1 : ∀ i : Fin 2, |A_tilde (Fin.natAdd 4 i) 1| ≤ 1 := fun i ↦ by
      have h := congrFun (congrFun (botRows_leftCols_encodedMatrix A Gv Gh) i) 1
      simp only [botRows_apply, leftCols_apply, Matrix.mul_apply, Fin.sum_univ_four, A] at h
      have h' : A_tilde (Fin.natAdd 4 i) 1 = Gv i 0 + Gv i 1 := by simpa using h
      rw [h']
      have h0 := hGv_le i 0
      have h1' := hGv_le i 1
      linarith [abs_add_le (Gv i 0) (Gv i 1)]
    have hmul_ge : ∀ i : Fin 2,
        -(1 / 8 : ℝ) ≤ A_tilde (Fin.natAdd 4 i) 0 * A_tilde (Fin.natAdd 4 i) 1 := fun i ↦ by
      have habs : |A_tilde (Fin.natAdd 4 i) 0 * A_tilde (Fin.natAdd 4 i) 1| ≤ (1 / 8) * 1 := by
        rw [abs_mul]
        exact mul_le_mul (hbot0 i) (hbot1 i) (abs_nonneg _) (by norm_num)
      linarith [(abs_le.mp habs).1]
    rw [seqMGSU_zero, dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.col_apply]
    have hsys : (∑ i : Fin 4,
        A_tilde (Fin.castAdd 2 i) 0 * A_tilde (Fin.castAdd 2 i) 1) = 1 := by
      rw [Fin.sum_univ_four]
      rw [htop0 0, htop0 1, htop0 2, htop0 3, htop1 0, htop1 1, htop1 2, htop1 3]
      norm_num
    have hchk : -(1 / 4 : ℝ) ≤ ∑ i : Fin 2,
        A_tilde (Fin.natAdd 4 i) 0 * A_tilde (Fin.natAdd 4 i) 1 := by
      rw [Fin.sum_univ_two]
      linarith [hmul_ge 0, hmul_ge 1]
    linarith
  have hrhs : 0 < seqMGSR A_tilde 1 (0 : Fin (4 + 2)) (1 : Fin (4 + 2)) := by
    have h01 := seqMGSR_succ_above A_tilde (by decide : (0 : Fin (4 + 2)) < 1)
    rw [col_seqMGSQ_succ_self, smul_dotProduct, smul_eq_mul] at h01
    simp only [Fin.val_zero] at h01
    simpa [h01] using mul_pos hpos hdot
  linarith

end RowProjection

end Papers.arxiv_2311_11943
