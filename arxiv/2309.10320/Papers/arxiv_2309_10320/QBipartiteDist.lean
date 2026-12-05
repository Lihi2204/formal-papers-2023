module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakesh Jana, "Inverse Formulae for
   $q$-analogues of Bipartite Distance Matrix", arXiv:2309.10320,
   https://arxiv.org/abs/2309.10320. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10320.Defs
public import Papers.arxiv_2309_10320.TreePeeling
public import Papers.arxiv_2309_10320.BranchDecomposition
public import Papers.arxiv_2309_10320.QBipartiteProps
public import Papers.arxiv_2309_10320.ExpBipartiteDist

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# $q$-Bipartite Distance Matrix: Block Recursions and Lemma `lem: 111`

This module formalizes the base cases, $P_2$-attachment block decompositions, column identities,
and the fundamental Laplacian–distance product identity (Lemma `lem: 111`) of Section 5 in Jana
(arXiv:2309.10320):

1. Base case `p = 1` (`qBipartiteDistMatrix_of_one`) and $P_2$-attachment block decompositions
   (`qBipartiteDistMatrix_attachP2_l`, `qBipartiteDistMatrix_attachP2_r`).
2. Column attachment identity (`qBipartiteDistMatrix_attachCol_l`, equation `eq: eq2`), the
   attached-column $q$-Laplacian identity (`qBipartiteLaplacian_mulVec_qDistCol_l`), and Lemma
   `lem: 111` (`neg_qBipartiteLaplacian_mul_qBipartiteDistMatrix_add` together with its commuted
   dual `neg_qBipartiteDistMatrix_mul_qBipartiteLaplacian_add`).
-/

public section

namespace Papers.arxiv_2309_10320

open SimpleGraph Matrix
open scoped Polynomial

/-! ### 1. Base Case and `attachP2` Block Decomposition -/

section BaseAndBlocks

/-- For `p = 1`, the single entry of `qBipartiteDistMatrix` equals `1`. -/
theorem qBipartiteDistMatrix_of_one {V R : Type*} [Semiring R] {T : SimpleGraph V}
    (B : StandardBipartition T 1) (q : R) :
    qBipartiteDistMatrix T B.l B.r q 0 0 = 1 := by
  rw [qBipartiteDistMatrix_apply, dist_eq_one_iff_adj.mpr (B.adj_diag 0), qBracket_one]

/-- Block decomposition of `qBipartiteDistMatrix` upon attaching a $P_2$ at `B.l k`. -/
theorem qBipartiteDistMatrix_attachP2_l {V R : Type*} [Semiring R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (k : Fin p) :
    (qBipartiteDistMatrix (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)).l
        (attachP2Bipartition B (B.l k)).r q).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (qBipartiteDistMatrix T B.l B.r q)
        (Matrix.replicateCol (Fin 1) fun i ↦ qBracket q (T.dist (B.l i) (B.l k) + 1))
        (Matrix.replicateRow (Fin 1) fun j ↦
          (1 + q) + q ^ 2 * qBipartiteDistMatrix T B.l B.r q k j)
        (Matrix.of fun _ _ ↦ 1) := by
  refine Matrix.ext fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j
  · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, qBipartiteDistMatrix_apply,
      Matrix.fromBlocks_apply₁₁]
    rw [show (Fin.castAdd 1 i : Fin (p + 1)) = i.castSucc from rfl,
      show (Fin.castAdd 1 j : Fin (p + 1)) = j.castSucc from rfl,
      attachP2Bipartition_l_castSucc, attachP2Bipartition_r_castSucc, attachP2_dist_inl_inl hT]
  · obtain rfl : j = 0 := Fin.eq_zero j
    simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      qBipartiteDistMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.replicateCol_apply]
    rw [show (Fin.castAdd 1 i : Fin (p + 1)) = i.castSucc from rfl,
      show (Fin.natAdd p 0 : Fin (p + 1)) = Fin.last p by ext; simp,
      attachP2Bipartition_l_castSucc,
      attachP2Bipartition_r_last_of_mem_l B (B.l_mem_range_l k),
      attachP2_dist_inl_inr_zero hT]
  · obtain rfl : i = 0 := Fin.eq_zero i
    simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
      qBipartiteDistMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.replicateRow_apply]
    rw [show (Fin.natAdd p 0 : Fin (p + 1)) = Fin.last p by ext; simp,
      show (Fin.castAdd 1 j : Fin (p + 1)) = j.castSucc from rfl,
      attachP2Bipartition_l_last_of_mem_l B (B.l_mem_range_l k),
      attachP2Bipartition_r_castSucc, SimpleGraph.dist_comm, attachP2_dist_inl_inr_one hT,
      SimpleGraph.dist_comm, add_comm (T.dist (B.l k) (B.r j)) 2, qBracket_add,
      qBracket_succ, qBracket_one, mul_one]
  · obtain rfl : i = 0 := Fin.eq_zero i
    obtain rfl : j = 0 := Fin.eq_zero j
    simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, qBipartiteDistMatrix_apply,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    rw [show (Fin.natAdd p 0 : Fin (p + 1)) = Fin.last p by ext; simp,
      attachP2Bipartition_l_last_of_mem_l B (B.l_mem_range_l k),
      attachP2Bipartition_r_last_of_mem_l B (B.l_mem_range_l k),
      SimpleGraph.dist_comm, attachP2_dist_inr_zero_inr_one, qBracket_one]

/-- Block decomposition of `qBipartiteDistMatrix` upon attaching a $P_2$ at `B.r k`. -/
theorem qBipartiteDistMatrix_attachP2_r {V R : Type*} [Semiring R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (k : Fin p) :
    (qBipartiteDistMatrix (attachP2 T (B.r k)) (attachP2Bipartition B (B.r k)).l
        (attachP2Bipartition B (B.r k)).r q).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (qBipartiteDistMatrix T B.l B.r q)
        (Matrix.replicateCol (Fin 1) fun i ↦
          (1 + q) + q ^ 2 * qBipartiteDistMatrix T B.l B.r q i k)
        (Matrix.replicateRow (Fin 1) fun j ↦ qBracket q (T.dist (B.r j) (B.r k) + 1))
        (Matrix.of fun _ _ ↦ 1) := by
  have h := congrArg Matrix.transpose (qBipartiteDistMatrix_attachP2_l hT B.swap q k)
  rw [Matrix.transpose_submatrix, qBipartiteDistMatrix_transpose, StandardBipartition.swap_l,
    ← attachP2Bipartition_swap, Matrix.fromBlocks_transpose, qBipartiteDistMatrix_transpose] at h
  have h0 : qBipartiteDistMatrix (attachP2 T (B.r k)) (attachP2Bipartition B (B.r k)).swap.r
      (attachP2Bipartition B (B.r k)).swap.l q =
      qBipartiteDistMatrix (attachP2 T (B.r k)) (attachP2Bipartition B (B.r k)).l
        (attachP2Bipartition B (B.r k)).r q := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [qBipartiteDistMatrix_apply, StandardBipartition.swap_r, StandardBipartition.swap_l]
  have h11 : qBipartiteDistMatrix T B.swap.r B.swap.l q =
      qBipartiteDistMatrix T B.l B.r q := by
    refine Matrix.ext fun i j ↦ ?_; simp
  have h12 : (Matrix.replicateRow (Fin 1) fun j ↦
      (1 + q) + q ^ 2 * qBipartiteDistMatrix T B.swap.l B.swap.r q k j)ᵀ =
      Matrix.replicateCol (Fin 1) fun i ↦
        (1 + q) + q ^ 2 * qBipartiteDistMatrix T B.l B.r q i k := by
    refine Matrix.ext fun i j ↦ ?_; simp [SimpleGraph.dist_comm]
  have h21 : (Matrix.replicateCol (Fin 1) fun i ↦
      qBracket q (T.dist (B.swap.l i) (B.r k) + 1))ᵀ =
      Matrix.replicateRow (Fin 1) fun j ↦ qBracket q (T.dist (B.r j) (B.r k) + 1) := by
    refine Matrix.ext fun i j ↦ ?_; simp
  have h22 : (Matrix.of fun (_ _ : Fin 1) ↦ (1 : R))ᵀ = Matrix.of fun _ _ ↦ 1 := by
    refine Matrix.ext fun i j ↦ ?_; simp
  rwa [h0, h11, h12, h21, h22] at h

end BaseAndBlocks

/-! ### 2. Column Attachment Identity and Lemma `lem: 111` -/

section Lemma111

/-- **Attachment column identity (`eq: eq2`)**:
`(fun i ↦ qBracket q (T.dist (B.l i) (B.l k) + 1)) =
  qBipartiteDistMatrix T B.l B.r q *ᵥ Pi.single k 1 + (1 + q) • expColDiff ...`. -/
theorem qBipartiteDistMatrix_attachCol_l {V R : Type*} [CommRing R] {p p₁ p₂ : ℕ}
    {T : SimpleGraph V} (B : StandardBipartition T p) (k : Fin p) {S₁ : Set V}
    (B₁ : StandardBipartition (T.induce S₁) p₁) (k₁ : Fin p₁) (σ : Fin p₁ ⊕ Fin p₂ ≃ Fin p)
    (hkr : (B₁.r k₁).1 = B.r k) (hσk : σ (.inl k₁) = k)
    (hl_inl : ∀ i : Fin p₁, B.l (σ (.inl i)) = (B₁.l i).1)
    (hdist₁ : ∀ a b : S₁, (T.induce S₁).dist a b = T.dist a.1 b.1)
    (hdist_inl : ∀ i : Fin p₁, i ≠ k₁ →
      T.dist (B.l (σ (.inl i))) (B.l k) = T.dist (B.l (σ (.inl i))) (B.r k) + 1)
    (hdist_inr : ∀ j : Fin p₂,
      T.dist (B.l (σ (.inr j))) (B.r k) = T.dist (B.l (σ (.inr j))) (B.l k) + 1)
    (q : R) :
    (fun i ↦ qBracket q (T.dist (B.l i) (B.l k) + 1)) =
      qBipartiteDistMatrix T B.l B.r q *ᵥ Pi.single k 1 +
        (1 + q) • expColDiff T S₁ B₁ k₁ σ q := by
  ext m
  obtain ⟨x, rfl⟩ := σ.surjective m
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single, MulOpposite.op_one,
    one_smul, Matrix.col_apply, qBipartiteDistMatrix_apply]
  rcases x with i | j
  · by_cases hik : i = k₁
    · subst hik
      rw [hσk, SimpleGraph.dist_self, zero_add, qBracket_one,
        dist_eq_one_iff_adj.mpr (B.adj_diag k), qBracket_one, ← hσk,
        expColDiff_apply_inl_self]
      ring
    · rw [expColDiff_apply_inl, Pi.sub_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
        Matrix.col_apply, expBipartiteDistMatrix_apply, Pi.smul_apply,
        Pi.single_eq_of_ne hik, smul_eq_mul, mul_zero, sub_zero, hdist_inl i hik, hdist₁, hl_inl i,
        hkr, qBracket_add, qBracket_add, qBracket_one, mul_one, pow_succ]
      ring
  · rw [expColDiff_apply_inr, mul_zero, add_zero, hdist_inr j]

private lemma qBipartiteLaplacian_mulVec_qDistCol_l_of_ih {V R : Type*} [Fintype V] [CommRing R]
    {p : ℕ} {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R)
    (k : Fin p)
    (hIH : -(qBipartiteLaplacian T B q * qBipartiteDistMatrix T B.l B.r q) +
        (1 + q) • Matrix.vecMulVec (qTauRight T B q) (fun _ ↦ 1) =
      (q * (1 + q)) • 1) :
    qBipartiteLaplacian T B q *ᵥ (fun i ↦ qBracket q (T.dist (B.l i) (B.l k) + 1)) =
      (1 + q) • qTauRight T B q - (q * (1 + q)) • qSignedDegVec T B q (B.l k) := by
  obtain ⟨S₁, p₁, p₂, B₁, k₁, σ, hT₁, _, hkr, hσk, hl_inl, _, hdeg₁, hdist₁, hdist_inl,
      hdist_inr, hμ, hL_top, hL_bot⟩ := exists_twoBlock_branchDecomposition hT B k
  have hLB : qBipartiteLaplacian T B q * qBipartiteDistMatrix T B.l B.r q =
      (1 + q) • Matrix.vecMulVec (qTauRight T B q) (fun _ ↦ 1) - (q * (1 + q)) • 1 := by
    rw [← hIH]
    abel
  have hLBe : qBipartiteLaplacian T B q *ᵥ
      (qBipartiteDistMatrix T B.l B.r q *ᵥ Pi.single k 1) =
      (1 + q) • qTauRight T B q - (q * (1 + q)) • Pi.single k 1 := by
    have hv : Matrix.vecMulVec (qTauRight T B q) (fun _ : Fin p ↦ (1 : R)) *ᵥ
        (Pi.single k (1 : R) : Fin p → R) = qTauRight T B q := by
      funext i
      simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, ← Finset.mul_sum]
    rw [Matrix.mulVec_mulVec, hLB, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hv]
  rw [qBipartiteDistMatrix_attachCol_l B k B₁ k₁ σ hkr hσk hl_inl hdist₁ hdist_inl hdist_inr q,
    Matrix.mulVec_add, Matrix.mulVec_smul, hLBe,
    qBipartiteLaplacian_mulVec_trunk_expDiff hT₁ B k B₁ k₁ σ q hσk hdeg₁
      (by funext x; rcases x with i | j; exacts [congrFun (hμ q) (.inl i),
        congrFun (hμ q) (.inr j)])
      (hL_top q) (hL_bot q)]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma vecMulVec_snoc_one {R : Type*} [CommSemiring R] {p : ℕ}
    (u : Fin p → R) (a : R) :
    (Matrix.vecMulVec (Fin.snoc u a) (fun _ : Fin (p + 1) ↦ (1 : R))).submatrix
        finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (Matrix.vecMulVec u (fun _ : Fin p ↦ (1 : R)))
        (Matrix.replicateCol (Fin 1) u)
        (Matrix.replicateRow (Fin 1) (fun _ : Fin p ↦ a))
        (Matrix.of fun _ _ ↦ a) := by
  refine Matrix.ext fun i j ↦ ?_
  have hlast : ∀ x : Fin 1, Fin.natAdd p x = Fin.last p := fun x ↦ by
    obtain rfl : x = 0 := Fin.eq_zero x; ext; simp
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.submatrix_apply, Matrix.vecMulVec_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, hlast, show ∀ y : Fin p, Fin.castAdd 1 y = y.castSucc from
        fun _ ↦ rfl]

private lemma neg_qBipartiteLaplacian_mul_qBipartiteDistMatrix_add_attachP2_l {V R : Type*}
    [Fintype V] [CommRing R] {p : ℕ} {T : SimpleGraph V} (hT : T.IsTree)
    (B : StandardBipartition T p) (q : R) (k : Fin p)
    (hIH : -(qBipartiteLaplacian T B q * qBipartiteDistMatrix T B.l B.r q) +
        (1 + q) • Matrix.vecMulVec (qTauRight T B q) (fun _ ↦ 1) =
      (q * (1 + q)) • 1) :
    -(qBipartiteLaplacian (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)) q *
        qBipartiteDistMatrix (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)).l
          (attachP2Bipartition B (B.l k)).r q) +
      (1 + q) • Matrix.vecMulVec
        (qTauRight (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)) q) (fun _ ↦ 1) =
      (q * (1 + q)) • 1 := by
  let T_hat := attachP2 T (B.l k)
  let B_hat := attachP2Bipartition B (B.l k)
  let L_hat := qBipartiteLaplacian T_hat B_hat q
  let Bq_hat := qBipartiteDistMatrix T_hat B_hat.l B_hat.r q
  let L := qBipartiteLaplacian T B q
  let Bq := qBipartiteDistMatrix T B.l B.r q
  let μ := qSignedDegVec T B q (B.l k)
  let τr := qTauRight T B q
  let x_vec : Fin p → R := fun i ↦ qBracket q (T.dist (B.l i) (B.l k) + 1)
  have hLx : L *ᵥ x_vec = (1 + q) • τr - (q * (1 + q)) • μ :=
    qBipartiteLaplacian_mulVec_qDistCol_l_of_ih hT B q k hIH
  have hsub : (-(L_hat * Bq_hat) +
        (1 + q) • Matrix.vecMulVec (qTauRight T_hat B_hat q) (fun _ ↦ 1)).submatrix
        finSumFinEquiv finSumFinEquiv =
      ((q * (1 + q)) • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) R)).submatrix
        finSumFinEquiv finSumFinEquiv := by
    have hτ : qTauRight T_hat B_hat q = Fin.snoc (τr - μ) 1 := by
      rw [qTauRight_attachP2_l hT B q k]
      funext i
      induction i using Fin.lastCases with
      | cast j => simp [τr, μ]
      | last => simp
    simp only [Matrix.submatrix_add, Matrix.submatrix_neg, Matrix.submatrix_smul,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply]
    rw [← Matrix.submatrix_mul_equiv L_hat Bq_hat finSumFinEquiv finSumFinEquiv finSumFinEquiv,
      qBipartiteLaplacian_attachP2_l hT B q k, qBipartiteDistMatrix_attachP2_l hT B q k,
      hτ, vecMulVec_snoc_one, Matrix.fromBlocks_multiply]
    have h11 : -((L + q ^ 2 • Matrix.vecMulVec μ (Pi.single k 1)) * Bq +
        Matrix.replicateCol (Fin 1) (-μ) *
          Matrix.replicateRow (Fin 1) fun j ↦ (1 + q) + q ^ 2 * Bq k j) +
        (1 + q) • Matrix.vecMulVec (τr - μ) (fun _ ↦ 1) = (q * (1 + q)) • 1 := by
      refine Matrix.ext fun i j ↦ ?_
      have hsingle : (∑ m : Fin p, q ^ 2 * (μ i * (Pi.single k (1 : R) : Fin p → R) m) *
          Bq m j) = q ^ 2 * μ i * Bq k j := by
        have ht : ∀ m : Fin p, q ^ 2 * (μ i * (Pi.single k (1 : R) : Fin p → R) m) * Bq m j =
            if m = k then q ^ 2 * μ i * Bq k j else 0 := fun m ↦ by
          by_cases hm : m = k
          · subst hm; simp
          · simp [hm]
        simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hih : ∑ m : Fin p, L i m * Bq m j =
          (1 + q) * τr i - q * (1 + q) * (1 : Matrix (Fin p) (Fin p) R) i j := by
        have h0 := congrFun (congrFun hIH i) j
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, smul_eq_mul, mul_one] at h0
        exact eq_sub_of_add_eq (by rw [← h0]; ring)
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
        Pi.neg_apply, Pi.sub_apply, Fin.sum_univ_one]
      simp_rw [add_mul, Finset.sum_add_distrib, hsingle, hih]
      ring
    have h12 : -((L + q ^ 2 • Matrix.vecMulVec μ (Pi.single k 1)) *
          Matrix.replicateCol (Fin 1) x_vec +
        Matrix.replicateCol (Fin 1) (-μ) * (Matrix.of fun _ _ ↦ (1 : R))) +
        (1 + q) • Matrix.replicateCol (Fin 1) (τr - μ) = 0 := by
      refine Matrix.ext fun i j ↦ ?_
      obtain rfl : j = 0 := Fin.eq_zero j
      have hsum1 : (∑ m : Fin p,
          (L i m + q ^ 2 * (μ i * (Pi.single k (1 : R) : Fin p → R) m)) * x_vec m) =
          (L *ᵥ x_vec) i + q ^ 2 * μ i * x_vec k := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        have ht : ∀ m : Fin p, q ^ 2 * (μ i * (Pi.single k (1 : R) : Fin p → R) m) * x_vec m =
            if m = k then q ^ 2 * μ i * x_vec k else 0 := fun m ↦ by
          by_cases hm : m = k
          · subst hm; simp
          · simp [hm]
        simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      have hxk : x_vec k = 1 := by simp [x_vec]
      have hLxi : (L *ᵥ x_vec) i = (1 + q) * τr i - q * (1 + q) * μ i := by
        simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using congrFun hLx i
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, Matrix.replicateCol_apply, Matrix.of_apply,
        Pi.neg_apply, Pi.sub_apply, Fin.sum_univ_one, Matrix.zero_apply]
      rw [hsum1, hLxi, hxk]
      ring
    have h21 : -(Matrix.replicateRow (Fin 1) (-q ^ 2 • (Pi.single k (1 : R) : Fin p → R)) * Bq +
        (1 : Matrix (Fin 1) (Fin 1) R) *
          Matrix.replicateRow (Fin 1) fun j ↦ (1 + q) + q ^ 2 * Bq k j) +
        (1 + q) • Matrix.replicateRow (Fin 1) (fun _ : Fin p ↦ (1 : R)) = 0 := by
      refine Matrix.ext fun i j ↦ ?_
      obtain rfl : i = 0 := Fin.eq_zero i
      have ht : ∀ m : Fin p, (-q ^ 2 * (Pi.single k (1 : R) : Fin p → R) m) * Bq m j =
          if m = k then -(q ^ 2 * Bq k j) else 0 := fun m ↦ by
        by_cases hm : m = k
        · subst hm; simp
        · simp [hm]
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.one_mul,
        Matrix.smul_apply, Matrix.replicateRow_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.zero_apply]
      simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have h22 : -(Matrix.replicateRow (Fin 1) (-q ^ 2 • (Pi.single k (1 : R) : Fin p → R)) *
          Matrix.replicateCol (Fin 1) x_vec +
        (1 : Matrix (Fin 1) (Fin 1) R) * (Matrix.of fun _ _ ↦ (1 : R))) +
        (1 + q) • (Matrix.of fun (_ _ : Fin 1) ↦ (1 : R)) =
        (q * (1 + q)) • (1 : Matrix (Fin 1) (Fin 1) R) := by
      refine Matrix.ext fun i j ↦ ?_
      obtain rfl : i = 0 := Fin.eq_zero i
      obtain rfl : j = 0 := Fin.eq_zero j
      have ht : ∀ m : Fin p, (-q ^ 2 * (Pi.single k (1 : R) : Fin p → R) m) * x_vec m =
          if m = k then -(q ^ 2 * x_vec k) else 0 := fun m ↦ by
        by_cases hm : m = k
        · subst hm; simp
        · simp [hm]
      have hxk : x_vec k = 1 := by simp [x_vec]
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.one_mul,
        Matrix.smul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply, Matrix.of_apply,
        Matrix.one_apply_eq, Pi.smul_apply, smul_eq_mul]
      simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hxk]
      ring
    dsimp only [L, Bq, μ, τr, x_vec] at h11 h12 h21 h22 ⊢
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j
    · simpa [Matrix.submatrix_apply, finSumFinEquiv_apply_left, Matrix.one_apply] using
        congrFun (congrFun h11 i) j
    · have hij0 := congrFun (congrFun h12 i) j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply] at hij0
      have hne : Fin.castAdd 1 i ≠ Fin.natAdd p j :=
        Fin.ext_iff.not.mpr (by have := i.isLt; simp; omega)
      simpa [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Matrix.one_apply, hne] using hij0
    · have hij0 := congrFun (congrFun h21 i) j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply] at hij0
      have hne : Fin.natAdd p i ≠ Fin.castAdd 1 j :=
        Fin.ext_iff.not.mpr (by have := j.isLt; simp; omega)
      simpa [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Matrix.one_apply, hne] using hij0
    · obtain rfl : i = 0 := Fin.eq_zero i
      obtain rfl : j = 0 := Fin.eq_zero j
      have hij0 := congrFun (congrFun h22 0) 0
      simpa [Matrix.submatrix_apply, finSumFinEquiv_apply_right, Matrix.one_apply,
        SimpleGraph.dist_self, qBracket_one] using hij0
  have hres := congrArg (fun M ↦ M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) hsub
  simpa [Matrix.submatrix_submatrix] using hres

private lemma one_sub_X_sq_ne_zero : (1 - Polynomial.X ^ 2 : ℤ[X]) ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  simp at h0

private lemma neg_qBipartiteLaplacian_mul_qBipartiteDistMatrix_add_attachP2_r_intPoly {V : Type*}
    [Fintype V] {p : ℕ} {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p)
    (k : Fin p)
    (hIH : -(qBipartiteLaplacian T B (Polynomial.X : ℤ[X]) *
        qBipartiteDistMatrix T B.l B.r (Polynomial.X : ℤ[X])) +
        (1 + (Polynomial.X : ℤ[X])) •
          Matrix.vecMulVec (qTauRight T B (Polynomial.X : ℤ[X])) (fun _ ↦ 1) =
      ((Polynomial.X : ℤ[X]) * (1 + (Polynomial.X : ℤ[X]))) • 1)
    (hIH_swap : -(qBipartiteLaplacian T B.swap (Polynomial.X : ℤ[X]) *
        qBipartiteDistMatrix T B.swap.l B.swap.r (Polynomial.X : ℤ[X])) +
        (1 + (Polynomial.X : ℤ[X])) •
          Matrix.vecMulVec (qTauRight T B.swap (Polynomial.X : ℤ[X])) (fun _ ↦ 1) =
      ((Polynomial.X : ℤ[X]) * (1 + (Polynomial.X : ℤ[X]))) • 1) :
    -(qBipartiteLaplacian (attachP2 T (B.r k)) (attachP2Bipartition B (B.r k))
          (Polynomial.X : ℤ[X]) *
        qBipartiteDistMatrix (attachP2 T (B.r k)) (attachP2Bipartition B (B.r k)).l
          (attachP2Bipartition B (B.r k)).r (Polynomial.X : ℤ[X])) +
      (1 + (Polynomial.X : ℤ[X])) • Matrix.vecMulVec
        (qTauRight (attachP2 T (B.r k)) (attachP2Bipartition B (B.r k)) (Polynomial.X : ℤ[X]))
        (fun _ ↦ 1) =
      ((Polynomial.X : ℤ[X]) * (1 + (Polynomial.X : ℤ[X]))) • 1 := by
  let q : ℤ[X] := Polynomial.X
  let L := qBipartiteLaplacian T B q
  let Bq := qBipartiteDistMatrix T B.l B.r q
  let μ := qSignedDegVec T B q (B.r k)
  let τr := qTauRight T B q
  let τl := qTauLeft T B q
  let d : ℤ[X] := (diffVal T B.matching (B.r k) : ℤ)
  let y_vec : Fin p → ℤ[X] := fun j ↦ qBracket q (T.dist (B.r j) (B.r k) + 1)
  have hBswap : qBipartiteDistMatrix T B.swap.l B.swap.r q = Bqᵀ := by
    refine Matrix.ext fun i j ↦ ?_; simp [Bq, SimpleGraph.dist_comm]
  have hLswap : qBipartiteLaplacian T B.swap q = Lᵀ := qBipartiteLaplacian_swap T B q
  have hLTy : Lᵀ *ᵥ y_vec = (1 + q) • τl - (q * (1 + q)) • μ := by
    have h := qBipartiteLaplacian_mulVec_qDistCol_l_of_ih hT B.swap q k hIH_swap
    simpa [L, τl, μ, y_vec, hLswap] using h
  have hLTB : Lᵀ * Bqᵀ = (1 + q) • Matrix.vecMulVec τl (fun _ ↦ 1) - (q * (1 + q)) • 1 := by
    have h := hIH_swap
    rw [show (Polynomial.X : ℤ[X]) = q from rfl, hLswap, hBswap, qTauRight_swap] at h
    rw [← h]
    abel
  have hsum_μ : ∑ j : Fin p, μ j = (d + 1) * q ^ 2 - d := sum_qSignedDegVec hT B q (B.r k)
  have hLT_ones : Lᵀ *ᵥ (fun _ ↦ 1) = (1 - q ^ 2) • τl := by
    have h := qBipartiteLaplacian_mulVec_one hT B.swap q
    simpa [L, τl, hLswap] using h
  have hLT_eq : Lᵀ *ᵥ (Bqᵀ *ᵥ μ + ((1 + q) * (1 + d)) • (fun _ ↦ 1)) = Lᵀ *ᵥ y_vec := by
    have hv : Matrix.vecMulVec τl (fun _ : Fin p ↦ (1 : ℤ[X])) *ᵥ μ =
        ((fun _ : Fin p ↦ (1 : ℤ[X])) ⬝ᵥ μ) • τl := by
      funext i
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
        mul_one, one_mul, ← Finset.mul_sum]
      exact mul_comm _ _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hLT_ones, Matrix.mulVec_mulVec, hLTB,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, hLTy]
    have hdot : (fun _ : Fin p ↦ (1 : ℤ[X])) ⬝ᵥ μ = (d + 1) * q ^ 2 - d := by
      simpa [dotProduct] using hsum_μ
    rw [hdot]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hy_vec : Bqᵀ *ᵥ μ + ((1 + q) * (1 + d)) • (fun _ ↦ 1) = y_vec := by
    have hadj := congrArg (Lᵀ.adjugate *ᵥ ·) hLT_eq
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose,
      det_qBipartiteLaplacian hT B q, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.one_mulVec] at hadj
    funext i
    exact mul_left_cancel₀ one_sub_X_sq_ne_zero (congrFun hadj i)
  have hμB : ∀ j : Fin p, (∑ m : Fin p, μ m * Bq m j) = y_vec j - (1 + q) * (1 + d) := fun j ↦ by
    have hj := congrFun hy_vec j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Matrix.mulVec,
      Matrix.transpose_apply, dotProduct] at hj
    calc
      (∑ m : Fin p, μ m * Bq m j) = ∑ m : Fin p, Bq m j * μ m :=
        Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
      _ = y_vec j - (1 + q) * (1 + d) := eq_sub_of_add_eq hj
  have hμ_dot_B_col : (∑ m : Fin p, μ m * Bq m k) = 1 - (1 + q) * (1 + d) := by
    rw [hμB k]
    simp [y_vec]
  have hL_ones : L *ᵥ (fun _ ↦ 1) = (1 - q ^ 2) • τr := qBipartiteLaplacian_mulVec_one hT B q
  have hLB_col : L *ᵥ (fun i ↦ Bq i k) = (1 + q) • τr - (q * (1 + q)) • Pi.single k 1 := by
    have hLB : L * Bq = (1 + q) • Matrix.vecMulVec τr (fun _ ↦ 1) - (q * (1 + q)) • 1 := by
      have h := hIH
      change -(L * Bq) + (1 + q) • Matrix.vecMulVec τr (fun _ ↦ 1) = (q * (1 + q)) • 1 at h
      rw [← h]
      abel
    have hv : Matrix.vecMulVec τr (fun _ : Fin p ↦ (1 : ℤ[X])) *ᵥ
        (Pi.single k (1 : ℤ[X]) : Fin p → ℤ[X]) = τr := by
      funext i
      simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, ← Finset.mul_sum]
    have he := congrArg (· *ᵥ (Pi.single k (1 : ℤ[X]) : Fin p → ℤ[X])) hLB
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hv] at he
    have hcol : Bq *ᵥ (Pi.single k (1 : ℤ[X]) : Fin p → ℤ[X]) = fun i ↦ Bq i k := by
      funext i; simp [Matrix.mulVec_single]
    rwa [hcol] at he
  let T_hat := attachP2 T (B.r k)
  let B_hat := attachP2Bipartition B (B.r k)
  let L_hat := qBipartiteLaplacian T_hat B_hat q
  let Bq_hat := qBipartiteDistMatrix T_hat B_hat.l B_hat.r q
  have hτ : qTauRight T_hat B_hat q =
      Fin.snoc (τr - (1 + d) • (q ^ 2 • Pi.single k 1)) (1 + d) := by
    rw [qTauRight_attachP2_r hT B q k]
    funext i
    induction i using Fin.lastCases with
    | cast j => simp [τr, d]
    | last => simp [d]
  have hsub : (-(L_hat * Bq_hat) +
        (1 + q) • Matrix.vecMulVec (qTauRight T_hat B_hat q) (fun _ ↦ 1)).submatrix
        finSumFinEquiv finSumFinEquiv =
      ((q * (1 + q)) • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ[X])).submatrix
        finSumFinEquiv finSumFinEquiv := by
    simp only [Matrix.submatrix_add, Matrix.submatrix_neg, Matrix.submatrix_smul,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply]
    rw [← Matrix.submatrix_mul_equiv L_hat Bq_hat finSumFinEquiv finSumFinEquiv finSumFinEquiv,
      qBipartiteLaplacian_attachP2_r hT B q k, qBipartiteDistMatrix_attachP2_r hT B q k,
      hτ, vecMulVec_snoc_one, Matrix.fromBlocks_multiply]
    let c : Fin p → ℤ[X] := fun i ↦ (1 + q) + q ^ 2 * Bq i k
    have h11 : -((L + q ^ 2 • Matrix.vecMulVec (Pi.single k 1) μ) * Bq +
        Matrix.replicateCol (Fin 1) (-q ^ 2 • (Pi.single k (1 : ℤ[X]) : Fin p → ℤ[X])) *
          Matrix.replicateRow (Fin 1) y_vec) +
        (1 + q) • Matrix.vecMulVec (τr - (1 + d) • (q ^ 2 • Pi.single k 1)) (fun _ ↦ 1) =
        (q * (1 + q)) • 1 := by
      refine Matrix.ext fun i j ↦ ?_
      have hsingle : (∑ m : Fin p, q ^ 2 * ((Pi.single k (1 : ℤ[X]) : Fin p → ℤ[X]) i * μ m) *
          Bq m j) = q ^ 2 * (Pi.single k (1 : ℤ[X]) : Fin p → ℤ[X]) i *
            (y_vec j - (1 + q) * (1 + d)) := by
        rw [← hμB j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
      have hih : ∑ m : Fin p, L i m * Bq m j =
          (1 + q) * τr i - q * (1 + q) * (1 : Matrix (Fin p) (Fin p) ℤ[X]) i j := by
        have h0 := congrFun (congrFun hIH i) j
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, smul_eq_mul, mul_one] at h0
        exact eq_sub_of_add_eq (by rw [← h0]; ring)
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
        Pi.smul_apply, Pi.sub_apply, Fin.sum_univ_one]
      simp_rw [add_mul, Finset.sum_add_distrib, hsingle, hih]
      ring
    have h12 : -((L + q ^ 2 • Matrix.vecMulVec (Pi.single k 1) μ) *
          Matrix.replicateCol (Fin 1) c +
        Matrix.replicateCol (Fin 1) (-q ^ 2 • (Pi.single k (1 : ℤ[X]) : Fin p → ℤ[X])) *
          (Matrix.of fun _ _ ↦ (1 : ℤ[X]))) +
        (1 + q) • Matrix.replicateCol (Fin 1)
          (τr - (1 + d) • (q ^ 2 • Pi.single k 1)) = 0 := by
      have hLc : L *ᵥ c = ((1 + q) * (1 - q ^ 2)) • τr +
          (q ^ 2 * (1 + q)) • τr - (q ^ 3 * (1 + q)) • Pi.single k 1 := by
        have hc : c = (1 + q) • (fun _ : Fin p ↦ (1 : ℤ[X])) + q ^ 2 • fun i ↦ Bq i k := by
          funext i; simp [c]
        rw [hc, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hL_ones, hLB_col]
        funext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hμc : ∑ m : Fin p, μ m * c m =
          (1 + q) * ((d + 1) * q ^ 2 - d) + q ^ 2 * (1 - (1 + q) * (1 + d)) := by
        have hc : ∀ m : Fin p, μ m * c m = (1 + q) * μ m + q ^ 2 * (μ m * Bq m k) := fun m ↦ by
          dsimp [c]; ring
        simp_rw [hc, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_μ, hμ_dot_B_col]
      refine Matrix.ext fun i j ↦ ?_
      obtain rfl : j = 0 := Fin.eq_zero j
      have hsum : (∑ m : Fin p,
          (L i m + q ^ 2 * ((Pi.single k (1 : ℤ[X]) : Fin p → ℤ[X]) i * μ m)) * c m) =
          (L *ᵥ c) i + q ^ 2 * (Pi.single k (1 : ℤ[X]) : Fin p → ℤ[X]) i *
            ∑ m : Fin p, μ m * c m := by
        simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rfl
      have hLci := congrFun hLc i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hLci
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, Matrix.replicateCol_apply, Matrix.of_apply,
        Pi.smul_apply, Pi.sub_apply, Fin.sum_univ_one, Matrix.zero_apply]
      rw [hsum, hLci, hμc]
      ring
    have h21 : -(Matrix.replicateRow (Fin 1) (-μ) * Bq +
        (1 : Matrix (Fin 1) (Fin 1) ℤ[X]) * Matrix.replicateRow (Fin 1) y_vec) +
        (1 + q) • Matrix.replicateRow (Fin 1) (fun _ : Fin p ↦ 1 + d) = 0 := by
      refine Matrix.ext fun i j ↦ ?_
      obtain rfl : i = 0 := Fin.eq_zero i
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.one_mul,
        Matrix.smul_apply, Matrix.replicateRow_apply, Pi.neg_apply, neg_mul,
        Finset.sum_neg_distrib, smul_eq_mul, Matrix.zero_apply]
      rw [hμB j]
      ring
    have h22 : -(Matrix.replicateRow (Fin 1) (-μ) * Matrix.replicateCol (Fin 1) c +
        (1 : Matrix (Fin 1) (Fin 1) ℤ[X]) * (Matrix.of fun _ _ ↦ (1 : ℤ[X]))) +
        (1 + q) • (Matrix.of fun (_ _ : Fin 1) ↦ 1 + d) =
        (q * (1 + q)) • (1 : Matrix (Fin 1) (Fin 1) ℤ[X]) := by
      refine Matrix.ext fun i j ↦ ?_
      obtain rfl : i = 0 := Fin.eq_zero i
      obtain rfl : j = 0 := Fin.eq_zero j
      have hμc : ∑ m : Fin p, μ m * c m =
          (1 + q) * ((d + 1) * q ^ 2 - d) + q ^ 2 * (1 - (1 + q) * (1 + d)) := by
        have hc : ∀ m : Fin p, μ m * c m = (1 + q) * μ m + q ^ 2 * (μ m * Bq m k) := fun m ↦ by
          dsimp [c]; ring
        simp_rw [hc, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_μ, hμ_dot_B_col]
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.one_mul,
        Matrix.smul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply, Matrix.of_apply,
        Matrix.one_apply_eq, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, smul_eq_mul]
      rw [hμc]
      ring
    dsimp only [L, Bq, μ, τr, d, y_vec, c] at h11 h12 h21 h22 ⊢
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j
    · simpa [Matrix.submatrix_apply, finSumFinEquiv_apply_left, Matrix.one_apply] using
        congrFun (congrFun h11 i) j
    · have hij0 := congrFun (congrFun h12 i) j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply] at hij0
      have hne : Fin.castAdd 1 i ≠ Fin.natAdd p j :=
        Fin.ext_iff.not.mpr (by have := i.isLt; simp; omega)
      simpa [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Matrix.one_apply, hne] using hij0
    · have hij0 := congrFun (congrFun h21 i) j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply] at hij0
      have hne : Fin.natAdd p i ≠ Fin.castAdd 1 j :=
        Fin.ext_iff.not.mpr (by have := j.isLt; simp; omega)
      simpa [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Matrix.one_apply, hne] using hij0
    · obtain rfl : i = 0 := Fin.eq_zero i
      obtain rfl : j = 0 := Fin.eq_zero j
      have hij0 := congrFun (congrFun h22 0) 0
      simpa [Matrix.submatrix_apply, finSumFinEquiv_apply_right, Matrix.one_apply] using hij0
  have hres := congrArg (fun M ↦ M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) hsub
  simpa [Matrix.submatrix_submatrix] using hres

private lemma neg_qBipartiteLaplacian_mul_qBipartiteDistMatrix_add_intPoly :
    ∀ p : ℕ, ∀ {V : Type*} [Fintype V] {T : SimpleGraph V},
      T.IsTree → ∀ B : StandardBipartition T p,
      -(qBipartiteLaplacian T B (Polynomial.X : ℤ[X]) *
          qBipartiteDistMatrix T B.l B.r (Polynomial.X : ℤ[X])) +
        (1 + (Polynomial.X : ℤ[X])) •
          Matrix.vecMulVec (qTauRight T B (Polynomial.X : ℤ[X])) (fun _ ↦ 1) =
      ((Polynomial.X : ℤ[X]) * (1 + (Polynomial.X : ℤ[X]))) • 1 := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro V _ T hT B
    let qX : ℤ[X] := Polynomial.X
    rcases p with _ | m
    · exact absurd (B.pos_of_isTree hT) (by omega)
    · rcases m with _ | n
      · refine Matrix.ext fun i j ↦ ?_
        obtain rfl : i = 0 := Fin.eq_zero i
        obtain rfl : j = 0 := Fin.eq_zero j
        have hτ : qTauRight T B qX 0 = 1 := qTauRight_of_one hT B qX
        rw [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_one,
          qBipartiteLaplacian_of_one B, qBipartiteDistMatrix_of_one B, Matrix.smul_apply,
          Matrix.vecMulVec_apply, hτ, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          smul_eq_mul]
        ring
      · obtain ⟨S, B', v', e, σ, hT', hiso⟩ := exists_p2_peel hT B (by omega : 1 ≤ n + 1)
        have := Fintype.ofEquiv _ B'.equiv
        let T_hat := attachP2 (T.induce S) v'
        let B_hat := attachP2Bipartition B' v'
        have h_iso_eq :
            ((-(qBipartiteLaplacian T B qX *
                qBipartiteDistMatrix T B.l B.r qX) +
                (1 + qX) •
                  Matrix.vecMulVec (qTauRight T B qX) (fun _ ↦ 1)).reindex
                σ.symm σ.symm) =
              -(qBipartiteLaplacian T_hat B_hat qX *
                qBipartiteDistMatrix T_hat B_hat.l B_hat.r qX) +
              (1 + qX) •
                Matrix.vecMulVec (qTauRight T_hat B_hat qX) (fun _ ↦ 1) := by
          have hL : (qBipartiteLaplacian T B qX).submatrix σ σ =
              qBipartiteLaplacian T_hat B_hat qX := by
            have h1 : (qBipartiteLaplacian T B qX).reindex σ.symm σ.symm =
                qBipartiteLaplacian T_hat B_hat qX := by
              rw [← qBipartiteLaplacian_reindex, hiso, qBipartiteLaplacian_isoMap]
            simpa [Matrix.reindex_apply] using h1
          have hB : (qBipartiteDistMatrix T B.l B.r qX).submatrix σ σ =
              qBipartiteDistMatrix T_hat B_hat.l B_hat.r qX := by
            have h1 : (qBipartiteDistMatrix T B.l B.r qX).reindex σ.symm σ.symm =
                qBipartiteDistMatrix T (B.reindex σ).l (B.reindex σ).r qX := by
              refine Matrix.ext fun i j ↦ ?_; simp
            have h2 : qBipartiteDistMatrix T (B_hat.isoMap e).l (B_hat.isoMap e).r
                qX = qBipartiteDistMatrix T_hat B_hat.l B_hat.r qX := by
              refine Matrix.ext fun i j ↦ ?_; simp [T_hat, B_hat, e.dist_eq]
            simpa [Matrix.reindex_apply] using (h1.trans (by rw [hiso, h2]))
          have hτ : qTauRight T B qX ∘ σ = qTauRight T_hat B_hat qX := by
            rw [← qTauRight_reindex, hiso, qTauRight_isoMap]
          have hV : (Matrix.vecMulVec (qTauRight T B qX) (fun _ ↦ 1)).submatrix σ σ =
              Matrix.vecMulVec (qTauRight T_hat B_hat qX) (fun _ ↦ 1) := by
            refine Matrix.ext fun i j ↦ ?_
            simp [Matrix.submatrix_apply, Matrix.vecMulVec_apply, ← hτ]
          simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_add,
            Matrix.submatrix_neg, Matrix.submatrix_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply]
          rw [← Matrix.submatrix_mul_equiv _ _ σ σ σ, hL, hB, hV]
        have h_hat : -(qBipartiteLaplacian T_hat B_hat qX *
              qBipartiteDistMatrix T_hat B_hat.l B_hat.r qX) +
              (1 + qX) •
                Matrix.vecMulVec (qTauRight T_hat B_hat qX) (fun _ ↦ 1) =
            (qX * (1 + qX)) • 1 := by
          dsimp only [T_hat, B_hat]
          rcases B'.mem_or_mem v' with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact neg_qBipartiteLaplacian_mul_qBipartiteDistMatrix_add_attachP2_l hT' B'
              qX k (ih (n + 1) (by omega) hT' B')
          · exact neg_qBipartiteLaplacian_mul_qBipartiteDistMatrix_add_attachP2_r_intPoly hT' B' k
              (ih (n + 1) (by omega) hT' B') (ih (n + 1) (by omega) hT' B'.swap)
        have hres := congrArg (Matrix.reindex σ σ) (h_iso_eq.trans h_hat)
        simpa [Matrix.reindex_apply, Matrix.submatrix_submatrix, Matrix.submatrix_smul] using hres

/-- **Lemma `lem: 111`**: over any commutative ring `R`, for any finite tree `T` with a standard
bipartition `B`,
`-(qBipartiteLaplacian T B q * qBipartiteDistMatrix T B.l B.r q) +
  (1 + q) • Matrix.vecMulVec (qTauRight T B q) (fun _ ↦ 1) = (q * (1 + q)) • 1`. -/
theorem neg_qBipartiteLaplacian_mul_qBipartiteDistMatrix_add {V R : Type*} [Fintype V]
    [CommRing R] {p : ℕ} {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p)
    (q : R) :
    -(qBipartiteLaplacian T B q * qBipartiteDistMatrix T B.l B.r q) +
        (1 + q) • Matrix.vecMulVec (qTauRight T B q) (fun _ ↦ 1) =
      (q * (1 + q)) • 1 := by
  let φ : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) q
  have hφX : φ Polynomial.X = q := by simp [φ, Polynomial.coe_eval₂RingHom]
  have h := congrArg φ.mapMatrix
    (neg_qBipartiteLaplacian_mul_qBipartiteDistMatrix_add_intPoly p hT B)
  have hL : φ.mapMatrix (qBipartiteLaplacian T B (Polynomial.X : ℤ[X])) =
      qBipartiteLaplacian T B q := by
    simpa [hφX] using mapMatrix_qBipartiteLaplacian T B (Polynomial.X : ℤ[X]) φ
  have hB : φ.mapMatrix (qBipartiteDistMatrix T B.l B.r (Polynomial.X : ℤ[X])) =
      qBipartiteDistMatrix T B.l B.r q := by
    simpa [hφX] using mapMatrix_qBipartiteDistMatrix T B.l B.r (Polynomial.X : ℤ[X]) φ
  have hV : φ.mapMatrix ((1 + (Polynomial.X : ℤ[X])) •
        Matrix.vecMulVec (qTauRight T B (Polynomial.X : ℤ[X])) (fun _ ↦ 1)) =
      (1 + q) • Matrix.vecMulVec (qTauRight T B q) (fun _ ↦ 1) := by
    refine Matrix.ext fun i j ↦ ?_
    simp [RingHom.mapMatrix_apply, Matrix.vecMulVec_apply, hφX, map_qTauVec]
  have hR : φ.mapMatrix (((Polynomial.X : ℤ[X]) * (1 + (Polynomial.X : ℤ[X]))) •
        (1 : Matrix (Fin p) (Fin p) ℤ[X])) = (q * (1 + q)) • 1 := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [RingHom.mapMatrix_apply, hij, hφX]
  rw [map_add, map_neg, map_mul, hL, hB, hV, hR] at h
  exact h

/-- **Dual of Lemma `lem: 111`**: over any commutative ring `R`,
`-(qBipartiteDistMatrix T B.l B.r q * qBipartiteLaplacian T B q) +
  (1 + q) • Matrix.vecMulVec (fun _ ↦ 1) (qTauLeft T B q) = (q * (1 + q)) • 1`. -/
theorem neg_qBipartiteDistMatrix_mul_qBipartiteLaplacian_add {V R : Type*} [Fintype V]
    [CommRing R] {p : ℕ} {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p)
    (q : R) :
    -(qBipartiteDistMatrix T B.l B.r q * qBipartiteLaplacian T B q) +
        (1 + q) • Matrix.vecMulVec (fun _ ↦ 1) (qTauLeft T B q) =
      (q * (1 + q)) • 1 := by
  have h := congrArg Matrix.transpose
    (neg_qBipartiteLaplacian_mul_qBipartiteDistMatrix_add hT B.swap q)
  have hB : qBipartiteDistMatrix T B.swap.l B.swap.r q =
      (qBipartiteDistMatrix T B.l B.r q)ᵀ := by
    refine Matrix.ext fun i j ↦ ?_; simp [SimpleGraph.dist_comm]
  simp_rw [Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_smul,
    Matrix.transpose_one] at h
  rw [hB, Matrix.transpose_transpose, qBipartiteLaplacian_swap,
    Matrix.transpose_transpose, qTauRight_swap] at h
  have hV : (Matrix.vecMulVec (qTauLeft T B q) (fun _ : Fin p ↦ (1 : R)))ᵀ =
      Matrix.vecMulVec (fun _ : Fin p ↦ (1 : R)) (qTauLeft T B q) := by
    refine Matrix.ext fun i j ↦ ?_
    simp [Matrix.vecMulVec_apply, mul_comm]
  rwa [hV] at h

/-- Unconditional column identity `L_q *ᵥ x = (1 + q) τ_r - q(1 + q) μ`. -/
theorem qBipartiteLaplacian_mulVec_qDistCol_l {V R : Type*} [Fintype V] [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (k : Fin p) :
    qBipartiteLaplacian T B q *ᵥ (fun i ↦ qBracket q (T.dist (B.l i) (B.l k) + 1)) =
      (1 + q) • qTauRight T B q - (q * (1 + q)) • qSignedDegVec T B q (B.l k) :=
  qBipartiteLaplacian_mulVec_qDistCol_l_of_ih hT B q k
    (neg_qBipartiteLaplacian_mul_qBipartiteDistMatrix_add hT B q)

end Lemma111

end Papers.arxiv_2309_10320
