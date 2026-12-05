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

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exponential Bipartite Distance Matrix: Determinant and Inverse Formula

This module formalizes Section 4 of Jana (arXiv:2309.10320):

1. Base case `p = 1` (`expBipartiteDistMatrix_of_one`) and $P_2$-attachment block decompositions
   (`expBipartiteDistMatrix_attachP2_l`, `expBipartiteDistMatrix_attachP2_r`).
2. Determinant of the exponential bipartite distance matrix (`det_expBipartiteDistMatrix`,
   Theorem `th: det of expB`): `det E_q(T) = q ^ p * (1 - q ^ 2) ^ (p - 1)`.
3. Trunk difference vector `expColDiff` and column identities (`expBipartiteDistMatrix_attachCol_l`
   (`eq2`), `qBipartiteLaplacian_mulVec_trunk_expDiff` (`eq3`), and
   `qBipartiteLaplacian_mulVec_expCol_l`).
4. Product identities `qBipartiteLaplacian_mul_expBipartiteDistMatrix` and
   `expBipartiteDistMatrix_mul_qBipartiteLaplacian` over any commutative ring, together with the
   inverse formula `inv_expBipartiteDistMatrix` over any field when `q ≠ 0, ±1`.
-/

public section

namespace Papers.arxiv_2309_10320

open SimpleGraph Matrix
open scoped Polynomial

/-! ### 1. Base Case and `attachP2` Block Decomposition -/

section BaseAndBlocks

/-- For `p = 1`, the single entry of `expBipartiteDistMatrix` equals `q`. -/
theorem expBipartiteDistMatrix_of_one {V R : Type*} [Semiring R] {T : SimpleGraph V}
    (B : StandardBipartition T 1) (q : R) :
    expBipartiteDistMatrix T B.l B.r q 0 0 = q := by
  rw [expBipartiteDistMatrix_apply, dist_eq_one_iff_adj.mpr (B.adj_diag 0), pow_one]

/-- Block decomposition of `expBipartiteDistMatrix` upon attaching a $P_2$ at `B.l k`. -/
theorem expBipartiteDistMatrix_attachP2_l {V R : Type*} [Semiring R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (k : Fin p) :
    (expBipartiteDistMatrix (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)).l
        (attachP2Bipartition B (B.l k)).r q).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (expBipartiteDistMatrix T B.l B.r q)
        (Matrix.replicateCol (Fin 1) fun i ↦ q ^ (T.dist (B.l i) (B.l k) + 1))
        (Matrix.replicateRow (Fin 1) fun j ↦ q ^ 2 * expBipartiteDistMatrix T B.l B.r q k j)
        (Matrix.of fun _ _ ↦ q) := by
  ext (i | i) (j | j)
  · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, expBipartiteDistMatrix_apply,
      Matrix.fromBlocks_apply₁₁]
    rw [show (Fin.castAdd 1 i : Fin (p + 1)) = i.castSucc from rfl,
      show (Fin.castAdd 1 j : Fin (p + 1)) = j.castSucc from rfl,
      attachP2Bipartition_l_castSucc, attachP2Bipartition_r_castSucc, attachP2_dist_inl_inl hT]
  · obtain rfl : j = 0 := Fin.eq_zero j
    simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      expBipartiteDistMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.replicateCol_apply]
    rw [show (Fin.castAdd 1 i : Fin (p + 1)) = i.castSucc from rfl,
      show (Fin.natAdd p 0 : Fin (p + 1)) = Fin.last p by ext; simp,
      attachP2Bipartition_l_castSucc,
      attachP2Bipartition_r_last_of_mem_l B (B.l_mem_range_l k),
      attachP2_dist_inl_inr_zero hT]
  · obtain rfl : i = 0 := Fin.eq_zero i
    simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
      expBipartiteDistMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.replicateRow_apply]
    rw [show (Fin.natAdd p 0 : Fin (p + 1)) = Fin.last p by ext; simp,
      show (Fin.castAdd 1 j : Fin (p + 1)) = j.castSucc from rfl,
      attachP2Bipartition_l_last_of_mem_l B (B.l_mem_range_l k),
      attachP2Bipartition_r_castSucc, SimpleGraph.dist_comm, attachP2_dist_inl_inr_one hT,
      SimpleGraph.dist_comm, add_comm (T.dist (B.l k) (B.r j)) 2, pow_add]
  · obtain rfl : i = 0 := Fin.eq_zero i
    obtain rfl : j = 0 := Fin.eq_zero j
    simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, expBipartiteDistMatrix_apply,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    rw [show (Fin.natAdd p 0 : Fin (p + 1)) = Fin.last p by ext; simp,
      attachP2Bipartition_l_last_of_mem_l B (B.l_mem_range_l k),
      attachP2Bipartition_r_last_of_mem_l B (B.l_mem_range_l k),
      SimpleGraph.dist_comm, attachP2_dist_inr_zero_inr_one, pow_one]

/-- Block decomposition of `expBipartiteDistMatrix` upon attaching a $P_2$ at `B.r k`. -/
theorem expBipartiteDistMatrix_attachP2_r {V R : Type*} [Semiring R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (k : Fin p) :
    (expBipartiteDistMatrix (attachP2 T (B.r k)) (attachP2Bipartition B (B.r k)).l
        (attachP2Bipartition B (B.r k)).r q).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (expBipartiteDistMatrix T B.l B.r q)
        (Matrix.replicateCol (Fin 1) fun i ↦ q ^ 2 * expBipartiteDistMatrix T B.l B.r q i k)
        (Matrix.replicateRow (Fin 1) fun j ↦ q ^ (T.dist (B.r j) (B.r k) + 1))
        (Matrix.of fun _ _ ↦ q) := by
  have h := congrArg Matrix.transpose (expBipartiteDistMatrix_attachP2_l hT B.swap q k)
  rw [Matrix.transpose_submatrix, expBipartiteDistMatrix_transpose, StandardBipartition.swap_l,
    ← attachP2Bipartition_swap, Matrix.fromBlocks_transpose, expBipartiteDistMatrix_transpose] at h
  have h0 : expBipartiteDistMatrix (attachP2 T (B.r k)) (attachP2Bipartition B (B.r k)).swap.r
      (attachP2Bipartition B (B.r k)).swap.l q =
      expBipartiteDistMatrix (attachP2 T (B.r k)) (attachP2Bipartition B (B.r k)).l
        (attachP2Bipartition B (B.r k)).r q := by
    ext i j
    simp only [expBipartiteDistMatrix_apply, StandardBipartition.swap_r, StandardBipartition.swap_l]
  have h11 : expBipartiteDistMatrix T B.swap.r B.swap.l q = expBipartiteDistMatrix T B.l B.r q := by
    ext i j; simp
  have h12 : (Matrix.replicateRow (Fin 1) fun j ↦
      q ^ 2 * expBipartiteDistMatrix T B.swap.l B.swap.r q k j)ᵀ =
      Matrix.replicateCol (Fin 1) fun i ↦ q ^ 2 * expBipartiteDistMatrix T B.l B.r q i k := by
    ext i j; simp [SimpleGraph.dist_comm]
  have h21 : (Matrix.replicateCol (Fin 1) fun i ↦ q ^ (T.dist (B.swap.l i) (B.r k) + 1))ᵀ =
      Matrix.replicateRow (Fin 1) fun j ↦ q ^ (T.dist (B.r j) (B.r k) + 1) := by
    ext i j; simp
  have h22 : (Matrix.of fun (_ _ : Fin 1) ↦ q)ᵀ = Matrix.of fun _ _ ↦ q := by ext i j; simp
  rwa [h0, h11, h12, h21, h22] at h

end BaseAndBlocks

/-! ### 2. Determinant of `expBipartiteDistMatrix` (`th: det of expB`) -/

section Determinant

private lemma det_expBipartiteDistMatrix_attachP2_l {V R : Type*} [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (k : Fin p) :
    (expBipartiteDistMatrix (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)).l
        (attachP2Bipartition B (B.l k)).r q).det =
      (expBipartiteDistMatrix T B.l B.r q).det * (q * (1 - q ^ 2)) := by
  let M := (expBipartiteDistMatrix (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)).l
    (attachP2Bipartition B (B.l k)).r q).submatrix finSumFinEquiv finSumFinEquiv
  let M₁ := M.updateRow (.inr (0 : Fin 1)) (M (.inr 0) + (-q ^ 2) • M (.inl k))
  have hdet₁ : M₁.det = M.det := Matrix.det_updateRow_add_smul_self M (by simp) (-q ^ 2)
  have hM : M = Matrix.fromBlocks
      (expBipartiteDistMatrix T B.l B.r q)
      (Matrix.replicateCol (Fin 1) fun i ↦ q ^ (T.dist (B.l i) (B.l k) + 1))
      (Matrix.replicateRow (Fin 1) fun j ↦ q ^ 2 * expBipartiteDistMatrix T B.l B.r q k j)
      (Matrix.of fun _ _ ↦ q) := expBipartiteDistMatrix_attachP2_l hT B q k
  have hM₁ : M₁ = Matrix.fromBlocks
      (expBipartiteDistMatrix T B.l B.r q)
      (Matrix.replicateCol (Fin 1) fun i ↦ q ^ (T.dist (B.l i) (B.l k) + 1))
      0
      (Matrix.of fun _ _ ↦ q * (1 - q ^ 2)) := by
    ext (i | i) (j | j)
    · simp [M₁, hM]
    · simp [M₁, hM]
    · obtain rfl : i = 0 := Fin.eq_zero i
      simp only [M₁, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hM,
        Matrix.fromBlocks_apply₂₁, Matrix.replicateRow_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.zero_apply]
      ring
    · obtain rfl : i = 0 := Fin.eq_zero i
      obtain rfl : j = 0 := Fin.eq_zero j
      simp only [M₁, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hM,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.replicateCol_apply, SimpleGraph.dist_self, zero_add, pow_one]
      ring
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv]
  change M.det = _
  rw [← hdet₁, hM₁, Matrix.det_fromBlocks_zero₂₁]
  congr 1
  exact Matrix.det_unique _

/-- **Determinant of the exponential bipartite distance matrix (`th: det of expB`)**: for any
finite tree `T` with a standard bipartition `B` of size `p`,
`(expBipartiteDistMatrix T B.l B.r q).det = q ^ p * (1 - q ^ 2) ^ (p - 1)`. -/
theorem det_expBipartiteDistMatrix {V R : Type*} [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) :
    (expBipartiteDistMatrix T B.l B.r q).det = q ^ p * (1 - q ^ 2) ^ (p - 1) := by
  induction p generalizing V with
  | zero => exact absurd (B.pos_of_isTree hT) (by omega)
  | succ m ih =>
    cases m with
    | zero =>
      rw [Matrix.det_eq_elem_of_card_eq_one (Fintype.card_fin 1) 0,
        expBipartiteDistMatrix_of_one B q]
      simp
    | succ n =>
      obtain ⟨S, B', v', e, σ, hT', hiso⟩ := exists_p2_peel hT B (by omega : 1 ≤ n + 1)
      let T_hat := attachP2 (T.induce S) v'
      let B_hat := attachP2Bipartition B' v'
      have hdet_eq : (expBipartiteDistMatrix T B.l B.r q).det =
          (expBipartiteDistMatrix T_hat B_hat.l B_hat.r q).det := by
        have h1 : (expBipartiteDistMatrix T B.l B.r q).reindex σ.symm σ.symm =
            expBipartiteDistMatrix T (B.reindex σ).l (B.reindex σ).r q := by
          ext i j; simp
        have h2 : expBipartiteDistMatrix T (B_hat.isoMap e).l (B_hat.isoMap e).r q =
            expBipartiteDistMatrix T_hat B_hat.l B_hat.r q := by
          ext i j; simp [T_hat, B_hat, e.dist_eq]
        rw [← Matrix.det_reindex_self σ.symm, h1, hiso, h2]
      rw [hdet_eq]
      dsimp only [T_hat, B_hat]
      rcases B'.mem_or_mem v' with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [det_expBipartiteDistMatrix_attachP2_l hT' B' q k, ih hT' B']
        simp only [Nat.add_sub_cancel]
        ring
      · have ht : (expBipartiteDistMatrix (attachP2 (T.induce S) (B'.r k))
            (attachP2Bipartition B' (B'.r k)).l
            (attachP2Bipartition B' (B'.r k)).r q)ᵀ =
            expBipartiteDistMatrix (attachP2 (T.induce S) (B'.swap.l k))
              (attachP2Bipartition B'.swap (B'.swap.l k)).l
              (attachP2Bipartition B'.swap (B'.swap.l k)).r q := by
          rw [expBipartiteDistMatrix_transpose, StandardBipartition.swap_l,
            ← attachP2Bipartition_swap]
          ext i j
          simp only [expBipartiteDistMatrix_apply, StandardBipartition.swap_r,
            StandardBipartition.swap_l, SimpleGraph.dist_comm]
        have hsw : (expBipartiteDistMatrix (T.induce S) B'.swap.l B'.swap.r q).det =
            (expBipartiteDistMatrix (T.induce S) B'.l B'.r q).det := by
          rw [← Matrix.det_transpose (expBipartiteDistMatrix (T.induce S) B'.l B'.r q),
            expBipartiteDistMatrix_transpose]
          congr 1; ext i j; simp
        rw [← Matrix.det_transpose, ht, det_expBipartiteDistMatrix_attachP2_l hT' B'.swap q k,
          hsw, ih hT' B']
        simp only [Nat.add_sub_cancel]
        ring

end Determinant

/-! ### 3. Trunk Difference Identity (`eq2` and `eq3` Helpers) -/

section TrunkDifference

/-- The trunk-supported difference vector
`[expBipartiteDistMatrix T₁ B₁.l B₁.r q *ᵥ e_{k₁} - q • e_{k₁}; 0]` transported along `σ`. -/
noncomputable def expColDiff {V R : Type*} [Ring R] {p p₁ p₂ : ℕ}
    (T : SimpleGraph V) (S₁ : Set V) (B₁ : StandardBipartition (T.induce S₁) p₁)
    (k₁ : Fin p₁) (σ : Fin p₁ ⊕ Fin p₂ ≃ Fin p) (q : R) : Fin p → R :=
  Sum.elim
    (expBipartiteDistMatrix (T.induce S₁) B₁.l B₁.r q *ᵥ (Pi.single k₁ (1 : R) : Fin p₁ → R) -
      q • (Pi.single k₁ (1 : R) : Fin p₁ → R))
    (fun _ : Fin p₂ ↦ (0 : R)) ∘ σ.symm

theorem expColDiff_def {V R : Type*} [Ring R] {p p₁ p₂ : ℕ}
    (T : SimpleGraph V) (S₁ : Set V) (B₁ : StandardBipartition (T.induce S₁) p₁)
    (k₁ : Fin p₁) (σ : Fin p₁ ⊕ Fin p₂ ≃ Fin p) (q : R) :
    expColDiff T S₁ B₁ k₁ σ q = Sum.elim
      (expBipartiteDistMatrix (T.induce S₁) B₁.l B₁.r q *ᵥ (Pi.single k₁ (1 : R) : Fin p₁ → R) -
        q • (Pi.single k₁ (1 : R) : Fin p₁ → R))
      (fun _ : Fin p₂ ↦ (0 : R)) ∘ σ.symm := by
  rfl

@[simp, grind =] theorem expColDiff_apply_inl {V R : Type*} [Ring R] {p p₁ p₂ : ℕ}
    (T : SimpleGraph V) (S₁ : Set V) (B₁ : StandardBipartition (T.induce S₁) p₁)
    (k₁ : Fin p₁) (σ : Fin p₁ ⊕ Fin p₂ ≃ Fin p) (q : R) (i : Fin p₁) :
    expColDiff T S₁ B₁ k₁ σ q (σ (.inl i)) =
      (expBipartiteDistMatrix (T.induce S₁) B₁.l B₁.r q *ᵥ (Pi.single k₁ (1 : R) : Fin p₁ → R) -
        q • (Pi.single k₁ (1 : R) : Fin p₁ → R)) i := by
  simp [expColDiff_def]

@[simp, grind =] theorem expColDiff_apply_inr {V R : Type*} [Ring R] {p p₁ p₂ : ℕ}
    (T : SimpleGraph V) (S₁ : Set V) (B₁ : StandardBipartition (T.induce S₁) p₁)
    (k₁ : Fin p₁) (σ : Fin p₁ ⊕ Fin p₂ ≃ Fin p) (q : R) (j : Fin p₂) :
    expColDiff T S₁ B₁ k₁ σ q (σ (.inr j)) = 0 := by
  simp [expColDiff_def]

theorem expColDiff_apply_inl_self {V R : Type*} [Ring R] {p p₁ p₂ : ℕ}
    (T : SimpleGraph V) (S₁ : Set V) (B₁ : StandardBipartition (T.induce S₁) p₁)
    (k₁ : Fin p₁) (σ : Fin p₁ ⊕ Fin p₂ ≃ Fin p) (q : R) :
    expColDiff T S₁ B₁ k₁ σ q (σ (.inl k₁)) = 0 := by
  rw [expColDiff_apply_inl, Pi.sub_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    Matrix.col_apply, expBipartiteDistMatrix_apply,
    dist_eq_one_iff_adj.mpr (B₁.adj_diag k₁), pow_one, Pi.smul_apply, Pi.single_eq_same,
    smul_eq_mul, mul_one, sub_self]

theorem expColDiff_comp_sigma {V R : Type*} [Ring R] {p p₁ p₂ : ℕ}
    (T : SimpleGraph V) (S₁ : Set V) (B₁ : StandardBipartition (T.induce S₁) p₁)
    (k₁ : Fin p₁) (σ : Fin p₁ ⊕ Fin p₂ ≃ Fin p) (q : R) :
    expColDiff T S₁ B₁ k₁ σ q ∘ σ = Sum.elim
      (expBipartiteDistMatrix (T.induce S₁) B₁.l B₁.r q *ᵥ (Pi.single k₁ (1 : R) : Fin p₁ → R) -
        q • (Pi.single k₁ (1 : R) : Fin p₁ → R))
      (fun _ : Fin p₂ ↦ (0 : R)) := by
  ext (i | j) <;> simp

/-- **Attachment column identity (`eq2`)**:
`(fun i ↦ q ^ (T.dist (B.l i) (B.l k) + 1)) =
  expBipartiteDistMatrix T B.l B.r q *ᵥ Pi.single k 1 + (q ^ 2 - 1) • expColDiff ...`. -/
theorem expBipartiteDistMatrix_attachCol_l {V R : Type*} [CommRing R] {p p₁ p₂ : ℕ}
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
    (fun i ↦ q ^ (T.dist (B.l i) (B.l k) + 1)) =
      expBipartiteDistMatrix T B.l B.r q *ᵥ Pi.single k 1 +
        (q ^ 2 - 1) • expColDiff T S₁ B₁ k₁ σ q := by
  ext m
  obtain ⟨x, rfl⟩ := σ.surjective m
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single, MulOpposite.op_one,
    one_smul, Matrix.col_apply, expBipartiteDistMatrix_apply]
  rcases x with i | j
  · by_cases hik : i = k₁
    · subst hik
      rw [hσk, SimpleGraph.dist_self, zero_add, pow_one,
        dist_eq_one_iff_adj.mpr (B.adj_diag k), pow_one, ← hσk, expColDiff_apply_inl_self]
      ring
    · rw [expColDiff_apply_inl, Pi.sub_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
        Matrix.col_apply, expBipartiteDistMatrix_apply, Pi.smul_apply,
        Pi.single_eq_of_ne hik, smul_eq_mul, mul_zero, sub_zero, hdist₁, hdist_inl i hik,
        hl_inl i, hkr, pow_add, pow_add]
      ring
  · rw [expColDiff_apply_inr, mul_zero, add_zero, hdist_inr j]

private lemma mulVec_comp_equiv {α β R : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (A : Matrix α α R) (v : α → R) (σ : β ≃ α) (x : β) :
    (A *ᵥ v) (σ x) = (A.submatrix σ σ *ᵥ (v ∘ σ)) x := by
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  exact (Equiv.sum_comp σ fun y ↦ A (σ x) y * v y).symm

private lemma pi_single_comp_equiv {α β γ R : Type*} [DecidableEq α] [DecidableEq β] [Zero R]
    (σ : β ⊕ γ ≃ α) {k : α} {k₁ : β} (hk : σ (.inl k₁) = k) (c : R) :
    (Pi.single k c : α → R) ∘ σ = Sum.elim (Pi.single k₁ c) (fun _ : γ ↦ (0 : R)) := by
  ext (i | j)
  · simp only [Function.comp_apply, Sum.elim_inl]
    by_cases hi : i = k₁
    · subst hi; simp [hk]
    · have hne : σ (.inl i) ≠ k := fun h ↦ hi (Sum.inl.inj (σ.injective (h.trans hk.symm)))
      simp [hi, hne]
  · simp only [Function.comp_apply, Sum.elim_inr]
    have hne : σ (.inr j) ≠ k := fun h ↦ Sum.inr_ne_inl (σ.injective (h.trans hk.symm))
    simp [hne]

private lemma qBipartiteLaplacian_mulVec_trunk_expDiff_of_ih {V R : Type*} [CommRing R]
    {p p₁ p₂ : ℕ} {T : SimpleGraph V} (B : StandardBipartition T p) (k : Fin p)
    {S₁ : Set V} (B₁ : StandardBipartition (T.induce S₁) p₁) (k₁ : Fin p₁)
    (σ : Fin p₁ ⊕ Fin p₂ ≃ Fin p) (q : R)
    (hσk : σ (.inl k₁) = k)
    (hdeg₁ : ((T.induce S₁).neighborSet (B₁.l k₁)).ncard = 1)
    (hμ : qSignedDegVec T B q (B.l k) ∘ σ =
      Sum.elim (qSignedDegVec (T.induce S₁) B₁ q (B₁.l k₁)) (fun _ : Fin p₂ ↦ (0 : R)))
    (hL_top : ((qBipartiteLaplacian T B q).submatrix σ σ).submatrix Sum.inl Sum.inl =
      qBipartiteLaplacian (T.induce S₁) B₁ q +
        (((T.neighborSet (B.l k)).ncard - 1 : ℕ) * q ^ 2) •
          Matrix.vecMulVec (qSignedDegVec (T.induce S₁) B₁ q (B₁.l k₁)) (Pi.single k₁ 1))
    (hL_bot : ∀ (j : Fin p₂) (i : Fin p₁), i ≠ k₁ →
      (qBipartiteLaplacian T B q).submatrix σ σ (.inr j) (.inl i) = 0)
    (hIH : qBipartiteLaplacian (T.induce S₁) B₁ q *
      expBipartiteDistMatrix (T.induce S₁) B₁.l B₁.r q = (q * (1 - q ^ 2)) • 1) :
    qBipartiteLaplacian T B q *ᵥ expColDiff T S₁ B₁ k₁ σ q =
      q • (Pi.single k 1 - qSignedDegVec T B q (B.l k)) := by
  classical
  let T₁ := T.induce S₁
  let L₁ := qBipartiteLaplacian T₁ B₁ q
  let E₁ := expBipartiteDistMatrix T₁ B₁.l B₁.r q
  let d₁ := E₁ *ᵥ (Pi.single k₁ (1 : R) : Fin p₁ → R) - q • (Pi.single k₁ (1 : R) : Fin p₁ → R)
  have hd₁_self : d₁ k₁ = 0 := by
    simpa [d₁, E₁, T₁] using expColDiff_apply_inl_self T S₁ B₁ k₁ σ q
  ext m
  obtain ⟨x, rfl⟩ := σ.surjective m
  rw [mulVec_comp_equiv, expColDiff_comp_sigma]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  change _ = q * ((Pi.single k 1 ∘ σ) x - (qSignedDegVec T B q (B.l k) ∘ σ) x)
  rw [pi_single_comp_equiv σ hσk, hμ]
  have hsum_inr : ∀ z, ((qBipartiteLaplacian T B q).submatrix σ σ *ᵥ
      Sum.elim d₁ (fun _ : Fin p₂ ↦ (0 : R))) z =
      ∑ a : Fin p₁, (qBipartiteLaplacian T B q).submatrix σ σ z (.inl a) * d₁ a := by
    intro z
    simp [Matrix.mulVec, dotProduct]
  rw [hsum_inr]
  rcases x with i | j
  · have htop : ∀ a : Fin p₁,
        (qBipartiteLaplacian T B q).submatrix σ σ (.inl i) (.inl a) =
          L₁ i a + (((T.neighborSet (B.l k)).ncard - 1 : ℕ) * q ^ 2) *
            (qSignedDegVec T₁ B₁ q (B₁.l k₁) i * (Pi.single k₁ (1 : R) : Fin p₁ → R) a) :=
      fun a ↦ by
        have h := congrFun (congrFun hL_top i) a
        simpa [L₁, T₁, Matrix.submatrix_apply, Matrix.vecMulVec_apply, smul_eq_mul] using h
    simp_rw [htop, add_mul, Finset.sum_add_distrib]
    have hrank1 : (∑ a : Fin p₁,
        (((T.neighborSet (B.l k)).ncard - 1 : ℕ) * q ^ 2) *
          (qSignedDegVec T₁ B₁ q (B₁.l k₁) i * (Pi.single k₁ (1 : R) : Fin p₁ → R) a) *
            d₁ a) = 0 := by
      have hsingle : ∀ a : Fin p₁,
          (((T.neighborSet (B.l k)).ncard - 1 : ℕ) * q ^ 2) *
            (qSignedDegVec T₁ B₁ q (B₁.l k₁) i * (Pi.single k₁ (1 : R) : Fin p₁ → R) a) *
              d₁ a =
            if a = k₁ then (((T.neighborSet (B.l k)).ncard - 1 : ℕ) * q ^ 2) *
              (qSignedDegVec T₁ B₁ q (B₁.l k₁) i * 1) * d₁ k₁ else 0 := fun a ↦ by
        by_cases ha : a = k₁
        · subst ha; simp
        · simp [ha]
      simp_rw [hsingle]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hd₁_self, mul_zero]
    rw [hrank1, add_zero]
    have hL₁d : (∑ a : Fin p₁, L₁ i a * d₁ a) = (L₁ *ᵥ d₁) i := rfl
    have hmul : L₁ *ᵥ d₁ = q • (Pi.single k₁ 1 - qSignedDegVec T₁ B₁ q (B₁.l k₁)) := by
      dsimp only [d₁]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hIH,
        qBipartiteLaplacian_mulVec_single_of_ncard_one B₁ q k₁ hdeg₁,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      ext z
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hL₁d, hmul]
    simp [T₁]
  · have hzero : ∀ a ∈ (Finset.univ : Finset (Fin p₁)),
        (qBipartiteLaplacian T B q).submatrix σ σ (.inr j) (.inl a) * d₁ a = 0 := fun a _ ↦ by
      by_cases ha : a = k₁
      · subst ha; rw [hd₁_self, mul_zero]
      · rw [hL_bot j a ha, zero_mul]
    rw [Finset.sum_eq_zero hzero]
    simp

private lemma qBipartiteLaplacian_mulVec_expCol_l_of_ih {V R : Type*} [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (k : Fin p)
    (hIH_T : qBipartiteLaplacian T B q * expBipartiteDistMatrix T B.l B.r q =
      (q * (1 - q ^ 2)) • 1)
    (hIH_trunk : ∀ {S₁ : Set V} {p₁ : ℕ} (_hT₁ : (T.induce S₁).IsTree)
      (B₁ : StandardBipartition (T.induce S₁) p₁), p₁ ≤ p →
      qBipartiteLaplacian (T.induce S₁) B₁ q * expBipartiteDistMatrix (T.induce S₁) B₁.l B₁.r q =
        (q * (1 - q ^ 2)) • 1) :
    qBipartiteLaplacian T B q *ᵥ (fun i ↦ q ^ (T.dist (B.l i) (B.l k) + 1)) =
      (q * (1 - q ^ 2)) • qSignedDegVec T B q (B.l k) := by
  obtain ⟨S₁, p₁, p₂, B₁, k₁, σ, hT₁, _, hkr, hσk, hl_inl, _, hdeg₁, hdist₁, hdist_inl,
      hdist_inr, hμ, hL_top, hL_bot⟩ := exists_twoBlock_branchDecomposition hT B k
  have hp₁ : p₁ ≤ p := by
    have hc := Fintype.card_congr σ
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  rw [expBipartiteDistMatrix_attachCol_l B k B₁ k₁ σ hkr hσk hl_inl hdist₁ hdist_inl hdist_inr q,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hIH_T,
    Matrix.smul_mulVec, Matrix.one_mulVec,
    qBipartiteLaplacian_mulVec_trunk_expDiff_of_ih B k B₁ k₁ σ q hσk hdeg₁
      (by ext (i | j); exacts [congrFun (hμ q) (.inl i), congrFun (hμ q) (.inr j)])
      (hL_top q) (hL_bot q) (hIH_trunk hT₁ B₁ hp₁)]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

end TrunkDifference

/-! ### 4. Product Identities and Inverse Formulae -/

section ProductAndInverse

private lemma qBipartiteLaplacian_mul_expBipartiteDistMatrix_attachP2_l {V R : Type*} [CommRing R]
    {p : ℕ} {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R)
    (k : Fin p)
    (hIH_T : qBipartiteLaplacian T B q * expBipartiteDistMatrix T B.l B.r q =
      (q * (1 - q ^ 2)) • 1)
    (hIH_trunk : ∀ {S₁ : Set V} {p₁ : ℕ} (_hT₁ : (T.induce S₁).IsTree)
      (B₁ : StandardBipartition (T.induce S₁) p₁), p₁ ≤ p →
      qBipartiteLaplacian (T.induce S₁) B₁ q * expBipartiteDistMatrix (T.induce S₁) B₁.l B₁.r q =
        (q * (1 - q ^ 2)) • 1) :
    qBipartiteLaplacian (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)) q *
      expBipartiteDistMatrix (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)).l
        (attachP2Bipartition B (B.l k)).r q = (q * (1 - q ^ 2)) • 1 := by
  let T_hat := attachP2 T (B.l k)
  let B_hat := attachP2Bipartition B (B.l k)
  let L_hat := qBipartiteLaplacian T_hat B_hat q
  let E_hat := expBipartiteDistMatrix T_hat B_hat.l B_hat.r q
  let L := qBipartiteLaplacian T B q
  let E := expBipartiteDistMatrix T B.l B.r q
  let μ := qSignedDegVec T B q (B.l k)
  let x_vec : Fin p → R := fun i ↦ q ^ (T.dist (B.l i) (B.l k) + 1)
  have hLx : L *ᵥ x_vec = (q * (1 - q ^ 2)) • μ :=
    qBipartiteLaplacian_mulVec_expCol_l_of_ih hT B q k hIH_T hIH_trunk
  have hsub : (L_hat * E_hat).submatrix finSumFinEquiv finSumFinEquiv =
      ((q * (1 - q ^ 2)) • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) R)).submatrix
        finSumFinEquiv finSumFinEquiv := by
    rw [← Matrix.submatrix_mul_equiv L_hat E_hat finSumFinEquiv finSumFinEquiv finSumFinEquiv,
      qBipartiteLaplacian_attachP2_l hT B q k, expBipartiteDistMatrix_attachP2_l hT B q k,
      Matrix.fromBlocks_multiply]
    have h11 : (L + q ^ 2 • Matrix.vecMulVec μ (Pi.single k 1)) * E +
        Matrix.replicateCol (Fin 1) (-μ) *
          Matrix.replicateRow (Fin 1) (fun j ↦ q ^ 2 * E k j) =
        (q * (1 - q ^ 2)) • 1 := by
      rw [Matrix.add_mul, hIH_T]
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, Matrix.replicateCol_apply, Matrix.replicateRow_apply, Pi.neg_apply,
        Fin.sum_univ_one]
      have hsingle : (∑ m : Fin p, q ^ 2 * (μ i * (Pi.single k (1 : R) : Fin p → R) m) * E m j) =
          q ^ 2 * μ i * E k j := by
        have ht : ∀ m : Fin p, q ^ 2 * (μ i * (Pi.single k (1 : R) : Fin p → R) m) * E m j =
            if m = k then q ^ 2 * μ i * E k j else 0 := fun m ↦ by
          by_cases hm : m = k
          · subst hm; simp
          · simp [hm]
        simp_rw [ht]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsingle]
      ring
    have h12 : (L + q ^ 2 • Matrix.vecMulVec μ (Pi.single k 1)) *
          Matrix.replicateCol (Fin 1) x_vec +
        Matrix.replicateCol (Fin 1) (-μ) * Matrix.of (fun _ _ ↦ q) = 0 := by
      ext i j
      obtain rfl : j = 0 := Fin.eq_zero j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, Matrix.replicateCol_apply, Matrix.of_apply, Pi.neg_apply,
        Fin.sum_univ_one, Matrix.zero_apply]
      have hsum1 : (∑ m : Fin p,
          (L i m + q ^ 2 * (μ i * (Pi.single k (1 : R) : Fin p → R) m)) * x_vec m) =
          (L *ᵥ x_vec) i + q ^ 2 * μ i * x_vec k := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        have ht : ∀ m : Fin p, q ^ 2 * (μ i * (Pi.single k (1 : R) : Fin p → R) m) * x_vec m =
            if m = k then q ^ 2 * μ i * x_vec k else 0 := fun m ↦ by
          by_cases hm : m = k
          · subst hm; simp
          · simp [hm]
        simp_rw [ht]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      have hxk : x_vec k = q := by simp [x_vec]
      have hLxi : (L *ᵥ x_vec) i = q * (1 - q ^ 2) * μ i := by
        simpa using congrFun hLx i
      rw [hsum1, hLxi, hxk]
      ring
    have h21 : Matrix.replicateRow (Fin 1) (-q ^ 2 • Pi.single k 1) * E +
        (1 : Matrix (Fin 1) (Fin 1) R) *
          Matrix.replicateRow (Fin 1) (fun j ↦ q ^ 2 * E k j) = 0 := by
      ext i j
      obtain rfl : i = 0 := Fin.eq_zero i
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.replicateRow_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.one_mul, Matrix.zero_apply]
      have ht : ∀ m : Fin p, (-q ^ 2 * (Pi.single k (1 : R) : Fin p → R) m) * E m j =
          if m = k then -(q ^ 2 * E k j) else 0 := fun m ↦ by
        by_cases hm : m = k
        · subst hm; simp
        · simp [hm]
      simp_rw [ht]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have h22 : Matrix.replicateRow (Fin 1) (-q ^ 2 • Pi.single k 1) *
          Matrix.replicateCol (Fin 1) x_vec +
        (1 : Matrix (Fin 1) (Fin 1) R) * Matrix.of (fun _ _ ↦ q) =
        (q * (1 - q ^ 2)) • (1 : Matrix (Fin 1) (Fin 1) R) := by
      ext i j
      obtain rfl : i = 0 := Fin.eq_zero i
      obtain rfl : j = 0 := Fin.eq_zero j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.replicateRow_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.replicateCol_apply, Matrix.one_mul, Matrix.of_apply,
        Matrix.smul_apply, Matrix.one_apply_eq]
      have ht : ∀ m : Fin p, (-q ^ 2 * (Pi.single k (1 : R) : Fin p → R) m) * x_vec m =
          if m = k then -(q ^ 2 * x_vec k) else 0 := fun m ↦ by
        by_cases hm : m = k
        · subst hm; simp
        · simp [hm]
      have hxk : x_vec k = q := by simp [x_vec]
      simp_rw [ht]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hxk]
      ring
    rw [h11, h12, h21, h22]
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, finSumFinEquiv_apply_left,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.ext_iff, Fin.val_castAdd]
    · obtain rfl : j = 0 := Fin.eq_zero j
      have hne : Fin.castAdd 1 i ≠ Fin.natAdd p (0 : Fin 1) :=
        Fin.ext_iff.not.mpr (by simp; omega)
      simp [hne]
    · obtain rfl : i = 0 := Fin.eq_zero i
      have hne : Fin.natAdd p (0 : Fin 1) ≠ Fin.castAdd 1 j :=
        Fin.ext_iff.not.mpr (by simp; omega)
      simp [hne]
    · obtain rfl : i = 0 := Fin.eq_zero i
      obtain rfl : j = 0 := Fin.eq_zero j
      simp [finSumFinEquiv_apply_right]
  have hres := congrArg (fun M ↦ M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) hsub
  simpa [Matrix.submatrix_submatrix] using hres

private lemma intPoly_X_mul_one_sub_sq_ne_zero :
    (Polynomial.X * (1 - Polynomial.X ^ 2) : ℤ[X]) ≠ 0 := by
  intro h
  have h2 := congrArg (Polynomial.eval₂ (RingHom.id ℤ) (2 : ℤ)) h
  simp at h2

private lemma qBipartiteLaplacian_mul_expBipartiteDistMatrix_intPoly :
    ∀ p : ℕ, ∀ {V : Type*} {T : SimpleGraph V},
      T.IsTree → ∀ B : StandardBipartition T p,
      qBipartiteLaplacian T B (Polynomial.X : ℤ[X]) *
        expBipartiteDistMatrix T B.l B.r (Polynomial.X : ℤ[X]) =
      ((Polynomial.X : ℤ[X]) * (1 - (Polynomial.X : ℤ[X]) ^ 2)) • 1 := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro V T hT B
    let qX : ℤ[X] := Polynomial.X
    rcases p with _ | m
    · exact absurd (B.pos_of_isTree hT) (by omega)
    · rcases m with _ | n
      · refine Matrix.ext fun i j ↦ ?_
        obtain rfl : i = 0 := Fin.eq_zero i
        obtain rfl : j = 0 := Fin.eq_zero j
        rw [Matrix.mul_apply, Fin.sum_univ_one, qBipartiteLaplacian_of_one B,
          expBipartiteDistMatrix_of_one B, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
        ring
      · obtain ⟨S, B', v', e, σ, hT', hiso⟩ := exists_p2_peel hT B (by omega : 1 ≤ n + 1)
        let T_hat := attachP2 (T.induce S) v'
        let B_hat := attachP2Bipartition B' v'
        have h_iso_eq :
            ((qBipartiteLaplacian T B qX *
                expBipartiteDistMatrix T B.l B.r qX).reindex σ.symm σ.symm) =
              qBipartiteLaplacian T_hat B_hat qX *
                expBipartiteDistMatrix T_hat B_hat.l B_hat.r qX := by
          rw [Matrix.reindex_apply, Equiv.symm_symm,
            ← Matrix.submatrix_mul_equiv (qBipartiteLaplacian T B qX)
              (expBipartiteDistMatrix T B.l B.r qX) σ σ σ]
          have hL : (qBipartiteLaplacian T B qX).submatrix σ σ =
              qBipartiteLaplacian T_hat B_hat qX := by
            have h1 : (qBipartiteLaplacian T B qX).reindex σ.symm σ.symm =
                qBipartiteLaplacian T_hat B_hat qX := by
              rw [← qBipartiteLaplacian_reindex, hiso, qBipartiteLaplacian_isoMap]
            simpa [Matrix.reindex_apply] using h1
          have hE : (expBipartiteDistMatrix T B.l B.r qX).submatrix σ σ =
              expBipartiteDistMatrix T_hat B_hat.l B_hat.r qX := by
            have h1 : (expBipartiteDistMatrix T B.l B.r qX).reindex σ.symm σ.symm =
                expBipartiteDistMatrix T (B.reindex σ).l (B.reindex σ).r qX := by
              refine Matrix.ext fun i j ↦ ?_; simp
            have h2 : expBipartiteDistMatrix T (B_hat.isoMap e).l (B_hat.isoMap e).r
                qX = expBipartiteDistMatrix T_hat B_hat.l B_hat.r qX := by
              refine Matrix.ext fun i j ↦ ?_; simp [T_hat, B_hat, e.dist_eq]
            simpa [Matrix.reindex_apply] using (h1.trans (by rw [hiso, h2]))
          rw [hL, hE]
        have h_hat : qBipartiteLaplacian T_hat B_hat qX *
            expBipartiteDistMatrix T_hat B_hat.l B_hat.r qX =
            (qX * (1 - qX ^ 2)) • 1 := by
          dsimp only [T_hat, B_hat]
          rcases B'.mem_or_mem v' with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact qBipartiteLaplacian_mul_expBipartiteDistMatrix_attachP2_l hT' B' qX k
              (ih (n + 1) (by omega) hT' B')
              (fun hT₁ B₁ _ ↦ ih _ (by omega) hT₁ B₁)
          · have h_swap := qBipartiteLaplacian_mul_expBipartiteDistMatrix_attachP2_l
              hT' B'.swap qX k
              (ih (n + 1) (by omega) hT' B'.swap)
              (fun hT₁ B₁ _ ↦ ih _ (by omega) hT₁ B₁)
            have h_tr := congrArg Matrix.transpose h_swap
            rw [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one,
              expBipartiteDistMatrix_transpose, StandardBipartition.swap_l,
              ← attachP2Bipartition_swap, qBipartiteLaplacian_swap, Matrix.transpose_transpose]
              at h_tr
            have hE_sw : expBipartiteDistMatrix (attachP2 (T.induce S) (B'.r k))
                (attachP2Bipartition B' (B'.r k)).swap.r
                (attachP2Bipartition B' (B'.r k)).swap.l qX =
                expBipartiteDistMatrix (attachP2 (T.induce S) (B'.r k))
                  (attachP2Bipartition B' (B'.r k)).l
                  (attachP2Bipartition B' (B'.r k)).r qX := by
              ext i j
              simp only [expBipartiteDistMatrix_apply, StandardBipartition.swap_r,
                StandardBipartition.swap_l]
            rw [hE_sw] at h_tr
            let K := FractionRing (ℤ[X])
            let ι : ℤ[X] →+* K := algebraMap (ℤ[X]) K
            let s : ℤ[X] := qX * (1 - qX ^ 2)
            have hs_ne : ι s ≠ 0 := fun h0 ↦
              intPoly_X_mul_one_sub_sq_ne_zero
                (IsFractionRing.injective (ℤ[X]) K (h0.trans (map_zero ι).symm))
            let L_m := qBipartiteLaplacian (attachP2 (T.induce S) (B'.r k))
              (attachP2Bipartition B' (B'.r k)) qX
            let E_m := expBipartiteDistMatrix (attachP2 (T.induce S) (B'.r k))
              (attachP2Bipartition B' (B'.r k)).l (attachP2Bipartition B' (B'.r k)).r qX
            have hK1 : ((ι s)⁻¹ • ι.mapMatrix E_m) * ι.mapMatrix L_m = 1 := by
              have hmap : ι.mapMatrix E_m * ι.mapMatrix L_m = ι s • 1 := by
                have h0 := congrArg ι.mapMatrix h_tr
                rw [map_mul] at h0
                refine h0.trans ?_
                refine Matrix.ext fun i j ↦ ?_
                by_cases hij : i = j <;> simp [RingHom.mapMatrix_apply, hij, s]
              rw [Matrix.smul_mul, hmap, smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
            have hK2 : ι.mapMatrix L_m * ((ι s)⁻¹ • ι.mapMatrix E_m) = 1 :=
              (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin (n + 2)))).mp hK1
            have hK3 : ι.mapMatrix (L_m * E_m) = ι.mapMatrix (s • 1) := by
              have hsc := congrArg ((ι s) • ·) hK2
              rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs_ne, one_smul] at hsc
              rw [map_mul, hsc]
              refine Matrix.ext fun i j ↦ ?_
              by_cases hij : i = j <;> simp [RingHom.mapMatrix_apply, hij, s]
            refine Matrix.ext fun i j ↦ ?_
            exact IsFractionRing.injective (ℤ[X]) K
              (congrFun (congrFun hK3 i) j)
        have hres := congrArg (Matrix.reindex σ σ) (h_iso_eq.trans h_hat)
        simpa [Matrix.reindex_apply, Matrix.submatrix_submatrix, Matrix.submatrix_smul] using hres

/-- **Product formula (`L_q * E_q = q(1 - q²) I`)**: over any commutative ring `R`, for any
finite tree `T` with a standard bipartition `B`,
`qBipartiteLaplacian T B q * expBipartiteDistMatrix T B.l B.r q = (q * (1 - q ^ 2)) • 1`. -/
theorem qBipartiteLaplacian_mul_expBipartiteDistMatrix {V R : Type*} [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) :
    qBipartiteLaplacian T B q * expBipartiteDistMatrix T B.l B.r q = (q * (1 - q ^ 2)) • 1 := by
  let φ : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) q
  have hφX : φ Polynomial.X = q := by
    simp [φ, Polynomial.coe_eval₂RingHom]
  have h := congrArg φ.mapMatrix (qBipartiteLaplacian_mul_expBipartiteDistMatrix_intPoly p hT B)
  rw [map_mul, mapMatrix_qBipartiteLaplacian, mapMatrix_expBipartiteDistMatrix, hφX] at h
  refine h.trans ?_
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j <;> simp [RingHom.mapMatrix_apply, hij, hφX]

/-- **Commuted product formula (`E_q * L_q = q(1 - q²) I`)**: over any commutative ring `R`, for
any finite tree `T` with a standard bipartition `B`,
`expBipartiteDistMatrix T B.l B.r q * qBipartiteLaplacian T B q = (q * (1 - q ^ 2)) • 1`. -/
theorem expBipartiteDistMatrix_mul_qBipartiteLaplacian {V R : Type*} [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) :
    expBipartiteDistMatrix T B.l B.r q * qBipartiteLaplacian T B q = (q * (1 - q ^ 2)) • 1 := by
  have h := congrArg Matrix.transpose (qBipartiteLaplacian_mul_expBipartiteDistMatrix hT B.swap q)
  have hE : expBipartiteDistMatrix T B.swap.r B.swap.l q =
      expBipartiteDistMatrix T B.l B.r q := by
    ext i j; simp
  rwa [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one,
    expBipartiteDistMatrix_transpose, hE, qBipartiteLaplacian_swap,
    Matrix.transpose_transpose] at h

/-- **Trunk difference Laplacian identity (`eq3`)**: unconditional evaluation of
`qBipartiteLaplacian T B q *ᵥ expColDiff T S₁ B₁ k₁ σ q`. -/
theorem qBipartiteLaplacian_mulVec_trunk_expDiff {V R : Type*} [CommRing R] {p p₁ p₂ : ℕ}
    {T : SimpleGraph V} {S₁ : Set V} (hT₁ : (T.induce S₁).IsTree)
    (B : StandardBipartition T p) (k : Fin p)
    (B₁ : StandardBipartition (T.induce S₁) p₁) (k₁ : Fin p₁) (σ : Fin p₁ ⊕ Fin p₂ ≃ Fin p)
    (q : R) (hσk : σ (.inl k₁) = k)
    (hdeg₁ : ((T.induce S₁).neighborSet (B₁.l k₁)).ncard = 1)
    (hμ : qSignedDegVec T B q (B.l k) ∘ σ =
      Sum.elim (qSignedDegVec (T.induce S₁) B₁ q (B₁.l k₁)) (fun _ : Fin p₂ ↦ (0 : R)))
    (hL_top : ((qBipartiteLaplacian T B q).submatrix σ σ).submatrix Sum.inl Sum.inl =
      qBipartiteLaplacian (T.induce S₁) B₁ q +
        (((T.neighborSet (B.l k)).ncard - 1 : ℕ) * q ^ 2) •
          Matrix.vecMulVec (qSignedDegVec (T.induce S₁) B₁ q (B₁.l k₁)) (Pi.single k₁ 1))
    (hL_bot : ∀ (j : Fin p₂) (i : Fin p₁), i ≠ k₁ →
      (qBipartiteLaplacian T B q).submatrix σ σ (.inr j) (.inl i) = 0) :
    qBipartiteLaplacian T B q *ᵥ expColDiff T S₁ B₁ k₁ σ q =
      q • (Pi.single k 1 - qSignedDegVec T B q (B.l k)) :=
  qBipartiteLaplacian_mulVec_trunk_expDiff_of_ih B k B₁ k₁ σ q hσk hdeg₁ hμ hL_top hL_bot
    (qBipartiteLaplacian_mul_expBipartiteDistMatrix hT₁ B₁ q)

/-- **Attached-column eigenvector identity (`eq1`)**:
`qBipartiteLaplacian T B q *ᵥ (fun i ↦ q ^ (T.dist (B.l i) (B.l k) + 1)) =
  (q * (1 - q ^ 2)) • qSignedDegVec T B q (B.l k)`. -/
theorem qBipartiteLaplacian_mulVec_expCol_l {V R : Type*} [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (k : Fin p) :
    qBipartiteLaplacian T B q *ᵥ (fun i ↦ q ^ (T.dist (B.l i) (B.l k) + 1)) =
      (q * (1 - q ^ 2)) • qSignedDegVec T B q (B.l k) :=
  qBipartiteLaplacian_mulVec_expCol_l_of_ih hT B q k
    (qBipartiteLaplacian_mul_expBipartiteDistMatrix hT B q)
    (fun hT₁ B₁ _ ↦ qBipartiteLaplacian_mul_expBipartiteDistMatrix hT₁ B₁ q)

/-- **Inverse formula over a commutative ring**: whenever `q * (1 - q ^ 2)` is a unit in `R`,
`(expBipartiteDistMatrix T B.l B.r q)⁻¹ =
  Ring.inverse (q * (1 - q ^ 2)) • qBipartiteLaplacian T B q`. -/
theorem inv_expBipartiteDistMatrix_of_isUnit {V R : Type*} [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) {q : R}
    (hq : IsUnit (q * (1 - q ^ 2))) :
    (expBipartiteDistMatrix T B.l B.r q)⁻¹ =
      Ring.inverse (q * (1 - q ^ 2)) • qBipartiteLaplacian T B q := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, qBipartiteLaplacian_mul_expBipartiteDistMatrix hT B q, smul_smul,
    Ring.inverse_mul_cancel _ hq, one_smul]

/-- **Inverse of the exponential bipartite distance matrix**: over any field `K` with
`q ≠ 0, ±1`, `(expBipartiteDistMatrix T B.l B.r q)⁻¹ =
  (q * (1 - q ^ 2))⁻¹ • qBipartiteLaplacian T B q`. -/
theorem inv_expBipartiteDistMatrix {V K : Type*} [Field K] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) {q : K}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) :
    (expBipartiteDistMatrix T B.l B.r q)⁻¹ =
      (q * (1 - q ^ 2))⁻¹ • qBipartiteLaplacian T B q := by
  have h1mq2 : 1 - q ^ 2 ≠ 0 := by
    rw [show (1 - q ^ 2 : K) = (1 - q) * (1 + q) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hq1.symm)
      (fun h ↦ hqm1 (eq_neg_of_add_eq_zero_right h))
  have hne : q * (1 - q ^ 2) ≠ 0 := mul_ne_zero hq0 h1mq2
  simpa [Ring.inverse_eq_inv] using inv_expBipartiteDistMatrix_of_isUnit hT B hne.isUnit

/-- Over any field `K` with `q ≠ 0, ±1`, `expBipartiteDistMatrix T B.l B.r q` is a unit. -/
theorem isUnit_expBipartiteDistMatrix {V K : Type*} [Field K] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) {q : K}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) :
    IsUnit (expBipartiteDistMatrix T B.l B.r q) := by
  have h1mq2 : 1 - q ^ 2 ≠ 0 := by
    rw [show (1 - q ^ 2 : K) = (1 - q) * (1 + q) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hq1.symm)
      (fun h ↦ hqm1 (eq_neg_of_add_eq_zero_right h))
  have hne : q * (1 - q ^ 2) ≠ 0 := mul_ne_zero hq0 h1mq2
  refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
  rw [det_expBipartiteDistMatrix hT B q]
  exact (mul_ne_zero (pow_ne_zero p hq0) (pow_ne_zero (p - 1) h1mq2)).isUnit

end ProductAndInverse

end Papers.arxiv_2309_10320
