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
public import Papers.arxiv_2309_10320.QBipartiteProps
public import Papers.arxiv_2309_10320.QBipartiteDist

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# $q$-Bipartite Distance Index, Determinant, and Inverse Formulae

This module formalizes the $q$-bipartite distance index, the signed determinant formula, and the
inverse theorems for the $q$-bipartite distance matrix and its `q = 1` specialization in Jana
(arXiv:2309.10320):

1. The $q$-bipartite distance index `qBipartiteDistIndexPoly` / `qBipartiteDistIndex` and
   `bipartiteDistIndex`:
   - Theorem `th: main-result-Btau-bd` (a)--(b): `qBipartiteDistMatrix_mulVec_qTauRight`,
     `qTauLeft_vecMul_qBipartiteDistMatrix`, and `qBipartiteDistIndex_attachP2`.
   - Repaired determinant identity (`det_qBipartiteDistMatrix`):
     `(-1) ^ (p - 1) * det B_q(T) = q ^ (p - 1) * (1 + q) ^ (p - 1) * bd_q(T)`.
   - Case-1 counterexample on `pathGraph 4` (`not_det_qBipartiteDistMatrix_unsigned`) refuting the
     unsigned printed formula at `inverse-q-bd-matrix.tex:351`.
2. Inverse formula for `qBipartiteDistMatrix` (`inv_qBipartiteDistMatrix`, Section 5) and its
   `q = 1` specialization (`odd_bipartiteDistIndex`, `bipartiteDistIndex_ne_zero`,
   `det_bipartiteDistMatrix`, `inv_bipartiteDistMatrix`, Theorem `th: inverse of B`).
-/

public section

namespace Papers.arxiv_2309_10320

open SimpleGraph Matrix
open scoped Polynomial

/-! ### 1. $q$-Bipartite Distance Index, Determinant, and `th: main-result-Btau-bd` -/

section DistIndexAndDeterminant

private noncomputable def bdTauPoly {V : Type*} [Fintype V] (T : SimpleGraph V) {p : ℕ}
    (B : StandardBipartition T p) : ℤ[X] :=
  (Polynomial.X - ∑ i : Fin p, qTauRight T B Polynomial.X i) /ₘ (Polynomial.X - 1)

private lemma one_sub_X_sq_ne_zero : (1 - Polynomial.X ^ 2 : ℤ[X]) ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  simp at h0

private lemma monic_X_sub_one_int : (Polynomial.X - 1 : ℤ[X]).Monic := by
  simpa using Polynomial.monic_X_sub_C (1 : ℤ)

private lemma monic_X_mul_one_add_X_pow_int (k : ℕ) :
    ((Polynomial.X * (1 + Polynomial.X) : ℤ[X]) ^ k).Monic := by
  have h1 : (1 + Polynomial.X : ℤ[X]).Monic := by
    rw [add_comm]
    simpa using Polynomial.monic_X_add_C (1 : ℤ)
  exact (Polynomial.monic_X.mul h1).pow k

private lemma sum_qTauRight_attachP2_l {V R : Type*} [Fintype V] [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (k : Fin p) :
    ∑ i : Fin (p + 1), qTauRight (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)) q i =
      (∑ i : Fin p, qTauRight T B q i) +
        (1 - q ^ 2) * (1 + (diffVal T B.matching (B.l k) : R)) := by
  rw [qTauRight_attachP2_l hT B q k, Fin.sum_univ_castSucc]
  simp only [Pi.sub_apply, Fin.snoc_castSucc, Fin.snoc_last, sub_zero,
    Finset.sum_sub_distrib, sum_qSignedDegVec hT B q (B.l k)]
  ring

private lemma sum_qTauRight_attachP2_r {V R : Type*} [Fintype V] [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (k : Fin p) :
    ∑ i : Fin (p + 1), qTauRight (attachP2 T (B.r k)) (attachP2Bipartition B (B.r k)) q i =
      (∑ i : Fin p, qTauRight T B q i) +
        (1 - q ^ 2) * (1 + (diffVal T B.matching (B.r k) : R)) := by
  rw [qTauRight_attachP2_r hT B q k, Fin.sum_univ_castSucc]
  simp only [Pi.sub_apply, Pi.smul_apply, Fin.snoc_castSucc, Fin.snoc_last, smul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
  ring

private lemma bdTauPoly_of_one {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (B : StandardBipartition T 1) : bdTauPoly T B = 1 := by
  rw [bdTauPoly, Fin.sum_univ_one, qTauRight_of_one hT B (Polynomial.X : ℤ[X])]
  conv_lhs => arg 1; rw [← one_mul (Polynomial.X - 1 : ℤ[X]), mul_comm]
  exact Polynomial.mul_divByMonic_cancel_left 1 monic_X_sub_one_int

private lemma sum_qTauRight_eq_bdTauPoly :
    ∀ p : ℕ, ∀ {V : Type*} [Fintype V] {T : SimpleGraph V},
      T.IsTree → ∀ B : StandardBipartition T p,
      ∑ i : Fin p, qTauRight T B (Polynomial.X : ℤ[X]) i =
        Polynomial.X - (Polynomial.X - 1) * bdTauPoly T B := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro V _ T hT B
    let qX : ℤ[X] := Polynomial.X
    rcases p with _ | m
    · exact absurd (B.pos_of_isTree hT) (by omega)
    · rcases m with _ | n
      · rw [Fin.sum_univ_one, qTauRight_of_one hT B qX, bdTauPoly_of_one hT B]
        ring
      · obtain ⟨S, B', v', e, σ, hT', hiso⟩ := exists_p2_peel hT B (by omega : 1 ≤ n + 1)
        have := Fintype.ofEquiv _ B'.equiv
        let T_hat := attachP2 (T.induce S) v'
        let B_hat := attachP2Bipartition B' v'
        have hsum_eq : (∑ i : Fin (n + 2), qTauRight T B qX i) =
            ∑ i : Fin (n + 2), qTauRight T_hat B_hat qX i := by
          calc
            ∑ i : Fin (n + 2), qTauRight T B qX i
                = ∑ i : Fin (n + 2), qTauRight T (B.reindex σ) qX i := by
                  rw [qTauRight_reindex]
                  exact (Equiv.sum_comp σ fun i ↦ qTauRight T B qX i).symm
            _ = ∑ i : Fin (n + 2), qTauRight T (B_hat.isoMap e) qX i := by rw [hiso]
            _ = ∑ i : Fin (n + 2), qTauRight T_hat B_hat qX i := by
                  dsimp only [T_hat, B_hat]; rw [qTauRight_isoMap]
        have hhat_sum : (∑ i : Fin (n + 2), qTauRight T_hat B_hat qX i) =
            (∑ i : Fin (n + 1), qTauRight (T.induce S) B' qX i) +
              (1 - qX ^ 2) * (1 + (diffVal (T.induce S) B'.matching v' : ℤ[X])) := by
          dsimp only [T_hat, B_hat]
          rcases B'.mem_or_mem v' with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact sum_qTauRight_attachP2_l hT' B' qX k
          · exact sum_qTauRight_attachP2_r hT' B' qX k
        have ih' := ih (n + 1) (by omega) hT' B'
        have hdiv : qX - ∑ i : Fin (n + 2), qTauRight T B qX i =
            (qX - 1) *
              (bdTauPoly (T.induce S) B' +
                (1 + qX) * (1 + (diffVal (T.induce S) B'.matching v' : ℤ[X]))) := by
          rw [hsum_eq, hhat_sum, ih']
          ring
        have hbd : bdTauPoly T B =
            bdTauPoly (T.induce S) B' +
              (1 + qX) * (1 + (diffVal (T.induce S) B'.matching v' : ℤ[X])) := by
          rw [bdTauPoly, hdiv, Polynomial.mul_divByMonic_cancel_left _ monic_X_sub_one_int]
        rw [hbd, ← hdiv]
        ring

private lemma bdTauPoly_attachP2 {V : Type*} [Fintype V] {p : ℕ} {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T p) (v : V) :
    bdTauPoly (attachP2 T v) (attachP2Bipartition B v) =
      bdTauPoly T B + (1 + Polynomial.X) * (1 + (diffVal T B.matching v : ℤ[X])) := by
  let qX : ℤ[X] := Polynomial.X
  have hhat_isTree := attachP2_isTree hT v
  have h1 := sum_qTauRight_eq_bdTauPoly (p + 1) hhat_isTree (attachP2Bipartition B v)
  have h2 := sum_qTauRight_eq_bdTauPoly p hT B
  have hsum : (∑ i : Fin (p + 1),
        qTauRight (attachP2 T v) (attachP2Bipartition B v) qX i) =
      (∑ i : Fin p, qTauRight T B qX i) +
        (1 - qX ^ 2) * (1 + (diffVal T B.matching v : ℤ[X])) := by
    rcases B.mem_or_mem v with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact sum_qTauRight_attachP2_l hT B qX k
    · exact sum_qTauRight_attachP2_r hT B qX k
  have hdiv : qX -
      ∑ i : Fin (p + 1), qTauRight (attachP2 T v) (attachP2Bipartition B v) qX i =
      (qX - 1) *
        (bdTauPoly T B + (1 + qX) * (1 + (diffVal T B.matching v : ℤ[X]))) := by
    rw [hsum, h2]
    ring
  rw [bdTauPoly, hdiv, Polynomial.mul_divByMonic_cancel_left _ monic_X_sub_one_int]

private lemma sum_qTauLeft_eq_sum_qTauRight_intPoly {V : Type*} [Fintype V] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) :
    ∑ i : Fin p, qTauLeft T B (Polynomial.X : ℤ[X]) i =
      ∑ i : Fin p, qTauRight T B (Polynomial.X : ℤ[X]) i := by
  let qX : ℤ[X] := Polynomial.X
  have h1 := qBipartiteLaplacian_mulVec_one hT B qX
  have h2 := qBipartiteLaplacian_vecMul_one hT B qX
  have hdot : (fun _ : Fin p ↦ (1 : ℤ[X])) ⬝ᵥ (qBipartiteLaplacian T B qX *ᵥ
        (fun _ ↦ 1)) =
      ((fun _ : Fin p ↦ (1 : ℤ[X])) ᵥ* qBipartiteLaplacian T B qX) ⬝ᵥ
        (fun _ ↦ 1) :=
    Matrix.dotProduct_mulVec _ _ _
  rw [h1, h2] at hdot
  have hmul : (1 - qX ^ 2) * ∑ i : Fin p, qTauRight T B qX i =
      (1 - qX ^ 2) * ∑ i : Fin p, qTauLeft T B qX i := by
    simpa [dotProduct, Finset.mul_sum] using hdot
  exact (mul_left_cancel₀ one_sub_X_sq_ne_zero hmul).symm

private lemma bdTauPoly_swap {V : Type*} [Fintype V] {p : ℕ} {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T p) : bdTauPoly T B.swap = bdTauPoly T B := by
  simp only [bdTauPoly, qTauRight_swap, sum_qTauLeft_eq_sum_qTauRight_intPoly hT B]

private lemma det_smul_one_eq_pow {R : Type*} [CommRing R] (n : ℕ) (c : R) :
    (c • (1 : Matrix (Fin n) (Fin n) R)).det = c ^ n := by
  rw [Matrix.smul_one_eq_diagonal, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin]

private lemma det_fromBlocks_zero₁₂_eq {R : Type*} [CommRing R] {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m m R) (C : Matrix n m R)
    (D : Matrix n n R) : (Matrix.fromBlocks A 0 C D).det = A.det * D.det := by
  rw [← Matrix.det_transpose, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose, Matrix.det_transpose]

private lemma det_qBipartiteDistMatrix_attachP2_l_bdTauPoly {V : Type*} [Fintype V] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (k : Fin p) :
    (-1 : ℤ[X]) ^ p *
        (qBipartiteDistMatrix (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)).l
          (attachP2Bipartition B (B.l k)).r Polynomial.X).det =
      (Polynomial.X * (1 + Polynomial.X)) ^ p *
        bdTauPoly (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)) := by
  let q : ℤ[X] := Polynomial.X
  let L := qBipartiteLaplacian T B q
  let Bq := qBipartiteDistMatrix T B.l B.r q
  let τr := qTauRight T B q
  let μ := qSignedDegVec T B q (B.l k)
  let x_vec : Fin p → ℤ[X] := fun i ↦ qBracket q (T.dist (B.l i) (B.l k) + 1)
  let ones : Fin p → ℤ[X] := fun _ ↦ 1
  let T_hat := attachP2 T (B.l k)
  let B_hat := attachP2Bipartition B (B.l k)
  let M := (qBipartiteDistMatrix T_hat B_hat.l B_hat.r q).submatrix
    finSumFinEquiv finSumFinEquiv
  let M₁ := M.updateRow (.inr (0 : Fin 1)) (M (.inr 0) + (-q ^ 2) • M (.inl k))
  have hdetM : M.det = (qBipartiteDistMatrix T_hat B_hat.l B_hat.r q).det :=
    Matrix.det_submatrix_equiv_self finSumFinEquiv _
  have hdetM₁ : M₁.det = M.det := Matrix.det_updateRow_add_smul_self M (by simp) (-q ^ 2)
  have hM : M = Matrix.fromBlocks Bq (Matrix.replicateCol (Fin 1) x_vec)
      (Matrix.replicateRow (Fin 1) fun j ↦ (1 + q) + q ^ 2 * Bq k j)
      (Matrix.of fun _ _ ↦ 1) := qBipartiteDistMatrix_attachP2_l hT B q k
  have hM₁ : M₁ = Matrix.fromBlocks Bq (Matrix.replicateCol (Fin 1) x_vec)
      (Matrix.replicateRow (Fin 1) ((1 + q) • ones))
      (Matrix.of fun _ _ ↦ 1 - q ^ 2) := by
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j
    · simp [M₁, hM]
    · simp [M₁, hM]
    · obtain rfl : i = 0 := Fin.eq_zero i
      simp only [M₁, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hM,
        Matrix.fromBlocks_apply₂₁, Matrix.replicateRow_apply, Matrix.fromBlocks_apply₁₁, ones]
      ring
    · obtain rfl : i = 0 := Fin.eq_zero i
      obtain rfl : j = 0 := Fin.eq_zero j
      simp only [M₁, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hM,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.replicateCol_apply, x_vec, SimpleGraph.dist_self, zero_add, qBracket_one]
      ring
  let D : Matrix (Fin p ⊕ Fin 1) (Fin p ⊕ Fin 1) ℤ[X] :=
    Matrix.fromBlocks (-L) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℤ[X])
  let U : Matrix (Fin p ⊕ Fin 1) (Fin p ⊕ Fin 1) ℤ[X] :=
    Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℤ[X]) (Matrix.replicateCol (Fin 1) τr) 0 1
  let V_mat : Matrix (Fin p ⊕ Fin 1) (Fin p ⊕ Fin 1) ℤ[X] :=
    Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℤ[X]) 0 (Matrix.replicateRow (Fin 1) (-ones))
      (Matrix.of fun _ _ ↦ q)
  have hD_det : D.det = (-1 : ℤ[X]) ^ p * (1 - q ^ 2) := by
    dsimp only [D]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg, Fintype.card_fin,
      det_qBipartiteLaplacian hT B q, Matrix.det_one, mul_one]
  have hU_det : U.det = 1 := by
    dsimp only [U]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hV_det : V_mat.det = q := by
    dsimp only [V_mat]
    rw [det_fromBlocks_zero₁₂_eq, Matrix.det_one, one_mul]
    exact Matrix.det_unique _
  have h11 : (-L) * Bq = (q * (1 + q)) • 1 - (1 + q) • Matrix.vecMulVec τr ones := by
    have h111 : -(L * Bq) + (1 + q) • Matrix.vecMulVec τr ones = (q * (1 + q)) • 1 :=
      neg_qBipartiteLaplacian_mul_qBipartiteDistMatrix_add hT B q
    rw [Matrix.neg_mul, ← h111]
    abel
  have h12 : (-L) * Matrix.replicateCol (Fin 1) x_vec =
      Matrix.replicateCol (Fin 1) (-(1 + q) • τr + (q * (1 + q)) • μ) := by
    have hLx : L *ᵥ x_vec = (1 + q) • τr - (q * (1 + q)) • μ :=
      qBipartiteLaplacian_mulVec_qDistCol_l hT B q k
    refine Matrix.ext fun i j ↦ ?_
    obtain rfl : j = 0 := Fin.eq_zero j
    have hLx_i : (L *ᵥ x_vec) i = (1 + q) * τr i - (q * (1 + q)) * μ i := by
      simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using congrFun hLx i
    have hsum : (∑ m : Fin p, (-L) i m * x_vec m) = -(L *ᵥ x_vec) i := by
      simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
    simp only [Matrix.mul_apply, Matrix.replicateCol_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [hsum, hLx_i]
    ring
  have hP : D * M₁ = Matrix.fromBlocks ((q * (1 + q)) • 1 - (1 + q) • Matrix.vecMulVec τr ones)
      (Matrix.replicateCol (Fin 1) (-(1 + q) • τr + (q * (1 + q)) • μ))
      (Matrix.replicateRow (Fin 1) ((1 + q) • ones)) (Matrix.of fun _ _ ↦ 1 - q ^ 2) := by
    rw [hM₁]
    dsimp only [D]
    simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add,
      h11, h12]
  have hU_11 : ((q * (1 + q)) • 1 - (1 + q) • Matrix.vecMulVec τr ones) +
      Matrix.replicateCol (Fin 1) τr * Matrix.replicateRow (Fin 1) ((1 + q) • ones) =
      (q * (1 + q)) • 1 := by
    refine Matrix.ext fun i j ↦ ?_
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hU_12 : Matrix.replicateCol (Fin 1) (-(1 + q) • τr + (q * (1 + q)) • μ) +
      Matrix.replicateCol (Fin 1) τr * (Matrix.of fun (_ _ : Fin 1) ↦ 1 - q ^ 2) =
      Matrix.replicateCol (Fin 1) ((q * (1 + q)) • (μ - τr)) := by
    refine Matrix.ext fun i j ↦ ?_
    obtain rfl : j = 0 := Fin.eq_zero j
    simp [Matrix.mul_apply]
    ring
  have hQ : U * (D * M₁) = Matrix.fromBlocks ((q * (1 + q)) • (1 : Matrix (Fin p) (Fin p) ℤ[X]))
      (Matrix.replicateCol (Fin 1) ((q * (1 + q)) • (μ - τr)))
      (Matrix.replicateRow (Fin 1) ((1 + q) • ones)) (Matrix.of fun _ _ ↦ 1 - q ^ 2) := by
    rw [hP]
    dsimp only [U]
    simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, zero_add, hU_11, hU_12]
  have hV_21 : Matrix.replicateRow (Fin 1) (-ones) *
        ((q * (1 + q)) • (1 : Matrix (Fin p) (Fin p) ℤ[X])) +
      (Matrix.of fun _ _ ↦ q) * Matrix.replicateRow (Fin 1) ((1 + q) • ones) = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    obtain rfl : i = 0 := Fin.eq_zero i
    simp [Matrix.mul_apply, ones]
    ring
  let d_val : ℤ[X] := (q * (1 - q ^ 2)) * bdTauPoly T_hat B_hat
  have hV_22 : Matrix.replicateRow (Fin 1) (-ones) *
        Matrix.replicateCol (Fin 1) ((q * (1 + q)) • (μ - τr)) +
      (Matrix.of fun _ _ ↦ q) * (Matrix.of fun _ _ ↦ 1 - q ^ 2) =
      Matrix.of fun _ _ ↦ d_val := by
    have hsum_τ : ∑ i : Fin p, τr i = q - (q - 1) * bdTauPoly T B :=
      sum_qTauRight_eq_bdTauPoly p hT B
    have hsum_μ : ∑ i : Fin p, μ i =
        ((diffVal T B.matching (B.l k) : ℤ[X]) + 1) * q ^ 2 -
          (diffVal T B.matching (B.l k) : ℤ[X]) :=
      sum_qSignedDegVec hT B q (B.l k)
    refine Matrix.ext fun i j ↦ ?_
    obtain rfl : i = 0 := Fin.eq_zero i
    obtain rfl : j = 0 := Fin.eq_zero j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.replicateRow_apply,
      Matrix.replicateCol_apply, Matrix.of_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply,
      Fin.sum_univ_one, ones, smul_eq_mul, neg_mul, Finset.sum_neg_distrib, one_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_μ, hsum_τ]
    dsimp only [d_val, T_hat, B_hat]
    rw [bdTauPoly_attachP2 hT B (B.l k)]
    ring
  have hVQ : V_mat * (U * (D * M₁)) = Matrix.fromBlocks
      ((q * (1 + q)) • (1 : Matrix (Fin p) (Fin p) ℤ[X]))
      (Matrix.replicateCol (Fin 1) ((q * (1 + q)) • (μ - τr)))
      0 (Matrix.of fun _ _ ↦ d_val) := by
    rw [hQ]
    dsimp only [V_mat]
    simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero, hV_21, hV_22]
  have hdet_eq := congrArg Matrix.det hVQ
  simp only [Matrix.det_mul, hV_det, hU_det, hD_det, one_mul,
    hdetM₁, hdetM, Matrix.det_fromBlocks_zero₂₁, det_smul_one_eq_pow] at hdet_eq
  have hdet_1 : (Matrix.of fun (_ _ : Fin 1) ↦ d_val).det = d_val := Matrix.det_unique _
  rw [hdet_1] at hdet_eq
  have hne : q * (1 - q ^ 2) ≠ 0 := by
    intro h0
    have h2 := congrArg (Polynomial.eval 2) h0
    simp [q] at h2
  have hsimp : q * (1 - q ^ 2) * ((-1 : ℤ[X]) ^ p *
      (qBipartiteDistMatrix T_hat B_hat.l B_hat.r q).det) =
      q * (1 - q ^ 2) * ((q * (1 + q)) ^ p * bdTauPoly T_hat B_hat) := by
    calc
      q * (1 - q ^ 2) * ((-1 : ℤ[X]) ^ p *
          (qBipartiteDistMatrix T_hat B_hat.l B_hat.r q).det)
          = q * ((-1 : ℤ[X]) ^ p * (1 - q ^ 2) *
            (qBipartiteDistMatrix T_hat B_hat.l B_hat.r q).det) := by ring
      _ = (q * (1 + q)) ^ p * d_val := hdet_eq
      _ = q * (1 - q ^ 2) * ((q * (1 + q)) ^ p * bdTauPoly T_hat B_hat) := by
        dsimp only [d_val]; ring
  exact mul_left_cancel₀ hne hsimp

private lemma det_qBipartiteDistMatrix_eq_bdTauPoly {V : Type*} [Fintype V] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) :
    (-1 : ℤ[X]) ^ (p - 1) * (qBipartiteDistMatrix T B.l B.r Polynomial.X).det =
      (Polynomial.X * (1 + Polynomial.X)) ^ (p - 1) * bdTauPoly T B := by
  let qX : ℤ[X] := Polynomial.X
  rcases p with _ | m
  · exact absurd (B.pos_of_isTree hT) (by omega)
  · rcases m with _ | n
    · rw [Nat.add_sub_cancel, pow_zero, pow_zero, one_mul, one_mul,
        Matrix.det_eq_elem_of_card_eq_one (Fintype.card_fin 1) 0,
        qBipartiteDistMatrix_of_one B, bdTauPoly_of_one hT B]
    · obtain ⟨S, B', v', e, σ, hT', hiso⟩ := exists_p2_peel hT B (by omega : 1 ≤ n + 1)
      have := Fintype.ofEquiv _ B'.equiv
      let T_hat := attachP2 (T.induce S) v'
      let B_hat := attachP2Bipartition B' v'
      have hdet_eq : (qBipartiteDistMatrix T B.l B.r qX).det =
          (qBipartiteDistMatrix T_hat B_hat.l B_hat.r qX).det := by
        have h1 : (qBipartiteDistMatrix T B.l B.r qX).reindex σ.symm σ.symm =
            qBipartiteDistMatrix T (B.reindex σ).l (B.reindex σ).r qX := by
          refine Matrix.ext fun i j ↦ ?_; simp
        have h2 : qBipartiteDistMatrix T (B_hat.isoMap e).l (B_hat.isoMap e).r qX =
            qBipartiteDistMatrix T_hat B_hat.l B_hat.r qX := by
          refine Matrix.ext fun i j ↦ ?_; simp [T_hat, B_hat, e.dist_eq]
        rw [← Matrix.det_reindex_self σ.symm, h1, hiso, h2]
      have hbd_eq : bdTauPoly T B = bdTauPoly T_hat B_hat := by
        have hsum_eq : (∑ i : Fin (n + 2), qTauRight T B qX i) =
            ∑ i : Fin (n + 2), qTauRight T_hat B_hat qX i := by
          calc
            ∑ i : Fin (n + 2), qTauRight T B qX i
                = ∑ i : Fin (n + 2), qTauRight T (B.reindex σ) qX i := by
                  rw [qTauRight_reindex]
                  exact (Equiv.sum_comp σ fun i ↦ qTauRight T B qX i).symm
            _ = ∑ i : Fin (n + 2), qTauRight T (B_hat.isoMap e) qX i := by rw [hiso]
            _ = ∑ i : Fin (n + 2), qTauRight T_hat B_hat qX i := by
                  dsimp only [T_hat, B_hat]; rw [qTauRight_isoMap]
        simp only [bdTauPoly, qX, hsum_eq]
      rw [hdet_eq, hbd_eq, Nat.add_sub_cancel]
      dsimp only [T_hat, B_hat]
      rcases B'.mem_or_mem v' with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact det_qBipartiteDistMatrix_attachP2_l_bdTauPoly hT' B' k
      · have htr : (qBipartiteDistMatrix (attachP2 (T.induce S) (B'.r k))
            (attachP2Bipartition B' (B'.r k)).l
            (attachP2Bipartition B' (B'.r k)).r qX).det =
            (qBipartiteDistMatrix (attachP2 (T.induce S) (B'.swap.l k))
              (attachP2Bipartition B'.swap (B'.swap.l k)).l
              (attachP2Bipartition B'.swap (B'.swap.l k)).r qX).det := by
          rw [← Matrix.det_transpose, qBipartiteDistMatrix_transpose, StandardBipartition.swap_l,
            ← attachP2Bipartition_swap]
          congr 1
          refine Matrix.ext fun i j ↦ ?_
          simp only [qBipartiteDistMatrix_apply, StandardBipartition.swap_r,
            StandardBipartition.swap_l, SimpleGraph.dist_comm]
        have hbd_sw : bdTauPoly (attachP2 (T.induce S) (B'.r k))
            (attachP2Bipartition B' (B'.r k)) =
            bdTauPoly (attachP2 (T.induce S) (B'.swap.l k))
              (attachP2Bipartition B'.swap (B'.swap.l k)) := by
          have h1 := congrArg (bdTauPoly (attachP2 (T.induce S) (B'.r k)))
            (attachP2Bipartition_swap B' (B'.r k))
          rw [bdTauPoly_swap (attachP2_isTree hT' (B'.r k))] at h1
          rw [StandardBipartition.swap_l]
          exact h1
        rw [htr, hbd_sw]
        exact det_qBipartiteDistMatrix_attachP2_l_bdTauPoly hT' B'.swap k

/-- The $q$-bipartite distance index polynomial of `(T, B)` in `ℤ[X]`, defined as
`((-1)^(p - 1) * det B_X(T)) /ₘ (X * (1 + X))^(p - 1)`. -/
noncomputable def qBipartiteDistIndexPoly {V : Type*} (T : SimpleGraph V) {p : ℕ}
    (B : StandardBipartition T p) : Polynomial ℤ :=
  ((-1 : Polynomial ℤ) ^ (p - 1) *
      (qBipartiteDistMatrix T B.l B.r (Polynomial.X : Polynomial ℤ)).det) /ₘ
    ((Polynomial.X * (1 + Polynomial.X)) ^ (p - 1))

/-- The $q$-bipartite distance index `bd_q(T)` over any commutative ring `R`, obtained by
evaluating `qBipartiteDistIndexPoly T B` at `q : R`. -/
noncomputable def qBipartiteDistIndex {V R : Type*} [CommRing R] (T : SimpleGraph V) {p : ℕ}
    (B : StandardBipartition T p) (q : R) : R :=
  Polynomial.eval₂ (Int.castRingHom R) q (qBipartiteDistIndexPoly T B)

/-- The bipartite distance index `bd(T)` over a commutative ring `R`, i.e., `qBipartiteDistIndex`
specialized at `q = 1`. -/
noncomputable def bipartiteDistIndex {V : Type*} (T : SimpleGraph V) {p : ℕ}
    (B : StandardBipartition T p) (R : Type*) [CommRing R] : R :=
  qBipartiteDistIndex T B (1 : R)

private lemma qBipartiteDistIndexPoly_eq_bdTauPoly {V : Type*} [Fintype V] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) :
    qBipartiteDistIndexPoly T B = bdTauPoly T B := by
  rw [qBipartiteDistIndexPoly, det_qBipartiteDistMatrix_eq_bdTauPoly hT B,
    Polynomial.mul_divByMonic_cancel_left _ (monic_X_mul_one_add_X_pow_int (p - 1))]

@[simp] theorem qBipartiteDistIndex_one {V R : Type*} [CommRing R] {p : ℕ} {T : SimpleGraph V}
    (B : StandardBipartition T p) :
    qBipartiteDistIndex T B (1 : R) = bipartiteDistIndex T B R := by
  rfl

theorem map_qBipartiteDistIndex {V R S : Type*} [CommRing R] [CommRing S] {p : ℕ}
    (T : SimpleGraph V) (B : StandardBipartition T p) (q : R) (f : R →+* S) :
    f (qBipartiteDistIndex T B q) = qBipartiteDistIndex T B (f q) := by
  dsimp only [qBipartiteDistIndex]
  rw [Polynomial.hom_eval₂]
  congr 1
  ext n
  simp

theorem qBipartiteDistIndex_of_one {V R : Type*} [CommRing R] {T : SimpleGraph V} (hT : T.IsTree)
    (B : StandardBipartition T 1) (q : R) : qBipartiteDistIndex T B q = 1 := by
  have := Fintype.ofEquiv _ B.equiv
  rw [qBipartiteDistIndex, qBipartiteDistIndexPoly_eq_bdTauPoly hT B, bdTauPoly_of_one hT B,
    Polynomial.eval₂_one]

theorem qBipartiteDistIndex_swap {V R : Type*} [CommRing R] {p : ℕ} {T : SimpleGraph V}
    (B : StandardBipartition T p) (q : R) :
    qBipartiteDistIndex T B.swap q = qBipartiteDistIndex T B q := by
  have hpoly : qBipartiteDistIndexPoly T B.swap = qBipartiteDistIndexPoly T B := by
    have hdet : (qBipartiteDistMatrix T B.swap.l B.swap.r (Polynomial.X : ℤ[X])).det =
        (qBipartiteDistMatrix T B.l B.r (Polynomial.X : ℤ[X])).det := by
      rw [← Matrix.det_transpose]
      congr 1
      refine Matrix.ext fun i j ↦ ?_; simp [SimpleGraph.dist_comm]
    simp [qBipartiteDistIndexPoly, hdet]
  simp [qBipartiteDistIndex, hpoly]

/-- **Repaired determinant formula for `qBipartiteDistMatrix` (cf. `inverse-q-bd-matrix.tex:351`)**:
for any finite tree `T` with a standard bipartition `B` of size `p` and any `q : R` in a
commutative ring `R`,
`(-1) ^ (p - 1) * (qBipartiteDistMatrix T B.l B.r q).det =
  q ^ (p - 1) * (1 + q) ^ (p - 1) * qBipartiteDistIndex T B q`. -/
theorem det_qBipartiteDistMatrix {V R : Type*} [CommRing R] {p : ℕ} {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T p) (q : R) :
    (-1 : R) ^ (p - 1) * (qBipartiteDistMatrix T B.l B.r q).det =
      q ^ (p - 1) * (1 + q) ^ (p - 1) * qBipartiteDistIndex T B q := by
  have := Fintype.ofEquiv _ B.equiv
  let φ : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) q
  have hφX : φ Polynomial.X = q := by simp [φ, Polynomial.coe_eval₂RingHom]
  have hpoly : (-1 : ℤ[X]) ^ (p - 1) * (qBipartiteDistMatrix T B.l B.r Polynomial.X).det =
      (Polynomial.X * (1 + Polynomial.X)) ^ (p - 1) * qBipartiteDistIndexPoly T B := by
    rw [det_qBipartiteDistMatrix_eq_bdTauPoly hT B, qBipartiteDistIndexPoly_eq_bdTauPoly hT B]
  have h := congrArg φ hpoly
  simp only [map_mul, map_pow, map_neg, map_one, map_add, hφX, RingHom.map_det,
    mapMatrix_qBipartiteDistMatrix] at h
  simpa [mul_pow, qBipartiteDistIndex, φ] using h

/-- **Theorem `th: main-result-Btau-bd` (b)**: attaching a $P_2$ at any vertex `v` shifts
`qBipartiteDistIndex` by `(1 + q) * (1 + diffVal T B.matching v)`. -/
theorem qBipartiteDistIndex_attachP2 {V R : Type*} [Fintype V] [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (v : V) (q : R) :
    qBipartiteDistIndex (attachP2 T v) (attachP2Bipartition B v) q =
      qBipartiteDistIndex T B q + (1 + q) * (1 + (diffVal T B.matching v : R)) := by
  have hpoly : qBipartiteDistIndexPoly (attachP2 T v) (attachP2Bipartition B v) =
      qBipartiteDistIndexPoly T B +
        (1 + Polynomial.X) * (1 + (diffVal T B.matching v : ℤ[X])) := by
    rw [qBipartiteDistIndexPoly_eq_bdTauPoly (attachP2_isTree hT v),
      qBipartiteDistIndexPoly_eq_bdTauPoly hT, bdTauPoly_attachP2 hT B v]
  simp only [qBipartiteDistIndex, hpoly, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_one, Polynomial.eval₂_X]
  have hdiff : Polynomial.eval₂ (Int.castRingHom R) q (diffVal T B.matching v : ℤ[X]) =
      (diffVal T B.matching v : R) := by
    rw [← Polynomial.coe_eval₂RingHom, map_intCast]
  rw [hdiff]

/-- **Theorem `th: main-result-Btau-bd` (a), left vector**:
`qTauLeft T B q ᵥ* qBipartiteDistMatrix T B.l B.r q = qBipartiteDistIndex T B q • (fun _ ↦ 1)`. -/
theorem qTauLeft_vecMul_qBipartiteDistMatrix {V R : Type*} [Fintype V] [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) :
    qTauLeft T B q ᵥ* qBipartiteDistMatrix T B.l B.r q =
      qBipartiteDistIndex T B q • (fun _ ↦ 1) := by
  let qX : ℤ[X] := Polynomial.X
  have hint : qTauLeft T B qX ᵥ* qBipartiteDistMatrix T B.l B.r qX =
      qBipartiteDistIndexPoly T B • (fun _ : Fin p ↦ (1 : ℤ[X])) := by
    have h111 := neg_qBipartiteLaplacian_mul_qBipartiteDistMatrix_add hT B qX
    have hmul := congrArg (fun M ↦ (fun _ : Fin p ↦ (1 : ℤ[X])) ᵥ* M) h111
    have hvv : (fun _ : Fin p ↦ (1 : ℤ[X])) ᵥ*
        Matrix.vecMulVec (qTauRight T B qX) (fun _ : Fin p ↦ (1 : ℤ[X])) =
        (∑ i : Fin p, qTauRight T B qX i) • (fun _ : Fin p ↦ (1 : ℤ[X])) := by
      funext j
      simp [Matrix.vecMul, Matrix.vecMulVec_apply, dotProduct]
    rw [Matrix.vecMul_add, Matrix.vecMul_neg, ← Matrix.vecMul_vecMul,
      qBipartiteLaplacian_vecMul_one hT B, Matrix.smul_vecMul, Matrix.vecMul_smul,
      Matrix.vecMul_smul, Matrix.vecMul_one, hvv,
      sum_qTauRight_eq_bdTauPoly p hT B, ← qBipartiteDistIndexPoly_eq_bdTauPoly hT B] at hmul
    funext j
    have hj := congrFun hmul j
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hj
    have hfac : (1 - qX ^ 2) *
        (qTauLeft T B qX ᵥ* qBipartiteDistMatrix T B.l B.r qX) j =
        (1 - qX ^ 2) *
          (qBipartiteDistIndexPoly T B • (fun _ : Fin p ↦ (1 : ℤ[X]))) j := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      calc
        (1 - qX ^ 2) *
            (qTauLeft T B qX ᵥ* qBipartiteDistMatrix T B.l B.r qX) j
            = -(-((1 - qX ^ 2) *
                (qTauLeft T B qX ᵥ* qBipartiteDistMatrix T B.l B.r qX) j)) := by
              ring
        _ = (1 + qX) * (qX - (qX - 1) * qBipartiteDistIndexPoly T B) - qX * (1 + qX) := by
            rw [← hj]; ring
        _ = (1 - qX ^ 2) * qBipartiteDistIndexPoly T B := by ring
    exact mul_left_cancel₀ one_sub_X_sq_ne_zero hfac
  let φ : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) q
  have hφX : φ Polynomial.X = q := by simp [φ, Polynomial.coe_eval₂RingHom]
  ext j
  have hj := congrArg φ (congrFun hint j)
  simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, Pi.smul_apply, smul_eq_mul,
    mul_one] at hj
  have hτ : ∀ i, φ (qTauLeft T B qX i) = qTauLeft T B q i := fun i ↦ by
    simpa [qX, hφX] using congrFun (map_qTauLeft T B Polynomial.X φ) i
  have hB : ∀ i, φ (qBipartiteDistMatrix T B.l B.r qX i j) =
      qBipartiteDistMatrix T B.l B.r q i j := fun i ↦ by
    simpa [qX, hφX] using
      congrFun (congrFun (qBipartiteDistMatrix_map T B.l B.r Polynomial.X φ) i) j
  simp_rw [hτ, hB] at hj
  simpa [Matrix.vecMul, dotProduct, qBipartiteDistIndex, φ] using hj

/-- **Theorem `th: main-result-Btau-bd` (a), right vector**:
`qBipartiteDistMatrix T B.l B.r q *ᵥ qTauRight T B q = qBipartiteDistIndex T B q • (fun _ ↦ 1)`. -/
theorem qBipartiteDistMatrix_mulVec_qTauRight {V R : Type*} [Fintype V] [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) :
    qBipartiteDistMatrix T B.l B.r q *ᵥ qTauRight T B q =
      qBipartiteDistIndex T B q • (fun _ ↦ 1) := by
  have h := qTauLeft_vecMul_qBipartiteDistMatrix hT B.swap q
  rw [qTauLeft_swap, qBipartiteDistIndex_swap] at h
  have hB : qBipartiteDistMatrix T B.swap.l B.swap.r q =
      (qBipartiteDistMatrix T B.l B.r q)ᵀ := by
    refine Matrix.ext fun i j ↦ ?_; simp [SimpleGraph.dist_comm]
  rwa [hB, Matrix.vecMul_transpose] at h

/-- **Case-1 counterexample to printed `inverse-q-bd-matrix.tex:351`**: on `pathGraph 4` (`p = 2`)
with `pathGraphFourBipartition`, `det B_q(P_4) = -q * (1 + q)` and `bd_q(P_4) = 1`, whereas the
unsigned formula `q ^ (p - 1) * (1 + q) ^ (p - 1) * bd_q(P_4)` evaluates to `+q * (1 + q)`.
In particular, at `q = 1` over `ℤ`, `det B(P_4) = -2 ≠ 2`. -/
theorem not_det_qBipartiteDistMatrix_unsigned :
    let T := pathGraph 4
    let B := pathGraphFourBipartition
    T.IsTree ∧
      (qBipartiteDistMatrix T B.l B.r (1 : ℤ)).det = -2 ∧
      qBipartiteDistIndex T B (1 : ℤ) = 1 ∧
      (qBipartiteDistMatrix T B.l B.r (1 : ℤ)).det ≠
        (1 : ℤ) ^ (2 - 1) * (1 + 1) ^ (2 - 1) * qBipartiteDistIndex T B (1 : ℤ) := by
  have hT : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
  let e : attachP2 (pathGraph 2) (0 : Fin 2) ≃g pathGraph 4 :=
    { toFun := fun | .inl 0 => 1 | .inl 1 => 0 | .inr 0 => 2 | .inr 1 => 3
      invFun := fun | 0 => .inl 1 | 1 => .inl 0 | 2 => .inr 0 | 3 => .inr 1
      left_inv := by rintro (a | a) <;> fin_cases a <;> rfl
      right_inv := by intro x; fin_cases x <;> rfl
      map_rel_iff' := by
        rintro (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
          simp [pathGraph_adj] }
  let B₂ : StandardBipartition (pathGraph 2) 1 :=
    { l := ![1], r := ![0]
      bij := ⟨by rintro (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp,
        fun v ↦ by fin_cases v <;> [exact ⟨.inr 0, rfl⟩; exact ⟨.inl 0, rfl⟩]⟩
      isBipartiteWith := ⟨Set.disjoint_left.mpr fun v ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        fin_cases a; fin_cases b; simp_all,
        fun u v huv ↦ by fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj]⟩
      adj_diag := fun i ↦ by fin_cases i; simp [pathGraph_adj] }
  have hiso : pathGraphFourBipartition = (attachP2Bipartition B₂ (0 : Fin 2)).isoMap e := by
    refine StandardBipartition.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · fin_cases i
      · rw [StandardBipartition.isoMap_l]
        change pathGraphFourBipartition.l (Fin.castSucc 0) =
          e ((attachP2Bipartition B₂ 0).l (Fin.castSucc 0))
        rw [attachP2Bipartition_l_castSucc]
        simp [B₂, e]
      · rw [StandardBipartition.isoMap_l]
        change pathGraphFourBipartition.l (Fin.last 1) =
          e ((attachP2Bipartition B₂ 0).l (Fin.last 1))
        rw [attachP2Bipartition_l_last_of_mem_r B₂ (v := (0 : Fin 2)) ⟨0, rfl⟩]
        simp [e]
    · fin_cases i
      · rw [StandardBipartition.isoMap_r]
        change pathGraphFourBipartition.r (Fin.castSucc 0) =
          e ((attachP2Bipartition B₂ 0).r (Fin.castSucc 0))
        rw [attachP2Bipartition_r_castSucc]
        simp [B₂, e]
      · rw [StandardBipartition.isoMap_r]
        change pathGraphFourBipartition.r (Fin.last 1) =
          e ((attachP2Bipartition B₂ 0).r (Fin.last 1))
        rw [attachP2Bipartition_r_last_of_mem_r B₂ (v := (0 : Fin 2)) ⟨0, rfl⟩]
        simp [e]
  have hT₂ : (pathGraph 2).IsTree := isTree_pathGraph.mpr (by decide)
  have hbd₂ : qBipartiteDistIndex (pathGraph 2) B₂ (1 : ℤ) = 1 :=
    qBipartiteDistIndex_of_one hT₂ B₂ 1
  have hdiff₂ : diffVal (pathGraph 2) B₂.matching (0 : Fin 2) = -1 :=
    diffVal_r_of_one hT₂ B₂
  have hbd_hat : qBipartiteDistIndex (attachP2 (pathGraph 2) 0)
      (attachP2Bipartition B₂ 0) (1 : ℤ) = 1 := by
    rw [qBipartiteDistIndex_attachP2 hT₂ B₂ 0 1, hbd₂, hdiff₂]; norm_num
  have hbd₄ : qBipartiteDistIndex (pathGraph 4) pathGraphFourBipartition (1 : ℤ) = 1 := by
    have hdet_iso : (qBipartiteDistMatrix (pathGraph 4) pathGraphFourBipartition.l
        pathGraphFourBipartition.r (Polynomial.X : ℤ[X])).det =
        (qBipartiteDistMatrix (attachP2 (pathGraph 2) 0)
          (attachP2Bipartition B₂ 0).l (attachP2Bipartition B₂ 0).r Polynomial.X).det := by
      congr 1; refine Matrix.ext fun i j ↦ ?_; rw [hiso]; simp [e.dist_eq]
    have hpoly : qBipartiteDistIndexPoly (pathGraph 4) pathGraphFourBipartition =
        qBipartiteDistIndexPoly (attachP2 (pathGraph 2) 0) (attachP2Bipartition B₂ 0) := by
      simp [qBipartiteDistIndexPoly, hdet_iso]
    simpa [qBipartiteDistIndex, hpoly] using hbd_hat
  have hdet := det_qBipartiteDistMatrix hT pathGraphFourBipartition (1 : ℤ)
  rw [hbd₄] at hdet
  simp only [qBipartiteDistMatrix_one] at hdet ⊢
  norm_num at hdet
  refine ⟨hT, by linarith, hbd₄, ?_⟩
  rw [hbd₄]
  intro heq
  norm_num at heq
  linarith

end DistIndexAndDeterminant

/-! ### 2. Inverse Formulae for `qBipartiteDistMatrix` and `bipartiteDistMatrix` -/

section Inverses

private lemma vecMulVec_mul_eq {α β γ R : Type*} [Fintype β] [CommRing R]
    (u : α → R) (v : β → R) (A : Matrix β γ R) :
    Matrix.vecMulVec u v * A = Matrix.vecMulVec u (v ᵥ* A) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, mul_assoc,
    ← Finset.mul_sum]

private lemma mul_vecMulVec_eq {α β γ R : Type*} [Fintype β] [CommRing R]
    (A : Matrix α β R) (u : β → R) (v : γ → R) :
    A * Matrix.vecMulVec u v = Matrix.vecMulVec (A *ᵥ u) v := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, ← mul_assoc,
    ← Finset.sum_mul]

/-- **Inverse of the $q$-bipartite distance matrix over a field**: for any finite tree `T` with a
standard bipartition `B`, over any field `K` with `q ≠ 0`, `q ≠ -1`, and
`qBipartiteDistIndex T B q ≠ 0`,
`(qBipartiteDistMatrix T B.l B.r q)⁻¹ =
  -(q * (1 + q))⁻¹ • qBipartiteLaplacian T B q +
    (q * qBipartiteDistIndex T B q)⁻¹ • Matrix.vecMulVec (qTauRight T B q) (qTauLeft T B q)`. -/
theorem inv_qBipartiteDistMatrix {V K : Type*} [Fintype V] [Field K] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) {q : K}
    (hq0 : q ≠ 0) (hqm1 : q ≠ -1) (hbd : qBipartiteDistIndex T B q ≠ 0) :
    (qBipartiteDistMatrix T B.l B.r q)⁻¹ =
      -(q * (1 + q))⁻¹ • qBipartiteLaplacian T B q +
        (q * qBipartiteDistIndex T B q)⁻¹ •
          Matrix.vecMulVec (qTauRight T B q) (qTauLeft T B q) := by
  have h1pq : 1 + q ≠ 0 := fun h ↦ hqm1 (eq_neg_of_add_eq_zero_right h)
  have hq1pq : q * (1 + q) ≠ 0 := mul_ne_zero hq0 h1pq
  have hqbd : q * qBipartiteDistIndex T B q ≠ 0 := mul_ne_zero hq0 hbd
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.add_mul, neg_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul,
    vecMulVec_mul_eq, qTauLeft_vecMul_qBipartiteDistMatrix hT B q]
  have hLB := neg_qBipartiteLaplacian_mul_qBipartiteDistMatrix_add hT B q
  have hLB' : -(qBipartiteLaplacian T B q * qBipartiteDistMatrix T B.l B.r q) =
      (q * (1 + q)) • 1 - (1 + q) • Matrix.vecMulVec (qTauRight T B q) (fun _ ↦ 1) :=
    eq_sub_of_add_eq hLB
  rw [← smul_neg, hLB']
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    field_simp
    ring
  · simp only [hij, ↓reduceIte, mul_zero, mul_one]
    field_simp
    ring

/-- Over any field `K` with `q ≠ 0`, `q ≠ -1`, and `qBipartiteDistIndex T B q ≠ 0`,
`qBipartiteDistMatrix T B.l B.r q` is a unit. -/
theorem isUnit_qBipartiteDistMatrix {V K : Type*} [Field K] {p : ℕ} {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T p) {q : K} (hq0 : q ≠ 0) (hqm1 : q ≠ -1)
    (hbd : qBipartiteDistIndex T B q ≠ 0) :
    IsUnit (qBipartiteDistMatrix T B.l B.r q) := by
  have h1pq : 1 + q ≠ 0 := fun h ↦ hqm1 (eq_neg_of_add_eq_zero_right h)
  refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
  have hdet := det_qBipartiteDistMatrix hT B q
  have hrhs : q ^ (p - 1) * (1 + q) ^ (p - 1) * qBipartiteDistIndex T B q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq0) (pow_ne_zero _ h1pq)) hbd
  rw [isUnit_iff_ne_zero]
  intro h0
  rw [h0, mul_zero] at hdet
  exact hrhs hdet.symm

/-- For every finite tree `T` with a standard bipartition `B`, the integer bipartite distance
index `bipartiteDistIndex T B ℤ` is odd. -/
theorem odd_bipartiteDistIndex {V : Type*} {p : ℕ} {T : SimpleGraph V} (hT : T.IsTree)
    (B : StandardBipartition T p) : Odd (bipartiteDistIndex T B ℤ) := by
  induction p generalizing V with
  | zero => exact absurd (B.pos_of_isTree hT) (by omega)
  | succ m ih =>
    cases m with
    | zero =>
      rw [bipartiteDistIndex, qBipartiteDistIndex_of_one hT B]
      exact odd_one
    | succ n =>
      obtain ⟨S, B', v', e, σ, hT', hiso⟩ := exists_p2_peel hT B (by omega : 1 ≤ n + 1)
      have := Fintype.ofEquiv _ B'.equiv
      let T_hat := attachP2 (T.induce S) v'
      let B_hat := attachP2Bipartition B' v'
      have hbd_eq : bipartiteDistIndex T B ℤ = bipartiteDistIndex T_hat B_hat ℤ := by
        let qX : ℤ[X] := Polynomial.X
        have hdet : (qBipartiteDistMatrix T B.l B.r qX).det =
            (qBipartiteDistMatrix T_hat B_hat.l B_hat.r qX).det := by
          have h1 : (qBipartiteDistMatrix T B.l B.r qX).reindex σ.symm σ.symm =
              qBipartiteDistMatrix T (B.reindex σ).l (B.reindex σ).r qX := by
            refine Matrix.ext fun i j ↦ ?_; simp
          have h2 : qBipartiteDistMatrix T (B_hat.isoMap e).l (B_hat.isoMap e).r qX =
              qBipartiteDistMatrix T_hat B_hat.l B_hat.r qX := by
            refine Matrix.ext fun i j ↦ ?_; simp [T_hat, B_hat, e.dist_eq]
          rw [← Matrix.det_reindex_self σ.symm, h1, hiso, h2]
        simp only [bipartiteDistIndex, qBipartiteDistIndex, qBipartiteDistIndexPoly, qX, hdet]
      rw [hbd_eq, bipartiteDistIndex, qBipartiteDistIndex_attachP2 hT' B' v' 1]
      obtain ⟨k, hk⟩ := ih hT' B'
      refine ⟨k + (1 + diffVal (T.induce S) B'.matching v'), ?_⟩
      rw [← bipartiteDistIndex, hk]
      simp only [Int.cast_id]
      ring

theorem bipartiteDistIndex_ne_zero {V R : Type*} [CommRing R] [CharZero R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) :
    bipartiteDistIndex T B R ≠ 0 := by
  have hcast : (bipartiteDistIndex T B ℤ : R) = bipartiteDistIndex T B R := by
    simpa only [qBipartiteDistIndex_one, map_one, Int.coe_castRingHom] using
      map_qBipartiteDistIndex T B (1 : ℤ) (Int.castRingHom R)
  rw [← hcast, Int.cast_ne_zero]
  intro h0
  have hodd := odd_bipartiteDistIndex hT B
  rw [h0] at hodd
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Determinant of the bipartite distance matrix at `q = 1`:
`(-1) ^ (p - 1) * (bipartiteDistMatrix T B.l B.r R).det =
  (2 : R) ^ (p - 1) * bipartiteDistIndex T B R`. -/
theorem det_bipartiteDistMatrix {V R : Type*} [CommRing R] {p : ℕ} {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T p) :
    (-1 : R) ^ (p - 1) * (bipartiteDistMatrix T B.l B.r R).det =
      (2 : R) ^ (p - 1) * bipartiteDistIndex T B R := by
  have h := det_qBipartiteDistMatrix hT B (1 : R)
  simpa [one_add_one_eq_two] using h

/-- Over any characteristic-zero field `K`, `bipartiteDistMatrix T B.l B.r K` is a unit. -/
theorem isUnit_bipartiteDistMatrix {V K : Type*} [Field K] [CharZero K] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) :
    IsUnit (bipartiteDistMatrix T B.l B.r K) := by
  have h := isUnit_qBipartiteDistMatrix hT B (q := (1 : K)) one_ne_zero
    (by norm_num) (by simpa using bipartiteDistIndex_ne_zero (R := K) hT B)
  simpa using h

/-- **Theorem `th: inverse of B`**: for any finite tree `T` with a standard bipartition `B` of
size `p` over a characteristic-zero field `K`,
`(bipartiteDistMatrix T B.l B.r K)⁻¹ =
  -(2⁻¹ : K) • bipartiteLaplacian T B K +
    (bipartiteDistIndex T B K)⁻¹ • Matrix.vecMulVec (tauRight T B K) (tauLeft T B K)`. -/
theorem inv_bipartiteDistMatrix {V K : Type*} [Fintype V] [Field K] [CharZero K] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) :
    (bipartiteDistMatrix T B.l B.r K)⁻¹ =
      -(2⁻¹ : K) • bipartiteLaplacian T B K +
        (bipartiteDistIndex T B K)⁻¹ • Matrix.vecMulVec (tauRight T B K) (tauLeft T B K) := by
  have h := inv_qBipartiteDistMatrix hT B (q := (1 : K)) one_ne_zero (by norm_num)
    (by simpa using bipartiteDistIndex_ne_zero (R := K) hT B)
  simpa [one_add_one_eq_two] using h

end Inverses

end Papers.arxiv_2309_10320
