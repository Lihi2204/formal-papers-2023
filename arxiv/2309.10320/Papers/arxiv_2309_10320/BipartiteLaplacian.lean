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

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SpectralGraph.QDistance
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2309_10320.Defs
public import Papers.arxiv_2309_10320.TreePeeling
public import Papers.arxiv_2309_10320.QBipartiteProps

import PaperLib.Combinatorics.Caterpillar.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 1 Tree Determinants and Properties of the Bipartite Laplacian

This module formalizes Section 1 Theorem `th: det of Dq and De` (lines 328--330) and Section 2
Theorem `th: bl-properties` (a)--(g) (lines 393--417) of Jana (arXiv:2309.10320):

1. Determinant formulas for the $q$-distance matrix and exponential distance matrix of a finite
   tree (`det_tree_qDistanceMatrix`, `det_tree_qDistanceMatrix_of_subsingleton`,
   `det_tree_expDistanceMatrix`), wrapping `SimpleGraph.IsTree.det_qDistanceMatrix` and
   `SimpleGraph.IsTree.det_expDistanceMatrix`.
2. Theorem `th: bl-properties` for `bipartiteLaplacian T B R`:
   - **(a)** Row and column sums equal zero (`bipartiteLaplacian_rowSum_eq_zero`,
     `bipartiteLaplacian_colSum_eq_zero`, `bipartiteLaplacian_mulVec_one`,
     `bipartiteLaplacian_vecMul_one`).
   - **(b)** Adjugate is the all-ones matrix and every cofactor equals `1`
     (`bipartiteLaplacian_adjugate`, `bipartiteLaplacian_cofactor`).
   - **(c)** Rank equals `p - 1` over any field (`bipartiteLaplacian_rank`).
   - **(d)** Algebraic multiplicity of `0` as an eigenvalue is `1` over a characteristic-zero
     field (`bipartiteLaplacian_charpoly_rootMultiplicity_zero`).
   - **(e)** Every eigenvector for `λ ≠ 0` has entries summing to `0`
     (`bipartiteLaplacian_eigenvector_sum_eq_zero`).
   - **(f)** Corona tree identity (`coronaBipartition`, `bipartiteLaplacian_corona`,
     `bipartiteLaplacian_eq_lapMatrix_of_iso_corona`).
   - **(g)** Symmetry characterization (`isSymm_bipartiteLaplacian_iff_exists_corona`).
3. Bundled summary `bipartiteLaplacian_properties` and concrete symmetric (`pathGraph 4`) and
   non-symmetric (`pathGraph 6`) non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2309_10320

open SimpleGraph Matrix

/-! ### 1. Tree `q`-Distance and Exponential Distance Determinants (`th: det of Dq and De`) -/

section SectionOneDeterminants

/-- **Theorem `th: det of Dq and De` (`q`-distance matrix, 1-vertex degenerate case)**: on a
`Subsingleton` finite tree, `(T.qDistanceMatrix q).det = 0`. -/
theorem det_tree_qDistanceMatrix_of_subsingleton {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Subsingleton V] {T : SimpleGraph V} (hT : T.IsTree) (q : R) :
    (T.qDistanceMatrix q).det = 0 :=
  hT.det_qDistanceMatrix_of_subsingleton q

/-- **Theorem `th: det of Dq and De` (`q`-distance matrix)**: for a finite tree `T` on at least
`2` vertices, `(T.qDistanceMatrix q).det = (-1)^(n-1) * (n-1) * (1+q)^(n-2)`. -/
theorem det_tree_qDistanceMatrix {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) (q : R) :
    (T.qDistanceMatrix q).det =
      (-1) ^ (Fintype.card V - 1) * ((Fintype.card V : R) - 1) *
        (1 + q) ^ (Fintype.card V - 2) :=
  hT.det_qDistanceMatrix q

/-- **Theorem `th: det of Dq and De` (exponential distance matrix)**: for any nonempty finite tree
`T`, `(T.expDistanceMatrix q).det = (1 - q ^ 2) ^ (n - 1)`. -/
theorem det_tree_expDistanceMatrix {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {T : SimpleGraph V} (hT : T.IsTree) (q : R) :
    (T.expDistanceMatrix q).det = (1 - q ^ 2) ^ (Fintype.card V - 1) :=
  hT.det_expDistanceMatrix q

end SectionOneDeterminants

/-! ### 2. Properties of the Bipartite Laplacian (`th: bl-properties`) -/

section RowColSums

/-- **Theorem `th: bl-properties` (a), row sums**: every row sum of `bipartiteLaplacian T B R`
is `0`. -/
theorem bipartiteLaplacian_rowSum_eq_zero {V R : Type*} [CommRing R] {p : ℕ} {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T p) (i : Fin p) :
    ∑ j : Fin p, bipartiteLaplacian T B R i j = 0 := by
  simpa [Matrix.mulVec, dotProduct, mul_one] using
    congrFun (bipartiteLaplacian_mulVec_one (R := R) hT B) i

/-- **Theorem `th: bl-properties` (a), column sums**: every column sum of
`bipartiteLaplacian T B R` is `0`. -/
theorem bipartiteLaplacian_colSum_eq_zero {V R : Type*} [CommRing R] {p : ℕ} {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T p) (j : Fin p) :
    ∑ i : Fin p, bipartiteLaplacian T B R i j = 0 := by
  simpa [Matrix.vecMul, dotProduct, one_mul] using
    congrFun (bipartiteLaplacian_vecMul_one (R := R) hT B) j

end RowColSums

section AdjugateAndCofactors

private lemma bipartiteLaplacian_adjugate_attachP2_l {V : Type*} {p : ℕ} {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T p) (k : Fin p)
    (ih : (bipartiteLaplacian T B ℤ).adjugate = Matrix.of (fun _ _ ↦ (1 : ℤ))) :
    (bipartiteLaplacian (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)) ℤ).adjugate =
      Matrix.of (fun _ _ ↦ (1 : ℤ)) := by
  let q : Polynomial ℤ := Polynomial.X
  let L := qBipartiteLaplacian T B q
  let A := L.adjugate
  let μ := qSignedDegVec T B q (B.l k)
  let ek : Fin p → Polynomial ℤ := Pi.single k 1
  let L_hat := qBipartiteLaplacian (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)) q
  let M := L_hat.submatrix finSumFinEquiv finSumFinEquiv
  let Z : Matrix (Fin p ⊕ Fin 1) (Fin p ⊕ Fin 1) (Polynomial ℤ) :=
    Matrix.fromBlocks A (Matrix.replicateCol (Fin 1) (A *ᵥ μ))
      (Matrix.replicateRow (Fin 1) (q ^ 2 • (ek ᵥ* A)))
      (Matrix.of fun _ _ ↦ (1 - q ^ 2) + q ^ 2 * (ek ⬝ᵥ (A *ᵥ μ)))
  have hM : M = Matrix.fromBlocks (L + q ^ 2 • Matrix.vecMulVec μ ek)
      (Matrix.replicateCol (Fin 1) (-μ)) (Matrix.replicateRow (Fin 1) (-q ^ 2 • ek)) 1 :=
    qBipartiteLaplacian_attachP2_l hT B q k
  have hLA : L * A = (1 - q ^ 2) • (1 : Matrix (Fin p) (Fin p) (Polynomial ℤ)) := by
    rw [Matrix.mul_adjugate, det_qBipartiteLaplacian hT B q]
  have h11 : (L + q ^ 2 • Matrix.vecMulVec μ ek) * A +
      Matrix.replicateCol (Fin 1) (-μ) * Matrix.replicateRow (Fin 1) (q ^ 2 • (ek ᵥ* A)) =
      (1 - q ^ 2) • (1 : Matrix (Fin p) (Fin p) (Polynomial ℤ)) := by
    rw [Matrix.add_mul, Matrix.smul_mul, hLA]
    have hcancel : q ^ 2 • (Matrix.vecMulVec μ ek * A) +
        Matrix.replicateCol (Fin 1) (-μ) * Matrix.replicateRow (Fin 1) (q ^ 2 • (ek ᵥ* A)) =
        0 := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Matrix.replicateCol_apply, Matrix.replicateRow_apply, Pi.neg_apply, Pi.smul_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_one, Matrix.zero_apply, smul_eq_mul,
        mul_assoc, ← Finset.mul_sum]
      ring
    rw [add_assoc, hcancel, add_zero]
  have h12 : (L + q ^ 2 • Matrix.vecMulVec μ ek) * Matrix.replicateCol (Fin 1) (A *ᵥ μ) +
      Matrix.replicateCol (Fin 1) (-μ) *
        Matrix.of (fun (_ _ : Fin 1) ↦ (1 - q ^ 2) + q ^ 2 * (ek ⬝ᵥ (A *ᵥ μ))) = 0 := by
    have hLAμ : L *ᵥ (A *ᵥ μ) = (1 - q ^ 2) • μ := by
      rw [Matrix.mulVec_mulVec, hLA, Matrix.smul_mulVec, Matrix.one_mulVec]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.replicateCol_apply, Matrix.of_apply, Pi.neg_apply, Fin.sum_univ_one,
      Matrix.zero_apply, smul_eq_mul]
    have hsum1 : ∑ x : Fin p, (L i x + q ^ 2 * (μ i * ek x)) * (A *ᵥ μ) x =
        (1 - q ^ 2) * μ i + q ^ 2 * μ i * (ek ⬝ᵥ (A *ᵥ μ)) := by
      have hi : ∑ x : Fin p, L i x * (A *ᵥ μ) x = (1 - q ^ 2) * μ i := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hLAμ i
      simp only [add_mul, Finset.sum_add_distrib, hi, dotProduct, mul_assoc, ← Finset.mul_sum]
    rw [hsum1]
    ring
  have h21 : Matrix.replicateRow (Fin 1) (-q ^ 2 • ek) * A +
      (1 : Matrix (Fin 1) (Fin 1) (Polynomial ℤ)) *
        Matrix.replicateRow (Fin 1) (q ^ 2 • (ek ᵥ* A)) = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  have h22 : Matrix.replicateRow (Fin 1) (-q ^ 2 • ek) * Matrix.replicateCol (Fin 1) (A *ᵥ μ) +
      (1 : Matrix (Fin 1) (Fin 1) (Polynomial ℤ)) *
        Matrix.of (fun (_ _ : Fin 1) ↦ (1 - q ^ 2) + q ^ 2 * (ek ⬝ᵥ (A *ᵥ μ))) =
      (1 - q ^ 2) • (1 : Matrix (Fin 1) (Fin 1) (Polynomial ℤ)) := by
    refine Matrix.ext fun i j ↦ ?_
    obtain rfl : i = 0 := Fin.eq_zero i
    obtain rfl : j = 0 := Fin.eq_zero j
    have hsum : (∑ x : Fin p, (-q ^ 2 • ek) x * (A *ᵥ μ) x) =
        -(q ^ 2 * (ek ⬝ᵥ (A *ᵥ μ))) := by
      simp only [Pi.smul_apply, smul_eq_mul, neg_mul, dotProduct, Finset.sum_neg_distrib,
        mul_assoc, ← Finset.mul_sum]
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.one_mul, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    simp only [Matrix.replicateRow_apply, Matrix.replicateCol_apply, dotProduct] at hsum ⊢
    rw [hsum]
    ring
  have hMZ : M * Z = (1 - q ^ 2) • (1 : Matrix (Fin p ⊕ Fin 1) (Fin p ⊕ Fin 1) (Polynomial ℤ)) := by
    rw [hM]
    dsimp only [Z]
    rw [Matrix.fromBlocks_multiply, h11, h12, h21, h22]
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
  have hdetM : M.det = 1 - q ^ 2 := by
    dsimp only [M, L_hat]
    rw [Matrix.det_submatrix_equiv_self finSumFinEquiv,
      det_qBipartiteLaplacian (attachP2_isTree hT (B.l k)) (attachP2Bipartition B (B.l k)) q]
  have hsmul : (1 - q ^ 2) • Z = (1 - q ^ 2) • M.adjugate := by
    calc
      (1 - q ^ 2) • Z = ((1 - q ^ 2) • (1 : Matrix (Fin p ⊕ Fin 1) (Fin p ⊕ Fin 1)
          (Polynomial ℤ))) * Z := by rw [Matrix.smul_mul, Matrix.one_mul]
      _ = (M.adjugate * M) * Z := by rw [Matrix.adjugate_mul, hdetM]
      _ = M.adjugate * (M * Z) := Matrix.mul_assoc _ _ _
      _ = (1 - q ^ 2) • M.adjugate := by rw [hMZ, Matrix.mul_smul, Matrix.mul_one]
  have hne : (1 - q ^ 2 : Polynomial ℤ) ≠ 0 := fun h ↦ by
    have h0 := congrArg (Polynomial.eval 0) h
    simp [q] at h0
  have hMadj : M.adjugate = Z := by
    refine Matrix.ext fun x y ↦ ?_
    have hxy := congrFun (congrFun hsmul x) y
    simp only [Matrix.smul_apply, smul_eq_mul] at hxy
    exact mul_left_cancel₀ hne hxy.symm
  let ev : Polynomial ℤ →+* ℤ := Polynomial.evalRingHom 1
  have hevq : ev q = 1 := by simp [ev, q]
  have hevA : ev.mapMatrix A = Matrix.of (fun _ _ ↦ (1 : ℤ)) := by
    dsimp only [A, L]
    rw [RingHom.map_adjugate]
    have hevL : ev.mapMatrix (qBipartiteLaplacian T B q) = bipartiteLaplacian T B ℤ := by
      rw [RingHom.mapMatrix_apply, qBipartiteLaplacian_map, hevq, qBipartiteLaplacian_one]
    rw [hevL, ih]
  have hevM : ev.mapMatrix M =
      (bipartiteLaplacian (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)) ℤ).submatrix
        finSumFinEquiv finSumFinEquiv := by
    dsimp only [M, L_hat]
    rw [RingHom.mapMatrix_apply, ← Matrix.submatrix_map, qBipartiteLaplacian_map,
      show Polynomial.evalRingHom 1 q = (1 : ℤ) from hevq, qBipartiteLaplacian_one]
  have hevμ : ev ∘ μ = signedDegVec T B ℤ (B.l k) := by
    dsimp only [μ]
    rw [map_qSignedDegVec, hevq, qSignedDegVec_one]
  have hev_eq := congrArg ev.mapMatrix hMadj
  rw [RingHom.map_adjugate, hevM, Matrix.adjugate_submatrix_equiv_self] at hev_eq
  have hZ1 : ev.mapMatrix Z = Matrix.of (fun _ _ ↦ (1 : ℤ)) := by
    have hsum_mu : ∑ t : Fin p, signedDegVec T B ℤ (B.l k) t = 1 :=
      sum_signedDegVec hT B (B.l k)
    have hAμ : ∀ i : Fin p, ev ((A *ᵥ μ) i) = 1 := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
      have hAi : ∀ t : Fin p, ev (A i t) = 1 := fun t ↦ by
        simpa using congrFun (congrFun hevA i) t
      have hμt : ∀ t : Fin p, ev (μ t) = signedDegVec T B ℤ (B.l k) t := fun t ↦
        congrFun hevμ t
      simp_rw [hAi, hμt, one_mul]
      exact hsum_mu
    have hekA : ∀ j : Fin p, ev ((ek ᵥ* A) j) = 1 := fun j ↦ by
      simp only [Matrix.vecMul, dotProduct, map_sum, map_mul]
      have hAj : ∀ t : Fin p, ev (A t j) = 1 := fun t ↦ by
        simpa using congrFun (congrFun hevA t) j
      have hekt : ∀ t : Fin p, ev (ek t) = (Pi.single k (1 : ℤ) : Fin p → ℤ) t := fun t ↦ by
        by_cases htk : t = k <;> simp [ek, htk]
      simp_rw [hAj, hekt, mul_one]
      simp
    ext (i | i) (j | j)
    · simpa [Z] using congrFun (congrFun hevA i) j
    · fin_cases j
      simpa [Z] using hAμ i
    · fin_cases i
      simpa [Z, hevq] using hekA j
    · fin_cases i; fin_cases j
      simp only [Z, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, map_add, map_sub, map_one, map_pow, map_mul, hevq, one_pow, sub_self,
        one_mul, zero_add]
      simp only [dotProduct, map_sum, map_mul]
      have hekt : ∀ t : Fin p, ev (ek t) = (Pi.single k (1 : ℤ) : Fin p → ℤ) t := fun t ↦ by
        by_cases htk : t = k <;> simp [ek, htk]
      simp_rw [hekt, hAμ, mul_one]
      simp
  rw [hZ1] at hev_eq
  ext x y
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective y
  simpa [Matrix.submatrix_apply] using congrFun (congrFun hev_eq a) b

private lemma bipartiteLaplacian_adjugate_int {V : Type*} {p : ℕ} {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T p) :
    (bipartiteLaplacian T B ℤ).adjugate = Matrix.of (fun _ _ ↦ (1 : ℤ)) := by
  induction p generalizing V with
  | zero => exact absurd (B.pos_of_isTree hT) (by omega)
  | succ m ih =>
    cases m with
    | zero =>
      ext i j
      simp [Fin.eq_zero i, Fin.eq_zero j]
    | succ n =>
      obtain ⟨S, B', v', e, σ, hT', hiso⟩ := exists_p2_peel hT B (by omega : 1 ≤ n + 1)
      let T_hat := attachP2 (T.induce S) v'
      let B_hat := attachP2Bipartition B' v'
      have hadj_hat : (bipartiteLaplacian T_hat B_hat ℤ).adjugate =
          Matrix.of (fun _ _ ↦ (1 : ℤ)) := by
        rcases B'.mem_or_mem v' with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact bipartiteLaplacian_adjugate_attachP2_l hT' B' k (ih hT' B')
        · have hswap := bipartiteLaplacian_adjugate_attachP2_l hT' B'.swap k (by
            rw [bipartiteLaplacian_swap, ← Matrix.adjugate_transpose, ih hT' B']
            ext i j; simp)
          dsimp only [T_hat, B_hat]
          rw [← attachP2Bipartition_swap, StandardBipartition.swap_l,
            bipartiteLaplacian_swap, ← Matrix.adjugate_transpose] at hswap
          have ht := congrArg Matrix.transpose hswap
          ext i j
          simpa [Matrix.transpose_transpose] using congrFun (congrFun ht i) j
      have hL_eq : (bipartiteLaplacian T B ℤ).submatrix σ σ = bipartiteLaplacian T_hat B_hat ℤ := by
        have h1 : (bipartiteLaplacian T B ℤ).reindex σ.symm σ.symm =
            bipartiteLaplacian T_hat B_hat ℤ := by
          rw [← bipartiteLaplacian_reindex, hiso, bipartiteLaplacian_isoMap]
        simpa [Matrix.reindex_apply] using h1
      have hadj_sub := congrArg Matrix.adjugate hL_eq
      rw [Matrix.adjugate_submatrix_equiv_self, hadj_hat] at hadj_sub
      ext i j
      simpa [Matrix.submatrix_apply] using congrFun (congrFun hadj_sub (σ.symm i)) (σ.symm j)

/-- **Theorem `th: bl-properties` (b), adjugate**: over any commutative ring `R`, the adjugate
of `bipartiteLaplacian T B R` is the all-ones matrix. -/
theorem bipartiteLaplacian_adjugate {V R : Type*} [CommRing R] {p : ℕ} {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T p) :
    (bipartiteLaplacian T B R).adjugate = Matrix.of (fun _ _ ↦ (1 : R)) := by
  have hmap : (Int.castRingHom R).mapMatrix (bipartiteLaplacian T B ℤ) =
      bipartiteLaplacian T B R := by
    rw [RingHom.mapMatrix_apply, bipartiteLaplacian_map]
  rw [← hmap, ← RingHom.map_adjugate, bipartiteLaplacian_adjugate_int hT B]
  ext i j
  simp

/-- **Theorem `th: bl-properties` (b), cofactors**: over any commutative ring `R`, every `(i, j)`
cofactor of `bipartiteLaplacian T B R` equals `1`. -/
theorem bipartiteLaplacian_cofactor {V R : Type*} [CommRing R] {m : ℕ} {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T (m + 1)) (i j : Fin (m + 1)) :
    (-1 : R) ^ ((i : ℕ) + (j : ℕ)) *
        ((bipartiteLaplacian T B R).submatrix i.succAbove j.succAbove).det = 1 := by
  have h := Matrix.adjugate_fin_succ_eq_det_submatrix (bipartiteLaplacian T B R) j i
  rw [bipartiteLaplacian_adjugate hT B, Matrix.of_apply] at h
  exact h.symm

end AdjugateAndCofactors

section RankAndCharpoly

/-- **Theorem `th: bl-properties` (c)**: over any field `K`, the rank of
`bipartiteLaplacian T B K` is `p - 1`. -/
theorem bipartiteLaplacian_rank {V K : Type*} [Field K] {p : ℕ} {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T p) :
    (bipartiteLaplacian T B K).rank = p - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (B.pos_of_isTree hT).ne'
  let L := bipartiteLaplacian T B K
  have hupper : L.rank ≤ m := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
    have hmem : (fun _ : Fin (m + 1) ↦ (1 : K)) ∈ LinearMap.ker L.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact bipartiteLaplacian_mulVec_one hT B
    have hne : (fun _ : Fin (m + 1) ↦ (1 : K)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hker_nt : Nontrivial (LinearMap.ker L.mulVecLin) :=
      ⟨⟨⟨fun _ ↦ 1, hmem⟩, 0, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
    have hpos : 0 < Module.finrank K (LinearMap.ker L.mulVecLin) := Module.finrank_pos
    omega
  have hlower : m ≤ L.rank := by
    have hdet : (L.submatrix (0 : Fin (m + 1)).succAbove (0 : Fin (m + 1)).succAbove).det = 1 := by
      have hc := bipartiteLaplacian_cofactor (R := K) hT B 0 0
      simpa using hc
    have hdet_ne :
        (L.submatrix (0 : Fin (m + 1)).succAbove (0 : Fin (m + 1)).succAbove).det ≠ 0 := by
      rw [hdet]
      exact one_ne_zero
    have hrk_sub :
        (L.submatrix (0 : Fin (m + 1)).succAbove (0 : Fin (m + 1)).succAbove).rank = m := by
      rw [Matrix.rank_of_det_ne_zero hdet_ne, Fintype.card_fin]
    calc
      m = (L.submatrix (0 : Fin (m + 1)).succAbove (0 : Fin (m + 1)).succAbove).rank := hrk_sub.symm
      _ ≤ L.rank := Matrix.rank_submatrix_le L _ _
  exact le_antisymm hupper hlower

private lemma det_principal_submatrix_erase_eq_one {V K : Type*} [Field K] {m : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T (m + 1))
    {s : Finset (Fin (m + 1))} (hs : s ∈ Finset.univ.powersetCard m) :
    ((bipartiteLaplacian T B K).submatrix (Subtype.val : s → Fin (m + 1)) Subtype.val).det = 1 := by
  have hcard : s.card = m := (Finset.mem_powersetCard.mp hs).2
  have hcompl : sᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hcard]
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcompl
  have hmem : ∀ k : Fin m, i.succAbove k ∈ s := fun k ↦ by
    have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
    have hnc : i.succAbove k ∉ sᶜ := by
      rw [hi, Finset.mem_singleton]
      exact hne
    simpa using hnc
  let f : Fin m → s := fun k ↦ ⟨i.succAbove k, hmem k⟩
  have hfinj : Function.Injective f := fun a b hab ↦
    Fin.succAbove_right_injective (congrArg Subtype.val hab)
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, by rw [Fintype.card_fin, Fintype.card_coe, hcard]⟩
  let e : Fin m ≃ s := Equiv.ofBijective f hfbij
  have hsub : ((bipartiteLaplacian T B K).submatrix (Subtype.val : s → Fin (m + 1))
      Subtype.val).submatrix e e =
      (bipartiteLaplacian T B K).submatrix i.succAbove i.succAbove := by
    ext a b
    rfl
  have hdet_eq : ((bipartiteLaplacian T B K).submatrix (Subtype.val : s → Fin (m + 1))
      Subtype.val).det =
      ((bipartiteLaplacian T B K).submatrix i.succAbove i.succAbove).det := by
    rw [← Matrix.det_submatrix_equiv_self e, hsub]
  rw [hdet_eq]
  have hc := bipartiteLaplacian_cofactor (R := K) hT B i i
  have hsign : (-1 : K) ^ ((i : ℕ) + (i : ℕ)) = 1 := by
    rw [← two_mul, pow_mul]
    simp
  simpa [hsign] using hc

/-- **Theorem `th: bl-properties` (d)**: over any field `K` of characteristic `0`, the algebraic
multiplicity of `0` as an eigenvalue of `bipartiteLaplacian T B K` is `1`. -/
theorem bipartiteLaplacian_charpoly_rootMultiplicity_zero {V K : Type*} [Field K] [CharZero K]
    {p : ℕ} {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) :
    (bipartiteLaplacian T B K).charpoly.rootMultiplicity 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (B.pos_of_isTree hT).ne'
  let L := bipartiteLaplacian T B K
  have hnz : L.charpoly ≠ 0 := (Matrix.charpoly_monic L).ne_zero
  have hge : 1 ≤ L.charpoly.rootMultiplicity 0 := by
    rw [Polynomial.le_rootMultiplicity_iff hnz, Polynomial.C_0, sub_zero, pow_one,
      Polynomial.X_dvd_iff]
    have hdet := Matrix.det_eq_sign_charpoly_coeff L
    rw [det_bipartiteLaplacian hT B] at hdet
    have hsign : (-1 : K) ^ Fintype.card (Fin (m + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp hdet.symm).resolve_left hsign
  have hle : L.charpoly.rootMultiplicity 0 ≤ 1 := by
    rw [Polynomial.rootMultiplicity_le_iff hnz, Polynomial.C_0, sub_zero]
    intro hdvd
    have hcoeff1 : L.charpoly.coeff 1 = 0 :=
      (Polynomial.X_pow_dvd_iff.mp hdvd) 1 (by omega)
    have hsum := Matrix.charpoly_coeff_eq_sum_minors L m (by simp)
    rw [Fintype.card_fin, show m + 1 - m = 1 from by omega] at hsum
    have hminors : (∑ s ∈ Finset.univ.powersetCard m,
        (L.submatrix (Subtype.val : s → Fin (m + 1)) Subtype.val).det) =
        ((m + 1 : ℕ) : K) := by
      have hconst : ∀ s ∈ Finset.univ.powersetCard m,
          (L.submatrix (Subtype.val : s → Fin (m + 1)) Subtype.val).det = 1 := fun s hs ↦
        det_principal_submatrix_erase_eq_one hT B hs
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_fin, Nat.choose_succ_self_right, nsmul_eq_mul, mul_one]
    rw [hminors] at hsum
    have hzero : (-1 : K) ^ m * ((m + 1 : ℕ) : K) = 0 := hsum.symm.trans hcoeff1
    have hsign : (-1 : K) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpos : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    exact hpos ((mul_eq_zero.mp hzero).resolve_left hsign)
  exact le_antisymm hle hge

end RankAndCharpoly

section EigenvectorSum

/-- **Theorem `th: bl-properties` (e)**: over any integral domain `R`, if `u` is an eigenvector of
`bipartiteLaplacian T B R` for a nonzero eigenvalue `lam ≠ 0`, then the entries of `u` sum to
`0`. -/
theorem bipartiteLaplacian_eigenvector_sum_eq_zero {V R : Type*} [CommRing R] [IsDomain R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) {u : Fin p → R} {lam : R}
    (hlam : lam ≠ 0) (hu : bipartiteLaplacian T B R *ᵥ u = lam • u) :
    ∑ i : Fin p, u i = 0 := by
  have hdot : lam * ∑ i : Fin p, u i = 0 := by
    calc
      lam * ∑ i : Fin p, u i = (fun _ : Fin p ↦ (1 : R)) ⬝ᵥ (lam • u) := by
        simp [dotProduct, Finset.mul_sum]
      _ = (fun _ : Fin p ↦ (1 : R)) ⬝ᵥ (bipartiteLaplacian T B R *ᵥ u) := by rw [hu]
      _ = ((fun _ : Fin p ↦ (1 : R)) ᵥ* bipartiteLaplacian T B R) ⬝ᵥ u :=
        Matrix.dotProduct_mulVec (fun _ : Fin p ↦ (1 : R)) (bipartiteLaplacian T B R) u
      _ = 0 := by rw [bipartiteLaplacian_vecMul_one (R := R) hT B, zero_dotProduct]
  exact (mul_eq_zero.mp hdot).resolve_left hlam

end EigenvectorSum

section CoronaIdentity

/-- Canonical standard bipartition of the corona tree `F.corona (⊤ : SimpleGraph (Fin 1))`
derived from the 2-coloring `hF.coloringTwo` of `F`. -/
noncomputable def coronaBipartition {p : ℕ} {F : SimpleGraph (Fin p)} (hF : F.IsTree) :
    StandardBipartition (F.corona (⊤ : SimpleGraph (Fin 1))) p := by
  classical
  let c := hF.coloringTwo
  let l : Fin p → Fin p ⊕ (Fin p × Fin 1) :=
    fun i ↦ if c i = 0 then .inl i else .inr (i, 0)
  let r : Fin p → Fin p ⊕ (Fin p × Fin 1) :=
    fun i ↦ if c i = 0 then .inr (i, 0) else .inl i
  let inv : Fin p ⊕ (Fin p × Fin 1) → Fin p ⊕ Fin p
    | .inl i => if c i = 0 then .inl i else .inr i
    | .inr (i, _) => if c i = 0 then .inr i else .inl i
  have hbij : Function.Bijective (Sum.elim l r) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
    · rintro (i | i) <;> dsimp [inv, l, r] <;> split_ifs with h <;> simp [h]
    · rintro (i | ⟨i, a⟩)
      · dsimp [inv, l, r]; split_ifs with h <;> simp [h]
      · obtain rfl : a = 0 := Fin.eq_zero a
        dsimp [inv, l, r]; split_ifs with h <;> simp [h]
  have hmem_l : ∀ x : Fin p ⊕ (Fin p × Fin 1), x ∈ Set.range l ↔
      match x with | .inl i => c i = 0 | .inr (i, _) => c i ≠ 0 := by
    rintro (i | ⟨i, a⟩)
    · refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hi ↦ ⟨i, by simp [l, hi]⟩⟩
      by_cases hj0 : c j = 0
      · simp only [l, hj0, ↓reduceIte, Sum.inl.injEq] at hj; exact hj ▸ hj0
      · simp [l, hj0] at hj
    · obtain rfl : a = 0 := Fin.eq_zero a
      refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hi ↦ ⟨i, by simp [l, hi]⟩⟩
      by_cases hj0 : c j = 0
      · simp [l, hj0] at hj
      · simp only [l, hj0, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hj; exact hj.1 ▸ hj0
  have hmem_r : ∀ x : Fin p ⊕ (Fin p × Fin 1), x ∈ Set.range r ↔
      match x with | .inl i => c i ≠ 0 | .inr (i, _) => c i = 0 := by
    rintro (i | ⟨i, a⟩)
    · refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hi ↦ ⟨i, by simp [r, hi]⟩⟩
      by_cases hj0 : c j = 0
      · simp [r, hj0] at hj
      · simp only [r, hj0, ↓reduceIte, Sum.inl.injEq] at hj; exact hj ▸ hj0
    · obtain rfl : a = 0 := Fin.eq_zero a
      refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hi ↦ ⟨i, by simp [r, hi]⟩⟩
      by_cases hj0 : c j = 0
      · simp only [r, hj0, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hj; exact hj.1 ▸ hj0
      · simp [r, hj0] at hj
  have hbip : (F.corona (⊤ : SimpleGraph (Fin 1))).IsBipartiteWith (Set.range l) (Set.range r) := by
    refine ⟨Set.disjoint_left.mpr fun x hxl hxr ↦ ?_, fun x y hxy ↦ ?_⟩
    · rcases x with i | ⟨i, a⟩
      · exact ((hmem_r (.inl i)).mp hxr) ((hmem_l (.inl i)).mp hxl)
      · exact ((hmem_l (.inr (i, a))).mp hxl) ((hmem_r (.inr (i, a))).mp hxr)
    · rcases x with i | ⟨i, a⟩ <;> rcases y with j | ⟨j, b⟩
      · have hij : F.Adj i j := corona_adj_inl_inl.mp hxy
        have hne : c i ≠ c j := c.valid hij
        by_cases hi0 : c i = 0
        · have hj0 : c j ≠ 0 := fun h ↦ hne (hi0.trans h.symm)
          exact Or.inl ⟨(hmem_l (.inl i)).mpr hi0, (hmem_r (.inl j)).mpr hj0⟩
        · have hj0 : c j = 0 := by
            have := (c i).isLt; have := (c j).isLt; exact Fin.ext (by omega)
          exact Or.inr ⟨(hmem_r (.inl i)).mpr hi0, (hmem_l (.inl j)).mpr hj0⟩
      · obtain rfl : i = j := corona_adj_inl_inr.mp hxy
        by_cases hi0 : c i = 0
        · exact Or.inl ⟨(hmem_l (.inl i)).mpr hi0, (hmem_r (.inr (i, b))).mpr hi0⟩
        · exact Or.inr ⟨(hmem_r (.inl i)).mpr hi0, (hmem_l (.inr (i, b))).mpr hi0⟩
      · obtain rfl : i = j := corona_adj_inr_inl.mp hxy
        by_cases hi0 : c i = 0
        · exact Or.inr ⟨(hmem_r (.inr (i, a))).mpr hi0, (hmem_l (.inl i)).mpr hi0⟩
        · exact Or.inl ⟨(hmem_l (.inr (i, a))).mpr hi0, (hmem_r (.inl i)).mpr hi0⟩
      · obtain ⟨_, htop⟩ := corona_adj_inr_inr.mp hxy
        exact absurd (Subsingleton.elim a b) htop
  refine ⟨l, r, hbij, hbip, fun i ↦ ?_⟩
  dsimp only [l, r]
  split_ifs <;> simp

@[simp] theorem coronaBipartition_l {p : ℕ} {F : SimpleGraph (Fin p)} (hF : F.IsTree)
    (i : Fin p) :
    (coronaBipartition hF).l i = if hF.coloringTwo i = 0 then .inl i else .inr (i, 0) := by
  classical
  rfl

@[simp] theorem coronaBipartition_r {p : ℕ} {F : SimpleGraph (Fin p)} (hF : F.IsTree)
    (i : Fin p) :
    (coronaBipartition hF).r i = if hF.coloringTwo i = 0 then .inr (i, 0) else .inl i := by
  classical
  rfl

private lemma top_fin_one_eq_bot : (⊤ : SimpleGraph (Fin 1)) = ⊥ := by
  ext a b
  simp [Subsingleton.elim a b]

private lemma isTree_corona_top_fin_one {p : ℕ} {F : SimpleGraph (Fin p)} (hF : F.IsTree) :
    (F.corona (⊤ : SimpleGraph (Fin 1))).IsTree := by
  rw [top_fin_one_eq_bot]
  exact hF.corona_bot (Fin 1)

private lemma ncard_neighborSet_corona_top_inl {p : ℕ} (F : SimpleGraph (Fin p))
    [DecidableRel F.Adj] (i : Fin p) :
    ((F.corona (⊤ : SimpleGraph (Fin 1))).neighborSet (.inl i)).ncard = F.degree i + 1 := by
  rw [neighborSet_corona_inl]
  have hdisj : Disjoint (Sum.inl '' F.neighborSet i : Set (Fin p ⊕ (Fin p × Fin 1)))
      (Sum.inr '' ({i} ×ˢ Set.univ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective,
    Set.ncard_prod, Set.ncard_singleton, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin, mul_one, ← ncard_neighborSet]

private lemma ncard_neighborSet_corona_top_inr {p : ℕ} (F : SimpleGraph (Fin p))
    (i : Fin p) (a : Fin 1) :
    ((F.corona (⊤ : SimpleGraph (Fin 1))).neighborSet (.inr (i, a))).ncard = 1 := by
  rw [neighborSet_corona_inr, show (⊤ : SimpleGraph (Fin 1)).neighborSet a = ∅ by
    ext b; simp [Subsingleton.elim a b], Set.prod_empty, Set.image_empty]
  simp

private lemma corona_top_adj_of_isAltPath {p : ℕ} {F : SimpleGraph (Fin p)} (hF : F.IsTree)
    {i j : Fin p} (hij : i ≠ j)
    (halt : IsAltPath (F.corona (⊤ : SimpleGraph (Fin 1))) (coronaBipartition hF).matching
      ((coronaBipartition hF).r i) ((coronaBipartition hF).l j)) :
    F.Adj i j := by
  let T := F.corona (⊤ : SimpleGraph (Fin 1))
  let B := coronaBipartition hF
  obtain ⟨w, hw_path, hwnil, hwodd, hwalt⟩ := (isAltPath_def T B.matching _ _).mp halt
  have hw_len_pos : 0 < w.length := Walk.not_nil_iff_lt_length.mp hwnil
  have hw_ne_one : w.length ≠ 1 := fun h1 ↦ by
    have hadj0 : B.matching.Adj (w.getVert 0) (w.getVert 1) :=
      (hwalt 0 (by omega)).mpr Even.zero
    have hw0 : w.getVert 0 = B.r i := Walk.getVert_zero w
    have hw1 : w.getVert 1 = B.l j := by
      have hg := Walk.getVert_length w
      rwa [h1] at hg
    rw [hw0, hw1, B.matching_adj_r_l] at hadj0
    exact hij hadj0
  have hw_ge_three : 3 ≤ w.length := by
    obtain ⟨t, ht⟩ := hwodd
    omega
  have hno_inr_internal : ∀ k : ℕ, 0 < k → k < w.length →
      ∃ u : Fin p, w.getVert k = .inl u := fun k hk0 hkL ↦ by
    rcases hk : w.getVert k with u | ⟨u, a⟩
    · exact ⟨u, rfl⟩
    · exfalso
      have hnb1 : T.Adj (.inr (u, a)) (w.getVert (k - 1)) := by
        rw [← hk]
        exact ((show k - 1 + 1 = k by omega) ▸
          w.adj_getVert_succ (by omega : k - 1 < w.length)).symm
      have hnb2 : T.Adj (.inr (u, a)) (w.getVert (k + 1)) := by
        rw [← hk]
        exact w.adj_getVert_succ hkL
      have hleaf : T.IsLeaf (.inr (u, a)) :=
        isLeaf_iff_ncard_neighborSet_eq_one.mpr (ncard_neighborSet_corona_top_inr F u a)
      have heq := hleaf.eq_of_adj hnb1 hnb2
      have hinj := hw_path.getVert_injOn (by simp; omega) (by simp; omega) heq
      omega
  have hw_eq_three : w.length = 3 := by
    by_contra hne3
    have hw_ge_five : 5 ≤ w.length := by
      obtain ⟨t, ht⟩ := hwodd
      omega
    obtain ⟨u₂, hu₂⟩ := hno_inr_internal 2 (by omega) (by omega)
    obtain ⟨u₃, hu₃⟩ := hno_inr_internal 3 (by omega) (by omega)
    have hM2 : B.matching.Adj (w.getVert 2) (w.getVert 3) :=
      (hwalt 2 (by omega)).mpr (by decide)
    rw [hu₂, hu₃] at hM2
    rcases (B.matching_adj_iff (.inl u₂) (.inl u₃)).mp hM2 with ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rw [coronaBipartition_l] at h1; rw [coronaBipartition_r] at h2
      split_ifs at h1 h2
    · rw [coronaBipartition_r] at h1; rw [coronaBipartition_l] at h2
      split_ifs at h1 h2
  obtain ⟨u₁, hu₁⟩ := hno_inr_internal 1 (by omega) (by omega)
  obtain ⟨u₂, hu₂⟩ := hno_inr_internal 2 (by omega) (by omega)
  have hM0 : B.matching.Adj (B.r i) (.inl u₁) := by
    have h0 := (hwalt 0 (by omega)).mpr Even.zero
    rwa [Walk.getVert_zero, hu₁] at h0
  have hM2 : B.matching.Adj (.inl u₂) (B.l j) := by
    have h2 := (hwalt 2 (by omega)).mpr (by decide)
    have hw3 : w.getVert 3 = B.l j := by
      have hg := Walk.getVert_length w
      rwa [hw_eq_three] at hg
    rwa [hu₂, hw3] at h2
  have hi_eq : i = u₁ := by
    rcases (B.matching_adj_iff (B.r i) (.inl u₁)).mp hM0 with ⟨k, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
    · exact absurd h1 (B.r_ne_l i k)
    · obtain rfl := B.r_injective h1
      rw [coronaBipartition_l] at h2
      split_ifs at h2
      exact (Sum.inl.inj h2).symm
  have hj_eq : j = u₂ := by
    rcases (B.matching_adj_iff (.inl u₂) (B.l j)).mp hM2 with ⟨k, ⟨_, h2⟩ | ⟨h1, h2⟩⟩
    · exact absurd h2 (B.l_ne_r j k)
    · obtain rfl := B.l_injective h2
      rw [coronaBipartition_r] at h1
      split_ifs at h1
      exact (Sum.inl.inj h1).symm
  have hadj12 : T.Adj (.inl u₁) (.inl u₂) := by
    rw [← hu₁, ← hu₂]
    exact w.adj_getVert_succ (by omega : 1 < w.length)
  rw [hi_eq, hj_eq]
  exact corona_adj_inl_inl.mp hadj12

/-- **Theorem `th: bl-properties` (f)**: the bipartite Laplacian of the corona tree
`F.corona (⊤ : SimpleGraph (Fin 1))` with respect to `coronaBipartition hF` equals
`F.lapMatrix R`. -/
theorem bipartiteLaplacian_corona {p : ℕ} {F : SimpleGraph (Fin p)} [DecidableRel F.Adj]
    (hF : F.IsTree) (R : Type*) [CommRing R] :
    bipartiteLaplacian (F.corona (⊤ : SimpleGraph (Fin 1))) (coronaBipartition hF) R =
      F.lapMatrix R := by
  let T := F.corona (⊤ : SimpleGraph (Fin 1))
  let B := coronaBipartition hF
  have hT : T.IsTree := isTree_corona_top_fin_one hF
  have hdeg_prod : ∀ i : Fin p,
      ((T.neighborSet (B.r i)).ncard : R) * ((T.neighborSet (B.l i)).ncard : R) =
        ((F.degree i : ℕ) : R) + 1 := fun i ↦ by
    dsimp only [B]
    rw [coronaBipartition_l, coronaBipartition_r]
    split_ifs
    · rw [ncard_neighborSet_corona_top_inr, ncard_neighborSet_corona_top_inl]
      push_cast; ring
    · rw [ncard_neighborSet_corona_top_inl, ncard_neighborSet_corona_top_inr]
      push_cast; ring
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [bipartiteLaplacian_apply_diag, hdeg_prod i, SimpleGraph.lapMatrix, Matrix.sub_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (F.loopless.irrefl i)]
    ring
  · rw [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply_ne _ hij, SimpleGraph.adjMatrix_apply, zero_sub]
    by_cases hadjF : F.Adj i j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadjF h]
      have hne_c : hF.coloringTwo i ≠ hF.coloringTwo j := hF.coloringTwo.valid hadjF
      by_cases hi0 : hF.coloringTwo i = 0
      · have hj0 : hF.coloringTwo j ≠ 0 := fun h ↦ hne_c (hi0.trans h.symm)
        have hri : B.r i = .inr (i, 0) := by simp [B, hi0]
        have hlj : B.l j = .inr (j, 0) := by simp [B, hj0]
        have hev : IsEvenAltPath T B.matching (B.r i) (B.l j) := by
          rw [hri, hlj, isEvenAltPath_def]
          have ha0 : T.Adj (.inr (i, 0)) (.inl i) := rfl
          have ha1 : T.Adj (.inl i) (.inl j) := hadjF
          have ha2 : T.Adj (.inl j) (.inr (j, 0)) := rfl
          let w : T.Walk (.inr (i, 0)) (.inr (j, 0)) :=
            Walk.cons ha0 (Walk.cons ha1 (Walk.cons ha2 Walk.nil))
          have hnod : ([(.inr (i, 0)), (.inl i), (.inl j), (.inr (j, 0))] :
              List (Fin p ⊕ (Fin p × Fin 1))).Nodup := by
            simp [hij]
          refine ⟨w, Walk.IsPath.mk' hnod, Walk.not_nil_cons,
            by simp only [w, Walk.length_cons, Walk.length_nil]; decide, fun t ht ↦ ?_,
            by simp only [w, Walk.length_cons, Walk.length_nil]; decide⟩
          rcases t with _ | _ | _ | t
          · have hm : B.matching.Adj (.inr (i, 0)) (.inl i) := by
              rw [← hri, show (.inl i : Fin p ⊕ _) = B.l i by simp [B, hi0]]
              exact (B.matching_adj_r_l i i).mpr rfl
            simpa [w] using hm
          · have hnm : ¬B.matching.Adj (.inl i) (.inl j) := by
              rw [show (.inl i : Fin p ⊕ _) = B.l i by simp [B, hi0],
                show (.inl j : Fin p ⊕ _) = B.r j by simp [B, hj0]]
              exact (B.matching_adj_l_r i j).not.mpr hij
            simpa [w] using hnm
          · have hm : B.matching.Adj (.inl j) (.inr (j, 0)) := by
              rw [← hlj, show (.inl j : Fin p ⊕ _) = B.r j by simp [B, hj0]]
              exact (B.matching_adj_r_l j j).mpr rfl
            simpa [w] using hm
          · simp [w] at ht; omega
        rw [isAcyclic_bipartiteLaplacian_apply_of_even hT.isAcyclic B R hij hev, hri, hlj,
          ncard_neighborSet_corona_top_inr, ncard_neighborSet_corona_top_inr]
        norm_num
      · have hj0 : hF.coloringTwo j = 0 := by
          have := (hF.coloringTwo i).isLt; have := (hF.coloringTwo j).isLt; exact Fin.ext (by omega)
        have hri : B.r i = .inl i := by simp [B, hi0]
        have hlj : B.l j = .inl j := by simp [B, hj0]
        have hadjT : T.Adj (B.r i) (B.l j) := by rw [hri, hlj]; exact hadjF
        exact isAcyclic_bipartiteLaplacian_apply_of_adj_ne hT.isAcyclic B R hij hadjT
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadjF, neg_zero]
      have hnalt : ¬IsAltPath T B.matching (B.r i) (B.l j) := fun h ↦
        hadjF (corona_top_adj_of_isAltPath hF hij h)
      have hnadj : ¬T.Adj (B.r i) (B.l j) := by
        dsimp only [B]; rw [coronaBipartition_r, coronaBipartition_l]
        split_ifs <;> simp [T, hadjF, hij]
      exact bipartiteLaplacian_apply_of_else T B R hij hnalt hnadj

private lemma bipartition_side_eq_or_swap {V : Type*} {p : ℕ} {T : SimpleGraph V} (hT : T.IsTree)
    (B₁ B₂ : StandardBipartition T p) :
    (∀ u : V, u ∈ Set.range B₁.l ↔ u ∈ Set.range B₂.l) ∨
      (∀ u : V, u ∈ Set.range B₁.l ↔ u ∈ Set.range B₂.r) := by
  have hpos : 0 < p := B₁.pos_of_isTree hT
  let i₀ : Fin p := ⟨0, hpos⟩
  have hwalk : ∀ {a b : V} (w : T.Walk a b),
      (a ∈ Set.range B₁.l ↔ a ∈ Set.range B₂.l) →
      (b ∈ Set.range B₁.l ↔ b ∈ Set.range B₂.l) := fun w ha ↦ by
    induction w with
    | nil => exact ha
    | @cons x y z hxy _ ih =>
      apply ih
      have h1 : x ∈ Set.range B₁.l ↔ y ∉ Set.range B₁.l :=
        ⟨fun hx hy ↦ by
          obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact B₁.not_adj_l_l a b hxy,
         fun hny ↦ by
           have hyR := B₁.mem_range_r_iff_notMem_range_l.mpr hny
           exact B₁.isBipartiteWith.mem_of_mem_adj' hyR hxy⟩
      have h2 : x ∈ Set.range B₂.l ↔ y ∉ Set.range B₂.l :=
        ⟨fun hx hy ↦ by
          obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact B₂.not_adj_l_l a b hxy,
         fun hny ↦ by
           have hyR := B₂.mem_range_r_iff_notMem_range_l.mpr hny
           exact B₂.isBipartiteWith.mem_of_mem_adj' hyR hxy⟩
      rw [h1, h2] at ha
      exact not_iff_not.mp ha
  have hwalk' : ∀ {a b : V} (w : T.Walk a b),
      (a ∈ Set.range B₁.l ↔ a ∈ Set.range B₂.r) →
      (b ∈ Set.range B₁.l ↔ b ∈ Set.range B₂.r) := fun w ha ↦ by
    induction w with
    | nil => exact ha
    | @cons x y z hxy _ ih =>
      apply ih
      have h1 : x ∈ Set.range B₁.l ↔ y ∉ Set.range B₁.l :=
        ⟨fun hx hy ↦ by
          obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact B₁.not_adj_l_l a b hxy,
         fun hny ↦ B₁.isBipartiteWith.mem_of_mem_adj'
           (B₁.mem_range_r_iff_notMem_range_l.mpr hny) hxy⟩
      have h2 : x ∈ Set.range B₂.r ↔ y ∉ Set.range B₂.r :=
        ⟨fun hx hy ↦ by
          obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact B₂.not_adj_r_r a b hxy,
         fun hny ↦ B₂.isBipartiteWith.mem_of_mem_adj
           (B₂.mem_range_l_iff_notMem_range_r.mpr hny) hxy.symm⟩
      rw [h1, h2] at ha
      exact not_iff_not.mp ha
  rcases B₂.mem_or_mem (B₁.l i₀) with hl | hr
  · left; intro u
    obtain ⟨w⟩ := hT.connected (B₁.l i₀) u
    exact hwalk w (iff_of_true (B₁.l_mem_range_l i₀) hl)
  · right; intro u
    obtain ⟨w⟩ := hT.connected (B₁.l i₀) u
    exact hwalk' w (iff_of_true (B₁.l_mem_range_l i₀) hr)

/-- **Theorem `th: bl-properties` (f), isomorphism-invariant form**: for any standard bipartition
`B` of a tree `T` isomorphic to `F.corona (⊤ : SimpleGraph (Fin 1))`, `bipartiteLaplacian T B R`
equals `(F.lapMatrix R).submatrix σ σ` for some permutation `σ : Equiv.Perm (Fin p)`. -/
theorem bipartiteLaplacian_eq_lapMatrix_of_iso_corona {V : Type*} {p : ℕ} {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T p) {F : SimpleGraph (Fin p)} [DecidableRel F.Adj]
    (hF : F.IsTree) (e : T ≃g F.corona (⊤ : SimpleGraph (Fin 1))) (R : Type*) [CommRing R] :
    ∃ σ : Equiv.Perm (Fin p), bipartiteLaplacian T B R = (F.lapMatrix R).submatrix σ σ := by
  have := Finite.of_equiv _ B.equiv
  let B₀ : StandardBipartition T p := (coronaBipartition hF).isoMap e.symm
  have hM : B.matching = B₀.matching :=
    isPerfectMatching_eq hT B.matching_isPerfectMatching B₀.matching_isPerfectMatching
  have hL₀ : bipartiteLaplacian T B₀ R = F.lapMatrix R := by
    dsimp only [B₀]
    have h1 := bipartiteLaplacian_isoMap e.symm (coronaBipartition hF) R
    rw [h1, bipartiteLaplacian_corona hF R]
  rcases bipartition_side_eq_or_swap hT B B₀ with hsame | hswap
  · have hpair : ∀ i : Fin p, ∃ j : Fin p, B.l i = B₀.l j ∧ B.r i = B₀.r j := fun i ↦ by
      have hadj : B₀.matching.Adj (B.l i) (B.r i) :=
        hM ▸ (B.matching_adj_l_r i i).mpr rfl
      rcases (B₀.matching_adj_iff _ _).mp hadj with ⟨j, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
      · exact ⟨j, h1, h2⟩
      · exfalso
        have hmem := (hsame (B.l i)).mp (B.l_mem_range_l i)
        rw [h1] at hmem
        exact B₀.r_notMem_range_l j hmem
    choose f hf using hpair
    have hfinj : Function.Injective f := fun i₁ i₂ h ↦
      B.l_injective ((hf i₁).1.trans (congrArg B₀.l h |>.trans (hf i₂).1.symm))
    let σ : Equiv.Perm (Fin p) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hB : B = B₀.reindex σ := by
      ext i
      · simp [σ, hf i]
      · simp [σ, hf i]
    refine ⟨σ, ?_⟩
    rw [hB, bipartiteLaplacian_reindex, Matrix.reindex_apply, Equiv.symm_symm, hL₀]
  · have hpair : ∀ i : Fin p, ∃ j : Fin p, B.l i = B₀.r j ∧ B.r i = B₀.l j := fun i ↦ by
      have hadj : B₀.matching.Adj (B.l i) (B.r i) :=
        hM ▸ (B.matching_adj_l_r i i).mpr rfl
      rcases (B₀.matching_adj_iff _ _).mp hadj with ⟨j, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
      · exfalso
        have hmem := (hswap (B.l i)).mp (B.l_mem_range_l i)
        rw [h1] at hmem
        exact B₀.l_notMem_range_r j hmem
      · exact ⟨j, h1, h2⟩
    choose f hf using hpair
    have hfinj : Function.Injective f := fun i₁ i₂ h ↦
      B.l_injective ((hf i₁).1.trans (congrArg B₀.r h |>.trans (hf i₂).1.symm))
    let σ : Equiv.Perm (Fin p) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hB : B = B₀.swap.reindex σ := by
      ext i
      · simp [σ, hf i]
      · simp [σ, hf i]
    refine ⟨σ, ?_⟩
    rw [hB, bipartiteLaplacian_reindex, Matrix.reindex_apply, Equiv.symm_symm,
      bipartiteLaplacian_swap, hL₀, F.isSymm_lapMatrix R |>.eq]

end CoronaIdentity

section SymmetryCharacterization

private lemma ncard_neighborSet_pos_of_bipartition {V : Type*} {p : ℕ} {T : SimpleGraph V}
    (B : StandardBipartition T p) (v : V) : 1 ≤ (T.neighborSet v).ncard := by
  have := Finite.of_equiv _ B.equiv
  have hne : (T.neighborSet v).Nonempty := by
    obtain ⟨i | i, rfl⟩ := B.bij.surjective v
    · exact ⟨B.r i, B.adj_diag i⟩
    · exact ⟨B.l i, (B.adj_diag i).symm⟩
  exact (Set.ncard_pos (Set.toFinite _)).mpr hne

private lemma exists_leaf_in_pair_of_isSymm {V R : Type*} [CommRing R] [CharZero R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p)
    (hsymm : (bipartiteLaplacian T B R).IsSymm) (k : Fin p) :
    (T.neighborSet (B.l k)).ncard = 1 ∨ (T.neighborSet (B.r k)).ncard = 1 := by
  have := Finite.of_equiv _ B.equiv
  by_contra hnot
  push Not at hnot
  have hl1 : 1 ≤ (T.neighborSet (B.l k)).ncard := ncard_neighborSet_pos_of_bipartition B (B.l k)
  have hr1 : 1 ≤ (T.neighborSet (B.r k)).ncard := ncard_neighborSet_pos_of_bipartition B (B.r k)
  have hl2 : 1 < (T.neighborSet (B.l k)).ncard := by omega
  have hr2 : 1 < (T.neighborSet (B.r k)).ncard := by omega
  obtain ⟨x, hx_mem, hx_ne⟩ := Set.exists_ne_of_one_lt_ncard hl2 (B.r k)
  obtain ⟨y, hy_mem, hy_ne⟩ := Set.exists_ne_of_one_lt_ncard hr2 (B.l k)
  have hxR : x ∈ Set.range B.r :=
    B.isBipartiteWith.mem_of_mem_adj (B.l_mem_range_l k) hx_mem
  have hyL : y ∈ Set.range B.l :=
    B.isBipartiteWith.mem_of_mem_adj' (B.r_mem_range_r k) (T.adj_symm hy_mem)
  obtain ⟨a, rfl⟩ := hxR
  obtain ⟨b, rfl⟩ := hyL
  have hx_adj : T.Adj (B.l k) (B.r a) := hx_mem
  have hy_adj : T.Adj (B.r k) (B.l b) := hy_mem
  have hak : a ≠ k := fun h ↦ hx_ne (congrArg B.r h)
  have hbk : b ≠ k := fun h ↦ hy_ne (congrArg B.l h)
  have hab : a ≠ b := by
    rintro rfl
    let w : T.Walk (B.l k) (B.r k) :=
      Walk.cons hx_adj (Walk.cons (B.adj_diag a).symm (Walk.cons (T.adj_symm hy_adj) Walk.nil))
    have hnod : ([B.l k, B.r a, B.l a, B.r k] : List V).Nodup := by
      simp [B.l_ne_r, B.r_ne_l, hak, hak.symm]
    have hp1 : w.IsPath := Walk.IsPath.mk' hnod
    have hp2 : (Walk.cons (B.adj_diag k) Walk.nil).IsPath := Walk.IsPath.of_adj (B.adj_diag k)
    have hlen := congrArg (fun p : T.Path (B.l k) (B.r k) ↦ p.val.length)
      ((hT.isAcyclic.subsingleton_path (B.l k) (B.r k)).elim ⟨w, hp1⟩ ⟨_, hp2⟩)
    dsimp only at hlen
    simp only [w, Walk.length_cons, Walk.length_nil] at hlen
    omega
  let w₁ : T.Walk (B.r a) (B.l b) :=
    Walk.cons (T.adj_symm hx_adj)
      (Walk.cons (B.adj_diag k) (Walk.cons hy_adj Walk.nil))
  have hnod₁ : ([B.r a, B.l k, B.r k, B.l b] : List V).Nodup := by
    simp [B.l_ne_r, B.r_ne_l, hak, hbk.symm]
  have hp₁ : w₁.IsPath := Walk.IsPath.mk' hnod₁
  have hnadj : ¬T.Adj (B.r a) (B.l b) := fun hadj ↦ by
    have hp_adj : (Walk.cons hadj Walk.nil).IsPath := Walk.IsPath.of_adj hadj
    have hlen := congrArg (fun p : T.Path (B.r a) (B.l b) ↦ p.val.length)
      ((hT.isAcyclic.subsingleton_path (B.r a) (B.l b)).elim ⟨w₁, hp₁⟩ ⟨_, hp_adj⟩)
    dsimp only at hlen
    simp only [w₁, Walk.length_cons, Walk.length_nil] at hlen
    omega
  have hnalt : ¬IsAltPath T B.matching (B.r a) (B.l b) := by
    intro h
    rw [isAltPath_def] at h
    rcases h with ⟨p, hp, _, _, halt⟩
    have hpeq : p = w₁ := Subtype.mk.inj
      ((hT.isAcyclic.subsingleton_path (B.r a) (B.l b)).elim ⟨p, hp⟩ ⟨w₁, hp₁⟩)
    subst hpeq
    have h0 := (halt 0 (by simp [w₁])).mpr Even.zero
    simp only [w₁, Walk.getVert_zero, Walk.getVert_cons_succ, B.matching_adj_r_l] at h0
    exact hak h0
  have hLab : bipartiteLaplacian T B R a b = 0 :=
    bipartiteLaplacian_apply_of_else T B R hab hnalt hnadj
  let w₂ : T.Walk (B.r b) (B.l a) :=
    Walk.cons (B.adj_diag b).symm
      (Walk.cons (T.adj_symm hy_adj)
        (Walk.cons (B.adj_diag k).symm
          (Walk.cons hx_adj
            (Walk.cons (B.adj_diag a).symm Walk.nil))))
  have hnod₂ : ([B.r b, B.l b, B.r k, B.l k, B.r a, B.l a] : List V).Nodup := by
    simp [B.l_ne_r, B.r_ne_l, hak.symm, hbk, hab.symm]
  have hodd : IsOddAltPath T B.matching (B.r b) (B.l a) := by
    rw [isOddAltPath_def]
    refine ⟨w₂, Walk.IsPath.mk' hnod₂, Walk.not_nil_cons,
      by simp only [w₂, Walk.length_cons, Walk.length_nil]; decide, fun i hi ↦ ?_,
      by simp only [w₂, Walk.length_cons, Walk.length_nil]; decide⟩
    rcases i with _ | _ | _ | _ | _ | i
    · simp only [w₂, Walk.getVert_zero, Walk.getVert_cons_succ, show Even 0 by decide, iff_true]
      exact (B.matching_adj_r_l b b).mpr rfl
    · simp only [w₂, Walk.getVert_cons_succ, Walk.getVert_zero, show ¬Even 1 by decide, iff_false]
      exact (B.matching_adj_l_r b k).not.mpr hbk
    · simp only [w₂, Walk.getVert_cons_succ, show Even 2 by decide, iff_true]
      exact (B.matching_adj_r_l k k).mpr rfl
    · simp only [w₂, Walk.getVert_cons_succ, show ¬Even 3 by decide, iff_false]
      exact (B.matching_adj_l_r k a).not.mpr hak.symm
    · simp only [w₂, Walk.getVert_cons_succ, show Even 4 by decide, iff_true]
      exact (B.matching_adj_r_l a a).mpr rfl
    · simp only [w₂, Walk.length_cons, Walk.length_nil] at hi
      omega
  have hLba : bipartiteLaplacian T B R b a =
      ((T.neighborSet (B.r b)).ncard : R) * ((T.neighborSet (B.l a)).ncard : R) :=
    bipartiteLaplacian_apply_of_odd T B R hab.symm hodd
  have hsymm_ab : bipartiteLaplacian T B R b a = bipartiteLaplacian T B R a b :=
    congrFun (congrFun hsymm.eq a) b
  rw [hLba, hLab] at hsymm_ab
  have hpos_rb : 0 < (T.neighborSet (B.r b)).ncard := ncard_neighborSet_pos_of_bipartition B (B.r b)
  have hpos_la : 0 < (T.neighborSet (B.l a)).ncard := ncard_neighborSet_pos_of_bipartition B (B.l a)
  have hprod_ne : (((T.neighborSet (B.r b)).ncard * (T.neighborSet (B.l a)).ncard : ℕ) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos hpos_rb hpos_la).ne'
  apply hprod_ne
  simpa [Nat.cast_mul] using hsymm_ab

/-- **Theorem `th: bl-properties` (g)**: over any characteristic-zero commutative ring `R`,
`bipartiteLaplacian T B R` is symmetric if and only if `T` is isomorphic to the corona tree
`F.corona (⊤ : SimpleGraph (Fin 1))` for some `p`-vertex tree `F`. -/
theorem isSymm_bipartiteLaplacian_iff_exists_corona {V R : Type*} [CommRing R] [CharZero R]
    {p : ℕ} {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) :
    (bipartiteLaplacian T B R).IsSymm ↔
      ∃ F : SimpleGraph (Fin p), F.IsTree ∧ Nonempty (T ≃g F.corona (⊤ : SimpleGraph (Fin 1))) := by
  classical
  refine ⟨fun hsymm ↦ ?_, ?_⟩
  · have hpos : 0 < p := B.pos_of_isTree hT
    rcases Nat.eq_or_lt_of_le hpos with hp1 | hp2
    · obtain rfl : 1 = p := hp1
      refine ⟨⊥, ⟨⟨fun x y ↦ by rw [Subsingleton.elim x y]⟩,
        SimpleGraph.isAcyclic_bot⟩, ⟨?_⟩⟩
      have hV : ∀ v : V, v = B.l 0 ∨ v = B.r 0 := fun v ↦ by
        obtain ⟨i | i, rfl⟩ := B.bij.surjective v <;> simp [Fin.eq_zero i]
      refine
        { toFun := fun v ↦ if v = B.l 0 then .inl 0 else .inr (0, 0)
          invFun := fun | .inl _ => B.l 0 | .inr _ => B.r 0
          left_inv := fun v ↦ by rcases hV v with rfl | rfl <;> simp [B.r_ne_l]
          right_inv := fun
            | .inl i => by simp [Fin.eq_zero i]
            | .inr (i, a) => by simp [Fin.eq_zero i, Fin.eq_zero a, B.r_ne_l]
          map_rel_iff' := fun {u v} ↦ by
            rcases hV u with rfl | rfl <;> rcases hV v with rfl | rfl <;>
              simp [B.r_ne_l, B.adj_diag 0, (B.adj_diag 0).symm] }
    · have := Finite.of_equiv _ B.equiv
      have := Fintype.ofEquiv _ B.equiv
      have hdeg1 := exists_leaf_in_pair_of_isSymm hT B hsymm
      have hnot_both : ∀ k : Fin p,
          ¬((T.neighborSet (B.l k)).ncard = 1 ∧ (T.neighborSet (B.r k)).ncard = 1) := by
        intro k ⟨hl1, hr1⟩
        have hl_leaf : T.IsLeaf (B.l k) := isLeaf_iff_ncard_neighborSet_eq_one.mpr hl1
        have hr_leaf : T.IsLeaf (B.r k) := isLeaf_iff_ncard_neighborSet_eq_one.mpr hr1
        have hreach : ∀ {a b : V} (w : T.Walk a b),
            a ∈ ({B.l k, B.r k} : Set V) → b ∈ ({B.l k, B.r k} : Set V) := fun w ha ↦ by
          induction w with
          | nil => exact ha
          | @cons x y z hxy _ ih =>
            apply ih
            rcases ha with rfl | rfl
            · exact Or.inr (hl_leaf.eq_of_adj hxy (B.adj_diag k))
            · exact Or.inl (hr_leaf.eq_of_adj hxy (B.adj_diag k).symm)
        let j : Fin p := if k = ⟨0, hpos⟩ then ⟨1, hp2⟩ else ⟨0, hpos⟩
        have hjk : j ≠ k := by
          dsimp only [j]
          split_ifs with hk
          · rw [hk]; exact Fin.ne_of_val_ne (by simp)
          · exact Ne.symm hk
        obtain ⟨w⟩ := hT.connected (B.l k) (B.l j)
        rcases hreach w (Or.inl rfl) with heq | heq
        · exact hjk (B.l_injective heq)
        · exact B.l_ne_r j k heq
      let stem : Fin p → V := fun k ↦
        if (T.neighborSet (B.l k)).ncard = 1 then B.r k else B.l k
      let leaf : Fin p → V := fun k ↦
        if (T.neighborSet (B.l k)).ncard = 1 then B.l k else B.r k
      have hadj_sl : ∀ k : Fin p, T.Adj (stem k) (leaf k) := fun k ↦ by
        dsimp only [stem, leaf]; split_ifs <;> [exact (B.adj_diag k).symm; exact B.adj_diag k]
      have hleaf_isLeaf : ∀ k : Fin p, T.IsLeaf (leaf k) := fun k ↦ by
        dsimp only [leaf]
        split_ifs with hl1
        · exact isLeaf_iff_ncard_neighborSet_eq_one.mpr hl1
        · exact isLeaf_iff_ncard_neighborSet_eq_one.mpr ((hdeg1 k).resolve_left hl1)
      have hstem_not_leaf : ∀ k : Fin p, ¬T.IsLeaf (stem k) := fun k hleaf ↦ by
        have hs1 := isLeaf_iff_ncard_neighborSet_eq_one.mp hleaf
        dsimp only [stem] at hs1
        split_ifs at hs1 with hl1
        · exact hnot_both k ⟨hl1, hs1⟩
        · exact hl1 hs1
      have hsl_bij : Function.Bijective (Sum.elim stem leaf) := by
        let inv : V → Fin p ⊕ Fin p := fun v ↦
          match B.equiv.symm v with
          | .inl k => if (T.neighborSet (B.l k)).ncard = 1 then .inr k else .inl k
          | .inr k => if (T.neighborSet (B.l k)).ncard = 1 then .inl k else .inr k
        refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
        · rintro (k | k) <;> simp only [inv, stem, leaf, Sum.elim_inl, Sum.elim_inr] <;>
            split_ifs <;>
            simp only [StandardBipartition.equiv_symm_l, StandardBipartition.equiv_symm_r] <;>
            split_ifs <;> rfl
        · intro v
          rcases B.bij.surjective v with ⟨k | k, rfl⟩ <;>
            simp only [inv, stem, leaf, Sum.elim_inl, Sum.elim_inr,
              StandardBipartition.equiv_symm_l, StandardBipartition.equiv_symm_r] <;>
            split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> rfl
      have hstem_inj : Function.Injective stem := hsl_bij.injective.comp Sum.inl_injective
      have hcard3 : 3 ≤ Nat.card V := by
        rw [Nat.card_eq_fintype_card, B.card_eq_two_mul]
        omega
      let F : SimpleGraph (Fin p) :=
        { Adj := fun i j ↦ T.Adj (stem i) (stem j)
          symm := ⟨fun _ _ h ↦ h.symm⟩
          loopless := ⟨fun _ h ↦ T.loopless.irrefl _ h⟩ }
      have hcompl_eq : ∀ x : V, x ∈ T.leafSetᶜ ↔ ∃ k : Fin p, x = stem k := fun x ↦ by
        obtain ⟨k | k, rfl⟩ := hsl_bij.surjective x
        · exact ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ hstem_not_leaf k⟩
        · refine ⟨fun h ↦ absurd (hleaf_isLeaf k) h, fun ⟨j, hj⟩ ↦ ?_⟩
          exfalso; exact Sum.inr_ne_inl (hsl_bij.injective hj)
      let eStem : F ≃g T.induce T.leafSetᶜ :=
        { toFun := fun k ↦ ⟨stem k, hstem_not_leaf k⟩
          invFun := fun x ↦ (hcompl_eq x.1).mp x.2 |>.choose
          left_inv := fun k ↦
            hstem_inj ((hcompl_eq (stem k)).mp (hstem_not_leaf k) |>.choose_spec.symm)
          right_inv := fun x ↦ Subtype.ext ((hcompl_eq x.1).mp x.2 |>.choose_spec.symm)
          map_rel_iff' := Iff.rfl }
      have hF : F.IsTree := eStem.isTree_iff.mpr (hT.isTree_induce_compl_leafSet hcard3)
      let gEquiv : Fin p ⊕ (Fin p × Fin 1) ≃ V :=
        { toFun := fun | .inl i => stem i | .inr (i, _) => leaf i
          invFun := fun v ↦ match Equiv.ofBijective _ hsl_bij |>.symm v with
            | .inl i => .inl i | .inr i => .inr (i, 0)
          left_inv := by
            rintro (i | ⟨i, a⟩)
            · dsimp only
              have hL : (Equiv.ofBijective _ hsl_bij).symm (stem i) = .inl i :=
                (Equiv.ofBijective _ hsl_bij).symm_apply_apply (.inl i)
              rw [hL]
            · obtain rfl : a = 0 := Fin.eq_zero a
              dsimp only
              have hR : (Equiv.ofBijective _ hsl_bij).symm (leaf i) = .inr i :=
                (Equiv.ofBijective _ hsl_bij).symm_apply_apply (.inr i)
              rw [hR]
          right_inv := fun v ↦ by
            dsimp only
            have hv := (Equiv.ofBijective _ hsl_bij).apply_symm_apply v
            cases h : (Equiv.ofBijective _ hsl_bij).symm v with
            | inl i => rw [h] at hv; exact hv
            | inr i => rw [h] at hv; exact hv }
      have gIso : F.corona (⊤ : SimpleGraph (Fin 1)) ≃g T :=
        { toEquiv := gEquiv
          map_rel_iff' := fun {x y} ↦ by
            rcases x with i | ⟨i, a⟩ <;> rcases y with j | ⟨j, b⟩
            · exact Iff.rfl
            · refine ⟨fun hij ↦ ?_, fun h ↦ ?_⟩
              · have huniq := (hleaf_isLeaf j).eq_of_adj hij.symm (hadj_sl j).symm
                exact hstem_inj huniq
              · obtain rfl : i = j := h
                exact hadj_sl i
            · refine ⟨fun hij ↦ ?_, fun h ↦ ?_⟩
              · have huniq := (hleaf_isLeaf i).eq_of_adj hij (hadj_sl i).symm
                exact (hstem_inj huniq).symm
              · obtain rfl : i = j := h
                exact (hadj_sl i).symm
            · refine ⟨fun h ↦ False.elim (hT.connected.not_adj_of_isLeaf_of_isLeaf hcard3
                  (hleaf_isLeaf i) (hleaf_isLeaf j) h),
                fun ⟨_, htop⟩ ↦ absurd (Subsingleton.elim a b) htop⟩ }
      exact ⟨F, hF, ⟨gIso.symm⟩⟩
  · rintro ⟨F, hF, ⟨e⟩⟩
    obtain ⟨σ, hσ⟩ := bipartiteLaplacian_eq_lapMatrix_of_iso_corona hT B hF e R
    rw [Matrix.IsSymm, hσ, Matrix.transpose_submatrix, (F.isSymm_lapMatrix R).eq]

end SymmetryCharacterization

section BundledPropertiesAndWitnesses

/-- **Bundled Theorem `th: bl-properties` (a)--(g)** over a field `K` of characteristic `0`. -/
theorem bipartiteLaplacian_properties {V K : Type*} [Field K] [CharZero K] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) :
    (bipartiteLaplacian T B K *ᵥ (fun _ ↦ 1) = 0 ∧
      (fun _ ↦ 1) ᵥ* bipartiteLaplacian T B K = 0) ∧
    (bipartiteLaplacian T B K).adjugate = Matrix.of (fun _ _ ↦ (1 : K)) ∧
    (bipartiteLaplacian T B K).rank = p - 1 ∧
    (bipartiteLaplacian T B K).charpoly.rootMultiplicity 0 = 1 ∧
    (∀ (u : Fin p → K) (lam : K), lam ≠ 0 →
      bipartiteLaplacian T B K *ᵥ u = lam • u → ∑ i : Fin p, u i = 0) ∧
    (∀ (F : SimpleGraph (Fin p)) [DecidableRel F.Adj], F.IsTree →
      ∀ (_e : T ≃g F.corona (⊤ : SimpleGraph (Fin 1))),
        ∃ σ : Equiv.Perm (Fin p), bipartiteLaplacian T B K = (F.lapMatrix K).submatrix σ σ) ∧
    ((bipartiteLaplacian T B K).IsSymm ↔
      ∃ F : SimpleGraph (Fin p), F.IsTree ∧
        Nonempty (T ≃g F.corona (⊤ : SimpleGraph (Fin 1)))) :=
  ⟨⟨bipartiteLaplacian_mulVec_one hT B, bipartiteLaplacian_vecMul_one hT B⟩,
    bipartiteLaplacian_adjugate hT B,
    bipartiteLaplacian_rank hT B,
    bipartiteLaplacian_charpoly_rootMultiplicity_zero hT B,
    fun _ _ hlam hu ↦ bipartiteLaplacian_eigenvector_sum_eq_zero hT B hlam hu,
    fun _ _ hF e ↦ bipartiteLaplacian_eq_lapMatrix_of_iso_corona hT B hF e K,
    isSymm_bipartiteLaplacian_iff_exists_corona hT B⟩

/-- `pathGraph 4` is isomorphic to `(pathGraph 2).corona (⊤ : SimpleGraph (Fin 1))`. -/
theorem pathGraphFour_iso_corona :
    Nonempty (pathGraph 4 ≃g (pathGraph 2).corona (⊤ : SimpleGraph (Fin 1))) := by
  have heq : (⊥ : SimpleGraph (Fin 1)) = ⊤ := top_fin_one_eq_bot.symm
  exact ⟨heq ▸ pathGraphTwoCoronaBotFinOneIso.symm⟩

/-- Non-vacuity witness on `pathGraphFourBipartition` (`p = 2`): symmetric bipartite Laplacian
with all-ones adjugate, rank `1`, and eigenvalue `0` of algebraic multiplicity `1`. -/
theorem pathGraphFour_bipartiteLaplacian_props :
    let L := bipartiteLaplacian (pathGraph 4) pathGraphFourBipartition ℚ
    L.IsSymm ∧ L.adjugate = Matrix.of (fun _ _ ↦ (1 : ℚ)) ∧ L.rank = 1 ∧
      L.charpoly.rootMultiplicity 0 = 1 := by
  have hT : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
  exact ⟨(isSymm_bipartiteLaplacian_iff_exists_corona hT pathGraphFourBipartition).mpr
      ⟨pathGraph 2, isTree_pathGraph.mpr (by decide), pathGraphFour_iso_corona⟩,
    bipartiteLaplacian_adjugate hT pathGraphFourBipartition,
    by simpa using bipartiteLaplacian_rank (K := ℚ) hT pathGraphFourBipartition,
    bipartiteLaplacian_charpoly_rootMultiplicity_zero (K := ℚ) hT pathGraphFourBipartition⟩

/-- Standard bipartition of `pathGraph 6` (`0 - 1 - 2 - 3 - 4 - 5`) with `l = ![0, 2, 4]` and
`r = ![1, 3, 5]`. -/
def pathGraphSixBipartition : StandardBipartition (pathGraph 6) 3 where
  l := ![0, 2, 4]
  r := ![1, 3, 5]
  bij := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      rcases x with i | i <;> rcases y with j | j <;>
        fin_cases i <;> fin_cases j <;> simp_all
    · intro v; fin_cases v
      · exact ⟨.inl 0, rfl⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inl 1, rfl⟩
      · exact ⟨.inr 1, rfl⟩
      · exact ⟨.inl 2, rfl⟩
      · exact ⟨.inr 2, rfl⟩
  isBipartiteWith := by
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · rintro v ⟨i, rfl⟩ ⟨j, hj⟩
      fin_cases i <;> fin_cases j <;> simp_all
    · intro u v huv
      rw [pathGraph_adj] at huv
      fin_cases u <;> fin_cases v <;> simp_all
  adj_diag i := by fin_cases i <;> simp [pathGraph_adj]

private lemma pathGraphSix_isOddAltPath_five_zero :
    IsOddAltPath (pathGraph 6) pathGraphSixBipartition.matching 5 0 := by
  let h54 : (pathGraph 6).Adj 5 4 := by simp [pathGraph_adj]
  let h43 : (pathGraph 6).Adj 4 3 := by simp [pathGraph_adj]
  let h32 : (pathGraph 6).Adj 3 2 := by simp [pathGraph_adj]
  let h21 : (pathGraph 6).Adj 2 1 := by simp [pathGraph_adj]
  let h10 : (pathGraph 6).Adj 1 0 := by simp [pathGraph_adj]
  let w : (pathGraph 6).Walk 5 0 :=
    Walk.cons h54 (Walk.cons h43 (Walk.cons h32 (Walk.cons h21 (Walk.cons h10 Walk.nil))))
  have hnod : ([5, 4, 3, 2, 1, 0] : List (Fin 6)).Nodup := by decide
  rw [isOddAltPath_def]
  refine ⟨w, Walk.IsPath.mk' hnod, Walk.not_nil_cons,
    by simp only [w, Walk.length_cons, Walk.length_nil]; decide, fun i hi ↦ ?_,
    by simp only [w, Walk.length_cons, Walk.length_nil]; decide⟩
  rcases i with _ | _ | _ | _ | _ | i
  · simp only [w, Walk.getVert_zero, Walk.getVert_cons_succ, show Even 0 by decide, iff_true]
    exact (pathGraphSixBipartition.matching_adj_r_l 2 2).mpr rfl
  · simp only [w, Walk.getVert_cons_succ, Walk.getVert_zero, show ¬Even 1 by decide, iff_false]
    exact (pathGraphSixBipartition.matching_adj_l_r 2 1).not.mpr (by decide)
  · simp only [w, Walk.getVert_cons_succ, show Even 2 by decide, iff_true]
    exact (pathGraphSixBipartition.matching_adj_r_l 1 1).mpr rfl
  · simp only [w, Walk.getVert_cons_succ, show ¬Even 3 by decide, iff_false]
    exact (pathGraphSixBipartition.matching_adj_l_r 1 0).not.mpr (by decide)
  · simp only [w, Walk.getVert_cons_succ, show Even 4 by decide, iff_true]
    exact (pathGraphSixBipartition.matching_adj_r_l 0 0).mpr rfl
  · simp [w] at hi; omega

/-- Sharpness witness for `(g)`: `bipartiteLaplacian (pathGraph 6) pathGraphSixBipartition ℤ` is
not symmetric (`(0, 2)`-entry is `0` whereas `(2, 0)`-entry is `1`). -/
theorem not_isSymm_bipartiteLaplacian_pathGraphSix :
    ¬ (bipartiteLaplacian (pathGraph 6) pathGraphSixBipartition ℤ).IsSymm := by
  have hT : (pathGraph 6).IsTree := isTree_pathGraph.mpr (by decide)
  let h12 : (pathGraph 6).Adj 1 2 := by simp [pathGraph_adj]
  let h23 : (pathGraph 6).Adj 2 3 := by simp [pathGraph_adj]
  let h34 : (pathGraph 6).Adj 3 4 := by simp [pathGraph_adj]
  let w₁ : (pathGraph 6).Walk 1 4 := Walk.cons h12 (Walk.cons h23 (Walk.cons h34 Walk.nil))
  have hp₁ : w₁.IsPath := Walk.IsPath.mk' (by decide)
  have hnadj : ¬(pathGraph 6).Adj 1 4 := by decide
  have hnalt : ¬IsAltPath (pathGraph 6) pathGraphSixBipartition.matching 1 4 := by
    intro h
    rw [isAltPath_def] at h
    rcases h with ⟨p, hp, _, _, halt⟩
    have hpeq : p = w₁ := Subtype.mk.inj
      ((hT.isAcyclic.subsingleton_path 1 4).elim ⟨p, hp⟩ ⟨w₁, hp₁⟩)
    subst hpeq
    have h0 := (halt 0 (by simp only [w₁, Walk.length_cons, Walk.length_nil]; decide)).mpr Even.zero
    have hnm : ¬pathGraphSixBipartition.matching.Adj 1 2 :=
      (pathGraphSixBipartition.matching_adj_r_l 0 1).not.mpr (by decide)
    exact hnm (by simpa [w₁] using h0)
  have h02 : bipartiteLaplacian (pathGraph 6) pathGraphSixBipartition ℤ 0 2 = 0 :=
    bipartiteLaplacian_apply_of_else (pathGraph 6) pathGraphSixBipartition ℤ (by decide)
      hnalt hnadj
  have h20 : bipartiteLaplacian (pathGraph 6) pathGraphSixBipartition ℤ 2 0 = 1 := by
    rw [bipartiteLaplacian_apply_of_odd (pathGraph 6) pathGraphSixBipartition ℤ
      (i := 2) (j := 0) (by decide) pathGraphSix_isOddAltPath_five_zero]
    have h5 : ((pathGraph 6).neighborSet 5).ncard = 1 := by
      have hs : (pathGraph 6).neighborSet 5 = {(4 : Fin 6)} := by
        ext w; rw [mem_neighborSet, pathGraph_adj]; fin_cases w <;> simp
      rw [hs, Set.ncard_singleton]
    have h0 : ((pathGraph 6).neighborSet 0).ncard = 1 := by
      have hs : (pathGraph 6).neighborSet 0 = {(1 : Fin 6)} := by
        ext w; rw [mem_neighborSet, pathGraph_adj]; fin_cases w <;> simp
      rw [hs, Set.ncard_singleton]
    change (((pathGraph 6).neighborSet 5).ncard : ℤ) *
      (((pathGraph 6).neighborSet 0).ncard : ℤ) = 1
    rw [h5, h0]
    norm_num
  intro hsymm
  have heq : bipartiteLaplacian (pathGraph 6) pathGraphSixBipartition ℤ 2 0 =
      bipartiteLaplacian (pathGraph 6) pathGraphSixBipartition ℤ 0 2 :=
    congrFun (congrFun hsymm.eq 0) 2
  rw [h20, h02] at heq
  exact one_ne_zero heq

/-- `pathGraph 6` is not isomorphic to any corona tree `F.corona (⊤ : SimpleGraph (Fin 1))`. -/
theorem not_exists_iso_corona_pathGraphSix :
    ¬ ∃ F : SimpleGraph (Fin 3), F.IsTree ∧
      Nonempty (pathGraph 6 ≃g F.corona (⊤ : SimpleGraph (Fin 1))) := by
  have hT : (pathGraph 6).IsTree := isTree_pathGraph.mpr (by decide)
  rw [← isSymm_bipartiteLaplacian_iff_exists_corona (R := ℤ) hT pathGraphSixBipartition]
  exact not_isSymm_bipartiteLaplacian_pathGraphSix

end BundledPropertiesAndWitnesses

end Papers.arxiv_2309_10320
