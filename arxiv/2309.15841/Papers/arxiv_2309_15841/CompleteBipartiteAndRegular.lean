module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Chauhan, A. Satyanarayana Reddy,
   "Spectral properties of edge Laplacian matrix", arXiv:2309.15841,
   https://arxiv.org/abs/2309.15841v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2309_15841.Defs

import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Spectrum of Edge Laplacian for Complete Bipartite and Regular Graphs

Formalizes the characteristic polynomial and eigenvalue multiset of the edge Laplacian matrix
`N(X)` for complete bipartite graphs `K_{p,q}` (`p, q ≥ 1`) via block Schur-complement
reduction, as well as the Ihara–Bass determinant formula for the edge adjacency matrix `M(G)`
and the resulting edge Laplacian spectrum of `k`-regular graphs (`k ≥ 2`) in terms of the
adjacency eigenvalues of `G`. All results hold under standard Lean axioms.

## Main declarations

- `completeBipartiteDartEquiv`, `edgeLaplacianMatrix_completeBipartiteGraph_blocks`: orientation
  block decomposition of `N(K_{p,q})`.
- `charpoly_edgeLaplacianMatrix_completeBipartiteGraph`: characteristic polynomial of
  `N(K_{p,q})` over any commutative ring (`1 ≤ p`, `1 ≤ q`).
- `charpoly_edgeLaplacianMatrix_completeBipartiteGraph_complex`,
  `roots_charpoly_edgeLaplacianMatrix_completeBipartiteGraph`: linear factorization and
  eigenvalue multiset of `N(K_{p,q})` over `ℂ`.
- `ihara_bass_edgeAdjacencyMatrix`: Bass's determinant identity for `edgeAdjacencyMatrix G R`
  of an arbitrary finite simple graph over any commutative ring.
- `ihara_bass_edgeLaplacianMatrix_of_isRegular`: polynomial Ihara–Bass relation for
  `edgeLaplacianMatrix G R` on any `k`-regular graph with `1 ≤ k`.
- `charpoly_edgeLaplacianMatrix_of_isRegular`,
  `charpoly_edgeLaplacianMatrix_of_isRegular_of_adjMatrix_charpoly`,
  `charpoly_edgeLaplacianMatrix_of_isRegular_complex`,
  `roots_charpoly_edgeLaplacianMatrix_of_isRegular_complex`: polynomial and complex root
  descriptions of the spectrum of `N(G)` for `k`-regular graphs (`2 ≤ k`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.15841v1`), Section 2
(lines 231–235 and lines 428–466, Theorem 5).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2309_15841

open SimpleGraph Matrix Polynomial TauCeti.DoubledQuiver
open scoped Kronecker

/-! ### 1. Complete Block Matrix Determinant over Commutative Rings -/

section CompleteBlockDet

private def finSuccProdEquiv (m : ℕ) (α : Type*) : α ⊕ (Fin m × α) ≃ Fin (m + 1) × α where
  toFun
    | .inl a => (0, a)
    | .inr (i, a) => (i.succ, a)
  invFun p := Fin.cases (.inl p.2) (fun i ↦ .inr (i, p.2)) p.1
  left_inv x := by rcases x with a | ⟨i, a⟩ <;> simp
  right_inv p := by rcases p with ⟨k, a⟩; refine Fin.cases ?_ ?_ k <;> simp

private theorem det_completeBlockMatrix_succ (m : ℕ) {α S : Type*} [Fintype α] [DecidableEq α]
    [CommRing S] (P Q : Matrix α α S) :
    (Matrix.of fun (x y : Fin (m + 1) × α) ↦
        if x.1 = y.1 then P x.2 y.2 else Q x.2 y.2).det =
      (P + m • Q).det * (P - Q).det ^ m := by
  let M : Matrix (Fin (m + 1) × α) (Fin (m + 1) × α) S :=
    Matrix.of fun x y ↦ if x.1 = y.1 then P x.2 y.2 else Q x.2 y.2
  let e := finSuccProdEquiv m α
  have hre : M.det = (M.submatrix e e).det := (Matrix.det_submatrix_equiv_self e M).symm
  let A₁₂ : Matrix α (Fin m × α) S := Matrix.of fun a jb ↦ Q a jb.2
  let A₂₁ : Matrix (Fin m × α) α S := Matrix.of fun ia b ↦ Q ia.2 b
  let A₂₂ : Matrix (Fin m × α) (Fin m × α) S :=
    Matrix.of fun ia jb ↦ if ia.1 = jb.1 then P ia.2 jb.2 else Q ia.2 jb.2
  have hsub : M.submatrix e e = Matrix.fromBlocks P A₁₂ A₂₁ A₂₂ := by
    ext (a | ⟨i, a⟩) (b | ⟨j, b⟩) <;>
      simp [M, e, finSuccProdEquiv, A₁₂, A₂₁, A₂₂, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  let C₀ : Matrix (Fin m × α) α S := Matrix.of fun ia b ↦ if ia.2 = b then 1 else 0
  let U_L : Matrix (α ⊕ (Fin m × α)) (α ⊕ (Fin m × α)) S := Matrix.fromBlocks 1 0 (-C₀) 1
  let U_R : Matrix (α ⊕ (Fin m × α)) (α ⊕ (Fin m × α)) S := Matrix.fromBlocks 1 0 C₀ 1
  have hdetL : U_L.det = 1 := by simp [U_L]
  have hdetR : U_R.det = 1 := by simp [U_R]
  have hA12C : A₁₂ * C₀ = m • Q := by
    ext a b; simp [Matrix.mul_apply, A₁₂, C₀, Fintype.sum_prod_type]
  have hA22C : A₂₁ + A₂₂ * C₀ = C₀ * (P + m • Q) := by
    ext ⟨i, a⟩ b
    have lhs : (A₂₁ + A₂₂ * C₀) (i, a) b = P a b + m • Q a b := by
      simp only [Matrix.add_apply, Matrix.mul_apply, A₂₁, A₂₂, C₀, Matrix.of_apply,
        Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hcongr : (∑ x ∈ Finset.univ.erase i, (if i = x then P a b else Q a b)) =
          ∑ _x ∈ Finset.univ.erase i, Q a b :=
        Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.ne_of_mem_erase hx).symm]
      simp only [↓reduceIte, hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hm : 1 ≤ m := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
      conv_rhs => rw [← Nat.add_sub_of_le hm, add_nsmul, one_nsmul]
      abel
    have rhs : (C₀ * (P + m • Q)) (i, a) b = P a b + m • Q a b := by
      simp only [Matrix.mul_apply, C₀, Matrix.of_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply]
    exact lhs.trans rhs.symm
  have hCA12 : -(C₀ * A₁₂) + A₂₂ = (1 : Matrix (Fin m) (Fin m) S) ⊗ₖ (P - Q) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have h1 : (-(C₀ * A₁₂)) (i, a) (j, b) = -Q a b := by simp [Matrix.mul_apply, C₀, A₁₂]
    rw [Matrix.add_apply, h1]
    by_cases hij : i = j <;>
      simp [A₂₂, Matrix.kroneckerMap_apply, hij, sub_eq_add_neg, add_comm]
  have hprod : U_L * (Matrix.fromBlocks P A₁₂ A₂₁ A₂₂) * U_R =
      Matrix.fromBlocks (P + m • Q) A₁₂ 0 ((1 : Matrix (Fin m) (Fin m) S) ⊗ₖ (P - Q)) := by
    rw [mul_assoc]
    have hR : Matrix.fromBlocks P A₁₂ A₂₁ A₂₂ * U_R =
        Matrix.fromBlocks (P + m • Q) A₁₂ (C₀ * (P + m • Q)) A₂₂ := by
      simp [U_R, Matrix.fromBlocks_multiply, hA12C, hA22C]
    rw [hR]; simp [U_L, Matrix.fromBlocks_multiply, Matrix.neg_mul, hCA12]
  have hdet_eq : (Matrix.fromBlocks P A₁₂ A₂₁ A₂₂).det =
      (U_L * Matrix.fromBlocks P A₁₂ A₂₁ A₂₂ * U_R).det := by
    rw [Matrix.det_mul, Matrix.det_mul, hdetL, hdetR, one_mul, mul_one]
  rw [hre, hsub, hdet_eq, hprod, Matrix.det_fromBlocks_zero₂₁, Matrix.det_kronecker,
    Matrix.det_one, one_pow, one_mul, Fintype.card_fin]

private theorem det_completeBlockMatrix {p : ℕ} (hp : 1 ≤ p) {α S : Type*} [Fintype α]
    [DecidableEq α] [CommRing S] (P Q : Matrix α α S) :
    (Matrix.of fun (x y : Fin p × α) ↦ if x.1 = y.1 then P x.2 y.2 else Q x.2 y.2).det =
      (P + (p - 1 : ℕ) • Q).det * (P - Q).det ^ (p - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  simpa using det_completeBlockMatrix_succ m P Q

private theorem det_completeScalarMatrix {q : ℕ} (hq : 1 ≤ q) {S : Type*} [CommRing S]
    (a b : S) :
    (Matrix.of fun (j₁ j₂ : Fin q) ↦ if j₁ = j₂ then a else b).det =
      (a + (q - 1 : ℕ) • b) * (a - b) ^ (q - 1) := by
  let P : Matrix Unit Unit S := Matrix.of fun _ _ ↦ a
  let Q : Matrix Unit Unit S := Matrix.of fun _ _ ↦ b
  let e : Fin q × Unit ≃ Fin q := Equiv.prodUnique (Fin q) Unit
  have hre : (Matrix.of fun (j₁ j₂ : Fin q) ↦ if j₁ = j₂ then a else b).det =
      (Matrix.of fun (x y : Fin q × Unit) ↦ if x.1 = y.1 then P x.2 y.2 else Q x.2 y.2).det := by
    rw [← Matrix.det_submatrix_equiv_self e
      (Matrix.of fun (j₁ j₂ : Fin q) ↦ if j₁ = j₂ then a else b)]; congr 1
  rw [hre, det_completeBlockMatrix hq P Q]; simp [P, Q, Matrix.det_unique]

end CompleteBlockDet

/-! ### 2. Complete Bipartite Graph `K_{p,q}` (Theorem 5) -/

section CompleteBipartite

/-- Every left vertex of `K_{p,q}` has degree `q`. -/
theorem degree_completeBipartiteGraph_inl (p q : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin p) (Fin q)).Adj] (i : Fin p) :
    (completeBipartiteGraph (Fin p) (Fin q)).degree (.inl i) = q := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (completeBipartiteGraph (Fin p) (Fin q)).neighborFinset (.inl i) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext v
    rcases v with i' | j <;> simp [SimpleGraph.mem_neighborFinset, completeBipartiteGraph_adj]
  rw [hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Every right vertex of `K_{p,q}` has degree `p`. -/
theorem degree_completeBipartiteGraph_inr (p q : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin p) (Fin q)).Adj] (j : Fin q) :
    (completeBipartiteGraph (Fin p) (Fin q)).degree (.inr j) = p := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (completeBipartiteGraph (Fin p) (Fin q)).neighborFinset (.inr j) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext v
    rcases v with i | j' <;> simp [SimpleGraph.mem_neighborFinset, completeBipartiteGraph_adj]
  rw [hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The balanced complete bipartite graph `K_{p,p}` is `p`-regular. -/
theorem isRegularOfDegree_completeBipartiteGraph (p : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin p) (Fin p)).Adj] :
    (completeBipartiteGraph (Fin p) (Fin p)).IsRegularOfDegree p := by
  rintro (i | j)
  · exact degree_completeBipartiteGraph_inl p p i
  · exact degree_completeBipartiteGraph_inr p p j

/-- Canonical equivalence between `(Fin p × Fin q) ⊕ (Fin p × Fin q)` and the darts of
`completeBipartiteGraph (Fin p) (Fin q)`, sending `.inl (i, j)` to `(.inl i, .inr j)` and
`.inr (i, j)` to `(.inr j, .inl i)`. -/
def completeBipartiteDartEquiv (p q : ℕ) :
    (Fin p × Fin q) ⊕ (Fin p × Fin q) ≃ (completeBipartiteGraph (Fin p) (Fin q)).Dart where
  toFun
    | .inl (i, j) => ⟨(.inl i, .inr j), by simp [completeBipartiteGraph]⟩
    | .inr (i, j) => ⟨(.inr j, .inl i), by simp [completeBipartiteGraph]⟩
  invFun
    | ⟨(.inl i, .inr j), _⟩ => .inl (i, j)
    | ⟨(.inr j, .inl i), _⟩ => .inr (i, j)
    | ⟨(.inl _, .inl _), hadj⟩ => by simp [completeBipartiteGraph] at hadj
    | ⟨(.inr _, .inr _), hadj⟩ => by simp [completeBipartiteGraph] at hadj
  left_inv x := by rcases x with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl
  right_inv d := by
    rcases d with ⟨⟨i | j, i' | j'⟩, hadj⟩ <;> first | rfl | simp [completeBipartiteGraph] at hadj

@[simp]
theorem completeBipartiteDartEquiv_inl (p q : ℕ) (x : Fin p × Fin q) :
    completeBipartiteDartEquiv p q (.inl x) =
      ⟨(.inl x.1, .inr x.2), by simp [completeBipartiteGraph]⟩ := rfl

@[simp]
theorem completeBipartiteDartEquiv_inr (p q : ℕ) (x : Fin p × Fin q) :
    completeBipartiteDartEquiv p q (.inr x) =
      ⟨(.inr x.2, .inl x.1), by simp [completeBipartiteGraph]⟩ := rfl

/-- Partitioned `2 × 2` block representation of `N(K_{p,q})` under `completeBipartiteDartEquiv`,
matching `[[ (p - 1) U, J_p ⊗ (-I_q) + U ], [ I_p ⊗ (-A(K_q)), (q - 1) U ]]`. -/
theorem edgeLaplacianMatrix_completeBipartiteGraph_blocks (R : Type*) [Ring R] (p q : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin p) (Fin q)).Adj] :
    (edgeLaplacianMatrix (completeBipartiteGraph (Fin p) (Fin q)) R).submatrix
        (completeBipartiteDartEquiv p q) (completeBipartiteDartEquiv p q) =
      Matrix.fromBlocks
        (((p - 1 : ℕ) : R) • (1 : Matrix (Fin p × Fin q) (Fin p × Fin q) R))
        (Matrix.of fun (x y : Fin p × Fin q) ↦ if x.1 ≠ y.1 ∧ x.2 = y.2 then -1 else 0)
        (Matrix.of fun (x y : Fin p × Fin q) ↦ if x.1 = y.1 ∧ x.2 ≠ y.2 then -1 else 0)
        (((q - 1 : ℕ) : R) • (1 : Matrix (Fin p × Fin q) (Fin p × Fin q) R)) := by
  ext (⟨i₁, j₁⟩ | ⟨i₁, j₁⟩) (⟨i₂, j₂⟩ | ⟨i₂, j₂⟩)
  · simp only [Matrix.submatrix_apply, completeBipartiteDartEquiv_inl, edgeLaplacianMatrix_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      degree_completeBipartiteGraph_inr, reduceCtorEq, false_and, ↓reduceIte, sub_zero,
      Dart.ext_iff, Prod.ext_iff, Sum.inl.injEq, Sum.inr.injEq]
    split_ifs <;> simp
  · simp only [Matrix.submatrix_apply, completeBipartiteDartEquiv_inl,
      completeBipartiteDartEquiv_inr, edgeLaplacianMatrix_apply, Matrix.fromBlocks_apply₁₂,
      Matrix.of_apply, Dart.ext_iff, Prod.ext_iff, reduceCtorEq, false_and, ↓reduceIte, zero_sub,
      Sum.inr.injEq, ne_eq, Sum.inl.injEq, and_comm]
    split_ifs <;> simp
  · simp only [Matrix.submatrix_apply, completeBipartiteDartEquiv_inl,
      completeBipartiteDartEquiv_inr, edgeLaplacianMatrix_apply, Matrix.fromBlocks_apply₂₁,
      Matrix.of_apply, Dart.ext_iff, Prod.ext_iff, reduceCtorEq, false_and, ↓reduceIte, zero_sub,
      Sum.inl.injEq, ne_eq, Sum.inr.injEq]
    split_ifs <;> simp
  · simp only [Matrix.submatrix_apply, completeBipartiteDartEquiv_inr, edgeLaplacianMatrix_apply,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      degree_completeBipartiteGraph_inl, reduceCtorEq, false_and, ↓reduceIte, sub_zero,
      Dart.ext_iff, Prod.ext_iff, Sum.inr.injEq, Sum.inl.injEq, and_comm]
    split_ifs <;> simp

/-- Characteristic polynomial of the edge Laplacian matrix `N(K_{p,q})` over any commutative
ring (`1 ≤ p`, `1 ≤ q`), factored into linear and quadratic factors with multiplicities
`1`, `1`, `(q - 1)(p - 1)`, `p - 1`, and `q - 1`. -/
theorem charpoly_edgeLaplacianMatrix_completeBipartiteGraph (R : Type*) [CommRing R]
    {p q : ℕ} [DecidableRel (completeBipartiteGraph (Fin p) (Fin q)).Adj]
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    let u : R := (p : R) + (q : R) - 2
    (edgeLaplacianMatrix (completeBipartiteGraph (Fin p) (Fin q)) R).charpoly =
      X * (X - C u) *
        (X ^ 2 - C u * X + C (((p : R) - 1) * ((q : R) - 1) - 1)) ^ ((q - 1) * (p - 1)) *
        (X ^ 2 - C u * X + C ((p : R) * ((q : R) - 1))) ^ (p - 1) *
        (X ^ 2 - C u * X + C ((q : R) * ((p : R) - 1))) ^ (q - 1) := by
  intro u
  have hpR : ((p - 1 : ℕ) : R) = (p : R) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
  have hqR : ((q - 1 : ℕ) : R) = (q : R) - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
  let e := completeBipartiteDartEquiv p q
  have hre : (edgeLaplacianMatrix (completeBipartiteGraph (Fin p) (Fin q)) R).charpoly =
      ((edgeLaplacianMatrix (completeBipartiteGraph (Fin p) (Fin q)) R).submatrix
        e e).charpoly := by
    change _ = (Matrix.reindex e.symm e.symm
      (edgeLaplacianMatrix (completeBipartiteGraph (Fin p) (Fin q)) R)).charpoly
    exact (Matrix.charpoly_reindex e.symm _).symm
  rw [hre, edgeLaplacianMatrix_completeBipartiteGraph_blocks, Matrix.charpoly]
  let aP : R[X] := X - C ((p - 1 : ℕ) : R)
  let aQ : R[X] := X - C ((q - 1 : ℕ) : R)
  let A_blk : Matrix (Fin p × Fin q) (Fin p × Fin q) R[X] := aP • 1
  let B_blk : Matrix (Fin p × Fin q) (Fin p × Fin q) R[X] :=
    Matrix.of fun x y ↦ if x.1 ≠ y.1 ∧ x.2 = y.2 then 1 else 0
  let C_blk : Matrix (Fin p × Fin q) (Fin p × Fin q) R[X] :=
    Matrix.of fun x y ↦ if x.1 = y.1 ∧ x.2 ≠ y.2 then 1 else 0
  let D_blk : Matrix (Fin p × Fin q) (Fin p × Fin q) R[X] := aQ • 1
  have hcm : Matrix.charmatrix (Matrix.fromBlocks
      (((p - 1 : ℕ) : R) • (1 : Matrix (Fin p × Fin q) (Fin p × Fin q) R))
      (Matrix.of fun (x y : Fin p × Fin q) ↦ if x.1 ≠ y.1 ∧ x.2 = y.2 then -1 else 0)
      (Matrix.of fun (x y : Fin p × Fin q) ↦ if x.1 = y.1 ∧ x.2 ≠ y.2 then -1 else 0)
      (((q - 1 : ℕ) : R) • (1 : Matrix (Fin p × Fin q) (Fin p × Fin q) R))) =
      Matrix.fromBlocks A_blk B_blk C_blk D_blk := by
    refine Matrix.ext fun r c ↦ ?_
    rcases r with x | x <;> rcases c with y | y
    · by_cases hxy : x = y <;> simp [Matrix.charmatrix, A_blk, aP, hxy]
    · by_cases hxy : x.1 ≠ y.1 ∧ x.2 = y.2 <;> simp [Matrix.charmatrix, B_blk, hxy]
    · by_cases hxy : x.1 = y.1 ∧ x.2 ≠ y.2 <;> simp [Matrix.charmatrix, C_blk, hxy]
    · by_cases hxy : x = y <;> simp [Matrix.charmatrix, D_blk, aQ, hxy]
  rw [hcm, Matrix.det_fromBlocks_of_commute_bottom ((Commute.one_right C_blk).smul_right aQ)]
  let α_poly : R[X] := aP * aQ
  let P₀ : Matrix (Fin q) (Fin q) R[X] := Matrix.of fun j₁ j₂ ↦ if j₁ = j₂ then α_poly else 0
  let Q₀ : Matrix (Fin q) (Fin q) R[X] := Matrix.of fun j₁ j₂ ↦ if j₁ = j₂ then 0 else -1
  have hschur : A_blk * D_blk - B_blk * C_blk =
      Matrix.of fun (x y : Fin p × Fin q) ↦ if x.1 = y.1 then P₀ x.2 y.2 else Q₀ x.2 y.2 := by
    refine Matrix.ext fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_
    have hAD : (A_blk * D_blk) (i₁, j₁) (i₂, j₂) = if i₁ = i₂ ∧ j₁ = j₂ then α_poly else 0 := by
      have hm : A_blk * D_blk = α_poly • 1 := by simp [A_blk, D_blk, α_poly, smul_smul, mul_comm]
      rw [hm]; by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2, Prod.ext_iff]
    have hBC : (B_blk * C_blk) (i₁, j₁) (i₂, j₂) = if i₁ ≠ i₂ ∧ j₁ ≠ j₂ then 1 else 0 := by
      simp only [Matrix.mul_apply, B_blk, C_blk, Matrix.of_apply]
      rw [Finset.sum_eq_single (i₂, j₁)]
      · by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
      · rintro ⟨k, l⟩ _ hkl
        by_cases hk : k = i₂
        · subst hk; simp [show j₁ ≠ l from fun h ↦ hkl (Prod.ext rfl h.symm)]
        · simp [hk]
      · simp
    rw [Matrix.sub_apply, hAD, hBC]
    by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [P₀, Q₀, h1, h2]
  rw [hschur, det_completeBlockMatrix hp P₀ Q₀]
  have hT : P₀ + (p - 1 : ℕ) • Q₀ =
      Matrix.of fun (j₁ j₂ : Fin q) ↦ if j₁ = j₂ then α_poly else -(((p - 1 : ℕ) : R[X])) :=
    Matrix.ext fun j₁ j₂ ↦ by by_cases hj : j₁ = j₂ <;> simp [P₀, Q₀, hj]
  have hU : P₀ - Q₀ = Matrix.of fun (j₁ j₂ : Fin q) ↦ if j₁ = j₂ then α_poly else 1 :=
    Matrix.ext fun j₁ j₂ ↦ by by_cases hj : j₁ = j₂ <;> simp [P₀, Q₀, hj]
  rw [hT, hU, det_completeScalarMatrix hq, det_completeScalarMatrix hq]
  have hα : α_poly = X ^ 2 - C u * X + C (((p : R) - 1) * ((q : R) - 1)) := by
    dsimp [α_poly, aP, aQ, u]; rw [hpR, hqR]
    simp only [map_sub, map_add, map_mul, map_one, map_ofNat]; ring
  have hpX : ((p - 1 : ℕ) : R[X]) = C ((p : R) - 1) := by rw [← Polynomial.C_eq_natCast, hpR]
  have hqX : ((q - 1 : ℕ) : R[X]) = C ((q : R) - 1) := by rw [← Polynomial.C_eq_natCast, hqR]
  have hf1 : α_poly + (q - 1 : ℕ) • (-((p - 1 : ℕ) : R[X])) = X * (X - C u) := by
    rw [nsmul_eq_mul, hpX, hqX, hα]; simp only [map_sub, map_mul, map_one]; ring
  have hf2 : α_poly - (-((p - 1 : ℕ) : R[X])) =
      X ^ 2 - C u * X + C ((q : R) * ((p : R) - 1)) := by
    rw [hpX, hα]; simp only [map_sub, map_mul, map_one]; ring
  have hf3 : α_poly + (q - 1 : ℕ) • (1 : R[X]) =
      X ^ 2 - C u * X + C ((p : R) * ((q : R) - 1)) := by
    rw [nsmul_one, hqX, hα]; simp only [map_sub, map_mul, map_one]; ring
  have hf4 : α_poly - (1 : R[X]) = X ^ 2 - C u * X + C (((p : R) - 1) * ((q : R) - 1) - 1) := by
    rw [hα]; simp only [map_sub, map_one]; ring
  rw [hf1, hf2, hf3, hf4, mul_pow, ← pow_mul]; ring

private theorem quad_factor_complex (u c d : ℂ) (hd : u ^ 2 - 4 * c = d) :
    let s : ℂ := d ^ ((2 : ℕ)⁻¹ : ℂ)
    (X ^ 2 - C u * X + C c : ℂ[X]) = (X - C ((u + s) / 2)) * (X - C ((u - s) / 2)) := by
  intro s
  have hs2 : s ^ 2 = d := Complex.cpow_nat_inv_pow d (by decide : (2 : ℕ) ≠ 0)
  have hsum : (u + s) / 2 + (u - s) / 2 = u := by ring
  have hprod : ((u + s) / 2) * ((u - s) / 2) = c := by
    have : ((u + s) / 2) * ((u - s) / 2) = (u ^ 2 - s ^ 2) / 4 := by ring
    rw [this, hs2, ← hd]; ring
  have hlin : (X - C ((u + s) / 2)) * (X - C ((u - s) / 2)) =
      X ^ 2 - C ((u + s) / 2 + (u - s) / 2) * X + C (((u + s) / 2) * ((u - s) / 2)) := by
    rw [map_add, map_mul]; ring
  rw [hlin, hsum, hprod]

/-- Complete linear factorization over `ℂ` of the characteristic polynomial of `N(K_{p,q})`
(`1 ≤ p`, `1 ≤ q`), yielding the spectrum table of `K_{p,q}`. -/
theorem charpoly_edgeLaplacianMatrix_completeBipartiteGraph_complex {p q : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin p) (Fin q)).Adj] (hp : 1 ≤ p) (hq : 1 ≤ q) :
    let u : ℂ := (p : ℂ) + (q : ℂ) - 2
    let v : ℂ := ((p : ℂ) - (q : ℂ)) ^ 2
    let s₁ : ℂ := (v + 4) ^ ((2 : ℕ)⁻¹ : ℂ)
    let s₂ : ℂ := (v + 4 * (1 - (q : ℂ))) ^ ((2 : ℕ)⁻¹ : ℂ)
    let s₃ : ℂ := (v + 4 * (1 - (p : ℂ))) ^ ((2 : ℕ)⁻¹ : ℂ)
    (edgeLaplacianMatrix (completeBipartiteGraph (Fin p) (Fin q)) ℂ).charpoly =
      X * (X - C u) *
        ((X - C ((u + s₁) / 2)) * (X - C ((u - s₁) / 2))) ^ ((q - 1) * (p - 1)) *
        ((X - C ((u + s₂) / 2)) * (X - C ((u - s₂) / 2))) ^ (p - 1) *
        ((X - C ((u + s₃) / 2)) * (X - C ((u - s₃) / 2))) ^ (q - 1) := by
  intro u v s₁ s₂ s₃
  rw [charpoly_edgeLaplacianMatrix_completeBipartiteGraph ℂ hp hq,
    quad_factor_complex u (((p : ℂ) - 1) * ((q : ℂ) - 1) - 1) (v + 4) (by dsimp [u, v]; ring),
    quad_factor_complex u ((p : ℂ) * ((q : ℂ) - 1)) (v + 4 * (1 - (q : ℂ)))
      (by dsimp [u, v]; ring),
    quad_factor_complex u ((q : ℂ) * ((p : ℂ) - 1)) (v + 4 * (1 - (p : ℂ)))
      (by dsimp [u, v]; ring)]

/-- Multiset of eigenvalues (roots of the characteristic polynomial with algebraic multiplicity)
of `N(K_{p,q})` over `ℂ` (`1 ≤ p`, `1 ≤ q`). -/
theorem roots_charpoly_edgeLaplacianMatrix_completeBipartiteGraph {p q : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin p) (Fin q)).Adj] (hp : 1 ≤ p) (hq : 1 ≤ q) :
    let u : ℂ := (p : ℂ) + (q : ℂ) - 2
    let v : ℂ := ((p : ℂ) - (q : ℂ)) ^ 2
    let s₁ : ℂ := (v + 4) ^ ((2 : ℕ)⁻¹ : ℂ)
    let s₂ : ℂ := (v + 4 * (1 - (q : ℂ))) ^ ((2 : ℕ)⁻¹ : ℂ)
    let s₃ : ℂ := (v + 4 * (1 - (p : ℂ))) ^ ((2 : ℕ)⁻¹ : ℂ)
    (edgeLaplacianMatrix (completeBipartiteGraph (Fin p) (Fin q)) ℂ).charpoly.roots =
      {0} + {u} +
        Multiset.replicate ((q - 1) * (p - 1)) ((u + s₁) / 2) +
        Multiset.replicate ((q - 1) * (p - 1)) ((u - s₁) / 2) +
        Multiset.replicate (p - 1) ((u + s₂) / 2) +
        Multiset.replicate (p - 1) ((u - s₂) / 2) +
        Multiset.replicate (q - 1) ((u + s₃) / 2) +
        Multiset.replicate (q - 1) ((u - s₃) / 2) := by
  intro u v s₁ s₂ s₃
  rw [charpoly_edgeLaplacianMatrix_completeBipartiteGraph_complex hp hq]
  have hmonic : ∀ a b : ℂ, ∀ k : ℕ, (((X - C a) * (X - C b) : ℂ[X]) ^ k).Monic :=
    fun a b k ↦ ((monic_X_sub_C a).mul (monic_X_sub_C b)).pow k
  have hroots_pair : ∀ a b : ℂ, ∀ k : ℕ,
      (((X - C a) * (X - C b) : ℂ[X]) ^ k).roots =
        Multiset.replicate k a + Multiset.replicate k b := fun a b k ↦ by
    rw [Polynomial.roots_pow,
      Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, smul_add,
      Multiset.nsmul_singleton, Multiset.nsmul_singleton]
  have hm0 : (X * (X - C u) : ℂ[X]).Monic := monic_X.mul (monic_X_sub_C u)
  have hm1 := hmonic ((u + s₁) / 2) ((u - s₁) / 2) ((q - 1) * (p - 1))
  have hm2 := hmonic ((u + s₂) / 2) ((u - s₂) / 2) (p - 1)
  have hm3 := hmonic ((u + s₃) / 2) ((u - s₃) / 2) (q - 1)
  rw [Polynomial.roots_mul (((hm0.mul hm1).mul hm2).mul hm3).ne_zero,
    Polynomial.roots_mul ((hm0.mul hm1).mul hm2).ne_zero,
    Polynomial.roots_mul (hm0.mul hm1).ne_zero, Polynomial.roots_mul hm0.ne_zero,
    Polynomial.roots_X, Polynomial.roots_X_sub_C, hroots_pair, hroots_pair, hroots_pair]
  abel

/-- Graph-isomorphism-invariant characteristic polynomial of `N(G)` for any graph `G` isomorphic
to `K_{p,q}` (`1 ≤ p`, `1 ≤ q`). -/
theorem charpoly_edgeLaplacianMatrix_of_iso_completeBipartiteGraph
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : Type*) [CommRing R] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (e : G ≃g completeBipartiteGraph (Fin p) (Fin q)) :
    let u : R := (p : R) + (q : R) - 2
    (edgeLaplacianMatrix G R).charpoly =
      X * (X - C u) *
        (X ^ 2 - C u * X + C (((p : R) - 1) * ((q : R) - 1) - 1)) ^ ((q - 1) * (p - 1)) *
        (X ^ 2 - C u * X + C ((p : R) * ((q : R) - 1))) ^ (p - 1) *
        (X ^ 2 - C u * X + C ((q : R) * ((p : R) - 1))) ^ (q - 1) := by
  classical
  rw [edgeLaplacianMatrix_charpoly_iso R e]
  exact charpoly_edgeLaplacianMatrix_completeBipartiteGraph R hp hq

end CompleteBipartite

/-! ### 3. Ihara–Bass Identity and Spectrum of `k`-Regular Graphs -/

section RegularGraphSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def canonicalOrientation : Orientation G where
  carrier := {d : G.Dart | Fintype.equivFin V d.fst < Fintype.equivFin V d.snd}
  symm_mem_iff_notMem d := by
    have hne : Fintype.equivFin V d.fst ≠ Fintype.equivFin V d.snd :=
      (Fintype.equivFin V).injective.ne d.adj.ne
    change Fintype.equivFin V d.snd < Fintype.equivFin V d.fst ↔
      ¬ Fintype.equivFin V d.fst < Fintype.equivFin V d.snd
    omega

/-- The characteristic polynomial of the dart-reversal involution `dartSwapMatrix G R` is
`(X ^ 2 - 1) ^ #G.edgeFinset`. -/
theorem charpoly_dartSwapMatrix (R : Type*) [CommRing R] :
    (dartSwapMatrix G R).charpoly = (X ^ 2 - 1) ^ G.edgeFinset.card := by
  classical
  let o := canonicalOrientation G
  let e := orientationDartEquiv G o
  have hre : (dartSwapMatrix G R).charpoly = ((dartSwapMatrix G R).submatrix e e).charpoly := by
    change _ = (Matrix.reindex e.symm e.symm (dartSwapMatrix G R)).charpoly
    exact (Matrix.charpoly_reindex e.symm _).symm
  rw [hre, dartSwapMatrix_submatrix_orientation G o R, Matrix.charpoly]
  let I := {d : G.Dart // d ∈ o}
  have hcm : Matrix.charmatrix
      (Matrix.fromBlocks (0 : Matrix I I R) (1 : Matrix I I R)
        (1 : Matrix I I R) (0 : Matrix I I R)) =
      Matrix.fromBlocks ((X : R[X]) • (1 : Matrix I I R[X])) (-1 : Matrix I I R[X])
        (-1 : Matrix I I R[X]) ((X : R[X]) • (1 : Matrix I I R[X])) := by
    refine Matrix.ext fun r c ↦ ?_
    rcases r with x | x <;> rcases c with y | y <;>
      by_cases hxy : x = y <;> simp [Matrix.charmatrix, hxy]
  rw [hcm, Matrix.det_fromBlocks_of_commute_bottom
    ((Commute.one_right (-1 : Matrix I I R[X])).smul_right (X : R[X]))]
  have hsq : ((X : R[X]) • (1 : Matrix I I R[X])) * ((X : R[X]) • 1) - (-1) * (-1) =
      ((X : R[X]) ^ 2 - 1) • (1 : Matrix I I R[X]) := by
    refine Matrix.ext fun x y ↦ ?_; by_cases hxy : x = y <;> simp [hxy, sq]
  rw [hsq, Matrix.det_smul, Matrix.det_one, mul_one, ← SimpleGraph.card_edgeSet,
    Fintype.card_congr (edgeSetEquivOrientedDart G o)]

private theorem ihara_bass_edgeAdjacencyMatrix_int :
    ((X : ℤ[X]) ^ 2 - 1) ^ Fintype.card V * (edgeAdjacencyMatrix G ℤ).charpoly =
      ((X : ℤ[X]) ^ 2 - 1) ^ G.edgeFinset.card *
        (((X : ℤ[X]) ^ 2 - 1) • (1 : Matrix V V ℤ[X]) -
          (X : ℤ[X]) • (G.adjMatrix ℤ).map C + (G.degMatrix ℤ).map C).det := by
  let S₀ : Matrix V G.Dart ℤ := Matrix.of fun v d ↦ if v = d.fst then 1 else 0
  let T₀ : Matrix V G.Dart ℤ := Matrix.of fun v d ↦ if v = d.snd then 1 else 0
  let J₀ : Matrix G.Dart G.Dart ℤ := dartSwapMatrix G ℤ
  let M₀ : Matrix G.Dart G.Dart ℤ := edgeAdjacencyMatrix G ℤ
  have hTS₀ : T₀ᵀ * S₀ = M₀ + J₀ := by
    ext d₁ d₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, T₀, S₀, Matrix.of_apply,
      Matrix.add_apply, M₀, J₀, edgeAdjacencyMatrix_apply, dartSwapMatrix_apply]
    rw [Finset.sum_eq_single d₁.snd]
    · have hsymm : d₁.symm = d₂ ↔ d₁.snd = d₂.fst ∧ d₁.fst = d₂.snd := by
        simp [Dart.ext_iff, Prod.ext_iff]
      simp only [↓reduceIte, one_mul, hsymm]
      by_cases h1 : d₁.snd = d₂.fst <;> by_cases h2 : d₁.fst = d₂.snd <;> simp [h1, h2]
    · intro v _ hv; simp [hv]
    · simp
  have hSJ₀ : S₀ * J₀ = T₀ := by
    ext v d; simp only [Matrix.mul_apply, S₀, J₀, T₀, Matrix.of_apply, dartSwapMatrix_apply]
    rw [Finset.sum_eq_single d.symm]
    · simp [Dart.symm_symm]
    · intro d' _ hd'; simp [show d'.symm ≠ d from fun h ↦ hd' (by rw [← h, Dart.symm_symm])]
    · simp
  have hST₀ : S₀ * T₀ᵀ = G.adjMatrix ℤ := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.transpose_apply, S₀, T₀, Matrix.of_apply,
      SimpleGraph.adjMatrix_apply]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]; rw [Finset.sum_eq_single ⟨(u, v), hadj⟩]
      · simp
      · intro d _ hd; by_cases hu : u = d.fst
        · simp [hu, show v ≠ d.snd from fun hv ↦ hd (Dart.ext _ _ (Prod.ext hu.symm hv.symm))]
        · simp [hu]
      · simp
    · simp only [hadj, ↓reduceIte]; refine Finset.sum_eq_zero fun d _ ↦ ?_
      by_cases hu : u = d.fst <;>
        simp [hu, show hu = hu ∧ (u = d.fst → v ≠ d.snd) from
          ⟨rfl, fun h hv ↦ hadj (h ▸ hv ▸ d.adj)⟩]
  have hTT₀ : T₀ * T₀ᵀ = G.degMatrix ℤ := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.transpose_apply, T₀, Matrix.of_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply]
    by_cases huv : u = v
    · subst huv
      have h1 : ∀ d : G.Dart, (if u = d.snd then (1 : ℤ) else 0) *
          (if u = d.snd then 1 else 0) = if u = d.snd then 1 else 0 :=
        fun d ↦ by split_ifs <;> simp
      simp_rw [h1, Finset.sum_boole]; simp only [↓reduceIte]; congr 1
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_bij (fun d _ ↦ d.fst)
        (fun d hd ↦ (G.mem_neighborFinset u d.fst).mpr ((Finset.mem_filter.mp hd).2 ▸ d.adj.symm))
        (fun d₁ hd₁ d₂ hd₂ h ↦ Dart.ext _ _
          (Prod.ext h ((Finset.mem_filter.mp hd₁).2.symm.trans (Finset.mem_filter.mp hd₂).2)))
        (fun w hw ↦ ⟨⟨(w, u), ((G.mem_neighborFinset u w).mp hw).symm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    · simp only [huv, ↓reduceIte]; refine Finset.sum_eq_zero fun d _ ↦ ?_
      by_cases hu : u = d.snd <;>
        simp [hu, show u = d.snd → v ≠ d.snd from fun h hv ↦ huv (h.trans hv.symm)]
  let cHom : ℤ →+* ℤ[X] := Polynomial.C
  let S : Matrix V G.Dart ℤ[X] := S₀.map cHom
  let T : Matrix V G.Dart ℤ[X] := T₀.map cHom
  let J : Matrix G.Dart G.Dart ℤ[X] := J₀.map cHom
  let M : Matrix G.Dart G.Dart ℤ[X] := M₀.map cHom
  let A : Matrix V V ℤ[X] := (G.adjMatrix ℤ).map cHom
  let D_V : Matrix V V ℤ[X] := (G.degMatrix ℤ).map cHom
  have hTS : Tᵀ * S = M + J := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, hTS₀]; exact Matrix.ext fun _ _ ↦ by simp [M, J]
  have hSJ : S * J = T := by rw [← Matrix.map_mul, hSJ₀]
  have hST : S * Tᵀ = A := by rw [← Matrix.transpose_map, ← Matrix.map_mul, hST₀]
  have hTT : T * Tᵀ = D_V := by rw [← Matrix.transpose_map, ← Matrix.map_mul, hTT₀]
  have hJJ : J * J = 1 := by
    rw [← Matrix.map_mul, dartSwapMatrix_mul_self G ℤ,
      Matrix.map_one cHom cHom.map_zero cHom.map_one]
  let P_rect : Matrix G.Dart V ℤ[X] := Tᵀ
  let Q_rect : Matrix V G.Dart ℤ[X] := S * ((X : ℤ[X]) • 1 - J)
  have hPQ : ((X : ℤ[X]) ^ 2 - 1) • (1 : Matrix G.Dart G.Dart ℤ[X]) - P_rect * Q_rect =
      ((X : ℤ[X]) • 1 - M) * ((X : ℤ[X]) • 1 - J) := by
    have hmul : P_rect * Q_rect = (M + J) * ((X : ℤ[X]) • 1 - J) := by
      dsimp [P_rect, Q_rect]; rw [← Matrix.mul_assoc, hTS]
    have hsq : ((X : ℤ[X]) ^ 2 - 1) • (1 : Matrix G.Dart G.Dart ℤ[X]) =
        ((X : ℤ[X]) • 1 + J) * ((X : ℤ[X]) • 1 - J) := by
      rw [add_mul, mul_sub, mul_sub, hJJ]
      exact Matrix.ext fun d₁ d₂ ↦ by by_cases hd : d₁ = d₂ <;> simp [hd, sq, mul_comm]
    rw [hmul, hsq, ← sub_mul]; congr 1; abel
  have hQP : ((X : ℤ[X]) ^ 2 - 1) • (1 : Matrix V V ℤ[X]) - Q_rect * P_rect =
      ((X : ℤ[X]) ^ 2 - 1) • 1 - (X : ℤ[X]) • A + D_V := by
    have hmul : Q_rect * P_rect = (X : ℤ[X]) • A - D_V := by
      dsimp [P_rect, Q_rect]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul,
        Matrix.smul_mul, hST, hSJ, hTT]
    rw [hmul, sub_sub_eq_add_sub, add_sub_right_comm]
  have hwa :=
    congrArg (Polynomial.eval ((X : ℤ[X]) ^ 2 - 1)) (Matrix.charpoly_mul_comm' P_rect Q_rect)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Matrix.eval_charpoly] at hwa
  have hsc_d : Matrix.scalar G.Dart ((X : ℤ[X]) ^ 2 - 1) = ((X : ℤ[X]) ^ 2 - 1) • 1 :=
    Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [h]
  have hsc_v : Matrix.scalar V ((X : ℤ[X]) ^ 2 - 1) = ((X : ℤ[X]) ^ 2 - 1) • 1 :=
    Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [h]
  have hcm : ∀ B : Matrix G.Dart G.Dart ℤ,
      ((X : ℤ[X]) • (1 : Matrix G.Dart G.Dart ℤ[X]) - B.map cHom).det = B.charpoly := fun B ↦ by
    rw [Matrix.charpoly]; congr 1
    exact Matrix.ext fun d₁ d₂ ↦ by by_cases hd : d₁ = d₂ <;> simp [Matrix.charmatrix, cHom, hd]
  rw [hsc_d, hsc_v, hPQ, hQP, Matrix.det_mul, hcm M₀, hcm J₀, charpoly_dartSwapMatrix G ℤ,
    SimpleGraph.dart_card_eq_twice_card_edges, two_mul, pow_add] at hwa
  dsimp only [M₀, A, D_V, cHom] at hwa
  have hne : (((X : ℤ[X]) ^ 2 - 1) ^ G.edgeFinset.card) ≠ 0 :=
    pow_ne_zero _ fun h0 ↦ by have hev := congrArg (Polynomial.eval 0) h0; norm_num at hev
  exact mul_right_cancel₀ hne (by linear_combination hwa)

/-- **Ihara–Bass determinant identity** for the edge adjacency matrix `M(G)` of an arbitrary
finite simple graph `G` over any commutative ring `R`. -/
theorem ihara_bass_edgeAdjacencyMatrix (R : Type*) [CommRing R] :
    ((X : R[X]) ^ 2 - 1) ^ Fintype.card V * (edgeAdjacencyMatrix G R).charpoly =
      ((X : R[X]) ^ 2 - 1) ^ G.edgeFinset.card *
        (((X : R[X]) ^ 2 - 1) • (1 : Matrix V V R[X]) -
          (X : R[X]) • (G.adjMatrix R).map C + (G.degMatrix R).map C).det := by
  let f : ℤ →+* R := Int.castRingHom R
  let pf : ℤ[X] →+* R[X] := Polynomial.mapRingHom f
  have h := congrArg pf (ihara_bass_edgeAdjacencyMatrix_int G)
  have hX2 : pf ((X : ℤ[X]) ^ 2 - 1) = (X : R[X]) ^ 2 - 1 := by simp [pf]
  have hchar : pf (edgeAdjacencyMatrix G ℤ).charpoly = (edgeAdjacencyMatrix G R).charpoly := by
    change Polynomial.map f (edgeAdjacencyMatrix G ℤ).charpoly = _
    rw [← Matrix.charpoly_map, edgeAdjacencyMatrix_map G ℤ f f.map_zero f.map_one]
  have hdet :
      pf ((((X : ℤ[X]) ^ 2 - 1) • (1 : Matrix V V ℤ[X]) -
          (X : ℤ[X]) • (G.adjMatrix ℤ).map C + (G.degMatrix ℤ).map C).det) =
        (((X : R[X]) ^ 2 - 1) • (1 : Matrix V V R[X]) -
          (X : R[X]) • (G.adjMatrix R).map C + (G.degMatrix R).map C).det := by
    rw [RingHom.map_det]; congr 1; refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v <;> by_cases hadj : G.Adj u v <;>
      simp [pf, f, huv, hadj, SimpleGraph.adjMatrix_apply, SimpleGraph.degMatrix]
  simpa only [map_mul, map_pow, hX2, hchar, hdet] using h

/-- For a `k`-regular graph with `1 ≤ k`, the characteristic polynomial of `edgeLaplacianMatrix`
is obtained from `(edgeAdjacencyMatrix G R).charpoly` by substituting `C (k - 1) - X`. -/
theorem charpoly_edgeLaplacianMatrix_eq_comp_of_isRegular (R : Type*) [CommRing R]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) :
    (edgeLaplacianMatrix G R).charpoly =
      (edgeAdjacencyMatrix G R).charpoly.comp (C ((k : R) - 1) - X) := by
  set c₀ : R := (k : R) - 1
  have hkR : ((k - 1 : ℕ) : R) = c₀ := by dsimp [c₀]; rw [Nat.cast_sub hk, Nat.cast_one]
  have hD : edgeDegMatrix G R = c₀ • 1 := by
    ext d₁ d₂; by_cases hd : d₁ = d₂
    · subst hd; simp [edgeDegMatrix_apply, hreg.degree_eq d₁.snd, hkR]
    · simp [edgeDegMatrix_apply, hd]
  have hN : edgeLaplacianMatrix G R = c₀ • 1 - edgeAdjacencyMatrix G R := by
    rw [edgeLaplacianMatrix_def, hD]
  let p : R[X] := C c₀ - X
  have hcomp : (edgeAdjacencyMatrix G R).charpoly.comp p =
      (Matrix.scalar G.Dart p - (edgeAdjacencyMatrix G R).map C).det := by
    have hmap : (edgeAdjacencyMatrix G R).charpoly.map (C : R →+* R[X]) =
        ((edgeAdjacencyMatrix G R).map C).charpoly :=
      (Matrix.charpoly_map (edgeAdjacencyMatrix G R) (C : R →+* R[X])).symm
    have hev := Matrix.eval_charpoly ((edgeAdjacencyMatrix G R).map (C : R →+* R[X])) p
    rw [← hmap] at hev
    simpa [Polynomial.comp_eq_aeval, Polynomial.aeval_def, Polynomial.eval_map] using hev
  rw [hcomp, hN, Matrix.charpoly]
  have hmat : Matrix.charmatrix (c₀ • (1 : Matrix G.Dart G.Dart R) - edgeAdjacencyMatrix G R) =
      (-1 : R[X]) • (Matrix.scalar G.Dart p - (edgeAdjacencyMatrix G R).map C) := by
    refine Matrix.ext fun d₁ d₂ ↦ ?_
    by_cases hd : d₁ = d₂
    · subst hd; simp [Matrix.charmatrix, p]
    · by_cases hc : d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd <;> simp [Matrix.charmatrix, p, hd, hc]
  rw [hmat, Matrix.det_smul, SimpleGraph.dart_card_eq_twice_card_edges, pow_mul]; simp

/-- Uncancelled polynomial Ihara–Bass identity for `edgeLaplacianMatrix G R` on any `k`-regular
graph with `1 ≤ k` (including `k = 1`). -/
theorem ihara_bass_edgeLaplacianMatrix_of_isRegular (R : Type*) [CommRing R]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) :
    ((X - C (k : R)) * (X - C ((k : R) - 2))) ^ Fintype.card V *
        (edgeLaplacianMatrix G R).charpoly =
      ((X - C (k : R)) * (X - C ((k : R) - 2))) ^ G.edgeFinset.card *
        (((C ((k : R) - 1) - X) ^ 2 + C ((k : R) - 1)) • (1 : Matrix V V R[X]) -
          (C ((k : R) - 1) - X) • (G.adjMatrix R).map C).det := by
  let p : R[X] := C ((k : R) - 1) - X
  let compHom : R[X] →+* R[X] := (Polynomial.aeval p).toRingHom
  have hb := congrArg compHom (ihara_bass_edgeAdjacencyMatrix G R)
  have hp2 : compHom ((X : R[X]) ^ 2 - 1) = (X - C (k : R)) * (X - C ((k : R) - 2)) := by
    change ((X : R[X]) ^ 2 - 1).comp p = _; dsimp [p]
    simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.one_comp, map_sub, map_one, map_ofNat]; ring
  have hchar :
      compHom (edgeAdjacencyMatrix G R).charpoly = (edgeLaplacianMatrix G R).charpoly := by
    rw [charpoly_edgeLaplacianMatrix_eq_comp_of_isRegular G R hreg hk]; rfl
  have hdet : compHom ((((X : R[X]) ^ 2 - 1) • (1 : Matrix V V R[X]) -
        (X : R[X]) • (G.adjMatrix R).map C + (G.degMatrix R).map C).det) =
      ((p ^ 2 + C ((k : R) - 1)) • (1 : Matrix V V R[X]) - p • (G.adjMatrix R).map C).det := by
    rw [RingHom.map_det]; congr 1; refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv
      simp [compHom, Polynomial.aeval_X, SimpleGraph.adjMatrix_apply, SimpleGraph.degMatrix,
        hreg.degree_eq u]; ring
    · by_cases hadj : G.Adj u v <;>
        simp [compHom, Polynomial.aeval_X, huv, hadj, SimpleGraph.adjMatrix_apply,
          SimpleGraph.degMatrix]
  simpa only [map_mul, map_pow, hp2, hchar, hdet] using hb

omit [DecidableEq V] in
/-- A `k`-regular finite graph with `2 ≤ k` has at least as many edges as vertices. -/
theorem card_verts_le_card_edgeFinset_of_isRegular {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 2 ≤ k) :
    Fintype.card V ≤ G.edgeFinset.card := by
  have hsum : Fintype.card G.Dart = Fintype.card V * k := by
    rw [SimpleGraph.dart_card_eq_sum_degrees]; simp [hreg.degree_eq]
  have h2 := SimpleGraph.dart_card_eq_twice_card_edges G
  have hle : 2 * Fintype.card V ≤ Fintype.card V * k :=
    (Nat.mul_comm 2 _).trans_le (Nat.mul_le_mul_left _ hk)
  omega

/-- Characteristic polynomial of the edge Laplacian matrix `N(G)` of a `k`-regular graph
(`2 ≤ k`) over any commutative ring `R`, factoring out `(X - k)^{m - n} (X - (k - 2))^{m - n}`. -/
theorem charpoly_edgeLaplacianMatrix_of_isRegular (R : Type*) [CommRing R]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 2 ≤ k) :
    (edgeLaplacianMatrix G R).charpoly =
      (X - C (k : R)) ^ (G.edgeFinset.card - Fintype.card V) *
        (X - C ((k : R) - 2)) ^ (G.edgeFinset.card - Fintype.card V) *
        (((C ((k : R) - 1) - X) ^ 2 + C ((k : R) - 1)) • (1 : Matrix V V R[X]) -
          (C ((k : R) - 1) - X) • (G.adjMatrix R).map C).det := by
  have hle := card_verts_le_card_edgeFinset_of_isRegular G hreg hk
  have hb := ihara_bass_edgeLaplacianMatrix_of_isRegular G R hreg (by omega)
  set q : R[X] := (X - C (k : R)) * (X - C ((k : R) - 2))
  have hmon : (q ^ Fintype.card V).Monic :=
    ((monic_X_sub_C (k : R)).mul (monic_X_sub_C ((k : R) - 2))).pow _
  have hsplit : q ^ G.edgeFinset.card =
      q ^ Fintype.card V * q ^ (G.edgeFinset.card - Fintype.card V) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hsplit, mul_assoc] at hb
  have hc : (edgeLaplacianMatrix G R).charpoly =
      q ^ (G.edgeFinset.card - Fintype.card V) *
        (((C ((k : R) - 1) - X) ^ 2 + C ((k : R) - 1)) • (1 : Matrix V V R[X]) -
          (C ((k : R) - 1) - X) • (G.adjMatrix R).map C).det :=
    sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hmon.mem_nonZeroDivisors).2 _
      (by linear_combination hb))
  simpa only [q, mul_pow] using hc

/-- Complete linear factorization over `ℂ` of `(edgeLaplacianMatrix G ℂ).charpoly` for a
`k`-regular graph (`2 ≤ k`) in terms of any indexing `lam : ι → ℂ` of the adjacency eigenvalues
of `G`, giving `k - 1 ± 1` (each of multiplicity `m - n`) together with
`k - 1 - (lam i ± √(lam i ^ 2 - 4(k - 1))) / 2`. -/
theorem charpoly_edgeLaplacianMatrix_of_isRegular_of_adjMatrix_charpoly
    {ι : Type*} [Fintype ι] {lam : ι → ℂ} {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 2 ≤ k)
    (hA : (G.adjMatrix ℂ).charpoly = ∏ i : ι, (X - C (lam i))) :
    (edgeLaplacianMatrix G ℂ).charpoly =
      (X - C ((k : ℂ) - 1 + 1)) ^ (G.edgeFinset.card - Fintype.card V) *
        (X - C ((k : ℂ) - 1 - 1)) ^ (G.edgeFinset.card - Fintype.card V) *
        ∏ i : ι,
          ((X - C ((k : ℂ) - 1 -
              (lam i + (lam i ^ 2 - 4 * ((k : ℂ) - 1)) ^ ((2 : ℕ)⁻¹ : ℂ)) / 2)) *
            (X - C ((k : ℂ) - 1 -
              (lam i - (lam i ^ 2 - 4 * ((k : ℂ) - 1)) ^ ((2 : ℕ)⁻¹ : ℂ)) / 2))) := by
  rw [charpoly_edgeLaplacianMatrix_of_isRegular G ℂ hreg hk,
    show (k : ℂ) - 1 + 1 = (k : ℂ) by ring, show (k : ℂ) - 1 - 1 = (k : ℂ) - 2 by ring]
  congr 1
  set c : ℂ := (k : ℂ) - 1
  have hcard : Fintype.card V = Fintype.card ι := by
    have hdeg1 := Matrix.charpoly_natDegree_eq_dim (G.adjMatrix ℂ)
    rw [hA, Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (lam i))] at hdeg1
    simpa [Polynomial.natDegree_X_sub_C] using hdeg1.symm
  have hpair : ∀ i : ι,
      (X - C (c - (lam i + (lam i ^ 2 - 4 * c) ^ ((2 : ℕ)⁻¹ : ℂ)) / 2)) *
        (X - C (c - (lam i - (lam i ^ 2 - 4 * c) ^ ((2 : ℕ)⁻¹ : ℂ)) / 2)) =
        (C c - X) ^ 2 - C (lam i) * (C c - X) + C c := fun i ↦ by
    have hq := quad_factor_complex (2 * c - lam i) (c ^ 2 - c * lam i + c)
      (lam i ^ 2 - 4 * c) (by ring)
    have hpoly : (C c - X) ^ 2 - C (lam i) * (C c - X) + C c =
        X ^ 2 - C (2 * c - lam i) * X + C (c ^ 2 - c * lam i + c) := by
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]; ring
    rw [hpoly, hq, mul_comm]
    congr 2 <;> congr 1 <;> ring
  simp_rw [hpair]
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  refine (Set.infinite_univ.sdiff (Set.finite_singleton c)).mono fun x hx ↦ ?_
  set w : ℂ := c - x
  have hwx : w ≠ 0 := sub_ne_zero.mpr (Set.mem_sdiff_singleton.mp hx).2.symm
  let evHom : ℂ[X] →+* ℂ := Polynomial.evalRingHom x
  have hlhs : Polynomial.eval x ((((C c - X) ^ 2 + C c) • (1 : Matrix V V ℂ[X]) -
        (C c - X) • (G.adjMatrix ℂ).map C).det) =
      ((w ^ 2 + c) • (1 : Matrix V V ℂ) - w • G.adjMatrix ℂ).det := by
    change evHom _ = _; rw [RingHom.map_det]; congr 1; refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v <;> by_cases hadj : G.Adj u v <;> simp [evHom, w, huv, hadj]
  have hsmul : (w ^ 2 + c) • (1 : Matrix V V ℂ) - w • G.adjMatrix ℂ =
      w • (Matrix.scalar V ((w ^ 2 + c) / w) - G.adjMatrix ℂ) := by
    refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; simp [mul_div_cancel₀ _ hwx]
    · simp [huv]
  have hpow : w ^ Fintype.card ι = ∏ _i : ι, w := by rw [Finset.prod_const, Finset.card_univ]
  change Polynomial.eval x _ = Polynomial.eval x _
  rw [hlhs, hsmul, Matrix.det_smul, ← Matrix.eval_charpoly, hA, Polynomial.eval_prod, hcard,
    hpow, ← Finset.prod_mul_distrib, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  rw [mul_sub, mul_div_cancel₀ _ hwx]; dsimp [w]; ring

omit [Fintype V] [DecidableEq V] in
/-- The real adjacency matrix `G.adjMatrix ℝ` of a simple graph is Hermitian. -/
theorem isHermitian_adjMatrix_real : (G.adjMatrix ℝ).IsHermitian := by
  ext u v; simp [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, G.adj_comm]

/-- Complete linear factorization over `ℂ` of `(edgeLaplacianMatrix G ℂ).charpoly` for a
`k`-regular graph (`2 ≤ k`) in terms of the real eigenvalues `hA.eigenvalues : V → ℝ` of the
symmetric adjacency matrix `G.adjMatrix ℝ`. -/
theorem charpoly_edgeLaplacianMatrix_of_isRegular_complex {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 2 ≤ k) :
    let hA : (G.adjMatrix ℝ).IsHermitian := isHermitian_adjMatrix_real G
    (edgeLaplacianMatrix G ℂ).charpoly =
      (X - C ((k : ℂ) - 1 + 1)) ^ (G.edgeFinset.card - Fintype.card V) *
        (X - C ((k : ℂ) - 1 - 1)) ^ (G.edgeFinset.card - Fintype.card V) *
        ∏ i : V,
          ((X - C ((k : ℂ) - 1 -
              ((hA.eigenvalues i : ℂ) +
                ((hA.eigenvalues i : ℂ) ^ 2 - 4 * ((k : ℂ) - 1)) ^ ((2 : ℕ)⁻¹ : ℂ)) / 2)) *
            (X - C ((k : ℂ) - 1 -
              ((hA.eigenvalues i : ℂ) -
                ((hA.eigenvalues i : ℂ) ^ 2 - 4 * ((k : ℂ) - 1)) ^ ((2 : ℕ)⁻¹ : ℂ)) / 2))) := by
  intro hA
  refine charpoly_edgeLaplacianMatrix_of_isRegular_of_adjMatrix_charpoly G hreg hk ?_
  have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hA.charpoly_eq
  have hAmap : (G.adjMatrix ℝ).map (algebraMap ℝ ℂ) = G.adjMatrix ℂ := by
    ext u v; by_cases hadj : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply, hadj]
  rw [← Matrix.charpoly_map, hAmap] at hmap
  simpa [Polynomial.map_prod] using hmap

/-- Eigenvalue multiset (characteristic polynomial roots with multiplicity) of `N(G)` over `ℂ`
for a `k`-regular graph (`2 ≤ k`), with `k - 1 ± 1` each of multiplicity `m - n` and the `2n`
quadratic lifts of the adjacency eigenvalues `hA.eigenvalues`. -/
theorem roots_charpoly_edgeLaplacianMatrix_of_isRegular_complex {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 2 ≤ k) :
    let hA : (G.adjMatrix ℝ).IsHermitian := isHermitian_adjMatrix_real G
    (edgeLaplacianMatrix G ℂ).charpoly.roots =
      Multiset.replicate (G.edgeFinset.card - Fintype.card V) ((k : ℂ) - 1 + 1) +
        Multiset.replicate (G.edgeFinset.card - Fintype.card V) ((k : ℂ) - 1 - 1) +
        ∑ i : V,
          ({(k : ℂ) - 1 -
              ((hA.eigenvalues i : ℂ) +
                ((hA.eigenvalues i : ℂ) ^ 2 - 4 * ((k : ℂ) - 1)) ^ ((2 : ℕ)⁻¹ : ℂ)) / 2} +
            {(k : ℂ) - 1 -
              ((hA.eigenvalues i : ℂ) -
                ((hA.eigenvalues i : ℂ) ^ 2 - 4 * ((k : ℂ) - 1)) ^ ((2 : ℕ)⁻¹ : ℂ)) / 2}) := by
  intro hA
  rw [charpoly_edgeLaplacianMatrix_of_isRegular_complex G hreg hk]
  let m₀ := G.edgeFinset.card - Fintype.card V
  let r₁ : V → ℂ := fun i ↦ (k : ℂ) - 1 - ((hA.eigenvalues i : ℂ) +
    ((hA.eigenvalues i : ℂ) ^ 2 - 4 * ((k : ℂ) - 1)) ^ ((2 : ℕ)⁻¹ : ℂ)) / 2
  let r₂ : V → ℂ := fun i ↦ (k : ℂ) - 1 - ((hA.eigenvalues i : ℂ) -
    ((hA.eigenvalues i : ℂ) ^ 2 - 4 * ((k : ℂ) - 1)) ^ ((2 : ℕ)⁻¹ : ℂ)) / 2
  have hm1 : ((X - C ((k : ℂ) - 1 + 1) : ℂ[X]) ^ m₀).Monic := (monic_X_sub_C _).pow m₀
  have hm2 : ((X - C ((k : ℂ) - 1 - 1) : ℂ[X]) ^ m₀).Monic := (monic_X_sub_C _).pow m₀
  have hm3 : (∏ i : V, ((X - C (r₁ i)) * (X - C (r₂ i)) : ℂ[X])).Monic :=
    monic_prod_of_monic _ _ fun i _ ↦ (monic_X_sub_C (r₁ i)).mul (monic_X_sub_C (r₂ i))
  change (((X - C ((k : ℂ) - 1 + 1)) ^ m₀ * (X - C ((k : ℂ) - 1 - 1)) ^ m₀ *
      ∏ i : V, ((X - C (r₁ i)) * (X - C (r₂ i))) : ℂ[X])).roots = _
  rw [Polynomial.roots_mul ((hm1.mul hm2).mul hm3).ne_zero,
    Polynomial.roots_mul (hm1.mul hm2).ne_zero, Polynomial.roots_pow, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
    Multiset.nsmul_singleton, Polynomial.roots_prod _ _ hm3.ne_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]

end RegularGraphSpectrum

end Papers.arxiv_2309_15841
