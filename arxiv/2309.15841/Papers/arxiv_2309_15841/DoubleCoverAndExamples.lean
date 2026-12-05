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

public import PaperLib.Combinatorics.SimpleGraph.PairStability.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2309_15841.Defs
public import Papers.arxiv_2309_15841.ForestAndTree

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Kronecker Double Cover Divisibility, Cycle Reducibility, and Six-Vertex Tree Spectra

Proves the characteristic-polynomial factorization and eigenvalue-multiplicity additivity for
`2 × 2` symmetric-pattern block matrices `[[A', B'], [B', A']]`, establishes Horton's block
decomposition of the edge adjacency and edge Laplacian matrices on the Kronecker double cover
(`SimpleGraph.bipartiteDoubleCover` and `G.tensorProd (completeGraph (Fin 2))`), deduces that the
characteristic polynomial of `N(G)` divides that of `N(G × K_2)`, carries out the explicit `6 × 6`
computation and reducibility analysis on `cycleGraph 3`, and computes the edge Laplacian
characteristic polynomials of all six non-isomorphic trees on six vertices. All results hold under
standard Lean axioms.

## Main declarations

- `charpoly_fromBlocks_self_symm`, `roots_charpoly_fromBlocks_self_symm`,
  `rootMultiplicity_fromBlocks_self_symm`: characteristic polynomial and eigenvalue multiplicity
  decomposition of `Matrix.fromBlocks A' B' B' A'` into `A' + B'` and `A' - B'`.
- `hortonDoubleCoverDartEquiv`, `bipartiteDoubleCoverDartEquiv`,
  `edgeAdjacencyMatrix_submatrix_hortonDoubleCoverDartEquiv`,
  `edgeLaplacianMatrix_submatrix_hortonDoubleCoverDartEquiv`,
  `edgeLaplacianMatrix_horton_conj_dartSwap`,
  `edgeLaplacianMatrix_submatrix_bipartiteDoubleCoverDartEquiv`: Horton's block formula and the
  block-circulant form of `N` on the bipartite double cover.
- `charpoly_edgeLaplacianMatrix_bipartiteDoubleCover`,
  `charpoly_edgeLaplacianMatrix_dvd_bipartiteDoubleCover`,
  `charpoly_edgeLaplacianMatrix_tensorProd_completeGraph_two`,
  `charpoly_edgeLaplacianMatrix_dvd_tensorProd_completeGraph_two`: factorization and divisibility
  of the edge Laplacian characteristic polynomial on `G.bipartiteDoubleCover` and
  `G.tensorProd (completeGraph (Fin 2))`.
- `cycleThreeOrientation`, `cycleThreeDartEquiv`,
  `edgeLaplacianMatrix_cycleGraph_three_submatrix`,
  `not_isIrreducible_edgeAdjacencyMatrix_cycleGraph_three`,
  `charpoly_edgeLaplacianMatrix_cycleGraph_three`,
  `rootMultiplicity_zero_edgeLaplacianMatrix_cycleGraph_three`: explicit orientation, `6 × 6`
  matrix, reducibility of `M(C_3)`, and multiplicity `2` of eigenvalue `0` for `N(C_3)`.
- `sixVertexPathTree`, `sixVertexBroomTree`, `sixVertexSubdividedStarTree`, `sixVertexForkTree`,
  `sixVertexDoubleStarTree`, `sixVertexStarTree` and their `IsTree` and `charpoly` theorems
  (together with `not_nonempty_iso_sixVertexBroomTree_sixVertexSubdividedStarTree` certifying the
  cospectral non-isomorphic pair).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.15841v1`), Section 1
(lines 76–176: `C_3` example and Figure 1) and Section 2 (lines 237–373: Table 1; lines 469–506:
Theorems 6 and 7).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2309_15841

open SimpleGraph Matrix Polynomial TauCeti.DoubledQuiver

/-! ### 1. Spectrum of `2 × 2` Block-Circulant Matrices `[[A', B'], [B', A']]` -/

section BlockCirculantTwo

variable {n R : Type*} [Fintype n] [DecidableEq n]

/-- For any two square matrices `A', B' : Matrix n n R` over a commutative ring `R`, the
characteristic polynomial of the `2 × 2` block matrix `[[A', B'], [B', A']]` factors as the
product `(A' + B').charpoly * (A' - B').charpoly`. -/
theorem charpoly_fromBlocks_self_symm [CommRing R] (A' B' : Matrix n n R) :
    (Matrix.fromBlocks A' B' B' A').charpoly =
      (A' + B').charpoly * (A' - B').charpoly := by
  let U₁ : Matrix (n ⊕ n) (n ⊕ n) R := Matrix.fromBlocks 1 0 1 1
  let U₂ : Matrix (n ⊕ n) (n ⊕ n) R := Matrix.fromBlocks 1 0 (-1) 1
  have hmul : U₁ * U₂ = 1 := by
    simp [U₁, U₂, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hconj :
      U₂ * Matrix.fromBlocks A' B' B' A' * U₁ =
        Matrix.fromBlocks (A' + B') B' 0 (A' - B') := by
    dsimp only [U₁, U₂]
    simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one,
      Matrix.mul_zero, Matrix.neg_mul, add_zero, zero_add]
    congr 1 <;> abel
  have hchar :
      (Matrix.fromBlocks A' B' B' A').charpoly =
        (U₂ * Matrix.fromBlocks A' B' B' A' * U₁).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hmul, Matrix.one_mul]
  rw [hchar, hconj, Matrix.charpoly_fromBlocks_zero₂₁]

/-- Over an integral domain `R`, the root multiset of the characteristic polynomial of
`[[A', B'], [B', A']]` is the multiset sum of the root multisets of `A' + B'` and `A' - B'`. -/
theorem roots_charpoly_fromBlocks_self_symm [CommRing R] [IsDomain R] (A' B' : Matrix n n R) :
    (Matrix.fromBlocks A' B' B' A').charpoly.roots =
      (A' + B').charpoly.roots + (A' - B').charpoly.roots := by
  rw [charpoly_fromBlocks_self_symm,
    Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
      (Matrix.charpoly_monic _).ne_zero)]

/-- Over an integral domain `R`, the algebraic multiplicity of any scalar `μ : R` as a root of the
characteristic polynomial of `[[A', B'], [B', A']]` equals the sum of its multiplicities in
`(A' + B').charpoly` and `(A' - B').charpoly`. -/
theorem rootMultiplicity_fromBlocks_self_symm [CommRing R] [IsDomain R]
    (A' B' : Matrix n n R) (μ : R) :
    (Matrix.fromBlocks A' B' B' A').charpoly.rootMultiplicity μ =
      (A' + B').charpoly.rootMultiplicity μ + (A' - B').charpoly.rootMultiplicity μ := by
  rw [charpoly_fromBlocks_self_symm,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
      (Matrix.charpoly_monic _).ne_zero)]

end BlockCirculantTwo

/-! ### 2. Horton's Block Formula and Kronecker Double Cover Divisibility -/

section KroneckerDoubleCover

variable {V : Type*} (G : SimpleGraph V)

private theorem degree_bipartiteDoubleCover_inl [Fintype V] [DecidableRel G.Adj] (v : V) :
    G.bipartiteDoubleCover.degree (.inl v) = G.degree v := by
  classical
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun (w : V) _ ↦ (Sum.inr w : V ⊕ V))
    (fun w hw ↦ (G.bipartiteDoubleCover.mem_neighborFinset (.inl v) (.inr w)).mpr
      ((G.mem_neighborFinset v w).mp hw))
    (fun _ _ _ _ h ↦ Sum.inr.inj h)
    (fun x hx ↦ ?_)).symm
  have hadj := (G.bipartiteDoubleCover.mem_neighborFinset (.inl v) x).mp hx
  rcases x with u | w
  · exact False.elim hadj
  · exact ⟨w, (G.mem_neighborFinset v w).mpr hadj, rfl⟩

private theorem degree_bipartiteDoubleCover_inr [Fintype V] [DecidableRel G.Adj] (v : V) :
    G.bipartiteDoubleCover.degree (.inr v) = G.degree v := by
  classical
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun (w : V) _ ↦ (Sum.inl w : V ⊕ V))
    (fun w hw ↦ (G.bipartiteDoubleCover.mem_neighborFinset (.inr v) (.inl w)).mpr
      ((G.mem_neighborFinset v w).mp hw))
    (fun _ _ _ _ h ↦ Sum.inl.inj h)
    (fun x hx ↦ ?_)).symm
  have hadj := (G.bipartiteDoubleCover.mem_neighborFinset (.inr v) x).mp hx
  rcases x with w | u
  · exact ⟨w, (G.mem_neighborFinset v w).mpr hadj, rfl⟩
  · exact False.elim hadj

/-- Horton's sheet-oriented dart bijection `G.Dart ⊕ G.Dart ≃ G.bipartiteDoubleCover.Dart`,
sending `.inl d` to the sheet-crossing dart `(.inl d.fst, .inr d.snd)` and `.inr d` to its
reversal `(.inr d.snd, .inl d.fst)`. -/
def hortonDoubleCoverDartEquiv : G.Dart ⊕ G.Dart ≃ G.bipartiteDoubleCover.Dart where
  toFun
    | .inl d => ⟨(.inl d.fst, .inr d.snd), d.adj⟩
    | .inr d => ⟨(.inr d.snd, .inl d.fst), d.adj.symm⟩
  invFun d :=
    match h₁ : d.fst, h₂ : d.snd with
    | .inl u, .inr v => .inl ⟨(u, v), by have := d.adj; rwa [h₁, h₂] at this⟩
    | .inr v, .inl u => .inr ⟨(u, v), by have := d.adj; rw [h₁, h₂] at this; exact this.symm⟩
    | .inl _, .inl _ => False.elim (by have := d.adj; rw [h₁, h₂] at this; exact this)
    | .inr _, .inr _ => False.elim (by have := d.adj; rw [h₁, h₂] at this; exact this)
  left_inv := by rintro (d | d) <;> rfl
  right_inv := by
    rintro ⟨⟨x, y⟩, hadj⟩
    rcases x with u | v <;> rcases y with u' | v'
    · exact False.elim hadj
    · rfl
    · rfl
    · exact False.elim hadj

theorem hortonDoubleCoverDartEquiv_inl (d : G.Dart) :
    hortonDoubleCoverDartEquiv G (.inl d) = ⟨(.inl d.fst, .inr d.snd), d.adj⟩ := rfl

theorem hortonDoubleCoverDartEquiv_inr (d : G.Dart) :
    hortonDoubleCoverDartEquiv G (.inr d) = ⟨(.inr d.snd, .inl d.fst), d.adj.symm⟩ := rfl

theorem hortonDoubleCoverDartEquiv_inl_fst (d : G.Dart) :
    (hortonDoubleCoverDartEquiv G (.inl d)).fst = .inl d.fst := rfl

theorem hortonDoubleCoverDartEquiv_inl_snd (d : G.Dart) :
    (hortonDoubleCoverDartEquiv G (.inl d)).snd = .inr d.snd := rfl

theorem hortonDoubleCoverDartEquiv_inr_fst (d : G.Dart) :
    (hortonDoubleCoverDartEquiv G (.inr d)).fst = .inr d.snd := rfl

theorem hortonDoubleCoverDartEquiv_inr_snd (d : G.Dart) :
    (hortonDoubleCoverDartEquiv G (.inr d)).snd = .inl d.fst := rfl

/-- Canonical sheet-lifting dart bijection `G.Dart ⊕ G.Dart ≃ G.bipartiteDoubleCover.Dart`,
sending `.inl d` to `(.inl d.fst, .inr d.snd)` and `.inr d` to `(.inr d.fst, .inl d.snd)`. -/
def bipartiteDoubleCoverDartEquiv : G.Dart ⊕ G.Dart ≃ G.bipartiteDoubleCover.Dart where
  toFun
    | .inl d => ⟨(.inl d.fst, .inr d.snd), d.adj⟩
    | .inr d => ⟨(.inr d.fst, .inl d.snd), d.adj⟩
  invFun d :=
    match h₁ : d.fst, h₂ : d.snd with
    | .inl u, .inr v => .inl ⟨(u, v), by have := d.adj; rwa [h₁, h₂] at this⟩
    | .inr u, .inl v => .inr ⟨(u, v), by have := d.adj; rwa [h₁, h₂] at this⟩
    | .inl _, .inl _ => False.elim (by have := d.adj; rw [h₁, h₂] at this; exact this)
    | .inr _, .inr _ => False.elim (by have := d.adj; rw [h₁, h₂] at this; exact this)
  left_inv := by rintro (d | d) <;> rfl
  right_inv := by
    rintro ⟨⟨x, y⟩, hadj⟩
    rcases x with u | u <;> rcases y with v | v
    · exact False.elim hadj
    · rfl
    · rfl
    · exact False.elim hadj

theorem bipartiteDoubleCoverDartEquiv_inl (d : G.Dart) :
    bipartiteDoubleCoverDartEquiv G (.inl d) = ⟨(.inl d.fst, .inr d.snd), d.adj⟩ := rfl

theorem bipartiteDoubleCoverDartEquiv_inr (d : G.Dart) :
    bipartiteDoubleCoverDartEquiv G (.inr d) = ⟨(.inr d.fst, .inl d.snd), d.adj⟩ := rfl

theorem bipartiteDoubleCoverDartEquiv_inl_fst (d : G.Dart) :
    (bipartiteDoubleCoverDartEquiv G (.inl d)).fst = .inl d.fst := rfl

theorem bipartiteDoubleCoverDartEquiv_inl_snd (d : G.Dart) :
    (bipartiteDoubleCoverDartEquiv G (.inl d)).snd = .inr d.snd := rfl

theorem bipartiteDoubleCoverDartEquiv_inr_fst (d : G.Dart) :
    (bipartiteDoubleCoverDartEquiv G (.inr d)).fst = .inr d.fst := rfl

theorem bipartiteDoubleCoverDartEquiv_inr_snd (d : G.Dart) :
    (bipartiteDoubleCoverDartEquiv G (.inr d)).snd = .inl d.snd := rfl

variable (R : Type*)

/-- Horton's block formula for the edge adjacency matrix of `G.bipartiteDoubleCover`: in the
`hortonDoubleCoverDartEquiv` ordering, `M` has the `2 × 2` block form `[[0, M J], [J M, 0]]`. -/
theorem edgeAdjacencyMatrix_submatrix_hortonDoubleCoverDartEquiv [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] [Semiring R] :
    (edgeAdjacencyMatrix G.bipartiteDoubleCover R).submatrix
        (hortonDoubleCoverDartEquiv G) (hortonDoubleCoverDartEquiv G) =
      Matrix.fromBlocks 0 (edgeAdjacencyMatrix G R * dartSwapMatrix G R)
        (dartSwapMatrix G R * edgeAdjacencyMatrix G R) 0 := by
  ext (d₁ | d₁) (d₂ | d₂)
  · simp [-SimpleGraph.bipartiteDoubleCover, Matrix.submatrix_apply, edgeAdjacencyMatrix_apply,
      hortonDoubleCoverDartEquiv_inl_fst, hortonDoubleCoverDartEquiv_inl_snd]
  · simp only [Matrix.submatrix_apply, edgeAdjacencyMatrix_apply,
      hortonDoubleCoverDartEquiv_inl_fst, hortonDoubleCoverDartEquiv_inl_snd,
      hortonDoubleCoverDartEquiv_inr_fst, hortonDoubleCoverDartEquiv_inr_snd,
      Sum.inr.injEq, ne_eq, Sum.inl.injEq, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply,
      dartSwapMatrix_apply]
    rw [Finset.sum_eq_single d₂.symm]
    · simp [Dart.symm_symm]
    · intro d _ hd
      have hne : d.symm ≠ d₂ := fun h ↦ hd (by rw [← h, Dart.symm_symm])
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
    · simp
  · simp only [Matrix.submatrix_apply, edgeAdjacencyMatrix_apply,
      hortonDoubleCoverDartEquiv_inl_fst, hortonDoubleCoverDartEquiv_inl_snd,
      hortonDoubleCoverDartEquiv_inr_fst, hortonDoubleCoverDartEquiv_inr_snd,
      Sum.inl.injEq, ne_eq, Sum.inr.injEq, Matrix.fromBlocks_apply₂₁, Matrix.mul_apply,
      dartSwapMatrix_apply]
    rw [Finset.sum_eq_single d₁.symm]
    · simp
    · intro d _ hd
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd.symm, zero_mul]
    · simp
  · simp [-SimpleGraph.bipartiteDoubleCover, Matrix.submatrix_apply, edgeAdjacencyMatrix_apply,
      hortonDoubleCoverDartEquiv_inr_fst, hortonDoubleCoverDartEquiv_inr_snd]

/-- Block form of the edge degree matrix of `G.bipartiteDoubleCover` in Horton's dart ordering:
`[[D, 0], [0, J D J]]`. -/
theorem edgeDegMatrix_submatrix_hortonDoubleCoverDartEquiv [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] [Semiring R] :
    (edgeDegMatrix G.bipartiteDoubleCover R).submatrix
        (hortonDoubleCoverDartEquiv G) (hortonDoubleCoverDartEquiv G) =
      Matrix.fromBlocks (edgeDegMatrix G R) 0 0
        (dartSwapMatrix G R * edgeDegMatrix G R * dartSwapMatrix G R) := by
  ext (d₁ | d₁) (d₂ | d₂)
  · simp only [Matrix.submatrix_apply, edgeDegMatrix_apply,
      (hortonDoubleCoverDartEquiv G).injective.eq_iff, Sum.inl.injEq, Matrix.fromBlocks_apply₁₁]
    have hdeg_inr :
        G.bipartiteDoubleCover.degree (hortonDoubleCoverDartEquiv G (.inl d₁)).snd =
          G.degree d₁.snd := by
      convert degree_bipartiteDoubleCover_inr G d₁.snd; rfl
    rw [hdeg_inr]
  · simp only [Matrix.submatrix_apply, edgeDegMatrix_apply,
      (hortonDoubleCoverDartEquiv G).injective.eq_iff, reduceCtorEq, ↓reduceIte,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  · simp only [Matrix.submatrix_apply, edgeDegMatrix_apply,
      (hortonDoubleCoverDartEquiv G).injective.eq_iff, reduceCtorEq, ↓reduceIte,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  · simp only [Matrix.submatrix_apply, edgeDegMatrix_apply,
      (hortonDoubleCoverDartEquiv G).injective.eq_iff, Sum.inr.injEq,
      Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, dartSwapMatrix_apply]
    have hdeg_inl :
        G.bipartiteDoubleCover.degree (hortonDoubleCoverDartEquiv G (.inr d₁)).snd =
          G.degree d₁.fst := by
      convert degree_bipartiteDoubleCover_inl G d₁.fst; rfl
    rw [hdeg_inl, Finset.sum_eq_single d₂.symm]
    · rw [Finset.sum_eq_single d₁.symm]
      · simp only [Dart.symm_symm, ↓reduceIte, mul_one, one_mul]
        by_cases h : d₁ = d₂
        · subst h
          simp only [↓reduceIte]
          rfl
        · have h' : d₁.symm ≠ d₂.symm := fun hs ↦ h (Dart.symm_involutive.injective hs)
          simp only [h, h', ↓reduceIte]
      · intro x _ hx
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx.symm, zero_mul]
      · simp
    · intro y _ hy
      have hy' : y.symm ≠ d₂ := fun h ↦ hy (by rw [← h, Dart.symm_symm])
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy', mul_zero]
    · simp

/-- Block form of the edge Laplacian matrix of `G.bipartiteDoubleCover` in Horton's dart ordering:
`[[D, -M J], [-J M, J D J]]`. -/
theorem edgeLaplacianMatrix_submatrix_hortonDoubleCoverDartEquiv [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] [Ring R] :
    (edgeLaplacianMatrix G.bipartiteDoubleCover R).submatrix
        (hortonDoubleCoverDartEquiv G) (hortonDoubleCoverDartEquiv G) =
      Matrix.fromBlocks (edgeDegMatrix G R)
        (-(edgeAdjacencyMatrix G R * dartSwapMatrix G R))
        (-(dartSwapMatrix G R * edgeAdjacencyMatrix G R))
        (dartSwapMatrix G R * edgeDegMatrix G R * dartSwapMatrix G R) := by
  have hsub :
      (edgeLaplacianMatrix G.bipartiteDoubleCover R).submatrix
          (hortonDoubleCoverDartEquiv G) (hortonDoubleCoverDartEquiv G) =
        (edgeDegMatrix G.bipartiteDoubleCover R).submatrix
            (hortonDoubleCoverDartEquiv G) (hortonDoubleCoverDartEquiv G) -
          (edgeAdjacencyMatrix G.bipartiteDoubleCover R).submatrix
            (hortonDoubleCoverDartEquiv G) (hortonDoubleCoverDartEquiv G) := rfl
  rw [hsub, edgeDegMatrix_submatrix_hortonDoubleCoverDartEquiv,
    edgeAdjacencyMatrix_submatrix_hortonDoubleCoverDartEquiv]
  ext (d₁ | d₁) (d₂ | d₂) <;> simp

/-- Conjugating Horton's block form of `N(G.bipartiteDoubleCover)` by the block permutation matrix
`P = [[1, 0], [0, J]]` produces the `2 × 2` block-circulant matrix `[[D, -M], [-M, D]]`. -/
theorem edgeLaplacianMatrix_horton_conj_dartSwap [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] [Ring R] :
    let P : Matrix (G.Dart ⊕ G.Dart) (G.Dart ⊕ G.Dart) R :=
      Matrix.fromBlocks 1 0 0 (dartSwapMatrix G R)
    Pᵀ * ((edgeLaplacianMatrix G.bipartiteDoubleCover R).submatrix
        (hortonDoubleCoverDartEquiv G) (hortonDoubleCoverDartEquiv G)) * P =
      Matrix.fromBlocks (edgeDegMatrix G R) (-edgeAdjacencyMatrix G R)
        (-edgeAdjacencyMatrix G R) (edgeDegMatrix G R) := by
  have hJsymm : (dartSwapMatrix G R)ᵀ = dartSwapMatrix G R := by
    ext d₁ d₂
    simp only [Matrix.transpose_apply, dartSwapMatrix_apply]
    have heq : (d₂.symm = d₁) ↔ (d₁.symm = d₂) :=
      ⟨fun h ↦ by rw [← h, Dart.symm_symm], fun h ↦ by rw [← h, Dart.symm_symm]⟩
    simp [heq]
  dsimp only
  rw [edgeLaplacianMatrix_submatrix_hortonDoubleCoverDartEquiv, Matrix.fromBlocks_transpose,
    Matrix.transpose_one, Matrix.transpose_zero, hJsymm]
  simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_zero]
  congr 1
  · rw [Matrix.mul_assoc, dartSwapMatrix_mul_self, Matrix.mul_one]
  · rw [← Matrix.mul_assoc, dartSwapMatrix_mul_self, Matrix.one_mul]
  · calc dartSwapMatrix G R *
          (dartSwapMatrix G R * edgeDegMatrix G R * dartSwapMatrix G R) *
          dartSwapMatrix G R
        = (dartSwapMatrix G R * dartSwapMatrix G R) * edgeDegMatrix G R *
            (dartSwapMatrix G R * dartSwapMatrix G R) := by
          simp only [Matrix.mul_assoc]
      _ = edgeDegMatrix G R := by
          rw [dartSwapMatrix_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- In the sheet-lifting dart ordering `bipartiteDoubleCoverDartEquiv`, the edge adjacency matrix
of `G.bipartiteDoubleCover` is `[[0, M], [M, 0]]`. -/
theorem edgeAdjacencyMatrix_submatrix_bipartiteDoubleCoverDartEquiv [DecidableEq V]
    [Zero R] [One R] :
    (edgeAdjacencyMatrix G.bipartiteDoubleCover R).submatrix
        (bipartiteDoubleCoverDartEquiv G) (bipartiteDoubleCoverDartEquiv G) =
      Matrix.fromBlocks 0 (edgeAdjacencyMatrix G R) (edgeAdjacencyMatrix G R) 0 := by
  ext (d₁ | d₁) (d₂ | d₂) <;>
    simp [-SimpleGraph.bipartiteDoubleCover, Matrix.submatrix_apply, edgeAdjacencyMatrix_apply,
      bipartiteDoubleCoverDartEquiv_inl_fst, bipartiteDoubleCoverDartEquiv_inl_snd,
      bipartiteDoubleCoverDartEquiv_inr_fst, bipartiteDoubleCoverDartEquiv_inr_snd]

/-- In the sheet-lifting dart ordering `bipartiteDoubleCoverDartEquiv`, the edge Laplacian matrix
of `G.bipartiteDoubleCover` is `[[D, -M], [-M, D]]`. -/
theorem edgeLaplacianMatrix_submatrix_bipartiteDoubleCoverDartEquiv [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] [Ring R] :
    (edgeLaplacianMatrix G.bipartiteDoubleCover R).submatrix
        (bipartiteDoubleCoverDartEquiv G) (bipartiteDoubleCoverDartEquiv G) =
      Matrix.fromBlocks (edgeDegMatrix G R) (-edgeAdjacencyMatrix G R)
        (-edgeAdjacencyMatrix G R) (edgeDegMatrix G R) := by
  have hdeg :
      (edgeDegMatrix G.bipartiteDoubleCover R).submatrix
          (bipartiteDoubleCoverDartEquiv G) (bipartiteDoubleCoverDartEquiv G) =
        Matrix.fromBlocks (edgeDegMatrix G R) 0 0 (edgeDegMatrix G R) := by
    ext (d₁ | d₁) (d₂ | d₂)
    · simp only [Matrix.submatrix_apply, edgeDegMatrix_apply,
        (bipartiteDoubleCoverDartEquiv G).injective.eq_iff, Sum.inl.injEq,
        Matrix.fromBlocks_apply₁₁]
      have hdeg_inr :
          G.bipartiteDoubleCover.degree (bipartiteDoubleCoverDartEquiv G (.inl d₁)).snd =
            G.degree d₁.snd := by
        convert degree_bipartiteDoubleCover_inr G d₁.snd; rfl
      rw [hdeg_inr]
    · simp only [Matrix.submatrix_apply, edgeDegMatrix_apply,
        (bipartiteDoubleCoverDartEquiv G).injective.eq_iff, reduceCtorEq, ↓reduceIte,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · simp only [Matrix.submatrix_apply, edgeDegMatrix_apply,
        (bipartiteDoubleCoverDartEquiv G).injective.eq_iff, reduceCtorEq, ↓reduceIte,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · simp only [Matrix.submatrix_apply, edgeDegMatrix_apply,
        (bipartiteDoubleCoverDartEquiv G).injective.eq_iff, Sum.inr.injEq,
        Matrix.fromBlocks_apply₂₂]
      have hdeg_inl :
          G.bipartiteDoubleCover.degree (bipartiteDoubleCoverDartEquiv G (.inr d₁)).snd =
            G.degree d₁.snd := by
        convert degree_bipartiteDoubleCover_inl G d₁.snd; rfl
      rw [hdeg_inl]
  have hsub :
      (edgeLaplacianMatrix G.bipartiteDoubleCover R).submatrix
          (bipartiteDoubleCoverDartEquiv G) (bipartiteDoubleCoverDartEquiv G) =
        (edgeDegMatrix G.bipartiteDoubleCover R).submatrix
            (bipartiteDoubleCoverDartEquiv G) (bipartiteDoubleCoverDartEquiv G) -
          (edgeAdjacencyMatrix G.bipartiteDoubleCover R).submatrix
            (bipartiteDoubleCoverDartEquiv G) (bipartiteDoubleCoverDartEquiv G) := rfl
  rw [hsub, hdeg, edgeAdjacencyMatrix_submatrix_bipartiteDoubleCoverDartEquiv]
  ext (d₁ | d₁) (d₂ | d₂) <;> simp

/-- For any finite simple graph `G` and commutative ring `R`, the characteristic polynomial of the
edge Laplacian matrix of `G.bipartiteDoubleCover` factors as
`(edgeLaplacianMatrix G R).charpoly * (edgeDegMatrix G R + edgeAdjacencyMatrix G R).charpoly`. -/
theorem charpoly_edgeLaplacianMatrix_bipartiteDoubleCover [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] [CommRing R] :
    (edgeLaplacianMatrix G.bipartiteDoubleCover R).charpoly =
      (edgeLaplacianMatrix G R).charpoly *
        (edgeDegMatrix G R + edgeAdjacencyMatrix G R).charpoly := by
  have hre :
      (edgeLaplacianMatrix G.bipartiteDoubleCover R).charpoly =
        ((edgeLaplacianMatrix G.bipartiteDoubleCover R).submatrix
          (bipartiteDoubleCoverDartEquiv G) (bipartiteDoubleCoverDartEquiv G)).charpoly := by
    change _ = (Matrix.reindex (bipartiteDoubleCoverDartEquiv G).symm
      (bipartiteDoubleCoverDartEquiv G).symm
      (edgeLaplacianMatrix G.bipartiteDoubleCover R)).charpoly
    exact (Matrix.charpoly_reindex _ _).symm
  rw [hre, edgeLaplacianMatrix_submatrix_bipartiteDoubleCoverDartEquiv,
    charpoly_fromBlocks_self_symm, ← sub_eq_add_neg, sub_neg_eq_add, ← edgeLaplacianMatrix_def]

/-- For any finite simple graph `G` and commutative ring `R`, the characteristic polynomial of
`edgeLaplacianMatrix G R` divides that of `edgeLaplacianMatrix G.bipartiteDoubleCover R`. -/
theorem charpoly_edgeLaplacianMatrix_dvd_bipartiteDoubleCover [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] [CommRing R] :
    (edgeLaplacianMatrix G R).charpoly ∣
      (edgeLaplacianMatrix G.bipartiteDoubleCover R).charpoly := by
  rw [charpoly_edgeLaplacianMatrix_bipartiteDoubleCover]
  exact dvd_mul_right _ _

/-- For any finite simple graph `G` and commutative ring `R`, the characteristic polynomial of the
edge Laplacian matrix of the Kronecker double cover `G.tensorProd (completeGraph (Fin 2))` factors
as `(edgeLaplacianMatrix G R).charpoly * (edgeDegMatrix G R + edgeAdjacencyMatrix G R).charpoly`.
-/
theorem charpoly_edgeLaplacianMatrix_tensorProd_completeGraph_two [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] [CommRing R] :
    (edgeLaplacianMatrix (G.tensorProd (completeGraph (Fin 2))) R).charpoly =
      (edgeLaplacianMatrix G R).charpoly *
        (edgeDegMatrix G R + edgeAdjacencyMatrix G R).charpoly := by
  rw [← edgeLaplacianMatrix_charpoly_iso R G.bipartiteDoubleCoverIsoTensorProd,
    charpoly_edgeLaplacianMatrix_bipartiteDoubleCover]

/-- For any finite simple graph `G` and commutative ring `R`, the characteristic polynomial of
`edgeLaplacianMatrix G R` divides that of the Kronecker double cover
`edgeLaplacianMatrix (G.tensorProd (completeGraph (Fin 2))) R`. -/
theorem charpoly_edgeLaplacianMatrix_dvd_tensorProd_completeGraph_two [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] [CommRing R] :
    (edgeLaplacianMatrix G R).charpoly ∣
      (edgeLaplacianMatrix (G.tensorProd (completeGraph (Fin 2))) R).charpoly := by
  rw [charpoly_edgeLaplacianMatrix_tensorProd_completeGraph_two]
  exact dvd_mul_right _ _

end KroneckerDoubleCover

/-! ### 3. Explicit Computation and Reducibility on `cycleGraph 3` -/

section CycleThreeExample

/-- Cyclic orientation of `cycleGraph 3` consisting of the three forward darts `0 → 1`, `1 → 2`,
and `2 → 0`. -/
def cycleThreeOrientation : Orientation (cycleGraph 3) where
  carrier := {d : (cycleGraph 3).Dart | d.snd - d.fst = 1}
  symm_mem_iff_notMem d := by
    rcases d with ⟨⟨u, v⟩, hadj⟩
    have hne : u ≠ v := (cycleGraph 3).ne_of_adj hadj
    change u - v = 1 ↔ ¬ (v - u = 1)
    revert hne
    fin_cases u <;> fin_cases v <;> decide

@[simp]
theorem mem_cycleThreeOrientation_iff (d : (cycleGraph 3).Dart) :
    d ∈ cycleThreeOrientation ↔ d.snd - d.fst = 1 := Iff.rfl

/-- Explicit enumeration `Fin 6 ≃ (cycleGraph 3).Dart` listing the three forward cyclic darts
`(0, 1)`, `(1, 2)`, `(2, 0)` followed by their reversals `(1, 0)`, `(2, 1)`, `(0, 2)`. -/
def cycleThreeDartEquiv : Fin 6 ≃ (cycleGraph 3).Dart where
  toFun
    | 0 => ⟨(0, 1), by decide⟩
    | 1 => ⟨(1, 2), by decide⟩
    | 2 => ⟨(2, 0), by decide⟩
    | 3 => ⟨(1, 0), by decide⟩
    | 4 => ⟨(2, 1), by decide⟩
    | 5 => ⟨(0, 2), by decide⟩
  invFun d :=
    match d.fst, d.snd with
    | 0, 1 => 0
    | 1, 2 => 1
    | 2, 0 => 2
    | 1, 0 => 3
    | 2, 1 => 4
    | _, _ => 5
  left_inv i := by fin_cases i <;> rfl
  right_inv d := by
    rcases d with ⟨⟨u, v⟩, hadj⟩
    fin_cases u <;> fin_cases v <;> first | rfl | exact absurd hadj (by decide)

/-- The first three darts of `cycleThreeDartEquiv` belong to `cycleThreeOrientation`, and the last
three darts are their respective reversals. -/
theorem cycleThreeDartEquiv_orientation_and_symm (i : Fin 3) :
    cycleThreeDartEquiv (Fin.castAdd 3 i) ∈ cycleThreeOrientation ∧
      cycleThreeDartEquiv (Fin.natAdd 3 i) = (cycleThreeDartEquiv (Fin.castAdd 3 i)).symm := by
  rw [mem_cycleThreeOrientation_iff]
  fin_cases i <;> decide

/-- Explicit `6 × 6` edge adjacency matrix of `cycleGraph 3` with respect to
`cycleThreeDartEquiv`, decomposing into two disjoint directed `3`-cycles `(0 → 1 → 2 → 0)` and
`(3 → 5 → 4 → 3)`. -/
theorem edgeAdjacencyMatrix_cycleGraph_three_submatrix (R : Type*) [Zero R] [One R] :
    (edgeAdjacencyMatrix (cycleGraph 3) R).submatrix cycleThreeDartEquiv cycleThreeDartEquiv =
      !![0, 1, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 0;
         1, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 1;
         0, 0, 0, 1, 0, 0;
         0, 0, 0, 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cycleThreeDartEquiv, edgeAdjacencyMatrix_apply]

/-- Explicit `6 × 6` edge Laplacian matrix of `cycleGraph 3` with respect to
`cycleThreeDartEquiv`. -/
theorem edgeLaplacianMatrix_cycleGraph_three_submatrix (R : Type*) [Ring R] :
    (edgeLaplacianMatrix (cycleGraph 3) R).submatrix cycleThreeDartEquiv cycleThreeDartEquiv =
      !![ 1, -1,  0,  0,  0,  0;
          0,  1, -1,  0,  0,  0;
         -1,  0,  1,  0,  0,  0;
          0,  0,  0,  1,  0, -1;
          0,  0,  0, -1,  1,  0;
          0,  0,  0,  0, -1,  1] := by
  have hdeg : ∀ v : Fin 3, (cycleGraph 3).degree v = 2 :=
    fun v ↦ SimpleGraph.cycleGraph_degree_three_le (n := 0) (v := v)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycleThreeDartEquiv, edgeLaplacianMatrix_apply, hdeg]

private lemma edgeAdjacencyMatrix_cycleGraph_three_eq_zero_of_orientation
    {d₁ d₂ : (cycleGraph 3).Dart} (hd₁ : d₁ ∈ cycleThreeOrientation)
    (hd₂ : d₂ ∉ cycleThreeOrientation) :
    edgeAdjacencyMatrix (cycleGraph 3) ℝ d₁ d₂ = 0 := by
  rw [edgeAdjacencyMatrix_apply]
  refine ite_eq_right_iff.mpr fun hcond ↦ False.elim (hd₂ ?_)
  have hfin : ∀ u₁ v₁ u₂ v₂ : Fin 3,
      v₁ - u₁ = 1 → v₁ = u₂ → u₁ ≠ v₂ → u₂ ≠ v₂ → v₂ - u₂ = 1 := by decide
  exact hfin d₁.fst d₁.snd d₂.fst d₂.snd hd₁ hcond.1 hcond.2 d₂.adj.ne

private lemma edgeAdjacencyMatrix_cycleGraph_three_pow_eq_zero_of_orientation :
    ∀ (k : ℕ) {d₁ d₂ : (cycleGraph 3).Dart},
      d₁ ∈ cycleThreeOrientation → d₂ ∉ cycleThreeOrientation →
      (edgeAdjacencyMatrix (cycleGraph 3) ℝ ^ k) d₁ d₂ = 0
  | 0, d₁, d₂, hd₁, hd₂ => by
    have hne : d₁ ≠ d₂ := fun h ↦ hd₂ (h ▸ hd₁)
    simp [hne]
  | k + 1, d₁, d₂, hd₁, hd₂ => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    by_cases hd : d ∈ cycleThreeOrientation
    · rw [edgeAdjacencyMatrix_cycleGraph_three_eq_zero_of_orientation hd hd₂, mul_zero]
    · rw [edgeAdjacencyMatrix_cycleGraph_three_pow_eq_zero_of_orientation k hd₁ hd, zero_mul]

/-- The edge adjacency matrix `M(C_3)` over `ℝ` is reducible (not irreducible), since its quiver
splits into the two disconnected directed `3`-cycles `cycleThreeOrientation` and its reversal. -/
theorem not_isIrreducible_edgeAdjacencyMatrix_cycleGraph_three :
    ¬ (edgeAdjacencyMatrix (cycleGraph 3) ℝ).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (edgeAdjacencyMatrix_nonneg (cycleGraph 3) ℝ)]
  intro hall
  obtain ⟨k, _, hk⟩ := hall (cycleThreeDartEquiv 0) (cycleThreeDartEquiv 3)
  have h0 : cycleThreeDartEquiv 0 ∈ cycleThreeOrientation :=
    (cycleThreeDartEquiv_orientation_and_symm 0).1
  have hnot3 : cycleThreeDartEquiv 3 ∉ cycleThreeOrientation := by
    rw [mem_cycleThreeOrientation_iff]
    decide
  rw [edgeAdjacencyMatrix_cycleGraph_three_pow_eq_zero_of_orientation k h0 hnot3] at hk
  exact lt_irrefl 0 hk

/-- Over any commutative ring `R`, the characteristic polynomial of the edge Laplacian matrix of
`cycleGraph 3` equals `X ^ 2 * (X ^ 2 - 3 * X + 3) ^ 2`. -/
theorem charpoly_edgeLaplacianMatrix_cycleGraph_three (R : Type*) [CommRing R] :
    (edgeLaplacianMatrix (cycleGraph 3) R).charpoly =
      X ^ 2 * (X ^ 2 - 3 * X + 3) ^ 2 := by
  let C₁ : Matrix (Fin 3) (Fin 3) R := !![1, -1, 0; 0, 1, -1; -1, 0, 1]
  let eSum : Fin 3 ⊕ Fin 3 ≃ (cycleGraph 3).Dart := finSumFinEquiv.trans cycleThreeDartEquiv
  have hre :
      (edgeLaplacianMatrix (cycleGraph 3) R).charpoly =
        ((edgeLaplacianMatrix (cycleGraph 3) R).submatrix eSum eSum).charpoly := by
    change _ = (Matrix.reindex eSum.symm eSum.symm
      (edgeLaplacianMatrix (cycleGraph 3) R)).charpoly
    exact (Matrix.charpoly_reindex _ _).symm
  have hblocks :
      (edgeLaplacianMatrix (cycleGraph 3) R).submatrix eSum eSum =
        Matrix.fromBlocks C₁ 0 0 C₁ᵀ := by
    have hcomp :
        (edgeLaplacianMatrix (cycleGraph 3) R).submatrix eSum eSum =
          ((edgeLaplacianMatrix (cycleGraph 3) R).submatrix
            cycleThreeDartEquiv cycleThreeDartEquiv).submatrix
              finSumFinEquiv finSumFinEquiv := rfl
    rw [hcomp, edgeLaplacianMatrix_cycleGraph_three_submatrix R]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
  have hC₁ : C₁.charpoly = X * (X ^ 2 - 3 * X + 3) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [Matrix.charmatrix, C₁]
    ring
  rw [hre, hblocks, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_transpose, hC₁]
  ring

/-- Over any characteristic-zero field `K` (in particular `ℝ` and `ℂ`), the eigenvalue `0` of
`edgeLaplacianMatrix (cycleGraph 3) K` has algebraic multiplicity `2` (and is therefore not a
simple eigenvalue). -/
theorem rootMultiplicity_zero_edgeLaplacianMatrix_cycleGraph_three
    (K : Type*) [Field K] [CharZero K] :
    (edgeLaplacianMatrix (cycleGraph 3) K).charpoly.rootMultiplicity 0 = 2 := by
  let q : K[X] := (X ^ 2 - 3 * X + 3) ^ 2
  have hfac : (edgeLaplacianMatrix (cycleGraph 3) K).charpoly = q * (X - C 0) ^ 2 := by
    rw [charpoly_edgeLaplacianMatrix_cycleGraph_three K]
    simp [q, mul_comm]
  have hq_eval : q.eval 0 ≠ 0 := by simp [q]
  have hq_ne : q ≠ 0 := fun h0 ↦ hq_eval (by simp [h0])
  have hq_mult : q.rootMultiplicity 0 = 0 :=
    Polynomial.rootMultiplicity_eq_zero hq_eval
  rw [hfac, Polynomial.rootMultiplicity_mul_X_sub_C_pow hq_ne, hq_mult, zero_add]

end CycleThreeExample

/-! ### 4. Edge Laplacian Spectra of All Six Non-Isomorphic Six-Vertex Trees -/

section SixVertexTrees

private lemma reachable_iterate_parent {G : SimpleGraph (Fin 6)} (p : Fin 6 → Fin 6)
    (hp0 : p 0 = 0) (hp : ∀ v : Fin 6, v = 0 ∨ G.Adj (p v) v) :
    ∀ (k : ℕ) (v : Fin 6), G.Reachable (p^[k] v) v
  | 0, v => Reachable.refl v
  | k + 1, v => by
    rw [Function.iterate_succ_apply]
    rcases hp v with rfl | hadj
    · rw [hp0]
      exact reachable_iterate_parent p hp0 hp k 0
    · exact (reachable_iterate_parent p hp0 hp k (p v)).trans hadj.reachable

private lemma isTree_of_parent_map {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    (p : Fin 6 → Fin 6)
    (hp : p 0 = 0 ∧ (∀ v : Fin 6, v = 0 ∨ G.Adj (p v) v) ∧ (∀ v : Fin 6, p^[5] v = 0))
    (hcard : G.edgeFinset.card = 5) :
    G.IsTree := by
  have hreach : ∀ v : Fin 6, G.Reachable 0 v := fun v ↦ by
    have h := reachable_iterate_parent p hp.1 hp.2.1 5 v
    rwa [hp.2.2 v] at h
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, ← G.edgeFinset_card, hcard, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma charpoly_sixVertex_of_degrees {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    (R : Type*) [CommRing R] (hT : G.IsTree) {d₀ d₁ d₂ d₃ d₄ d₅ : ℕ}
    (h0 : G.degree 0 = d₀) (h1 : G.degree 1 = d₁) (h2 : G.degree 2 = d₂)
    (h3 : G.degree 3 = d₃) (h4 : G.degree 4 = d₄) (h5 : G.degree 5 = d₅) :
    (edgeLaplacianMatrix G R).charpoly =
      (X - C ((d₀ : R) - 1)) ^ d₀ * (X - C ((d₁ : R) - 1)) ^ d₁ *
        (X - C ((d₂ : R) - 1)) ^ d₂ * (X - C ((d₃ : R) - 1)) ^ d₃ *
        (X - C ((d₄ : R) - 1)) ^ d₄ * (X - C ((d₅ : R) - 1)) ^ d₅ := by
  rw [charpoly_edgeLaplacianMatrix_of_isTree R hT, Fin.prod_univ_six, h0, h1, h2, h3, h4, h5]

/-- The six-vertex path tree `P_6` with edges `{0-1, 1-2, 2-3, 3-4, 4-5}`. -/
def sixVertexPathTree : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet
    (({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5)} : Finset (Sym2 (Fin 6))) :
      Set (Sym2 (Fin 6)))

instance instDecidableRelSixVertexPathTree : DecidableRel sixVertexPathTree.Adj :=
  fun u v ↦ decidable_of_iff
    (s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5)} : Finset (Sym2 (Fin 6))) ∧ u ≠ v)
    Iff.rfl

/-- `sixVertexPathTree` agrees with `SimpleGraph.pathGraph 6`. -/
theorem sixVertexPathTree_eq_pathGraph : sixVertexPathTree = pathGraph 6 := by
  ext u v
  fin_cases u <;> fin_cases v <;> decide

theorem isTree_sixVertexPathTree : sixVertexPathTree.IsTree := by
  rw [sixVertexPathTree_eq_pathGraph]
  exact isTree_pathGraph_add_one 5

/-- Edge Laplacian characteristic polynomial of `sixVertexPathTree`: `X ^ 2 * (X - 1) ^ 8`. -/
theorem charpoly_edgeLaplacianMatrix_sixVertexPathTree (R : Type*) [CommRing R] :
    (edgeLaplacianMatrix sixVertexPathTree R).charpoly = X ^ 2 * (X - 1) ^ 8 := by
  rw [charpoly_sixVertex_of_degrees R isTree_sixVertexPathTree
    (by decide : _ = 1) (by decide : _ = 2) (by decide : _ = 2)
    (by decide : _ = 2) (by decide : _ = 2) (by decide : _ = 1)]
  simp only [Nat.cast_one, Nat.cast_ofNat, map_sub, map_one, map_ofNat]
  ring

/-- The six-vertex broom tree with edges `{5-0, 0-1, 1-2, 2-3, 2-4}` and vertex degrees
`(2, 2, 3, 1, 1, 1)`. -/
def sixVertexBroomTree : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet
    (({s(5, 0), s(0, 1), s(1, 2), s(2, 3), s(2, 4)} : Finset (Sym2 (Fin 6))) :
      Set (Sym2 (Fin 6)))

instance instDecidableRelSixVertexBroomTree : DecidableRel sixVertexBroomTree.Adj :=
  fun u v ↦ decidable_of_iff
    (s(u, v) ∈ ({s(5, 0), s(0, 1), s(1, 2), s(2, 3), s(2, 4)} : Finset (Sym2 (Fin 6))) ∧ u ≠ v)
    Iff.rfl

theorem isTree_sixVertexBroomTree : sixVertexBroomTree.IsTree :=
  isTree_of_parent_map ![0, 0, 1, 2, 2, 0] (by decide) (by decide)

/-- Edge Laplacian characteristic polynomial of `sixVertexBroomTree`:
`X ^ 3 * (X - 1) ^ 4 * (X - 2) ^ 3`. -/
theorem charpoly_edgeLaplacianMatrix_sixVertexBroomTree (R : Type*) [CommRing R] :
    (edgeLaplacianMatrix sixVertexBroomTree R).charpoly =
      X ^ 3 * (X - 1) ^ 4 * (X - 2) ^ 3 := by
  rw [charpoly_sixVertex_of_degrees R isTree_sixVertexBroomTree
    (by decide : _ = 2) (by decide : _ = 2) (by decide : _ = 3)
    (by decide : _ = 1) (by decide : _ = 1) (by decide : _ = 1)]
  simp only [Nat.cast_one, Nat.cast_ofNat, map_sub, map_one, map_ofNat]
  ring

/-- The six-vertex subdivided-star tree with edges `{0-1, 1-2, 1-3, 2-4, 3-5}` and vertex degrees
`(1, 3, 2, 2, 1, 1)`. -/
def sixVertexSubdividedStarTree : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet
    (({s(0, 1), s(1, 2), s(1, 3), s(2, 4), s(3, 5)} : Finset (Sym2 (Fin 6))) :
      Set (Sym2 (Fin 6)))

instance instDecidableRelSixVertexSubdividedStarTree :
    DecidableRel sixVertexSubdividedStarTree.Adj :=
  fun u v ↦ decidable_of_iff
    (s(u, v) ∈ ({s(0, 1), s(1, 2), s(1, 3), s(2, 4), s(3, 5)} : Finset (Sym2 (Fin 6))) ∧ u ≠ v)
    Iff.rfl

theorem isTree_sixVertexSubdividedStarTree : sixVertexSubdividedStarTree.IsTree :=
  isTree_of_parent_map ![0, 0, 1, 1, 2, 3] (by decide) (by decide)

/-- Edge Laplacian characteristic polynomial of `sixVertexSubdividedStarTree`:
`X ^ 3 * (X - 1) ^ 4 * (X - 2) ^ 3`. -/
theorem charpoly_edgeLaplacianMatrix_sixVertexSubdividedStarTree (R : Type*) [CommRing R] :
    (edgeLaplacianMatrix sixVertexSubdividedStarTree R).charpoly =
      X ^ 3 * (X - 1) ^ 4 * (X - 2) ^ 3 := by
  rw [charpoly_sixVertex_of_degrees R isTree_sixVertexSubdividedStarTree
    (by decide : _ = 1) (by decide : _ = 3) (by decide : _ = 2)
    (by decide : _ = 2) (by decide : _ = 1) (by decide : _ = 1)]
  simp only [Nat.cast_one, Nat.cast_ofNat, map_sub, map_one, map_ofNat]
  ring

/-- `sixVertexBroomTree` and `sixVertexSubdividedStarTree` are non-isomorphic six-vertex trees
whose edge Laplacian matrices share the same characteristic polynomial over every commutative
ring. -/
theorem not_nonempty_iso_sixVertexBroomTree_sixVertexSubdividedStarTree :
    ¬ Nonempty (sixVertexBroomTree ≃g sixVertexSubdividedStarTree) := by
  rintro ⟨e⟩
  have hdeg2 : sixVertexSubdividedStarTree.degree (e 2) = 3 := by
    rw [e.degree_eq 2]; decide
  have he2 : e 2 = 1 := by
    revert hdeg2
    generalize e 2 = w
    intro hw
    fin_cases w <;> first | rfl | exact absurd hw (by decide)
  have hadj3 : sixVertexSubdividedStarTree.Adj 1 (e 3) := by
    rw [← he2]; exact e.map_rel_iff.mpr (by decide)
  have hadj4 : sixVertexSubdividedStarTree.Adj 1 (e 4) := by
    rw [← he2]; exact e.map_rel_iff.mpr (by decide)
  have hdeg3 : sixVertexSubdividedStarTree.degree (e 3) = 1 := by
    rw [e.degree_eq 3]; decide
  have hdeg4 : sixVertexSubdividedStarTree.degree (e 4) = 1 := by
    rw [e.degree_eq 4]; decide
  have hleaf : ∀ w : Fin 6,
      sixVertexSubdividedStarTree.Adj 1 w →
      sixVertexSubdividedStarTree.degree w = 1 → w = 0 := by decide
  have he3 : e 3 = 0 := hleaf (e 3) hadj3 hdeg3
  have he4 : e 4 = 0 := hleaf (e 4) hadj4 hdeg4
  exact absurd (e.injective (he3.trans he4.symm)) (by decide)

/-- The six-vertex fork tree with edges `{0-1, 1-2, 2-3, 2-4, 2-5}` and vertex degrees
`(1, 2, 4, 1, 1, 1)`. -/
def sixVertexForkTree : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet
    (({s(0, 1), s(1, 2), s(2, 3), s(2, 4), s(2, 5)} : Finset (Sym2 (Fin 6))) :
      Set (Sym2 (Fin 6)))

instance instDecidableRelSixVertexForkTree : DecidableRel sixVertexForkTree.Adj :=
  fun u v ↦ decidable_of_iff
    (s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(2, 4), s(2, 5)} : Finset (Sym2 (Fin 6))) ∧ u ≠ v)
    Iff.rfl

theorem isTree_sixVertexForkTree : sixVertexForkTree.IsTree :=
  isTree_of_parent_map ![0, 0, 1, 2, 2, 2] (by decide) (by decide)

/-- Edge Laplacian characteristic polynomial of `sixVertexForkTree`:
`X ^ 4 * (X - 1) ^ 2 * (X - 3) ^ 4`. -/
theorem charpoly_edgeLaplacianMatrix_sixVertexForkTree (R : Type*) [CommRing R] :
    (edgeLaplacianMatrix sixVertexForkTree R).charpoly =
      X ^ 4 * (X - 1) ^ 2 * (X - 3) ^ 4 := by
  rw [charpoly_sixVertex_of_degrees R isTree_sixVertexForkTree
    (by decide : _ = 1) (by decide : _ = 2) (by decide : _ = 4)
    (by decide : _ = 1) (by decide : _ = 1) (by decide : _ = 1)]
  simp only [Nat.cast_one, Nat.cast_ofNat, map_sub, map_one, map_ofNat]
  ring

/-- The six-vertex double star `S_{2,2}` with edges `{0-4, 0-5, 0-1, 1-2, 1-3}` and vertex degrees
`(3, 3, 1, 1, 1, 1)`. -/
def sixVertexDoubleStarTree : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet
    (({s(0, 4), s(0, 5), s(0, 1), s(1, 2), s(1, 3)} : Finset (Sym2 (Fin 6))) :
      Set (Sym2 (Fin 6)))

instance instDecidableRelSixVertexDoubleStarTree : DecidableRel sixVertexDoubleStarTree.Adj :=
  fun u v ↦ decidable_of_iff
    (s(u, v) ∈ ({s(0, 4), s(0, 5), s(0, 1), s(1, 2), s(1, 3)} : Finset (Sym2 (Fin 6))) ∧ u ≠ v)
    Iff.rfl

theorem isTree_sixVertexDoubleStarTree : sixVertexDoubleStarTree.IsTree :=
  isTree_of_parent_map ![0, 0, 1, 1, 0, 0] (by decide) (by decide)

/-- Edge Laplacian characteristic polynomial of `sixVertexDoubleStarTree`:
`X ^ 4 * (X - 2) ^ 6`. -/
theorem charpoly_edgeLaplacianMatrix_sixVertexDoubleStarTree (R : Type*) [CommRing R] :
    (edgeLaplacianMatrix sixVertexDoubleStarTree R).charpoly =
      X ^ 4 * (X - 2) ^ 6 := by
  rw [charpoly_sixVertex_of_degrees R isTree_sixVertexDoubleStarTree
    (by decide : _ = 3) (by decide : _ = 3) (by decide : _ = 1)
    (by decide : _ = 1) (by decide : _ = 1) (by decide : _ = 1)]
  simp only [Nat.cast_one, Nat.cast_ofNat, map_sub, map_one, map_ofNat]
  ring

/-- The six-vertex star tree `K_{1,5}` with center `2`, edges `{0-2, 1-2, 2-3, 2-4, 2-5}`, and
vertex degrees `(1, 1, 5, 1, 1, 1)`. -/
def sixVertexStarTree : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet
    (({s(0, 2), s(1, 2), s(2, 3), s(2, 4), s(2, 5)} : Finset (Sym2 (Fin 6))) :
      Set (Sym2 (Fin 6)))

instance instDecidableRelSixVertexStarTree : DecidableRel sixVertexStarTree.Adj :=
  fun u v ↦ decidable_of_iff
    (s(u, v) ∈ ({s(0, 2), s(1, 2), s(2, 3), s(2, 4), s(2, 5)} : Finset (Sym2 (Fin 6))) ∧ u ≠ v)
    Iff.rfl

theorem isTree_sixVertexStarTree : sixVertexStarTree.IsTree :=
  isTree_of_parent_map ![0, 2, 0, 2, 2, 2] (by decide) (by decide)

/-- Edge Laplacian characteristic polynomial of `sixVertexStarTree`:
`X ^ 5 * (X - 4) ^ 5`. -/
theorem charpoly_edgeLaplacianMatrix_sixVertexStarTree (R : Type*) [CommRing R] :
    (edgeLaplacianMatrix sixVertexStarTree R).charpoly =
      X ^ 5 * (X - 4) ^ 5 := by
  rw [charpoly_sixVertex_of_degrees R isTree_sixVertexStarTree
    (by decide : _ = 1) (by decide : _ = 1) (by decide : _ = 5)
    (by decide : _ = 1) (by decide : _ = 1) (by decide : _ = 1)]
  simp only [Nat.cast_one, Nat.cast_ofNat, map_sub, map_one, map_ofNat]
  ring

end SixVertexTrees

end Papers.arxiv_2309_15841
