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

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2309_15841.Defs

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Bipartiteness Characterization and Simplicity of the Zero Eigenvalue

Establishes the spectral characterization of bipartite graphs via similarity between the signless
edge Laplacian `D + M` and the edge Laplacian `N = D - M`, together with simplicity of the zero
eigenvalue of `N` when the edge adjacency matrix `M` is irreducible, under standard Lean axioms.

## Main declarations

- `bipartiteOrientation`: canonical orientation directing edges from color class `0` to color
  class `1` of a `2`-coloring `c : G.Coloring (Fin 2)`.
- `edgeAdjacencyBlocks_of_coloring`: antidiagonal `2 × 2` block decomposition
  `fromBlocks 0 B C 0` of `M` for a bipartite graph.
- `bipartiteSignMatrix`, `bipartiteSignMatrix_conj_edgeDeg_add_adj_of_coloring`: diagonal sign
  involution `P` with block form `fromBlocks 1 0 0 (-1)` satisfying `Pᵀ * (D + M) * P = D - M`.
- `isConj_edgeDeg_add_sub_of_isBipartite`: for every finite bipartite graph `G` over any ring `R`,
  `D + M` and `D - M` are conjugate (`IsConj`).
- `isBipartite_of_isConj_edgeDeg_add_sub`, `isBipartite_iff_isConj_edgeDeg_add_sub`: when `M` is
  irreducible over `ℝ`, `G` is bipartite if and only if `D + M` and `D - M` are similar.
- `rootMultiplicity_zero_charpoly_edgeLaplacianMatrix_eq_one`: when `G.Dart` is nonempty and `M`
  is irreducible over `ℝ`, `0` is a simple root of the characteristic polynomial of `N`.
- `isIrreducible_edgeAdjacencyMatrix_completeBipartiteGraph`,
  `isIrreducible_edgeAdjacencyMatrix_K23`: concrete intended-domain witnesses verifying
  irreducibility of `M(K_{p,q})` for `2 ≤ p` and `3 ≤ q` (in particular `K_{2,3}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.15841v1`), Section 1
(line 76, simplicity of eigenvalue `0` of `N` when `M` is irreducible) and Section 2
(lines 207–229, Equation (2) `eqn:bip` and Theorem 1 `thm:similar`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2309_15841

open SimpleGraph Matrix TauCeti.DoubledQuiver

/-! ### 1. Bipartite Orientation, Block Antidiagonal Form, and Forward Similarity -/

section ForwardBipartite

/-- Canonical orientation associated with a `2`-coloring `c : G.Coloring (Fin 2)`, directing each
edge from its endpoint of color `0` to its endpoint of color `1`. -/
def bipartiteOrientation {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 2)) :
    Orientation G where
  carrier := {d : G.Dart | c d.fst = 0}
  symm_mem_iff_notMem d := by
    change c d.snd = 0 ↔ c d.fst ≠ 0
    have hne : (c d.fst : ℕ) ≠ (c d.snd : ℕ) := Fin.val_ne_of_ne (c.valid d.adj)
    have h1 : (c d.fst : ℕ) < 2 := (c d.fst).isLt
    have h2 : (c d.snd : ℕ) < 2 := (c d.snd).isLt
    simp only [Fin.ext_iff, Fin.val_zero]
    omega

/-- A dart belongs to `bipartiteOrientation c` if and only if its source has color `0`. -/
@[simp]
theorem mem_bipartiteOrientation_iff {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    (d : G.Dart) :
    d ∈ bipartiteOrientation c ↔ c d.fst = 0 := Iff.rfl

/-- Every dart in `bipartiteOrientation c` has target color `1`. -/
theorem coloring_snd_of_mem_bipartiteOrientation {V : Type*} {G : SimpleGraph V}
    {c : G.Coloring (Fin 2)} {d : G.Dart} (hd : d ∈ bipartiteOrientation c) : c d.snd = 1 := by
  have h0 : c d.fst = 0 := hd
  have hne : (c d.fst : ℕ) ≠ (c d.snd : ℕ) := Fin.val_ne_of_ne (c.valid d.adj)
  have h2 : (c d.snd : ℕ) < 2 := (c d.snd).isLt
  rw [Fin.ext_iff, Fin.val_one]
  rw [h0, Fin.val_zero] at hne
  omega

/-- Every dart outside `bipartiteOrientation c` has source color `1` and target color `0`. -/
theorem coloring_of_notMem_bipartiteOrientation {V : Type*} {G : SimpleGraph V}
    {c : G.Coloring (Fin 2)} {d : G.Dart} (hd : d ∉ bipartiteOrientation c) :
    c d.fst = 1 ∧ c d.snd = 0 := by
  have h0 : c d.fst ≠ 0 := hd
  have hne : (c d.fst : ℕ) ≠ (c d.snd : ℕ) := Fin.val_ne_of_ne (c.valid d.adj)
  have h1 : (c d.fst : ℕ) < 2 := (c d.fst).isLt
  have h2 : (c d.snd : ℕ) < 2 := (c d.snd).isLt
  have h0' : (c d.fst : ℕ) ≠ 0 := by
    intro hv
    exact h0 (Fin.ext hv)
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
  omega

variable {V : Type*} (G : SimpleGraph V) (R : Type*)

/-- The top-left diagonal block of `edgeAdjacencyBlocks` with respect to `bipartiteOrientation c`
vanishes. -/
theorem edgeAdjacencyBlock₁₁_eq_zero_of_coloring [DecidableEq V] [Zero R] [One R]
    (c : G.Coloring (Fin 2)) :
    (edgeAdjacencyBlocks G (bipartiteOrientation c) R).toBlocks₁₁ = 0 := by
  ext d₁ d₂
  change edgeAdjacencyMatrix G R d₁.1 d₂.1 = 0
  rw [edgeAdjacencyMatrix_apply]
  refine ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ ?_
  have hc1 : c d₁.1.snd = 1 := coloring_snd_of_mem_bipartiteOrientation d₁.2
  have hc2 : c d₂.1.fst = 0 := d₂.2
  rw [h1, hc2] at hc1
  exact absurd hc1 (by decide)

/-- The bottom-right diagonal block of `edgeAdjacencyBlocks` with respect to
`bipartiteOrientation c` vanishes. -/
theorem edgeAdjacencyBlock₂₂_eq_zero_of_coloring [DecidableEq V] [Zero R] [One R]
    (c : G.Coloring (Fin 2)) :
    (edgeAdjacencyBlocks G (bipartiteOrientation c) R).toBlocks₂₂ = 0 := by
  ext d₁ d₂
  change edgeAdjacencyMatrix G R d₁.1.symm d₂.1.symm = 0
  rw [edgeAdjacencyMatrix_apply]
  refine ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ ?_
  have hc1 : c d₁.1.symm.snd = 0 := d₁.2
  have hc2 : c d₂.1.symm.fst = 1 := coloring_snd_of_mem_bipartiteOrientation d₂.2
  rw [h1, hc2] at hc1
  exact absurd hc1 (by decide)

/-- With respect to `bipartiteOrientation c`, the edge adjacency matrix `M` has block
antidiagonal form `fromBlocks 0 B C 0`. -/
theorem edgeAdjacencyBlocks_of_coloring [DecidableEq V] [Zero R] [One R]
    (c : G.Coloring (Fin 2)) :
    let o := bipartiteOrientation c
    edgeAdjacencyBlocks G o R =
      Matrix.fromBlocks 0 (edgeAdjacencyBlocks G o R).toBlocks₁₂
        (edgeAdjacencyBlocks G o R).toBlocks₂₁ 0 := by
  dsimp only
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks (edgeAdjacencyBlocks G (bipartiteOrientation c) R)]
  rw [edgeAdjacencyBlock₁₁_eq_zero_of_coloring, edgeAdjacencyBlock₂₂_eq_zero_of_coloring]

end ForwardBipartite

section SignMatrix

variable {V : Type*} (G : SimpleGraph V) (o : Orientation G) (R : Type*)

/-- Diagonal sign matrix `P` on `G.Dart` associated with an orientation `o`, assigning `+1` to
darts in `o` and `-1` to reversed darts outside `o`. -/
noncomputable def bipartiteSignMatrix [DecidableEq V] [Ring R] : Matrix G.Dart G.Dart R := by
  classical
  exact Matrix.diagonal fun d ↦ if d ∈ o then 1 else -1

/-- Diagonal entry of `bipartiteSignMatrix` at a dart in `o` equals `1`. -/
@[simp]
theorem bipartiteSignMatrix_apply_of_mem [DecidableEq V] [Ring R] {d : G.Dart} (hd : d ∈ o) :
    bipartiteSignMatrix G o R d d = 1 := by
  simp [bipartiteSignMatrix, hd]

/-- Diagonal entry of `bipartiteSignMatrix` at a dart outside `o` equals `-1`. -/
@[simp]
theorem bipartiteSignMatrix_apply_of_notMem [DecidableEq V] [Ring R] {d : G.Dart} (hd : d ∉ o) :
    bipartiteSignMatrix G o R d d = -1 := by
  simp [bipartiteSignMatrix, hd]

/-- Off-diagonal entries of `bipartiteSignMatrix` vanish. -/
theorem bipartiteSignMatrix_apply_of_ne [DecidableEq V] [Ring R] {d₁ d₂ : G.Dart} (h : d₁ ≠ d₂) :
    bipartiteSignMatrix G o R d₁ d₂ = 0 := by
  simp [bipartiteSignMatrix, h]

/-- The diagonal sign matrix `P` is symmetric. -/
@[simp]
theorem bipartiteSignMatrix_transpose [DecidableEq V] [Ring R] :
    (bipartiteSignMatrix G o R)ᵀ = bipartiteSignMatrix G o R := by
  rw [bipartiteSignMatrix, Matrix.diagonal_transpose]

/-- The diagonal sign matrix `P` is an involution (`P * P = 1`). -/
@[simp]
theorem bipartiteSignMatrix_mul_self [Fintype V] [DecidableRel G.Adj] [DecidableEq V] [Ring R] :
    bipartiteSignMatrix G o R * bipartiteSignMatrix G o R = 1 := by
  classical
  simp only [bipartiteSignMatrix, Matrix.diagonal_mul_diagonal]
  have hsq : (fun d : G.Dart ↦ (if d ∈ o then (1 : R) else -1) *
      (if d ∈ o then (1 : R) else -1)) = fun _ ↦ 1 := by
    ext d; by_cases hd : d ∈ o <;> simp [hd]
  rw [hsq, Matrix.diagonal_one]

/-- Reindexed along `orientationDartEquiv G o`, `bipartiteSignMatrix` has block form
`fromBlocks 1 0 0 (-1)`. -/
theorem bipartiteSignMatrix_submatrix_orientation [DecidableEq V] [Ring R] :
    (bipartiteSignMatrix G o R).submatrix (orientationDartEquiv G o) (orientationDartEquiv G o) =
      Matrix.fromBlocks 1 0 0 (-1) := by
  ext (d₁ | d₁) (d₂ | d₂)
  · by_cases h : d₁ = d₂
    · subst h; simp [d₁.2]
    · simp [h, bipartiteSignMatrix_apply_of_ne G o R (fun hv ↦ h (Subtype.ext hv))]
  · simp only [Matrix.submatrix_apply, orientationDartEquiv_inl, orientationDartEquiv_inr,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    exact bipartiteSignMatrix_apply_of_ne G o R
      fun h ↦ ((o.symm_mem_iff_notMem d₂.1).mp (h ▸ d₁.2)) d₂.2
  · simp only [Matrix.submatrix_apply, orientationDartEquiv_inl, orientationDartEquiv_inr,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact bipartiteSignMatrix_apply_of_ne G o R
      fun h ↦ ((o.symm_mem_iff_notMem d₁.1).mp (h ▸ d₂.2)) d₁.2
  · by_cases h : d₁ = d₂
    · subst h
      simp [(o.symm_notMem_iff_mem d₁.1).mpr d₁.2]
    · simp [h, bipartiteSignMatrix_apply_of_ne G o R
        (fun hv ↦ h (Subtype.ext (Dart.symm_involutive.injective hv)))]

/-- Conjugating the diagonal matrix `D` by `bipartiteSignMatrix` leaves `D` unchanged. -/
theorem bipartiteSignMatrix_conj_edgeDegMatrix [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    [Ring R] :
    (bipartiteSignMatrix G o R)ᵀ * edgeDegMatrix G R * bipartiteSignMatrix G o R =
      edgeDegMatrix G R := by
  classical
  rw [bipartiteSignMatrix_transpose]
  simp only [bipartiteSignMatrix, edgeDegMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext d; by_cases hd : d ∈ o <;> simp [hd]

end SignMatrix

section ForwardSimilarity

variable {V : Type*} (G : SimpleGraph V) (R : Type*)

/-- Conjugating `M` by `bipartiteSignMatrix G (bipartiteOrientation c) R` negates `M`. -/
theorem bipartiteSignMatrix_conj_edgeAdjacencyMatrix_of_coloring [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] [Ring R] (c : G.Coloring (Fin 2)) :
    let P := bipartiteSignMatrix G (bipartiteOrientation c) R
    Pᵀ * edgeAdjacencyMatrix G R * P = -edgeAdjacencyMatrix G R := by
  classical
  dsimp only
  rw [bipartiteSignMatrix_transpose]
  ext d₁ d₂
  simp only [bipartiteSignMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal,
    edgeAdjacencyMatrix_apply, Matrix.neg_apply, mem_bipartiteOrientation_iff]
  by_cases hadj : d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
    by_cases hc₁ : c d₁.fst = 0
    · have hc₁' : c d₁.snd = 1 := coloring_snd_of_mem_bipartiteOrientation hc₁
      have hc₂ : c d₂.fst ≠ 0 := by rw [← hadj.1, hc₁']; decide
      simp [hc₁, hc₂]
    · have hc₁' : c d₁.snd = 0 := (coloring_of_notMem_bipartiteOrientation hc₁).2
      have hc₂ : c d₂.fst = 0 := by rw [← hadj.1, hc₁']
      simp [hc₁, hc₂]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj]
    simp

/-- For a `2`-coloring `c`, the diagonal sign matrix `P` satisfies `Pᵀ * (D + M) * P = D - M`. -/
theorem bipartiteSignMatrix_conj_edgeDeg_add_adj_of_coloring [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] [Ring R] (c : G.Coloring (Fin 2)) :
    let P := bipartiteSignMatrix G (bipartiteOrientation c) R
    Pᵀ * (edgeDegMatrix G R + edgeAdjacencyMatrix G R) * P = edgeLaplacianMatrix G R := by
  dsimp only
  rw [Matrix.mul_add, Matrix.add_mul, bipartiteSignMatrix_conj_edgeDegMatrix,
    bipartiteSignMatrix_conj_edgeAdjacencyMatrix_of_coloring, edgeLaplacianMatrix_def,
    sub_eq_add_neg]

/-- For every finite bipartite graph `G` over any ring `R`, `D + M` and `D - M` are conjugate. -/
theorem isConj_edgeDeg_add_sub_of_isBipartite [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    [Ring R] (hbip : G.IsBipartite) :
    IsConj (edgeDegMatrix G R + edgeAdjacencyMatrix G R) (edgeLaplacianMatrix G R) := by
  obtain ⟨c⟩ := hbip
  let P := bipartiteSignMatrix G (bipartiteOrientation c) R
  have hPP : P * P = 1 := bipartiteSignMatrix_mul_self G (bipartiteOrientation c) R
  let u : (Matrix G.Dart G.Dart R)ˣ := ⟨P, P, hPP, hPP⟩
  refine ⟨u, ?_⟩
  change P * (edgeDegMatrix G R + edgeAdjacencyMatrix G R) = edgeLaplacianMatrix G R * P
  have hconj := bipartiteSignMatrix_conj_edgeDeg_add_adj_of_coloring G R c
  dsimp only at hconj
  rw [bipartiteSignMatrix_transpose] at hconj
  calc
    P * (edgeDegMatrix G R + edgeAdjacencyMatrix G R)
        = P * (edgeDegMatrix G R + edgeAdjacencyMatrix G R) * (P * P) := by rw [hPP, mul_one]
    _ = (P * (edgeDegMatrix G R + edgeAdjacencyMatrix G R) * P) * P := by rw [← Matrix.mul_assoc]
    _ = edgeLaplacianMatrix G R * P := by rw [hconj]

/-- For every finite bipartite graph `G` over a commutative ring `R`, `D + M` and `N = D - M` have
the same characteristic polynomial. -/
theorem charpoly_edgeDeg_add_eq_edgeLaplacian_of_isBipartite [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] [CommRing R] (hbip : G.IsBipartite) :
    (edgeDegMatrix G R + edgeAdjacencyMatrix G R).charpoly =
      (edgeLaplacianMatrix G R).charpoly := by
  obtain ⟨u, hu⟩ := isConj_edgeDeg_add_sub_of_isBipartite G R hbip
  have hN :
      edgeLaplacianMatrix G R =
        (u : Matrix G.Dart G.Dart R) *
          ((edgeDegMatrix G R + edgeAdjacencyMatrix G R) *
            (↑(u⁻¹) : Matrix G.Dart G.Dart R)) := by
    rw [← Matrix.mul_assoc, hu.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [hN, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

end ForwardSimilarity

/-! ### 2. Extremal Null-Vector Propagation and Converse of Similarity Characterization -/

section ConverseBipartite

private theorem succ_mod_eq {L : ℕ} (hpos : 0 < L) (i : ℕ) :
    (i + 1) % L = if i % L + 1 < L then i % L + 1 else 0 := by
  have hr : i % L < L := Nat.mod_lt i hpos
  have hdiv : L * (i / L) + i % L = i := Nat.div_add_mod i L
  split_ifs with hlt
  · calc
      (i + 1) % L = (i % L + 1 + L * (i / L)) % L := by congr 1; omega
      _ = (i % L + 1) % L := Nat.add_mul_mod_self_left _ _ _
      _ = i % L + 1 := Nat.mod_eq_of_lt hlt
  · have heq : i % L + 1 = L := by omega
    calc
      (i + 1) % L = (L * (i / L + 1)) % L := by
        congr 1
        calc
          i + 1 = L * (i / L) + (i % L + 1) := by omega
          _ = L * (i / L) + L := by rw [heq]
          _ = L * (i / L + 1) := by ring
      _ = 0 := Nat.mul_mod_right _ _

/-- Every non-bipartite graph admits a periodic sequence of adjacent vertices of odd period. -/
private theorem exists_periodic_adj_of_not_isBipartite {V : Type*} {G : SimpleGraph V}
    (hnbip : ¬ G.IsBipartite) :
    ∃ L : ℕ, Odd L ∧ ∃ f : ℕ → V, (∀ i, f (i + L) = f i) ∧ (∀ i, G.Adj (f i) (f (i + 1))) := by
  have hnot : ¬ ∀ u : V, ∀ w : G.Walk u u, Even w.length :=
    fun h ↦ hnbip (SimpleGraph.isBipartite_iff_forall_walk_even_length.mpr h)
  push Not at hnot
  obtain ⟨u, w, hodd⟩ := hnot
  have hpos : 0 < w.length := hodd.pos
  refine ⟨w.length, hodd, fun i ↦ w.getVert (i % w.length), fun i ↦ by simp [Nat.add_mod_right],
    fun i ↦ ?_⟩
  dsimp only
  set L := w.length
  have hr : i % L < L := Nat.mod_lt i hpos
  have hadj : G.Adj (w.getVert (i % L)) (w.getVert (i % L + 1)) := w.adj_getVert_succ hr
  rw [succ_mod_eq hpos i]
  split_ifs with hlt
  · exact hadj
  · have heq : i % L + 1 = L := by omega
    rw [heq, w.getVert_length] at hadj
    rwa [w.getVert_zero]

/-- Every non-bipartite graph admits a non-backtracking periodic sequence of adjacent vertices of
odd period (`f i ≠ f (i + 2)` for all `i`). -/
private theorem exists_nonbacktracking_periodic_adj_of_not_isBipartite {V : Type*}
    {G : SimpleGraph V} (hnbip : ¬ G.IsBipartite) :
    ∃ L : ℕ, Odd L ∧ ∃ f : ℕ → V,
      (∀ i, f (i + L) = f i) ∧ (∀ i, G.Adj (f i) (f (i + 1))) ∧ (∀ i, f i ≠ f (i + 2)) := by
  classical
  let P : ℕ → Prop := fun L ↦
    Odd L ∧ ∃ f : ℕ → V, (∀ i, f (i + L) = f i) ∧ (∀ i, G.Adj (f i) (f (i + 1)))
  have hex : ∃ L, P L := exists_periodic_adj_of_not_isBipartite hnbip
  let L := Nat.find hex
  have hspec : P L := Nat.find_spec hex
  obtain ⟨hodd, f, hper, hadj⟩ := hspec
  have hmin : ∀ m < L, ¬ P m := fun m hm ↦ Nat.find_min hex hm
  have hne1 : L ≠ 1 := fun h1 ↦ (hadj 0).ne (by simpa [h1] using (hper 0).symm)
  have hge3 : 3 ≤ L := by obtain ⟨k, hk⟩ := hodd; omega
  refine ⟨L, hodd, f, hper, hadj, fun i₀ hback ↦ ?_⟩
  let M := L - 2
  have hMpos : 0 < M := by omega
  have hModd : Odd M := by obtain ⟨k, hk⟩ := hodd; exact ⟨k - 1, by omega⟩
  refine hmin M (by omega) ⟨hModd, fun k ↦ f (i₀ + 2 + k % M),
    fun k ↦ by simp [Nat.add_mod_right], fun k ↦ ?_⟩
  dsimp only
  have hr : k % M < M := Nat.mod_lt k hMpos
  rw [succ_mod_eq hMpos k]
  split_ifs with hlt
  · rw [← Nat.add_assoc]; exact hadj (i₀ + 2 + k % M)
  · rw [Nat.add_zero]
    have hstep : G.Adj (f (i₀ + 2 + k % M)) (f (i₀ + 2 + k % M + 1)) := hadj (i₀ + 2 + k % M)
    have hidx : i₀ + 2 + k % M + 1 = i₀ + L := by omega
    rwa [hidx, hper i₀, hback] at hstep

/-- If `(D + M) x = 0` and `|x d|` is positive and maximal among all entries of `x`, then every
dart `d'` fed by `d` (`0 < M d d'`) satisfies `x d' = - x d`. -/
theorem neg_eq_of_edgeDeg_add_mulVec_eq_zero_of_max_abs {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : G.Dart → ℝ}
    (hx0 : (edgeDegMatrix G ℝ + edgeAdjacencyMatrix G ℝ) *ᵥ x = 0)
    {d d' : G.Dart} (hd_pos : 0 < |x d|) (hmax : ∀ e : G.Dart, |x e| ≤ |x d|)
    (hadj : 0 < edgeAdjacencyMatrix G ℝ d d') :
    x d' = -x d := by
  have hrow : ((edgeDegMatrix G ℝ + edgeAdjacencyMatrix G ℝ) *ᵥ x) d = 0 := congrFun hx0 d
  rw [Matrix.add_mulVec, Pi.add_apply, edgeDegMatrix_eq_diagonal_outWeight,
    Matrix.mulVec_diagonal, Matrix.outWeight_def] at hrow
  simp only [Matrix.mulVec, dotProduct] at hrow
  have hsum : ∑ e : G.Dart, edgeAdjacencyMatrix G ℝ d e * (x d + x e) = 0 := by
    calc
      ∑ e : G.Dart, edgeAdjacencyMatrix G ℝ d e * (x d + x e)
          = (∑ e : G.Dart, edgeAdjacencyMatrix G ℝ d e) * x d +
              ∑ e : G.Dart, edgeAdjacencyMatrix G ℝ d e * x e := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ = 0 := hrow
  have hsum_mul : ∑ e : G.Dart, edgeAdjacencyMatrix G ℝ d e * (x d * (x d + x e)) = 0 := by
    have hmul : x d * (∑ e : G.Dart, edgeAdjacencyMatrix G ℝ d e * (x d + x e)) = 0 := by
      rw [hsum, mul_zero]
    rw [Finset.mul_sum] at hmul
    refine Eq.trans ?_ hmul
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  have hterm_nonneg : ∀ e ∈ (Finset.univ : Finset G.Dart),
      0 ≤ edgeAdjacencyMatrix G ℝ d e * (x d * (x d + x e)) := by
    intro e _
    refine mul_nonneg (edgeAdjacencyMatrix_nonneg G ℝ d e) ?_
    have habs : -(x d * x e) ≤ |x d * x e| := neg_le_abs _
    have hbound : |x d * x e| ≤ x d * x d := by
      rw [abs_mul]
      calc
        |x d| * |x e| ≤ |x d| * |x d| := mul_le_mul_of_nonneg_left (hmax e) (abs_nonneg _)
        _ = x d * x d := abs_mul_abs_self (x d)
    linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_mul d' (Finset.mem_univ d')
  have hxd_ne : x d ≠ 0 := abs_pos.mp hd_pos
  rcases mul_eq_zero.mp hall with hM0 | hprod0
  · linarith
  · rcases mul_eq_zero.mp hprod0 with hxd0 | hsum0
    · exact absurd hxd0 hxd_ne
    · linarith

/-- When `M` is irreducible over `ℝ`, any nonzero null-vector `x` of `D + M` has constant positive
modulus across all darts and flips sign along every positive entry of `M`. -/
theorem abs_eq_and_neg_of_isIrreducible_of_edgeDeg_add_mulVec_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hM : (edgeAdjacencyMatrix G ℝ).IsIrreducible) {x : G.Dart → ℝ} (hx_ne : x ≠ 0)
    (hx0 : (edgeDegMatrix G ℝ + edgeAdjacencyMatrix G ℝ) *ᵥ x = 0) :
    (∃ m : ℝ, 0 < m ∧ ∀ d : G.Dart, |x d| = m) ∧
      (∀ d₁ d₂ : G.Dart, 0 < edgeAdjacencyMatrix G ℝ d₁ d₂ → x d₂ = -x d₁) := by
  obtain ⟨d₀, hd₀_ne⟩ : ∃ d₀ : G.Dart, x d₀ ≠ 0 := Function.ne_iff.mp hx_ne
  have huniv_ne : (Finset.univ : Finset G.Dart).Nonempty := ⟨d₀, Finset.mem_univ d₀⟩
  obtain ⟨d_max, _, hd_max⟩ := Finset.exists_max_image Finset.univ (fun d ↦ |x d|) huniv_ne
  have hm_pos : 0 < |x d_max| :=
    lt_of_lt_of_le (abs_pos.mpr hd₀_ne) (hd_max d₀ (Finset.mem_univ d₀))
  have hmax_all : ∀ e : G.Dart, |x e| ≤ |x d_max| := fun e ↦ hd_max e (Finset.mem_univ e)
  let : Quiver G.Dart := (edgeAdjacencyMatrix G ℝ).toQuiver
  have hpath : ∀ {d : G.Dart} (p : Quiver.Path d_max d), |x d| = |x d_max| := by
    intro d p
    induction p with
    | nil => rfl
    | @cons b c p' e ih =>
      have hmax_b : ∀ d' : G.Dart, |x d'| ≤ |x b| := fun d' ↦ ih ▸ hmax_all d'
      have hpos_b : 0 < |x b| := ih ▸ hm_pos
      have hstep : x c = -x b :=
        neg_eq_of_edgeDeg_add_mulVec_eq_zero_of_max_abs hx0 hpos_b hmax_b e.down
      rw [hstep, abs_neg, ih]
  have habs_all : ∀ d : G.Dart, |x d| = |x d_max| := by
    intro d
    obtain ⟨p, _⟩ := hM.connected d_max d
    exact hpath p
  refine ⟨⟨|x d_max|, hm_pos, habs_all⟩, fun d₁ d₂ hadj ↦ ?_⟩
  exact neg_eq_of_edgeDeg_add_mulVec_eq_zero_of_max_abs hx0
    (habs_all d₁ ▸ hm_pos) (fun e ↦ habs_all d₁ ▸ hmax_all e) hadj

/-- If `M` is irreducible over `ℝ` and `det (D + M) = 0`, then `G` is bipartite. -/
theorem isBipartite_of_det_edgeDeg_add_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hM : (edgeAdjacencyMatrix G ℝ).IsIrreducible)
    (hdet : (edgeDegMatrix G ℝ + edgeAdjacencyMatrix G ℝ).det = 0) :
    G.IsBipartite := by
  rcases isEmpty_or_nonempty G.Dart with hempty | _
  · exact ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) fun {u v} hadj ↦ hempty.elim ⟨(u, v), hadj⟩⟩
  · obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    obtain ⟨⟨m, hm_pos, habs⟩, hflip⟩ :=
      abs_eq_and_neg_of_isIrreducible_of_edgeDeg_add_mulVec_eq_zero hM hx_ne hx0
    by_contra hnbip
    obtain ⟨L, hodd, f, hper, hadj, hnback⟩ :=
      exists_nonbacktracking_periodic_adj_of_not_isBipartite hnbip
    let d : ℕ → G.Dart := fun i ↦ ⟨(f i, f (i + 1)), hadj i⟩
    have hstep : ∀ i : ℕ, x (d (i + 1)) = -x (d i) := fun i ↦ by
      apply hflip (d i) (d (i + 1))
      have hcond : (d i).snd = (d (i + 1)).fst ∧ (d i).fst ≠ (d (i + 1)).snd := ⟨rfl, hnback i⟩
      rw [edgeAdjacencyMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      exact zero_lt_one
    have hpow : ∀ k : ℕ, x (d k) = (-1 : ℝ) ^ k * x (d 0) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [hstep k, ih, pow_succ]; ring
    have hdL : d L = d 0 := Dart.ext _ _
      (Prod.ext (by simpa [d] using hper 0) (by simpa [d, Nat.add_comm 1 L] using hper 1))
    have hL := hpow L
    rw [hdL, hodd.neg_one_pow] at hL
    have hx0_zero : x (d 0) = 0 := by linarith
    have habs0 : |x (d 0)| = m := habs (d 0)
    rw [hx0_zero, abs_zero] at habs0
    linarith

/-- Converse direction: if `M` is irreducible over `ℝ` and `D + M` is conjugate to `N = D - M`,
then `G` is bipartite. -/
theorem isBipartite_of_isConj_edgeDeg_add_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hM : (edgeAdjacencyMatrix G ℝ).IsIrreducible)
    (hsim : IsConj (edgeDegMatrix G ℝ + edgeAdjacencyMatrix G ℝ) (edgeLaplacianMatrix G ℝ)) :
    G.IsBipartite := by
  rcases isEmpty_or_nonempty G.Dart with hempty | ⟨⟨d₀⟩⟩
  · exact ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) fun {u v} hadj ↦ hempty.elim ⟨(u, v), hadj⟩⟩
  · have hdetN : (edgeLaplacianMatrix G ℝ).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp
        ⟨fun _ ↦ (1 : ℝ), fun h ↦ one_ne_zero (congrFun h d₀), edgeLaplacianMatrix_mulVec_one G ℝ⟩
    have hdet_eq :
        (edgeDegMatrix G ℝ + edgeAdjacencyMatrix G ℝ).det = (edgeLaplacianMatrix G ℝ).det :=
      isConj_iff_eq.mp (Matrix.detMonoidHom.map_isConj hsim)
    exact isBipartite_of_det_edgeDeg_add_eq_zero G hM (hdet_eq.trans hdetN)

/-- When the edge adjacency matrix `M` is irreducible over `ℝ`, a finite simple graph `G` is
bipartite if and only if `D + M` and `N = D - M` are similar (`IsConj`). -/
theorem isBipartite_iff_isConj_edgeDeg_add_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hM : (edgeAdjacencyMatrix G ℝ).IsIrreducible) :
    G.IsBipartite ↔
      IsConj (edgeDegMatrix G ℝ + edgeAdjacencyMatrix G ℝ) (edgeLaplacianMatrix G ℝ) :=
  ⟨isConj_edgeDeg_add_sub_of_isBipartite G ℝ, isBipartite_of_isConj_edgeDeg_add_sub G hM⟩

/-- When `M` is irreducible over `ℝ`, `G` is bipartite if and only if `D + M` and `N = D - M`
share the same characteristic polynomial. -/
theorem isBipartite_iff_charpoly_edgeDeg_add_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hM : (edgeAdjacencyMatrix G ℝ).IsIrreducible) :
    G.IsBipartite ↔
      (edgeDegMatrix G ℝ + edgeAdjacencyMatrix G ℝ).charpoly =
        (edgeLaplacianMatrix G ℝ).charpoly := by
  refine ⟨charpoly_edgeDeg_add_eq_edgeLaplacian_of_isBipartite G ℝ, fun hchar ↦ ?_⟩
  rcases isEmpty_or_nonempty G.Dart with hempty | ⟨⟨d₀⟩⟩
  · exact ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) fun {u v} hadj ↦ hempty.elim ⟨(u, v), hadj⟩⟩
  · have hdetN : (edgeLaplacianMatrix G ℝ).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp
        ⟨fun _ ↦ (1 : ℝ), fun h ↦ one_ne_zero (congrFun h d₀), edgeLaplacianMatrix_mulVec_one G ℝ⟩
    have h0 := congrArg (fun p : Polynomial ℝ ↦ p.eval 0) hchar
    simp only [Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg, hdetN, mul_zero] at h0
    have hsign : (-1 : ℝ) ^ Fintype.card G.Dart ≠ 0 :=
      pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact isBipartite_of_det_edgeDeg_add_eq_zero G hM ((mul_eq_zero.mp h0).resolve_left hsign)

end ConverseBipartite

/-! ### 3. Simplicity of Eigenvalue `0` of `N` when `M` is Irreducible -/

section SimpleZeroEigenvalue

/-- Monotonicity of matrix irreducibility with respect to positive entries: if `M` is irreducible,
`A` is entrywise nonnegative, and every positive entry of `M` is also positive in `A`, then `A` is
irreducible. -/
private theorem isIrreducible_of_pos_imp {n : Type*} {M A : Matrix n n ℝ}
    (hM : M.IsIrreducible) (hA_nonneg : ∀ i j, 0 ≤ A i j)
    (hpos : ∀ i j, 0 < M i j → 0 < A i j) :
    A.IsIrreducible where
  nonneg := hA_nonneg
  connected i j := by
    have mapPath : ∀ {a b : n} (q : @Quiver.Path n M.toQuiver a b),
        ∃ q' : @Quiver.Path n A.toQuiver a b,
          @Quiver.Path.length n A.toQuiver a b q' = @Quiver.Path.length n M.toQuiver a b q := by
      intro a b q
      induction q with
      | nil => exact ⟨@Quiver.Path.nil n A.toQuiver a, rfl⟩
      | @cons u v q₀ e ih =>
        obtain ⟨q₀', hlen⟩ := ih
        exact ⟨@Quiver.Path.cons n A.toQuiver a u v q₀' ⟨hpos u v e.down⟩, congrArg (· + 1) hlen⟩
    obtain ⟨p, hp⟩ := hM.connected i j
    obtain ⟨p', hp'⟩ := mapPath p
    exact ⟨p', hp'.symm ▸ hp⟩

/-- Shifted nonnegative matrix `c • 1 - N` used to apply Perron–Frobenius to `N = D - M`. -/
private def shiftedEdgeMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix G.Dart G.Dart ℝ :=
  Matrix.scalar G.Dart ((∑ d : G.Dart, (G.degree d.snd : ℝ)) + 1) - edgeLaplacianMatrix G ℝ

private theorem shiftedEdgeMatrix_isIrreducible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hM : (edgeAdjacencyMatrix G ℝ).IsIrreducible) :
    (shiftedEdgeMatrix G).IsIrreducible := by
  let c : ℝ := (∑ d : G.Dart, (G.degree d.snd : ℝ)) + 1
  have hdeg_le : ∀ d : G.Dart, ((G.degree d.snd - 1 : ℕ) : ℝ) < c := by
    intro d
    have h1 : ((G.degree d.snd - 1 : ℕ) : ℝ) ≤ (G.degree d.snd : ℝ) := by
      exact_mod_cast Nat.sub_le (G.degree d.snd) 1
    have h2 : (G.degree d.snd : ℝ) ≤ ∑ e : G.Dart, (G.degree e.snd : ℝ) :=
      Finset.single_le_sum (fun e _ ↦ Nat.cast_nonneg (G.degree e.snd)) (Finset.mem_univ d)
    dsimp [c]
    linarith
  refine isIrreducible_of_pos_imp hM (fun d₁ d₂ ↦ ?_) (fun d₁ d₂ hpos ↦ ?_)
  · simp only [shiftedEdgeMatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      edgeLaplacianMatrix_def]
    by_cases h : d₁ = d₂
    · subst h
      simp only [↓reduceIte, edgeAdjacencyMatrix_diag_eq_zero, sub_zero, edgeDegMatrix_apply]
      exact le_of_lt (sub_pos.mpr (hdeg_le d₁))
    · simp only [h, ↓reduceIte, edgeDegMatrix_apply, zero_sub, neg_neg]
      exact edgeAdjacencyMatrix_nonneg G ℝ d₁ d₂
  · have hne : d₁ ≠ d₂ := by
      intro h
      subst h
      rw [edgeAdjacencyMatrix_diag_eq_zero] at hpos
      exact lt_irrefl 0 hpos
    simp only [shiftedEdgeMatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      edgeLaplacianMatrix_def, hne, ↓reduceIte, edgeDegMatrix_apply, zero_sub, neg_neg]
    exact hpos

/-- When `M` is irreducible over `ℝ`, every right null-vector of `N = D - M` is a constant
multiple of the all-ones vector. -/
theorem exists_eq_const_of_edgeLaplacianMatrix_mulVec_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hM : (edgeAdjacencyMatrix G ℝ).IsIrreducible) {w : G.Dart → ℝ}
    (hw : edgeLaplacianMatrix G ℝ *ᵥ w = 0) :
    ∃ a : ℝ, w = fun _ ↦ a := by
  let c : ℝ := (∑ d : G.Dart, (G.degree d.snd : ℝ)) + 1
  let A := shiftedEdgeMatrix G
  have hAirr : A.IsIrreducible := shiftedEdgeMatrix_isIrreducible G hM
  have hA1 : A *ᵥ (fun _ ↦ (1 : ℝ)) = c • (fun _ ↦ (1 : ℝ)) := by
    simp only [A, shiftedEdgeMatrix, Matrix.sub_mulVec, edgeLaplacianMatrix_mulVec_one, sub_zero,
      Matrix.scalar_apply]
    ext d; simp [c]
  have hAw : A *ᵥ w = c • w := by
    simp only [A, shiftedEdgeMatrix, Matrix.sub_mulVec, hw, sub_zero, Matrix.scalar_apply]
    ext d; simp [c]
  obtain ⟨a, ha⟩ := hAirr.exists_eq_smul_of_mulVec_eq_smul (fun _ ↦ zero_lt_one) hA1 hAw
  exact ⟨a, by ext d; simpa using congrFun ha d⟩

/-- When `G` has at least one edge (`[Nonempty G.Dart]`) and the edge adjacency matrix `M` is
irreducible over `ℝ`, `0` is a simple eigenvalue (algebraic multiplicity `1`) of the edge
Laplacian matrix `N = D - M`. -/
theorem rootMultiplicity_zero_charpoly_edgeLaplacianMatrix_eq_one {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty G.Dart]
    (hM : (edgeAdjacencyMatrix G ℝ).IsIrreducible) :
    (edgeLaplacianMatrix G ℝ).charpoly.rootMultiplicity 0 = 1 := by
  open Polynomial in
  let c : ℝ := (∑ d : G.Dart, (G.degree d.snd : ℝ)) + 1
  let A := shiftedEdgeMatrix G
  have hAirr : A.IsIrreducible := shiftedEdgeMatrix_isIrreducible G hM
  have hA1 : A *ᵥ (fun _ ↦ (1 : ℝ)) = c • (fun _ ↦ (1 : ℝ)) := by
    simp only [A, shiftedEdgeMatrix, Matrix.sub_mulVec, edgeLaplacianMatrix_mulVec_one, sub_zero,
      Matrix.scalar_apply]
    ext d; simp [c]
  have hmultA : A.charpoly.rootMultiplicity c = 1 :=
    hAirr.rootMultiplicity_charpoly_eq_one (fun _ ↦ zero_lt_one) hA1
  have hN_eq : edgeLaplacianMatrix G ℝ = -(A - Matrix.scalar G.Dart c) := by
    simp [A, shiftedEdgeMatrix, c]
  have hchar :
      (edgeLaplacianMatrix G ℝ).charpoly =
        C ((-1 : ℝ) ^ Fintype.card G.Dart) * A.charpoly.comp (C (-1 : ℝ) * X + C c) := by
    rw [hN_eq, Matrix.charpoly_neg, Matrix.charpoly_sub_scalar, Polynomial.comp_assoc]
    have hlin : (X + C c).comp (-X : ℝ[X]) = C (-1 : ℝ) * X + C c := by simp [Polynomial.add_comp]
    have hsign : (-1 : ℝ[X]) ^ Fintype.card G.Dart = C ((-1 : ℝ) ^ Fintype.card G.Dart) := by
      rw [map_pow, map_neg, map_one]
    rw [hlin, hsign]
  have hprod_ne :
      C ((-1 : ℝ) ^ Fintype.card G.Dart) * A.charpoly.comp (C (-1 : ℝ) * X + C c) ≠ 0 := by
    rw [← hchar]
    exact (edgeLaplacianMatrix G ℝ).charpoly_monic.ne_zero
  rw [hchar, Polynomial.rootMultiplicity_mul hprod_ne, Polynomial.rootMultiplicity_C, zero_add,
    Polynomial.rootMultiplicity_comp_C_mul_X_add_C A.charpoly (-1) c 0 isUnit_one.neg,
    mul_zero, zero_add, hmultA]

end SimpleZeroEigenvalue

/-! ### 4. Concrete Intended-Domain Witnesses on Complete Bipartite Graphs -/

section ConcreteWitnesses

/-- Computable decidability of adjacency in a complete bipartite graph. -/
local instance instDecidableRelCompleteBipartiteGraph {α β : Type*} :
    DecidableRel (completeBipartiteGraph α β).Adj :=
  fun v w ↦ inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

private def dartLeft {α β : Type*} (a : α) (b : β) : (completeBipartiteGraph α β).Dart :=
  ⟨(.inl a, .inr b), by simp⟩

private def dartRight {α β : Type*} (b : β) (a : α) : (completeBipartiteGraph α β).Dart :=
  ⟨(.inr b, .inl a), by simp⟩

private theorem hom_dartLeft_dartRight {α β : Type*} [DecidableEq α] [DecidableEq β]
    {a a' : α} (b : β) (ha : a' ≠ a) :
    Nonempty (@Quiver.Hom _ (edgeAdjacencyMatrix (completeBipartiteGraph α β) ℝ).toQuiver
      (dartLeft a b) (dartRight b a')) := by
  refine ⟨⟨?_⟩⟩
  have hcond : (dartLeft a b).snd = (dartRight b a').fst ∧
      (dartLeft a b).fst ≠ (dartRight b a').snd := ⟨rfl, by simp [dartLeft, dartRight, ha.symm]⟩
  rw [edgeAdjacencyMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
  exact zero_lt_one

private theorem hom_dartRight_dartLeft {α β : Type*} [DecidableEq α] [DecidableEq β]
    (a : α) {b b' : β} (hb : b' ≠ b) :
    Nonempty (@Quiver.Hom _ (edgeAdjacencyMatrix (completeBipartiteGraph α β) ℝ).toQuiver
      (dartRight b a) (dartLeft a b')) := by
  refine ⟨⟨?_⟩⟩
  have hcond : (dartRight b a).snd = (dartLeft a b').fst ∧
      (dartRight b a).fst ≠ (dartLeft a b').snd := ⟨rfl, by simp [dartLeft, dartRight, hb.symm]⟩
  rw [edgeAdjacencyMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
  exact zero_lt_one

private theorem exists_ne_of_two_le_card {α : Type*} [Fintype α]
    (hα : 2 ≤ Fintype.card α) (a : α) : ∃ a' : α, a' ≠ a := by
  by_contra hall
  push Not at hall
  have hcard : Fintype.card α ≤ 1 :=
    Fintype.card_le_one_iff.mpr fun x y ↦ (hall x).trans (hall y).symm
  omega

private theorem exists_ne_pair_of_three_le_card {β : Type*} [Fintype β]
    (hβ : 3 ≤ Fintype.card β) (b₁ b₂ : β) : ∃ b₃ : β, b₃ ≠ b₁ ∧ b₃ ≠ b₂ := by
  classical
  have hlt : ({b₁, b₂} : Finset β).card < (Finset.univ : Finset β).card := by
    have hle : ({b₁, b₂} : Finset β).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ]; omega
  obtain ⟨b₃, _, hb₃⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hb₃
  exact ⟨b₃, hb₃⟩

/-- For every complete bipartite graph `K_{p,q}` with `2 ≤ p` and `3 ≤ q`, the edge adjacency
matrix `M(K_{p,q})` over `ℝ` is irreducible. -/
theorem isIrreducible_edgeAdjacencyMatrix_completeBipartiteGraph {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β] (hα : 2 ≤ Fintype.card α)
    (hβ : 3 ≤ Fintype.card β) :
    (edgeAdjacencyMatrix (completeBipartiteGraph α β) ℝ).IsIrreducible := by
  let : Quiver (completeBipartiteGraph α β).Dart :=
    (edgeAdjacencyMatrix (completeBipartiteGraph α β) ℝ).toQuiver
  have reachLL : ∀ (a a' : α) (b b' : β),
      ∃ p : Quiver.Path (dartLeft a b) (dartLeft a' b'), 0 < p.length := by
    intro a a' b b'
    rcases eq_or_ne a a' with rfl | ha
    · obtain ⟨a₁, ha₁⟩ := exists_ne_of_two_le_card hα a
      obtain ⟨b₁, hb₁, hb₁'⟩ := exists_ne_pair_of_three_le_card hβ b b'
      obtain ⟨e₁⟩ := hom_dartLeft_dartRight (β := β) b ha₁
      obtain ⟨e₂⟩ := hom_dartRight_dartLeft (α := α) a₁ hb₁
      obtain ⟨e₃⟩ := hom_dartLeft_dartRight (β := β) b₁ ha₁.symm
      obtain ⟨e₄⟩ := hom_dartRight_dartLeft (α := α) a hb₁'.symm
      exact ⟨(((Quiver.Path.nil.cons e₁).cons e₂).cons e₃).cons e₄, by simp⟩
    · rcases eq_or_ne b b' with rfl | hb
      · obtain ⟨b₁, hb₁, _⟩ := exists_ne_pair_of_three_le_card hβ b b
        obtain ⟨b₂, hb₂, hb₂'⟩ := exists_ne_pair_of_three_le_card hβ b₁ b
        obtain ⟨e₁⟩ := hom_dartLeft_dartRight (β := β) b ha.symm
        obtain ⟨e₂⟩ := hom_dartRight_dartLeft (α := α) a' hb₁
        obtain ⟨e₃⟩ := hom_dartLeft_dartRight (β := β) b₁ ha
        obtain ⟨e₄⟩ := hom_dartRight_dartLeft (α := α) a hb₂
        obtain ⟨e₅⟩ := hom_dartLeft_dartRight (β := β) b₂ ha.symm
        obtain ⟨e₆⟩ := hom_dartRight_dartLeft (α := α) a' hb₂'.symm
        exact ⟨(((((Quiver.Path.nil.cons e₁).cons e₂).cons e₃).cons e₄).cons e₅).cons e₆, by simp⟩
      · obtain ⟨e₁⟩ := hom_dartLeft_dartRight (β := β) b ha.symm
        obtain ⟨e₂⟩ := hom_dartRight_dartLeft (α := α) a' hb.symm
        exact ⟨(Quiver.Path.nil.cons e₁).cons e₂, by simp⟩
  have toLeft : ∀ d : (completeBipartiteGraph α β).Dart,
      ∃ (a : α) (b : β), Nonempty (Quiver.Path d (dartLeft a b)) := by
    rintro ⟨⟨u, v⟩, hadj⟩
    rcases u with a | b₀ <;> rcases v with a' | b
    · simp at hadj
    · exact ⟨a, b, ⟨Quiver.Path.nil⟩⟩
    · obtain ⟨b₁, hb₁, _⟩ := exists_ne_pair_of_three_le_card hβ b₀ b₀
      obtain ⟨e⟩ := hom_dartRight_dartLeft (α := α) a' hb₁
      exact ⟨a', b₁, ⟨Quiver.Path.nil.cons e⟩⟩
    · simp at hadj
  have fromLeft : ∀ d : (completeBipartiteGraph α β).Dart,
      ∃ (a' : α) (b' : β), Nonempty (Quiver.Path (dartLeft a' b') d) := by
    rintro ⟨⟨u, v⟩, hadj⟩
    rcases u with a' | b' <;> rcases v with a'' | b''
    · simp at hadj
    · exact ⟨a', b'', ⟨Quiver.Path.nil⟩⟩
    · obtain ⟨a₁, ha₁⟩ := exists_ne_of_two_le_card hα a''
      obtain ⟨e⟩ := hom_dartLeft_dartRight (β := β) b' ha₁.symm
      exact ⟨a₁, b', ⟨Quiver.Path.nil.cons e⟩⟩
    · simp at hadj
  refine ⟨edgeAdjacencyMatrix_nonneg _ ℝ, fun d₁ d₂ ↦ ?_⟩
  obtain ⟨a, b, ⟨p₁⟩⟩ := toLeft d₁
  obtain ⟨a', b', ⟨p₃⟩⟩ := fromLeft d₂
  obtain ⟨p₂, hp₂⟩ := reachLL a a' b b'
  refine ⟨(p₁.comp p₂).comp p₃, ?_⟩
  simp only [Quiver.Path.length_comp]; omega

/-- Concrete intended-domain witness: the edge adjacency matrix of `K_{2,3}` over `ℝ` is
irreducible, so both the bipartiteness characterization and simplicity of the zero eigenvalue of
`N(K_{2,3})` apply non-vacuously. -/
theorem isIrreducible_edgeAdjacencyMatrix_K23 :
    (edgeAdjacencyMatrix (completeBipartiteGraph (Fin 2) (Fin 3)) ℝ).IsIrreducible :=
  isIrreducible_edgeAdjacencyMatrix_completeBipartiteGraph (by decide) (by decide)

/-- Non-vacuous specialization of the similarity characterization and simple zero eigenvalue to
`K_{2,3}`. -/
theorem isConj_and_simple_zero_eigenvalue_K23 :
    let G := completeBipartiteGraph (Fin 2) (Fin 3)
    IsConj (edgeDegMatrix G ℝ + edgeAdjacencyMatrix G ℝ) (edgeLaplacianMatrix G ℝ) ∧
      (edgeLaplacianMatrix G ℝ).charpoly.rootMultiplicity 0 = 1 := by
  dsimp only
  let : Nonempty (completeBipartiteGraph (Fin 2) (Fin 3)).Dart := ⟨dartLeft 0 0⟩
  exact ⟨(isBipartite_iff_isConj_edgeDeg_add_sub _ isIrreducible_edgeAdjacencyMatrix_K23).mp
      (SimpleGraph.IsBipartite.completeBipartiteGraph (Fin 2) (Fin 3)),
    rootMultiplicity_zero_charpoly_edgeLaplacianMatrix_eq_one _
      isIrreducible_edgeAdjacencyMatrix_K23⟩

end ConcreteWitnesses

end Papers.arxiv_2309_15841
