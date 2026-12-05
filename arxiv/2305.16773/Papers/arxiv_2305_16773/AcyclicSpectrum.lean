module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Lledó, Ignacio Sevillano,
   "Geometric and spectral analysis on weighted digraphs", arXiv:2305.16773 (v1),
   https://arxiv.org/abs/2305.16773, DOI: https://doi.org/10.1016/j.laa.2024.01.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16773.Operators
public import Papers.arxiv_2305_16773.Connectivity
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots

import PaperLib.Combinatorics.Digraph.Acyclic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectrum of Acyclic Weighted Digraphs

Formalization of the unlabelled Proposition (*Spectrum of acyclic digraphs*) at the end of
Section 3 of *Geometric and spectral analysis on weighted digraphs* (`arXiv:2305.16773v1`):

1. Every finite acyclic weighted digraph `(G, m)` admits a monotone vertex numbering
   `σ : V ≃ Fin (Fintype.card V)` such that `u ⇝ v` (`u ≠ v`) implies `σ u < σ v`.
2. In the canonical orthonormal basis ordered by `σ`, `G.lapInMatrix` is lower triangular and
   `G.lapOutMatrix` is upper triangular, with diagonal entries `(G.relIn v : ℂ)` and
   `(G.relOut v : ℂ)` respectively (since acyclicity excludes self-loops).
3. Consequently, the characteristic polynomials factor completely over `ℂ` into linear factors
   determined by `relIn` and `relOut`, so their root multisets (with algebraic multiplicities)
   consist precisely of the diagonal entries `(G.relIn v : ℂ)` and `(G.relOut v : ℂ)`, and
   `spectrum ℂ G.lapIn` and `spectrum ℂ G.lapOut` equal the corresponding ranges, hence lie in
   `[0, ∞) ⊂ ℂ` (and in `ℕ` for combinatorial weights).
4. Whenever `V` is nonempty, `0` lies in the spectrum of `G.lapIn` and `G.lapOut` (in particular,
   acyclic digraphs have at least one vertex with `relIn v = 0` and one with `relOut v = 0`,
   consistent with the non-negative integer spectrum `ℕ₀` established in Section 3, whereas the
   abstract informally mentions "non-zero integers").

## Main declarations

- `WeightedDigraph.exists_equiv_fin_of_isAcyclic`, `WeightedDigraph.reaches_lt_of_isAcyclic`
- `WeightedDigraph.isLowerTriangular_reindex_lapInMatrix_of_isAcyclic`,
  `WeightedDigraph.isUpperTriangular_reindex_lapOutMatrix_of_isAcyclic`
- `WeightedDigraph.charpoly_lapIn_of_isAcyclic`, `WeightedDigraph.charpoly_lapOut_of_isAcyclic`
- `WeightedDigraph.roots_charpoly_lapIn_of_isAcyclic`,
  `WeightedDigraph.roots_charpoly_lapOut_of_isAcyclic`
- `WeightedDigraph.spectrum_lapIn_of_isAcyclic`, `WeightedDigraph.spectrum_lapOut_of_isAcyclic`
- `WeightedDigraph.spectrum_lapIn_subset_nonneg_of_isAcyclic`,
  `WeightedDigraph.spectrum_lapOut_subset_nonneg_of_isAcyclic`
- `WeightedDigraph.spectrum_lapIn_ofCombinatorial_subset_nat_of_isAcyclic`,
  `WeightedDigraph.spectrum_lapOut_ofCombinatorial_subset_nat_of_isAcyclic`
- `WeightedDigraph.zero_mem_spectrum_lapIn_of_nonempty`,
  `WeightedDigraph.zero_mem_spectrum_lapOut_of_nonempty`,
  `WeightedDigraph.exists_relIn_eq_zero_of_isAcyclic`,
  `WeightedDigraph.exists_relOut_eq_zero_of_isAcyclic`

## Source correspondence

- `main.tex` (Section 3, lines 1807–1869, unlabelled Proposition
  *Spectrum of acyclic digraphs*; also line 848): all statements above.
-/

public section

namespace Papers.arxiv_2305_16773

namespace WeightedDigraph

open Finset

section TopologicalOrder

variable {V A : Type*}

/-- Along any ordering `σ : V → α` that strictly increases along every arc of `G`, reachability
`G.Reaches u v` implies `σ u ≤ σ v`. -/
theorem reaches_le_of_adj_lt {α : Type*} [Preorder α] {G : WeightedDigraph V A} {σ : V → α}
    (hσ : ∀ ⦃u v : V⦄, G.adjDigraph.Adj u v → σ u < σ v) {u v : V} (huv : G.Reaches u v) :
    σ u ≤ σ v := by
  rw [reaches_iff] at huv
  induction huv with
  | refl => exact le_rfl
  | tail _ hxy ih => exact ih.trans (le_of_lt (hσ hxy))

/-- Along an injective ordering `σ : V → α` strictly increasing along every arc of `G`,
reachability between distinct vertices `u ≠ v` implies `σ u < σ v`. -/
theorem reaches_lt_of_adj_lt {α : Type*} [PartialOrder α] {G : WeightedDigraph V A} {σ : V → α}
    (hinj : Function.Injective σ) (hσ : ∀ ⦃u v : V⦄, G.adjDigraph.Adj u v → σ u < σ v)
    {u v : V} (hne : u ≠ v) (huv : G.Reaches u v) : σ u < σ v :=
  lt_of_le_of_ne (reaches_le_of_adj_lt hσ huv) (hinj.ne hne)

/-- If two distinct vertices `u ≠ v` are mutually reachable in `G` (e.g., on a directed cycle),
no labeling `σ : V ≃ Fin (Fintype.card V)` can satisfy the strict reachability monotonicity
condition. -/
theorem not_exists_monotone_of_mutual_reaches [Fintype V] {G : WeightedDigraph V A} {u v : V}
    (hne : u ≠ v) (huv : G.Reaches u v) (hvu : G.Reaches v u) :
    ¬ ∃ σ : V ≃ Fin (Fintype.card V), ∀ ⦃x y : V⦄, x ≠ y → G.Reaches x y → σ x < σ y := by
  rintro ⟨σ, hσ⟩
  exact lt_asymm (hσ hne huv) (hσ hne.symm hvu)

/-- A finite weighted digraph `G` is acyclic if and only if it admits a topological numbering
`σ : V ≃ Fin (Fintype.card V)` strictly increasing along every directed arc. -/
theorem isAcyclic_iff_exists_equiv_fin [Fintype V] (G : WeightedDigraph V A) :
    G.adjDigraph.IsAcyclic ↔
      ∃ σ : V ≃ Fin (Fintype.card V), ∀ ⦃u v : V⦄, G.adjDigraph.Adj u v → σ u < σ v :=
  Digraph.isAcyclic_iff_exists_equiv_fin

/-- Step 1 of Proposition (*Spectrum of acyclic digraphs*): every finite acyclic weighted digraph
admits a vertex numbering `σ : V ≃ Fin (Fintype.card V)` strictly increasing along every arc. -/
theorem exists_equiv_fin_of_isAcyclic [Fintype V] {G : WeightedDigraph V A}
    (hacyc : G.adjDigraph.IsAcyclic) :
    ∃ σ : V ≃ Fin (Fintype.card V), ∀ ⦃u v : V⦄, G.adjDigraph.Adj u v → σ u < σ v :=
  Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc

/-- Step 1 (monotony for reachability): every finite acyclic weighted digraph admits a vertex
numbering `σ : V ≃ Fin (Fintype.card V)` strictly increasing along reachability between distinct
vertices. -/
theorem reaches_lt_of_isAcyclic [Fintype V] {G : WeightedDigraph V A}
    (hacyc : G.adjDigraph.IsAcyclic) :
    ∃ σ : V ≃ Fin (Fintype.card V),
      (∀ ⦃u v : V⦄, G.adjDigraph.Adj u v → σ u < σ v) ∧
      (∀ ⦃u v : V⦄, G.Reaches u v → σ u ≤ σ v) ∧
      (∀ ⦃u v : V⦄, u ≠ v → G.Reaches u v → σ u < σ v) := by
  obtain ⟨σ, hσ⟩ := exists_equiv_fin_of_isAcyclic hacyc
  exact ⟨σ, hσ, fun _ _ h ↦ reaches_le_of_adj_lt hσ h,
    fun _ _ hne h ↦ reaches_lt_of_adj_lt σ.injective hσ hne h⟩

end TopologicalOrder

section TriangularMatrices

variable {V A : Type*}

/-- An acyclic weighted digraph has no self-loops in `inArcs {v} {v}`. -/
@[simp] theorem inArcs_self_eq_empty_of_isAcyclic [Fintype A] {G : WeightedDigraph V A}
    (hacyc : G.adjDigraph.IsAcyclic) (v : V) : G.inArcs {v} {v} = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha
  rw [mem_inArcs, Set.mem_singleton_iff, Set.mem_singleton_iff] at ha
  exact hacyc.isLoopless v ((G.adjDigraph_adj v v).mpr ⟨a, ha⟩)

/-- An acyclic weighted digraph has no self-loops in `outArcs {v} {v}`. -/
@[simp] theorem outArcs_self_eq_empty_of_isAcyclic [Fintype A] {G : WeightedDigraph V A}
    (hacyc : G.adjDigraph.IsAcyclic) (v : V) : G.outArcs {v} {v} = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha
  rw [mem_outArcs, Set.mem_singleton_iff, Set.mem_singleton_iff] at ha
  exact hacyc.isLoopless v ((G.adjDigraph_adj v v).mpr ⟨a, ha.2, ha.1⟩)

/-- In an acyclic weighted digraph, the diagonal entries of `G.lapInMatrix` equal
`(G.relIn v : ℂ)`. -/
@[simp] theorem lapInMatrix_diag_of_isAcyclic [Fintype V] [Fintype A] [DecidableEq V]
    {G : WeightedDigraph V A} (hacyc : G.adjDigraph.IsAcyclic) (v : V) :
    G.lapInMatrix v v = (G.relIn v : ℂ) := by
  rw [lapInMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    inArcs_self_eq_empty_of_isAcyclic hacyc v]
  simp [arcMeasure_def, relIn_def]

/-- In an acyclic weighted digraph, the diagonal entries of `G.lapOutMatrix` equal
`(G.relOut v : ℂ)`. -/
@[simp] theorem lapOutMatrix_diag_of_isAcyclic [Fintype V] [Fintype A] [DecidableEq V]
    {G : WeightedDigraph V A} (hacyc : G.adjDigraph.IsAcyclic) (v : V) :
    G.lapOutMatrix v v = (G.relOut v : ℂ) := by
  rw [lapOutMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    outArcs_self_eq_empty_of_isAcyclic hacyc v]
  simp [arcMeasure_def, relOut_def]

/-- Given any vertex numbering `σ : V ≃ Fin (Fintype.card V)` strictly increasing along arcs of
`G`, the reindexed in-Laplacian matrix `G.lapInMatrix.reindex σ σ` is lower triangular. -/
theorem isLowerTriangular_reindex_lapInMatrix_of_monotone [Fintype V] [Fintype A] [DecidableEq V]
    {G : WeightedDigraph V A} (σ : V ≃ Fin (Fintype.card V))
    (hσ : ∀ ⦃u v : V⦄, G.adjDigraph.Adj u v → σ u < σ v) :
    (G.lapInMatrix.reindex σ σ).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, lapInMatrix_apply]
  have hne : σ.symm i ≠ σ.symm j := σ.symm.injective.ne hij.ne
  rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
  have hemp : G.inArcs {σ.symm j} {σ.symm i} = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rw [mem_inArcs, Set.mem_singleton_iff, Set.mem_singleton_iff] at ha
    have hlt : σ (σ.symm j) < σ (σ.symm i) := hσ ((G.adjDigraph_adj _ _).mpr ⟨a, ha⟩)
    simp only [Equiv.apply_symm_apply] at hlt
    exact lt_asymm hij hlt
  simp [hemp, arcMeasure_def]

/-- Given any vertex numbering `σ : V ≃ Fin (Fintype.card V)` strictly increasing along arcs of
`G`, the reindexed out-Laplacian matrix `G.lapOutMatrix.reindex σ σ` is upper triangular. -/
theorem isUpperTriangular_reindex_lapOutMatrix_of_monotone [Fintype V] [Fintype A] [DecidableEq V]
    {G : WeightedDigraph V A} (σ : V ≃ Fin (Fintype.card V))
    (hσ : ∀ ⦃u v : V⦄, G.adjDigraph.Adj u v → σ u < σ v) :
    (G.lapOutMatrix.reindex σ σ).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, lapOutMatrix_apply]
  have hne : σ.symm i ≠ σ.symm j := σ.symm.injective.ne hij.ne'
  rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
  have hemp : G.outArcs {σ.symm j} {σ.symm i} = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rw [mem_outArcs, Set.mem_singleton_iff, Set.mem_singleton_iff] at ha
    have hlt : σ (σ.symm i) < σ (σ.symm j) := hσ ((G.adjDigraph_adj _ _).mpr ⟨a, ha.2, ha.1⟩)
    simp only [Equiv.apply_symm_apply] at hlt
    exact lt_asymm hij hlt
  simp [hemp, arcMeasure_def]

/-- Simultaneous triangularization of `G.lapInMatrix` (lower triangular) and `G.lapOutMatrix`
(upper triangular) under a common topological numbering `σ : V ≃ Fin (Fintype.card V)`. -/
theorem exists_equiv_fin_triangular_of_isAcyclic [Fintype V] [Fintype A] [DecidableEq V]
    {G : WeightedDigraph V A} (hacyc : G.adjDigraph.IsAcyclic) :
    ∃ σ : V ≃ Fin (Fintype.card V),
      (∀ ⦃u v : V⦄, G.adjDigraph.Adj u v → σ u < σ v) ∧
      (G.lapInMatrix.reindex σ σ).IsLowerTriangular ∧
      (G.lapOutMatrix.reindex σ σ).IsUpperTriangular := by
  obtain ⟨σ, hσ⟩ := exists_equiv_fin_of_isAcyclic hacyc
  exact ⟨σ, hσ, isLowerTriangular_reindex_lapInMatrix_of_monotone σ hσ,
    isUpperTriangular_reindex_lapOutMatrix_of_monotone σ hσ⟩

/-- Step 2 of Proposition (*Spectrum of acyclic digraphs*), in-Laplacian: under a topological
ordering `σ`, `G.lapInMatrix.reindex σ σ` is lower triangular. -/
theorem isLowerTriangular_reindex_lapInMatrix_of_isAcyclic [Fintype V] [Fintype A] [DecidableEq V]
    {G : WeightedDigraph V A} (hacyc : G.adjDigraph.IsAcyclic) :
    ∃ σ : V ≃ Fin (Fintype.card V),
      (∀ ⦃u v : V⦄, G.adjDigraph.Adj u v → σ u < σ v) ∧
      (G.lapInMatrix.reindex σ σ).IsLowerTriangular := by
  obtain ⟨σ, hσ, hlow, _⟩ := exists_equiv_fin_triangular_of_isAcyclic hacyc
  exact ⟨σ, hσ, hlow⟩

/-- Step 2 of Proposition (*Spectrum of acyclic digraphs*), out-Laplacian: under a topological
ordering `σ`, `G.lapOutMatrix.reindex σ σ` is upper triangular. -/
theorem isUpperTriangular_reindex_lapOutMatrix_of_isAcyclic [Fintype V] [Fintype A]
    [DecidableEq V] {G : WeightedDigraph V A} (hacyc : G.adjDigraph.IsAcyclic) :
    ∃ σ : V ≃ Fin (Fintype.card V),
      (∀ ⦃u v : V⦄, G.adjDigraph.Adj u v → σ u < σ v) ∧
      (G.lapOutMatrix.reindex σ σ).IsUpperTriangular := by
  obtain ⟨σ, hσ, _, hupp⟩ := exists_equiv_fin_triangular_of_isAcyclic hacyc
  exact ⟨σ, hσ, hupp⟩

end TriangularMatrices

section CharpolyAndSpectrum

variable {V A : Type*}

/-- Characteristic polynomial of `G.lapInMatrix` for an acyclic digraph `G`. -/
theorem charpoly_lapInMatrix_of_isAcyclic [Fintype V] [Fintype A] [DecidableEq V]
    {G : WeightedDigraph V A} (hacyc : G.adjDigraph.IsAcyclic) :
    G.lapInMatrix.charpoly = ∏ v : V, (Polynomial.X - Polynomial.C (G.relIn v : ℂ)) := by
  obtain ⟨σ, _, hlow⟩ := isLowerTriangular_reindex_lapInMatrix_of_isAcyclic hacyc
  let M : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℂ := G.lapInMatrix.reindex σ σ
  have hupp : M.transpose.IsUpperTriangular := fun i j hij ↦ hlow hij
  have hchar : M.charpoly = ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (M i i)) := by
    rw [← Matrix.charpoly_transpose M, Matrix.charpoly_of_isUpperTriangular M.transpose hupp]
    rfl
  rw [← Matrix.charpoly_reindex σ G.lapInMatrix]
  change M.charpoly = _
  rw [hchar]
  refine Fintype.prod_equiv σ.symm _ _ fun i ↦ ?_
  simp [M, Matrix.reindex_apply, lapInMatrix_diag_of_isAcyclic hacyc]

/-- Characteristic polynomial of `G.lapOutMatrix` for an acyclic digraph `G`. -/
theorem charpoly_lapOutMatrix_of_isAcyclic [Fintype V] [Fintype A] [DecidableEq V]
    {G : WeightedDigraph V A} (hacyc : G.adjDigraph.IsAcyclic) :
    G.lapOutMatrix.charpoly = ∏ v : V, (Polynomial.X - Polynomial.C (G.relOut v : ℂ)) := by
  obtain ⟨σ, _, hupp⟩ := isUpperTriangular_reindex_lapOutMatrix_of_isAcyclic hacyc
  rw [← Matrix.charpoly_reindex σ G.lapOutMatrix,
    Matrix.charpoly_of_isUpperTriangular _ hupp]
  refine Fintype.prod_equiv σ.symm _ _ fun i ↦ ?_
  simp [Matrix.reindex_apply, lapOutMatrix_diag_of_isAcyclic hacyc]

/-- Characteristic polynomial of the in-Laplacian operator `G.lapIn` on an acyclic digraph `G`. -/
theorem charpoly_lapIn_of_isAcyclic [Fintype V] [Fintype A] [DecidableEq V]
    {G : WeightedDigraph V A} (hacyc : G.adjDigraph.IsAcyclic) :
    G.lapIn.charpoly = ∏ v : V, (Polynomial.X - Polynomial.C (G.relIn v : ℂ)) := by
  rw [← LinearMap.charpoly_toMatrix G.lapIn
      (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis,
    ← lapInMatrix_def, charpoly_lapInMatrix_of_isAcyclic hacyc]

/-- Characteristic polynomial of the out-Laplacian operator `G.lapOut` on an acyclic digraph `G`. -/
theorem charpoly_lapOut_of_isAcyclic [Fintype V] [Fintype A] [DecidableEq V]
    {G : WeightedDigraph V A} (hacyc : G.adjDigraph.IsAcyclic) :
    G.lapOut.charpoly = ∏ v : V, (Polynomial.X - Polynomial.C (G.relOut v : ℂ)) := by
  rw [← LinearMap.charpoly_toMatrix G.lapOut
      (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis,
    ← lapOutMatrix_def, charpoly_lapOutMatrix_of_isAcyclic hacyc]

/-- Multiset of eigenvalues (counted with algebraic multiplicities) of the in-Laplacian `G.lapIn`
on an acyclic digraph `G`: precisely the diagonal entries `(G.relIn v : ℂ)`. -/
theorem roots_charpoly_lapIn_of_isAcyclic [Fintype V] [Fintype A] [DecidableEq V]
    {G : WeightedDigraph V A} (hacyc : G.adjDigraph.IsAcyclic) :
    G.lapIn.charpoly.roots = Finset.univ.val.map (fun v : V ↦ (G.relIn v : ℂ)) := by
  rw [charpoly_lapIn_of_isAcyclic hacyc]
  have hprod :
      (∏ v : V, (Polynomial.X - Polynomial.C (G.relIn v : ℂ))) =
        ((Finset.univ.val.map (fun v : V ↦ (G.relIn v : ℂ))).map
          (fun a : ℂ ↦ Polynomial.X - Polynomial.C a)).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

/-- Multiset of eigenvalues (counted with algebraic multiplicities) of the out-Laplacian `G.lapOut`
on an acyclic digraph `G`: precisely the diagonal entries `(G.relOut v : ℂ)`. -/
theorem roots_charpoly_lapOut_of_isAcyclic [Fintype V] [Fintype A] [DecidableEq V]
    {G : WeightedDigraph V A} (hacyc : G.adjDigraph.IsAcyclic) :
    G.lapOut.charpoly.roots = Finset.univ.val.map (fun v : V ↦ (G.relOut v : ℂ)) := by
  rw [charpoly_lapOut_of_isAcyclic hacyc]
  have hprod :
      (∏ v : V, (Polynomial.X - Polynomial.C (G.relOut v : ℂ))) =
        ((Finset.univ.val.map (fun v : V ↦ (G.relOut v : ℂ))).map
          (fun a : ℂ ↦ Polynomial.X - Polynomial.C a)).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

/-- Exact spectrum of `G.lapIn` on an acyclic digraph `G`: the set of in-relative weights
`{ (G.relIn v : ℂ) | v ∈ V }`. -/
theorem spectrum_lapIn_of_isAcyclic [Fintype V] [Fintype A] [DecidableEq V]
    {G : WeightedDigraph V A} (hacyc : G.adjDigraph.IsAcyclic) :
    spectrum ℂ G.lapIn = Set.range (fun v : V ↦ (G.relIn v : ℂ)) := by
  ext z
  rw [Module.End.mem_spectrum_iff_isRoot_charpoly, charpoly_lapIn_of_isAcyclic hacyc,
    Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    true_and, sub_eq_zero, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- Exact spectrum of `G.lapOut` on an acyclic digraph `G`: the set of out-relative weights
`{ (G.relOut v : ℂ) | v ∈ V }`. -/
theorem spectrum_lapOut_of_isAcyclic [Fintype V] [Fintype A] [DecidableEq V]
    {G : WeightedDigraph V A} (hacyc : G.adjDigraph.IsAcyclic) :
    spectrum ℂ G.lapOut = Set.range (fun v : V ↦ (G.relOut v : ℂ)) := by
  ext z
  rw [Module.End.mem_spectrum_iff_isRoot_charpoly, charpoly_lapOut_of_isAcyclic hacyc,
    Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    true_and, sub_eq_zero, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- Proposition (*Spectrum of acyclic digraphs*, general weights, in-Laplacian):
for an acyclic weighted digraph `(G, m)`, `σ(L⁺) ⊆ [0, ∞)`. -/
theorem spectrum_lapIn_subset_nonneg_of_isAcyclic [Fintype V] [Fintype A]
    {G : WeightedDigraph V A} (hacyc : G.adjDigraph.IsAcyclic) :
    spectrum ℂ G.lapIn ⊆ {z : ℂ | ∃ x : ℝ, 0 ≤ x ∧ z = (x : ℂ)} := by
  classical
  intro z hz
  rw [spectrum_lapIn_of_isAcyclic hacyc] at hz
  obtain ⟨v, rfl⟩ := hz
  exact ⟨G.relIn v, G.relIn_nonneg v, rfl⟩

/-- Proposition (*Spectrum of acyclic digraphs*, general weights, out-Laplacian):
for an acyclic weighted digraph `(G, m)`, `σ(L⁻) ⊆ [0, ∞)`. -/
theorem spectrum_lapOut_subset_nonneg_of_isAcyclic [Fintype V] [Fintype A]
    {G : WeightedDigraph V A} (hacyc : G.adjDigraph.IsAcyclic) :
    spectrum ℂ G.lapOut ⊆ {z : ℂ | ∃ x : ℝ, 0 ≤ x ∧ z = (x : ℂ)} := by
  classical
  intro z hz
  rw [spectrum_lapOut_of_isAcyclic hacyc] at hz
  obtain ⟨v, rfl⟩ := hz
  exact ⟨G.relOut v, G.relOut_nonneg v, rfl⟩

/-- Exact spectrum of `L⁺` on an acyclic combinatorial digraph `(G, 1)`: the set of vertex
in-degrees `{ (G.indeg v : ℂ) | v ∈ V }`. -/
theorem spectrum_lapIn_ofCombinatorial_of_isAcyclic [Fintype V] [Fintype A] [DecidableEq V]
    {G : DirectedMultigraph V A} (hacyc : (ofCombinatorial G).adjDigraph.IsAcyclic) :
    spectrum ℂ (ofCombinatorial G).lapIn = Set.range (fun v : V ↦ (G.indeg v : ℂ)) := by
  rw [spectrum_lapIn_of_isAcyclic hacyc]
  ext z
  simp [relIn_ofCombinatorial]

/-- Exact spectrum of `L⁻` on an acyclic combinatorial digraph `(G, 1)`: the set of vertex
out-degrees `{ (G.outdeg v : ℂ) | v ∈ V }`. -/
theorem spectrum_lapOut_ofCombinatorial_of_isAcyclic [Fintype V] [Fintype A] [DecidableEq V]
    {G : DirectedMultigraph V A} (hacyc : (ofCombinatorial G).adjDigraph.IsAcyclic) :
    spectrum ℂ (ofCombinatorial G).lapOut = Set.range (fun v : V ↦ (G.outdeg v : ℂ)) := by
  rw [spectrum_lapOut_of_isAcyclic hacyc]
  ext z
  simp [relOut_ofCombinatorial]

/-- Proposition (*Spectrum of acyclic digraphs*, combinatorial weights, in-Laplacian):
for an acyclic combinatorial digraph, `σ(L⁺) ⊆ ℕ₀`. -/
theorem spectrum_lapIn_ofCombinatorial_subset_nat_of_isAcyclic [Fintype V] [Fintype A]
    {G : DirectedMultigraph V A} (hacyc : (ofCombinatorial G).adjDigraph.IsAcyclic) :
    spectrum ℂ (ofCombinatorial G).lapIn ⊆ Set.range (Nat.cast : ℕ → ℂ) := by
  classical
  intro z hz
  rw [spectrum_lapIn_ofCombinatorial_of_isAcyclic hacyc] at hz
  obtain ⟨v, rfl⟩ := hz
  exact ⟨G.indeg v, rfl⟩

/-- Proposition (*Spectrum of acyclic digraphs*, combinatorial weights, out-Laplacian):
for an acyclic combinatorial digraph, `σ(L⁻) ⊆ ℕ₀`. -/
theorem spectrum_lapOut_ofCombinatorial_subset_nat_of_isAcyclic [Fintype V] [Fintype A]
    {G : DirectedMultigraph V A} (hacyc : (ofCombinatorial G).adjDigraph.IsAcyclic) :
    spectrum ℂ (ofCombinatorial G).lapOut ⊆ Set.range (Nat.cast : ℕ → ℂ) := by
  classical
  intro z hz
  rw [spectrum_lapOut_ofCombinatorial_of_isAcyclic hacyc] at hz
  obtain ⟨v, rfl⟩ := hz
  exact ⟨G.outdeg v, rfl⟩

end CharpolyAndSpectrum

section ZeroEigenvalueAndSourcesSinks

variable {V A : Type*}

/-- For every finite nonempty weighted digraph `G`, `0 ∈ σ(L⁺)`. In particular, for combinatorial
weights the spectrum always contains `0` (consistent with `σ(L⁺) ⊆ ℕ₀` rather than nonzero
integers). -/
theorem zero_mem_spectrum_lapIn_of_nonempty [Fintype V] [Fintype A] [Nonempty V]
    (G : WeightedDigraph V A) : (0 : ℂ) ∈ spectrum ℂ G.lapIn :=
  G.zero_eigenvalue_lapIn.mem_spectrum

/-- For every finite nonempty weighted digraph `G`, `0 ∈ σ(L⁻)`. -/
theorem zero_mem_spectrum_lapOut_of_nonempty [Fintype V] [Fintype A] [Nonempty V]
    (G : WeightedDigraph V A) : (0 : ℂ) ∈ spectrum ℂ G.lapOut :=
  G.zero_eigenvalue_lapOut.mem_spectrum

/-- Every finite nonempty acyclic weighted digraph has at least one source vertex `v` with
`relIn v = 0`, realizing `0 ∈ σ(L⁺)`. -/
theorem exists_relIn_eq_zero_of_isAcyclic [Finite V] [Fintype A] [DecidableEq V] [Nonempty V]
    {G : WeightedDigraph V A} (hacyc : G.adjDigraph.IsAcyclic) :
    ∃ v : V, G.relIn v = 0 := by
  obtain ⟨v, hv⟩ := hacyc.exists_isSource
  have hempty : G.graph.inEdges v = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rw [DirectedMultigraph.mem_inEdges] at ha
    exact hv.not_adj (G.graph.src a) ((G.adjDigraph_adj _ _).mpr ⟨a, rfl, ha⟩)
  refine ⟨v, ?_⟩
  rw [relIn_def, hempty, arcMeasure_def, Finset.sum_empty, zero_div]

/-- Every finite nonempty acyclic weighted digraph has at least one sink vertex `v` with
`relOut v = 0`, realizing `0 ∈ σ(L⁻)`. -/
theorem exists_relOut_eq_zero_of_isAcyclic [Finite V] [Fintype A] [DecidableEq V] [Nonempty V]
    {G : WeightedDigraph V A} (hacyc : G.adjDigraph.IsAcyclic) :
    ∃ v : V, G.relOut v = 0 := by
  obtain ⟨v, hv⟩ := hacyc.exists_isSink
  have hempty : G.graph.outEdges v = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rw [DirectedMultigraph.mem_outEdges] at ha
    exact hv.not_adj (G.graph.tgt a) ((G.adjDigraph_adj _ _).mpr ⟨a, ha, rfl⟩)
  refine ⟨v, ?_⟩
  rw [relOut_def, hempty, arcMeasure_def, Finset.sum_empty, zero_div]

/-- For any nonempty finite combinatorial digraph `G`, `σ(L⁺)` cannot be contained in the set of
nonzero integers, since `0` is always an eigenvalue. -/
theorem not_spectrum_lapIn_ofCombinatorial_subset_nonzero_int [Fintype V] [Fintype A] [Nonempty V]
    (G : DirectedMultigraph V A) :
    ¬ (spectrum ℂ (ofCombinatorial G).lapIn ⊆ {z : ℂ | ∃ n : ℤ, n ≠ 0 ∧ z = (n : ℂ)}) := by
  intro hsub
  obtain ⟨n, hn, h0⟩ := hsub (zero_mem_spectrum_lapIn_of_nonempty (ofCombinatorial G))
  exact hn (Int.cast_eq_zero.mp h0.symm)

/-- For any nonempty finite combinatorial digraph `G`, `σ(L⁻)` cannot be contained in the set of
nonzero integers, since `0` is always an eigenvalue. -/
theorem not_spectrum_lapOut_ofCombinatorial_subset_nonzero_int [Fintype V] [Fintype A]
    [Nonempty V] (G : DirectedMultigraph V A) :
    ¬ (spectrum ℂ (ofCombinatorial G).lapOut ⊆ {z : ℂ | ∃ n : ℤ, n ≠ 0 ∧ z = (n : ℂ)}) := by
  intro hsub
  obtain ⟨n, hn, h0⟩ := hsub (zero_mem_spectrum_lapOut_of_nonempty (ofCombinatorial G))
  exact hn (Int.cast_eq_zero.mp h0.symm)

end ZeroEigenvalueAndSourcesSinks

end WeightedDigraph

end Papers.arxiv_2305_16773
