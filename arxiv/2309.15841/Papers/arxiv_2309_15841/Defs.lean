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

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Orientation

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Edge Adjacency Matrix, Edge Laplacian Matrix, and Block Decomposition

Defines the edge adjacency matrix `M`, the edge degree matrix `D`, and the edge Laplacian matrix
`N = D - M` of a finite simple graph `G`, identifies `N` with `M.outLaplacian`, constructs the
`2 × 2` orientation block decomposition along `o : TauCeti.DoubledQuiver.Orientation G`, proves
symmetry of the off-diagonal blocks `Q` and `R`, proves regular-graph symmetries (`P = Sᵀ`,
`Nᵀ = J * N * J`, equal cofactors via Bapat Lemma 4.2), proves the line-graph sum identities
`A_M + B_M + C_M + D_M = adjMatrix (G.lineGraph) R` and
`P + Q + R + S = lapMatrix (G.lineGraph) R`, and establishes graph-isomorphism invariance.

## Main declarations

- `edgeAdjacencyMatrix`, `edgeDegMatrix`, `edgeLaplacianMatrix`: core matrices on `G.Dart`.
- `edgeLaplacianMatrix_eq_outLaplacian`: identifies `N` with `Matrix.outLaplacian M`.
- `orientationDartEquiv`, `edgeSetEquivOrientedDart`, `dartSwapMatrix`: orientation equivalences
  and the dart-reversal involution `J`.
- `edgeLaplacianBlocks`: the `2 × 2` block form `fromBlocks P Q R' S` of `N`.
- `isSymm_edgeLaplacianBlock₁₂`, `isSymm_edgeLaplacianBlock₂₁`: symmetry of `Q` and `R'`.
- `edgeLaplacianBlock₁₁_eq_transpose_block₂₂`, `edgeLaplacianMatrix_transpose_of_isRegular`,
  `cofactor_edgeLaplacianMatrix_eq_of_isRegular`: regular-graph transpose symmetries and equal
  cofactors.
- `sum_edgeLaplacianBlocks_eq_lapMatrix_lineGraph`: `P + Q + R' + S` equals the Laplacian matrix
  of `G.lineGraph`.
- `edgeAdjacencyMatrix_charpoly_iso`, `edgeDegMatrix_charpoly_iso`,
  `edgeLaplacianMatrix_charpoly_iso`: invariance under graph isomorphisms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.15841v1`), Section 1
(lines 65–76) and Section 2 (lines 182–205).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2309_15841

open SimpleGraph Matrix TauCeti.DoubledQuiver

private lemma dart_snd_symm {V : Type*} {G : SimpleGraph V} (d : G.Dart) :
    d.symm.snd = d.fst := rfl

/-! ### 1. Core Definitions on `G.Dart` -/

section CoreDefs

variable {V : Type*} (G : SimpleGraph V) (R : Type*)

/-- The edge adjacency matrix `M(G)` indexed by darts `G.Dart`, with entry `1` at `(d₁, d₂)` when
`d₁.snd = d₂.fst` and `d₁.fst ≠ d₂.snd` (non-backtracking consecutive darts), and `0`
otherwise. -/
def edgeAdjacencyMatrix [DecidableEq V] [Zero R] [One R] : Matrix G.Dart G.Dart R :=
  Matrix.of fun d₁ d₂ ↦ if d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd then 1 else 0

lemma edgeAdjacencyMatrix_def [DecidableEq V] [Zero R] [One R] :
    edgeAdjacencyMatrix G R =
      Matrix.of fun d₁ d₂ ↦ if d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd then 1 else 0 := rfl

@[simp]
theorem edgeAdjacencyMatrix_apply [DecidableEq V] [Zero R] [One R] (d₁ d₂ : G.Dart) :
    edgeAdjacencyMatrix G R d₁ d₂ = if d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd then 1 else 0 := rfl

/-- The diagonal edge degree matrix `D(G)` indexed by `G.Dart`, with diagonal entry
`G.degree d.snd - 1` at dart `d`. -/
def edgeDegMatrix [Fintype V] [DecidableRel G.Adj] [DecidableEq V] [AddMonoidWithOne R] :
    Matrix G.Dart G.Dart R :=
  Matrix.diagonal fun d ↦ ((G.degree d.snd - 1 : ℕ) : R)

lemma edgeDegMatrix_def [Fintype V] [DecidableRel G.Adj] [DecidableEq V] [AddMonoidWithOne R] :
    edgeDegMatrix G R = Matrix.diagonal fun d ↦ ((G.degree d.snd - 1 : ℕ) : R) := rfl

@[simp]
theorem edgeDegMatrix_apply [Fintype V] [DecidableRel G.Adj] [DecidableEq V] [AddMonoidWithOne R]
    (d₁ d₂ : G.Dart) :
    edgeDegMatrix G R d₁ d₂ = if d₁ = d₂ then ((G.degree d₁.snd - 1 : ℕ) : R) else 0 := by
  simp [edgeDegMatrix_def, Matrix.diagonal_apply]

/-- The edge Laplacian matrix `N(G) = D(G) - M(G)` indexed by `G.Dart`. -/
def edgeLaplacianMatrix [Fintype V] [DecidableRel G.Adj] [DecidableEq V] [AddGroupWithOne R] :
    Matrix G.Dart G.Dart R :=
  edgeDegMatrix G R - edgeAdjacencyMatrix G R

lemma edgeLaplacianMatrix_def [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    [AddGroupWithOne R] :
    edgeLaplacianMatrix G R = edgeDegMatrix G R - edgeAdjacencyMatrix G R := rfl

@[simp]
theorem edgeLaplacianMatrix_apply [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    [AddGroupWithOne R] (d₁ d₂ : G.Dart) :
    edgeLaplacianMatrix G R d₁ d₂ =
      (if d₁ = d₂ then ((G.degree d₁.snd - 1 : ℕ) : R) else 0) -
        (if d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd then 1 else 0) := by
  simp [edgeLaplacianMatrix_def]

end CoreDefs

section CoreProperties

variable {V : Type*} (G : SimpleGraph V) (R : Type*)

theorem edgeAdjacencyMatrix_map {S : Type*} [DecidableEq V] [Zero R] [One R] [Zero S] [One S]
    (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    (edgeAdjacencyMatrix G R).map f = edgeAdjacencyMatrix G S := by
  ext d₁ d₂
  simp only [Matrix.map_apply, edgeAdjacencyMatrix_apply]
  split_ifs <;> simp [hf0, hf1]

theorem edgeDegMatrix_map {S : Type*} [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    [Ring R] [Ring S] (f : R →+* S) :
    (edgeDegMatrix G R).map f = edgeDegMatrix G S := by
  ext d₁ d₂
  simp only [Matrix.map_apply, edgeDegMatrix_apply]
  split_ifs <;> simp

theorem edgeLaplacianMatrix_map {S : Type*} [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    [Ring R] [Ring S] (f : R →+* S) :
    (edgeLaplacianMatrix G R).map f = edgeLaplacianMatrix G S := by
  ext d₁ d₂
  have hD := congrFun (congrFun (edgeDegMatrix_map G R f) d₁) d₂
  have hM := congrFun (congrFun (edgeAdjacencyMatrix_map G R f f.map_zero f.map_one) d₁) d₂
  simp only [Matrix.map_apply, edgeLaplacianMatrix_def, Matrix.sub_apply, f.map_sub] at hD hM ⊢
  rw [hD, hM]

theorem edgeAdjacencyMatrix_diag_eq_zero [DecidableEq V] [Zero R] [One R] (d : G.Dart) :
    edgeAdjacencyMatrix G R d d = 0 := by
  simp [edgeAdjacencyMatrix_apply, d.adj.ne.symm]

theorem edgeAdjacencyMatrix_symm_self [DecidableEq V] [Zero R] [One R] (d : G.Dart) :
    edgeAdjacencyMatrix G R d d.symm = 0 := by
  simp [edgeAdjacencyMatrix_apply]

theorem edgeAdjacencyMatrix_nonneg [DecidableEq V] [Semiring R] [PartialOrder R]
    [ZeroLEOneClass R] (d₁ d₂ : G.Dart) :
    (0 : R) ≤ edgeAdjacencyMatrix G R d₁ d₂ := by
  rw [edgeAdjacencyMatrix_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem edgeAdjacencyMatrix_mul_symm_eq_zero [DecidableEq V] [NonAssocSemiring R]
    (d₁ d₂ : G.Dart) :
    edgeAdjacencyMatrix G R d₁ d₂ * edgeAdjacencyMatrix G R d₂ d₁ = 0 := by
  rw [edgeAdjacencyMatrix_apply, edgeAdjacencyMatrix_apply]
  split_ifs with h1 h2
  · exact absurd h1.1 h2.2.symm
  all_goals simp

theorem edgeAdjacencyMatrix_outWeight [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    [Semiring R] (d : G.Dart) :
    (edgeAdjacencyMatrix G R).outWeight d = ((G.degree d.snd - 1 : ℕ) : R) := by
  classical
  rw [Matrix.outWeight_def]
  have hsum :
      (∑ d' : G.Dart, edgeAdjacencyMatrix G R d d') =
        (((Finset.univ : Finset G.Dart).filter
          fun d' ↦ d.snd = d'.fst ∧ d.fst ≠ d'.snd).card : R) := by
    simp only [edgeAdjacencyMatrix_apply, Finset.sum_boole]
  rw [hsum]
  congr 1
  have hcard :
      ((Finset.univ : Finset G.Dart).filter
          fun d' ↦ d.snd = d'.fst ∧ d.fst ≠ d'.snd).card =
        ((G.neighborFinset d.snd).erase d.fst).card := by
    refine Finset.card_bij
      (fun d' _ ↦ d'.snd)
      (fun d' hd' ↦ ?_)
      (fun d₁ hd₁ d₂ hd₂ h ↦ ?_)
      (fun w hw ↦ ?_)
    · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hd'
      exact Finset.mem_erase.mpr ⟨h2.symm, (G.mem_neighborFinset d.snd d'.snd).mpr (h1 ▸ d'.adj)⟩
    · obtain ⟨_, h1, _⟩ := Finset.mem_filter.mp hd₁
      obtain ⟨_, h2, _⟩ := Finset.mem_filter.mp hd₂
      exact Dart.ext _ _ (Prod.ext (h1.symm.trans h2) h)
    · obtain ⟨hne, hw⟩ := Finset.mem_erase.mp hw
      have hadj : G.Adj d.snd w := (G.mem_neighborFinset d.snd w).mp hw
      exact ⟨⟨(d.snd, w), hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hne.symm⟩, rfl⟩
  rw [hcard, Finset.card_erase_of_mem ((G.mem_neighborFinset d.snd d.fst).mpr d.adj.symm),
    SimpleGraph.card_neighborFinset_eq_degree]

theorem edgeAdjacencyMatrix_inWeight [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    [Semiring R] (d : G.Dart) :
    (edgeAdjacencyMatrix G R).inWeight d = ((G.degree d.fst - 1 : ℕ) : R) := by
  classical
  rw [Matrix.inWeight_def]
  have hsum :
      (∑ d' : G.Dart, edgeAdjacencyMatrix G R d' d) =
        (((Finset.univ : Finset G.Dart).filter
          fun d' ↦ d'.snd = d.fst ∧ d'.fst ≠ d.snd).card : R) := by
    simp only [edgeAdjacencyMatrix_apply, Finset.sum_boole]
  rw [hsum]
  congr 1
  have hcard :
      ((Finset.univ : Finset G.Dart).filter
          fun d' ↦ d'.snd = d.fst ∧ d'.fst ≠ d.snd).card =
        ((G.neighborFinset d.fst).erase d.snd).card := by
    refine Finset.card_bij
      (fun d' _ ↦ d'.fst)
      (fun d' hd' ↦ ?_)
      (fun d₁ hd₁ d₂ hd₂ h ↦ ?_)
      (fun w hw ↦ ?_)
    · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hd'
      exact Finset.mem_erase.mpr
        ⟨h2, (G.mem_neighborFinset d.fst d'.fst).mpr ((h1 ▸ d'.adj).symm)⟩
    · obtain ⟨_, h1, _⟩ := Finset.mem_filter.mp hd₁
      obtain ⟨_, h2, _⟩ := Finset.mem_filter.mp hd₂
      exact Dart.ext _ _ (Prod.ext h (h1.trans h2.symm))
    · obtain ⟨hne, hw⟩ := Finset.mem_erase.mp hw
      have hadj : G.Adj w d.fst := ((G.mem_neighborFinset d.fst w).mp hw).symm
      exact ⟨⟨(w, d.fst), hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hne⟩, rfl⟩
  rw [hcard, Finset.card_erase_of_mem ((G.mem_neighborFinset d.fst d.snd).mpr d.adj),
    SimpleGraph.card_neighborFinset_eq_degree]

theorem edgeDegMatrix_eq_diagonal_outWeight [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    [Ring R] :
    edgeDegMatrix G R = Matrix.diagonal (edgeAdjacencyMatrix G R).outWeight := by
  ext d₁ d₂
  by_cases h : d₁ = d₂
  · subst h; simp [edgeAdjacencyMatrix_outWeight]
  · simp [h]

theorem edgeLaplacianMatrix_eq_outLaplacian [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    [Ring R] :
    edgeLaplacianMatrix G R = (edgeAdjacencyMatrix G R).outLaplacian := by
  rw [edgeLaplacianMatrix_def, edgeDegMatrix_eq_diagonal_outWeight, Matrix.outLaplacian_def]

theorem edgeLaplacianMatrix_mulVec_one [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    [Ring R] :
    edgeLaplacianMatrix G R *ᵥ (fun _ ↦ (1 : R)) = 0 := by
  rw [edgeLaplacianMatrix_eq_outLaplacian]
  exact Matrix.outLaplacian_mulVec_const (edgeAdjacencyMatrix G R) 1

theorem vecMul_one_edgeLaplacianMatrix_of_isRegular [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] [Ring R] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    (fun _ ↦ (1 : R)) ᵥ* edgeLaplacianMatrix G R = 0 := by
  rw [edgeLaplacianMatrix_eq_outLaplacian]
  ext d
  rw [Matrix.vecMul_outLaplacian_apply, edgeAdjacencyMatrix_outWeight,
    edgeAdjacencyMatrix_inWeight, hreg.degree_eq d.snd, hreg.degree_eq d.fst, sub_self,
    Pi.zero_apply]

end CoreProperties

/-! ### 2. Orientation Block Decomposition and Regular Symmetries -/

section OrientationBlocks

variable {V : Type*} (G : SimpleGraph V) (o : Orientation G)

/-- Canonical bijection between `{d : G.Dart // d ∈ o} ⊕ {d : G.Dart // d ∈ o}` and `G.Dart`,
ordering the darts in `o` first followed by their reversals `d.symm`. -/
noncomputable def orientationDartEquiv :
    {d : G.Dart // d ∈ o} ⊕ {d : G.Dart // d ∈ o} ≃ G.Dart where
  toFun := Sum.elim Subtype.val (fun d ↦ d.1.symm)
  invFun d := by
    classical
    exact if h : d ∈ o then Sum.inl ⟨d, h⟩
      else Sum.inr ⟨d.symm, (o.symm_mem_iff_notMem d).mpr h⟩
  left_inv := by
    classical
    rintro (⟨d, hd⟩ | ⟨d, hd⟩)
    · simp [hd]
    · have hnot : d.symm ∉ o := (o.symm_notMem_iff_mem d).mpr hd
      simp [hnot]
  right_inv d := by
    classical
    by_cases h : d ∈ o <;> simp [h]

@[simp]
theorem orientationDartEquiv_inl (d : {d : G.Dart // d ∈ o}) :
    orientationDartEquiv G o (.inl d) = d.1 := rfl

@[simp]
theorem orientationDartEquiv_inr (d : {d : G.Dart // d ∈ o}) :
    orientationDartEquiv G o (.inr d) = d.1.symm := rfl

/-- Canonical bijection between undirected edges `G.edgeSet` and the oriented darts `{d // d ∈ o}`.
-/
noncomputable def edgeSetEquivOrientedDart : G.edgeSet ≃ {d : G.Dart // d ∈ o} :=
  (Equiv.ofBijective (fun d : {d : G.Dart // d ∈ o} ↦ (⟨d.1.edge, d.1.edge_mem⟩ : G.edgeSet))
    ⟨fun d₁ d₂ h ↦ by
      have hedge : d₁.1.edge = d₂.1.edge := congrArg Subtype.val h
      rcases dart_edge_eq_iff d₁.1 d₂.1 |>.mp hedge with heq | hsymm
      · exact Subtype.ext heq
      · exact absurd ((o.symm_mem_iff_notMem d₂.1).mp (hsymm ▸ d₁.2)) (not_not.mpr d₂.2),
    fun ⟨e, he⟩ ↦ by
      induction e with
      | _ u v =>
        let d : G.Dart := ⟨(u, v), he⟩
        by_cases hd : d ∈ o
        · exact ⟨⟨d, hd⟩, rfl⟩
        · exact ⟨⟨d.symm, (o.symm_mem_iff_notMem d).mpr hd⟩, Subtype.ext d.edge_symm⟩⟩).symm

@[simp]
theorem edgeSetEquivOrientedDart_symm_apply (d : {d : G.Dart // d ∈ o}) :
    (edgeSetEquivOrientedDart G o).symm d = ⟨d.1.edge, d.1.edge_mem⟩ := rfl

@[simp]
theorem edgeSetEquivOrientedDart_edge (e : G.edgeSet) :
    (edgeSetEquivOrientedDart G o e).1.edge = e.1 :=
  congrArg Subtype.val ((edgeSetEquivOrientedDart G o).symm_apply_apply e)

variable (R : Type*)

/-- The edge adjacency matrix reindexed by `orientationDartEquiv G o` into `2 × 2` blocks
`[[A_M, B_M], [C_M, D_M]]`. -/
noncomputable def edgeAdjacencyBlocks [DecidableEq V] [Zero R] [One R] :
    Matrix ({d : G.Dart // d ∈ o} ⊕ {d : G.Dart // d ∈ o})
      ({d : G.Dart // d ∈ o} ⊕ {d : G.Dart // d ∈ o}) R :=
  (edgeAdjacencyMatrix G R).submatrix (orientationDartEquiv G o) (orientationDartEquiv G o)

/-- The edge Laplacian matrix reindexed by `orientationDartEquiv G o` into `2 × 2` blocks
`[[P, Q], [R', S]]`. -/
noncomputable def edgeLaplacianBlocks [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    [AddGroupWithOne R] :
    Matrix ({d : G.Dart // d ∈ o} ⊕ {d : G.Dart // d ∈ o})
      ({d : G.Dart // d ∈ o} ⊕ {d : G.Dart // d ∈ o}) R :=
  (edgeLaplacianMatrix G R).submatrix (orientationDartEquiv G o) (orientationDartEquiv G o)

/-- The top-right block `Q` of `edgeLaplacianBlocks G o R` is symmetric. -/
theorem isSymm_edgeLaplacianBlock₁₂ [Fintype V] [DecidableRel G.Adj] [DecidableEq V] [Ring R] :
    (edgeLaplacianBlocks G o R).toBlocks₁₂.IsSymm := by
  ext d₁ d₂
  simp only [Matrix.transpose_apply, Matrix.toBlocks₁₂, Matrix.of_apply, edgeLaplacianBlocks,
    Matrix.submatrix_apply, orientationDartEquiv_inl, orientationDartEquiv_inr,
    edgeLaplacianMatrix_apply]
  have hne : d₁.1 ≠ d₂.1.symm := fun h ↦ ((o.symm_mem_iff_notMem d₂.1).mp (h ▸ d₁.2)) d₂.2
  have hne' : d₂.1 ≠ d₁.1.symm := fun h ↦ ((o.symm_mem_iff_notMem d₁.1).mp (h ▸ d₂.2)) d₁.2
  simp only [hne, hne', ↓reduceIte, zero_sub, neg_inj]
  by_cases h1 : d₂.1.snd = d₁.1.symm.fst ∧ d₂.1.fst ≠ d₁.1.symm.snd
  · have h2 : d₁.1.snd = d₂.1.symm.fst ∧ d₁.1.fst ≠ d₂.1.symm.snd := by
      simp only [Dart.fst_symm, dart_snd_symm] at h1 ⊢
      exact ⟨h1.1.symm, fun h ↦ h1.2 h.symm⟩
    rw [ite_eq_left h1, ite_eq_left h2]
  · have h2 : ¬ (d₁.1.snd = d₂.1.symm.fst ∧ d₁.1.fst ≠ d₂.1.symm.snd) := by
      simp only [Dart.fst_symm, dart_snd_symm] at h1 ⊢
      exact fun h ↦ h1 ⟨h.1.symm, fun hn ↦ h.2 hn.symm⟩
    rw [ite_eq_right h1, ite_eq_right h2]

/-- The bottom-left block `R` of `edgeLaplacianBlocks G o R` is symmetric. -/
theorem isSymm_edgeLaplacianBlock₂₁ [Fintype V] [DecidableRel G.Adj] [DecidableEq V] [Ring R] :
    (edgeLaplacianBlocks G o R).toBlocks₂₁.IsSymm := by
  ext d₁ d₂
  simp only [Matrix.transpose_apply, Matrix.toBlocks₂₁, Matrix.of_apply, edgeLaplacianBlocks,
    Matrix.submatrix_apply, orientationDartEquiv_inl, orientationDartEquiv_inr,
    edgeLaplacianMatrix_apply]
  have hne : d₁.1.symm ≠ d₂.1 := fun h ↦ ((o.symm_mem_iff_notMem d₁.1).mp (h ▸ d₂.2)) d₁.2
  have hne' : d₂.1.symm ≠ d₁.1 := fun h ↦ ((o.symm_mem_iff_notMem d₂.1).mp (h ▸ d₁.2)) d₂.2
  simp only [hne, hne', ↓reduceIte, zero_sub, neg_inj]
  by_cases h1 : d₂.1.symm.snd = d₁.1.fst ∧ d₂.1.symm.fst ≠ d₁.1.snd
  · have h2 : d₁.1.symm.snd = d₂.1.fst ∧ d₁.1.symm.fst ≠ d₂.1.snd := by
      simp only [Dart.fst_symm, dart_snd_symm] at h1 ⊢
      exact ⟨h1.1.symm, fun h ↦ h1.2 h.symm⟩
    rw [ite_eq_left h1, ite_eq_left h2]
  · have h2 : ¬ (d₁.1.symm.snd = d₂.1.fst ∧ d₁.1.symm.fst ≠ d₂.1.snd) := by
      simp only [Dart.fst_symm, dart_snd_symm] at h1 ⊢
      exact fun h ↦ h1 ⟨h.1.symm, fun hn ↦ h.2 hn.symm⟩
    rw [ite_eq_right h1, ite_eq_right h2]

/-- The dart-reversal involution matrix `J` on `G.Dart`, sending `d ↦ d.symm`. -/
def dartSwapMatrix [DecidableEq V] [Zero R] [One R] : Matrix G.Dart G.Dart R :=
  Matrix.of fun d₁ d₂ ↦ if d₁.symm = d₂ then 1 else 0

@[simp]
theorem dartSwapMatrix_apply [DecidableEq V] [Zero R] [One R] (d₁ d₂ : G.Dart) :
    dartSwapMatrix G R d₁ d₂ = if d₁.symm = d₂ then 1 else 0 := rfl

@[simp]
theorem dartSwapMatrix_mul_self [Fintype V] [DecidableRel G.Adj] [DecidableEq V] [Semiring R] :
    dartSwapMatrix G R * dartSwapMatrix G R = 1 := by
  ext d₁ d₂
  simp only [Matrix.mul_apply, dartSwapMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single d₁.symm]
  · simp [Dart.symm_symm]
  · intro d _ hd
    simp [hd.symm]
  · simp

theorem dartSwapMatrix_submatrix_orientation [DecidableEq V] [Zero R] [One R] :
    (dartSwapMatrix G R).submatrix (orientationDartEquiv G o) (orientationDartEquiv G o) =
      Matrix.fromBlocks 0 1 1 0 := by
  ext (d₁ | d₁) (d₂ | d₂) <;>
    simp only [Matrix.submatrix_apply, dartSwapMatrix_apply, orientationDartEquiv_inl,
      orientationDartEquiv_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply]
  · have hne : d₁.1.symm ≠ d₂.1 := fun h ↦ ((o.symm_mem_iff_notMem d₁.1).mp (h ▸ d₂.2)) d₁.2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  · have heq : (d₁.1.symm = d₂.1.symm) ↔ (d₁ = d₂) :=
      ⟨fun h ↦ Subtype.ext (Dart.symm_involutive.injective h),
       fun h ↦ congrArg (fun x : {d : G.Dart // d ∈ o} ↦ x.1.symm) h⟩
    simp only [heq]
  · have heq : (d₁.1.symm.symm = d₂.1) ↔ (d₁ = d₂) := by
      rw [Dart.symm_symm]; exact Subtype.ext_iff.symm
    simp only [heq]
  · have hne : d₁.1.symm.symm ≠ d₂.1.symm := by
      rw [Dart.symm_symm]
      exact fun h ↦ ((o.symm_mem_iff_notMem d₂.1).mp (h ▸ d₁.2)) d₂.2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]

theorem edgeAdjacencyMatrix_transpose_eq_conj [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    [Semiring R] :
    (edgeAdjacencyMatrix G R)ᵀ =
      dartSwapMatrix G R * edgeAdjacencyMatrix G R * dartSwapMatrix G R := by
  ext d₁ d₂
  simp only [Matrix.transpose_apply, Matrix.mul_apply, dartSwapMatrix_apply]
  rw [Finset.sum_eq_single d₂.symm]
  · rw [Finset.sum_eq_single d₁.symm]
    · simp only [↓reduceIte, one_mul, edgeAdjacencyMatrix_apply, Dart.fst_symm, dart_snd_symm]
      simp [eq_comm]
    · intro x _ hx
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx.symm, zero_mul]
    · simp
  · intro y _ hy
    have hy' : y.symm ≠ d₂ := fun h ↦ hy (by rw [← h, Dart.symm_symm])
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy', mul_zero]
  · simp

theorem edgeLaplacianMatrix_transpose_of_isRegular [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    [Ring R] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    (edgeLaplacianMatrix G R)ᵀ =
      dartSwapMatrix G R * edgeLaplacianMatrix G R * dartSwapMatrix G R := by
  have hdeg : (edgeDegMatrix G R)ᵀ =
      dartSwapMatrix G R * edgeDegMatrix G R * dartSwapMatrix G R := by
    ext d₁ d₂
    simp only [Matrix.transpose_apply, Matrix.mul_apply, dartSwapMatrix_apply]
    rw [Finset.sum_eq_single d₂.symm]
    · rw [Finset.sum_eq_single d₁.symm]
      · simp only [↓reduceIte, one_mul, edgeDegMatrix_apply]
        by_cases h : d₁ = d₂
        · subst h
          rw [ite_eq_left rfl, ite_eq_left rfl, hreg.degree_eq d₁.snd,
            hreg.degree_eq d₁.symm.snd]
          simp [Dart.symm_symm]
        · have h' : d₁.symm ≠ d₂.symm := fun hs ↦ h (Dart.symm_involutive.injective hs)
          rw [ite_eq_right (Ne.symm h), ite_eq_right h']
          exact (zero_mul _).symm
      · intro x _ hx
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx.symm, zero_mul]
      · simp
    · intro y _ hy
      have hy' : y.symm ≠ d₂ := fun h ↦ hy (by rw [← h, Dart.symm_symm])
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy', mul_zero]
    · simp
  simp only [edgeLaplacianMatrix_def, Matrix.transpose_sub, hdeg,
    edgeAdjacencyMatrix_transpose_eq_conj, Matrix.sub_mul, Matrix.mul_sub]

theorem edgeLaplacianBlock₁₁_eq_transpose_block₂₂ [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    [Ring R] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    (edgeLaplacianBlocks G o R).toBlocks₁₁ = (edgeLaplacianBlocks G o R).toBlocks₂₂ᵀ := by
  ext d₁ d₂
  simp only [Matrix.transpose_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply,
    edgeLaplacianBlocks, Matrix.submatrix_apply, orientationDartEquiv_inl, orientationDartEquiv_inr,
    edgeLaplacianMatrix_apply]
  have heq : (d₁.1 = d₂.1) ↔ (d₂.1.symm = d₁.1.symm) :=
    ⟨fun h ↦ by rw [h], fun h ↦ (Dart.symm_involutive.injective h).symm⟩
  by_cases h : d₁.1 = d₂.1
  · have h' : d₂.1.symm = d₁.1.symm := heq.mp h
    have hdiag1 : ¬ (d₁.1.snd = d₂.1.fst ∧ d₁.1.fst ≠ d₂.1.snd) := by
      rw [h]; exact fun hs ↦ d₂.1.adj.ne hs.1.symm
    have hdiag2 : ¬ (d₂.1.symm.snd = d₁.1.symm.fst ∧ d₂.1.symm.fst ≠ d₁.1.symm.snd) := by
      rw [h']; exact fun hs ↦ d₁.1.symm.adj.ne hs.1.symm
    rw [ite_eq_left h, ite_eq_left h', ite_eq_right hdiag1, ite_eq_right hdiag2,
      dart_snd_symm, hreg.degree_eq d₁.1.snd, hreg.degree_eq d₂.1.fst]
  · have h' : d₂.1.symm ≠ d₁.1.symm := fun hs ↦ h (heq.mpr hs)
    rw [ite_eq_right h, ite_eq_right h', zero_sub, zero_sub, neg_inj]
    by_cases h1 : d₁.1.snd = d₂.1.fst ∧ d₁.1.fst ≠ d₂.1.snd
    · have h2 : d₂.1.symm.snd = d₁.1.symm.fst ∧ d₂.1.symm.fst ≠ d₁.1.symm.snd := by
        simp only [Dart.fst_symm, dart_snd_symm]
        exact ⟨h1.1.symm, fun hn ↦ h1.2 hn.symm⟩
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h2 : ¬ (d₂.1.symm.snd = d₁.1.symm.fst ∧ d₂.1.symm.fst ≠ d₁.1.symm.snd) := by
        simp only [Dart.fst_symm, dart_snd_symm]
        exact fun hn ↦ h1 ⟨hn.1.symm, fun he' ↦ hn.2 he'.symm⟩
      rw [ite_eq_right h1, ite_eq_right h2]

end OrientationBlocks

/-! ### 3. Equal Cofactors for Regular Graphs (Bapat Lemma 4.2) -/

section EqualCofactors

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

private theorem cofactor_eq_of_mulVec_one_eq_zero {A : Matrix n n R}
    (hrow : A *ᵥ (fun _ ↦ (1 : R)) = 0) (i j₁ j₂ : n) :
    A.cofactor i j₁ = A.cofactor i j₂ := by
  have hB : (A.updateRow i (Pi.single j₁ 1 - Pi.single j₂ 1)) *ᵥ (fun _ ↦ (1 : R)) = 0 := by
    ext r
    by_cases hr : r = i
    · subst hr
      simp [Matrix.mulVec, dotProduct, Matrix.updateRow_self]
    · simpa [Matrix.mulVec, dotProduct, Matrix.updateRow_ne hr] using congrFun hrow r
  have hdet0 : (A.updateRow i (Pi.single j₁ 1 - Pi.single j₂ 1)).det = 0 :=
    Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hB (i := j₁) (by simp)
  have hdiff : A.cofactor i j₁ - A.cofactor i j₂ = 0 := by
    have h1 : A.cofactor i j₁ = Matrix.cramer Aᵀ (Pi.single j₁ 1) i := by
      rw [Matrix.cofactor_apply, Matrix.adjugate_apply, Matrix.cramer_transpose_apply]
    have h2 : A.cofactor i j₂ = Matrix.cramer Aᵀ (Pi.single j₂ 1) i := by
      rw [Matrix.cofactor_apply, Matrix.adjugate_apply, Matrix.cramer_transpose_apply]
    rw [h1, h2, ← Pi.sub_apply, ← LinearMap.map_sub, Matrix.cramer_transpose_apply]
    exact hdet0
  exact sub_eq_zero.mp hdiff

/-- **Bapat's equal-cofactor lemma**: if a square matrix `A` over a commutative ring has all row
sums and all column sums equal to zero, then all cofactors of `A` are equal. -/
theorem cofactor_eq_of_mulVec_one_vecMul_one {A : Matrix n n R}
    (hrow : A *ᵥ (fun _ ↦ (1 : R)) = 0) (hcol : (fun _ ↦ (1 : R)) ᵥ* A = 0)
    (i₁ j₁ i₂ j₂ : n) :
    A.cofactor i₁ j₁ = A.cofactor i₂ j₂ := by
  have hrowT : Aᵀ *ᵥ (fun _ ↦ (1 : R)) = 0 := by
    rw [Matrix.mulVec_transpose]
    exact hcol
  have hc1 : A.cofactor i₁ j₁ = A.cofactor i₁ j₂ :=
    cofactor_eq_of_mulVec_one_eq_zero hrow i₁ j₁ j₂
  have hc2 : A.cofactor i₁ j₂ = A.cofactor i₂ j₂ := by
    have hT := cofactor_eq_of_mulVec_one_eq_zero hrowT j₂ i₁ i₂
    simpa only [Matrix.cofactor_transpose, Matrix.transpose_apply] using hT
  exact hc1.trans hc2

end EqualCofactors

/-- For a `k`-regular finite graph, all cofactors of the edge Laplacian matrix `N` are equal. -/
theorem cofactor_edgeLaplacianMatrix_eq_of_isRegular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (d₁ d₂ d₃ d₄ : G.Dart) :
    (edgeLaplacianMatrix G R).cofactor d₁ d₂ = (edgeLaplacianMatrix G R).cofactor d₃ d₄ :=
  cofactor_eq_of_mulVec_one_vecMul_one
    (edgeLaplacianMatrix_mulVec_one G R)
    (vecMul_one_edgeLaplacianMatrix_of_isRegular G R hreg)
    d₁ d₂ d₃ d₄

/-! ### 4. Sum of Blocks Equals Line Graph Matrices -/

section LineGraphSum

variable {V : Type*} (G : SimpleGraph V) (o : Orientation G) (R : Type*)

private theorem degree_lineGraph_of_dart [Fintype V] [DecidableRel G.Adj]
    [Fintype G.edgeSet] [DecidableRel G.lineGraph.Adj] (d : G.Dart) :
    G.lineGraph.degree ⟨d.edge, d.edge_mem⟩ =
      (G.degree d.fst - 1) + (G.degree d.snd - 1) := by
  classical
  let e₀ : G.edgeSet := ⟨d.edge, d.edge_mem⟩
  have he₀ : ∀ v : V, v ∈ e₀.1 ↔ v = d.fst ∨ v = d.snd := fun v ↦ by
    dsimp [e₀]; rw [show d.edge = s(d.fst, d.snd) from rfl, Sym2.mem_iff]
  have hcard1 : ((G.neighborFinset d.fst).erase d.snd).card = G.degree d.fst - 1 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset d.fst d.snd).mpr d.adj),
      SimpleGraph.card_neighborFinset_eq_degree]
  have hcard2 : ((G.neighborFinset d.snd).erase d.fst).card = G.degree d.snd - 1 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset d.snd d.fst).mpr d.adj.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
  let S₁ : Finset G.edgeSet :=
    ((G.neighborFinset d.fst).erase d.snd).attach.map
      ⟨fun x ↦ ⟨s(d.fst, x.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset d.fst x.1).mp
        (Finset.mem_erase.mp x.2).2)⟩, fun ⟨x, hx⟩ ⟨y, _⟩ hxy ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val hxy) with ⟨_, h⟩ | ⟨_, h2⟩
        · exact Subtype.ext h
        · exact absurd h2 ((G.mem_neighborFinset d.fst x).mp (Finset.mem_erase.mp hx).2).ne'⟩
  let S₂ : Finset G.edgeSet :=
    ((G.neighborFinset d.snd).erase d.fst).attach.map
      ⟨fun y ↦ ⟨s(d.snd, y.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset d.snd y.1).mp
        (Finset.mem_erase.mp y.2).2)⟩, fun ⟨x, hx⟩ ⟨y, _⟩ hxy ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val hxy) with ⟨_, h⟩ | ⟨_, h2⟩
        · exact Subtype.ext h
        · exact absurd h2 ((G.mem_neighborFinset d.snd x).mp (Finset.mem_erase.mp hx).2).ne'⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    rintro e he₁ he₂
    simp only [S₁, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at he₁
    simp only [S₂, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at he₂
    obtain ⟨x, _, rfl⟩ := he₁
    obtain ⟨y, hy, hxy⟩ := he₂
    rcases Sym2.eq_iff.mp (congrArg Subtype.val hxy) with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact d.adj.ne h1.symm
    · exact (Finset.mem_erase.mp hy).1 h2
  have hnb : G.lineGraph.neighborFinset e₀ = S₁ ∪ S₂ := by
    ext e
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.lineGraph_adj_iff_exists, Finset.mem_union]
    constructor
    · rintro ⟨hne, v, hv₁, hv₂⟩
      rcases e with ⟨⟨a, b⟩, hab⟩
      have hab' : G.Adj a b := hab
      have hv2' : v = a ∨ v = b := by simpa [Sym2.mem_iff] using hv₂
      rcases (he₀ v).mp hv₁ with rfl | rfl <;> rcases hv2' with rfl | rfl
      · refine Or.inl ?_
        simp only [S₁, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
        refine ⟨b, Finset.mem_erase.mpr ⟨fun hbf ↦ hne (Subtype.ext ?_),
          (G.mem_neighborFinset _ _).mpr hab'⟩, rfl⟩
        dsimp only [e₀]; rw [hbf]; rfl
      · refine Or.inl ?_
        simp only [S₁, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
        refine ⟨a, Finset.mem_erase.mpr ⟨fun haf ↦ hne (Subtype.ext ?_),
          (G.mem_neighborFinset _ _).mpr hab'.symm⟩, Subtype.ext Sym2.eq_swap⟩
        dsimp only [e₀]; rw [haf]; exact Sym2.eq_swap
      · refine Or.inr ?_
        simp only [S₂, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
        refine ⟨b, Finset.mem_erase.mpr ⟨fun hbf ↦ hne (Subtype.ext ?_),
          (G.mem_neighborFinset _ _).mpr hab'⟩, rfl⟩
        dsimp only [e₀]; rw [hbf]; exact Sym2.eq_swap
      · refine Or.inr ?_
        simp only [S₂, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
        refine ⟨a, Finset.mem_erase.mpr ⟨fun haf ↦ hne (Subtype.ext ?_),
          (G.mem_neighborFinset _ _).mpr hab'.symm⟩, Subtype.ext Sym2.eq_swap⟩
        dsimp only [e₀]; rw [haf]; rfl
    · rintro (he | he)
      · simp only [S₁, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at he
        obtain ⟨x, hx, rfl⟩ := he
        refine ⟨fun h ↦ (Finset.mem_erase.mp hx).1 ?_, d.fst, (he₀ _).mpr (.inl rfl),
          Sym2.mem_mk_left _ _⟩
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2.symm
        · exact absurd h2.symm d.adj.ne
      · simp only [S₂, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at he
        obtain ⟨y, hy, rfl⟩ := he
        refine ⟨fun h ↦ (Finset.mem_erase.mp hy).1 ?_, d.snd, (he₀ _).mpr (.inr rfl),
          Sym2.mem_mk_left _ _⟩
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 d.adj.ne
        · exact h1.symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_union_of_disjoint hdisj]
  simp only [S₁, S₂, Finset.card_map, Finset.card_attach, hcard1, hcard2]

private theorem sum_edgeAdjacency_four_eq_one {V' R' : Type*} {G' : SimpleGraph V'}
    [DecidableEq V'] [CommRing R'] (d₁ d₂ : G'.Dart) (hne : d₁.edge ≠ d₂.edge)
    (hex : ∃ v, v ∈ d₁.edge ∧ v ∈ d₂.edge) :
    edgeAdjacencyMatrix G' R' d₁ d₂ + edgeAdjacencyMatrix G' R' d₁ d₂.symm +
        edgeAdjacencyMatrix G' R' d₁.symm d₂ + edgeAdjacencyMatrix G' R' d₁.symm d₂.symm = 1 := by
  have h12 : d₁.edge = s(d₁.fst, d₁.snd) := rfl
  have h22 : d₂.edge = s(d₂.fst, d₂.snd) := rfl
  have hneq1 : ¬ (d₁.snd = d₂.fst ∧ d₁.fst = d₂.snd) := fun ⟨h1, h2⟩ ↦
    hne (by rw [h12, h22, h1, h2, Sym2.eq_swap])
  have hneq2 : ¬ (d₁.snd = d₂.snd ∧ d₁.fst = d₂.fst) := fun ⟨h1, h2⟩ ↦
    hne (by rw [h12, h22, h1, h2])
  obtain ⟨v, hv1, hv2⟩ := hex
  rw [h12, Sym2.mem_iff] at hv1
  rw [h22, Sym2.mem_iff] at hv2
  simp only [edgeAdjacencyMatrix_apply]
  rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
  · rw [ite_eq_right (fun hs ↦ d₁.adj.ne (h.trans hs.1.symm)),
      ite_eq_right (fun hs ↦ by
        rw [Dart.fst_symm] at hs; exact hneq2 ⟨hs.1, h⟩),
      ite_eq_left (by
        rw [dart_snd_symm, Dart.fst_symm]
        exact ⟨h, fun hs ↦ hneq2 ⟨hs, h⟩⟩),
      ite_eq_right (fun hs ↦ by
        rw [dart_snd_symm, Dart.fst_symm] at hs
        exact d₂.adj.ne (h.symm.trans hs.1))]
    ring
  · rw [ite_eq_right (fun hs ↦ hneq1 ⟨hs.1, h⟩),
      ite_eq_right (fun hs ↦ by
        rw [Dart.fst_symm] at hs; exact d₁.adj.ne (h.trans hs.1.symm)),
      ite_eq_right (fun hs ↦ by
        rw [dart_snd_symm] at hs; exact d₂.adj.ne (hs.1.symm.trans h)),
      ite_eq_left (by
        rw [dart_snd_symm, Dart.fst_symm]
        exact ⟨h, fun hs ↦ hneq1 ⟨hs, h⟩⟩)]
    ring
  · rw [ite_eq_left ⟨h, fun hs ↦ hneq1 ⟨h, hs⟩⟩,
      ite_eq_right (fun hs ↦ by
        rw [Dart.fst_symm] at hs; exact d₂.adj.ne (h.symm.trans hs.1)),
      ite_eq_right (fun hs ↦ by
        rw [dart_snd_symm] at hs; exact d₁.adj.ne (hs.1.trans h.symm)),
      ite_eq_right (fun hs ↦ by
        rw [dart_snd_symm, Dart.fst_symm] at hs; exact hneq1 ⟨h, hs.1⟩)]
    ring
  · rw [ite_eq_right (fun hs ↦ d₂.adj.ne (hs.1.symm.trans h)),
      ite_eq_left (by
        rw [Dart.fst_symm, dart_snd_symm]
        exact ⟨h, fun hs ↦ hneq2 ⟨h, hs⟩⟩),
      ite_eq_right (fun hs ↦ by
        rw [dart_snd_symm] at hs; exact hneq2 ⟨h, hs.1⟩),
      ite_eq_right (fun hs ↦ by
        rw [dart_snd_symm, Dart.fst_symm] at hs; exact d₁.adj.ne (hs.1.trans h.symm))]
    ring

private theorem sum_edgeAdjacency_four_eq_zero {V' R' : Type*} {G' : SimpleGraph V'}
    [DecidableEq V'] [CommRing R'] (d₁ d₂ : G'.Dart)
    (hnex : ¬ ∃ v, v ∈ d₁.edge ∧ v ∈ d₂.edge) :
    edgeAdjacencyMatrix G' R' d₁ d₂ + edgeAdjacencyMatrix G' R' d₁ d₂.symm +
        edgeAdjacencyMatrix G' R' d₁.symm d₂ + edgeAdjacencyMatrix G' R' d₁.symm d₂.symm = 0 := by
  have h12 : d₁.edge = s(d₁.fst, d₁.snd) := rfl
  have h22 : d₂.edge = s(d₂.fst, d₂.snd) := rfl
  have hc1 : ¬ (d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd) := fun h ↦
    hnex ⟨d₁.snd, h12 ▸ Sym2.mem_mk_right _ _, by rw [h22, ← h.1]; exact Sym2.mem_mk_left _ _⟩
  have hc2 : ¬ (d₁.snd = d₂.symm.fst ∧ d₁.fst ≠ d₂.symm.snd) := fun h ↦
    hnex ⟨d₁.snd, h12 ▸ Sym2.mem_mk_right _ _, by
      rw [h22, ← Dart.fst_symm d₂, ← h.1]; exact Sym2.mem_mk_right _ _⟩
  have hc3 : ¬ (d₁.symm.snd = d₂.fst ∧ d₁.symm.fst ≠ d₂.snd) := fun h ↦
    hnex ⟨d₁.fst, h12 ▸ Sym2.mem_mk_left _ _, by
      rw [h22, ← dart_snd_symm d₁, ← h.1]; exact Sym2.mem_mk_left _ _⟩
  have hc4 : ¬ (d₁.symm.snd = d₂.symm.fst ∧ d₁.symm.fst ≠ d₂.symm.snd) := fun h ↦
    hnex ⟨d₁.fst, h12 ▸ Sym2.mem_mk_left _ _, by
      rw [h22, ← Dart.fst_symm d₂, ← dart_snd_symm d₁, ← h.1]; exact Sym2.mem_mk_right _ _⟩
  simp only [edgeAdjacencyMatrix_apply]
  rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, ite_eq_right hc4]
  ring

/-- The sum of the four blocks `A_M + B_M + C_M + D_M` of `edgeAdjacencyBlocks` equals the
adjacency matrix of `G.lineGraph` (transported along `edgeSetEquivOrientedDart G o`). -/
theorem sum_edgeAdjacencyBlocks_eq_adjMatrix_lineGraph [DecidableEq V]
    [DecidableRel G.lineGraph.Adj] [CommRing R] :
    let B := edgeAdjacencyBlocks G o R
    (B.toBlocks₁₁ + B.toBlocks₁₂ + B.toBlocks₂₁ + B.toBlocks₂₂).submatrix
        (edgeSetEquivOrientedDart G o) (edgeSetEquivOrientedDart G o) =
      G.lineGraph.adjMatrix R := by
  classical
  ext e₁ e₂
  set d₁ := (edgeSetEquivOrientedDart G o e₁).1
  set d₂ := (edgeSetEquivOrientedDart G o e₂).1
  have hd₁ : d₁.edge = e₁.1 := edgeSetEquivOrientedDart_edge G o e₁
  have hd₂ : d₂.edge = e₂.1 := edgeSetEquivOrientedDart_edge G o e₂
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
    Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.of_apply, edgeAdjacencyBlocks,
    orientationDartEquiv_inl, orientationDartEquiv_inr, SimpleGraph.adjMatrix_apply,
    SimpleGraph.lineGraph_adj_iff_exists]
  by_cases he : e₁ = e₂
  · subst he
    simp
  · have hne : d₁.edge ≠ d₂.edge := fun h ↦ he (Subtype.ext (hd₁.symm.trans (h.trans hd₂)))
    by_cases hex : ∃ v, v ∈ e₁.1 ∧ v ∈ e₂.1
    · have hex' : ∃ v, v ∈ d₁.edge ∧ v ∈ d₂.edge := by rwa [hd₁, hd₂]
      rw [sum_edgeAdjacency_four_eq_one d₁ d₂ hne hex', ite_eq_left ⟨he, hex⟩]
    · have hnex : ¬ ∃ v, v ∈ d₁.edge ∧ v ∈ d₂.edge := by rwa [hd₁, hd₂]
      rw [sum_edgeAdjacency_four_eq_zero d₁ d₂ hnex, ite_eq_right (fun h ↦ hex h.2)]

/-- The sum `P + Q + R + S` of the four blocks of `edgeLaplacianBlocks` equals the Laplacian matrix
of the line graph `G.lineGraph` (transported along `edgeSetEquivOrientedDart G o`). -/
theorem sum_edgeLaplacianBlocks_eq_lapMatrix_lineGraph [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] [Fintype G.edgeSet] [DecidableEq G.edgeSet] [DecidableRel G.lineGraph.Adj]
    [CommRing R] :
    let N₀ := edgeLaplacianBlocks G o R
    (N₀.toBlocks₁₁ + N₀.toBlocks₁₂ + N₀.toBlocks₂₁ + N₀.toBlocks₂₂).submatrix
        (edgeSetEquivOrientedDart G o) (edgeSetEquivOrientedDart G o) =
      G.lineGraph.lapMatrix R := by
  classical
  have hD :
      let D₀ := (edgeDegMatrix G R).submatrix
        (orientationDartEquiv G o) (orientationDartEquiv G o)
      (D₀.toBlocks₁₁ + D₀.toBlocks₁₂ + D₀.toBlocks₂₁ + D₀.toBlocks₂₂).submatrix
          (edgeSetEquivOrientedDart G o) (edgeSetEquivOrientedDart G o) =
        G.lineGraph.degMatrix R := by
    ext e₁ e₂
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.of_apply, orientationDartEquiv_inl,
      orientationDartEquiv_inr, edgeDegMatrix_apply, dart_snd_symm, SimpleGraph.degMatrix,
      Matrix.diagonal_apply]
    have hne : ∀ a b : {d : G.Dart // d ∈ o}, a.1 ≠ b.1.symm := fun a b h ↦
      ((o.symm_mem_iff_notMem b.1).mp (h ▸ a.2)) b.2
    have hne' : ∀ a b : {d : G.Dart // d ∈ o}, a.1.symm ≠ b.1 := fun a b h ↦
      ((o.symm_mem_iff_notMem a.1).mp (h ▸ b.2)) a.2
    have heq_symm : ∀ a b : {d : G.Dart // d ∈ o}, (a.1.symm = b.1.symm) ↔ (a.1 = b.1) :=
      fun a b ↦ ⟨fun h ↦ Dart.symm_involutive.injective h, fun h ↦ by rw [h]⟩
    by_cases h : e₁ = e₂
    · subst h
      simp only [↓reduceIte, hne, hne', add_zero]
      have hdeg := degree_lineGraph_of_dart G (edgeSetEquivOrientedDart G o e₁).1
      have hedge : (⟨(edgeSetEquivOrientedDart G o e₁).1.edge,
          (edgeSetEquivOrientedDart G o e₁).1.edge_mem⟩ : G.edgeSet) = e₁ :=
        Subtype.ext (edgeSetEquivOrientedDart_edge G o e₁)
      rw [hedge] at hdeg
      rw [hdeg, Nat.cast_add]
      exact add_comm _ _
    · have hdne : (edgeSetEquivOrientedDart G o e₁).1 ≠ (edgeSetEquivOrientedDart G o e₂).1 :=
        fun hs ↦ h ((edgeSetEquivOrientedDart G o).injective (Subtype.ext hs))
      simp [h, hdne, hne, hne', heq_symm]
  have hsplit :
      (edgeLaplacianBlocks G o R).toBlocks₁₁ + (edgeLaplacianBlocks G o R).toBlocks₁₂ +
          (edgeLaplacianBlocks G o R).toBlocks₂₁ + (edgeLaplacianBlocks G o R).toBlocks₂₂ =
        (((edgeDegMatrix G R).submatrix (orientationDartEquiv G o)
            (orientationDartEquiv G o)).toBlocks₁₁ +
          ((edgeDegMatrix G R).submatrix (orientationDartEquiv G o)
            (orientationDartEquiv G o)).toBlocks₁₂ +
          ((edgeDegMatrix G R).submatrix (orientationDartEquiv G o)
            (orientationDartEquiv G o)).toBlocks₂₁ +
          ((edgeDegMatrix G R).submatrix (orientationDartEquiv G o)
            (orientationDartEquiv G o)).toBlocks₂₂) -
        ((edgeAdjacencyBlocks G o R).toBlocks₁₁ + (edgeAdjacencyBlocks G o R).toBlocks₁₂ +
          (edgeAdjacencyBlocks G o R).toBlocks₂₁ + (edgeAdjacencyBlocks G o R).toBlocks₂₂) := by
    ext d₁ d₂
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.of_apply, edgeLaplacianBlocks,
      edgeAdjacencyBlocks, Matrix.submatrix_apply, edgeLaplacianMatrix_def]
    ring
  dsimp only
  rw [SimpleGraph.lapMatrix, ← hD, ← sum_edgeAdjacencyBlocks_eq_adjMatrix_lineGraph G o R, hsplit]
  rfl

end LineGraphSum

/-! ### 5. Graph Isomorphism Invariance -/

section IsoInvariance

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (R : Type*)

/-- A graph isomorphism `e : G ≃g H` induces a bijection `G.Dart ≃ H.Dart`. -/
def isoDartEquiv (e : G ≃g H) : G.Dart ≃ H.Dart where
  toFun d := ⟨(e d.fst, e d.snd), e.map_rel_iff.mpr d.adj⟩
  invFun d := ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_rel_iff.mpr d.adj⟩
  left_inv d := Dart.ext _ _ (Prod.ext (e.symm_apply_apply d.fst) (e.symm_apply_apply d.snd))
  right_inv d := Dart.ext _ _ (Prod.ext (e.apply_symm_apply d.fst) (e.apply_symm_apply d.snd))

@[simp]
theorem isoDartEquiv_apply_fst (e : G ≃g H) (d : G.Dart) :
    (isoDartEquiv e d).fst = e d.fst := rfl

@[simp]
theorem isoDartEquiv_apply_snd (e : G ≃g H) (d : G.Dart) :
    (isoDartEquiv e d).snd = e d.snd := rfl

theorem edgeAdjacencyMatrix_submatrix_isoDartEquiv [DecidableEq V] [DecidableEq W]
    [Zero R] [One R] (e : G ≃g H) :
    (edgeAdjacencyMatrix H R).submatrix (isoDartEquiv e) (isoDartEquiv e) =
      edgeAdjacencyMatrix G R := by
  ext d₁ d₂
  simp only [Matrix.submatrix_apply, edgeAdjacencyMatrix_apply, isoDartEquiv_apply_fst,
    isoDartEquiv_apply_snd, e.injective.eq_iff, ne_eq]

theorem edgeDegMatrix_submatrix_isoDartEquiv [Fintype V] [Fintype W] [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableEq V] [DecidableEq W] [AddMonoidWithOne R] (e : G ≃g H) :
    (edgeDegMatrix H R).submatrix (isoDartEquiv e) (isoDartEquiv e) = edgeDegMatrix G R := by
  ext d₁ d₂
  simp only [Matrix.submatrix_apply, edgeDegMatrix_apply, isoDartEquiv_apply_snd,
    (isoDartEquiv e).injective.eq_iff]
  by_cases h : d₁ = d₂
  · subst h
    simp only [↓reduceIte]
    exact congrArg (fun k : ℕ ↦ ((k - 1 : ℕ) : R)) (e.degree_eq d₁.snd)
  · simp [h]

theorem edgeLaplacianMatrix_submatrix_isoDartEquiv [Fintype V] [Fintype W] [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableEq V] [DecidableEq W] [AddGroupWithOne R] (e : G ≃g H) :
    (edgeLaplacianMatrix H R).submatrix (isoDartEquiv e) (isoDartEquiv e) =
      edgeLaplacianMatrix G R := by
  ext d₁ d₂
  have hD := congrFun (congrFun (edgeDegMatrix_submatrix_isoDartEquiv R e) d₁) d₂
  have hM := congrFun (congrFun (edgeAdjacencyMatrix_submatrix_isoDartEquiv R e) d₁) d₂
  simp only [Matrix.submatrix_apply, edgeLaplacianMatrix_def, Matrix.sub_apply] at hD hM ⊢
  rw [hD, hM]

theorem edgeAdjacencyMatrix_charpoly_iso [Fintype V] [Fintype W] [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableEq V] [DecidableEq W] [CommRing R] (e : G ≃g H) :
    (edgeAdjacencyMatrix G R).charpoly = (edgeAdjacencyMatrix H R).charpoly := by
  rw [← edgeAdjacencyMatrix_submatrix_isoDartEquiv R e]
  change (Matrix.reindex (isoDartEquiv e).symm (isoDartEquiv e).symm
    (edgeAdjacencyMatrix H R)).charpoly = _
  exact Matrix.charpoly_reindex (isoDartEquiv e).symm (edgeAdjacencyMatrix H R)

theorem edgeDegMatrix_charpoly_iso [Fintype V] [Fintype W] [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableEq V] [DecidableEq W] [CommRing R] (e : G ≃g H) :
    (edgeDegMatrix G R).charpoly = (edgeDegMatrix H R).charpoly := by
  rw [← edgeDegMatrix_submatrix_isoDartEquiv R e]
  change (Matrix.reindex (isoDartEquiv e).symm (isoDartEquiv e).symm
    (edgeDegMatrix H R)).charpoly = _
  exact Matrix.charpoly_reindex (isoDartEquiv e).symm (edgeDegMatrix H R)

theorem edgeLaplacianMatrix_charpoly_iso [Fintype V] [Fintype W] [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableEq V] [DecidableEq W] [CommRing R] (e : G ≃g H) :
    (edgeLaplacianMatrix G R).charpoly = (edgeLaplacianMatrix H R).charpoly := by
  rw [← edgeLaplacianMatrix_submatrix_isoDartEquiv R e]
  change (Matrix.reindex (isoDartEquiv e).symm (isoDartEquiv e).symm
    (edgeLaplacianMatrix H R)).charpoly = _
  exact Matrix.charpoly_reindex (isoDartEquiv e).symm (edgeLaplacianMatrix H R)

end IsoInvariance

end Papers.arxiv_2309_15841
