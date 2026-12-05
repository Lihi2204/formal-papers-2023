module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine Babecki, Stefan Steinerberger,
   Rekha R. Thomas, "Spectrahedral Geometry of Graph Sparsifiers", arXiv:2306.06204v1,
   https://arxiv.org/abs/2306.06204v1, DOI: https://doi.org/10.1137/23m1610069. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Algebra.Order.Star.Real

/-!
# Positively Weighted Graph Laplacians, Reconstruction, and Quadratic Forms

This module develops the foundational weighted graph Laplacian API for positively weighted simple
graphs in `Papers.«arxiv-2306.06204»` under standard Lean axioms:

1. Positively weighted simple graphs (`IsPosEdgeWeight`), canonical unit and restricted edge
   weights (`unitEdgeWeight`, `restrictEdgeWeight`), and unique reconstruction of a subgraph and
   its positive edge weights from its Laplacian matrix (`graphOfLaplacian`, `weightOfLaplacian`,
   `eq_and_eq_of_weightedLapMatrix_eq`, `exists_le_isPosEdgeWeight_weightedLapMatrix_eq_iff`).
2. The weighted Laplacian quadratic form (`weightedQuadForm`), edge-difference sum-of-squares
   identity (`weightedQuadForm_eq_half_sum`), positive semidefiniteness, and kernel
   characterization of graph connectivity (`weightedLapMatrix_mulVec_eq_zero_iff_exists_const`,
   `IsPosEdgeWeight.connected_iff_ker_eq_const`).

## Main declarations

- `IsPosEdgeWeight`, `unitEdgeWeight`, `restrictEdgeWeight`
- `graphOfLaplacian`, `weightOfLaplacian`, `eq_and_eq_of_weightedLapMatrix_eq`,
  `exists_le_isPosEdgeWeight_weightedLapMatrix_eq_iff`
- `weightedQuadForm`, `weightedQuadForm_eq_half_sum`,
  `weightedLapMatrix_mulVec_eq_zero_iff_exists_const`,
  `IsPosEdgeWeight.connected_iff_ker_eq_const`

## Source correspondence

`main.tex` (`arXiv:2306.06204`):
- Standing weighted Laplacian, subgraph reconstruction, quadratic form, and connectivity conventions
  (§1.1–§1.2, `main.tex:77–93, 119–173, 211–213`): `IsPosEdgeWeight`, `unitEdgeWeight`,
  `restrictEdgeWeight`, `graphOfLaplacian`, `weightOfLaplacian`,
  `exists_le_isPosEdgeWeight_weightedLapMatrix_eq_iff`, `weightedQuadForm`,
  `weightedQuadForm_eq_half_sum`, `IsPosEdgeWeight.connected_iff_ker_eq_const`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06204

open Matrix SimpleGraph
open scoped BigOperators Matrix

/-! ### Positively Weighted Simple Graphs and Laplacian Reconstruction -/

section EdgeWeights
variable {V : Type*}

/-- Predicate that `w : V → V → ℝ` is a symmetric positive edge-weight function supported
precisely on the edges of `G`. -/
def IsPosEdgeWeight (G : SimpleGraph V) (w : V → V → ℝ) : Prop :=
  (∀ u v, w u v = w v u) ∧ (∀ u v, G.Adj u v → 0 < w u v) ∧ (∀ u v, ¬G.Adj u v → w u v = 0)

/-- Definitional expansion of `IsPosEdgeWeight`. -/
theorem isPosEdgeWeight_def (G : SimpleGraph V) (w : V → V → ℝ) :
    IsPosEdgeWeight G w = ((∀ u v, w u v = w v u) ∧
      (∀ u v, G.Adj u v → 0 < w u v) ∧ (∀ u v, ¬G.Adj u v → w u v = 0)) := rfl

@[simp, grind =] theorem isPosEdgeWeight_iff (G : SimpleGraph V) (w : V → V → ℝ) :
    IsPosEdgeWeight G w ↔ (∀ u v, w u v = w v u) ∧
      (∀ u v, G.Adj u v → 0 < w u v) ∧ (∀ u v, ¬G.Adj u v → w u v = 0) := Iff.rfl

/-- Positive edge weights of an undirected simple graph are symmetric. -/
theorem IsPosEdgeWeight.symm {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPosEdgeWeight G w) (u v : V) : w u v = w v u := hw.1 u v

/-- Positive edge weights are strictly positive on every adjacent pair. -/
theorem IsPosEdgeWeight.pos {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPosEdgeWeight G w) {u v : V} (hadj : G.Adj u v) : 0 < w u v := hw.2.1 u v hadj

/-- Positive edge weights vanish on every non-adjacent pair. -/
theorem IsPosEdgeWeight.eq_zero_of_not_adj {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPosEdgeWeight G w) {u v : V} (h : ¬G.Adj u v) : w u v = 0 := hw.2.2 u v h

/-- Positive edge weights are everywhere nonnegative. -/
theorem IsPosEdgeWeight.nonneg {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPosEdgeWeight G w) (u v : V) : 0 ≤ w u v := by
  by_cases hadj : G.Adj u v
  · exact (hw.pos hadj).le
  · rw [hw.eq_zero_of_not_adj hadj]

/-- Positive edge weights vanish on the diagonal. -/
theorem IsPosEdgeWeight.eq_zero_same {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPosEdgeWeight G w) (u : V) : w u u = 0 :=
  hw.eq_zero_of_not_adj (G.loopless.irrefl u)

/-- Under `IsPosEdgeWeight G w`, adjacency is equivalent to strict positivity of `w u v`. -/
theorem IsPosEdgeWeight.adj_iff_pos {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPosEdgeWeight G w) {u v : V} : G.Adj u v ↔ 0 < w u v :=
  ⟨fun h ↦ hw.pos h, fun h ↦ by by_contra hna; exact h.ne' (hw.eq_zero_of_not_adj hna)⟩

/-- Scaling a positive edge-weight function by a positive constant preserves `IsPosEdgeWeight`. -/
theorem IsPosEdgeWeight.smul {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPosEdgeWeight G w) {c : ℝ} (hc : 0 < c) :
    IsPosEdgeWeight G (fun u v ↦ c * w u v) :=
  ⟨fun u v ↦ by simp only [hw.symm u v], fun _ _ hadj ↦ mul_pos hc (hw.pos hadj),
    fun u v hna ↦ by simp only [hw.eq_zero_of_not_adj hna, mul_zero]⟩

/-- The zero weight function is a positive edge-weight function on the empty graph `⊥`. -/
theorem isPosEdgeWeight_bot_zero : IsPosEdgeWeight (⊥ : SimpleGraph V) 0 :=
  ⟨fun _ _ ↦ rfl, fun _ _ h ↦ False.elim h, fun _ _ _ ↦ rfl⟩

/-- The only positive edge-weight function on `⊥` is `0`. -/
theorem eq_zero_of_isPosEdgeWeight_bot {w : V → V → ℝ}
    (hw : IsPosEdgeWeight (⊥ : SimpleGraph V) w) : w = 0 := by
  ext u v; exact hw.eq_zero_of_not_adj (by simp)

/-- Canonical `0`/`1` edge-weight function of an unweighted simple graph `G`. -/
noncomputable def unitEdgeWeight (G : SimpleGraph V) : V → V → ℝ := by
  classical exact fun u v ↦ if G.Adj u v then 1 else 0

/-- Definitional formula for `unitEdgeWeight` with decidable adjacency. -/
theorem unitEdgeWeight_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    unitEdgeWeight G = fun u v ↦ if G.Adj u v then 1 else 0 := by
  ext u v; simp only [unitEdgeWeight]; split_ifs <;> rfl

@[simp, grind =] theorem unitEdgeWeight_of_adj (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    unitEdgeWeight G u v = 1 := by classical rw [unitEdgeWeight_def]; simp [h]

@[simp, grind =] theorem unitEdgeWeight_of_not_adj (G : SimpleGraph V) {u v : V}
    (h : ¬G.Adj u v) : unitEdgeWeight G u v = 0 := by classical rw [unitEdgeWeight_def]; simp [h]

/-- `unitEdgeWeight` vanishes on the diagonal. -/
theorem unitEdgeWeight_same (G : SimpleGraph V) (u : V) : unitEdgeWeight G u u = 0 :=
  unitEdgeWeight_of_not_adj G (G.loopless.irrefl u)

/-- `unitEdgeWeight G` satisfies `IsPosEdgeWeight G`. -/
theorem isPosEdgeWeight_unitEdgeWeight (G : SimpleGraph V) :
    IsPosEdgeWeight G (unitEdgeWeight G) := by
  refine ⟨fun u v ↦ ?_, fun _ _ h ↦ by simp [h], fun _ _ h ↦ by simp [h]⟩
  by_cases h : G.Adj u v
  · simp [h, h.symm]
  · simp [h, show ¬G.Adj v u from fun hvu ↦ h hvu.symm]

/-- Restriction of an edge-weight function `w` to the edges of a graph `H`. -/
noncomputable def restrictEdgeWeight (H : SimpleGraph V) (w : V → V → ℝ) : V → V → ℝ := by
  classical exact fun u v ↦ if H.Adj u v then w u v else 0

/-- Definitional formula for `restrictEdgeWeight` with decidable adjacency. -/
theorem restrictEdgeWeight_def (H : SimpleGraph V) [DecidableRel H.Adj] (w : V → V → ℝ) :
    restrictEdgeWeight H w = fun u v ↦ if H.Adj u v then w u v else 0 := by
  ext u v; simp only [restrictEdgeWeight]; split_ifs <;> rfl

@[simp, grind =] theorem restrictEdgeWeight_of_adj (H : SimpleGraph V) (w : V → V → ℝ) {u v : V}
    (h : H.Adj u v) : restrictEdgeWeight H w u v = w u v := by
  classical rw [restrictEdgeWeight_def]; simp [h]

@[simp, grind =] theorem restrictEdgeWeight_of_not_adj (H : SimpleGraph V) (w : V → V → ℝ)
    {u v : V} (h : ¬H.Adj u v) : restrictEdgeWeight H w u v = 0 := by
  classical rw [restrictEdgeWeight_def]; simp [h]

/-- `restrictEdgeWeight` vanishes on the diagonal. -/
theorem restrictEdgeWeight_same (H : SimpleGraph V) (w : V → V → ℝ) (u : V) :
    restrictEdgeWeight H w u u = 0 :=
  restrictEdgeWeight_of_not_adj H w (H.loopless.irrefl u)

/-- Restricting a positive edge-weight function of `G` to `H ≤ G` yields positive weights on `H`. -/
theorem IsPosEdgeWeight.restrict {G H : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPosEdgeWeight G w) (hHG : H ≤ G) : IsPosEdgeWeight H (restrictEdgeWeight H w) := by
  refine ⟨fun u v ↦ ?_, fun u v h ↦ ?_, fun _ _ h ↦ by simp [h]⟩
  · by_cases h : H.Adj u v
    · simp [h, h.symm, hw.symm u v]
    · simp [h, show ¬H.Adj v u from fun hvu ↦ h hvu.symm]
  · rw [restrictEdgeWeight_of_adj H w h]; exact hw.pos (hHG h)

/-- Restricting `w` to `G` itself leaves `w` unchanged when `IsPosEdgeWeight G w`. -/
theorem IsPosEdgeWeight.restrictEdgeWeight_self {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPosEdgeWeight G w) : restrictEdgeWeight G w = w := by
  ext u v
  by_cases h : G.Adj u v
  · exact restrictEdgeWeight_of_adj G w h
  · rw [restrictEdgeWeight_of_not_adj G w h, hw.eq_zero_of_not_adj h]

/-- Underlying simple graph reconstructed from the negative off-diagonal entries of a matrix `L`. -/
def graphOfLaplacian (L : Matrix V V ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ L u v < 0 ∧ L v u < 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of adjacency in `graphOfLaplacian`. -/
theorem graphOfLaplacian_def (L : Matrix V V ℝ) (u v : V) :
    (graphOfLaplacian L).Adj u v = (u ≠ v ∧ L u v < 0 ∧ L v u < 0) := rfl

/-- Adjacency characterization of `graphOfLaplacian`. -/
theorem graphOfLaplacian_adj_iff (L : Matrix V V ℝ) (u v : V) :
    (graphOfLaplacian L).Adj u v ↔ u ≠ v ∧ L u v < 0 ∧ L v u < 0 := Iff.rfl

@[simp, grind =] theorem graphOfLaplacian_adj_of_isSymm {L : Matrix V V ℝ} (hL : L.IsSymm)
    (u v : V) : (graphOfLaplacian L).Adj u v ↔ u ≠ v ∧ L u v < 0 := by
  rw [graphOfLaplacian_adj_iff, hL.apply v u]
  exact ⟨fun ⟨hne, hlt, _⟩ ↦ ⟨hne, hlt⟩, fun ⟨hne, hlt⟩ ↦ ⟨hne, hlt, hlt⟩⟩

/-- Edge-weight function reconstructed from the negated off-diagonal entries of `L`. -/
noncomputable def weightOfLaplacian (L : Matrix V V ℝ) : V → V → ℝ := by
  classical exact fun u v ↦ if (graphOfLaplacian L).Adj u v then -L u v else 0

/-- Definitional formula for `weightOfLaplacian` with decidable adjacency. -/
theorem weightOfLaplacian_def (L : Matrix V V ℝ) [DecidableRel (graphOfLaplacian L).Adj] :
    weightOfLaplacian L = fun u v ↦ if (graphOfLaplacian L).Adj u v then -L u v else 0 := by
  ext u v; simp only [weightOfLaplacian]; split_ifs <;> rfl

@[simp, grind =] theorem weightOfLaplacian_of_adj (L : Matrix V V ℝ) {u v : V}
    (h : (graphOfLaplacian L).Adj u v) : weightOfLaplacian L u v = -L u v := by
  classical rw [weightOfLaplacian_def]; simp [h]

@[simp, grind =] theorem weightOfLaplacian_of_not_adj (L : Matrix V V ℝ) {u v : V}
    (h : ¬(graphOfLaplacian L).Adj u v) : weightOfLaplacian L u v = 0 := by
  classical rw [weightOfLaplacian_def]; simp [h]

/-- `weightOfLaplacian` vanishes on the diagonal. -/
theorem weightOfLaplacian_same (L : Matrix V V ℝ) (u : V) : weightOfLaplacian L u u = 0 :=
  weightOfLaplacian_of_not_adj L ((graphOfLaplacian L).loopless.irrefl u)

/-- If all off-diagonal entries outside `G` vanish, `graphOfLaplacian L` is a subgraph of `G`. -/
theorem graphOfLaplacian_le_of_eq_zero {G : SimpleGraph V} {L : Matrix V V ℝ}
    (hzero : ∀ s t, s ≠ t → ¬G.Adj s t → L s t = 0) : graphOfLaplacian L ≤ G := by
  intro s t hadj
  rw [graphOfLaplacian_adj_iff] at hadj
  by_contra hna
  exact hadj.2.1.ne (hzero s t hadj.1 hna)

/-- For any symmetric matrix `L`, `weightOfLaplacian L` is a positive edge-weight function on
`graphOfLaplacian L`. -/
theorem isPosEdgeWeight_weightOfLaplacian {L : Matrix V V ℝ} (hSymm : L.IsSymm) :
    IsPosEdgeWeight (graphOfLaplacian L) (weightOfLaplacian L) := by
  refine ⟨fun u v ↦ ?_, fun u v hadj ↦ ?_, fun u v hna ↦ weightOfLaplacian_of_not_adj L hna⟩
  · by_cases hadj : (graphOfLaplacian L).Adj u v
    · rw [weightOfLaplacian_of_adj L hadj, weightOfLaplacian_of_adj L hadj.symm, hSymm.apply u v]
    · rw [weightOfLaplacian_of_not_adj L hadj,
        weightOfLaplacian_of_not_adj L (fun h ↦ hadj h.symm)]
  · rw [weightOfLaplacian_of_adj L hadj]
    exact neg_pos.mpr ((graphOfLaplacian_adj_iff L u v).mp hadj).2.1

end EdgeWeights

section FiniteReconstruction
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For unit edge weights, `weightedLapMatrix` coincides with `SimpleGraph.lapMatrix ℝ`. -/
@[simp] theorem weightedLapMatrix_unitEdgeWeight (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.weightedLapMatrix (unitEdgeWeight G) = G.lapMatrix ℝ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [weightedLapMatrix_apply_same, lapMatrix, Matrix.sub_apply, degMatrix, diagonal_apply_eq,
      adjMatrix_apply, show (if G.Adj i i then (1 : ℝ) else 0) = 0 by simp, sub_zero,
      degree_eq_sum_if_adj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hadj : G.Adj k i
    · simp [hadj, hadj.symm]
    · simp [hadj, show ¬G.Adj i k from fun h ↦ hadj h.symm]
  · rw [weightedLapMatrix_apply_of_ne G (unitEdgeWeight G) hij, lapMatrix, Matrix.sub_apply,
      degMatrix, diagonal_apply_ne _ hij, zero_sub, adjMatrix_apply]
    by_cases hadj : G.Adj i j <;> simp [hadj]

/-- The weighted Laplacian of the empty graph `⊥` with zero weights is `0`. -/
@[scoped simp] theorem weightedLapMatrix_bot_zero :
    (⊥ : SimpleGraph V).weightedLapMatrix (0 : V → V → ℝ) = 0 := by
  let _ : DecidableRel (⊥ : SimpleGraph V).Adj := Classical.decRel _
  ext i j
  by_cases hij : i = j
  · subst hij; simp [weightedLapMatrix_apply_same]
  · simp [weightedLapMatrix_apply_of_ne _ _ hij]

/-- Scaling edge weights scales `weightedLapMatrix` linearly. -/
theorem weightedLapMatrix_smul (G : SimpleGraph V) (c : ℝ) (w : V → V → ℝ) :
    G.weightedLapMatrix (fun u v ↦ c * w u v) = c • G.weightedLapMatrix w := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [weightedLapMatrix_apply_same, Matrix.smul_apply, smul_eq_mul,
      weightedLapMatrix_apply_same, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  · rw [weightedLapMatrix_apply_of_ne _ _ hij, Matrix.smul_apply, smul_eq_mul,
      weightedLapMatrix_apply_of_ne _ _ hij]
    split_ifs <;> ring

/-- Off-diagonal vanishing of `weightedLapMatrix` characterizes missing edges under
`IsPosEdgeWeight`. -/
theorem IsPosEdgeWeight.not_adj_iff_weightedLapMatrix_eq_zero {H : SimpleGraph V}
    {w : V → V → ℝ} (hw : IsPosEdgeWeight H w) {u v : V} (huv : u ≠ v) :
    ¬H.Adj u v ↔ H.weightedLapMatrix w u v = 0 := by
  refine ⟨fun hna ↦ weightedLapMatrix_apply_of_not_adj H w huv hna, fun h0 hadj ↦ ?_⟩
  rw [weightedLapMatrix_apply_of_adj H w hadj] at h0
  exact (hw.pos hadj).ne' (neg_eq_zero.mp h0)

/-- Off-diagonal strict negativity of `weightedLapMatrix` characterizes edges under
`IsPosEdgeWeight`. -/
theorem IsPosEdgeWeight.adj_iff_weightedLapMatrix_lt_zero {H : SimpleGraph V}
    {w : V → V → ℝ} (hw : IsPosEdgeWeight H w) {u v : V} (huv : u ≠ v) :
    H.Adj u v ↔ H.weightedLapMatrix w u v < 0 := by
  refine ⟨fun hadj ↦ ?_, fun hlt ↦ ?_⟩
  · rw [weightedLapMatrix_apply_of_adj H w hadj]; exact neg_lt_zero.mpr (hw.pos hadj)
  · by_contra hna; rw [weightedLapMatrix_apply_of_not_adj H w huv hna] at hlt; exact lt_irrefl 0 hlt

/-- `graphOfLaplacian` recovers `G` from `G.weightedLapMatrix w` when `IsPosEdgeWeight G w`. -/
theorem IsPosEdgeWeight.graphOfLaplacian_weightedLapMatrix {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPosEdgeWeight G w) : graphOfLaplacian (G.weightedLapMatrix w) = G := by
  ext u v
  rw [graphOfLaplacian_adj_of_isSymm (SimpleGraph.isSymm_weightedLapMatrix G hw.symm)]
  exact ⟨fun ⟨huv, hlt⟩ ↦ (hw.adj_iff_weightedLapMatrix_lt_zero huv).mpr hlt,
    fun hadj ↦ ⟨hadj.ne, (hw.adj_iff_weightedLapMatrix_lt_zero hadj.ne).mp hadj⟩⟩

/-- `weightOfLaplacian` recovers `w` from `G.weightedLapMatrix w` when `IsPosEdgeWeight G w`. -/
theorem IsPosEdgeWeight.weightOfLaplacian_weightedLapMatrix {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPosEdgeWeight G w) : weightOfLaplacian (G.weightedLapMatrix w) = w := by
  ext u v
  have hG := hw.graphOfLaplacian_weightedLapMatrix
  by_cases hadj : G.Adj u v
  · rw [weightOfLaplacian_of_adj _ (hG.symm ▸ hadj), weightedLapMatrix_apply_of_adj G w hadj,
      neg_neg]
  · rw [weightOfLaplacian_of_not_adj _ (hG.symm ▸ hadj), hw.eq_zero_of_not_adj hadj]

/-- Two positively weighted graphs on `V` have equal weighted Laplacians if and only if both
their graphs and their edge-weight functions are equal. -/
theorem eq_and_eq_of_weightedLapMatrix_eq {H₁ H₂ : SimpleGraph V} {w₁ w₂ : V → V → ℝ}
    (hw₁ : IsPosEdgeWeight H₁ w₁) (hw₂ : IsPosEdgeWeight H₂ w₂)
    (hL : H₁.weightedLapMatrix w₁ = H₂.weightedLapMatrix w₂) : H₁ = H₂ ∧ w₁ = w₂ :=
  ⟨by rw [← hw₁.graphOfLaplacian_weightedLapMatrix, hL, hw₂.graphOfLaplacian_weightedLapMatrix],
   by rw [← hw₁.weightOfLaplacian_weightedLapMatrix, hL, hw₂.weightOfLaplacian_weightedLapMatrix]⟩

/-- Every symmetric weighted Laplacian annihilates the all-ones vector `1`. -/
theorem weightedLapMatrix_mulVec_one_of_symm (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ u v, w u v = w v u) : G.weightedLapMatrix w *ᵥ 1 = 0 := by
  ext i; simp [mulVec, dotProduct, sum_row_weightedLapMatrix_eq_zero G hw i]

/-- Under `IsPosEdgeWeight G w`, `G.weightedLapMatrix w` annihilates `1`. -/
theorem IsPosEdgeWeight.weightedLapMatrix_mulVec_one {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPosEdgeWeight G w) : G.weightedLapMatrix w *ᵥ 1 = 0 :=
  weightedLapMatrix_mulVec_one_of_symm G hw.symm

/-- Reconstructing the weighted Laplacian of `(graphOfLaplacian L, weightOfLaplacian L)` yields
`L` whenever `L` is symmetric, satisfies `L *ᵥ 1 = 0`, and has nonpositive off-diagonal entries. -/
theorem weightedLapMatrix_graphOfLaplacian {L : Matrix V V ℝ}
    (hSymm : L.IsSymm) (hone : L *ᵥ 1 = 0) (hoff : ∀ s t, s ≠ t → L s t ≤ 0) :
    (graphOfLaplacian L).weightedLapMatrix (weightOfLaplacian L) = L := by
  let _ : DecidableRel (graphOfLaplacian L).Adj := Classical.decRel _
  have hterm : ∀ s t, s ≠ t →
      (if (graphOfLaplacian L).Adj s t then -L s t else 0) = -L s t := by
    intro s t hst
    by_cases hadj : (graphOfLaplacian L).Adj s t
    · simp [hadj]
    · rw [graphOfLaplacian_adj_of_isSymm hSymm] at hadj
      simp [le_antisymm (hoff s t hst) (not_lt.mp fun hlt ↦ hadj ⟨hst, hlt⟩)]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [weightedLapMatrix_apply_same]
    have hsum : (∑ k : V, if (graphOfLaplacian L).Adj k i then weightOfLaplacian L k i else 0) =
        ∑ k ∈ Finset.univ.erase i, -L k i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        show (if (graphOfLaplacian L).Adj i i then weightOfLaplacian L i i else 0) = 0 by simp,
        zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      by_cases hadj : (graphOfLaplacian L).Adj k i
      · simp [hadj]
      · simpa [hadj] using hterm k i (Finset.ne_of_mem_erase hk)
    have hrow : ∑ k : V, L k i = 0 := by
      have hi := congrFun hone i
      simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at hi
      simpa [hSymm.apply i] using hi
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
    rw [hsum, Finset.sum_neg_distrib]; linarith
  · rw [weightedLapMatrix_apply_of_ne _ _ hij]
    by_cases hadj : (graphOfLaplacian L).Adj i j
    · simp [hadj]
    · have h0 := hterm i j hij; simp only [hadj, ite_false] at h0 ⊢; linarith

/-- Characterization of matrices `L : Matrix V V ℝ` arising as the weighted Laplacian of a
positively weighted subgraph `(H, w')` of `G`. -/
theorem exists_le_isPosEdgeWeight_weightedLapMatrix_eq_iff (G : SimpleGraph V) (L : Matrix V V ℝ) :
    (∃ H w', H ≤ G ∧ IsPosEdgeWeight H w' ∧ H.weightedLapMatrix w' = L) ↔
      L.IsSymm ∧ L *ᵥ 1 = 0 ∧
        (∀ s t, G.Adj s t → L s t ≤ 0) ∧
        (∀ s t, s ≠ t → ¬G.Adj s t → L s t = 0) := by
  refine ⟨?_, fun ⟨hSymm, hone, hneg, hzero⟩ ↦ ?_⟩
  · rintro ⟨H, w', hHG, hw', rfl⟩
    refine ⟨SimpleGraph.isSymm_weightedLapMatrix H hw'.symm, hw'.weightedLapMatrix_mulVec_one,
      ?_, ?_⟩
    · intro s t hadjG
      by_cases hadjH : H.Adj s t
      · rw [weightedLapMatrix_apply_of_adj H w' hadjH]; linarith [hw'.pos hadjH]
      · rw [weightedLapMatrix_apply_of_not_adj H w' hadjG.ne hadjH]
    · intro s t hst hnaG
      exact weightedLapMatrix_apply_of_not_adj H w' hst fun hadjH ↦ hnaG (hHG hadjH)
  · refine ⟨graphOfLaplacian L, weightOfLaplacian L, graphOfLaplacian_le_of_eq_zero hzero,
      isPosEdgeWeight_weightOfLaplacian hSymm,
      weightedLapMatrix_graphOfLaplacian hSymm hone fun s t hst ↦ ?_⟩
    by_cases hadj : G.Adj s t
    · exact hneg s t hadj
    · rw [hzero s t hst hadj]

end FiniteReconstruction

/-! ### Weighted Quadratic Form, Nullspace, and Connectivity -/

section QuadraticForm
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Quadratic form `Q_G(x) = xᵀ L_G x` associated to `G.weightedLapMatrix w`. -/
noncomputable def weightedQuadForm (G : SimpleGraph V) (w : V → V → ℝ) (x : V → ℝ) : ℝ :=
  x ⬝ᵥ (G.weightedLapMatrix w *ᵥ x)

/-- Definitional expansion of `weightedQuadForm`. -/
theorem weightedQuadForm_def (G : SimpleGraph V) (w : V → V → ℝ) (x : V → ℝ) :
    weightedQuadForm G w x = x ⬝ᵥ (G.weightedLapMatrix w *ᵥ x) := rfl

@[simp, grind =] theorem weightedQuadForm_zero (G : SimpleGraph V) (w : V → V → ℝ) :
    weightedQuadForm G w 0 = 0 := by simp [weightedQuadForm_def]

/-- Homogeneous quadratic scaling of `weightedQuadForm`. -/
theorem weightedQuadForm_smul (G : SimpleGraph V) (w : V → V → ℝ) (c : ℝ) (x : V → ℝ) :
    weightedQuadForm G w (c • x) = c ^ 2 * weightedQuadForm G w x := by
  rw [weightedQuadForm_def, weightedQuadForm_def, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Coordinate formula `(L_G x)_u = ∑_{v : u ∼ v} w(u, v) (x_u - x_v)` for symmetric weights. -/
theorem weightedLapMatrix_mulVec_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) (x : V → ℝ) (u : V) :
    (G.weightedLapMatrix w *ᵥ x) u =
      ∑ v : V, if G.Adj u v then w u v * (x u - x v) else 0 := by
  rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    weightedLapMatrix_apply_same]
  have hdiag : (∑ k : V, if G.Adj k u then w k u else 0) * x u =
      ∑ v ∈ Finset.univ.erase u, if G.Adj u v then w u v * x u else 0 := by
    rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      show (if G.Adj u u then w u u else 0) = 0 by simp, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hadj : G.Adj u v
    · simp [hadj, hadj.symm, hw v u]
    · simp [hadj, show ¬G.Adj v u from fun h ↦ hadj h.symm]
  have hoff : (∑ v ∈ Finset.univ.erase u, G.weightedLapMatrix w u v * x v) =
      ∑ v ∈ Finset.univ.erase u, if G.Adj u v then -(w u v * x v) else 0 := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [weightedLapMatrix_apply_of_ne G w (Finset.ne_of_mem_erase hv).symm]
    split_ifs <;> ring
  rw [hdiag, hoff, ← Finset.sum_add_distrib]
  symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    show (if G.Adj u u then w u u * (x u - x u) else 0) = 0 by simp, zero_add]
  exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring

/-- Sum-of-squares edge-difference identity `Q_G(x) = (1/2) ∑_{u,v : u ∼ v} w_{uv} (x_u - x_v)^2`
for symmetric weights `w`. -/
theorem weightedQuadForm_eq_half_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) (x : V → ℝ) :
    weightedQuadForm G w x =
      (∑ u : V, ∑ v : V, if G.Adj u v then w u v * (x u - x v) ^ 2 else 0) / 2 := by
  rw [weightedQuadForm_def, dotProduct]
  have h1 : (∑ u : V, x u * (G.weightedLapMatrix w *ᵥ x) u) =
      ∑ u : V, ∑ v : V, if G.Adj u v then w u v * x u * (x u - x v) else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [weightedLapMatrix_mulVec_apply G hw x u, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
  have h2 : (∑ u : V, ∑ v : V, if G.Adj u v then w u v * x u * (x u - x v) else 0) =
      ∑ u : V, ∑ v : V, if G.Adj u v then w u v * x v * (x v - x u) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hadj : G.Adj u v
    · simp [hadj, hadj.symm, hw v u]
    · simp [hadj, show ¬G.Adj v u from fun h ↦ hadj h.symm]
  rw [h1, ← add_self_div_two (∑ u : V, ∑ v : V, _)]
  conv_lhs => enter [1, 2]; rw [h2]
  rw [← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring

/-- Under `IsPosEdgeWeight G w`, `G.weightedLapMatrix w` is symmetric. -/
theorem IsPosEdgeWeight.isSymm_weightedLapMatrix {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPosEdgeWeight G w) : (G.weightedLapMatrix w).IsSymm :=
  SimpleGraph.isSymm_weightedLapMatrix G hw.symm

/-- Under `IsPosEdgeWeight G w`, `G.weightedLapMatrix w` is Hermitian over `ℝ`. -/
theorem IsPosEdgeWeight.isHermitian_weightedLapMatrix {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPosEdgeWeight G w) : (G.weightedLapMatrix w).IsHermitian :=
  isHermitian_iff_isSymm.mpr hw.isSymm_weightedLapMatrix

/-- Under `IsPosEdgeWeight G w`, the Laplacian quadratic form is everywhere nonnegative. -/
theorem IsPosEdgeWeight.weightedQuadForm_nonneg {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPosEdgeWeight G w) (x : V → ℝ) : 0 ≤ weightedQuadForm G w x := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [weightedQuadForm_eq_half_sum G hw.symm x]
  refine div_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_) zero_le_two
  split_ifs with hadj
  · exact mul_nonneg (hw.pos hadj).le (sq_nonneg _)
  · exact le_rfl

/-- Under `IsPosEdgeWeight G w`, `G.weightedLapMatrix w` is positive semidefinite. -/
theorem IsPosEdgeWeight.posSemidef_weightedLapMatrix {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPosEdgeWeight G w) : (G.weightedLapMatrix w).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hw.isHermitian_weightedLapMatrix fun x ↦ ?_
  simpa [weightedQuadForm_def] using hw.weightedQuadForm_nonneg x

/-- Under `IsPosEdgeWeight G w`, `Q_G(x) = 0` if and only if `x` is constant across every edge. -/
theorem IsPosEdgeWeight.weightedQuadForm_eq_zero_iff {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPosEdgeWeight G w) {x : V → ℝ} :
    weightedQuadForm G w x = 0 ↔ ∀ u v, G.Adj u v → x u = x v := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [weightedQuadForm_eq_half_sum G hw.symm x, div_eq_zero_iff,
    or_iff_left (by norm_num : (2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by
      split_ifs with hadj
      · exact mul_nonneg (hw.pos hadj).le (sq_nonneg _)
      · exact le_rfl]
  refine ⟨fun h u v hadj ↦ ?_, fun h u _ ↦ ?_⟩
  · have hu := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ by
      split_ifs with hz
      · exact mul_nonneg (hw.pos hz).le (sq_nonneg _)
      · exact le_rfl).mp (h u (Finset.mem_univ u)) v (Finset.mem_univ v)
    simpa [hadj, (hw.pos hadj).ne', sub_eq_zero] using hu
  · refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with hadj
    · simp [h u v hadj]
    · rfl

/-- Under `IsPosEdgeWeight G w`, `L_G x = 0` if and only if `x` is constant across every edge. -/
theorem IsPosEdgeWeight.weightedLapMatrix_mulVec_eq_zero_iff {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPosEdgeWeight G w) {x : V → ℝ} :
    G.weightedLapMatrix w *ᵥ x = 0 ↔ ∀ u v, G.Adj u v → x u = x v := by
  rw [← hw.posSemidef_weightedLapMatrix.dotProduct_mulVec_zero_iff, star_trivial,
    ← weightedQuadForm_def, hw.weightedQuadForm_eq_zero_iff]

/-- Under `IsPosEdgeWeight G w`, `L_G x = 0` if and only if `x` is constant on connected
components (`G.Reachable`). -/
theorem IsPosEdgeWeight.weightedLapMatrix_mulVec_eq_zero_iff_reachable {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : IsPosEdgeWeight G w) {x : V → ℝ} :
    G.weightedLapMatrix w *ᵥ x = 0 ↔ ∀ u v, G.Reachable u v → x u = x v := by
  rw [hw.weightedLapMatrix_mulVec_eq_zero_iff]
  refine ⟨fun h u v hr ↦ ?_, fun h u v hadj ↦ h u v hadj.reachable⟩
  rcases hr with ⟨p⟩
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- For a connected positively weighted graph `G`, the kernel of `G.weightedLapMatrix w` consists
precisely of constant vectors. -/
theorem weightedLapMatrix_mulVec_eq_zero_iff_exists_const {G : SimpleGraph V}
    {w : V → V → ℝ} (hG : G.Connected) (hw : IsPosEdgeWeight G w) {x : V → ℝ} :
    G.weightedLapMatrix w *ᵥ x = 0 ↔ ∃ c : ℝ, x = Function.const V c := by
  rw [hw.weightedLapMatrix_mulVec_eq_zero_iff_reachable]
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ by subst hc; intro _ _ _; rfl⟩
  obtain ⟨v₀⟩ := hG.nonempty
  exact ⟨x v₀, funext fun v ↦ h v v₀ (hG v v₀)⟩

/-- On a nonempty finite vertex set, a positively weighted graph `G` is connected if and only if
every vector in the kernel of `G.weightedLapMatrix w` is constant. -/
theorem IsPosEdgeWeight.connected_iff_ker_eq_const [Nonempty V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : IsPosEdgeWeight G w) :
    G.Connected ↔
      ∀ x : V → ℝ, G.weightedLapMatrix w *ᵥ x = 0 → ∃ c : ℝ, x = Function.const V c := by
  refine ⟨fun hG x hx ↦ (weightedLapMatrix_mulVec_eq_zero_iff_exists_const hG hw).mp hx,
    fun hker ↦ ⟨fun u v ↦ ?_⟩⟩
  classical
  let x : V → ℝ := fun z ↦ if G.Reachable u z then 1 else 0
  have hx0 : G.weightedLapMatrix w *ᵥ x = 0 := by
    rw [hw.weightedLapMatrix_mulVec_eq_zero_iff]
    intro a b hadj
    have hab : G.Reachable u a ↔ G.Reachable u b :=
      ⟨fun ha ↦ ha.trans hadj.reachable, fun hb ↦ hb.trans hadj.symm.reachable⟩
    simp [x, hab]
  obtain ⟨c, hc⟩ := hker x hx0
  have hu : x u = 1 := by simp [x]
  have hv : x v = 1 := by rw [hc] at hu ⊢; exact hu
  by_contra hnr
  simp [x, hnr] at hv

end QuadraticForm

end Papers.arxiv_2306_06204
