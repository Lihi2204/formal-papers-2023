module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Bharadwaj, Osman Asif Malik, Riley
   Murray, Laura Grigori, Aydin Buluc, James Demmel, "Fast Exact Leverage Score Sampling from
   Khatri-Rao Products with Applications to Tensor Decomposition", arXiv:2301.12584,
   https://arxiv.org/abs/2301.12584. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12584.RowSamplerUpdate
public import Papers.arxiv_2301_12584.SparseSamplerTree

import Mathlib.Tactic.FinCases

/-!
# Sparse Row Sampler Updates, Complexity Bounds, and Appendix A.8 Depth Erratum

This module builds on `SparseSamplerTree` and `RowSamplerUpdate` to formalize path-based dynamic
single-entry updates, single-matrix and `N`-matrix complexity bounds, the Appendix A.8 depth-vs-leaf
erratum witness, and the concrete `8 × 2` sparse sampler witness for Corollary A.1 (Bharadwaj,
Malik, Murray, Grigori, Buluc, and Demmel, `arXiv:2301.12584`) under standard Lean axioms:

1. **Path-based single-entry update (`updateLeafRows`, `SparseSegTree.LeafCapacityPreserved`,
   `SparseSegTree.updateEntry`, `SparseRowSampler.updateEntry`,
   `SparseRowSampler.updateEntry_of_no_overflow`)**: sorted insert/erase on the single leaf
   containing row `r` plus ancestor `leftGram + rankTwoEntryDelta` updates along the root-to-leaf
   path when leaf capacity `≤ R ^ 2` is preserved, with balanced rebuild fallback on leaf overflow.
2. **Complexity bounds & instrumented execution cost (`sparseBuildOps`, `sparseStorageScalars`,
   `sparseQueryOps`, `sparseSingleUpdateOps`, `buildSparseRowSamplerWithCost`,
   `SparseRowSampler.querySampleWithCost`, `SparseRowSampler.updateEntryWithCost`,
   `sum_sparseBuildOps_isBigO`, `sum_sparseStorageScalars_isBigO`)**: explicit non-asymptotic,
   `Asymptotics.IsBigO`, and executed operation-count bounds for construction (`O(R nnz(U))`),
   persistent storage (`O(nnz(U))`), query (`O(R^2 log ⌈I / R⌉ + R^2)`), and single-entry update
   (`O(R log ⌈I / R⌉)` when leaf capacity is preserved, or `O(R nnz(U))` on leaf overflow).
3. **Appendix A.8 depth & leaf-overflow errata and `8 × 2` witness (`erratumSparseDepthU`,
   `erratumSparseDepth_witness`, `erratumOverflowU`, `erratumSparseOverflow_witness`,
   `sparseWitnessU`, `sparseWitnessSampler`, `sparseWitness_metrics`, `sparseWitness_exactness`)**:
   concrete `16 × 2` matrix separating balanced tree depth (`3`) from greedy leaf count (`8`) and
   `⌈nnz(U) / R^2⌉ + 1` (`9`), concrete `5 × 2` matrix exhibiting zero-to-nonzero leaf overflow
   fallback (`LeafCapacityPreserved` false, `updateEntryOps = 29`), and exact inversion/update
   verification on `sparseWitnessU`.

## Main declarations

- `Papers.arxiv_2301_12584.updateLeafRows`, `SparseSegTree.LeafCapacityPreserved`,
  `SparseSegTree.updateEntry`, `SparseSegTree.updateEntry_isSparseValid`,
  `SparseRowSampler.updateEntry`, `SparseRowSampler.updateEntry_of_leafCapacityPreserved`,
  `SparseRowSampler.updateEntry_of_no_overflow`, `SparseRowSampler.depthBound`.
- `Papers.arxiv_2301_12584.sparseBuildOps`, `sparseBuildOps_le`, `sparseStorageScalars`,
  `buildSparseRowSampler_storageScalars`, `sparseStorageScalars_of_le`, `sparseStorageScalars_le`,
  `sparseQueryOps`, `sparseQueryOps_le`, `sparseSingleUpdateOps`, `sparseSingleUpdateOps_le`,
  `buildSparseRowSamplerWithCost`, `SparseRowSampler.querySampleWithCost`,
  `SparseRowSampler.updateEntryOps`, `SparseRowSampler.updateEntryWithCost`,
  `sum_sparseBuildOps_le`, `sum_sparseStorageScalars_le`, `sparseBuildOps_isBigO`,
  `sparseStorageScalars_isBigO`, `sparseQueryOps_isBigO_log`, `sparseSingleUpdateOps_isBigO_log`,
  `sum_sparseBuildOps_isBigO`, `sum_sparseStorageScalars_isBigO`.
- `Papers.arxiv_2301_12584.erratumSparseDepthU`, `erratumSparseDepth_witness`,
  `erratumOverflowU`, `erratumSparseOverflow_witness`, `sparseWitnessU`, `sparseWitnessSampler`,
  `sparseWitness_metrics`, `sparseWitness_exactness`.

## Source correspondence

- `neurips_2023.tex`, Appendix A.7 (Algorithm 5): `SparseRowSampler.updateEntry` and
  `sparseSingleUpdateOps`.
- `neurips_2023.tex`, Appendix A.8 (Corollary A.1, lines 1563–1663): complexity bounds,
  instrumented execution cost, and Appendix A.8 witnesses.

## Formalization Notes

- Appendix A.8 (lines 1633–1645 of `neurips_2023.tex`): describes `⌈nnz(U) / R^2⌉ + 1` as the
  *depth* of the sparse segment tree (conflating leaf count with tree depth and claiming depth
  `O(⌈nnz(U) / R^2⌉)` on line 1644). On the `16 × 2` all-ones matrix `erratumSparseDepthU`
  (`matrixNnz = 32`, `L = 8`), balanced tree depth is `3 < 8 < 9 = ⌈32 / 4⌉ + 1`
  (`erratumSparseDepth_witness`), and by Erratum 1 (`SparsePartition.lean`) `L` itself can
  exceed `⌈nnz(U) / R^2⌉ + 1`. Balanced binary construction instead yields depth
  `≤ Nat.clog 2 ⌈I / R⌉ + 1` (`sparseGreedySegments_clog_le`, `buildSparseSegTree_depth_eq`).
- Appendix A.8 (lines 1572–1582 & 1631–1638 of `neurips_2023.tex`): claims single-entry updates
  always run in `O(R log(I_j / R))` time via Algorithm 5 without guarding against zero-to-nonzero
  leaf overflow. When a leaf already holds `R^2` nonzeros and a `0 ↦ u_hat ≠ 0` update occurs
  (`erratumSparseOverflow_witness`), in-place updating violates leaf capacity `≤ R^2`, so
  `SparseRowSampler.updateEntry` falls back to `buildSparseRowSampler` (`O(R nnz)`).
-/

public section

open MeasureTheory
open scoped Filter Matrix

namespace Papers.arxiv_2301_12584

/-! ### 1. Path-Based Dynamic Single-Entry Update (`Algorithm 5`) -/

private def sortedInsert {I : ℕ} (r : Fin I) : List (Fin I) → List (Fin I)
  | [] => [r]
  | x :: xs =>
    if r < x then r :: x :: xs
    else if r = x then x :: xs
    else x :: sortedInsert r xs

private theorem mem_sortedInsert {I : ℕ} (r s : Fin I) (l : List (Fin I)) :
    s ∈ sortedInsert r l ↔ s = r ∨ s ∈ l := by
  induction l with
  | nil => simp [sortedInsert]
  | cons x xs ih =>
    dsimp only [sortedInsert]
    split_ifs with hlt heq
    · simp only [List.mem_cons]
    · subst heq; simp only [List.mem_cons]; tauto
    · simp only [List.mem_cons, ih]; tauto

private theorem pairwise_lt_sortedInsert {I : ℕ} (r : Fin I) {l : List (Fin I)}
    (hl : List.Pairwise (· < ·) l) : List.Pairwise (· < ·) (sortedInsert r l) := by
  induction l with
  | nil => simp [sortedInsert]
  | cons x xs ih =>
    obtain ⟨hrel, hxs⟩ := List.pairwise_cons.mp hl
    dsimp only [sortedInsert]
    split_ifs with hlt heq
    · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, List.pairwise_cons.mpr ⟨hrel, hxs⟩⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hlt
      · exact lt_trans hlt (hrel y hy')
    · exact List.pairwise_cons.mpr ⟨hrel, hxs⟩
    · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih hxs⟩
      rcases (mem_sortedInsert r y xs).mp hy with rfl | hy'
      · exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      · exact hrel y hy'

private theorem list_eq_of_pairwise_lt {I : ℕ} :
    ∀ (l₁ l₂ : List (Fin I)),
      List.Pairwise (· < ·) l₁ → List.Pairwise (· < ·) l₂ →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => by
    have : y ∈ ([] : List (Fin I)) := (h y).mpr (List.mem_cons_self ..)
    simp at this
  | x :: _, [], _, _, h => by
    have : x ∈ ([] : List (Fin I)) := (h x).mp (List.mem_cons_self ..)
    simp at this
  | x :: xs, y :: ys, h1, h2, h => by
    obtain ⟨hx_rel, hxs⟩ := List.pairwise_cons.mp h1
    obtain ⟨hy_rel, hys⟩ := List.pairwise_cons.mp h2
    have hxy : x = y := by
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · have hx2 : x ∈ y :: ys := (h x).mp (List.mem_cons_self ..)
        rcases List.mem_cons.mp hx2 with rfl | hmem
        · exact absurd hlt (lt_irrefl _)
        · exact absurd hlt (not_lt.mpr (le_of_lt (hy_rel x hmem)))
      · rfl
      · have hy1 : y ∈ x :: xs := (h y).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp hy1 with rfl | hmem
        · exact absurd hgt (lt_irrefl _)
        · exact absurd hgt (not_lt.mpr (le_of_lt (hx_rel y hmem)))
    subst hxy
    congr 1
    refine list_eq_of_pairwise_lt xs ys hxs hys fun z ↦ ?_
    have hz := h z
    simp only [List.mem_cons] at hz
    constructor
    · intro hzx
      have hne : z ≠ x := (hx_rel z hzx).ne'
      rcases hz.mp (Or.inr hzx) with rfl | hzy
      · exact absurd rfl hne
      · exact hzy
    · intro hzy
      have hne : z ≠ x := (hy_rel z hzy).ne'
      rcases hz.mpr (Or.inr hzy) with rfl | hzx
      · exact absurd rfl hne
      · exact hzx

/-- Updates the cached sorted nonzero row list `rows` of a sparse leaf after replacing entry
`(r, c)` of `U` with `u_hat`: inserts `r` in sorted order if row `r` stays nonzero, or drops `r`
if row `r` becomes identically zero. -/
noncomputable def updateLeafRows {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) (rows : List (Fin I)) : List (Fin I) :=
  if 0 < rowNnz (matrixUpdateEntry U r c u_hat) r then sortedInsert r rows
  else rows.filter (· != r)

private lemma rowNnz_matrixUpdateEntry_of_ne {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    {r s : Fin I} (hne : s ≠ r) (c : Fin R) (u_hat : ℝ) :
    rowNnz (matrixUpdateEntry U r c u_hat) s = rowNnz U s := by
  rw [rowNnz_def, rowNnz_def]
  congr 1; ext j; simp [hne]

private lemma updateLeafRows_eq_sparseLeafRows {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) {lo hi : ℕ} (hlo : lo ≤ r.1) (hhi : r.1 < hi) :
    updateLeafRows U r c u_hat (sparseLeafRows U lo hi) =
      sparseLeafRows (matrixUpdateEntry U r c u_hat) lo hi := by
  set U' := matrixUpdateEntry U r c u_hat
  have hpw_old := sparseLeafRows_pairwise_lt U lo hi
  have hpw_upd : List.Pairwise (· < ·) (updateLeafRows U r c u_hat (sparseLeafRows U lo hi)) := by
    dsimp only [updateLeafRows]
    split_ifs
    · exact pairwise_lt_sortedInsert r hpw_old
    · exact hpw_old.filter _
  refine list_eq_of_pairwise_lt _ _ hpw_upd (sparseLeafRows_pairwise_lt U' lo hi) fun s ↦ ?_
  dsimp only [updateLeafRows]
  rw [mem_sparseLeafRows]
  by_cases hsr : s = r
  · subst hsr
    split_ifs with hp
    · simp only [mem_sortedInsert, true_or, true_iff]; exact ⟨hlo, hhi, hp⟩
    · simp only [List.mem_filter, bne_self_eq_false, Bool.false_eq_true, and_false, false_iff]
      intro hmem; exact hp hmem.2.2
  · have hnnz : rowNnz U' s = rowNnz U s := rowNnz_matrixUpdateEntry_of_ne U hsr c u_hat
    have hmem_old : s ∈ sparseLeafRows U lo hi ↔ lo ≤ s.1 ∧ s.1 < hi ∧ 0 < rowNnz U' s := by
      rw [mem_sparseLeafRows, hnnz]
    split_ifs
    · simp [mem_sortedInsert, hsr, hmem_old]
    · simp [List.mem_filter, hsr, hmem_old]

private lemma sparseLeafRows_matrixUpdateEntry_of_not_mem {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) {lo hi : ℕ} (hnot : ¬ (lo ≤ r.1 ∧ r.1 < hi)) :
    sparseLeafRows (matrixUpdateEntry U r c u_hat) lo hi = sparseLeafRows U lo hi := by
  refine list_eq_of_pairwise_lt _ _ (sparseLeafRows_pairwise_lt _ lo hi)
    (sparseLeafRows_pairwise_lt U lo hi) fun s ↦ ?_
  rw [mem_sparseLeafRows, mem_sparseLeafRows]
  by_cases hsr : s = r
  · subst hsr
    constructor <;> rintro ⟨h1, h2, _⟩ <;> exact absurd ⟨h1, h2⟩ hnot
  · rw [rowNnz_matrixUpdateEntry_of_ne U hsr c u_hat]

private lemma segmentNnz_matrixUpdateEntry_of_not_mem {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) {lo hi : ℕ} (hnot : ¬ (lo ≤ r.1 ∧ r.1 < hi)) :
    segmentNnz (matrixUpdateEntry U r c u_hat) lo hi = segmentNnz U lo hi := by
  rw [segmentNnz_def, segmentNnz_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hsr : s = r
  · subst hsr
    rw [ite_eq_right hnot, ite_eq_right hnot]
  · rw [rowNnz_matrixUpdateEntry_of_ne U hsr c u_hat]

private lemma segmentNnz_matrixUpdateEntry_le_of_no_overflow {I R : ℕ}
    (U : Matrix (Fin I) (Fin R) ℝ) (r : Fin I) (c : Fin R) (u_hat : ℝ)
    (hno : U r c ≠ 0 ∨ u_hat = 0) (lo hi : ℕ) :
    segmentNnz (matrixUpdateEntry U r c u_hat) lo hi ≤ segmentNnz U lo hi := by
  rw [segmentNnz_def, segmentNnz_def]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  by_cases hs : lo ≤ s.1 ∧ s.1 < hi
  · rw [ite_eq_left hs, ite_eq_left hs]
    by_cases hsr : s = r
    · subst hsr
      rw [rowNnz_def, rowNnz_def]
      refine Finset.card_le_card fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, matrixUpdateEntry_apply] at hj ⊢
      by_cases hjc : j = c
      · subst hjc; exact hno.resolve_right (by simpa using hj)
      · simpa [hjc] using hj
    · rw [rowNnz_matrixUpdateEntry_of_ne U hsr c u_hat]
  · rw [ite_eq_right hs, ite_eq_right hs]

/-- Predicate on `t : SparseSegTree I R` asserting that replacing entry `(r, c)` of `U` with
`u_hat` keeps the nonzero count of the leaf containing `r` at most `R ^ 2`. -/
noncomputable def SparseSegTree.LeafCapacityPreserved {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) : SparseSegTree I R → Prop
  | .leaf lo hi _ => segmentNnz (matrixUpdateEntry U r c u_hat) lo hi ≤ R ^ 2
  | .node _ mid _ _ left right =>
    if r.1 < mid then left.LeafCapacityPreserved U r c u_hat
    else right.LeafCapacityPreserved U r c u_hat

/-- Whenever `U r c ≠ 0 ∨ u_hat = 0` (modifying an existing nonzero or zeroing an entry),
`LeafCapacityPreserved` holds unconditionally for any sparse-valid `SparseSegTree`. -/
theorem SparseSegTree.LeafCapacityPreserved.of_no_overflow {I R : ℕ}
    {U : Matrix (Fin I) (Fin R) ℝ} {t : SparseSegTree I R} (ht : t.IsSparseValid U)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) (hno : U r c ≠ 0 ∨ u_hat = 0) :
    t.LeafCapacityPreserved U r c u_hat := by
  induction ht with
  | leaf _ _ hcap _ =>
    exact le_trans (segmentNnz_matrixUpdateEntry_le_of_no_overflow U r c u_hat hno _ _) hcap
  | node _ _ _ _ _ _ _ _ _ _ ihl ihr =>
    dsimp only [SparseSegTree.LeafCapacityPreserved]
    split_ifs <;> [exact ihl; exact ihr]

/-- Path-based single-entry update on `SparseSegTree` (Algorithm 5): updates `rows` only at the
single leaf containing `r` and increments `leftGram` by `rankTwoEntryDelta U r c u_hat` only at
ancestors whose left subtree contains `r`. -/
noncomputable def SparseSegTree.updateEntry {I R : ℕ} (t : SparseSegTree I R)
    (U : Matrix (Fin I) (Fin R) ℝ) (r : Fin I) (c : Fin R) (u_hat : ℝ) : SparseSegTree I R :=
  match t with
  | .leaf lo hi rows => .leaf lo hi (updateLeafRows U r c u_hat rows)
  | .node lo mid hi leftGram left right =>
    if r.1 < mid then
      .node lo mid hi (leftGram + rankTwoEntryDelta U r c u_hat)
        (left.updateEntry U r c u_hat) right
    else
      .node lo mid hi leftGram left (right.updateEntry U r c u_hat)

@[simp, grind =]
theorem SparseSegTree.updateEntry_leaf {I R : ℕ} (lo hi : ℕ) (rows : List (Fin I))
    (U : Matrix (Fin I) (Fin R) ℝ) (r : Fin I) (c : Fin R) (u_hat : ℝ) :
    (SparseSegTree.leaf lo hi rows).updateEntry U r c u_hat =
      SparseSegTree.leaf lo hi (updateLeafRows U r c u_hat rows) := by rfl

@[simp, grind =]
theorem SparseSegTree.updateEntry_node {I R : ℕ} (lo mid hi : ℕ)
    (leftGram : Matrix (Fin R) (Fin R) ℝ) (left right : SparseSegTree I R)
    (U : Matrix (Fin I) (Fin R) ℝ) (r : Fin I) (c : Fin R) (u_hat : ℝ) :
    (SparseSegTree.node lo mid hi leftGram left right).updateEntry U r c u_hat =
      if r.1 < mid then
        SparseSegTree.node lo mid hi (leftGram + rankTwoEntryDelta U r c u_hat)
          (left.updateEntry U r c u_hat) right
      else
        SparseSegTree.node lo mid hi leftGram left (right.updateEntry U r c u_hat) := by rfl

@[simp, grind =]
theorem SparseSegTree.updateEntry_lo {I R : ℕ} (t : SparseSegTree I R)
    (U : Matrix (Fin I) (Fin R) ℝ) (r : Fin I) (c : Fin R) (u_hat : ℝ) :
    (t.updateEntry U r c u_hat).lo = t.lo := by
  cases t with
  | leaf => simp
  | node => simp only [SparseSegTree.updateEntry_node]; split_ifs <;> simp

@[simp, grind =]
theorem SparseSegTree.updateEntry_hi {I R : ℕ} (t : SparseSegTree I R)
    (U : Matrix (Fin I) (Fin R) ℝ) (r : Fin I) (c : Fin R) (u_hat : ℝ) :
    (t.updateEntry U r c u_hat).hi = t.hi := by
  cases t with
  | leaf => simp
  | node => simp only [SparseSegTree.updateEntry_node]; split_ifs <;> simp

@[simp, grind =]
theorem SparseSegTree.updateEntry_leafCount {I R : ℕ} (t : SparseSegTree I R)
    (U : Matrix (Fin I) (Fin R) ℝ) (r : Fin I) (c : Fin R) (u_hat : ℝ) :
    (t.updateEntry U r c u_hat).leafCount = t.leafCount := by
  induction t with
  | leaf => simp
  | node _ _ _ _ _ _ ihl ihr =>
    simp only [SparseSegTree.updateEntry_node]; split_ifs <;> simp [ihl, ihr]

@[simp, grind =]
theorem SparseSegTree.updateEntry_internalCount {I R : ℕ} (t : SparseSegTree I R)
    (U : Matrix (Fin I) (Fin R) ℝ) (r : Fin I) (c : Fin R) (u_hat : ℝ) :
    (t.updateEntry U r c u_hat).internalCount = t.internalCount := by
  induction t with
  | leaf => simp
  | node _ _ _ _ _ _ ihl ihr =>
    simp only [SparseSegTree.updateEntry_node]; split_ifs <;> simp [ihl, ihr]

@[simp, grind =]
theorem SparseSegTree.updateEntry_depth {I R : ℕ} (t : SparseSegTree I R)
    (U : Matrix (Fin I) (Fin R) ℝ) (r : Fin I) (c : Fin R) (u_hat : ℝ) :
    (t.updateEntry U r c u_hat).depth = t.depth := by
  induction t with
  | leaf => simp
  | node _ _ _ _ _ _ ihl ihr =>
    simp only [SparseSegTree.updateEntry_node]; split_ifs <;> simp [ihl, ihr]

@[simp, grind =]
theorem SparseSegTree.updateEntry_collectSegments {I R : ℕ} (t : SparseSegTree I R)
    (U : Matrix (Fin I) (Fin R) ℝ) (r : Fin I) (c : Fin R) (u_hat : ℝ) :
    (t.updateEntry U r c u_hat).collectSegments = t.collectSegments := by
  induction t with
  | leaf => simp
  | node _ _ _ _ _ _ ihl ihr =>
    simp only [SparseSegTree.updateEntry_node]; split_ifs <;> simp [ihl, ihr]

private lemma isSparseValid_matrixUpdateEntry_of_not_mem {I R : ℕ}
    {U : Matrix (Fin I) (Fin R) ℝ} {t : SparseSegTree I R} (ht : t.IsSparseValid U)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) (hnot : ¬ (t.lo ≤ r.1 ∧ r.1 < t.hi)) :
    t.IsSparseValid (matrixUpdateEntry U r c u_hat) := by
  induction ht with
  | leaf hlo hhi hcap hrows =>
    simp only [SparseSegTree.leaf_lo, SparseSegTree.leaf_hi] at hnot
    exact .leaf hlo hhi
      (by rwa [segmentNnz_matrixUpdateEntry_of_not_mem U r c u_hat hnot])
      (by rw [hrows, sparseLeafRows_matrixUpdateEntry_of_not_mem U r c u_hat hnot])
  | node h1 h2 hhi hl0 hl1 hr0 hr1 hlg _ _ ihl ihr =>
    simp only [SparseSegTree.node_lo, SparseSegTree.node_hi] at hnot
    exact .node h1 h2 hhi hl0 hl1 hr0 hr1
      (hlg.trans (segmentGram_matrixUpdateEntry_of_not_mem U r c u_hat (by omega)).symm)
      (ihl (by rw [hl0, hl1]; omega)) (ihr (by rw [hr0, hr1]; omega))

/-- **Correctness of path-based sparse update**: if `t.IsSparseValid U`, `t.lo ≤ r.1 < t.hi`, and
`t.LeafCapacityPreserved U r c u_hat`, then `(t.updateEntry U r c u_hat).IsSparseValid
(matrixUpdateEntry U r c u_hat)`. -/
theorem SparseSegTree.updateEntry_isSparseValid {I R : ℕ} {U : Matrix (Fin I) (Fin R) ℝ}
    {t : SparseSegTree I R} (ht : t.IsSparseValid U) {r : Fin I} (c : Fin R) (u_hat : ℝ)
    (hlo : t.lo ≤ r.1) (hhi : r.1 < t.hi) (hcap : t.LeafCapacityPreserved U r c u_hat) :
    (t.updateEntry U r c u_hat).IsSparseValid (matrixUpdateEntry U r c u_hat) := by
  induction ht with
  | leaf hlohi hhi_I _ hrows =>
    simp only [SparseSegTree.leaf_lo, SparseSegTree.leaf_hi] at hlo hhi
    dsimp only [SparseSegTree.LeafCapacityPreserved] at hcap
    rw [SparseSegTree.updateEntry_leaf]
    exact .leaf hlohi hhi_I hcap (hrows ▸ updateLeafRows_eq_sparseLeafRows U r c u_hat hlo hhi)
  | node h1 h2 hhi_I hl0 hl1 hr0 hr1 hlg hleft hright ihl ihr =>
    simp only [SparseSegTree.node_lo, SparseSegTree.node_hi] at hlo hhi
    dsimp only [SparseSegTree.LeafCapacityPreserved] at hcap
    rw [SparseSegTree.updateEntry_node]
    split_ifs at hcap ⊢ with hrmid
    · exact .node h1 h2 hhi_I (by rw [SparseSegTree.updateEntry_lo, hl0])
        (by rw [SparseSegTree.updateEntry_hi, hl1]) hr0 hr1
        (by rw [hlg, segmentGram_matrixUpdateEntry_of_mem U r c u_hat hlo hrmid])
        (ihl (hl0 ▸ hlo) (hl1 ▸ hrmid) hcap)
        (isSparseValid_matrixUpdateEntry_of_not_mem hright r c u_hat (by rw [hr0]; omega))
    · exact .node h1 h2 hhi_I hl0 hl1 (by rw [SparseSegTree.updateEntry_lo, hr0])
        (by rw [SparseSegTree.updateEntry_hi, hr1])
        (by rw [hlg, segmentGram_matrixUpdateEntry_of_not_mem U r c u_hat (by omega)])
        (isSparseValid_matrixUpdateEntry_of_not_mem hleft r c u_hat (by rw [hl1]; omega))
        (ihr (by rw [hr0]; omega) (hr1 ▸ hhi) hcap)

/-- Updates entry `(r, c)` of `srs : SparseRowSampler I R` to `u_hat` via in-place root-to-leaf
`SparseSegTree.updateEntry` (Algorithm 5) whenever leaf capacity `≤ R ^ 2` is preserved, falling
back to `buildSparseRowSampler` on leaf overflow. -/
noncomputable def SparseRowSampler.updateEntry {I R : ℕ} (srs : SparseRowSampler I R)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) : SparseRowSampler I R := by
  classical
  exact
    let U' := matrixUpdateEntry srs.U r c u_hat
    let t' := srs.tree.updateEntry srs.U r c u_hat
    if hcap : srs.tree.LeafCapacityPreserved srs.U r c u_hat then
      { U := U'
        hI := srs.hI
        hR := srs.hR
        tree := t'
        rootGram := srs.rootGram.map (· + rankTwoEntryDelta srs.U r c u_hat)
        root_lo := (srs.tree.updateEntry_lo srs.U r c u_hat).trans srs.root_lo
        root_hi := (srs.tree.updateEntry_hi srs.U r c u_hat).trans srs.root_hi
        valid := srs.tree.updateEntry_isSparseValid srs.valid c u_hat
          (srs.root_lo.symm ▸ Nat.zero_le r.1) (srs.root_hi.symm ▸ r.2) hcap
        rootGram_none_iff := by
          simp only [t', Option.map_eq_none_iff, SparseSegTree.updateEntry_internalCount]
          exact srs.rootGram_none_iff
        rootGram_some_eq := fun G hG ↦ by
          rcases hrg : srs.rootGram with _ | G0
          · simp [hrg] at hG
          · simp only [hrg, Option.map_some, Option.some.injEq] at hG
            subst hG
            rw [srs.rootGram_some_eq G0 hrg,
              segmentGram_matrixUpdateEntry_of_mem srs.U r c u_hat (Nat.zero_le r.1) r.2] }
    else
      buildSparseRowSampler U' srs.hI srs.hR

@[simp, grind =]
theorem SparseRowSampler.updateEntry_U {I R : ℕ} (srs : SparseRowSampler I R)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) :
    (srs.updateEntry r c u_hat).U = matrixUpdateEntry srs.U r c u_hat := by
  classical
  unfold SparseRowSampler.updateEntry
  dsimp only
  split_ifs
  · rfl
  · rw [buildSparseRowSampler_U]

/-- When `srs.tree.LeafCapacityPreserved srs.U r c u_hat` holds, `srs.updateEntry` performs an
in-place path update preserving segments, leaf count, depth, and optional `rootGram` shape. -/
theorem SparseRowSampler.updateEntry_of_leafCapacityPreserved {I R : ℕ}
    (srs : SparseRowSampler I R) (r : Fin I) (c : Fin R) (u_hat : ℝ)
    (hcap : srs.tree.LeafCapacityPreserved srs.U r c u_hat) :
    let srs' := srs.updateEntry r c u_hat
    srs'.tree = srs.tree.updateEntry srs.U r c u_hat ∧
    srs'.rootGram = srs.rootGram.map (· + rankTwoEntryDelta srs.U r c u_hat) ∧
    srs'.tree.depth = srs.tree.depth ∧
    srs'.tree.leafCount = srs.tree.leafCount ∧
    srs'.segments = srs.segments := by
  classical
  unfold SparseRowSampler.updateEntry
  rw [dite_eq_left hcap]
  refine ⟨rfl, rfl, SparseSegTree.updateEntry_depth .., SparseSegTree.updateEntry_leafCount .., ?_⟩
  rw [SparseRowSampler.segments_def, SparseRowSampler.segments_def,
    SparseSegTree.updateEntry_collectSegments]

/-- Modifying a nonzero entry (`srs.U r c ≠ 0`) or zeroing an entry (`u_hat = 0`) always uses the
in-place root-to-leaf path update (`Algorithm 5`) without rebuilding. -/
theorem SparseRowSampler.updateEntry_of_no_overflow {I R : ℕ}
    (srs : SparseRowSampler I R) (r : Fin I) (c : Fin R) (u_hat : ℝ)
    (hno : srs.U r c ≠ 0 ∨ u_hat = 0) :
    let srs' := srs.updateEntry r c u_hat
    srs'.tree = srs.tree.updateEntry srs.U r c u_hat ∧
    srs'.rootGram = srs.rootGram.map (· + rankTwoEntryDelta srs.U r c u_hat) ∧
    srs'.tree.depth = srs.tree.depth ∧
    srs'.tree.leafCount = srs.tree.leafCount ∧
    srs'.segments = srs.segments :=
  srs.updateEntry_of_leafCapacityPreserved r c u_hat
    (SparseSegTree.LeafCapacityPreserved.of_no_overflow srs.valid r c u_hat hno)

/-! ### 2. Sparse Complexity Counters, Asymptotic Bounds, and Erratum 2 Witness -/

/-- Exact scalar arithmetic operation count for constructing `SparseRowSampler`: row-major scan
(`matrixNnz U`) + sparse leaf rank-1 updates (`2 * R * matrixNnz U`) + bottom-up internal `R × R`
additions (`(L - 1) * R ^ 2`). -/
noncomputable def sparseBuildOps {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) : ℕ :=
  matrixNnz U + 2 * R * matrixNnz U + ((sparseGreedySegments U).length - 1) * R ^ 2

theorem sparseBuildOps_def {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    sparseBuildOps U =
      matrixNnz U + 2 * R * matrixNnz U + ((sparseGreedySegments U).length - 1) * R ^ 2 := by rfl

/-- Non-asymptotic single-matrix construction bound: `sparseBuildOps U ≤ 4 * R * matrixNnz U`. -/
theorem sparseBuildOps_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    sparseBuildOps U ≤ 4 * R * matrixNnz U := by
  rw [sparseBuildOps_def]
  rcases eq_or_ne R 0 with rfl | hR0
  · have hM0 : matrixNnz U = 0 := le_antisymm (by simpa using matrixNnz_le U) (Nat.zero_le _)
    simp [hM0]
  · rcases eq_or_ne R 1 with rfl | hR1
    · have hpred := sparseGreedySegments_pred_mul_le U; omega
    · have hR2 : 2 ≤ R := by omega
      have hsq := sparseGreedySegments_pred_mul_sq_le U; nlinarith

/-- Persistent scalar storage counter matching `SparseRowSampler.storageScalars`: leaf nonzero
entries (`matrixNnz U`) plus internal `leftGram`s and optional `rootGram` (`0` when `L ≤ 1`,
`L * R ^ 2` when `1 < L`). -/
noncomputable def sparseStorageScalars {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) : ℕ :=
  let L := (sparseGreedySegments U).length
  matrixNnz U + (if L ≤ 1 then 0 else L * R ^ 2)

theorem sparseStorageScalars_def {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    sparseStorageScalars U =
      matrixNnz U +
        (if (sparseGreedySegments U).length ≤ 1 then 0
         else (sparseGreedySegments U).length * R ^ 2) := by rfl

/-- `(buildSparseRowSampler U hI hR).storageScalars` equals `sparseStorageScalars U`. -/
theorem buildSparseRowSampler_storageScalars {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) :
    (buildSparseRowSampler U hI hR).storageScalars = sparseStorageScalars U := by
  rw [SparseRowSampler.storageScalars_def, buildSparseRowSampler_U, buildSparseRowSampler_tree,
    sparseStorageScalars_def]
  have hic := buildSparseSegTree_internalCount U hI hR
  have hpos := sparseGreedySegments_length_pos U hI hR
  have hnone : (buildSparseRowSampler U hI hR).rootGram.isSome =
      decide (1 < (sparseGreedySegments U).length) := by
    rcases hrg : (buildSparseRowSampler U hI hR).rootGram with _ | G
    · have h0 := (buildSparseRowSampler U hI hR).rootGram_none_iff.mp hrg
      rw [buildSparseRowSampler_tree, hic] at h0
      have hle : (sparseGreedySegments U).length ≤ 1 := by omega
      simp [not_lt.mpr hle]
    · have hne : (buildSparseRowSampler U hI hR).tree.internalCount ≠ 0 := fun h0 ↦ by
        have := (buildSparseRowSampler U hI hR).rootGram_none_iff.mpr h0
        rw [hrg] at this; cases this
      rw [buildSparseRowSampler_tree, hic] at hne
      have hgt : 1 < (sparseGreedySegments U).length := by omega
      simp [hgt]
  rw [hic, hnone]
  by_cases hle : (sparseGreedySegments U).length ≤ 1
  · have hlt : ¬ (1 < (sparseGreedySegments U).length) := not_lt.mpr hle
    simp [hle, hlt, Nat.sub_eq_zero_of_le hle]
  · have hgt : 1 < (sparseGreedySegments U).length := lt_of_not_ge hle
    simp only [hle, hgt, decide_true, ↓reduceIte, Nat.sub_add_cancel hgt.le]

/-- When `matrixNnz U ≤ R ^ 2`, `0` partial Gram matrices are stored. -/
theorem sparseStorageScalars_of_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) (hle : matrixNnz U ≤ R ^ 2) :
    sparseStorageScalars U = matrixNnz U := by
  rw [sparseStorageScalars_def, sparseGreedySegments_length_eq_one_of_le U hI hR hle]; simp

/-- Non-asymptotic single-matrix storage bound: `sparseStorageScalars U ≤ 4 * matrixNnz U`. -/
theorem sparseStorageScalars_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    sparseStorageScalars U ≤ 4 * matrixNnz U := by
  rw [sparseStorageScalars_def]
  split_ifs with hle
  · omega
  · have hgt : 1 < (sparseGreedySegments U).length := lt_of_not_ge hle
    have hpred := sparseGreedySegments_pred_mul_sq_le U
    have hovf := (sparseGreedySegments_chain_overflow U (m := 0) hgt).2
    simp only [Nat.zero_add] at hovf
    have hseg_le : segmentNnz U ((sparseGreedySegments U)[0]).1
        ((sparseGreedySegments U)[1]).2 ≤ matrixNnz U := by
      rw [← segmentNnz_zero_self]
      have hm1 := sparseGreedySegments_mem_spec U (List.getElem_mem hgt)
      exact segmentNnz_mono U (Nat.zero_le _) hm1.2.1
    have hR2 : R ^ 2 ≤ matrixNnz U := by omega
    have hmul : (sparseGreedySegments U).length * R ^ 2 =
        ((sparseGreedySegments U).length - 1) * R ^ 2 + R ^ 2 := by
      cases hlen : (sparseGreedySegments U).length with
      | zero => omega
      | succ n => simp [Nat.succ_mul]
    omega

/-- Worst-case per-query scalar arithmetic operation count for `SparseRowSampler`: internal branch
evaluations along `Nat.clog 2 L` levels plus sparse leaf matrix-vector multiply and scan. -/
noncomputable def sparseQueryOps {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) : ℕ :=
  let L := (sparseGreedySegments U).length
  let d := Nat.clog 2 L
  let leafNnz := ((sparseGreedySegments U).map fun seg ↦ segmentNnz U seg.1 seg.2).foldr max 0
  if I = 0 ∨ R = 0 then 0
  else d * (4 * R ^ 2 + 2) + (if d = 0 then 0 else 4 * R ^ 2) + 6 * leafNnz

theorem sparseQueryOps_def {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    sparseQueryOps U =
      let L := (sparseGreedySegments U).length
      let d := Nat.clog 2 L
      let leafNnz := ((sparseGreedySegments U).map fun seg ↦ segmentNnz U seg.1 seg.2).foldr max 0
      if I = 0 ∨ R = 0 then 0
      else d * (4 * R ^ 2 + 2) + (if d = 0 then 0 else 4 * R ^ 2) + 6 * leafNnz := by rfl

private theorem foldr_max_le {l : List ℕ} {B : ℕ} (hl : ∀ x ∈ l, x ≤ B) :
    l.foldr max 0 ≤ B := by
  induction l with
  | nil => exact Nat.zero_le B
  | cons a t ih =>
    simp only [List.foldr_cons, max_le_iff]
    exact ⟨hl a (List.mem_cons_self ..), ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)⟩

/-- Non-asymptotic sparse query operation bound:
`sparseQueryOps U ≤ 16 * (R ^ 2 * Nat.clog 2 ((I + R - 1) / R) + R ^ 2)`. -/
theorem sparseQueryOps_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    sparseQueryOps U ≤ 16 * (R ^ 2 * Nat.clog 2 ((I + R - 1) / R) + R ^ 2) := by
  rw [sparseQueryOps_def]
  dsimp only
  by_cases hIR : I = 0 ∨ R = 0
  · rw [ite_eq_left hIR]; exact Nat.zero_le _
  · rw [ite_eq_right hIR]
    push Not at hIR
    have hR : 0 < R := Nat.pos_of_ne_zero hIR.2
    have h1R2 : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R hR
    set d := Nat.clog 2 (sparseGreedySegments U).length
    set K := Nat.clog 2 ((I + R - 1) / R)
    have hdK : d ≤ K + 1 := sparseGreedySegments_clog_le U
    have hleaf : ((sparseGreedySegments U).map fun seg ↦ segmentNnz U seg.1 seg.2).foldr max 0 ≤
        R ^ 2 := by
      refine foldr_max_le fun x hx ↦ ?_
      obtain ⟨seg, hseg, rfl⟩ := List.mem_map.mp hx
      exact (sparseGreedySegments_mem_spec U hseg).2.2
    have hbranch : d * (4 * R ^ 2 + 2) ≤ 6 * (R ^ 2 * K) + 6 * R ^ 2 := by
      calc d * (4 * R ^ 2 + 2) ≤ d * (6 * R ^ 2) := Nat.mul_le_mul_left d (by omega)
        _ ≤ (K + 1) * (6 * R ^ 2) := Nat.mul_le_mul_right _ hdK
        _ = 6 * (R ^ 2 * K) + 6 * R ^ 2 := by ring
    have hroot : (if d = 0 then 0 else 4 * R ^ 2) ≤ 4 * R ^ 2 := by split_ifs <;> omega
    have h6 : 6 * ((sparseGreedySegments U).map fun seg ↦
        segmentNnz U seg.1 seg.2).foldr max 0 ≤ 6 * R ^ 2 :=
      Nat.mul_le_mul_left 6 hleaf
    rw [show 16 * (R ^ 2 * K + R ^ 2) = 16 * (R ^ 2 * K) + 16 * R ^ 2 by ring]
    omega

/-- Worst-case scalar arithmetic operation count for updating a single entry of `U` along a
root-to-leaf path when leaf capacity `≤ R ^ 2` is preserved (`(4 * R + 3)` leaf/root row/col ops +
`d * (2 * R + 1)` ancestor ops; see `SparseRowSampler.updateEntryOps` for both branches including
overflow rebuild). -/
noncomputable def sparseSingleUpdateOps {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) : ℕ :=
  if I = 0 ∨ R = 0 then 0
  else (4 * R + 3) + Nat.clog 2 (sparseGreedySegments U).length * (2 * R + 1)

theorem sparseSingleUpdateOps_def {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    sparseSingleUpdateOps U =
      if I = 0 ∨ R = 0 then 0
      else (4 * R + 3) + Nat.clog 2 (sparseGreedySegments U).length * (2 * R + 1) := by rfl

/-- Non-asymptotic single-entry update bound:
`sparseSingleUpdateOps U ≤ 10 * R * (Nat.clog 2 ((I + R - 1) / R) + 1)`. -/
theorem sparseSingleUpdateOps_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    sparseSingleUpdateOps U ≤ 10 * R * (Nat.clog 2 ((I + R - 1) / R) + 1) := by
  rw [sparseSingleUpdateOps_def]
  split_ifs with hIR
  · exact Nat.zero_le _
  · push Not at hIR
    have hR : 1 ≤ R := Nat.pos_of_ne_zero hIR.2
    have hdK := sparseGreedySegments_clog_le U
    set K := Nat.clog 2 ((I + R - 1) / R)
    have hanc : Nat.clog 2 (sparseGreedySegments U).length * (2 * R + 1) ≤ (K + 1) * (3 * R) :=
      Nat.mul_le_mul hdK (by omega)
    nlinarith

/-- Non-asymptotic `N`-matrix construction operation bound:
`∑ j, sparseBuildOps (U j) ≤ 4 * R * ∑ j, matrixNnz (U j)`. -/
theorem sum_sparseBuildOps_le {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) :
    (∑ j : Fin N, sparseBuildOps (U j)) ≤ 4 * R * ∑ j : Fin N, matrixNnz (U j) := by
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ sparseBuildOps_le (U j)

/-- Non-asymptotic `N`-matrix persistent storage bound:
`∑ j, sparseStorageScalars (U j) ≤ 4 * ∑ j, matrixNnz (U j)`. -/
theorem sum_sparseStorageScalars_le {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) :
    (∑ j : Fin N, sparseStorageScalars (U j)) ≤ 4 * ∑ j : Fin N, matrixNnz (U j) := by
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ sparseStorageScalars_le (U j)

private theorem nat_clog_two_le_real_log_local {K : ℕ} (hK : 1 ≤ K) :
    (Nat.clog 2 K : ℝ) ≤ (2 / Real.log 2) * Real.log (K : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hK1 : K = 1
  · subst hK1; simp
  · have hK2 : 2 ≤ K := by omega
    have hc_pos : 0 < Nat.clog 2 K := Nat.clog_pos one_lt_two hK2
    have hpow : (2 : ℝ) ^ (Nat.clog 2 K - 1) ≤ (K : ℝ) := by
      exact_mod_cast (Nat.pow_lt_of_lt_clog (Nat.sub_lt hc_pos Nat.one_pos)).le
    have hlog_pow : ((Nat.clog 2 K - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (K : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
    have hlog2_le : Real.log 2 ≤ Real.log (K : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hK2)
    rw [Nat.cast_sub hc_pos, Nat.cast_one] at hlog_pow
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    linarith

/-- Single-matrix asymptotic construction bound `sparseBuildOps U = O(R * matrixNnz U)`. -/
theorem sparseBuildOps_isBigO :
    (fun p : Σ (I R : ℕ), Matrix (Fin I) (Fin R) ℝ ↦ (sparseBuildOps p.2.2 : ℝ))
      =O[⊤]
    (fun p : Σ (I R : ℕ), Matrix (Fin I) (Fin R) ℝ ↦
      (p.2.1 : ℝ) * (matrixNnz p.2.2 : ℝ)) := by
  rw [Asymptotics.isBigO_top]
  refine ⟨4, fun p ↦ ?_⟩
  have hle : (sparseBuildOps p.2.2 : ℝ) ≤ 4 * ((p.2.1 : ℝ) * (matrixNnz p.2.2 : ℝ)) := by
    rw [← mul_assoc]; exact_mod_cast sparseBuildOps_le p.2.2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hle

/-- Single-matrix asymptotic storage bound `sparseStorageScalars U = O(matrixNnz U)`. -/
theorem sparseStorageScalars_isBigO :
    (fun p : Σ (I R : ℕ), Matrix (Fin I) (Fin R) ℝ ↦ (sparseStorageScalars p.2.2 : ℝ))
      =O[⊤]
    (fun p : Σ (I R : ℕ), Matrix (Fin I) (Fin R) ℝ ↦ (matrixNnz p.2.2 : ℝ)) := by
  rw [Asymptotics.isBigO_top]
  refine ⟨4, fun p ↦ ?_⟩
  have hle : (sparseStorageScalars p.2.2 : ℝ) ≤ 4 * (matrixNnz p.2.2 : ℝ) := by
    exact_mod_cast sparseStorageScalars_le p.2.2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hle

/-- Single-matrix asymptotic query bound `sparseQueryOps U = O(R^2 * log ⌈I/R⌉ + R^2)`. -/
theorem sparseQueryOps_isBigO_log :
    (fun p : Σ (I R : ℕ), Matrix (Fin I) (Fin R) ℝ ↦ (sparseQueryOps p.2.2 : ℝ))
      =O[𝓟 {p : Σ (I R : ℕ), Matrix (Fin I) (Fin R) ℝ | 0 < p.1 ∧ 0 < p.2.1}]
    (fun p : Σ (I R : ℕ), Matrix (Fin I) (Fin R) ℝ ↦
      (p.2.1 : ℝ) ^ 2 * Real.log (((p.1 + p.2.1 - 1) / p.2.1 : ℕ) : ℝ) + (p.2.1 : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_principal]
  refine ⟨16 * (2 / Real.log 2 + 1), fun p ⟨hI, hR⟩ ↦ ?_⟩
  set K := (p.1 + p.2.1 - 1) / p.2.1
  have hK1 : 1 ≤ K := Nat.div_pos (by omega) hR
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK1)
  have hclog := nat_clog_two_le_real_log_local hK1
  have hq : (sparseQueryOps p.2.2 : ℝ) ≤
      16 * ((p.2.1 : ℝ) ^ 2 * (Nat.clog 2 K : ℝ) + (p.2.1 : ℝ) ^ 2) := by
    exact_mod_cast sparseQueryOps_le p.2.2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have h1 : (p.2.1 : ℝ) ^ 2 * (Nat.clog 2 K : ℝ) ≤
      (2 / Real.log 2 + 1) * ((p.2.1 : ℝ) ^ 2 * Real.log (K : ℝ)) := by nlinarith
  have h2 : (p.2.1 : ℝ) ^ 2 ≤ (2 / Real.log 2 + 1) * (p.2.1 : ℝ) ^ 2 := by
    nlinarith [div_pos zero_lt_two hlog2_pos, sq_nonneg (p.2.1 : ℝ)]
  linarith

/-- Single-matrix asymptotic single-entry update bound
`sparseSingleUpdateOps U = O(R * (log ⌈I/R⌉ + 1))`. -/
theorem sparseSingleUpdateOps_isBigO_log :
    (fun p : Σ (I R : ℕ), Matrix (Fin I) (Fin R) ℝ ↦ (sparseSingleUpdateOps p.2.2 : ℝ))
      =O[𝓟 {p : Σ (I R : ℕ), Matrix (Fin I) (Fin R) ℝ | 0 < p.1 ∧ 0 < p.2.1}]
    (fun p : Σ (I R : ℕ), Matrix (Fin I) (Fin R) ℝ ↦
      (p.2.1 : ℝ) * (Real.log (((p.1 + p.2.1 - 1) / p.2.1 : ℕ) : ℝ) + 1)) := by
  rw [Asymptotics.isBigO_principal]
  refine ⟨10 * (2 / Real.log 2 + 1), fun p ⟨hI, hR⟩ ↦ ?_⟩
  set K := (p.1 + p.2.1 - 1) / p.2.1
  have hK1 : 1 ≤ K := Nat.div_pos (by omega) hR
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK1)
  have hclog := nat_clog_two_le_real_log_local hK1
  have hu : (sparseSingleUpdateOps p.2.2 : ℝ) ≤
      10 * (p.2.1 : ℝ) * ((Nat.clog 2 K : ℝ) + 1) := by
    exact_mod_cast sparseSingleUpdateOps_le p.2.2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have h1 : (Nat.clog 2 K : ℝ) + 1 ≤ (2 / Real.log 2 + 1) * (Real.log (K : ℝ) + 1) := by
    nlinarith [div_pos zero_lt_two hlog2_pos]
  nlinarith

/-- `N`-matrix asymptotic construction time bound:
`∑ j, sparseBuildOps (U j) = O(R * ∑ j, matrixNnz (U j))`. -/
theorem sum_sparseBuildOps_isBigO {N : ℕ} :
    (fun p : Σ (I : Fin N → ℕ) (R : ℕ), ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ ↦
      (∑ j : Fin N, sparseBuildOps (p.2.2 j) : ℝ))
      =O[⊤]
    (fun p : Σ (I : Fin N → ℕ) (R : ℕ), ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ ↦
      (p.2.1 : ℝ) * ∑ j : Fin N, (matrixNnz (p.2.2 j) : ℝ)) := by
  rw [Asymptotics.isBigO_top]
  refine ⟨4, fun p ↦ ?_⟩
  have hle : (∑ j : Fin N, (sparseBuildOps (p.2.2 j) : ℝ)) ≤
      4 * ((p.2.1 : ℝ) * ∑ j : Fin N, (matrixNnz (p.2.2 j) : ℝ)) := by
    rw [← mul_assoc]; exact_mod_cast sum_sparseBuildOps_le p.2.2
  have hrhs_nn : 0 ≤ (p.2.1 : ℝ) * ∑ j : Fin N, (matrixNnz (p.2.2 j) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _),
    Real.norm_of_nonneg hrhs_nn]
  exact hle

/-- `N`-matrix asymptotic persistent storage bound:
`∑ j, sparseStorageScalars (U j) = O(∑ j, matrixNnz (U j))`. -/
theorem sum_sparseStorageScalars_isBigO {N : ℕ} :
    (fun p : Σ (I : Fin N → ℕ) (R : ℕ), ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ ↦
      (∑ j : Fin N, sparseStorageScalars (p.2.2 j) : ℝ))
      =O[⊤]
    (fun p : Σ (I : Fin N → ℕ) (R : ℕ), ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ ↦
      ∑ j : Fin N, (matrixNnz (p.2.2 j) : ℝ)) := by
  rw [Asymptotics.isBigO_top]
  refine ⟨4, fun p ↦ ?_⟩
  have hle : (∑ j : Fin N, (sparseStorageScalars (p.2.2 j) : ℝ)) ≤
      4 * ∑ j : Fin N, (matrixNnz (p.2.2 j) : ℝ) := by
    exact_mod_cast sum_sparseStorageScalars_le p.2.2
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
  exact hle

/-! ### 3. Appendix A.8 Depth-vs-Leaf-Count Erratum Witness (`16 × 2`) -/

/-- Concrete `16 × 2` all-ones matrix for the Appendix A.8 depth-vs-leaf-count erratum witness. -/
def erratumSparseDepthU : Matrix (Fin 16) (Fin 2) ℝ := Matrix.of 1

private theorem erratumSparseDepthU_rowNnz (s : Fin 16) : rowNnz erratumSparseDepthU s = 2 := by
  rw [rowNnz_def, Finset.card_filter, Fin.sum_univ_two]
  norm_num [erratumSparseDepthU]

/-- **Erratum 2 witness (Appendix A.8, `neurips_2023.tex` lines 1633–1645)**: on the `16 × 2`
all-ones matrix `erratumSparseDepthU`, `matrixNnz = 32`, `L = 8` greedy leaves, and the balanced
sparse tree has `depth = 3 < 8 < 9 = ⌈nnz(U) / R^2⌉ + 1`, refuting the paper's conflation of
tree depth with leaf count `⌈nnz(U) / R^2⌉ + 1` while verifying logarithmic depth `Nat.clog 2 8 =
3 = Nat.clog 2 ⌈16 / 2⌉`. -/
theorem erratumSparseDepth_witness :
    let t := buildSparseSegTree erratumSparseDepthU (by decide) (by decide)
    matrixNnz erratumSparseDepthU = 32 ∧
    (sparseGreedySegments erratumSparseDepthU).length = 8 ∧
    t.depth = 3 ∧
    (matrixNnz erratumSparseDepthU + 2 ^ 2 - 1) / 2 ^ 2 + 1 = 9 ∧
    t.depth < (sparseGreedySegments erratumSparseDepthU).length ∧
    (sparseGreedySegments erratumSparseDepthU).length <
      (matrixNnz erratumSparseDepthU + 2 ^ 2 - 1) / 2 ^ 2 + 1 ∧
    t.depth = Nat.clog 2 ((16 + 2 - 1) / 2) := by
  intro t
  have hnnz : matrixNnz erratumSparseDepthU = 32 := by
    rw [matrixNnz_def]
    simp [erratumSparseDepthU_rowNnz]
  have hseg_val (lo hi : ℕ) :
      segmentNnz erratumSparseDepthU lo hi =
        (if lo ≤ 0 ∧ 0 < hi then 2 else 0) + (if lo ≤ 1 ∧ 1 < hi then 2 else 0) +
        (if lo ≤ 2 ∧ 2 < hi then 2 else 0) + (if lo ≤ 3 ∧ 3 < hi then 2 else 0) +
        (if lo ≤ 4 ∧ 4 < hi then 2 else 0) + (if lo ≤ 5 ∧ 5 < hi then 2 else 0) +
        (if lo ≤ 6 ∧ 6 < hi then 2 else 0) + (if lo ≤ 7 ∧ 7 < hi then 2 else 0) +
        (if lo ≤ 8 ∧ 8 < hi then 2 else 0) + (if lo ≤ 9 ∧ 9 < hi then 2 else 0) +
        (if lo ≤ 10 ∧ 10 < hi then 2 else 0) + (if lo ≤ 11 ∧ 11 < hi then 2 else 0) +
        (if lo ≤ 12 ∧ 12 < hi then 2 else 0) + (if lo ≤ 13 ∧ 13 < hi then 2 else 0) +
        (if lo ≤ 14 ∧ 14 < hi then 2 else 0) + (if lo ≤ 15 ∧ 15 < hi then 2 else 0) := by
    rw [segmentNnz_def]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero,
      erratumSparseDepthU_rowNnz]
    norm_num
    ring
  let target : List (ℕ × ℕ) :=
    [(0, 2), (2, 4), (4, 6), (6, 8), (8, 10), (10, 12), (12, 14), (14, 16)]
  have hsegs : sparseGreedySegments erratumSparseDepthU = target := by
    refine (eq_sparseGreedySegments_of_greedy erratumSparseDepthU (by decide) (by decide) target
      (by decide) (by decide) (by decide) ?_ ?_ ?_).symm
    · intro p hp
      simp only [target, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · rw [hseg_val]; decide
    · intro m hm
      match m with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl
    · intro p hp hlt
      simp only [target, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hseg_val]; decide
      · rw [hseg_val]; decide
      · rw [hseg_val]; decide
      · rw [hseg_val]; decide
      · rw [hseg_val]; decide
      · rw [hseg_val]; decide
      · rw [hseg_val]; decide
      · exfalso; dsimp at hlt; omega
  have hlen : (sparseGreedySegments erratumSparseDepthU).length = 8 := by rw [hsegs]; decide
  have hdepth : t.depth = 3 := by
    dsimp [t]
    rw [buildSparseSegTree_depth_eq, hlen]
    decide
  exact ⟨hnnz, hlen, hdepth, by rw [hnnz]; decide, by rw [hdepth, hlen]; decide,
    by rw [hlen, hnnz]; decide, by rw [hdepth]; decide⟩

/-! ### 4. Concrete Non-Degenerate `8 × 2` Sparse Witness -/

/-- Concrete `8 × 2` sparse matrix containing zero rows (`1` and `4`), single-nonzero rows (`3`
and `7`), and two-nonzero rows (`0, 2, 5, 6`), requiring three greedy leaves `[0, 3), [3, 6),
[6, 8)`. -/
def sparseWitnessU : Matrix (Fin 8) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 2
    | 1, _ => 0
    | 2, 0 => 3 | 2, 1 => -1
    | 3, 0 => 2 | 3, 1 => 0
    | 4, _ => 0
    | 5, 0 => 1 | 5, 1 => 1
    | 6, 0 => -1 | 6, 1 => 2
    | _, 0 => 0 | _, _ => 3

/-- Concrete query vector `h = (1, 2)` for `sparseWitnessU`. -/
def sparseWitnessH : Fin 2 → ℝ := fun r ↦ if r = 0 then 1 else 2

/-- Concrete `SparseRowSampler 8 2` built from `sparseWitnessU`. -/
noncomputable def sparseWitnessSampler : SparseRowSampler 8 2 :=
  buildSparseRowSampler sparseWitnessU (by decide) (by decide)

private theorem sparseWitnessU_rowNnz (s : Fin 8) :
    rowNnz sparseWitnessU s =
      match s.1 with
      | 0 => 2 | 1 => 0 | 2 => 2 | 3 => 1 | 4 => 0 | 5 => 2 | 6 => 2 | _ => 1 := by
  rw [rowNnz_def, Finset.card_filter, Fin.sum_univ_two]
  fin_cases s <;> norm_num [sparseWitnessU]

/-- Verification of nonzero count (`10`), three greedy segments `[(0, 3), (3, 6), (6, 8)]`,
tree metrics (`leafCount = 3`, `internalCount = 2`, `depth = 2`), cached `rootGram`, in-place
path-based `updateEntry`, and storage/build bounds on `sparseWitnessU`. -/
theorem sparseWitness_metrics :
    matrixNnz sparseWitnessU = 10 ∧
    sparseGreedySegments sparseWitnessU = [(0, 3), (3, 6), (6, 8)] ∧
    sparseWitnessSampler.tree.leafCount = 3 ∧
    sparseWitnessSampler.tree.internalCount = 2 ∧
    sparseWitnessSampler.tree.depth = 2 ∧
    sparseWitnessSampler.storageScalars = 22 ∧
    sparseStorageScalars sparseWitnessU = 22 ∧
    sparseStorageScalars sparseWitnessU ≤ 4 * matrixNnz sparseWitnessU ∧
    sparseBuildOps sparseWitnessU = 58 ∧
    sparseBuildOps sparseWitnessU ≤ 4 * 2 * matrixNnz sparseWitnessU ∧
    (sparseWitnessSampler.updateEntry 0 1 5).tree.depth = 2 ∧
    (sparseWitnessSampler.updateEntry 0 1 5).segments = [(0, 3), (3, 6), (6, 8)] := by
  have hseg_eval (lo hi : ℕ) : segmentNnz sparseWitnessU lo hi =
      (if lo ≤ 0 ∧ 0 < hi then 2 else 0) + (if lo ≤ 2 ∧ 2 < hi then 2 else 0) +
      (if lo ≤ 3 ∧ 3 < hi then 1 else 0) + (if lo ≤ 5 ∧ 5 < hi then 2 else 0) +
      (if lo ≤ 6 ∧ 6 < hi then 2 else 0) + (if lo ≤ 7 ∧ 7 < hi then 1 else 0) := by
    rw [segmentNnz_def, Fin.sum_univ_eight]
    simp only [sparseWitnessU_rowNnz]
    norm_num
  have hnnz : matrixNnz sparseWitnessU = 10 := by
    rw [← segmentNnz_zero_self, hseg_eval]; decide
  let target : List (ℕ × ℕ) := [(0, 3), (3, 6), (6, 8)]
  have hsegs : sparseGreedySegments sparseWitnessU = target := by
    refine (eq_sparseGreedySegments_of_greedy sparseWitnessU (by decide) (by decide) target
      (by decide) (by decide) (by decide) ?_ ?_ ?_).symm
    · intro p hp
      simp only [target, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> · rw [hseg_eval]; decide
    · intro m hm
      match m with | 0 => rfl | 1 => rfl
    · intro p hp hlt
      simp only [target, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · rw [hseg_eval]; decide
      · rw [hseg_eval]; decide
      · exfalso; dsimp at hlt; omega
  have htree : sparseWitnessSampler.tree =
      buildSparseSegTree sparseWitnessU (by decide) (by decide) :=
    buildSparseRowSampler_tree sparseWitnessU (by decide) (by decide)
  have hlc : sparseWitnessSampler.tree.leafCount = 3 := by
    rw [htree, buildSparseSegTree_leafCount, hsegs]; decide
  have hic : sparseWitnessSampler.tree.internalCount = 2 := by
    rw [htree, buildSparseSegTree_internalCount, hsegs]; decide
  have hdepth : sparseWitnessSampler.tree.depth = 2 := by
    rw [htree, buildSparseSegTree_depth_eq, hsegs]; decide
  have hstor_srs : sparseWitnessSampler.storageScalars = 22 := by
    rw [sparseWitnessSampler, buildSparseRowSampler_storageScalars, sparseStorageScalars_def,
      hnnz, hsegs]
    decide
  have hstor : sparseStorageScalars sparseWitnessU = 22 := by
    rw [sparseStorageScalars_def, hnnz, hsegs]; decide
  have hbuild : sparseBuildOps sparseWitnessU = 58 := by
    rw [sparseBuildOps_def, hnnz, hsegs]; decide
  have hno01 : sparseWitnessSampler.U 0 1 ≠ 0 ∨ (5 : ℝ) = 0 := Or.inl (by
    rw [sparseWitnessSampler, buildSparseRowSampler_U]
    norm_num [sparseWitnessU])
  obtain ⟨_, _, hud, _, husegs⟩ := sparseWitnessSampler.updateEntry_of_no_overflow 0 1 5 hno01
  have hsegs_srs : sparseWitnessSampler.segments = [(0, 3), (3, 6), (6, 8)] := by
    rw [sparseWitnessSampler, buildSparseRowSampler_segments, hsegs]
  exact ⟨hnnz, hsegs, hlc, hic, hdepth, hstor_srs, hstor, sparseStorageScalars_le sparseWitnessU,
    hbuild, sparseBuildOps_le sparseWitnessU, hud.trans hdepth, husegs.trans hsegs_srs⟩

/-- Exact inversion agreement everywhere on `[0, 1)` for `sparseWitnessSampler`, together with
concrete draws across all three sparse leaves skipping zero rows `1` and `4`. -/
theorem sparseWitness_exactness :
    rowNormConst sparseWitnessH sparseWitnessU (Matrix.of 1) = 84 ∧
    (∀ d ∈ Set.Ico (0 : ℝ) 1,
      sparseQuerySample sparseWitnessSampler sparseWitnessH d =
        exactInversionSample (by decide) (rowDist sparseWitnessH sparseWitnessU (Matrix.of 1)) d) ∧
    sparseQuerySample sparseWitnessSampler sparseWitnessH 0 = 0 ∧
    sparseQuerySample sparseWitnessSampler sparseWitnessH (25 / 84) = 2 ∧
    sparseQuerySample sparseWitnessSampler sparseWitnessH (30 / 84) = 5 ∧
    sparseQuerySample sparseWitnessSampler sparseWitnessH (50 / 84) = 7 := by
  have hU : sparseWitnessSampler.U = sparseWitnessU :=
    buildSparseRowSampler_U sparseWitnessU (by decide) (by decide)
  have hC_val : rowNormConst sparseWitnessH sparseWitnessU (Matrix.of 1) = 84 := by
    rw [rowNormConst_eq_sum_rowQuadWeight, Fin.sum_univ_eight]
    simp only [rowQuadWeight_allOnes_eq_sparseRowDot_sq, sparseRowDot_eq_sum, Fin.sum_univ_two,
      sparseWitnessU, sparseWitnessH, Matrix.of_apply]
    norm_num
  have hC : 0 < rowNormConst sparseWitnessH sparseWitnessSampler.U (Matrix.of 1) := by
    rw [hU, hC_val]; norm_num
  have hq : ∀ s : Fin 8, rowDist sparseWitnessH sparseWitnessSampler.U (Matrix.of 1) s =
      match s.1 with
      | 0 => 25 / 84 | 1 => 0 | 2 => 1 / 84 | 3 => 4 / 84
      | 4 => 0 | 5 => 9 / 84 | 6 => 9 / 84 | _ => 36 / 84 := by
    intro s
    rw [hU, rowDist_def, hC_val, rowQuadWeight_allOnes_eq_sparseRowDot_sq, sparseRowDot_eq_sum]
    fin_cases s <;>
      simp [Fin.sum_univ_two, sparseWitnessU, sparseWitnessH] <;> norm_num
  have hp : ∀ k : ℕ, prefixSum (rowDist sparseWitnessH sparseWitnessSampler.U (Matrix.of 1)) k =
      ∑ s : Fin 8, if s.1 < k then
        rowDist sparseWitnessH sparseWitnessSampler.U (Matrix.of 1) s else 0 :=
    fun _ ↦ prefixSum_def _ _
  refine ⟨hC_val, fun d hd ↦ ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hU] using sparseQuerySample_eq_exactInversionSample sparseWitnessSampler hC hd
  all_goals
    rw [sparseQuerySample_eq_iff sparseWitnessSampler hC (by norm_num)]
    simp only [hp, Fin.sum_univ_eight, hq]
    norm_num

/-! ### 5. Instrumented Execution Cost Wrappers and Leaf-Overflow Witness -/

/-- Balanced sparse segment-tree depth invariant:
`srs.tree.depth ≤ Nat.clog 2 ((I + R - 1) / R) + 1`. -/
def SparseRowSampler.depthBound {I R : ℕ} (srs : SparseRowSampler I R) : Prop :=
  srs.tree.depth ≤ Nat.clog 2 ((I + R - 1) / R) + 1

/-- `buildSparseRowSampler` satisfies `depthBound`. -/
theorem buildSparseRowSampler_depthBound {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) : (buildSparseRowSampler U hI hR).depthBound := by
  rw [SparseRowSampler.depthBound, buildSparseRowSampler_tree, buildSparseSegTree_depth_eq]
  exact sparseGreedySegments_clog_le U

/-- `SparseRowSampler.updateEntry` preserves `depthBound` in both the in-place path-update
branch (`LeafCapacityPreserved`) and the leaf-overflow rebuild branch. -/
theorem SparseRowSampler.updateEntry_depthBound {I R : ℕ} (srs : SparseRowSampler I R)
    (hdb : srs.depthBound) (r : Fin I) (c : Fin R) (u_hat : ℝ) :
    (srs.updateEntry r c u_hat).depthBound := by
  classical
  by_cases hcap : srs.tree.LeafCapacityPreserved srs.U r c u_hat
  · rw [SparseRowSampler.depthBound,
      (srs.updateEntry_of_leafCapacityPreserved r c u_hat hcap).2.2.1]
    exact hdb
  · rw [SparseRowSampler.depthBound]
    unfold SparseRowSampler.updateEntry
    rw [dite_eq_right hcap]
    exact buildSparseRowSampler_depthBound _ srs.hI srs.hR

/-- Instrumented `buildSparseRowSampler` pairing the constructed `SparseRowSampler` with its
executed construction operation count. -/
noncomputable def buildSparseRowSamplerWithCost {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) : SparseRowSampler I R × ℕ :=
  let srs := buildSparseRowSampler U hI hR
  (srs, matrixNnz U + 2 * R * matrixNnz U + srs.tree.internalCount * R ^ 2)

/-- First component of `buildSparseRowSamplerWithCost` equals `buildSparseRowSampler`. -/
@[simp]
theorem buildSparseRowSamplerWithCost_fst {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) :
    (buildSparseRowSamplerWithCost U hI hR).1 = buildSparseRowSampler U hI hR := by rfl

/-- Executed construction cost of `buildSparseRowSamplerWithCost` equals `sparseBuildOps U` and
is bounded by `4 * R * matrixNnz U`. -/
theorem buildSparseRowSamplerWithCost_snd_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) :
    (buildSparseRowSamplerWithCost U hI hR).2 = sparseBuildOps U ∧
      (buildSparseRowSamplerWithCost U hI hR).2 ≤ 4 * R * matrixNnz U := by
  have heq : (buildSparseRowSamplerWithCost U hI hR).2 = sparseBuildOps U := by
    dsimp only [buildSparseRowSamplerWithCost]
    rw [buildSparseRowSampler_tree, buildSparseSegTree_internalCount, sparseBuildOps_def]
  exact ⟨heq, heq ▸ sparseBuildOps_le U⟩

private lemma list_length_le_rowNnz_sum {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (lo hi : ℕ) :
    (sparseLeafRows U lo hi).length ≤ segmentNnz U lo hi := by
  rw [← sum_rowNnz_sparseLeafRows U lo hi]
  have hgen :
      ∀ l : List (Fin I), (∀ s ∈ l, 1 ≤ rowNnz U s) → l.length ≤ (l.map (rowNnz U)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have ha := hl a (List.mem_cons_self ..)
      have ht := ih fun s hs ↦ hl s (List.mem_cons_of_mem a hs)
      omega
  exact hgen _ fun s hs ↦ ((mem_sparseLeafRows U lo hi s).mp hs).2.2

/-- Instrumented zero-skipping sparse segment-tree search returning
`(t.searchFrom U h C low d, ops)` where `ops` counts traversed internal branch evaluations
(`4 * R^2 + 2`) and sparse leaf scan operations (`2 * segmentNnz + 4 * rows.length`). -/
noncomputable def SparseSegTree.searchFromWithCost {I R : ℕ} (t : SparseSegTree I R)
    (U : Matrix (Fin I) (Fin R) ℝ) (h : Fin R → ℝ) (C low d : ℝ) : ℕ × ℕ :=
  match t with
  | .leaf lo _ rows =>
    (sparseScanAux (fun s ↦ C⁻¹ * (sparseRowDot U h s) ^ 2) lo rows low d,
      2 * (rows.map (rowNnz U)).sum + 4 * rows.length)
  | .node _ _ _ leftGram left right =>
    let cutoff := low + branchThreshold h C leftGram (Matrix.of 1)
    let res := if d < cutoff then left.searchFromWithCost U h C low d
      else right.searchFromWithCost U h C cutoff d
    (res.1, 4 * R ^ 2 + 2 + res.2)

/-- First component of `SparseSegTree.searchFromWithCost` equals `SparseSegTree.searchFrom`. -/
theorem SparseSegTree.searchFromWithCost_fst {I R : ℕ} (t : SparseSegTree I R)
    (U : Matrix (Fin I) (Fin R) ℝ) (h : Fin R → ℝ) (C low d : ℝ) :
    (t.searchFromWithCost U h C low d).1 = t.searchFrom U h C low d := by
  induction t generalizing low with
  | leaf =>
    simp only [SparseSegTree.searchFromWithCost, SparseSegTree.searchFrom_leaf]
  | node _ _ _ _ _ _ ihl ihr =>
    simp only [SparseSegTree.searchFromWithCost, SparseSegTree.searchFrom_node]
    split_ifs <;> simp [ihl, ihr]

/-- Executed search cost of `SparseSegTree.searchFromWithCost` is bounded by
`t.depth * (4 * R^2 + 2) + 6 * R^2` for any sparse-valid `t`. -/
theorem SparseSegTree.searchFromWithCost_snd_le {I R : ℕ} {U : Matrix (Fin I) (Fin R) ℝ}
    {t : SparseSegTree I R} (ht : t.IsSparseValid U) (h : Fin R → ℝ) (C low d : ℝ) :
    (t.searchFromWithCost U h C low d).2 ≤ t.depth * (4 * R ^ 2 + 2) + 6 * R ^ 2 := by
  induction ht generalizing low with
  | @leaf lo hi rows _ _ hcap hrows =>
    simp only [SparseSegTree.searchFromWithCost, SparseSegTree.leaf_depth, zero_mul, zero_add]
    have hsum : (rows.map (rowNnz U)).sum = segmentNnz U lo hi := by
      rw [hrows, sum_rowNnz_sparseLeafRows]
    have hlen : rows.length ≤ segmentNnz U lo hi := by
      rw [hrows]; exact list_length_le_rowNnz_sum U lo hi
    omega
  | @node lo mid hi leftGram left right _ _ _ _ _ _ _ _ _ _ ihl ihr =>
    simp only [SparseSegTree.searchFromWithCost, SparseSegTree.node_depth]
    have hbranch :
        (if d < low + branchThreshold h C leftGram (Matrix.of 1)
         then left.searchFromWithCost U h C low d
         else right.searchFromWithCost U h C
           (low + branchThreshold h C leftGram (Matrix.of 1)) d).2 ≤
          max left.depth right.depth * (4 * R ^ 2 + 2) + 6 * R ^ 2 := by
      split_ifs
      · exact le_trans (ihl low) (Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_max_left _ _)) _)
      · exact le_trans (ihr _) (Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_max_right _ _)) _)
    nlinarith

/-- Instrumented `sparseQuerySample` returning `(sparseQuerySample srs h d, ops)` where `ops`
tracks normalizing-constant `C` evaluation (either `4 * R^2` from cached `rootGram`, or
`2 * nnz + 2 * rows.length ≤ 4 * R^2` in single-leaf scratch) plus `searchFromWithCost`. -/
noncomputable def SparseRowSampler.querySampleWithCost {I R : ℕ} (srs : SparseRowSampler I R)
    (h : Fin R → ℝ) (d : ℝ) : Fin I × ℕ :=
  let cCost := match srs.rootGram, srs.tree with
    | some _, _ => 4 * R ^ 2
    | none, .leaf _ _ rows => 2 * (rows.map (rowNnz srs.U)).sum + 2 * rows.length
    | none, .node _ _ _ _ _ _ => 0
  let res := srs.tree.searchFromWithCost srs.U h (sparseSamplerC srs h) 0 d
  (⟨res.1, by
    have hlt := SparseSegTree.searchFrom_lt_hi srs.U srs.valid h (sparseSamplerC srs h) 0 d
    rw [SparseSegTree.searchFromWithCost_fst]
    exact lt_of_lt_of_eq hlt srs.root_hi⟩, cCost + res.2)

/-- First component of `srs.querySampleWithCost h d` equals `sparseQuerySample srs h d`. -/
@[simp]
theorem SparseRowSampler.querySampleWithCost_fst {I R : ℕ} (srs : SparseRowSampler I R)
    (h : Fin R → ℝ) (d : ℝ) :
    (srs.querySampleWithCost h d).1 = sparseQuerySample srs h d := by
  ext
  simp [SparseRowSampler.querySampleWithCost, sparseQuerySample_def,
    srs.tree.searchFromWithCost_fst]

/-- Executed sparse query cost of `srs.querySampleWithCost h d` is bounded by
`16 * (R^2 * Nat.clog 2 ⌈I / R⌉ + R^2)` whenever `srs.depthBound` holds. -/
theorem SparseRowSampler.querySampleWithCost_snd_le {I R : ℕ} (srs : SparseRowSampler I R)
    (hdb : srs.depthBound) (h : Fin R → ℝ) (d : ℝ) :
    (srs.querySampleWithCost h d).2 ≤ 16 * (R ^ 2 * Nat.clog 2 ((I + R - 1) / R) + R ^ 2) := by
  have hres := SparseSegTree.searchFromWithCost_snd_le srs.valid h (sparseSamplerC srs h) 0 d
  have h1R2 : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R srs.hR
  have hcCost : (match srs.rootGram, srs.tree with
      | some _, _ => 4 * R ^ 2
      | none, .leaf _ _ rows => 2 * (rows.map (rowNnz srs.U)).sum + 2 * rows.length
      | none, .node _ _ _ _ _ _ => 0) ≤ 4 * R ^ 2 := by
    cases hrg : srs.rootGram with
    | some G => simp
    | none =>
      have hval := srs.valid
      cases ht : srs.tree with
      | leaf lo hi rows =>
        rw [ht] at hval
        cases hval with
        | leaf _ _ _ hrows =>
          simp only
          have hsum : (rows.map (rowNnz srs.U)).sum = segmentNnz srs.U lo hi := by
            rw [hrows, sum_rowNnz_sparseLeafRows]
          have hlen : rows.length ≤ segmentNnz srs.U lo hi := by
            rw [hrows]; exact list_length_le_rowNnz_sum srs.U lo hi
          omega
      | node => simp
  have hdepth : srs.tree.depth * (4 * R ^ 2 + 2) ≤
      6 * (R ^ 2 * Nat.clog 2 ((I + R - 1) / R)) + 6 * R ^ 2 := by
    have h42 : 4 * R ^ 2 + 2 ≤ 6 * R ^ 2 := by omega
    calc srs.tree.depth * (4 * R ^ 2 + 2)
        ≤ (Nat.clog 2 ((I + R - 1) / R) + 1) * (6 * R ^ 2) := Nat.mul_le_mul hdb h42
      _ = 6 * (R ^ 2 * Nat.clog 2 ((I + R - 1) / R)) + 6 * R ^ 2 := by ring
  dsimp only [SparseRowSampler.querySampleWithCost]
  omega

/-- Exact executed operation count of `srs.updateEntry r c u_hat` covering **both** control-flow
branches of Algorithm 5 + leaf-overflow fallback:
- when `srs.tree.LeafCapacityPreserved srs.U r c u_hat` holds, executes the in-place root-to-leaf
  path update (`2*R + 1 + tree.depth * (2*R + 1)` plus optional `2*R + 1` for `rootGram`);
- on zero-to-nonzero leaf overflow (`¬ LeafCapacityPreserved`), executes the `buildSparseRowSampler`
  rebuild (`sparseBuildOps (matrixUpdateEntry srs.U r c u_hat)`). -/
noncomputable def SparseRowSampler.updateEntryOps {I R : ℕ} (srs : SparseRowSampler I R)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) : ℕ := by
  classical
  exact
    if srs.tree.LeafCapacityPreserved srs.U r c u_hat then
      let treeOps := 2 * R + 1 + srs.tree.depth * (2 * R + 1)
      let gramOps := if srs.rootGram.isSome then 2 * R + 1 else 0
      treeOps + gramOps
    else
      sparseBuildOps (matrixUpdateEntry srs.U r c u_hat)

/-- Instrumented `SparseRowSampler.updateEntry` pairing the updated sampler with its executed
operation count `srs.updateEntryOps r c u_hat`. -/
noncomputable def SparseRowSampler.updateEntryWithCost {I R : ℕ} (srs : SparseRowSampler I R)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) : SparseRowSampler I R × ℕ :=
  (srs.updateEntry r c u_hat, srs.updateEntryOps r c u_hat)

/-- First component of `srs.updateEntryWithCost r c u_hat` equals `srs.updateEntry r c u_hat`. -/
@[simp]
theorem SparseRowSampler.updateEntryWithCost_fst {I R : ℕ} (srs : SparseRowSampler I R)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) :
    (srs.updateEntryWithCost r c u_hat).1 = srs.updateEntry r c u_hat := by rfl

/-- Second component of `srs.updateEntryWithCost r c u_hat` equals `srs.updateEntryOps r c u_hat`.
-/
@[simp]
theorem SparseRowSampler.updateEntryWithCost_snd {I R : ℕ} (srs : SparseRowSampler I R)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) :
    (srs.updateEntryWithCost r c u_hat).2 = srs.updateEntryOps r c u_hat := by rfl

/-- When leaf capacity `≤ R^2` is preserved, `srs.updateEntryWithCost` executes the in-place path
cost bounded by `10 * R * (Nat.clog 2 ⌈I / R⌉ + 1)` under `srs.depthBound`. -/
theorem SparseRowSampler.updateEntryWithCost_snd_of_preserved {I R : ℕ}
    (srs : SparseRowSampler I R) (hdb : srs.depthBound) (r : Fin I) (c : Fin R) (u_hat : ℝ)
    (hcap : srs.tree.LeafCapacityPreserved srs.U r c u_hat) :
    (srs.updateEntryWithCost r c u_hat).2 ≤ 10 * R * (Nat.clog 2 ((I + R - 1) / R) + 1) := by
  dsimp only [SparseRowSampler.updateEntryWithCost, SparseRowSampler.updateEntryOps]
  rw [ite_eq_left hcap]
  have hR1 : 1 ≤ R := srs.hR
  have hgram : (if srs.rootGram.isSome then 2 * R + 1 else 0) ≤ 2 * R + 1 := by
    split_ifs <;> omega
  have hanc : srs.tree.depth * (2 * R + 1) ≤ (Nat.clog 2 ((I + R - 1) / R) + 1) * (3 * R) :=
    Nat.mul_le_mul hdb (by omega)
  nlinarith

/-- Whenever `srs.U r c ≠ 0 ∨ u_hat = 0`, `srs.updateEntryWithCost` satisfies the in-place
`O(R log ⌈I / R⌉)` bound `≤ 10 * R * (Nat.clog 2 ⌈I / R⌉ + 1)` under `srs.depthBound`. -/
theorem SparseRowSampler.updateEntryWithCost_snd_of_no_overflow {I R : ℕ}
    (srs : SparseRowSampler I R) (hdb : srs.depthBound) (r : Fin I) (c : Fin R) (u_hat : ℝ)
    (hno : srs.U r c ≠ 0 ∨ u_hat = 0) :
    (srs.updateEntryWithCost r c u_hat).2 ≤ 10 * R * (Nat.clog 2 ((I + R - 1) / R) + 1) :=
  srs.updateEntryWithCost_snd_of_preserved hdb r c u_hat
    (SparseSegTree.LeafCapacityPreserved.of_no_overflow srs.valid r c u_hat hno)

private lemma matrixNnz_matrixUpdateEntry_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) :
    matrixNnz (matrixUpdateEntry U r c u_hat) ≤ matrixNnz U + 1 := by
  rw [matrixNnz_def, matrixNnz_def]
  have hrow_ne : ∀ s ≠ r, rowNnz (matrixUpdateEntry U r c u_hat) s = rowNnz U s := fun s hs ↦
    rowNnz_matrixUpdateEntry_of_ne U hs c u_hat
  have hrow_r : rowNnz (matrixUpdateEntry U r c u_hat) r ≤ rowNnz U r + 1 := by
    rw [rowNnz_def, rowNnz_def]
    have hsub : Finset.univ.filter (fun j : Fin R ↦ matrixUpdateEntry U r c u_hat r j ≠ 0) ⊆
        insert c (Finset.univ.filter (fun j : Fin R ↦ U r j ≠ 0)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, matrixUpdateEntry_apply] at hj
      by_cases hjc : j = c
      · subst hjc; exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem (by simpa [hjc] using hj)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  have hsplit1 := Finset.add_sum_erase Finset.univ (rowNnz (matrixUpdateEntry U r c u_hat))
    (Finset.mem_univ r)
  have hsplit2 := Finset.add_sum_erase Finset.univ (rowNnz U) (Finset.mem_univ r)
  have hrest : (∑ s ∈ Finset.univ.erase r, rowNnz (matrixUpdateEntry U r c u_hat) s) =
      ∑ s ∈ Finset.univ.erase r, rowNnz U s :=
    Finset.sum_congr rfl fun s hs ↦ hrow_ne s (Finset.mem_erase.mp hs).1
  linarith

/-- On zero-to-nonzero leaf overflow (`¬ LeafCapacityPreserved`), `srs.updateEntryWithCost`
executes the full rebuild fallback in `sparseBuildOps U' ≤ 4 * R * (matrixNnz srs.U + 1)` ops. -/
theorem SparseRowSampler.updateEntryWithCost_snd_of_overflow {I R : ℕ}
    (srs : SparseRowSampler I R) (r : Fin I) (c : Fin R) (u_hat : ℝ)
    (hovf : ¬ srs.tree.LeafCapacityPreserved srs.U r c u_hat) :
    (srs.updateEntryWithCost r c u_hat).2 = sparseBuildOps (matrixUpdateEntry srs.U r c u_hat) ∧
      (srs.updateEntryWithCost r c u_hat).2 ≤ 4 * R * (matrixNnz srs.U + 1) := by
  dsimp only [SparseRowSampler.updateEntryWithCost, SparseRowSampler.updateEntryOps]
  rw [ite_eq_right hovf]
  refine ⟨rfl, le_trans (sparseBuildOps_le _) ?_⟩
  exact Nat.mul_le_mul_left (4 * R) (matrixNnz_matrixUpdateEntry_le srs.U r c u_hat)

/-- Concrete `5 × 2` sparse matrix with `matrixNnz = 4 = R^2` (single leaf `[0, 5)`) and zero row
`2`, used to exhibit zero-to-nonzero leaf overflow in `SparseRowSampler.updateEntry`. -/
def erratumOverflowU : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of fun i _ ↦ if i.1 < 2 then 1 else 0

private theorem erratumOverflowU_rowNnz (s : Fin 5) :
    rowNnz erratumOverflowU s = if s.1 < 2 then 2 else 0 := by
  rw [rowNnz_def, Finset.card_filter, Fin.sum_univ_two]
  fin_cases s <;> norm_num [erratumOverflowU]

/-- **Appendix A.8 Zero-to-Nonzero Leaf Overflow Witness**: on `erratumOverflowU : Matrix (Fin 5)
(Fin 2) ℝ`, `matrixNnz = 4 = R^2` gives a single-leaf tree `[0, 5)` (`depth = 0`, `leafCount = 1`).
Updating zero entry `(2, 0)` to `1` increases the leaf nonzero count to `5 > R^2 = 4`, violating
`LeafCapacityPreserved` and triggering the `buildSparseRowSampler` rebuild fallback (`2` leaves,
`depth = 1`, `segments = [(0, 2), (2, 5)]`, `updateEntryOps = 29`). -/
theorem erratumSparseOverflow_witness :
    let srs := buildSparseRowSampler erratumOverflowU (by decide) (by decide)
    let r2 : Fin 5 := ⟨2, by decide⟩
    let c0 : Fin 2 := 0
    let srs' := srs.updateEntry r2 c0 1
    matrixNnz erratumOverflowU = 4 ∧
    srs.segments = [(0, 5)] ∧
    srs.tree.depth = 0 ∧
    ¬ srs.tree.LeafCapacityPreserved srs.U r2 c0 1 ∧
    segmentNnz (matrixUpdateEntry srs.U r2 c0 1) 0 5 = 5 ∧
    srs'.segments = [(0, 2), (2, 5)] ∧
    srs'.tree.leafCount = 2 ∧
    srs'.tree.depth = 1 ∧
    srs.updateEntryOps r2 c0 1 = sparseBuildOps (matrixUpdateEntry erratumOverflowU r2 c0 1) ∧
    srs.updateEntryOps r2 c0 1 = 29 := by
  intro srs r2 c0 srs'
  have hsrsU : srs.U = erratumOverflowU := buildSparseRowSampler_U erratumOverflowU _ _
  have hnnz : matrixNnz erratumOverflowU = 4 := by
    rw [matrixNnz_def, Fin.sum_univ_five]
    simp only [erratumOverflowU_rowNnz]; decide
  have hsegs : srs.segments = [(0, 5)] := by
    rw [buildSparseRowSampler_segments]
    refine (eq_sparseGreedySegments_of_greedy erratumOverflowU (by decide) (by decide) [(0, 5)]
      (by decide) rfl rfl ?_ (fun m hm ↦ by simp at hm) ?_).symm
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; exact ⟨by decide, by decide, by rw [segmentNnz_zero_self, hnnz]; decide⟩
    · intro p hp hlt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; exact absurd hlt (by decide)
  have htree : srs.tree = SparseSegTree.leaf 0 5 (sparseLeafRows erratumOverflowU 0 5) := by
    have hval := srs.valid
    cases ht : srs.tree with
    | leaf lo hi rows =>
      have hlo : lo = 0 := by rw [← SparseSegTree.leaf_lo lo hi rows, ← ht]; exact srs.root_lo
      have hhi : hi = 5 := by rw [← SparseSegTree.leaf_hi lo hi rows, ← ht]; exact srs.root_hi
      subst hlo hhi
      rw [ht] at hval
      cases hval with
      | leaf _ _ _ hrows => rw [hrows, hsrsU]
    | node =>
      have hic : srs.tree.internalCount = 0 := by
        rw [show srs.tree = buildSparseSegTree erratumOverflowU (by decide) (by decide) from
            buildSparseRowSampler_tree erratumOverflowU (by decide) (by decide),
          buildSparseSegTree_internalCount,
          ← buildSparseRowSampler_segments erratumOverflowU (by decide) (by decide), hsegs]
        decide
      rw [ht, SparseSegTree.node_internalCount] at hic; omega
  have hdepth : srs.tree.depth = 0 := by rw [htree, SparseSegTree.leaf_depth]
  let U' := matrixUpdateEntry erratumOverflowU r2 c0 1
  have hU'_row (s : Fin 5) :
      rowNnz U' s = match s.1 with | 0 => 2 | 1 => 2 | 2 => 1 | _ => 0 := by
    rw [rowNnz_def, Finset.card_filter, Fin.sum_univ_two]
    fin_cases s <;> norm_num [U', matrixUpdateEntry_apply, erratumOverflowU, r2, c0]
  have hseg'_eval (lo hi : ℕ) :
      segmentNnz U' lo hi =
        (if lo ≤ 0 ∧ 0 < hi then 2 else 0) + (if lo ≤ 1 ∧ 1 < hi then 2 else 0) +
        (if lo ≤ 2 ∧ 2 < hi then 1 else 0) := by
    rw [segmentNnz_def, Fin.sum_univ_five]
    simp only [hU'_row]; norm_num
  have hseg05 : segmentNnz (matrixUpdateEntry srs.U r2 c0 1) 0 5 = 5 := by
    rw [hsrsU]; exact (hseg'_eval 0 5).trans (by decide)
  have hnot : ¬ srs.tree.LeafCapacityPreserved srs.U r2 c0 1 := by
    rw [htree]
    dsimp only [SparseSegTree.LeafCapacityPreserved]
    rw [hseg05]
    decide
  have hsrs'_eq : srs' = buildSparseRowSampler U' (by decide) (by decide) := by
    dsimp only [srs', SparseRowSampler.updateEntry]
    rw [dite_eq_right hnot]; simp only [hsrsU, U']
  let target' : List (ℕ × ℕ) := [(0, 2), (2, 5)]
  have hsegs' : sparseGreedySegments U' = target' := by
    refine (eq_sparseGreedySegments_of_greedy U' (by decide) (by decide) target'
      (by decide) (by decide) (by decide) ?_ ?_ ?_).symm
    · intro p hp
      simp only [target', List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> · rw [hseg'_eval]; decide
    · intro m hm
      match m with | 0 => rfl
    · intro p hp hlt
      simp only [target', List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · rw [hseg'_eval]; decide
      · exfalso; dsimp at hlt; omega
  have hsrs'_segs : srs'.segments = [(0, 2), (2, 5)] := by
    rw [hsrs'_eq, buildSparseRowSampler_segments, hsegs']
  have hsrs'_lc : srs'.tree.leafCount = 2 := by
    rw [hsrs'_eq, buildSparseRowSampler_tree, buildSparseSegTree_leafCount, hsegs']; decide
  have hsrs'_depth : srs'.tree.depth = 1 := by
    rw [hsrs'_eq, buildSparseRowSampler_tree, buildSparseSegTree_depth_eq, hsegs']; decide
  have hops_eq : srs.updateEntryOps r2 c0 1 = sparseBuildOps U' := by
    dsimp only [SparseRowSampler.updateEntryOps]; rw [ite_eq_right hnot, hsrsU]
  have hnnz' : matrixNnz U' = 5 := by rw [← segmentNnz_zero_self, hseg'_eval]; decide
  have hops_val : srs.updateEntryOps r2 c0 1 = 29 := by
    rw [hops_eq, sparseBuildOps_def, hnnz', hsegs']; decide
  exact ⟨hnnz, hsegs, hdepth, hnot, hseg05, hsrs'_segs, hsrs'_lc, hsrs'_depth, hops_eq, hops_val⟩

end Papers.arxiv_2301_12584
