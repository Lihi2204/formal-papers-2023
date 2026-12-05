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

public import Papers.arxiv_2301_12584.RowSampler

/-!
# Dynamic Single-Entry Partial-Gram Updates for Segment-Tree Row Samplers

This module formalizes Algorithm 5 (`UpdateSampler`, Appendix A.7
`\label{appendix:efficient_single_element_updates}`) of Bharadwaj,
Malik, Murray, Grigori, Buluc, and Demmel (`arXiv:2301.12584`) under standard Lean axioms, shared
across both dense (`KRPSampler`) and sparse (`SparseSampler`, `SparseKRPSampler`) samplers:

1. **Single-entry matrix perturbation and rank-2 delta (`matrixUpdateEntry`, `rankTwoEntryDelta`,
   `segmentGram_updateEntry`, `transpose_matrixUpdateEntry_mul_self`)**: changing `U[r, c]` to
   `u_hat` shifts any containing partial Gram matrix `segmentGram U lo hi` by the symmetric rank-2
   matrix `rankTwoEntryDelta U r c u_hat`, which vanishes outside row `c` and column `c`.
2. **Root-to-leaf tree update (`SegTree.updateEntry`, `SegTree.updateEntry_isValid`,
   `SegTree.updateEntry_partialGram_of_mem`, `RowSampler.updateEntry`)**: updates only the leaf
   containing row `r` and recomputes ancestor partial Gram sums along a single path of length
   `≤ depth`, preserving `RowSampler.tree = none` in the small-row `I < F` regime.

## Main declarations

- `Papers.arxiv_2301_12584.matrixUpdateEntry`, `rankTwoEntryDelta`,
  `segmentGram_updateEntry`, `segmentGram_matrixUpdateEntry_of_mem`,
  `segmentGram_matrixUpdateEntry_of_not_mem`, `transpose_matrixUpdateEntry_mul_self`.
- `Papers.arxiv_2301_12584.SegTree.updateEntry`, `SegTree.updateEntry_isValid`,
  `SegTree.updateEntry_partialGram_of_mem`, `RowSampler.updateEntry`.

## Source correspondence

- `neurips_2023.tex`, Appendix A.7 (`\label{appendix:efficient_single_element_updates}`,
  Algorithm 5 `\label{alg:singlerow_update}`, lines 1521–1562).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2301_12584

/-- Replaces entry `(r, c)` of `U : Matrix (Fin I) (Fin R) ℝ` by `u_hat`. -/
def matrixUpdateEntry {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (r : Fin I) (c : Fin R)
    (u_hat : ℝ) : Matrix (Fin I) (Fin R) ℝ :=
  Matrix.of fun s k ↦ if s = r ∧ k = c then u_hat else U s k

/-- Entrywise evaluation of `matrixUpdateEntry`. -/
@[simp, grind =]
theorem matrixUpdateEntry_apply {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (r : Fin I) (c : Fin R)
    (u_hat : ℝ) (s : Fin I) (k : Fin R) :
    matrixUpdateEntry U r c u_hat s k = if s = r ∧ k = c then u_hat else U s k := by rfl

/-- Evaluating `matrixUpdateEntry U r c u_hat` at `(r, c)` yields `u_hat`. -/
theorem matrixUpdateEntry_self {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (r : Fin I) (c : Fin R)
    (u_hat : ℝ) : matrixUpdateEntry U r c u_hat r c = u_hat := by simp

/-- Symmetric rank-2 partial-Gram increment when `U r c` changes to `u_hat` (Algorithm 5). -/
def rankTwoEntryDelta {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (r : Fin I) (c : Fin R)
    (u_hat : ℝ) : Matrix (Fin R) (Fin R) ℝ :=
  let δ := u_hat - U r c
  Matrix.of fun i k ↦ (if i = c then δ * U r k else 0) + (if k = c then δ * U r i else 0) +
    (if i = c ∧ k = c then δ ^ 2 else 0)

/-- Entrywise evaluation of `rankTwoEntryDelta`. -/
@[simp, grind =]
theorem rankTwoEntryDelta_apply {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (r : Fin I) (c : Fin R)
    (u_hat : ℝ) (i k : Fin R) :
    rankTwoEntryDelta U r c u_hat i k = (if i = c then (u_hat - U r c) * U r k else 0) +
      (if k = c then (u_hat - U r c) * U r i else 0) +
      (if i = c ∧ k = c then (u_hat - U r c) ^ 2 else 0) := by rfl

/-- Every entry of `rankTwoEntryDelta U r c u_hat` outside row `c` and column `c` vanishes. -/
theorem rankTwoEntryDelta_of_ne {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (r : Fin I) (c : Fin R)
    (u_hat : ℝ) {i k : Fin R} (hi : i ≠ c) (hk : k ≠ c) :
    rankTwoEntryDelta U r c u_hat i k = 0 := by simp [hi, hk]

/-- Exact rank-2 row/column update identity for `segmentGram`: changing entry `(r, c)` of `U` to
`u_hat` (with `lo ≤ r.1 < hi` and `δ = u_hat - U r c`) updates only row `c` and column `c`. -/
theorem segmentGram_updateEntry {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) {lo hi : ℕ} (hlo : lo ≤ r.1) (hhi : r.1 < hi) :
    let U' : Matrix (Fin I) (Fin R) ℝ :=
      Matrix.of fun s j ↦ if s = r ∧ j = c then u_hat else U s j
    let δ := u_hat - U r c
    segmentGram U' lo hi = segmentGram U lo hi +
      Matrix.of fun i j ↦
        (if i = c then δ * U r j else 0) +
        (if j = c then δ * U r i else 0) +
        (if i = c ∧ j = c then δ ^ 2 else 0) := by
  intro U' δ
  ext i j
  simp only [segmentGram_def, Matrix.add_apply, Matrix.sum_apply, Matrix.of_apply]
  have hent (M : Matrix (Fin I) (Fin R) ℝ) (s : Fin I) :
      (if lo ≤ s.1 ∧ s.1 < hi then Matrix.vecMulVec (M s) (M s) else 0) i j =
        if lo ≤ s.1 ∧ s.1 < hi then M s i * M s j else 0 := by
    split_ifs <;> simp [Matrix.vecMulVec_apply]
  simp_rw [hent]
  have hsum : (∑ s : Fin I, if lo ≤ s.1 ∧ s.1 < hi then U' s i * U' s j else 0) =
      (∑ s : Fin I, ((if lo ≤ s.1 ∧ s.1 < hi then U s i * U s j else 0) +
        if s = r then
          (if i = c then δ * U r j else 0) + (if j = c then δ * U r i else 0) +
          (if i = c ∧ j = c then δ ^ 2 else 0)
        else 0)) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hsr : s = r
    · subst hsr
      have hcond : lo ≤ s.1 ∧ s.1 < hi := ⟨hlo, hhi⟩
      simp only [hcond, and_self, ↓reduceIte, U', Matrix.of_apply, true_and, δ]
      by_cases hic : i = c <;> by_cases hjc : j = c <;> simp [hic, hjc] <;> ring
    · simp [hsr, U']
  rw [hsum, Finset.sum_add_distrib]
  simp

/-- When `r ∈ [lo, hi)`, `segmentGram` changes by adding `rankTwoEntryDelta U r c u_hat`. -/
theorem segmentGram_matrixUpdateEntry_of_mem {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) {lo hi : ℕ} (hlo : lo ≤ r.1) (hhi : r.1 < hi) :
    segmentGram (matrixUpdateEntry U r c u_hat) lo hi =
      segmentGram U lo hi + rankTwoEntryDelta U r c u_hat :=
  segmentGram_updateEntry U r c u_hat hlo hhi

/-- When `r ∉ [lo, hi)`, `segmentGram` is unchanged by `matrixUpdateEntry U r c u_hat`. -/
theorem segmentGram_matrixUpdateEntry_of_not_mem {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) {lo hi : ℕ} (hnot : ¬ (lo ≤ r.1 ∧ r.1 < hi)) :
    segmentGram (matrixUpdateEntry U r c u_hat) lo hi = segmentGram U lo hi := by
  simp only [segmentGram_def]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : lo ≤ s.1 ∧ s.1 < hi
  · have hsr : s ≠ r := fun h ↦ hnot (h ▸ hs)
    have hrow : matrixUpdateEntry U r c u_hat s = U s := by ext k; simp [hsr]
    simp [hs, hrow]
  · simp [hs]

/-- Full-Gram rank-2 update `(matrixUpdateEntry U r c u_hat)ᵀ * (...) = Uᵀ * U + ...`. -/
theorem transpose_matrixUpdateEntry_mul_self {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) :
    (matrixUpdateEntry U r c u_hat)ᵀ * matrixUpdateEntry U r c u_hat =
      Uᵀ * U + rankTwoEntryDelta U r c u_hat := by
  rw [← segmentGram_zero_self, ← segmentGram_zero_self U]
  exact segmentGram_matrixUpdateEntry_of_mem U r c u_hat (Nat.zero_le r.1) r.2

/-- Algorithm 5 (`UpdateSampler`): updates only the leaf of `t` whose segment contains `r` and
recomputes partial Gram sums along its ancestor path to the root. -/
def SegTree.updateEntry {I R : ℕ} (t : SegTree R) (U : Matrix (Fin I) (Fin R) ℝ)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) : SegTree R :=
  match t with
  | .leaf lo hi G => .leaf lo hi (G + rankTwoEntryDelta U r c u_hat)
  | .node lo mid hi _ left right =>
    if r.1 < mid then
      let l' := left.updateEntry U r c u_hat
      .node lo mid hi (l'.partialGram + right.partialGram) l' right
    else
      let r' := right.updateEntry U r c u_hat
      .node lo mid hi (left.partialGram + r'.partialGram) left r'

/-- Leaf behavior of `SegTree.updateEntry`. -/
@[simp, grind =]
theorem SegTree.updateEntry_leaf {I R : ℕ} (lo hi : ℕ) (G : Matrix (Fin R) (Fin R) ℝ)
    (U : Matrix (Fin I) (Fin R) ℝ) (r : Fin I) (c : Fin R) (u_hat : ℝ) :
    (SegTree.leaf lo hi G).updateEntry U r c u_hat =
      SegTree.leaf lo hi (G + rankTwoEntryDelta U r c u_hat) := by rfl

/-- Internal-node behavior of `SegTree.updateEntry`. -/
@[simp, grind =]
theorem SegTree.updateEntry_node {I R : ℕ} (lo mid hi : ℕ) (G : Matrix (Fin R) (Fin R) ℝ)
    (left right : SegTree R) (U : Matrix (Fin I) (Fin R) ℝ) (r : Fin I) (c : Fin R) (u_hat : ℝ) :
    (SegTree.node lo mid hi G left right).updateEntry U r c u_hat =
      if r.1 < mid then
        let l' := left.updateEntry U r c u_hat
        SegTree.node lo mid hi (l'.partialGram + right.partialGram) l' right
      else
        let r' := right.updateEntry U r c u_hat
        SegTree.node lo mid hi (left.partialGram + r'.partialGram) left r' := by rfl

/-- `SegTree.updateEntry` preserves the start index `lo`. -/
@[simp, grind =]
theorem SegTree.updateEntry_lo {I R : ℕ} (t : SegTree R) (U : Matrix (Fin I) (Fin R) ℝ)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) : (t.updateEntry U r c u_hat).lo = t.lo := by
  cases t with
  | leaf => simp
  | node => simp only [SegTree.updateEntry_node]; split_ifs <;> simp

/-- `SegTree.updateEntry` preserves the end index `hi`. -/
@[simp, grind =]
theorem SegTree.updateEntry_hi {I R : ℕ} (t : SegTree R) (U : Matrix (Fin I) (Fin R) ℝ)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) : (t.updateEntry U r c u_hat).hi = t.hi := by
  cases t with
  | leaf => simp
  | node => simp only [SegTree.updateEntry_node]; split_ifs <;> simp

/-- `SegTree.updateEntry` preserves the tree edge-depth `depth`. -/
@[simp, grind =]
theorem SegTree.updateEntry_depth {I R : ℕ} (t : SegTree R) (U : Matrix (Fin I) (Fin R) ℝ)
    (r : Fin I) (c : Fin R) (u_hat : ℝ) : (t.updateEntry U r c u_hat).depth = t.depth := by
  induction t with
  | leaf => simp [SegTree.leaf_depth]
  | node _ _ _ _ _ _ ihl ihr =>
    simp only [SegTree.updateEntry_node]; split_ifs <;> simp [SegTree.node_depth, ihl, ihr]

private lemma isValid_matrixUpdateEntry_of_not_mem {I R F : ℕ} {U : Matrix (Fin I) (Fin R) ℝ}
    {t : SegTree R} (ht : t.IsValid U F) (r : Fin I) (c : Fin R) (u_hat : ℝ)
    (hnot : ¬ (t.lo ≤ r.1 ∧ r.1 < t.hi)) : t.IsValid (matrixUpdateEntry U r c u_hat) F := by
  induction ht with
  | leaf hlohi hcap hhi hG =>
    simp only [SegTree.leaf_lo, SegTree.leaf_hi] at hnot
    exact .leaf hlohi hcap hhi (hG.trans
      (segmentGram_matrixUpdateEntry_of_not_mem U r c u_hat hnot).symm)
  | node h1 h2 hhi hl0 hl1 hr0 hr1 hG _ _ ihl ihr =>
    simp only [SegTree.node_lo, SegTree.node_hi] at hnot
    exact .node h1 h2 hhi hl0 hl1 hr0 hr1 hG
      (ihl (by rw [hl0, hl1]; omega)) (ihr (by rw [hr0, hr1]; omega))

/-- **Correctness of Algorithm 5 (`SegTree.updateEntry`)**: if `t.IsValid U F` and
`t.lo ≤ r.1 < t.hi`, `(t.updateEntry U r c u_hat).IsValid (matrixUpdateEntry U r c u_hat) F`. -/
theorem SegTree.updateEntry_isValid {I R F : ℕ} {U : Matrix (Fin I) (Fin R) ℝ} {t : SegTree R}
    (ht : t.IsValid U F) {r : Fin I} (c : Fin R) (u_hat : ℝ)
    (hlo : t.lo ≤ r.1) (hhi : r.1 < t.hi) :
    (t.updateEntry U r c u_hat).IsValid (matrixUpdateEntry U r c u_hat) F := by
  induction ht with
  | leaf hlohi hcap hhi_I hG =>
    simp only [SegTree.leaf_lo, SegTree.leaf_hi] at hlo hhi; rw [SegTree.updateEntry_leaf]
    exact .leaf hlohi hcap hhi_I
      (by rw [hG, segmentGram_matrixUpdateEntry_of_mem U r c u_hat hlo hhi])
  | node h1 h2 hhi_I hl0 hl1 hr0 hr1 _ hleft hright ihl ihr =>
    simp only [SegTree.node_lo, SegTree.node_hi] at hlo hhi; rw [SegTree.updateEntry_node]
    split_ifs with hrmid
    · exact .node h1 h2 hhi_I (by rw [SegTree.updateEntry_lo, hl0])
        (by rw [SegTree.updateEntry_hi, hl1]) hr0 hr1 rfl (ihl (hl0 ▸ hlo) (hl1 ▸ hrmid))
        (isValid_matrixUpdateEntry_of_not_mem hright r c u_hat (by rw [hr0]; omega))
    · exact .node h1 h2 hhi_I hl0 hl1 (by rw [SegTree.updateEntry_lo, hr0])
        (by rw [SegTree.updateEntry_hi, hr1]) rfl
        (isValid_matrixUpdateEntry_of_not_mem hleft r c u_hat (by rw [hl1]; omega))
        (ihr (by rw [hr0]; omega) (hr1 ▸ hhi))

/-- Every updated ancestor node on the root-to-leaf path changes its cached partial Gram matrix by
`rankTwoEntryDelta U r c u_hat`, leaving entries outside row `c` and column `c` untouched. -/
theorem SegTree.updateEntry_partialGram_of_mem {I R F : ℕ} {U : Matrix (Fin I) (Fin R) ℝ}
    {t : SegTree R} (ht : t.IsValid U F) {r : Fin I} (c : Fin R) (u_hat : ℝ)
    (hlo : t.lo ≤ r.1) (hhi : r.1 < t.hi) :
    (t.updateEntry U r c u_hat).partialGram = t.partialGram + rankTwoEntryDelta U r c u_hat ∧
      ∀ i k : Fin R, i ≠ c → k ≠ c →
        (t.updateEntry U r c u_hat).partialGram i k = t.partialGram i k := by
  have hvalid' := t.updateEntry_isValid ht c u_hat hlo hhi
  have hpg : (t.updateEntry U r c u_hat).partialGram =
      t.partialGram + rankTwoEntryDelta U r c u_hat := by
    rw [hvalid'.partialGram_eq, SegTree.updateEntry_lo, SegTree.updateEntry_hi, ht.partialGram_eq,
      segmentGram_matrixUpdateEntry_of_mem U r c u_hat hlo hhi]
  exact ⟨hpg, fun i k hi hk ↦ by
    rw [hpg, Matrix.add_apply, rankTwoEntryDelta_of_ne U r c u_hat hi hk, add_zero]⟩

/-- Updates entry `(r, c)` of `rs : RowSampler I R F` to `u_hat` via `SegTree.updateEntry`
(leaving `tree = none` unchanged when `I < F`). -/
def RowSampler.updateEntry {I R F : ℕ} (rs : RowSampler I R F) (r : Fin I) (c : Fin R)
    (u_hat : ℝ) : RowSampler I R F where
  U := matrixUpdateEntry rs.U r c u_hat
  Y := rs.Y
  hY := rs.hY
  hF := rs.hF
  hI := rs.hI
  tree := rs.tree.map fun t ↦ t.updateEntry rs.U r c u_hat
  tree_none_iff := by
    simp only [Option.map_eq_none_iff]
    exact rs.tree_none_iff
  tree_valid := fun t' ht' ↦ by
    rcases htree : rs.tree with _ | t
    · simp [htree] at ht'
    · rw [htree, Option.map_some] at ht'
      obtain rfl := Option.some.inj ht'
      obtain ⟨hlo, hhi, hval⟩ := rs.tree_valid t htree
      exact ⟨(t.updateEntry_lo rs.U r c u_hat).trans hlo,
        (t.updateEntry_hi rs.U r c u_hat).trans hhi,
        t.updateEntry_isValid hval c u_hat (hlo ▸ Nat.zero_le r.1) (hhi ▸ r.2)⟩

/-- Updated factor matrix of `rs.updateEntry r c u_hat`. -/
@[simp, grind =]
theorem RowSampler.updateEntry_U {I R F : ℕ} (rs : RowSampler I R F) (r : Fin I) (c : Fin R)
    (u_hat : ℝ) : (rs.updateEntry r c u_hat).U = matrixUpdateEntry rs.U r c u_hat := by rfl

/-- Preserved weighting matrix of `rs.updateEntry r c u_hat`. -/
@[simp, grind =]
theorem RowSampler.updateEntry_Y {I R F : ℕ} (rs : RowSampler I R F) (r : Fin I) (c : Fin R)
    (u_hat : ℝ) : (rs.updateEntry r c u_hat).Y = rs.Y := by rfl

/-- Updated tree of `rs.updateEntry r c u_hat`. -/
@[simp, grind =]
theorem RowSampler.updateEntry_tree {I R F : ℕ} (rs : RowSampler I R F) (r : Fin I) (c : Fin R)
    (u_hat : ℝ) :
    (rs.updateEntry r c u_hat).tree = rs.tree.map fun t ↦ t.updateEntry rs.U r c u_hat := by rfl

end Papers.arxiv_2301_12584
