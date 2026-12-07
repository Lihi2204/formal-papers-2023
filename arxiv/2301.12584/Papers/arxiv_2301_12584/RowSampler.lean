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

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2301_12584.RowSamplerTree

import Mathlib.Tactic.FinCases

/-!
# Efficient Segment-Tree Row Sampler for Khatri-Rao Conditional Distributions

This module formalizes the binary segment-tree row sampling data structure, query execution,
uniform `[0, 1)` inversion sampling correctness, and exact non-asymptotic and asymptotic complexity
bounds for sampling rows of `U ∈ ℝ^{I × R}` according to
`q_{h, U, Y}(s) = C^{-1} \langle h h^\top, U[s, :]^\top U[s, :], Y \rangle` (including the
small-row `I < F` direct-scan regime using `O(1)` storage with no cached partial Gram matrices).

## Main declarations

- `Papers.arxiv_2301_12584.RowSampler`, `buildRowSampler`, `RowSampler.root_partialGram`,
  `RowSampler.storageScalars`, `buildRowSampler_storageScalars`: cached binary segment-tree row
  sampler (`tree = none` when `I < F`, `tree = some t` when `F ≤ I`).
- `Papers.arxiv_2301_12584.branchThreshold`, `leafSlice`, `leafWeights`, `rank1LeafWeight`,
  `SegTree.searchFrom`, `RowSampler.querySample`: branching thresholds, leaf weight evaluation,
  rank-1 Hadamard-square simplification, binary-search plus leaf-scan sampling, and direct scan
  when `tree = none`.
- `Papers.arxiv_2301_12584.prefixSum`, `SegTree.searchStep_invariant`, `SegTree.searchFrom_spec`,
  `exactInversionSample`, `RowSampler.querySample_eq_exactInversionSample`,
  `RowSampler.map_volume_Ico_querySample`: contiguous prefix-interval invariant, equivalence with
  exact inversion sampling on `[0, 1)`, and Lebesgue pushforward equality to
  `(rowDistPMF ...).toMeasure`.
- `Papers.arxiv_2301_12584.buildOps`, `storageScalars`, `queryOps`, `rank1QueryOps`,
  `buildOps_isBigO`, `storageScalars_isBigO`, `storageScalars_lt_isBigO`, `queryOps_isBigO_log`,
  `rank1QueryOps_isBigO_log`: exact arithmetic and storage counters and `Asymptotics.IsBigO`
  bounds.
- `Papers.arxiv_2301_12584.witnessSampler`, `witnessSmallSampler`: concrete non-degenerate
  witnesses for both `F ≤ I` (`I = 5, R = 2, F = 2`) and `I < F` (`I = 2, R = 2, F = 4`).

## Source correspondence

- `neurips_2023.tex`, Section 3.1 (Lemma 3.2, lines 522–590, Eq. (7)): target row distribution
  `q_{h, U, Y}`, partial Gram matrix caching, `I < F` `O(1)` storage reduction, and time/space
  bounds.
- `neurips_2023.tex`, Appendix A.5 (lines 1247–1409, Algorithm 3 `BuildSampler`, Algorithm 4
  `RowSample`, Eq. (18), rank-1 diagonal identity line 1350): tree construction, binary search
  with early leaf termination, small-row bypass, and uniform `[0, 1)` inversion proof.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_12584

open scoped Filter Matrix

/-! ### RowSampler Data Structure and Small-Row `O(1)` Storage Regime -/

/-- Cached segment-tree row sampler data structure for `U ∈ ℝ^{I × R}`, positive semidefinite
`Y ∈ ℝ^{R × R}`, and leaf segment size bound `F`. In the small-row regime `I < F`, `tree = none`
and zero partial Gram matrices are cached (`O(1)` storage overhead). -/
@[ext]
structure RowSampler (I R F : ℕ) where
  /-- Input factor matrix `U ∈ ℝ^{I × R}`. -/
  U : Matrix (Fin I) (Fin R) ℝ
  /-- Positive semidefinite weighting matrix `Y ∈ ℝ^{R × R}`. -/
  Y : Matrix (Fin R) (Fin R) ℝ
  /-- Proof that `Y` is positive semidefinite. -/
  hY : Y.PosSemidef
  /-- Proof that leaf segment capacity `F` is positive. -/
  hF : 0 < F
  /-- Proof that row count `I` is positive. -/
  hI : 0 < I
  /-- Cached binary segment tree over `[0, I)`, omitted (`none`) when `I < F`. -/
  tree : Option (SegTree R)
  /-- `tree = none` if and only if `I < F`. -/
  tree_none_iff : tree = none ↔ I < F
  /-- Whenever `tree = some t`, `t` spans `[0, I)` and satisfies `t.IsValid U F`. -/
  tree_valid : ∀ t, tree = some t → t.lo = 0 ∧ t.hi = I ∧ t.IsValid U F

/-- Constructs a `RowSampler I R F`, omitting the segment tree (`tree = none`) when `I < F` and
building `buildSegTree U F hF 0 I` when `F ≤ I`. -/
def buildRowSampler {I R F : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin R) (Fin R) ℝ) (hY : Y.PosSemidef) (hF : 0 < F) (hI : 0 < I) :
    RowSampler I R F where
  U := U
  Y := Y
  hY := hY
  hF := hF
  hI := hI
  tree := if I < F then none else some (buildSegTree U F hF 0 I)
  tree_none_iff := by
    split_ifs with h
    · simp [h]
    · simp [h]
  tree_valid := fun t ht ↦ by
    by_cases h : I < F
    · simp [h] at ht
    · simp only [h, ↓reduceIte, Option.some.injEq] at ht
      subst ht
      exact ⟨buildSegTree_lo U F hF 0 I, buildSegTree_hi U F hF hI.le,
        buildSegTree_isValid U F hF hI le_rfl⟩

/-- Input matrix `U` of `buildRowSampler U Y hY hF hI`. -/
@[simp, grind =]
theorem buildRowSampler_U {I R F : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin R) (Fin R) ℝ) (hY : Y.PosSemidef) (hF : 0 < F) (hI : 0 < I) :
    (buildRowSampler U Y hY hF hI).U = U := by rfl

/-- Weighting matrix `Y` of `buildRowSampler U Y hY hF hI`. -/
@[simp, grind =]
theorem buildRowSampler_Y {I R F : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin R) (Fin R) ℝ) (hY : Y.PosSemidef) (hF : 0 < F) (hI : 0 < I) :
    (buildRowSampler U Y hY hF hI).Y = Y := by rfl

/-- In the small-row regime `I < F`, `buildRowSampler` caches no segment tree (`tree = none`). -/
@[simp]
theorem buildRowSampler_tree_of_lt {I R F : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin R) (Fin R) ℝ) (hY : Y.PosSemidef) (hF : 0 < F) (hI : 0 < I)
    (hlt : I < F) : (buildRowSampler U Y hY hF hI).tree = none := by
  dsimp [buildRowSampler]; exact ite_eq_left hlt

/-- When `F ≤ I`, `buildRowSampler` stores `some (buildSegTree U F hF 0 I)`. -/
@[simp]
theorem buildRowSampler_tree_of_le {I R F : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin R) (Fin R) ℝ) (hY : Y.PosSemidef) (hF : 0 < F) (hI : 0 < I)
    (hle : F ≤ I) : (buildRowSampler U Y hY hF hI).tree = some (buildSegTree U F hF 0 I) := by
  dsimp [buildRowSampler]; exact ite_eq_right (not_lt.mpr hle)

/-- Whenever `rs.tree = some t`, its cached root partial Gram matrix equals `rs.Uᵀ * rs.U`. -/
theorem RowSampler.root_partialGram {I R F : ℕ} (rs : RowSampler I R F) {t : SegTree R}
    (ht : rs.tree = some t) : t.partialGram = rs.Uᵀ * rs.U := by
  obtain ⟨hlo, hhi, hval⟩ := rs.tree_valid t ht
  rw [hval.partialGram_eq, hlo, hhi, segmentGram_zero_self]

/-! ### Branch Thresholds, Leaf Weights, Rank-1 Identity, and Query Procedure -/

/-- Branching threshold `C^{-1} \langle h h^\top, G^v, Y \rangle` at an internal node. -/
noncomputable def branchThreshold {R : ℕ} (h : Fin R → ℝ) (C : ℝ)
    (G : Matrix (Fin R) (Fin R) ℝ) (Y : Matrix (Fin R) (Fin R) ℝ) : ℝ :=
  C⁻¹ * genInner (Matrix.vecMulVec h h) G Y

theorem branchThreshold_def {R : ℕ} (h : Fin R → ℝ) (C : ℝ)
    (G : Matrix (Fin R) (Fin R) ℝ) (Y : Matrix (Fin R) (Fin R) ℝ) :
    branchThreshold h C G Y = C⁻¹ * genInner (Matrix.vecMulVec h h) G Y := by rfl

/-- `branchThreshold` on `segmentGram U lo hi` sums `C⁻¹ * rowQuadWeight h U Y s`. -/
theorem branchThreshold_segmentGram {I R : ℕ} (h : Fin R → ℝ) (C : ℝ)
    (U : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin R) (Fin R) ℝ) (lo hi : ℕ) :
    branchThreshold h C (segmentGram U lo hi) Y =
      ∑ s : Fin I, if lo ≤ s.1 ∧ s.1 < hi then C⁻¹ * rowQuadWeight h U Y s else 0 := by
  rw [branchThreshold_def, genInner_segmentGram, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp

/-- Contiguous row submatrix `W = U[lo : hi, :]` of dimensions `(hi - lo) × R`. -/
def leafSlice {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (lo hi : ℕ) :
    Matrix (Fin (hi - lo)) (Fin R) ℝ :=
  Matrix.of fun k r ↦ if hk : lo + k.1 < I then U ⟨lo + k.1, hk⟩ r else 0

@[simp, grind =]
theorem leafSlice_apply {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (lo hi : ℕ)
    (k : Fin (hi - lo)) (r : Fin R) :
    leafSlice U lo hi k r = if hk : lo + k.1 < I then U ⟨lo + k.1, hk⟩ r else 0 := by rfl

/-- Leaf probability vector `C^{-1} \mathrm{diag}(W \cdot (h h^\top \odot Y) \cdot W^\top)`. -/
noncomputable def leafWeights {I R : ℕ} (h : Fin R → ℝ) (C : ℝ)
    (U : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin R) (Fin R) ℝ)
    (lo hi : ℕ) : Fin (hi - lo) → ℝ :=
  let W := leafSlice U lo hi
  C⁻¹ • Matrix.diag (W * Matrix.hadamard (Matrix.vecMulVec h h) Y * Wᵀ)

theorem leafWeights_def {I R : ℕ} (h : Fin R → ℝ) (C : ℝ)
    (U : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin R) (Fin R) ℝ) (lo hi : ℕ) :
    leafWeights h C U Y lo hi =
      let W := leafSlice U lo hi
      C⁻¹ • Matrix.diag (W * Matrix.hadamard (Matrix.vecMulVec h h) Y * Wᵀ) := by rfl

/-- Exactness of leaf probability evaluation for `hi ≤ I` and `i ∈ [lo, hi)`. -/
theorem leafWeights_correct {I R : ℕ} (h : Fin R → ℝ) (C : ℝ)
    (U : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin R) (Fin R) ℝ)
    {lo hi : ℕ} (hhi : hi ≤ I) (i : Fin I) (hlo : lo ≤ i.1) (hilt : i.1 < hi) :
    leafWeights h C U Y lo hi ⟨i.1 - lo, by omega⟩ = C⁻¹ * rowQuadWeight h U Y i := by
  let _ := hhi
  simp only [leafWeights, Pi.smul_apply, smul_eq_mul, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.hadamard_apply, Matrix.vecMulVec_apply, leafSlice_apply]
  congr 1
  have hltI : lo + (i.1 - lo) < I := by have := i.2; omega
  have hid : (⟨lo + (i.1 - lo), hltI⟩ : Fin I) = i := Fin.ext (Nat.add_sub_cancel' hlo)
  simp only [hltI, ↓reduceDIte]
  rw [hid]
  simp only [rowQuadWeight_def, genInner_def, Matrix.vecMulVec_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ by ring

/-- Rank-1 leaf probability formula `C^{-1} ((W *ᵥ (h * u))_k)^2` when `Y = u u^\top`. -/
noncomputable def rank1LeafWeight {I R : ℕ} (h u : Fin R → ℝ) (C : ℝ)
    (U : Matrix (Fin I) (Fin R) ℝ) (lo hi : ℕ) : Fin (hi - lo) → ℝ :=
  fun k ↦ C⁻¹ * (Matrix.mulVec (leafSlice U lo hi) (h * u) k) ^ 2

theorem rank1LeafWeight_def {I R : ℕ} (h u : Fin R → ℝ) (C : ℝ)
    (U : Matrix (Fin I) (Fin R) ℝ) (lo hi : ℕ) :
    rank1LeafWeight h u C U lo hi =
      fun k ↦ C⁻¹ * (Matrix.mulVec (leafSlice U lo hi) (h * u) k) ^ 2 := by rfl

/-- Elementwise square identity for `\mathrm{diag}(W (h h^\top \odot u u^\top) W^\top)`. -/
theorem diag_hadamard_vecMulVec_eq_sq {m R : ℕ} (W : Matrix (Fin m) (Fin R) ℝ)
    (h u : Fin R → ℝ) :
    Matrix.diag (W * Matrix.hadamard (Matrix.vecMulVec h h) (Matrix.vecMulVec u u) * Wᵀ) =
      fun k ↦ (Matrix.mulVec W (h * u) k) ^ 2 := by
  ext k
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.hadamard_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.mul_apply, sq]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ by ring

/-- Rank-1 leaf weight equivalence: `leafWeights` coincides with `rank1LeafWeight` for
`Y = Matrix.vecMulVec u u`. -/
theorem leafWeights_rank1_eq {I R : ℕ} (h u : Fin R → ℝ) (C : ℝ)
    (U : Matrix (Fin I) (Fin R) ℝ) (lo hi : ℕ) :
    leafWeights h C U (Matrix.vecMulVec u u) lo hi = rank1LeafWeight h u C U lo hi := by
  ext k
  rw [leafWeights_def, Pi.smul_apply, smul_eq_mul, diag_hadamard_vecMulVec_eq_sq,
    rank1LeafWeight_def]

/-- Linear scan helper over `m` leaf weights starting from index `k` and running sum `acc`. -/
noncomputable def scanLeafAux (w : ℕ → ℝ) (m k : ℕ) (acc d : ℝ) : ℕ :=
  if hk : k + 1 < m then
    let acc' := acc + w k
    if d < acc' then k else scanLeafAux w m (k + 1) acc' d
  else
    k
termination_by m - k

/-- Index bound `scanLeafAux w m k acc d < m` whenever `k < m`. -/
theorem scanLeafAux_lt {w : ℕ → ℝ} {m k : ℕ} (hk : k < m) (acc d : ℝ) :
    scanLeafAux w m k acc d < m := by
  induction hrem : m - k using Nat.strong_induction_on generalizing k acc with
  | ind rem ih =>
    rw [scanLeafAux]
    by_cases h1 : k + 1 < m
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : d < acc + w k
      · simp only [h2, ↓reduceIte]; exact Nat.lt_of_succ_lt h1
      · simp only [h2, ↓reduceIte]
        exact ih (m - (k + 1)) (by omega) (k := k + 1) h1 (acc + w k) rfl
    · simp only [h1, ↓reduceDIte]; exact hk

private theorem scanLeafAux_spec {w : ℕ → ℝ} {m k : ℕ} (hk : k < m)
    {low acc d : ℝ} (hacc : acc = low + ∑ j ∈ Finset.range k, w j)
    (hle : acc ≤ d) (hlt : d < low + ∑ j ∈ Finset.range m, w j) :
    let r := scanLeafAux w m k acc d
    k ≤ r ∧ r < m ∧
      low + ∑ j ∈ Finset.range r, w j ≤ d ∧
      d < low + ∑ j ∈ Finset.range (r + 1), w j := by
  induction hrem : m - k using Nat.strong_induction_on generalizing k acc with
  | ind rem ih =>
    rw [scanLeafAux]
    by_cases h1 : k + 1 < m
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : d < acc + w k
      · simp only [h2, ↓reduceIte]
        refine ⟨le_rfl, Nat.lt_of_succ_lt h1, hacc ▸ hle, ?_⟩
        rw [Finset.sum_range_succ, ← add_assoc, ← hacc]
        exact h2
      · simp only [h2, ↓reduceIte]
        have hacc' : acc + w k = low + ∑ j ∈ Finset.range (k + 1), w j := by
          rw [Finset.sum_range_succ, ← add_assoc, hacc]
        obtain ⟨hr1, hr2, hr3, hr4⟩ :=
          ih (m - (k + 1)) (by omega) (k := k + 1) h1 hacc' (not_lt.mp h2) rfl
        exact ⟨le_trans (Nat.le_succ k) hr1, hr2, hr3, hr4⟩
    · simp only [h1, ↓reduceDIte]
      have hkm : k + 1 = m := by omega
      exact ⟨le_rfl, hk, hacc ▸ hle, hkm ▸ hlt⟩

/-- Recursive segment-tree binary search and leaf scan starting at node `t`. -/
noncomputable def SegTree.searchFrom {I R : ℕ} (t : SegTree R) (U : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin R) (Fin R) ℝ) (h : Fin R → ℝ) (C low d : ℝ) : ℕ :=
  match t with
  | .leaf lo hi _ =>
    let w := leafWeights h C U Y lo hi
    lo + scanLeafAux (fun k ↦ if hk : k < hi - lo then w ⟨k, hk⟩ else 0) (hi - lo) 0 low d
  | .node _ _ _ _ left right =>
    let cutoff := low + branchThreshold h C left.partialGram Y
    if d < cutoff then left.searchFrom U Y h C low d
    else right.searchFrom U Y h C cutoff d

@[simp, grind =]
theorem SegTree.searchFrom_leaf {I R : ℕ} (lo hi : ℕ) (G : Matrix (Fin R) (Fin R) ℝ)
    (U : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin R) (Fin R) ℝ)
    (h : Fin R → ℝ) (C low d : ℝ) :
    (SegTree.leaf lo hi G).searchFrom U Y h C low d =
      lo + scanLeafAux (fun k ↦ if hk : k < hi - lo then
        leafWeights h C U Y lo hi ⟨k, hk⟩ else 0) (hi - lo) 0 low d := by rfl

@[simp, grind =]
theorem SegTree.searchFrom_node {I R : ℕ} (lo mid hi : ℕ) (G : Matrix (Fin R) (Fin R) ℝ)
    (left right : SegTree R) (U : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin R) (Fin R) ℝ)
    (h : Fin R → ℝ) (C low d : ℝ) :
    (SegTree.node lo mid hi G left right).searchFrom U Y h C low d =
      let cutoff := low + branchThreshold h C left.partialGram Y
      if d < cutoff then left.searchFrom U Y h C low d
      else right.searchFrom U Y h C cutoff d := by rfl

/-- For any valid segment tree `t`, `t.searchFrom` returns an index strictly below `t.hi`. -/
theorem SegTree.searchFrom_lt_hi {I R F : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    {t : SegTree R} (ht : t.IsValid U F) (Y : Matrix (Fin R) (Fin R) ℝ)
    (h : Fin R → ℝ) (C low d : ℝ) :
    t.searchFrom U Y h C low d < t.hi := by
  induction ht generalizing low with
  | @leaf lo hi G hlohi _ _ _ =>
    rw [SegTree.searchFrom_leaf, SegTree.leaf_hi]
    have := scanLeafAux_lt (w := fun k ↦ if hk : k < hi - lo then
      leafWeights h C U Y lo hi ⟨k, hk⟩ else 0) (by omega : 0 < hi - lo) low d
    omega
  | @node lo mid hi G left right h1 h2 _ _ hl1 _ hr1 _ _ _ ihl ihr =>
    rw [SegTree.searchFrom_node, SegTree.node_hi]
    dsimp only
    split_ifs
    · exact lt_trans (hl1 ▸ ihl low) h2
    · exact hr1 ▸ ihr _

private noncomputable def rowSamplerQueryVal {I R F : ℕ} (rs : RowSampler I R F)
    (h : Fin R → ℝ) (d : ℝ) : ℕ :=
  match rs.tree with
  | none =>
    let C := ∑ s : Fin I, rowQuadWeight h rs.U rs.Y s
    let w := leafWeights h C rs.U rs.Y 0 I
    scanLeafAux (fun k ↦ if hk : k < I then w ⟨k, hk⟩ else 0) I 0 0 d
  | some t =>
    let C := genInner (Matrix.vecMulVec h h) t.partialGram rs.Y
    t.searchFrom rs.U rs.Y h C 0 d

private theorem rowSamplerQueryVal_lt {I R F : ℕ} (rs : RowSampler I R F)
    (h : Fin R → ℝ) (d : ℝ) : rowSamplerQueryVal rs h d < I := by
  cases htree : rs.tree with
  | none =>
    simpa [rowSamplerQueryVal, htree] using scanLeafAux_lt rs.hI 0 d
  | some t =>
    simp only [rowSamplerQueryVal, htree]
    exact lt_of_lt_of_eq
      (SegTree.searchFrom_lt_hi rs.U (rs.tree_valid t htree).2.2 rs.Y h _ 0 d)
      (rs.tree_valid t htree).2.1

/-- Draws a row index in `Fin I` from `rs : RowSampler I R F` given `h` and `d ∈ [0, 1)`.
When `rs.tree = none` (`I < F`), directly computes `C = ∑ s, rowQuadWeight h rs.U rs.Y s` and
scans the `I` leaf weights without traversing any tree or reading cached partial Gram matrices. -/
noncomputable def RowSampler.querySample {I R F : ℕ} (rs : RowSampler I R F)
    (h : Fin R → ℝ) (d : ℝ) : Fin I :=
  ⟨rowSamplerQueryVal rs h d, rowSamplerQueryVal_lt rs h d⟩

/-- Coordinate formula for `RowSampler.querySample` when `rs.tree = none` (`I < F`). -/
theorem RowSampler.querySample_of_none {I R F : ℕ} (rs : RowSampler I R F)
    (htree : rs.tree = none) (h : Fin R → ℝ) (d : ℝ) :
    (rs.querySample h d).1 =
      let C := ∑ s : Fin I, rowQuadWeight h rs.U rs.Y s
      scanLeafAux (fun k ↦ if hk : k < I then
        leafWeights h C rs.U rs.Y 0 I ⟨k, hk⟩ else 0) I 0 0 d := by
  simp [RowSampler.querySample, rowSamplerQueryVal, htree]

/-- Coordinate formula for `RowSampler.querySample` when `rs.tree = some t` (`F ≤ I`). -/
theorem RowSampler.querySample_of_some {I R F : ℕ} (rs : RowSampler I R F)
    {t : SegTree R} (htree : rs.tree = some t) (h : Fin R → ℝ) (d : ℝ) :
    (rs.querySample h d).1 =
      t.searchFrom rs.U rs.Y h (genInner (Matrix.vecMulVec h h) t.partialGram rs.Y) 0 d := by
  simp [RowSampler.querySample, rowSamplerQueryVal, htree]

/-! ### Prefix-Interval Invariant, Inversion Sampling, and Pushforward Measure -/

/-- Cumulative prefix sum `∑_{s < k} w(s)` of a weight vector `w : Fin I → ℝ`. -/
def prefixSum {I : ℕ} (w : Fin I → ℝ) (k : ℕ) : ℝ :=
  ∑ s : Fin I, if s.1 < k then w s else 0

theorem prefixSum_def {I : ℕ} (w : Fin I → ℝ) (k : ℕ) :
    prefixSum w k = ∑ s : Fin I, if s.1 < k then w s else 0 := by rfl

@[simp, grind =]
theorem prefixSum_zero {I : ℕ} (w : Fin I → ℝ) : prefixSum w 0 = 0 := by
  simp [prefixSum_def]

/-- Cumulative sum over all `I` entries equals `∑ s, w s`. -/
theorem prefixSum_self {I : ℕ} (w : Fin I → ℝ) : prefixSum w I = ∑ s : Fin I, w s := by
  simp [prefixSum_def, Fin.is_lt]

/-- Recurrence `prefixSum w (k + 1) = prefixSum w k + w ⟨k, hk⟩` for `k < I`. -/
theorem prefixSum_succ {I : ℕ} (w : Fin I → ℝ) {k : ℕ} (hk : k < I) :
    prefixSum w (k + 1) = prefixSum w k + w ⟨k, hk⟩ := by
  have h1 : prefixSum w (k + 1) =
      ∑ s : Fin I, ((if s.1 < k then w s else 0) + (if s = ⟨k, hk⟩ then w s else 0)) := by
    rw [prefixSum_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s = ⟨k, hk⟩
    · subst hs; simp
    · have hval : s.1 ≠ k := fun h ↦ hs (Fin.ext h)
      simp only [hs, ↓reduceIte, add_zero]
      by_cases hlt : s.1 < k
      · simp only [hlt, Nat.lt_succ_of_lt hlt, ↓reduceIte]
      · have hlt1 : ¬ (s.1 < k + 1) := by omega
        simp only [hlt, hlt1, ↓reduceIte]
  rw [h1, Finset.sum_add_distrib, ← prefixSum_def]
  simp

/-- Difference of prefix sums `prefixSum w hi - prefixSum w lo` for `lo ≤ hi`. -/
theorem prefixSum_sub_eq {I : ℕ} (w : Fin I → ℝ) {lo hi : ℕ} (hle : lo ≤ hi) :
    prefixSum w hi - prefixSum w lo =
      ∑ s : Fin I, if lo ≤ s.1 ∧ s.1 < hi then w s else 0 := by
  simp only [prefixSum_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp <;> omega

/-- Monotonicity of `prefixSum w` for nonnegative weights `w`. -/
theorem prefixSum_mono {I : ℕ} {w : Fin I → ℝ} (hw : ∀ s, 0 ≤ w s)
    {a b : ℕ} (hab : a ≤ b) : prefixSum w a ≤ prefixSum w b := by
  simp only [prefixSum_def]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  split_ifs
  · exact le_rfl
  · omega
  · exact hw s
  · exact le_rfl

private lemma prefixSum_add_eq_range {I : ℕ} (q : Fin I → ℝ) (w : ℕ → ℝ)
    {lo k : ℕ} (hk : lo + k ≤ I)
    (hw : ∀ (j : ℕ) (hj : j < k), w j = q ⟨lo + j, by omega⟩) :
    prefixSum q lo + ∑ j ∈ Finset.range k, w j = prefixSum q (lo + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : lo + k < I := by omega
    rw [Finset.sum_range_succ, ← add_assoc,
      ih (by omega) (fun j hj ↦ hw j (Nat.lt_succ_of_lt hj)),
      hw k (lt_add_one k), ← Nat.add_assoc lo k 1, prefixSum_succ q hk']

/-- Single-step contiguous prefix-interval invariant at an internal node of `SegTree.searchFrom`. -/
theorem SegTree.searchStep_invariant {I R F : ℕ} {U : Matrix (Fin I) (Fin R) ℝ}
    {lo mid hi : ℕ} {G : Matrix (Fin R) (Fin R) ℝ} {left right : SegTree R}
    (ht : (SegTree.node lo mid hi G left right).IsValid U F)
    (Y : Matrix (Fin R) (Fin R) ℝ) (h : Fin R → ℝ) {low d : ℝ}
    (hlow : low = prefixSum (rowDist h U Y) lo)
    (hd : prefixSum (rowDist h U Y) lo ≤ d ∧ d < prefixSum (rowDist h U Y) hi) :
    let q := rowDist h U Y
    let C := rowNormConst h U Y
    let cutoff := low + branchThreshold h C left.partialGram Y
    (d < cutoff →
      low = prefixSum q left.lo ∧ prefixSum q left.lo ≤ d ∧ d < prefixSum q left.hi) ∧
    (¬ (d < cutoff) →
      cutoff = prefixSum q right.lo ∧ prefixSum q right.lo ≤ d ∧ d < prefixSum q right.hi) := by
  cases ht with
  | node h1 h2 _ hl0 hl1 hr0 hr1 _ hleft _ =>
    intro q C cutoff
    have hcut : cutoff = prefixSum q mid := by
      dsimp only [cutoff, C]
      rw [hlow, hleft.partialGram_eq, hl0, hl1, branchThreshold_segmentGram]
      simp_rw [← rowDist_def]
      rw [← prefixSum_sub_eq q h1.le]
      ring
    refine ⟨fun hlt ↦ ?_, fun hnlt ↦ ?_⟩
    · rw [hl0, hl1]; exact ⟨hlow, hd.1, hcut ▸ hlt⟩
    · rw [hr0, hr1, hcut]; exact ⟨rfl, not_lt.mp (hcut ▸ hnlt), hd.2⟩

/-- Full contiguous prefix-interval invariant: if `low = prefixSum q t.lo` and
`prefixSum q t.lo ≤ d < prefixSum q t.hi`, then `s = t.searchFrom U Y h C low d` satisfies
`t.lo ≤ s < t.hi` and `prefixSum q s ≤ d < prefixSum q (s + 1)`. -/
theorem SegTree.searchFrom_spec {I R F : ℕ} {U : Matrix (Fin I) (Fin R) ℝ}
    {t : SegTree R} (ht : t.IsValid U F)
    (Y : Matrix (Fin R) (Fin R) ℝ) (h : Fin R → ℝ) {low d : ℝ}
    (hlow : low = prefixSum (rowDist h U Y) t.lo)
    (hd : prefixSum (rowDist h U Y) t.lo ≤ d ∧ d < prefixSum (rowDist h U Y) t.hi) :
    let q := rowDist h U Y
    let s := t.searchFrom U Y h (rowNormConst h U Y) low d
    t.lo ≤ s ∧ s < t.hi ∧ prefixSum q s ≤ d ∧ d < prefixSum q (s + 1) := by
  induction ht generalizing low with
  | @leaf lo hi G hlohi _ hhi _ =>
    intro q s
    simp only [SegTree.leaf_lo, SegTree.leaf_hi] at hlow hd ⊢
    set w := fun k ↦ if hk : k < hi - lo then
      leafWeights h (rowNormConst h U Y) U Y lo hi ⟨k, hk⟩ else 0
    have hw_eq : ∀ (k : ℕ) (hk : k < hi - lo), w k = q ⟨lo + k, by omega⟩ := by
      intro k hk
      simp only [w, hk, ↓reduceDIte]
      have hsub : (⟨lo + k - lo, by omega⟩ : Fin (hi - lo)) = ⟨k, hk⟩ :=
        Fin.ext (Nat.add_sub_cancel_left lo k)
      have hlo_k : lo ≤ lo + k := Nat.le_add_right lo k
      have hlt_k : lo + k < hi := by omega
      have hlw := leafWeights_correct h (rowNormConst h U Y) U Y hhi
        ⟨lo + k, lt_of_lt_of_le hlt_k hhi⟩ hlo_k hlt_k
      rw [← rowDist_def h U Y ⟨lo + k, lt_of_lt_of_le hlt_k hhi⟩] at hlw
      rwa [hsub] at hlw
    have hsum_m : low + ∑ j ∈ Finset.range (hi - lo), w j = prefixSum q hi := by
      rw [hlow, prefixSum_add_eq_range q w (by omega) hw_eq, Nat.add_sub_cancel' hlohi.le]
    obtain ⟨_, hr2, hr3, hr4⟩ := scanLeafAux_spec (w := w) (by omega : 0 < hi - lo)
      (by simp) (hlow ▸ hd.1) (hsum_m ▸ hd.2)
    set r := scanLeafAux w (hi - lo) 0 low d
    have hr_le : lo + r ≤ I := by omega
    have hr1_le : lo + (r + 1) ≤ I := by omega
    have hsum_r : low + ∑ j ∈ Finset.range r, w j = prefixSum q (lo + r) :=
      hlow ▸ prefixSum_add_eq_range q w hr_le (fun j hj ↦ hw_eq j (lt_trans hj hr2))
    have hsum_r1 : low + ∑ j ∈ Finset.range (r + 1), w j = prefixSum q (lo + r + 1) := by
      rw [hlow, prefixSum_add_eq_range q w hr1_le (fun j hj ↦ hw_eq j (by omega)), Nat.add_assoc]
    change lo ≤ lo + r ∧ lo + r < hi ∧ prefixSum q (lo + r) ≤ d ∧ d < prefixSum q (lo + r + 1)
    exact ⟨Nat.le_add_right lo r, by omega, hsum_r ▸ hr3, hsum_r1 ▸ hr4⟩
  | @node lo mid hi G left right h1 h2 hhi hl0 hl1 hr0 hr1 _ hleft hright ihl ihr =>
    intro q s
    rw [SegTree.node_lo] at hlow hd ⊢
    rw [SegTree.node_hi] at hd ⊢
    have hstep := SegTree.searchStep_invariant
      (.node h1 h2 hhi hl0 hl1 hr0 hr1 rfl hleft hright) Y h hlow hd
    dsimp only at hstep
    dsimp only [s]
    rw [SegTree.searchFrom_node]
    dsimp only
    split_ifs with hlt
    · obtain ⟨hL1, hL2, hL3⟩ := hstep.1 hlt
      obtain ⟨hA, hB, hC, hD⟩ := ihl hL1 ⟨hL2, hL3⟩
      exact ⟨hl0 ▸ hA, lt_trans (hl1 ▸ hB) h2, hC, hD⟩
    · obtain ⟨hR1, hR2, hR3⟩ := hstep.2 hlt
      obtain ⟨hA, hB, hC, hD⟩ := ihr hR1 ⟨hR2, hR3⟩
      exact ⟨le_trans h1.le (hr0 ▸ hA), hr1 ▸ hB, hC, hD⟩

/-- Exact inversion sampler on `[0, 1)` for a discrete probability vector `q : Fin I → ℝ`. -/
noncomputable def exactInversionSample {I : ℕ} (hI : 0 < I) (q : Fin I → ℝ) (d : ℝ) : Fin I :=
  ⟨scanLeafAux (fun k ↦ if hk : k < I then q ⟨k, hk⟩ else 0) I 0 0 d,
    scanLeafAux_lt hI 0 d⟩

/-- Exact inversion sampling places `d ∈ [0, 1)` inside `[prefixSum q s, prefixSum q (s + 1))`. -/
theorem exactInversionSample_spec {I : ℕ} (hI : 0 < I) {q : Fin I → ℝ}
    (_hq0 : ∀ s, 0 ≤ q s) (hq1 : ∑ s : Fin I, q s = 1)
    {d : ℝ} (hd : d ∈ Set.Ico (0 : ℝ) 1) :
    let s := exactInversionSample hI q d
    prefixSum q s.1 ≤ d ∧ d < prefixSum q (s.1 + 1) := by
  set w := fun k ↦ if hk : k < I then q ⟨k, hk⟩ else 0
  have hw_eq : ∀ (j : ℕ) (hj : j < I), w j = q ⟨0 + j, by omega⟩ := by
    intro j hj
    simp only [w, hj, ↓reduceDIte, Nat.zero_add]
  have hsum_I : (0 : ℝ) + ∑ j ∈ Finset.range I, w j = 1 := by
    rw [← prefixSum_zero q, prefixSum_add_eq_range q w (lo := 0) (by omega) hw_eq, Nat.zero_add,
      prefixSum_self q, hq1]
  obtain ⟨_, hr2, hr3, hr4⟩ := scanLeafAux_spec (w := w) hI (by simp) hd.1 (hsum_I ▸ hd.2)
  set r := scanLeafAux w I 0 0 d
  have hsum_r : (0 : ℝ) + ∑ j ∈ Finset.range r, w j = prefixSum q r := by
    simpa using prefixSum_add_eq_range q w (lo := 0) (by omega)
      (fun j hj ↦ hw_eq j (lt_trans hj hr2))
  have hsum_r1 : (0 : ℝ) + ∑ j ∈ Finset.range (r + 1), w j = prefixSum q (r + 1) := by
    simpa using prefixSum_add_eq_range q w (lo := 0) (by omega)
      (fun j hj ↦ hw_eq j (by omega))
  change prefixSum q r ≤ d ∧ d < prefixSum q (r + 1)
  exact ⟨hsum_r ▸ hr3, hsum_r1 ▸ hr4⟩

private theorem prefixInterval_unique {I : ℕ} {q : Fin I → ℝ} (hq0 : ∀ s, 0 ≤ q s)
    {d : ℝ} {s₁ s₂ : Fin I}
    (h1 : prefixSum q s₁.1 ≤ d ∧ d < prefixSum q (s₁.1 + 1))
    (h2 : prefixSum q s₂.1 ≤ d ∧ d < prefixSum q (s₂.1 + 1)) : s₁ = s₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := prefixSum_mono hq0 hlt; linarith
  · have := prefixSum_mono hq0 hgt; linarith

/-- Characterization of `exactInversionSample hI q d = s` on `d ∈ [0, 1)`. -/
theorem exactInversionSample_eq_iff {I : ℕ} (hI : 0 < I) {q : Fin I → ℝ}
    (hq0 : ∀ s, 0 ≤ q s) (hq1 : ∑ s : Fin I, q s = 1)
    {d : ℝ} (hd : d ∈ Set.Ico (0 : ℝ) 1) (s : Fin I) :
    exactInversionSample hI q d = s ↔ prefixSum q s.1 ≤ d ∧ d < prefixSum q (s.1 + 1) :=
  ⟨fun h ↦ h ▸ exactInversionSample_spec hI hq0 hq1 hd,
    fun hs ↦ prefixInterval_unique hq0 (exactInversionSample_spec hI hq0 hq1 hd) hs⟩

/-- `RowSampler.querySample` equals `exactInversionSample` everywhere on `[0, 1)` in both the
small-row (`tree = none`) and segment-tree (`tree = some t`) regimes. -/
theorem RowSampler.querySample_eq_exactInversionSample {I R F : ℕ} (rs : RowSampler I R F)
    {h : Fin R → ℝ} (hC : 0 < rowNormConst h rs.U rs.Y)
    {d : ℝ} (hd : d ∈ Set.Ico (0 : ℝ) 1) :
    rs.querySample h d = exactInversionSample rs.hI (rowDist h rs.U rs.Y) d := by
  set q := rowDist h rs.U rs.Y
  have hq0 : ∀ s, 0 ≤ q s := rowDist_nonneg rs.hY
  have hq1 : ∑ s : Fin I, q s = 1 := sum_rowDist_eq_one hC.ne'
  have hq_spec : prefixSum q (rs.querySample h d).1 ≤ d ∧
      d < prefixSum q ((rs.querySample h d).1 + 1) := by
    cases htree : rs.tree with
    | none =>
      have hIF : I < F := rs.tree_none_iff.mp htree
      have hv : (SegTree.leaf 0 I (segmentGram rs.U 0 I)).IsValid rs.U F :=
        .leaf rs.hI (by omega) le_rfl rfl
      have hspec := SegTree.searchFrom_spec hv rs.Y h
        (by rw [SegTree.leaf_lo, prefixSum_zero])
        (by rw [SegTree.leaf_lo, SegTree.leaf_hi, prefixSum_zero, prefixSum_self, hq1]; exact hd)
      have hC_sum : (∑ s : Fin I, rowQuadWeight h rs.U rs.Y s) = rowNormConst h rs.U rs.Y :=
        (rowNormConst_eq_sum_rowQuadWeight h rs.U rs.Y).symm
      have hval : (rs.querySample h d).1 =
          (SegTree.leaf 0 I (segmentGram rs.U 0 I)).searchFrom rs.U rs.Y h
            (rowNormConst h rs.U rs.Y) 0 d := by
        rw [rs.querySample_of_none htree, SegTree.searchFrom_leaf, Nat.zero_add]
        simp only [Nat.sub_zero, hC_sum]
      rw [hval]
      exact ⟨hspec.2.2.1, hspec.2.2.2⟩
    | some t =>
      obtain ⟨hlo, hhi, hval⟩ := rs.tree_valid t htree
      have hC_eq : genInner (Matrix.vecMulVec h h) t.partialGram rs.Y =
          rowNormConst h rs.U rs.Y := by
        rw [rs.root_partialGram htree, rowNormConst_def]
      have hd_tree : prefixSum q t.lo ≤ d ∧ d < prefixSum q t.hi := by
        rw [hlo, hhi, prefixSum_zero, prefixSum_self, hq1]
        exact hd
      obtain ⟨_, _, h1, h2⟩ := t.searchFrom_spec hval rs.Y h
        (by rw [hlo, prefixSum_zero]) hd_tree
      rw [rs.querySample_of_some htree, hC_eq]
      exact ⟨h1, h2⟩
  exact ((exactInversionSample_eq_iff rs.hI hq0 hq1 hd _).mpr hq_spec).symm

/-- Characterization of `rs.querySample h d = s` on `d ∈ [0, 1)`. -/
theorem RowSampler.querySample_eq_iff {I R F : ℕ} (rs : RowSampler I R F)
    {h : Fin R → ℝ} (hC : 0 < rowNormConst h rs.U rs.Y)
    {d : ℝ} (hd : d ∈ Set.Ico (0 : ℝ) 1) (s : Fin I) :
    rs.querySample h d = s ↔
      prefixSum (rowDist h rs.U rs.Y) s.1 ≤ d ∧
      d < prefixSum (rowDist h rs.U rs.Y) (s.1 + 1) := by
  rw [rs.querySample_eq_exactInversionSample hC hd,
    exactInversionSample_eq_iff rs.hI (rowDist_nonneg rs.hY) (sum_rowDist_eq_one hC.ne') hd]

private lemma measurable_scanLeafAux (w : ℕ → ℝ) (m k : ℕ) (acc : ℝ) :
    Measurable (fun d : ℝ ↦ scanLeafAux w m k acc d) := by
  induction hrem : m - k using Nat.strong_induction_on generalizing k acc with
  | ind rem ih =>
    have hfun : (fun d : ℝ ↦ scanLeafAux w m k acc d) =
        fun d : ℝ ↦ if hk : k + 1 < m then
          if d < acc + w k then k else scanLeafAux w m (k + 1) (acc + w k) d
        else k := by
      ext d; rw [scanLeafAux]
    rw [hfun]
    by_cases hk : k + 1 < m
    · simp only [hk, ↓reduceDIte]
      exact Measurable.ite measurableSet_Iio measurable_const
        (ih (m - (k + 1)) (by omega) (k + 1) (acc + w k) rfl)
    · simp only [hk, ↓reduceDIte]
      exact measurable_const

/-- Measurability of `SegTree.searchFrom` as a function of `d : ℝ`. -/
theorem SegTree.measurable_searchFrom {I R : ℕ} (t : SegTree R)
    (U : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin R) (Fin R) ℝ)
    (h : Fin R → ℝ) (C low : ℝ) :
    Measurable (fun d : ℝ ↦ t.searchFrom U Y h C low d) := by
  induction t generalizing low with
  | leaf lo hi G =>
    simp only [SegTree.searchFrom_leaf]
    exact Measurable.const_add (measurable_scanLeafAux _ _ _ _) lo
  | node lo mid hi G left right ihl ihr =>
    simp only [SegTree.searchFrom_node]
    exact Measurable.ite measurableSet_Iio (ihl low)
      (ihr (low + branchThreshold h C left.partialGram Y))

/-- Measurability of `RowSampler.querySample h` as a function of `d : ℝ`. -/
theorem RowSampler.measurable_querySample {I R F : ℕ} (rs : RowSampler I R F)
    (h : Fin R → ℝ) : Measurable (fun d : ℝ ↦ rs.querySample h d) := by
  cases htree : rs.tree with
  | none =>
    let C := ∑ s : Fin I, rowQuadWeight h rs.U rs.Y s
    let f : ℝ → ℕ := fun d ↦ scanLeafAux (fun k ↦ if hk : k < I then
      leafWeights h C rs.U rs.Y 0 I ⟨k, hk⟩ else 0) I 0 0 d
    have hm : Measurable f := measurable_scanLeafAux _ _ _ _
    intro t _
    have hpre : (fun d : ℝ ↦ rs.querySample h d) ⁻¹' t = f ⁻¹' (Fin.val '' t) := by
      ext d
      simp only [Set.mem_preimage, Set.mem_image]
      refine ⟨fun hd ↦ ⟨_, hd, rs.querySample_of_none htree h d⟩, fun ⟨s, hs, hval⟩ ↦ ?_⟩
      exact (Fin.ext ((rs.querySample_of_none htree h d).trans hval.symm)) ▸ hs
    rw [hpre]
    exact hm (Set.toFinite (Fin.val '' t)).measurableSet
  | some t =>
    have hm := t.measurable_searchFrom rs.U rs.Y h
      (genInner (Matrix.vecMulVec h h) t.partialGram rs.Y) 0
    intro s _
    have hpre : (fun d : ℝ ↦ rs.querySample h d) ⁻¹' s =
        (fun d : ℝ ↦ t.searchFrom rs.U rs.Y h
          (genInner (Matrix.vecMulVec h h) t.partialGram rs.Y) 0 d) ⁻¹' (Fin.val '' s) := by
      ext d
      simp only [Set.mem_preimage, Set.mem_image]
      refine ⟨fun hd ↦ ⟨_, hd, rs.querySample_of_some htree h d⟩, fun ⟨r, hr, hval⟩ ↦ ?_⟩
      exact (Fin.ext ((rs.querySample_of_some htree h d).trans hval.symm)) ▸ hr
    rw [hpre]
    exact hm (Set.toFinite (Fin.val '' s)).measurableSet

/-- Distributional correctness: pushing forward Lebesgue measure on `[0, 1)` under
`rs.querySample h` yields `(rowDistPMF rs.hY hC).toMeasure`. -/
theorem RowSampler.map_volume_Ico_querySample {I R F : ℕ} (rs : RowSampler I R F)
    (h : Fin R → ℝ) (hC : 0 < rowNormConst h rs.U rs.Y) :
    (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)).map (fun d ↦ rs.querySample h d) =
      (rowDistPMF rs.hY hC).toMeasure := by
  apply MeasureTheory.Measure.ext_of_singleton
  intro s
  set q := rowDist h rs.U rs.Y
  have hq0 : ∀ i, 0 ≤ q i := rowDist_nonneg rs.hY
  have hq1 : ∑ i : Fin I, q i = 1 := sum_rowDist_eq_one hC.ne'
  have hmeas := rs.measurable_querySample h
  rw [MeasureTheory.Measure.map_apply hmeas (measurableSet_singleton s),
    MeasureTheory.Measure.restrict_apply (hmeas (measurableSet_singleton s)),
    rowDistPMF_toMeasure_singleton rs.hY hC s]
  have h0_le : 0 ≤ prefixSum q s.1 := by
    rw [← prefixSum_zero q]; exact prefixSum_mono hq0 (Nat.zero_le s.1)
  have hs1_le : prefixSum q (s.1 + 1) ≤ 1 := by
    rw [← hq1, ← prefixSum_self q]; exact prefixSum_mono hq0 s.2
  have hpre : (fun d ↦ rs.querySample h d) ⁻¹' {s} ∩ Set.Ico (0 : ℝ) 1 =
      Set.Ico (prefixSum q s.1) (prefixSum q (s.1 + 1)) := by
    ext d
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
    constructor
    · rintro ⟨hqs, hd⟩; exact (rs.querySample_eq_iff hC hd s).mp hqs
    · rintro ⟨hlo, hhi⟩
      have hd : d ∈ Set.Ico (0 : ℝ) 1 := ⟨le_trans h0_le hlo, lt_of_lt_of_le hhi hs1_le⟩
      exact ⟨(rs.querySample_eq_iff hC hd s).mpr ⟨hlo, hhi⟩, hd⟩
  rw [hpre, Real.volume_Ico, prefixSum_sub_eq q (Nat.le_succ s.1)]
  congr 1
  rw [Finset.sum_eq_single s]
  · simp [q]
  · intro i _ hi
    have hval : i.1 ≠ s.1 := fun h ↦ hi (Fin.ext h)
    have hnot : ¬ (s.1 ≤ i.1 ∧ i.1 < s.1 + 1) := by omega
    simp only [hnot, ↓reduceIte]
  · intro hs_mem
    exact False.elim (hs_mem (Finset.mem_univ s))

/-! ### Exact Operation and Storage Counters and Complexity Bounds -/

/-- Exact scalar arithmetic operation count of `buildSegTree` on `U ∈ ℝ^{I × R}` with leaf
capacity `F`. -/
def buildOps (I R F : ℕ) : ℕ :=
  if I = 0 then 0 else 2 * I * R ^ 2 + ((I + F - 1) / F - 1) * R ^ 2

/-- Definitional expansion of `buildOps`. -/
theorem buildOps_def (I R F : ℕ) :
    buildOps I R F =
      if I = 0 then 0 else 2 * I * R ^ 2 + ((I + F - 1) / F - 1) * R ^ 2 := by rfl

/-- When rank `R = 0`, `buildOps I 0 F = 0`. -/
@[simp]
theorem buildOps_rank_zero (I F : ℕ) : buildOps I 0 F = 0 := by
  unfold buildOps; split_ifs <;> simp

/-- Recursive construction arithmetic operation counter on a `SegTree`. -/
def SegTree.buildOps {R : ℕ} : SegTree R → ℕ
  | .leaf lo hi _ => 2 * (hi - lo) * R ^ 2
  | .node _ _ _ _ l r => l.buildOps + r.buildOps + R ^ 2

/-- For `lo ≤ hi`, `(buildSegTree U F hF lo hi).buildOps` matches `buildOps (hi - lo) R F`. -/
theorem buildSegTree_buildOps {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (F : ℕ) (hF : 0 < F) {lo hi : ℕ} (hle : lo ≤ hi) :
    (buildSegTree U F hF lo hi).buildOps = buildOps (hi - lo) R F := by
  rcases eq_or_lt_of_le hle with rfl | hlohi
  · rw [buildSegTree_of_le U F hF (by omega), SegTree.buildOps, Nat.sub_self, buildOps]
    simp
  · clear hle
    induction hlen : hi - lo using Nat.strong_induction_on generalizing lo hi with
    | ind n ih =>
      by_cases hleF : hi - lo ≤ F
      · rw [buildSegTree_of_le U F hF hleF, SegTree.buildOps, buildOps,
          ite_eq_right (by omega)]
        have hpos : 1 ≤ (hi - lo + F - 1) / F := Nat.div_pos (by omega) hF
        have hle1 : (hi - lo + F - 1) / F ≤ 1 := by
          rw [Nat.div_le_iff_le_mul_add_pred hF]; omega
        have hsub0 : (hi - lo + F - 1) / F - 1 = 0 := by omega
        rw [← hlen, hsub0, zero_mul, add_zero]
      · obtain ⟨h1, h2, hlc, hrc⟩ := split_bounds hleF hF
        set mid := lo + ((hi - lo + F - 1) / F / 2) * F
        rw [buildSegTree_of_gt U F hF hleF, SegTree.buildOps,
          ih (mid - lo) (by omega) h1 rfl, ih (hi - mid) (by omega) h2 rfl]
        simp only [buildOps, ite_eq_right (by omega : ¬ (mid - lo = 0)),
          ite_eq_right (by omega : ¬ (hi - mid = 0)), hlc, hrc]
        set k := (hi - lo + F - 1) / F
        have hk2 := two_le_ceilDiv hleF hF
        have hkL1 : 1 ≤ k / 2 := Nat.div_pos hk2 (by decide)
        have hsplit : (hi - lo) = (mid - lo) + (hi - mid) := by omega
        have hk_split : k - 1 = (k / 2 - 1) + (k - k / 2 - 1) + 1 := by omega
        have hk_eq : k = (n + F - 1) / F := by simp [k, hlen]
        calc
          (2 * (mid - lo) * R ^ 2 + (k / 2 - 1) * R ^ 2) +
              (2 * (hi - mid) * R ^ 2 + (k - k / 2 - 1) * R ^ 2) + R ^ 2
            = 2 * ((mid - lo) + (hi - mid)) * R ^ 2 +
                ((k / 2 - 1) + (k - k / 2 - 1) + 1) * R ^ 2 := by ring
          _ = 2 * n * R ^ 2 + (k - 1) * R ^ 2 := by rw [← hsplit, ← hk_split, hlen]
          _ = buildOps n R F := by rw [buildOps, ite_eq_right (by omega), hk_eq]

/-- Non-asymptotic construction operation bound: `buildOps I R F ≤ 3 * I * R ^ 2` for `0 < F`. -/
theorem buildOps_le {I R F : ℕ} (hF : 0 < F) : buildOps I R F ≤ 3 * I * R ^ 2 := by
  by_cases hI : I = 0
  · subst hI; simp [buildOps]
  · rw [buildOps, ite_eq_right hI]
    have h1 : (I + F - 1) / F - 1 ≤ I := le_trans (Nat.sub_le _ 1) (ceilDiv_le_self hF)
    calc
      2 * I * R ^ 2 + ((I + F - 1) / F - 1) * R ^ 2
        ≤ 2 * I * R ^ 2 + I * R ^ 2 := Nat.add_le_add_left (Nat.mul_le_mul_right _ h1) _
      _ = 3 * I * R ^ 2 := by ring

/-- Scalar storage counter: `1` scalar when `I < F` (no partial Gram matrices stored), and
`(2 \lceil I/F \rceil - 1) R^2` scalars otherwise. -/
def storageScalars (I R F : ℕ) : ℕ :=
  if I < F then 1 else (2 * ((I + F - 1) / F) - 1) * R ^ 2

/-- Definitional expansion of `storageScalars`. -/
theorem storageScalars_def (I R F : ℕ) :
    storageScalars I R F =
      if I < F then 1 else (2 * ((I + F - 1) / F) - 1) * R ^ 2 := by rfl

/-- Storage counter for all cached `R × R` partial Gram matrices in a `SegTree`. -/
def SegTree.storageScalars {R : ℕ} (t : SegTree R) : ℕ := t.nodeCount * R ^ 2

/-- Actual scalar storage cached in `rs : RowSampler I R F`: `1` scalar when `rs.tree = none`
(`I < F`), or `t.storageScalars` when `rs.tree = some t`. -/
def RowSampler.storageScalars {I R F : ℕ} (rs : RowSampler I R F) : ℕ :=
  match rs.tree with
  | none => 1
  | some t => t.storageScalars

/-- When `rs.tree = none`, `rs.storageScalars = 1`. -/
theorem RowSampler.storageScalars_of_none {I R F : ℕ} {rs : RowSampler I R F}
    (h : rs.tree = none) : rs.storageScalars = 1 := by simp [RowSampler.storageScalars, h]

/-- When `F ≤ I` and `0 < F`, `storageScalars I R F` equals the segment-tree storage count. -/
theorem storageScalars_eq_tree {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (F : ℕ) (hF : 0 < F) (hFI : F ≤ I) :
    storageScalars I R F = (buildSegTree U F hF 0 I).storageScalars := by
  have hI : 0 < I := lt_of_lt_of_le hF hFI
  rw [storageScalars, ite_eq_right (not_lt.mpr hFI), SegTree.storageScalars,
    SegTree.nodeCount_eq, buildSegTree_leafCount U F hF hI, Nat.sub_zero]

/-- In both `I < F` and `F ≤ I` regimes, `(buildRowSampler U Y hY hF hI).storageScalars` matches
`storageScalars I R F`. -/
theorem buildRowSampler_storageScalars {I R F : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin R) (Fin R) ℝ) (hY : Y.PosSemidef) (hF : 0 < F) (hI : 0 < I) :
    (buildRowSampler U Y hY hF hI).storageScalars = storageScalars I R F := by
  by_cases hlt : I < F
  · rw [RowSampler.storageScalars_of_none (buildRowSampler_tree_of_lt U Y hY hF hI hlt),
      storageScalars, ite_eq_left hlt]
  · rw [RowSampler.storageScalars, buildRowSampler_tree_of_le U Y hY hF hI (not_lt.mp hlt),
      storageScalars_eq_tree U F hF (not_lt.mp hlt)]

/-- When `I < F`, `storageScalars I R F = 1`. -/
@[simp, grind =]
theorem storageScalars_lt {I R F : ℕ} (h : I < F) : storageScalars I R F = 1 :=
  ite_eq_left h

/-- Non-asymptotic storage bound: `storageScalars I R F ≤ 2 * ((I + F - 1) / F) * R ^ 2` for
`0 < I, 0 < R, 0 < F`. -/
theorem storageScalars_le {I R F : ℕ} (hI : 0 < I) (hR : 0 < R) (hF : 0 < F) :
    storageScalars I R F ≤ 2 * ((I + F - 1) / F) * R ^ 2 := by
  by_cases hlt : I < F
  · rw [storageScalars_lt hlt]
    have hc : 1 ≤ (I + F - 1) / F := Nat.div_pos (by omega) hF
    have hR2 : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R hR
    nlinarith
  · rw [storageScalars, ite_eq_right hlt]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ 1)

/-- Worst-case per-query scalar arithmetic operation count for general positive semidefinite `Y`. -/
def queryOps (I R F : ℕ) : ℕ :=
  let d := Nat.clog 2 ((I + F - 1) / F)
  let m := min I F
  if I = 0 then 0
  else d * (4 * R ^ 2 + 2) + (if d = 0 then m else 4 * R ^ 2) +
    (2 * R ^ 2 + m * (2 * R ^ 2 + 2 * R + 4))

/-- Definitional expansion of `queryOps`. -/
theorem queryOps_def (I R F : ℕ) :
    queryOps I R F =
      let d := Nat.clog 2 ((I + F - 1) / F)
      let m := min I F
      if I = 0 then 0
      else d * (4 * R ^ 2 + 2) + (if d = 0 then m else 4 * R ^ 2) +
        (2 * R ^ 2 + m * (2 * R ^ 2 + 2 * R + 4)) := by rfl

/-- Worst-case per-query scalar arithmetic operation count when `Y = u u^\top` is rank-1. -/
def rank1QueryOps (I R F : ℕ) : ℕ :=
  let d := Nat.clog 2 ((I + F - 1) / F)
  let m := min I F
  if I = 0 then 0
  else R + d * (4 * R ^ 2 + 2) + (if d = 0 then m else 4 * R ^ 2) + (2 * m * R + 4 * m)

/-- Definitional expansion of `rank1QueryOps`. -/
theorem rank1QueryOps_def (I R F : ℕ) :
    rank1QueryOps I R F =
      let d := Nat.clog 2 ((I + F - 1) / F)
      let m := min I F
      if I = 0 then 0
      else R + d * (4 * R ^ 2 + 2) + (if d = 0 then m else 4 * R ^ 2) +
        (2 * m * R + 4 * m) := by rfl

/-- Non-asymptotic query operation bound for general `Y`:
`queryOps I R F ≤ 11 * (R ^ 2 * Nat.clog 2 ((I + F - 1) / F) + F * R ^ 2)`. -/
theorem queryOps_le {I R F : ℕ} (hI : 0 < I) (hR : 0 < R) (hF : 0 < F) :
    queryOps I R F ≤ 11 * (R ^ 2 * Nat.clog 2 ((I + F - 1) / F) + F * R ^ 2) := by
  dsimp only [queryOps]
  rw [ite_eq_right hI.ne']
  set d := Nat.clog 2 ((I + F - 1) / F)
  set m := min I F
  have hmF : m ≤ F := min_le_right I F
  have h1R2 : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R hR
  have hRR2 : R ≤ R ^ 2 := by nlinarith
  have hd_term : d * (4 * R ^ 2 + 2) + (if d = 0 then m else 4 * R ^ 2) ≤
      10 * (R ^ 2 * d) + F * R ^ 2 := by
    by_cases hd0 : d = 0
    · simp only [hd0, zero_mul, ↓reduceIte, zero_add]
      have : m ≤ F * R ^ 2 := by nlinarith
      omega
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      simp only [hd0, ↓reduceIte]
      have h2 : d * 2 ≤ 2 * (R ^ 2 * d) := by nlinarith
      have h4 : 4 * R ^ 2 ≤ 4 * (R ^ 2 * d) := by nlinarith
      have hmul : d * (4 * R ^ 2 + 2) = 4 * (R ^ 2 * d) + d * 2 := by ring
      omega
  have hm_term : 2 * R ^ 2 + m * (2 * R ^ 2 + 2 * R + 4) ≤ 10 * (F * R ^ 2) := by
    have h2R2 : 2 * R ^ 2 ≤ 2 * (F * R ^ 2) := by nlinarith
    have hinner : 2 * R ^ 2 + 2 * R + 4 ≤ 8 * R ^ 2 := by omega
    have hm1 : m * (2 * R ^ 2 + 2 * R + 4) ≤ F * (8 * R ^ 2) := Nat.mul_le_mul hmF hinner
    have hmul : F * (8 * R ^ 2) = 8 * (F * R ^ 2) := by ring
    omega
  calc
    d * (4 * R ^ 2 + 2) + (if d = 0 then m else 4 * R ^ 2) +
        (2 * R ^ 2 + m * (2 * R ^ 2 + 2 * R + 4))
      ≤ (10 * (R ^ 2 * d) + F * R ^ 2) + 10 * (F * R ^ 2) := Nat.add_le_add hd_term hm_term
    _ = 10 * (R ^ 2 * d) + 11 * (F * R ^ 2) := by ring
    _ ≤ 11 * (R ^ 2 * d + F * R ^ 2) := by
      have : 10 * (R ^ 2 * d) ≤ 11 * (R ^ 2 * d) := Nat.mul_le_mul_right _ (by decide)
      linarith

/-- Non-asymptotic query operation bound for rank-1 `Y = u u^\top`:
`rank1QueryOps I R F ≤ 10 * (R ^ 2 * Nat.clog 2 ((I + F - 1) / F) + F * R)`. -/
theorem rank1QueryOps_le {I R F : ℕ} (hI : 0 < I) (hR : 0 < R) (hF : 0 < F) :
    rank1QueryOps I R F ≤ 10 * (R ^ 2 * Nat.clog 2 ((I + F - 1) / F) + F * R) := by
  dsimp only [rank1QueryOps]
  rw [ite_eq_right hI.ne']
  set d := Nat.clog 2 ((I + F - 1) / F)
  set m := min I F
  have hmF : m ≤ F := min_le_right I F
  have h1R2 : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R hR
  have hR_FR : R ≤ F * R := Nat.le_mul_of_pos_left R hF
  have hd_term : d * (4 * R ^ 2 + 2) + (if d = 0 then m else 4 * R ^ 2) ≤
      10 * (R ^ 2 * d) + F * R := by
    by_cases hd0 : d = 0
    · simp only [hd0, zero_mul, ↓reduceIte, zero_add]
      have : m ≤ F * R := by nlinarith
      omega
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      simp only [hd0, ↓reduceIte]
      have h2 : d * 2 ≤ 2 * (R ^ 2 * d) := by nlinarith
      have h4 : 4 * R ^ 2 ≤ 4 * (R ^ 2 * d) := by nlinarith
      have hmul : d * (4 * R ^ 2 + 2) = 4 * (R ^ 2 * d) + d * 2 := by ring
      omega
  have hm_term : 2 * m * R + 4 * m ≤ 6 * (F * R) := by
    have h1 : 2 * m * R ≤ 2 * (F * R) := by nlinarith
    have h2 : 4 * m ≤ 4 * (F * R) := by nlinarith
    omega
  rw [add_assoc R]
  calc
    R + (d * (4 * R ^ 2 + 2) + (if d = 0 then m else 4 * R ^ 2)) + (2 * m * R + 4 * m)
      ≤ F * R + (10 * (R ^ 2 * d) + F * R) + 6 * (F * R) :=
        add_le_add (add_le_add hR_FR hd_term) hm_term
    _ = 10 * (R ^ 2 * d) + 8 * (F * R) := by ring
    _ ≤ 10 * (R ^ 2 * d + F * R) := by
      have : 8 * (F * R) ≤ 10 * (F * R) := Nat.mul_le_mul_right _ (by decide)
      linarith

private theorem nat_clog_two_le_real_log {K : ℕ} (hK : 1 ≤ K) :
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
    have hmul : (Nat.clog 2 K : ℝ) * Real.log 2 ≤ 2 * Real.log (K : ℝ) := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    linarith

private lemma clog_lin_comb_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {K : ℕ} (hK : 1 ≤ K) :
    a * (Nat.clog 2 K : ℝ) + b ≤ (2 / Real.log 2 + 1) * (a * Real.log (K : ℝ) + b) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_nonneg : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
  have hclog := nat_clog_two_le_real_log hK
  have h1 : a * (Nat.clog 2 K : ℝ) ≤ (2 / Real.log 2 + 1) * (a * Real.log (K : ℝ)) := by
    have : (Nat.clog 2 K : ℝ) ≤ (2 / Real.log 2 + 1) * Real.log (K : ℝ) := by nlinarith
    nlinarith
  have h2 : b ≤ (2 / Real.log 2 + 1) * b := by nlinarith [div_pos zero_lt_two hlog2_pos]
  linarith

/-- Asymptotic construction time complexity: `buildOps I R F = O(I R^2)` over all `F > 0`. -/
theorem buildOps_isBigO :
    (fun x : ℕ × ℕ × ℕ ↦ (buildOps x.1 x.2.1 x.2.2 : ℝ))
      =O[𝓟 {x : ℕ × ℕ × ℕ | 0 < x.2.2}]
    (fun x : ℕ × ℕ × ℕ ↦ ((x.1 : ℝ) * (x.2.1 : ℝ) ^ 2)) := by
  rw [Asymptotics.isBigO_principal]
  refine ⟨3, fun x hx ↦ ?_⟩
  have hle : (buildOps x.1 x.2.1 x.2.2 : ℝ) ≤ 3 * (x.1 : ℝ) * (x.2.1 : ℝ) ^ 2 := by
    exact_mod_cast buildOps_le hx
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact hle

/-- Asymptotic storage complexity: `storageScalars I R F = O(R^2 \lceil I/F \rceil)` for
`I, R, F > 0`. -/
theorem storageScalars_isBigO :
    (fun x : ℕ × ℕ × ℕ ↦ (storageScalars x.1 x.2.1 x.2.2 : ℝ))
      =O[𝓟 {x : ℕ × ℕ × ℕ | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2}]
    (fun x : ℕ × ℕ × ℕ ↦ (((x.1 + x.2.2 - 1) / x.2.2 : ℕ) : ℝ) * (x.2.1 : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_principal]
  refine ⟨2, fun x ⟨hI, hR, hF⟩ ↦ ?_⟩
  have hle : (storageScalars x.1 x.2.1 x.2.2 : ℝ) ≤
      2 * (((x.1 + x.2.2 - 1) / x.2.2 : ℕ) : ℝ) * (x.2.1 : ℝ) ^ 2 := by
    exact_mod_cast storageScalars_le hI hR hF
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact hle

/-- Asymptotic storage complexity in the small-row regime `I < F`: `storageScalars I R F = O(1)`. -/
theorem storageScalars_lt_isBigO :
    (fun x : ℕ × ℕ × ℕ ↦ (storageScalars x.1 x.2.1 x.2.2 : ℝ))
      =O[𝓟 {x : ℕ × ℕ × ℕ | x.1 < x.2.2}]
    (fun _ : ℕ × ℕ × ℕ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_principal]
  refine ⟨1, fun x hx ↦ ?_⟩
  rw [storageScalars_lt hx]
  norm_num

/-- Asymptotic per-sample query time for general positive semidefinite `Y`:
`queryOps I R F = O(R^2 \log \lceil I/F \rceil + F R^2)`. -/
theorem queryOps_isBigO_log :
    (fun x : ℕ × ℕ × ℕ ↦ (queryOps x.1 x.2.1 x.2.2 : ℝ))
      =O[𝓟 {x : ℕ × ℕ × ℕ | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2}]
    (fun x : ℕ × ℕ × ℕ ↦
      (x.2.1 : ℝ) ^ 2 * Real.log (((x.1 + x.2.2 - 1) / x.2.2 : ℕ) : ℝ) +
      (x.2.2 : ℝ) * (x.2.1 : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_principal]
  refine ⟨11 * (2 / Real.log 2 + 1), fun x ⟨hI, hR, hF⟩ ↦ ?_⟩
  set K := (x.1 + x.2.2 - 1) / x.2.2
  have hK1 : 1 ≤ K := Nat.div_pos (by omega) hF
  have hlog_nonneg : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK1)
  have hq_nat : (queryOps x.1 x.2.1 x.2.2 : ℝ) ≤
      11 * ((x.2.1 : ℝ) ^ 2 * (Nat.clog 2 K : ℝ) + (x.2.2 : ℝ) * (x.2.1 : ℝ) ^ 2) := by
    exact_mod_cast queryOps_le hI hR hF
  have hcomb := clog_lin_comb_le (sq_nonneg (x.2.1 : ℝ))
    (mul_nonneg (Nat.cast_nonneg x.2.2) (sq_nonneg (x.2.1 : ℝ))) hK1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  nlinarith

/-- Asymptotic per-sample query time when `Y = u u^\top` is rank-1:
`rank1QueryOps I R F = O(R^2 \log \lceil I/F \rceil + F R)`. -/
theorem rank1QueryOps_isBigO_log :
    (fun x : ℕ × ℕ × ℕ ↦ (rank1QueryOps x.1 x.2.1 x.2.2 : ℝ))
      =O[𝓟 {x : ℕ × ℕ × ℕ | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2}]
    (fun x : ℕ × ℕ × ℕ ↦
      (x.2.1 : ℝ) ^ 2 * Real.log (((x.1 + x.2.2 - 1) / x.2.2 : ℕ) : ℝ) +
      (x.2.2 : ℝ) * (x.2.1 : ℝ)) := by
  rw [Asymptotics.isBigO_principal]
  refine ⟨10 * (2 / Real.log 2 + 1), fun x ⟨hI, hR, hF⟩ ↦ ?_⟩
  set K := (x.1 + x.2.2 - 1) / x.2.2
  have hK1 : 1 ≤ K := Nat.div_pos (by omega) hF
  have hlog_nonneg : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK1)
  have hq_nat : (rank1QueryOps x.1 x.2.1 x.2.2 : ℝ) ≤
      10 * ((x.2.1 : ℝ) ^ 2 * (Nat.clog 2 K : ℝ) + (x.2.2 : ℝ) * (x.2.1 : ℝ)) := by
    exact_mod_cast rank1QueryOps_le hI hR hF
  have hcomb := clog_lin_comb_le (sq_nonneg (x.2.1 : ℝ))
    (mul_nonneg (Nat.cast_nonneg x.2.2) (Nat.cast_nonneg x.2.1)) hK1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  nlinarith

/-! ### Instrumented Execution Cost Wrappers for `RowSampler` -/

/-- For any `t` returned by `(buildRowSampler U Y hY hF hI).tree`,
`t.depth ≤ Nat.clog 2 ⌈I / F⌉`. -/
theorem buildRowSampler_tree_depth_le {I R F : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin R) (Fin R) ℝ) (hY : Y.PosSemidef) (hF : 0 < F) (hI : 0 < I)
    {t : SegTree R} (ht : (buildRowSampler U Y hY hF hI).tree = some t) :
    t.depth ≤ Nat.clog 2 ((I + F - 1) / F) := by
  by_cases hlt : I < F
  · simp [buildRowSampler_tree_of_lt U Y hY hF hI hlt] at ht
  · rw [buildRowSampler_tree_of_le U Y hY hF hI (not_lt.mp hlt), Option.some.injEq] at ht
    subst ht
    exact buildSegTree_root_depth_le U F hF hI

/-- Instrumented `buildRowSampler` pairing the constructed `RowSampler` with its exact scalar
construction operation count (`0` when `I < F`, `(buildSegTree U F hF 0 I).buildOps` when
`F ≤ I`). -/
noncomputable def buildRowSamplerWithCost {I R F : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin R) (Fin R) ℝ) (hY : Y.PosSemidef) (hF : 0 < F) (hI : 0 < I) :
    RowSampler I R F × ℕ :=
  let rs := buildRowSampler U Y hY hF hI
  let ops := match rs.tree with
    | none => 0
    | some t => t.buildOps
  (rs, ops)

/-- First component of `buildRowSamplerWithCost` equals `buildRowSampler`. -/
@[simp]
theorem buildRowSamplerWithCost_fst {I R F : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin R) (Fin R) ℝ) (hY : Y.PosSemidef) (hF : 0 < F) (hI : 0 < I) :
    (buildRowSamplerWithCost U Y hY hF hI).1 = buildRowSampler U Y hY hF hI := by rfl

/-- Instrumented construction cost of `buildRowSamplerWithCost` is bounded by
`buildOps I R F ≤ 3 * I * R^2`. -/
theorem buildRowSamplerWithCost_snd_le {I R F : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin R) (Fin R) ℝ) (hY : Y.PosSemidef) (hF : 0 < F) (hI : 0 < I) :
    (buildRowSamplerWithCost U Y hY hF hI).2 ≤ buildOps I R F ∧
      (buildRowSamplerWithCost U Y hY hF hI).2 ≤ 3 * I * R ^ 2 := by
  dsimp only [buildRowSamplerWithCost]
  by_cases hlt : I < F
  · rw [buildRowSampler_tree_of_lt U Y hY hF hI hlt]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · rw [buildRowSampler_tree_of_le U Y hY hF hI (not_lt.mp hlt)]
    dsimp only
    rw [buildSegTree_buildOps U F hF hI.le, Nat.sub_zero]
    exact ⟨le_rfl, buildOps_le hF⟩

/-- Instrumented general-`Y` segment-tree search tracking both the sampled row index and the
exact scalar arithmetic operations executed along the traversed root-to-leaf path (assuming
`M = h hᵀ ⊙ Y` is precomputed once before traversal). -/
noncomputable def SegTree.searchFromWithCost {I R : ℕ} (t : SegTree R)
    (U : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin R) (Fin R) ℝ)
    (h : Fin R → ℝ) (C low d : ℝ) : ℕ × ℕ :=
  match t with
  | .leaf lo hi _ =>
    let w := leafWeights h C U Y lo hi
    let idx := lo + scanLeafAux (fun k ↦ if hk : k < hi - lo then w ⟨k, hk⟩ else 0)
      (hi - lo) 0 low d
    (idx, (hi - lo) * (2 * R ^ 2 + 2 * R + 3))
  | .node _ _ _ _ left right =>
    let cutoff := low + branchThreshold h C left.partialGram Y
    let res := if d < cutoff then left.searchFromWithCost U Y h C low d
      else right.searchFromWithCost U Y h C cutoff d
    (res.1, 2 * R ^ 2 + 2 + res.2)

/-- First component of `SegTree.searchFromWithCost` equals `SegTree.searchFrom`. -/
theorem SegTree.searchFromWithCost_fst {I R : ℕ} (t : SegTree R)
    (U : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin R) (Fin R) ℝ)
    (h : Fin R → ℝ) (C low d : ℝ) :
    (t.searchFromWithCost U Y h C low d).1 = t.searchFrom U Y h C low d := by
  induction t generalizing low with
  | leaf lo hi G => rfl
  | node lo mid hi G left right ihl ihr =>
    simp only [SegTree.searchFromWithCost, SegTree.searchFrom]
    split_ifs <;> simp [ihl, ihr]

/-- Executed operation count of `t.searchFromWithCost` is bounded by
`t.depth * (2 * R^2 + 2) + F * (2 * R^2 + 2 * R + 3)` for any valid `t : SegTree R`. -/
theorem SegTree.searchFromWithCost_snd_le {I R F : ℕ} {U : Matrix (Fin I) (Fin R) ℝ}
    {t : SegTree R} (ht : t.IsValid U F) (Y : Matrix (Fin R) (Fin R) ℝ)
    (h : Fin R → ℝ) (C low d : ℝ) :
    (t.searchFromWithCost U Y h C low d).2 ≤
      t.depth * (2 * R ^ 2 + 2) + F * (2 * R ^ 2 + 2 * R + 3) := by
  induction ht generalizing low with
  | @leaf lo hi G _ hle _ _ =>
    simp only [SegTree.searchFromWithCost, SegTree.leaf_depth, zero_mul, zero_add]
    exact Nat.mul_le_mul_right _ hle
  | @node lo mid hi G left right _ _ _ _ _ _ _ _ _ _ ihl ihr =>
    simp only [SegTree.searchFromWithCost, SegTree.node_depth]
    have hbranch :
        (if d < low + branchThreshold h C left.partialGram Y
         then left.searchFromWithCost U Y h C low d
         else right.searchFromWithCost U Y h C (low + branchThreshold h C left.partialGram Y) d).2 ≤
          max left.depth right.depth * (2 * R ^ 2 + 2) + F * (2 * R ^ 2 + 2 * R + 3) := by
      split_ifs
      · exact le_trans (ihl low) (Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_max_left _ _)) _)
      · exact le_trans (ihr _) (Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_max_right _ _)) _)
    nlinarith

/-- Instrumented `RowSampler.querySample` returning `(rs.querySample h d, ops)` where `ops` counts
the actual root-to-leaf path, normalization `C`, and leaf scan operations executed. -/
noncomputable def RowSampler.querySampleWithCost {I R F : ℕ} (rs : RowSampler I R F)
    (h : Fin R → ℝ) (d : ℝ) : Fin I × ℕ :=
  let pair : ℕ × ℕ := match rs.tree with
    | none => ((rs.querySample h d).1, 2 * R ^ 2 + I + I * (2 * R ^ 2 + 2 * R + 3))
    | some t =>
      let C := genInner (Matrix.vecMulVec h h) t.partialGram rs.Y
      let res := t.searchFromWithCost rs.U rs.Y h C 0 d
      (res.1, 4 * R ^ 2 + res.2)
  (⟨pair.1, by
    cases htree : rs.tree with
    | none => simp [pair, htree]
    | some t =>
      simp only [pair, htree, SegTree.searchFromWithCost_fst]
      exact lt_of_lt_of_eq
        (SegTree.searchFrom_lt_hi rs.U (rs.tree_valid t htree).2.2 rs.Y h _ 0 d)
        (rs.tree_valid t htree).2.1⟩, pair.2)

/-- First component of `rs.querySampleWithCost h d` equals `rs.querySample h d`. -/
@[simp]
theorem RowSampler.querySampleWithCost_fst {I R F : ℕ} (rs : RowSampler I R F)
    (h : Fin R → ℝ) (d : ℝ) :
    (rs.querySampleWithCost h d).1 = rs.querySample h d := by
  cases htree : rs.tree with
  | none => ext; simp [RowSampler.querySampleWithCost, htree]
  | some t =>
    ext
    simp [RowSampler.querySampleWithCost, htree, RowSampler.querySample_of_some rs htree,
      SegTree.searchFromWithCost_fst]

/-- Actual executed query cost of `RowSampler.querySampleWithCost` is bounded by
`11 * (R^2 * Nat.clog 2 ⌈I / F⌉ + F * R^2)` when `t.depth ≤ Nat.clog 2 ⌈I / F⌉`. -/
theorem RowSampler.querySampleWithCost_snd_le {I R F : ℕ} (rs : RowSampler I R F)
    (h : Fin R → ℝ) (d : ℝ) (hR : 0 < R)
    (hdepth : ∀ t, rs.tree = some t → t.depth ≤ Nat.clog 2 ((I + F - 1) / F)) :
    (rs.querySampleWithCost h d).2 ≤ 11 * (R ^ 2 * Nat.clog 2 ((I + F - 1) / F) + F * R ^ 2) := by
  have h1R2 : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R hR
  have hRR2 : R ≤ R ^ 2 := by nlinarith
  have hleaf_poly : 2 * R ^ 2 + 2 * R + 3 ≤ 7 * R ^ 2 := by omega
  cases htree : rs.tree with
  | none =>
    have hIF : I < F := (rs.tree_none_iff).mp htree
    have h3 : I * (2 * R ^ 2 + 2 * R + 3) ≤ 7 * (F * R ^ 2) :=
      le_trans (Nat.mul_le_mul hIF.le hleaf_poly) (by nlinarith)
    simp only [RowSampler.querySampleWithCost, htree]; nlinarith [rs.hF]
  | some t =>
    simp only [RowSampler.querySampleWithCost, htree]
    have hres := SegTree.searchFromWithCost_snd_le (rs.tree_valid t htree).2.2 rs.Y h
      (genInner (Matrix.vecMulVec h h) t.partialGram rs.Y) 0 d
    have hF1 : 1 ≤ F := rs.hF
    have hnode : 4 * R ^ 2 + t.depth * (2 * R ^ 2 + 2) ≤
        4 * R ^ 2 * Nat.clog 2 ((I + F - 1) / F) + 4 * F * R ^ 2 := by
      by_cases hd0 : t.depth = 0
      · simp only [hd0, zero_mul, add_zero]; nlinarith
      · have hd1 : 1 ≤ t.depth := Nat.pos_of_ne_zero hd0
        have he := Nat.mul_le_mul_left (R ^ 2) (hdepth t htree); nlinarith
    have hleaf : F * (2 * R ^ 2 + 2 * R + 3) ≤ 7 * (F * R ^ 2) := by nlinarith
    nlinarith

/-- Instrumented rank-1 (`Y = u uᵀ`) segment-tree search using `rank1LeafWeight` at leaves. -/
noncomputable def SegTree.rank1SearchFromWithCost {I R : ℕ} (t : SegTree R)
    (U : Matrix (Fin I) (Fin R) ℝ) (u h : Fin R → ℝ) (C low d : ℝ) : ℕ × ℕ :=
  match t with
  | .leaf lo hi _ =>
    let w := rank1LeafWeight h u C U lo hi
    let idx := lo + scanLeafAux (fun k ↦ if hk : k < hi - lo then w ⟨k, hk⟩ else 0)
      (hi - lo) 0 low d
    (idx, (hi - lo) * (2 * R + 4))
  | .node _ _ _ _ left right =>
    let cutoff := low + branchThreshold h C left.partialGram (Matrix.vecMulVec u u)
    let res := if d < cutoff then left.rank1SearchFromWithCost U u h C low d
      else right.rank1SearchFromWithCost U u h C cutoff d
    (res.1, 2 * R ^ 2 + 2 + res.2)

/-- First component of `SegTree.rank1SearchFromWithCost` equals `SegTree.searchFrom` for
`Y = Matrix.vecMulVec u u`. -/
theorem SegTree.rank1SearchFromWithCost_fst {I R : ℕ} (t : SegTree R)
    (U : Matrix (Fin I) (Fin R) ℝ) (u h : Fin R → ℝ) (C low d : ℝ) :
    (t.rank1SearchFromWithCost U u h C low d).1 =
      t.searchFrom U (Matrix.vecMulVec u u) h C low d := by
  induction t generalizing low with
  | leaf lo hi G =>
    simp only [SegTree.rank1SearchFromWithCost, SegTree.searchFrom, leafWeights_rank1_eq]
  | node lo mid hi G left right ihl ihr =>
    simp only [SegTree.rank1SearchFromWithCost, SegTree.searchFrom]
    split_ifs <;> simp [ihl, ihr]

/-- Executed operation count of `t.rank1SearchFromWithCost` is bounded by
`t.depth * (2 * R^2 + 2) + F * (2 * R + 4)` for any valid `t : SegTree R`. -/
theorem SegTree.rank1SearchFromWithCost_snd_le {I R F : ℕ} {U : Matrix (Fin I) (Fin R) ℝ}
    {t : SegTree R} (ht : t.IsValid U F) (u h : Fin R → ℝ) (C low d : ℝ) :
    (t.rank1SearchFromWithCost U u h C low d).2 ≤
      t.depth * (2 * R ^ 2 + 2) + F * (2 * R + 4) := by
  induction ht generalizing low with
  | @leaf lo hi G _ hle _ _ =>
    simp only [SegTree.rank1SearchFromWithCost, SegTree.leaf_depth, zero_mul, zero_add]
    exact Nat.mul_le_mul_right _ hle
  | @node lo mid hi G left right _ _ _ _ _ _ _ _ _ _ ihl ihr =>
    simp only [SegTree.rank1SearchFromWithCost, SegTree.node_depth]
    have hbranch :
        (if d < low + branchThreshold h C left.partialGram (Matrix.vecMulVec u u)
         then left.rank1SearchFromWithCost U u h C low d
         else right.rank1SearchFromWithCost U u h C
           (low + branchThreshold h C left.partialGram (Matrix.vecMulVec u u)) d).2 ≤
          max left.depth right.depth * (2 * R ^ 2 + 2) + F * (2 * R + 4) := by
      split_ifs
      · exact le_trans (ihl low) (Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_max_left _ _)) _)
      · exact le_trans (ihr _) (Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_max_right _ _)) _)
    nlinarith

/-- Instrumented rank-1 (`rs.Y = u uᵀ`) query execution returning `(rs.querySample h d, ops)`. -/
noncomputable def RowSampler.rank1QuerySampleWithCost {I R F : ℕ} (rs : RowSampler I R F)
    (u h : Fin R → ℝ) (_hY : rs.Y = Matrix.vecMulVec u u) (d : ℝ) : Fin I × ℕ :=
  let pair : ℕ × ℕ := match rs.tree with
    | none => ((rs.querySample h d).1, R + I + I * (2 * R + 4))
    | some t =>
      let C := genInner (Matrix.vecMulVec h h) t.partialGram (Matrix.vecMulVec u u)
      let res := t.rank1SearchFromWithCost rs.U u h C 0 d
      let cCost := match t with | .leaf lo hi _ => hi - lo | .node _ _ _ _ _ _ => 4 * R ^ 2
      (res.1, R + cCost + res.2)
  (⟨pair.1, by
    cases htree : rs.tree with
    | none => simp [pair, htree]
    | some t =>
      simp only [pair, htree, SegTree.rank1SearchFromWithCost_fst]
      exact lt_of_lt_of_eq
        (SegTree.searchFrom_lt_hi rs.U (rs.tree_valid t htree).2.2 _ h _ 0 d)
        (rs.tree_valid t htree).2.1⟩, pair.2)

/-- First component of `rs.rank1QuerySampleWithCost u h hY d` equals `rs.querySample h d`. -/
@[simp]
theorem RowSampler.rank1QuerySampleWithCost_fst {I R F : ℕ} (rs : RowSampler I R F)
    (u h : Fin R → ℝ) (hY : rs.Y = Matrix.vecMulVec u u) (d : ℝ) :
    (rs.rank1QuerySampleWithCost u h hY d).1 = rs.querySample h d := by
  cases htree : rs.tree with
  | none => ext; simp [RowSampler.rank1QuerySampleWithCost, htree]
  | some t =>
    ext
    simp [RowSampler.rank1QuerySampleWithCost, htree, RowSampler.querySample_of_some rs htree,
      SegTree.rank1SearchFromWithCost_fst, hY]

/-- Actual executed rank-1 query cost of `RowSampler.rank1QuerySampleWithCost` is bounded by
`10 * (R^2 * Nat.clog 2 ⌈I / F⌉ + F * R)` when `t.depth ≤ Nat.clog 2 ⌈I / F⌉`. -/
theorem RowSampler.rank1QuerySampleWithCost_snd_le {I R F : ℕ} (rs : RowSampler I R F)
    (u h : Fin R → ℝ) (hY : rs.Y = Matrix.vecMulVec u u) (d : ℝ) (hR : 0 < R)
    (hdepth : ∀ t, rs.tree = some t → t.depth ≤ Nat.clog 2 ((I + F - 1) / F)) :
    (rs.rank1QuerySampleWithCost u h hY d).2 ≤
      10 * (R ^ 2 * Nat.clog 2 ((I + F - 1) / F) + F * R) := by
  have h1R2 : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R hR
  have hF1 : 1 ≤ F := rs.hF
  have hR_FR : R ≤ F * R := Nat.le_mul_of_pos_left R hF1
  have h2R4 : 2 * R + 4 ≤ 6 * R := by omega
  cases htree : rs.tree with
  | none =>
    have hIF : I < F := (rs.tree_none_iff).mp htree
    have h2 : I * (2 * R + 4) ≤ 6 * (F * R) :=
      le_trans (Nat.mul_le_mul hIF.le h2R4) (by nlinarith)
    simp only [RowSampler.rank1QuerySampleWithCost, htree]; nlinarith
  | some t =>
    have hval := (rs.tree_valid t htree).2.2
    have htd := hdepth t htree
    have hres := SegTree.rank1SearchFromWithCost_snd_le hval u h
      (genInner (Matrix.vecMulVec h h) t.partialGram (Matrix.vecMulVec u u)) 0 d
    cases ht_eq : t with
    | leaf lo hi G =>
      subst ht_eq
      simp only [RowSampler.rank1QuerySampleWithCost, htree, SegTree.rank1SearchFromWithCost,
        SegTree.leaf_depth, zero_mul, zero_add] at hres ⊢
      cases hval with
      | leaf _ hle _ _ =>
        have h2 : hi - lo ≤ F * R := by nlinarith
        have h3 : (hi - lo) * (2 * R + 4) ≤ 6 * (F * R) := by
          have := Nat.mul_le_mul hle h2R4; nlinarith
        nlinarith
    | node lo mid hi G l r =>
      subst ht_eq
      simp only [RowSampler.rank1QuerySampleWithCost, htree]
      have hd1 : 1 ≤ (SegTree.node lo mid hi G l r).depth := by simp [SegTree.node_depth]
      have he := Nat.mul_le_mul_left (R ^ 2) htd
      have hnode : 4 * R ^ 2 + (SegTree.node lo mid hi G l r).depth * (2 * R ^ 2 + 2) ≤
          10 * (R ^ 2 * Nat.clog 2 ((I + F - 1) / F)) := by nlinarith
      have hleaf : F * (2 * R + 4) ≤ 6 * (F * R) := by nlinarith
      nlinarith

/-! ### Concrete Non-Degenerate Witnesses (`F ≤ I` and `I < F`) -/

/-- Non-degenerate `5 × 2` factor matrix for the concrete multi-leaf witness. -/
def witnessU : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 2 | 2, 0 => 1
    | 2, 1 => 1 | 3, 0 => 2 | 3, 1 => -1 | _, 0 => -1 | _, _ => 3

/-- Non-diagonal `2 × 2` positive definite weighting matrix for the concrete witness. -/
def witnessY : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1

/-- Query vector `h = (1, 2)` for the concrete witness. -/
def witnessH : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2

/-- Proof that `witnessY` is positive semidefinite. -/
theorem witnessY_posSemidef : witnessY.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [witnessY]
  · simp [witnessY, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]

/-- Concrete `RowSampler 5 2 2` instance constructed via `buildRowSampler`. -/
def witnessSampler : RowSampler 5 2 2 :=
  buildRowSampler witnessU witnessY witnessY_posSemidef (by decide) (by decide)

/-- The concrete `5 × 2` witness sampler with `F = 2` stores a segment tree with `3` leaves, `2`
internal nodes, depth `2`, and `20` cached scalars. -/
theorem witnessSampler_tree_metrics :
    ∃ t : SegTree 2,
      witnessSampler.tree = some t ∧ t.leafCount = 3 ∧ t.internalCount = 2 ∧
      t.depth = 2 ∧ witnessSampler.storageScalars = 20 := by
  have hF2 : 0 < 2 := witnessSampler.hF
  let t := buildSegTree witnessU 2 hF2 0 5
  have htree : witnessSampler.tree = some t :=
    buildRowSampler_tree_of_le witnessU witnessY witnessY_posSemidef hF2 (by decide) (by decide)
  have hlc : t.leafCount = 3 := by
    simpa [t] using buildSegTree_leafCount (I := 5) witnessU 2 hF2 (by decide)
  have hic : t.internalCount = 2 := by
    simpa [t] using buildSegTree_root_internalCount (I := 5) witnessU 2 hF2 (by decide)
  have hdepth : t.depth = 2 := by
    have hle : t.depth ≤ Nat.clog 2 ((5 + 2 - 1) / 2) :=
      buildSegTree_root_depth_le (I := 5) witnessU 2 hF2 (by decide)
    have hclog : Nat.clog 2 ((5 + 2 - 1) / 2) = 2 := by decide
    have hge : 2 ≤ t.depth := by
      dsimp only [t]
      rw [buildSegTree_of_gt witnessU 2 hF2 (lo := 0) (hi := 5) (by decide), SegTree.node_depth]
      have hmid : 0 + ((5 - 0 + 2 - 1) / 2 / 2) * 2 = 2 := by decide
      rw [hmid, buildSegTree_of_gt witnessU 2 hF2 (lo := 2) (hi := 5) (by decide)]
      rw [SegTree.node_depth]; omega
    omega
  exact ⟨t, htree, hlc, hic, hdepth, by rw [witnessSampler, buildRowSampler_storageScalars]; decide⟩

/-- Exact normalizing constant `rowNormConst witnessH witnessU witnessY = 118` for the concrete
witness. -/
theorem witnessNormConst_eq : rowNormConst witnessH witnessU witnessY = 118 := by
  rw [rowNormConst_eq_sum_rowQuadWeight, Fin.sum_univ_five]
  simp only [rowQuadWeight_def, genInner_apply, Matrix.vecMulVec_apply, witnessU, witnessY,
    witnessH, Matrix.of_apply, Fin.sum_univ_two]
  norm_num

/-- Concrete query evaluations on `witnessSampler` hit all five rows `0, 1, 2, 3, 4` across the
three leaves. -/
theorem witnessQuerySample_values :
    witnessSampler.querySample witnessH 0 = 0 ∧
    witnessSampler.querySample witnessH (1 / 4) = 1 ∧
    witnessSampler.querySample witnessH (1 / 3) = 2 ∧
    witnessSampler.querySample witnessH (3 / 7) = 3 ∧
    witnessSampler.querySample witnessH (3 / 4) = 4 := by
  have hU : witnessSampler.U = witnessU := rfl
  have hY : witnessSampler.Y = witnessY := rfl
  have hC : 0 < rowNormConst witnessH witnessSampler.U witnessSampler.Y := by
    rw [hU, hY, witnessNormConst_eq]; norm_num
  have hq : ∀ s : Fin 5, rowDist witnessH witnessSampler.U witnessSampler.Y s =
      match s.1 with
      | 0 => 2 / 118 | 1 => 32 / 118 | 2 => 14 / 118 | 3 => 8 / 118 | _ => 62 / 118 := by
    intro s
    rw [hU, hY, rowDist_def, witnessNormConst_eq, rowQuadWeight_def, genInner_apply]
    fin_cases s <;>
      simp [Matrix.vecMulVec_apply, witnessU, witnessY, witnessH, Fin.sum_univ_two] <;> norm_num
  have hp : ∀ k : ℕ, prefixSum (rowDist witnessH witnessSampler.U witnessSampler.Y) k =
      ∑ s : Fin 5, if s.1 < k then rowDist witnessH witnessSampler.U witnessSampler.Y s else 0 :=
    fun _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [witnessSampler.querySample_eq_iff hC (by norm_num)]
    simp only [hp, Fin.sum_univ_five, hq]; norm_num

/-- Concrete `2 × 2` factor matrix for the small-row `I < F` (`I = 2 < F = 4`) witness. -/
def witnessSmallU : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with | 0, 0 => 1 | 0, 1 => 2 | _, 0 => 3 | _, _ => -1

/-- Concrete small-row `RowSampler 2 2 4` (`I = 2 < F = 4`) storing zero partial Gram matrices. -/
def witnessSmallSampler : RowSampler 2 2 4 :=
  buildRowSampler witnessSmallU witnessY witnessY_posSemidef (by decide) (by decide)

/-- Small-row `I = 2 < F = 4` witness verification: `tree = none`, `storageScalars = 1`, exact
pushforward to `rowDistPMF`, and concrete direct leaf-scan queries. -/
theorem witnessSmallSampler_spec :
    witnessSmallSampler.tree = none ∧ witnessSmallSampler.storageScalars = 1 ∧
    ∃ hC : 0 < rowNormConst witnessH witnessSmallSampler.U witnessSmallSampler.Y,
      (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)).map
        (fun d ↦ witnessSmallSampler.querySample witnessH d) =
        (rowDistPMF witnessSmallSampler.hY hC).toMeasure ∧
      witnessSmallSampler.querySample witnessH 0 = 0 ∧
      witnessSmallSampler.querySample witnessH (3 / 4) = 1 := by
  have htree : witnessSmallSampler.tree = none :=
    buildRowSampler_tree_of_lt witnessSmallU witnessY witnessY_posSemidef (by decide) (by decide)
      (by decide)
  have hstor : witnessSmallSampler.storageScalars = 1 := by
    rw [witnessSmallSampler, buildRowSampler_storageScalars, storageScalars_lt (by decide)]
  have hU : witnessSmallSampler.U = witnessSmallU := rfl
  have hY : witnessSmallSampler.Y = witnessY := rfl
  have hCval : rowNormConst witnessH witnessSmallU witnessY = 56 := by
    rw [rowNormConst_eq_sum_rowQuadWeight, Fin.sum_univ_two]
    simp only [rowQuadWeight_def, genInner_apply, Matrix.vecMulVec_apply, witnessSmallU, witnessY,
      witnessH, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
  have hC : 0 < rowNormConst witnessH witnessSmallSampler.U witnessSmallSampler.Y := by
    rw [hU, hY, hCval]; norm_num
  have hq : ∀ s : Fin 2, rowDist witnessH witnessSmallSampler.U witnessSmallSampler.Y s =
      if s.1 = 0 then 42 / 56 else 14 / 56 := by
    intro s
    rw [hU, hY, rowDist_def, hCval, rowQuadWeight_def, genInner_apply]
    fin_cases s <;>
      simp [Matrix.vecMulVec_apply, witnessSmallU, witnessY, witnessH, Fin.sum_univ_two] <;>
      norm_num
  have hp : ∀ k : ℕ, prefixSum (rowDist witnessH witnessSmallSampler.U witnessSmallSampler.Y) k =
      ∑ s : Fin 2, if s.1 < k then
        rowDist witnessH witnessSmallSampler.U witnessSmallSampler.Y s else 0 := fun _ ↦ rfl
  refine ⟨htree, hstor, hC, witnessSmallSampler.map_volume_Ico_querySample witnessH hC, ?_, ?_⟩ <;>
  · rw [witnessSmallSampler.querySample_eq_iff hC (by norm_num)]
    simp only [hp, Fin.sum_univ_two, hq]; norm_num

end Papers.arxiv_2301_12584
