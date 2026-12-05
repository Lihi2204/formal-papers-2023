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

public import Papers.arxiv_2301_12584.Preliminaries

/-!
# Target Row Distribution and Segment Tree Data Structure (`SegTree`)

This module formalizes the quadratic row-sampling distribution `q_{h, U, Y}`, partial Gram
matrices `G^v = segmentGram U lo hi`, and balanced binary segment-tree construction `buildSegTree`
from Section 3.1 and Appendix A.5 (Algorithm 3, `BuildSampler`) of Bharadwaj, Malik, Murray,
Grigori, Buluc, and Demmel (`arXiv:2301.12584`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_12584.rowQuadWeight`, `rowNormConst`, `rowDist`, `rowDistPMF`: quadratic
  row weights `\langle h h^\top, U[s, :]^\top U[s, :], Y \rangle`, normalizing constant `C`,
  normalized distribution, and `PMF (Fin I)` realization for positive semidefinite `Y`.
- `Papers.arxiv_2301_12584.segmentGram`, `genInner_segmentGram`, `SegTree`, `SegTree.IsValid`,
  `buildSegTree`: contiguous partial Gram matrices and balanced segment tree with exact leaf count,
  internal node count, depth `≤ Nat.clog 2 ⌈I / F⌉`, and root Gram identities.

## Source correspondence

- `neurips_2023.tex`, Section 3.1 (`\eqref{eq:partial_gram}`)
  and Appendix A.5 (`\label{appendix:efficient_lemma_proof}`, Algorithm 3 `BuildSampler`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_12584

open scoped Matrix

/-! ### Target Row Distribution -/

/-- Unnormalized quadratic row weight `\langle h h^\top, U[s, :]^\top U[s, :], Y \rangle` for
row `s` of `U`. -/
def rowQuadWeight {I R : ℕ} (h : Fin R → ℝ) (U : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin R) (Fin R) ℝ) (s : Fin I) : ℝ :=
  genInner (Matrix.vecMulVec h h) (Matrix.vecMulVec (U s) (U s)) Y

theorem rowQuadWeight_def {I R : ℕ} (h : Fin R → ℝ) (U : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin R) (Fin R) ℝ) (s : Fin I) :
    rowQuadWeight h U Y s =
      genInner (Matrix.vecMulVec h h) (Matrix.vecMulVec (U s) (U s)) Y := by rfl

/-- Expresses `rowQuadWeight h U Y s` as the quadratic form `(h * U s) ⬝ᵥ (Y *ᵥ (h * U s))`. -/
theorem rowQuadWeight_eq_dotProduct_mulVec {I R : ℕ} (h : Fin R → ℝ)
    (U : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin R) (Fin R) ℝ) (s : Fin I) :
    rowQuadWeight h U Y s =
      (fun r ↦ h r * U s r) ⬝ᵥ (Y *ᵥ fun r ↦ h r * U s r) := by
  simp only [rowQuadWeight, genInner_def, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Nonnegativity of `rowQuadWeight h U Y s` when `Y` is positive semidefinite. -/
theorem rowQuadWeight_nonneg {I R : ℕ} {h : Fin R → ℝ}
    {U : Matrix (Fin I) (Fin R) ℝ} {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) (s : Fin I) : 0 ≤ rowQuadWeight h U Y s := by
  rw [rowQuadWeight_eq_dotProduct_mulVec]
  simpa using hY.dotProduct_mulVec_nonneg (fun r ↦ h r * U s r)

/-- Normalizing constant `C = \langle h h^\top, U^\top U, Y \rangle` for the row distribution. -/
def rowNormConst {I R : ℕ} (h : Fin R → ℝ) (U : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin R) (Fin R) ℝ) : ℝ :=
  genInner (Matrix.vecMulVec h h) (Uᵀ * U) Y

theorem rowNormConst_def {I R : ℕ} (h : Fin R → ℝ) (U : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin R) (Fin R) ℝ) :
    rowNormConst h U Y = genInner (Matrix.vecMulVec h h) (Uᵀ * U) Y := by rfl

/-- Decomposition of the Gram matrix `Uᵀ * U` as a sum of row outer products. -/
theorem transpose_mul_self_eq_sum_vecMulVec {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    Uᵀ * U = ∑ s : Fin I, Matrix.vecMulVec (U s) (U s) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

private lemma sum_comm_three {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  calc
    (∑ a, ∑ b, ∑ c, f a b c)
      = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- `rowNormConst h U Y` equals the sum of `rowQuadWeight h U Y s` over all rows `s`. -/
theorem rowNormConst_eq_sum_rowQuadWeight {I R : ℕ} (h : Fin R → ℝ)
    (U : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin R) (Fin R) ℝ) :
    rowNormConst h U Y = ∑ s : Fin I, rowQuadWeight h U Y s := by
  simp only [rowNormConst, rowQuadWeight, genInner_def, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.vecMulVec_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm_three]

/-- Nonnegativity of `rowNormConst h U Y` when `Y` is positive semidefinite. -/
theorem rowNormConst_nonneg {I R : ℕ} {h : Fin R → ℝ}
    {U : Matrix (Fin I) (Fin R) ℝ} {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) : 0 ≤ rowNormConst h U Y := by
  rw [rowNormConst_eq_sum_rowQuadWeight]
  exact Finset.sum_nonneg fun s _ ↦ rowQuadWeight_nonneg hY s

/-- Normalized sampling weight `C^{-1} \langle h h^\top, U[s, :]^\top U[s, :], Y \rangle`. -/
noncomputable def rowDist {I R : ℕ} (h : Fin R → ℝ) (U : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin R) (Fin R) ℝ) (s : Fin I) : ℝ :=
  (rowNormConst h U Y)⁻¹ * rowQuadWeight h U Y s

theorem rowDist_def {I R : ℕ} (h : Fin R → ℝ) (U : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin R) (Fin R) ℝ) (s : Fin I) :
    rowDist h U Y s = (rowNormConst h U Y)⁻¹ * rowQuadWeight h U Y s := by rfl

/-- Nonnegativity of `rowDist h U Y s` when `Y` is positive semidefinite. -/
theorem rowDist_nonneg {I R : ℕ} {h : Fin R → ℝ}
    {U : Matrix (Fin I) (Fin R) ℝ} {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) (s : Fin I) : 0 ≤ rowDist h U Y s :=
  mul_nonneg (inv_nonneg.mpr (rowNormConst_nonneg hY)) (rowQuadWeight_nonneg hY s)

/-- Total mass of `rowDist h U Y` equals `1` whenever `rowNormConst h U Y ≠ 0`. -/
theorem sum_rowDist_eq_one {I R : ℕ} {h : Fin R → ℝ}
    {U : Matrix (Fin I) (Fin R) ℝ} {Y : Matrix (Fin R) (Fin R) ℝ}
    (hC : rowNormConst h U Y ≠ 0) : ∑ s : Fin I, rowDist h U Y s = 1 := by
  simp_rw [rowDist_def, ← Finset.mul_sum, ← rowNormConst_eq_sum_rowQuadWeight]
  exact inv_mul_cancel₀ hC

/-- Discrete probability mass function `PMF (Fin I)` induced by `rowDist h U Y`. -/
noncomputable def rowDistPMF {I R : ℕ} {h : Fin R → ℝ}
    {U : Matrix (Fin I) (Fin R) ℝ} {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) (hC : 0 < rowNormConst h U Y) : PMF (Fin I) :=
  PMF.ofFintype (fun s ↦ ENNReal.ofReal (rowDist h U Y s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ rowDist_nonneg hY s),
      sum_rowDist_eq_one hC.ne', ENNReal.ofReal_one])

@[simp, grind =]
theorem rowDistPMF_apply {I R : ℕ} {h : Fin R → ℝ}
    {U : Matrix (Fin I) (Fin R) ℝ} {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) (hC : 0 < rowNormConst h U Y) (s : Fin I) :
    (rowDistPMF hY hC) s = ENNReal.ofReal (rowDist h U Y s) := by rfl

/-- Singleton measure of `rowDistPMF` in `MeasureTheory.Measure (Fin I)`. -/
theorem rowDistPMF_toMeasure_singleton {I R : ℕ} {h : Fin R → ℝ}
    {U : Matrix (Fin I) (Fin R) ℝ} {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) (hC : 0 < rowNormConst h U Y) (s : Fin I) :
    (rowDistPMF hY hC).toMeasure {s} = ENNReal.ofReal (rowDist h U Y s) := by
  rw [PMF.toMeasure_apply_singleton _ s (measurableSet_singleton s), rowDistPMF_apply]

/-! ### Partial Gram Matrices and Segment Tree Construction -/

/-- Partial Gram matrix `∑_{s ∈ [lo, hi)} U[s, :]ᵀ U[s, :]` over contiguous indices `[lo, hi)`. -/
def segmentGram {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (lo hi : ℕ) :
    Matrix (Fin R) (Fin R) ℝ :=
  ∑ s : Fin I, if lo ≤ s.1 ∧ s.1 < hi then Matrix.vecMulVec (U s) (U s) else 0

theorem segmentGram_def {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (lo hi : ℕ) :
    segmentGram U lo hi =
      ∑ s : Fin I, if lo ≤ s.1 ∧ s.1 < hi then Matrix.vecMulVec (U s) (U s) else 0 := by rfl

/-- On `[0, I)`, `segmentGram U 0 I` equals the Gram matrix `Uᵀ * U`. -/
theorem segmentGram_zero_self {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    segmentGram U 0 I = Uᵀ * U := by
  rw [segmentGram_def, transpose_mul_self_eq_sum_vecMulVec]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [s.2]

/-- Additivity of `segmentGram` when splitting `[lo, hi)` at `mid`. -/
theorem segmentGram_split {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    segmentGram U lo hi = segmentGram U lo mid + segmentGram U mid hi := by
  simp only [segmentGram_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> simp_all <;> omega

/-- Generalized inner product against `segmentGram U lo hi` sums `rowQuadWeight` over `[lo, hi)`. -/
theorem genInner_segmentGram {I R : ℕ} (h : Fin R → ℝ)
    (U : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin R) (Fin R) ℝ) (lo hi : ℕ) :
    genInner (Matrix.vecMulVec h h) (segmentGram U lo hi) Y =
      ∑ s : Fin I, if lo ≤ s.1 ∧ s.1 < hi then rowQuadWeight h U Y s else 0 := by
  simp only [segmentGram_def, rowQuadWeight_def, genInner_def, Matrix.sum_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm_three]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> simp

/-- Binary segment tree storing cached `R × R` partial Gram matrices over `[lo, hi)`. -/
inductive SegTree (R : ℕ) : Type where
  /-- Leaf covering contiguous segment `[lo, hi)` of length at most `F`. -/
  | leaf (lo hi : ℕ) (partialGram : Matrix (Fin R) (Fin R) ℝ) : SegTree R
  /-- Internal node splitting `[lo, hi)` into `[lo, mid)` and `[mid, hi)`. -/
  | node (lo mid hi : ℕ) (partialGram : Matrix (Fin R) (Fin R) ℝ)
      (left right : SegTree R) : SegTree R

namespace SegTree

/-- Start index `lo` of the contiguous segment `[lo, hi)` represented by a node. -/
def lo {R : ℕ} : SegTree R → ℕ
  | .leaf lo _ _ => lo
  | .node lo _ _ _ _ _ => lo

/-- Exclusive end index `hi` of the contiguous segment `[lo, hi)` represented by a node. -/
def hi {R : ℕ} : SegTree R → ℕ
  | .leaf _ hi _ => hi
  | .node _ _ hi _ _ _ => hi

/-- Cached partial Gram matrix `G^v` stored at a node. -/
def partialGram {R : ℕ} : SegTree R → Matrix (Fin R) (Fin R) ℝ
  | .leaf _ _ G => G
  | .node _ _ _ G _ _ => G

/-- Number of leaf nodes in the segment tree. -/
def leafCount {R : ℕ} : SegTree R → ℕ
  | .leaf _ _ _ => 1
  | .node _ _ _ _ l r => l.leafCount + r.leafCount

/-- Number of internal nodes in the segment tree. -/
def internalCount {R : ℕ} : SegTree R → ℕ
  | .leaf _ _ _ => 0
  | .node _ _ _ _ l r => 1 + l.internalCount + r.internalCount

/-- Total number of nodes (leaves plus internal nodes) in the segment tree. -/
def nodeCount {R : ℕ} : SegTree R → ℕ
  | .leaf _ _ _ => 1
  | .node _ _ _ _ l r => 1 + l.nodeCount + r.nodeCount

/-- Edge-depth of the segment tree (`0` for a single leaf). -/
def depth {R : ℕ} : SegTree R → ℕ
  | .leaf _ _ _ => 0
  | .node _ _ _ _ l r => 1 + max l.depth r.depth

@[simp, grind =] theorem leaf_lo {R : ℕ} (lo hi : ℕ) (G : Matrix (Fin R) (Fin R) ℝ) :
    (SegTree.leaf lo hi G).lo = lo := by rfl

@[simp, grind =] theorem leaf_hi {R : ℕ} (lo hi : ℕ) (G : Matrix (Fin R) (Fin R) ℝ) :
    (SegTree.leaf lo hi G).hi = hi := by rfl

@[simp, grind =] theorem leaf_partialGram {R : ℕ} (lo hi : ℕ) (G : Matrix (Fin R) (Fin R) ℝ) :
    (SegTree.leaf lo hi G).partialGram = G := by rfl

@[simp, grind =] theorem leaf_leafCount {R : ℕ} (lo hi : ℕ) (G : Matrix (Fin R) (Fin R) ℝ) :
    (SegTree.leaf lo hi G).leafCount = 1 := by rfl

@[simp, grind =] theorem leaf_internalCount {R : ℕ} (lo hi : ℕ) (G : Matrix (Fin R) (Fin R) ℝ) :
    (SegTree.leaf lo hi G).internalCount = 0 := by rfl

@[simp, grind =] theorem leaf_depth {R : ℕ} (lo hi : ℕ) (G : Matrix (Fin R) (Fin R) ℝ) :
    (SegTree.leaf lo hi G).depth = 0 := by rfl

@[simp, grind =] theorem node_lo {R : ℕ} (lo mid hi : ℕ) (G : Matrix (Fin R) (Fin R) ℝ)
    (l r : SegTree R) : (SegTree.node lo mid hi G l r).lo = lo := by rfl

@[simp, grind =] theorem node_hi {R : ℕ} (lo mid hi : ℕ) (G : Matrix (Fin R) (Fin R) ℝ)
    (l r : SegTree R) : (SegTree.node lo mid hi G l r).hi = hi := by rfl

@[simp, grind =] theorem node_partialGram {R : ℕ} (lo mid hi : ℕ) (G : Matrix (Fin R) (Fin R) ℝ)
    (l r : SegTree R) : (SegTree.node lo mid hi G l r).partialGram = G := by rfl

@[simp, grind =] theorem node_leafCount {R : ℕ} (lo mid hi : ℕ) (G : Matrix (Fin R) (Fin R) ℝ)
    (l r : SegTree R) :
    (SegTree.node lo mid hi G l r).leafCount = l.leafCount + r.leafCount := by rfl

@[simp, grind =] theorem node_internalCount {R : ℕ} (lo mid hi : ℕ) (G : Matrix (Fin R) (Fin R) ℝ)
    (l r : SegTree R) :
    (SegTree.node lo mid hi G l r).internalCount = 1 + l.internalCount + r.internalCount := by rfl

@[simp, grind =] theorem node_depth {R : ℕ} (lo mid hi : ℕ) (G : Matrix (Fin R) (Fin R) ℝ)
    (l r : SegTree R) :
    (SegTree.node lo mid hi G l r).depth = 1 + max l.depth r.depth := by rfl

/-- Every segment tree has at least one leaf. -/
theorem leafCount_pos {R : ℕ} (t : SegTree R) : 0 < t.leafCount := by
  induction t with
  | leaf => simp [leafCount]
  | node _ _ _ _ l r ihl ihr => simp [leafCount]; omega

/-- In any full binary segment tree, `internalCount + 1 = leafCount`. -/
theorem internalCount_add_one {R : ℕ} (t : SegTree R) : t.internalCount + 1 = t.leafCount := by
  induction t with
  | leaf => simp
  | node _ _ _ _ l r ihl ihr => simp only [node_internalCount, node_leafCount]; omega

/-- Total node count equals `2 * leafCount - 1`. -/
theorem nodeCount_eq {R : ℕ} (t : SegTree R) : t.nodeCount = 2 * t.leafCount - 1 := by
  induction t with
  | leaf => simp [nodeCount]
  | node _ _ _ _ l r ihl ihr =>
    have hl := l.leafCount_pos; have hr := r.leafCount_pos
    simp only [nodeCount, node_leafCount]; omega

/-- Structural and partial-Gram validity predicate for a segment tree over `U` with leaf
capacity `F`. -/
inductive IsValid {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (F : ℕ) : SegTree R → Prop where
  /-- Valid leaf `[lo, hi)` of positive length at most `F` caching `segmentGram U lo hi`. -/
  | leaf {lo hi : ℕ} {G : Matrix (Fin R) (Fin R) ℝ} :
      lo < hi → hi - lo ≤ F → hi ≤ I → G = segmentGram U lo hi → IsValid U F (.leaf lo hi G)
  /-- Valid internal node splitting `[lo, hi)` at `mid` and summing child Gram matrices. -/
  | node {lo mid hi : ℕ} {G : Matrix (Fin R) (Fin R) ℝ} {left right : SegTree R} :
      lo < mid → mid < hi → hi ≤ I →
      left.lo = lo → left.hi = mid → right.lo = mid → right.hi = hi →
      G = left.partialGram + right.partialGram → IsValid U F left → IsValid U F right →
      IsValid U F (.node lo mid hi G left right)

/-- Every node in a valid segment tree represents a nonempty segment `lo < hi`. -/
theorem IsValid.lo_lt_hi {I R F : ℕ} {U : Matrix (Fin I) (Fin R) ℝ} {t : SegTree R}
    (ht : t.IsValid U F) : t.lo < t.hi := by
  cases ht with | leaf h => exact h | node h1 h2 => exact lt_trans h1 h2

/-- Every node in a valid segment tree has end index `hi ≤ I`. -/
theorem IsValid.hi_le {I R F : ℕ} {U : Matrix (Fin I) (Fin R) ℝ} {t : SegTree R}
    (ht : t.IsValid U F) : t.hi ≤ I := by
  cases ht with | leaf _ _ h => exact h | node _ _ h => exact h

/-- Every node in a valid segment tree caches `segmentGram U t.lo t.hi`. -/
theorem IsValid.partialGram_eq {I R F : ℕ} {U : Matrix (Fin I) (Fin R) ℝ} {t : SegTree R}
    (ht : t.IsValid U F) : t.partialGram = segmentGram U t.lo t.hi := by
  induction ht with
  | leaf _ _ _ hG => exact hG
  | @node lo mid hi G left right h1 h2 _ hl0 hl1 hr0 hr1 hG _ _ ihl ihr =>
    simp only [node_partialGram, node_lo, node_hi]
    rw [hG, ihl, ihr, hl0, hl1, hr0, hr1, ← segmentGram_split U h1.le h2.le]

end SegTree

private theorem ceilDiv_pos {n F : ℕ} (hn : 0 < n) (hF : 0 < F) :
    1 ≤ (n + F - 1) / F :=
  Nat.div_pos (by omega) hF

theorem two_le_ceilDiv {n F : ℕ} (hgt : ¬ (n ≤ F)) (hF : 0 < F) :
    2 ≤ (n + F - 1) / F := by
  rw [Nat.le_div_iff_mul_le hF]
  omega

theorem split_bounds {lo hi F : ℕ} (hgt : ¬ (hi - lo ≤ F)) (hF : 0 < F) :
    let mid := lo + ((hi - lo + F - 1) / F / 2) * F
    lo < mid ∧ mid < hi ∧
      ((mid - lo + F - 1) / F = (hi - lo + F - 1) / F / 2) ∧
      ((hi - mid + F - 1) / F = (hi - lo + F - 1) / F - (hi - lo + F - 1) / F / 2) := by
  intro mid
  set n := hi - lo
  set k := (n + F - 1) / F
  set kL := k / 2
  have hmid_def : mid = lo + kL * F := rfl
  have hk2 : 2 ≤ k := two_le_ceilDiv hgt hF
  have hkL1 : 1 ≤ kL := Nat.div_pos hk2 (by decide)
  have hkL_lt : kL < k := Nat.div_lt_self (by omega) (by decide)
  have hlo_mid : lo < mid := by have := Nat.mul_pos hkL1 hF; omega
  have hkF_le : k * F ≤ n + F - 1 := Nat.div_mul_le_self (n + F - 1) F
  have hkLF : kL * F + F ≤ k * F := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right F hkL_lt
  have hmid_hi : mid < hi := by omega
  have hsub : mid - lo = F * kL := by
    rw [hmid_def, Nat.add_sub_cancel_left, mul_comm]
  have hleft_ceil : (mid - lo + F - 1) / F = kL := by
    have hpos : 0 < F * kL := Nat.mul_pos hF hkL1
    have heq : F * kL + F - 1 = F * kL + (F - 1) := by omega
    rw [hsub, heq, Nat.mul_add_div hF, Nat.div_eq_of_lt (by omega), add_zero]
  have hright_ceil : (hi - mid + F - 1) / F = k - kL := by
    have h1 : hi - mid + F - 1 = (n + F - 1) - F * kL := by omega
    have hle : F * kL ≤ n + F - 1 := by
      have : F * kL ≤ F * k := Nat.mul_le_mul_left F hkL_lt.le
      omega
    have hdiv := Nat.add_mul_div_left ((n + F - 1) - F * kL) kL hF
    rw [Nat.sub_add_cancel hle] at hdiv
    rw [h1]
    change ((n + F - 1) - F * kL) / F = k - kL
    omega
  exact ⟨hlo_mid, hmid_hi, hleft_ceil, hright_ceil⟩

theorem ceilDiv_le_div_add_one {n F : ℕ} (hn : 0 < n) (hF : 0 < F) :
    (n + F - 1) / F ≤ n / F + 1 := by
  have heq : n + F - 1 = (n - 1) + 1 * F := by omega
  rw [heq, Nat.add_mul_div_right (n - 1) 1 hF]
  exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1

theorem ceilDiv_le_self {n F : ℕ} (hF : 0 < F) : (n + F - 1) / F ≤ n := by
  rw [Nat.div_le_iff_le_mul_add_pred hF]
  have h1 : n ≤ F * n := Nat.le_mul_of_pos_left n hF
  have h2 : n + (F - 1) ≤ F * n + (F - 1) := Nat.add_le_add_right h1 (F - 1)
  have h3 : n + F - 1 = n + (F - 1) := by omega
  exact h3 ▸ h2

/-- Recursively constructs a binary segment tree over `[lo, hi)` for `U` with leaf size bound
`F`, computing leaf partial Gram matrices directly and internal nodes bottom-up. -/
def buildSegTree {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (F : ℕ) (hF : 0 < F)
    (lo hi : ℕ) : SegTree R :=
  if h : hi - lo ≤ F then
    .leaf lo hi (segmentGram U lo hi)
  else
    let _ := h
    let mid := lo + ((hi - lo + F - 1) / F / 2) * F
    let left := buildSegTree U F hF lo mid
    let right := buildSegTree U F hF mid hi
    .node lo mid hi (left.partialGram + right.partialGram) left right
termination_by hi - lo
decreasing_by
  · have := (split_bounds h hF).2.1; omega
  · have := (split_bounds h hF).1; omega

theorem buildSegTree_of_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (F : ℕ) (hF : 0 < F) {lo hi : ℕ} (hle : hi - lo ≤ F) :
    buildSegTree U F hF lo hi = .leaf lo hi (segmentGram U lo hi) := by
  rw [buildSegTree]
  simp only [hle, ↓reduceDIte]

theorem buildSegTree_of_gt {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (F : ℕ) (hF : 0 < F) {lo hi : ℕ} (hgt : ¬ (hi - lo ≤ F)) :
    let mid := lo + ((hi - lo + F - 1) / F / 2) * F
    let left := buildSegTree U F hF lo mid
    let right := buildSegTree U F hF mid hi
    buildSegTree U F hF lo hi =
      .node lo mid hi (left.partialGram + right.partialGram) left right := by
  rw [buildSegTree]
  simp only [hgt, ↓reduceDIte]

/-- Root start index of `buildSegTree U F hF lo hi` equals `lo`. -/
@[simp, grind =]
theorem buildSegTree_lo {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (F : ℕ) (hF : 0 < F)
    (lo hi : ℕ) : (buildSegTree U F hF lo hi).lo = lo := by
  by_cases h : hi - lo ≤ F
  · rw [buildSegTree_of_le U F hF h, SegTree.leaf_lo]
  · rw [buildSegTree_of_gt U F hF h, SegTree.node_lo]

/-- Root end index of `buildSegTree U F hF lo hi` equals `hi` when `lo ≤ hi`. -/
theorem buildSegTree_hi {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (F : ℕ) (hF : 0 < F)
    {lo hi : ℕ} (hle : lo ≤ hi) : (buildSegTree U F hF lo hi).hi = hi := by
  let _ := hle
  by_cases h : hi - lo ≤ F
  · rw [buildSegTree_of_le U F hF h, SegTree.leaf_hi]
  · rw [buildSegTree_of_gt U F hF h, SegTree.node_hi]

/-- `buildSegTree U F hF lo hi` produces a valid `SegTree` whenever `lo < hi` and `hi ≤ I`. -/
theorem buildSegTree_isValid {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (F : ℕ) (hF : 0 < F)
    {lo hi : ℕ} (hlohi : lo < hi) (hhi : hi ≤ I) :
    (buildSegTree U F hF lo hi).IsValid U F := by
  induction hlen : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind n ih =>
    by_cases hle : hi - lo ≤ F
    · rw [buildSegTree_of_le U F hF hle]
      exact .leaf hlohi hle hhi rfl
    · obtain ⟨h1, h2, _, _⟩ := split_bounds hle hF
      set mid := lo + ((hi - lo + F - 1) / F / 2) * F
      rw [buildSegTree_of_gt U F hF hle]
      exact .node h1 h2 hhi (buildSegTree_lo U F hF lo mid) (buildSegTree_hi U F hF h1.le)
        (buildSegTree_lo U F hF mid hi) (buildSegTree_hi U F hF h2.le) rfl
        (ih (mid - lo) (by omega) h1 (le_trans h2.le hhi) rfl)
        (ih (hi - mid) (by omega) h2 hhi rfl)

/-- Partial Gram matrix at the root of `buildSegTree U F hF lo hi` equals `segmentGram U lo hi`. -/
theorem buildSegTree_partialGram_eq {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (F : ℕ) (hF : 0 < F) {lo hi : ℕ} (hle : lo ≤ hi) :
    (buildSegTree U F hF lo hi).partialGram = segmentGram U lo hi := by
  let _ := hle
  induction hlen : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind n ih =>
    by_cases hleF : hi - lo ≤ F
    · rw [buildSegTree_of_le U F hF hleF, SegTree.leaf_partialGram]
    · obtain ⟨h1, h2, _, _⟩ := split_bounds hleF hF
      set mid := lo + ((hi - lo + F - 1) / F / 2) * F
      rw [buildSegTree_of_gt U F hF hleF, SegTree.node_partialGram,
        ih (mid - lo) (by omega) h1.le rfl, ih (hi - mid) (by omega) h2.le rfl,
        ← segmentGram_split U h1.le h2.le]

/-- For `0 < I`, the root partial Gram matrix of `buildSegTree U F hF 0 I` equals `Uᵀ * U`. -/
theorem buildSegTree_root_partialGram {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (F : ℕ) (hF : 0 < F) (hI : 0 < I) :
    (buildSegTree U F hF 0 I).partialGram = Uᵀ * U := by
  rw [buildSegTree_partialGram_eq U F hF hI.le, segmentGram_zero_self]

/-- Exact leaf count `(hi - lo + F - 1) / F` of `buildSegTree U F hF lo hi` for `lo < hi`. -/
theorem buildSegTree_leafCount {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (F : ℕ) (hF : 0 < F) {lo hi : ℕ} (hlohi : lo < hi) :
    (buildSegTree U F hF lo hi).leafCount = (hi - lo + F - 1) / F := by
  induction hlen : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind n ih =>
    by_cases hle : hi - lo ≤ F
    · rw [buildSegTree_of_le U F hF hle, SegTree.leaf_leafCount]
      have hpos := ceilDiv_pos (by omega : 0 < hi - lo) hF
      have hle1 : (hi - lo + F - 1) / F ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred hF]; omega
      rw [← hlen]; omega
    · obtain ⟨h1, h2, hlc, hrc⟩ := split_bounds hle hF
      set mid := lo + ((hi - lo + F - 1) / F / 2) * F
      rw [buildSegTree_of_gt U F hF hle, SegTree.node_leafCount,
        ih (mid - lo) (by omega) h1 rfl, ih (hi - mid) (by omega) h2 rfl, hlc, hrc]
      have hk2 := two_le_ceilDiv hle hF
      have hkL_le : (hi - lo + F - 1) / F / 2 ≤ (hi - lo + F - 1) / F := Nat.div_le_self _ 2
      rw [← hlen]; omega

/-- Upper bound `leafCount ≤ I / F + 1` on the root segment tree for `0 < I`. -/
theorem buildSegTree_root_leafCount_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (F : ℕ) (hF : 0 < F) (hI : 0 < I) :
    (buildSegTree U F hF 0 I).leafCount ≤ I / F + 1 := by
  rw [buildSegTree_leafCount U F hF hI, Nat.sub_zero]
  exact ceilDiv_le_div_add_one hI hF

/-- Exact internal node count `(I + F - 1) / F - 1` of `buildSegTree U F hF 0 I` for `0 < I`. -/
theorem buildSegTree_root_internalCount {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (F : ℕ) (hF : 0 < F) (hI : 0 < I) :
    (buildSegTree U F hF 0 I).internalCount = (I + F - 1) / F - 1 := by
  have h1 := (buildSegTree U F hF 0 I).internalCount_add_one
  have h2 := buildSegTree_leafCount U F hF hI
  rw [Nat.sub_zero] at h2
  omega

/-- When `I ≤ F`, the segment tree has `0` internal nodes. -/
theorem buildSegTree_root_internalCount_of_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (F : ℕ) (hF : 0 < F) (hIF : I ≤ F) :
    (buildSegTree U F hF 0 I).internalCount = 0 := by
  rw [buildSegTree_of_le U F hF (by omega), SegTree.leaf_internalCount]

/-- Depth bound `depth ≤ Nat.clog 2 ((hi - lo + F - 1) / F)` on `buildSegTree U F hF lo hi`. -/
theorem buildSegTree_depth_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (F : ℕ) (hF : 0 < F) {lo hi : ℕ} (hlohi : lo < hi) :
    (buildSegTree U F hF lo hi).depth ≤ Nat.clog 2 ((hi - lo + F - 1) / F) := by
  induction hlen : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind n ih =>
    by_cases hle : hi - lo ≤ F
    · rw [buildSegTree_of_le U F hF hle, SegTree.leaf_depth]
      exact Nat.zero_le _
    · obtain ⟨h1, h2, hlc, hrc⟩ := split_bounds hle hF
      set mid := lo + ((hi - lo + F - 1) / F / 2) * F
      set k := (hi - lo + F - 1) / F
      have hk2 := two_le_ceilDiv hle hF
      have ihl := ih (mid - lo) (by omega) h1 rfl
      have ihr := ih (hi - mid) (by omega) h2 rfl
      dsimp only [mid] at ihl ihr
      rw [hlc] at ihl
      rw [hrc, show k - k / 2 = (k + 1) / 2 by omega] at ihr
      rw [buildSegTree_of_gt U F hF hle, SegTree.node_depth, ← hlen,
        Nat.clog_of_two_le one_lt_two hk2, show (k + 2 - 1) / 2 = (k + 1) / 2 by omega]
      have hml := Nat.clog_mono_right 2 (by omega : k / 2 ≤ (k + 1) / 2)
      omega

/-- Root depth bound `depth ≤ Nat.clog 2 ((I + F - 1) / F)` for `0 < I`. -/
theorem buildSegTree_root_depth_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (F : ℕ) (hF : 0 < F) (hI : 0 < I) :
    (buildSegTree U F hF 0 I).depth ≤ Nat.clog 2 ((I + F - 1) / F) := by
  simpa using buildSegTree_depth_le U F hF hI

end Papers.arxiv_2301_12584
