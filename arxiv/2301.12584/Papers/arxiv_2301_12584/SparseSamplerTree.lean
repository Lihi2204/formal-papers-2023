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

public import Papers.arxiv_2301_12584.SparsePartition

/-!
# Sparse Segment Tree Data Structure and Zero-Skipping Query Sampling

This module formalizes the sparse segment-tree data structure (`SparseSegTree`,
`SparseRowSampler`), balanced construction over `sparseGreedySegments U`, and zero-skipping
inversion query sampling (`sparseQuerySample`, `map_volume_Ico_sparseQuerySample`) for Appendix
A.8 (Corollary A.1) of Bharadwaj, Malik, Murray, Grigori, Buluc, and
Demmel (`arXiv:2301.12584`) under standard Lean axioms:

1. **Balanced sparse segment tree (`SparseSegTree`, `SparseSegTree.IsSparseValid`,
   `buildSparseSegTree`, `SparseRowSampler`)**: binary segment tree storing sorted nonzero row
   indices `rows : List (Fin I)` at leaves (with zero leaf Gram matrices), one `leftGram` per
   internal node (`L - 1` internal nodes), and an optional cached `rootGram : Option` (`none` when
   `L = 1`, storing zero `R × R` matrices persistently; `some (Uᵀ * U)` when `1 < L`), with exact
   edge-depth `depth = Nat.clog 2 L`.
2. **Zero-skipping query execution (`sparseScanAux`, `SparseSegTree.searchFrom`, `sparseSamplerC`,
   `sparseQuerySample`, `sparseQuerySample_eq_exactInversionSample`,
   `map_volume_Ico_sparseQuerySample`)**: internal traversal via cached `leftGram`, direct leaf
   scan over cached `rows` via `sparseRowDot`, and exact Lebesgue `[0, 1)` pushforward equality
   to `(rowDistPMF allOnes_posSemidef hC).toMeasure`.

## Main declarations

- `Papers.arxiv_2301_12584.SparseSegTree`, `SparseSegTree.IsSparseValid`,
  `buildSparseSegTree`, `buildSparseSegTree_depth_eq`, `SparseRowSampler`,
  `buildSparseRowSampler`, `SparseRowSampler.segments`, `SparseRowSampler.leafRows`,
  `SparseRowSampler.storageScalars`.
- `Papers.arxiv_2301_12584.sparseScanAux`, `SparseSegTree.searchFrom`, `sparseSamplerC`,
  `sparseQuerySample`, `sparseQuerySample_eq_exactInversionSample`, `sparseQuerySample_eq_iff`,
  `measurable_sparseQuerySample`, `map_volume_Ico_sparseQuerySample`.

## Source correspondence

- `neurips_2023.tex`, Appendix A.8 (`\label{appendix:sparse_input_extension}`, Corollary A.1
  `\label{cor:sparse_inputs}`, lines 1563–1663).

## Formalization Notes

- Appendix A.8 (lines 1633–1645 of `neurips_2023.tex`): conflates leaf count with tree depth
  (`buildSparseSegTree_depth_eq` proves balanced logarithmic depth `Nat.clog 2 L`). See
  `README.md#formalization-notes`.
-/

public section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2301_12584

/-! ### 1. Sparse Segment Tree (`SparseSegTree`) and `SparseRowSampler` -/

/-- Binary sparse segment tree over `[lo, hi)`: leaves store ONLY sorted nonzero row indices
`rows : List (Fin I)` (no leaf Gram matrices), while internal nodes store `leftGram` for
left-branch threshold queries. -/
inductive SparseSegTree (I R : ℕ) : Type where
  /-- Leaf covering `[lo, hi)` with cached sorted nonzero row indices `rows`. -/
  | leaf (lo hi : ℕ) (rows : List (Fin I)) : SparseSegTree I R
  /-- Internal node splitting `[lo, hi)` at `mid` caching left-child partial Gram `leftGram`. -/
  | node (lo mid hi : ℕ) (leftGram : Matrix (Fin R) (Fin R) ℝ)
      (left right : SparseSegTree I R) : SparseSegTree I R

namespace SparseSegTree

/-- Start row index `lo` of `[lo, hi)`. -/
def lo {I R : ℕ} : SparseSegTree I R → ℕ
  | .leaf lo _ _ => lo
  | .node lo _ _ _ _ _ => lo

/-- Exclusive end row index `hi` of `[lo, hi)`. -/
def hi {I R : ℕ} : SparseSegTree I R → ℕ
  | .leaf _ hi _ => hi
  | .node _ _ hi _ _ _ => hi

/-- Number of leaves in a `SparseSegTree`. -/
def leafCount {I R : ℕ} : SparseSegTree I R → ℕ
  | .leaf _ _ _ => 1
  | .node _ _ _ _ l r => l.leafCount + r.leafCount

/-- Number of internal nodes in a `SparseSegTree`. -/
def internalCount {I R : ℕ} : SparseSegTree I R → ℕ
  | .leaf _ _ _ => 0
  | .node _ _ _ _ l r => 1 + l.internalCount + r.internalCount

/-- Edge-depth of a `SparseSegTree` (`0` for a single leaf). -/
def depth {I R : ℕ} : SparseSegTree I R → ℕ
  | .leaf _ _ _ => 0
  | .node _ _ _ _ l r => 1 + max l.depth r.depth

/-- Left-to-right list of leaf intervals `(lo, hi)` in a `SparseSegTree`. -/
def collectSegments {I R : ℕ} : SparseSegTree I R → List (ℕ × ℕ)
  | .leaf lo hi _ => [(lo, hi)]
  | .node _ _ _ _ l r => l.collectSegments ++ r.collectSegments

/-- Left-to-right list of leaf nonzero row lists in a `SparseSegTree`. -/
def collectLeafRows {I R : ℕ} : SparseSegTree I R → List (List (Fin I))
  | .leaf _ _ rows => [rows]
  | .node _ _ _ _ l r => l.collectLeafRows ++ r.collectLeafRows

@[simp, grind =] theorem leaf_lo {I R : ℕ} (lo hi : ℕ) (rows : List (Fin I)) :
    (SparseSegTree.leaf lo hi rows : SparseSegTree I R).lo = lo := by rfl

@[simp, grind =] theorem leaf_hi {I R : ℕ} (lo hi : ℕ) (rows : List (Fin I)) :
    (SparseSegTree.leaf lo hi rows : SparseSegTree I R).hi = hi := by rfl

@[simp, grind =] theorem leaf_leafCount {I R : ℕ} (lo hi : ℕ) (rows : List (Fin I)) :
    (SparseSegTree.leaf lo hi rows : SparseSegTree I R).leafCount = 1 := by rfl

@[simp, grind =] theorem leaf_internalCount {I R : ℕ} (lo hi : ℕ) (rows : List (Fin I)) :
    (SparseSegTree.leaf lo hi rows : SparseSegTree I R).internalCount = 0 := by rfl

@[simp, grind =] theorem leaf_depth {I R : ℕ} (lo hi : ℕ) (rows : List (Fin I)) :
    (SparseSegTree.leaf lo hi rows : SparseSegTree I R).depth = 0 := by rfl

@[simp, grind =] theorem leaf_collectSegments {I R : ℕ} (lo hi : ℕ) (rows : List (Fin I)) :
    (SparseSegTree.leaf lo hi rows : SparseSegTree I R).collectSegments = [(lo, hi)] := by rfl

@[simp, grind =] theorem leaf_collectLeafRows {I R : ℕ} (lo hi : ℕ) (rows : List (Fin I)) :
    (SparseSegTree.leaf lo hi rows : SparseSegTree I R).collectLeafRows = [rows] := by rfl

@[simp, grind =] theorem node_lo {I R : ℕ} (lo mid hi : ℕ) (G : Matrix (Fin R) (Fin R) ℝ)
    (l r : SparseSegTree I R) : (SparseSegTree.node lo mid hi G l r).lo = lo := by rfl

@[simp, grind =] theorem node_hi {I R : ℕ} (lo mid hi : ℕ) (G : Matrix (Fin R) (Fin R) ℝ)
    (l r : SparseSegTree I R) : (SparseSegTree.node lo mid hi G l r).hi = hi := by rfl

@[simp, grind =] theorem node_leafCount {I R : ℕ} (lo mid hi : ℕ) (G : Matrix (Fin R) (Fin R) ℝ)
    (l r : SparseSegTree I R) :
    (SparseSegTree.node lo mid hi G l r).leafCount = l.leafCount + r.leafCount := by rfl

@[simp, grind =] theorem node_internalCount {I R : ℕ} (lo mid hi : ℕ)
    (G : Matrix (Fin R) (Fin R) ℝ) (l r : SparseSegTree I R) :
    (SparseSegTree.node lo mid hi G l r).internalCount =
      1 + l.internalCount + r.internalCount := by rfl

@[simp, grind =] theorem node_depth {I R : ℕ} (lo mid hi : ℕ) (G : Matrix (Fin R) (Fin R) ℝ)
    (l r : SparseSegTree I R) :
    (SparseSegTree.node lo mid hi G l r).depth = 1 + max l.depth r.depth := by rfl

@[simp, grind =] theorem node_collectSegments {I R : ℕ} (lo mid hi : ℕ)
    (G : Matrix (Fin R) (Fin R) ℝ) (l r : SparseSegTree I R) :
    (SparseSegTree.node lo mid hi G l r).collectSegments =
      l.collectSegments ++ r.collectSegments := by rfl

@[simp, grind =] theorem node_collectLeafRows {I R : ℕ} (lo mid hi : ℕ)
    (G : Matrix (Fin R) (Fin R) ℝ) (l r : SparseSegTree I R) :
    (SparseSegTree.node lo mid hi G l r).collectLeafRows =
      l.collectLeafRows ++ r.collectLeafRows := by rfl

/-- Every `SparseSegTree` has at least one leaf. -/
theorem leafCount_pos {I R : ℕ} (t : SparseSegTree I R) : 0 < t.leafCount := by
  induction t with
  | leaf => simp
  | node => simp only [node_leafCount]; omega

/-- In any full binary `SparseSegTree`, `internalCount + 1 = leafCount`. -/
theorem internalCount_add_one {I R : ℕ} (t : SparseSegTree I R) :
    t.internalCount + 1 = t.leafCount := by
  induction t with
  | leaf => simp
  | node => simp only [node_internalCount, node_leafCount]; omega

/-- Structural, leaf-capacity (`≤ R^2` nonzeros), sorted leaf-row list, and left-child Gram
validity predicate for a `SparseSegTree I R` over `U`. -/
inductive IsSparseValid {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) : SparseSegTree I R → Prop where
  /-- Valid sparse leaf `[lo, hi)` with `lo < hi ≤ I`, `segmentNnz U lo hi ≤ R ^ 2`, and cached
  sorted nonzero row list `sparseLeafRows U lo hi`. -/
  | leaf {lo hi : ℕ} {rows : List (Fin I)} :
      lo < hi → hi ≤ I → segmentNnz U lo hi ≤ R ^ 2 → rows = sparseLeafRows U lo hi →
      IsSparseValid U (.leaf lo hi rows)
  /-- Valid internal node splitting `[lo, hi)` at `mid` and caching `leftGram = segmentGram U lo
  mid`. -/
  | node {lo mid hi : ℕ} {leftGram : Matrix (Fin R) (Fin R) ℝ} {left right : SparseSegTree I R} :
      lo < mid → mid < hi → hi ≤ I →
      left.lo = lo → left.hi = mid → right.lo = mid → right.hi = hi →
      leftGram = segmentGram U lo mid →
      IsSparseValid U left → IsSparseValid U right →
      IsSparseValid U (.node lo mid hi leftGram left right)

/-- Every node in a sparse-valid tree covers a nonempty interval `lo < hi`. -/
theorem IsSparseValid.lo_lt_hi {I R : ℕ} {U : Matrix (Fin I) (Fin R) ℝ}
    {t : SparseSegTree I R} (ht : t.IsSparseValid U) : t.lo < t.hi := by
  cases ht with | leaf h => exact h | node h1 h2 => exact lt_trans h1 h2

/-- Every node in a sparse-valid tree satisfies `hi ≤ I`. -/
theorem IsSparseValid.hi_le {I R : ℕ} {U : Matrix (Fin I) (Fin R) ℝ}
    {t : SparseSegTree I R} (ht : t.IsSparseValid U) : t.hi ≤ I := by
  cases ht with | leaf _ h => exact h | node _ _ h => exact h

/-- Collected leaf row lists agree with mapping `sparseLeafRows U` over collected segments. -/
theorem IsSparseValid.collectLeafRows_eq {I R : ℕ} {U : Matrix (Fin I) (Fin R) ℝ}
    {t : SparseSegTree I R} (ht : t.IsSparseValid U) :
    t.collectLeafRows = t.collectSegments.map fun seg ↦ sparseLeafRows U seg.1 seg.2 := by
  induction ht with
  | leaf _ _ _ hrows => simp [hrows]
  | node _ _ _ _ _ _ _ _ _ _ ihl ihr => simp [ihl, ihr]

end SparseSegTree

private noncomputable def buildSparsePairAux {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    ℕ → List (ℕ × ℕ) → SparseSegTree I R × Matrix (Fin R) (Fin R) ℝ
  | _, [] => (.leaf 0 I (sparseLeafRows U 0 I), segmentGram U 0 I)
  | _, [p] => (.leaf p.1 p.2 (sparseLeafRows U p.1 p.2), segmentGram U p.1 p.2)
  | 0, p :: _ => (.leaf p.1 p.2 (sparseLeafRows U p.1 p.2), segmentGram U p.1 p.2)
  | fuel + 1, segs =>
    let m := segs.length / 2
    let (left, leftG) := buildSparsePairAux U fuel (segs.take m)
    let (right, rightG) := buildSparsePairAux U fuel (segs.drop m)
    (.node left.lo left.hi right.hi leftG left right, leftG + rightG)

private theorem buildSparsePairAux_spec {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    ∀ (fuel : ℕ) (segs : List (ℕ × ℕ)) (hne : segs ≠ []),
      segs.length ≤ fuel →
      (∀ p ∈ segs, p.1 < p.2 ∧ p.2 ≤ I ∧ segmentNnz U p.1 p.2 ≤ R ^ 2) →
      (∀ (k : ℕ) (hk : k + 1 < segs.length), (segs[k]).2 = (segs[k + 1]).1) →
      let res := buildSparsePairAux U fuel segs
      res.1.lo = (segs.head hne).1 ∧ res.1.hi = (segs.getLast hne).2 ∧
      res.1.leafCount = segs.length ∧ res.1.depth = Nat.clog 2 segs.length ∧
      res.1.collectSegments = segs ∧ res.1.IsSparseValid U ∧
      res.2 = segmentGram U res.1.lo res.1.hi
  | 0, segs, hne, hfuel, _, _ => by
    have : segs.length = 0 := by omega
    exact False.elim (hne (List.eq_nil_of_length_eq_zero this))
  | _ + 1, [p], _, _, hmem, _ => by
    obtain ⟨ha, hb, hc⟩ := hmem p (List.mem_singleton_self p)
    refine ⟨rfl, rfl, SparseSegTree.leaf_leafCount .., ?_, rfl, .leaf ha hb hc rfl, rfl⟩
    dsimp only [buildSparsePairAux]
    rw [SparseSegTree.leaf_depth, List.length_singleton, Nat.clog_one_right]
  | fuel + 1, p₁ :: p₂ :: rest, hne, hfuel, hmem, hadj => by
    set segs := p₁ :: p₂ :: rest
    have hn2 : 2 ≤ segs.length := by simp [segs]
    set m := segs.length / 2
    have hm_pos : 0 < m := Nat.div_pos hn2 (by decide)
    have hm_lt : m < segs.length := Nat.div_lt_self (by omega) (by decide)
    have hL : segs.take m ≠ [] := by rw [← List.length_pos_iff, List.length_take]; omega
    have hR : segs.drop m ≠ [] := by rw [← List.length_pos_iff, List.length_drop]; omega
    have hlenL : (segs.take m).length = m := List.length_take_of_le hm_lt.le
    have hlenR : (segs.drop m).length = segs.length - m := List.length_drop
    obtain ⟨hL_lo, hL_hi, hL_lc, hL_d, hL_cs, hvL, hLG⟩ :=
      buildSparsePairAux_spec U fuel (segs.take m) hL (by omega)
        (fun p hp ↦ hmem p (List.mem_of_mem_take hp))
        (fun k hk ↦ by simp only [List.getElem_take]; exact hadj k (by omega))
    obtain ⟨hR_lo, hR_hi, hR_lc, hR_d, hR_cs, hvR, hRG⟩ :=
      buildSparsePairAux_spec U fuel (segs.drop m) hR (by omega)
        (fun p hp ↦ hmem p (List.mem_of_mem_drop hp))
        (fun k hk ↦ by
          simp only [List.getElem_drop]
          have hidx : m + k + 1 < segs.length := by omega
          convert hadj (m + k) hidx using 2)
    set leftRes := buildSparsePairAux U fuel (segs.take m)
    set rightRes := buildSparsePairAux U fuel (segs.drop m)
    have hmid_eq : leftRes.1.hi = rightRes.1.lo := by
      rw [hL_hi, hR_lo, List.getLast_eq_getElem hL,
        ← List.getElem_zero (List.length_pos_iff.mpr hR)]
      simp only [hlenL, List.getElem_take, List.getElem_drop, Nat.add_zero]
      simpa [Nat.sub_add_cancel hm_pos] using hadj (m - 1) (by omega)
    have hstep : buildSparsePairAux U (fuel + 1) segs =
        (.node leftRes.1.lo leftRes.1.hi rightRes.1.hi leftRes.2 leftRes.1 rightRes.1,
          leftRes.2 + rightRes.2) := rfl
    dsimp only
    rw [hstep]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [SparseSegTree.node_lo, hL_lo, ← List.getElem_zero (List.length_pos_iff.mpr hL),
        List.getElem_take, List.getElem_zero (by omega)]
    · rw [SparseSegTree.node_hi, hR_hi, List.getLast_drop hR]
    · rw [SparseSegTree.node_leafCount, hL_lc, hR_lc, hlenL, hlenR]
      exact Nat.add_sub_of_le hm_lt.le
    · rw [SparseSegTree.node_depth, hL_d, hR_d, hlenL, hlenR,
        show segs.length - m = (segs.length + 1) / 2 by omega,
        Nat.clog_of_two_le one_lt_two hn2,
        show (segs.length + 2 - 1) / 2 = (segs.length + 1) / 2 by omega]
      have hml := Nat.clog_mono_right 2 (by omega : m ≤ (segs.length + 1) / 2)
      rw [max_eq_right hml, Nat.add_comm]
    · rw [SparseSegTree.node_collectSegments, hL_cs, hR_cs, List.take_append_drop]
    · exact .node hvL.lo_lt_hi (hmid_eq ▸ hvR.lo_lt_hi) hvR.hi_le
        rfl rfl hmid_eq.symm rfl hLG hvL hvR
    · rw [SparseSegTree.node_lo, SparseSegTree.node_hi]
      dsimp only
      rw [hLG, hRG, hmid_eq, ← segmentGram_split U (hmid_eq ▸ hvL.lo_lt_hi.le) hvR.lo_lt_hi.le]

/-- Builds a balanced binary `SparseSegTree I R` over `sparseGreedySegments U` for `0 < I` and
`0 < R`, caching sorted nonzero rows at leaves and left-child Gram matrices at internal nodes. -/
noncomputable def buildSparseSegTree {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (_hI : 0 < I) (_hR : 0 < R) : SparseSegTree I R :=
  let segs := sparseGreedySegments U
  (buildSparsePairAux U segs.length segs).1

private theorem buildSparseSegTree_all {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) :
    let segs := sparseGreedySegments U
    let res := buildSparsePairAux U segs.length segs
    res.1.lo = 0 ∧ res.1.hi = I ∧ res.1.leafCount = segs.length ∧
    res.1.depth = Nat.clog 2 segs.length ∧ res.1.collectSegments = segs ∧
    res.1.IsSparseValid U ∧ res.2 = segmentGram U 0 I := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := buildSparsePairAux_spec U (sparseGreedySegments U).length
    (sparseGreedySegments U) (sparseGreedySegments_nonempty U hI hR) le_rfl
    (fun _ hp ↦ sparseGreedySegments_mem_spec U hp)
    (fun _ hk ↦ (sparseGreedySegments_chain_overflow U hk).1)
  obtain ⟨he1, he2⟩ := sparseGreedySegments_endpoints U hI hR
  have hlo : (buildSparsePairAux U (sparseGreedySegments U).length
      (sparseGreedySegments U)).1.lo = 0 := h1.trans he1
  have hhi : (buildSparsePairAux U (sparseGreedySegments U).length
      (sparseGreedySegments U)).1.hi = I := h2.trans he2
  exact ⟨hlo, hhi, h3, h4, h5, h6, by rw [h7, hlo, hhi]⟩

@[simp, grind =]
theorem buildSparseSegTree_lo {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) : (buildSparseSegTree U hI hR).lo = 0 :=
  (buildSparseSegTree_all U hI hR).1

@[simp, grind =]
theorem buildSparseSegTree_hi {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) : (buildSparseSegTree U hI hR).hi = I :=
  (buildSparseSegTree_all U hI hR).2.1

/-- `buildSparseSegTree U hI hR` satisfies `SparseSegTree.IsSparseValid U`. -/
theorem buildSparseSegTree_isSparseValid {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) : (buildSparseSegTree U hI hR).IsSparseValid U :=
  (buildSparseSegTree_all U hI hR).2.2.2.2.2.1

/-- Exact leaf count of `buildSparseSegTree U hI hR` equals `(sparseGreedySegments U).length`. -/
@[simp, grind =]
theorem buildSparseSegTree_leafCount {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) :
    (buildSparseSegTree U hI hR).leafCount = (sparseGreedySegments U).length :=
  (buildSparseSegTree_all U hI hR).2.2.1

/-- Exact internal node count of `buildSparseSegTree U hI hR` equals `L - 1`. -/
theorem buildSparseSegTree_internalCount {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) :
    (buildSparseSegTree U hI hR).internalCount = (sparseGreedySegments U).length - 1 := by
  have h1 := (buildSparseSegTree U hI hR).internalCount_add_one
  have h2 := buildSparseSegTree_leafCount U hI hR
  omega

/-- Exact edge-depth of `buildSparseSegTree U hI hR` equals
`Nat.clog 2 (sparseGreedySegments U).length`. -/
theorem buildSparseSegTree_depth_eq {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) :
    (buildSparseSegTree U hI hR).depth = Nat.clog 2 (sparseGreedySegments U).length :=
  (buildSparseSegTree_all U hI hR).2.2.2.1

/-- Edge-depth bound `depth ≤ Nat.clog 2 (sparseGreedySegments U).length`. -/
theorem buildSparseSegTree_depth_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) :
    (buildSparseSegTree U hI hR).depth ≤ Nat.clog 2 (sparseGreedySegments U).length :=
  (buildSparseSegTree_depth_eq U hI hR).le

/-- Leaf segment list collected from `buildSparseSegTree U hI hR` equals
`sparseGreedySegments U`. -/
theorem buildSparseSegTree_collectSegments {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) :
    (buildSparseSegTree U hI hR).collectSegments = sparseGreedySegments U :=
  (buildSparseSegTree_all U hI hR).2.2.2.2.1

/-- Sparse segment-tree row sampler for `U ∈ ℝ^{I × R}` (`F = R`, `Y = Matrix.of 1`), storing a
`SparseSegTree I R` (leaf nonzero rows + internal `leftGram`s) and optional cached root Gram
matrix `rootGram` (`none` iff the tree is a single leaf with `0` stored Gram matrices). -/
@[ext]
structure SparseRowSampler (I R : ℕ) where
  /-- Input sparse factor matrix `U ∈ ℝ^{I × R}`. -/
  U : Matrix (Fin I) (Fin R) ℝ
  /-- Positive row count `0 < I`. -/
  hI : 0 < I
  /-- Positive column count `0 < R`. -/
  hR : 0 < R
  /-- Balanced sparse segment tree storing leaf nonzero rows and internal `leftGram`s. -/
  tree : SparseSegTree I R
  /-- Cached root Gram matrix `Uᵀ * U`, omitted (`none`) when `tree` is a single leaf. -/
  rootGram : Option (Matrix (Fin R) (Fin R) ℝ)
  /-- Root segment starts at `0`. -/
  root_lo : tree.lo = 0
  /-- Root segment ends at `I`. -/
  root_hi : tree.hi = I
  /-- Leaf capacity, leaf nonzero-row, and internal `leftGram` invariant. -/
  valid : tree.IsSparseValid U
  /-- Single-leaf regime omits `rootGram` (`0` stored `R × R` matrices). -/
  rootGram_none_iff : rootGram = none ↔ tree.internalCount = 0
  /-- Multi-leaf regime caches `segmentGram U 0 I = Uᵀ * U` in `rootGram`. -/
  rootGram_some_eq : ∀ G, rootGram = some G → G = segmentGram U 0 I

/-- Contiguous leaf segments `(lo, hi)` stored in `srs.tree`. -/
def SparseRowSampler.segments {I R : ℕ} (srs : SparseRowSampler I R) : List (ℕ × ℕ) :=
  srs.tree.collectSegments

/-- Definitional expansion of `SparseRowSampler.segments`. -/
theorem SparseRowSampler.segments_def {I R : ℕ} (srs : SparseRowSampler I R) :
    srs.segments = srs.tree.collectSegments := by rfl

/-- Sorted nonzero row lists stored at the leaves of `srs.tree`. -/
def SparseRowSampler.leafRows {I R : ℕ} (srs : SparseRowSampler I R) : List (List (Fin I)) :=
  srs.tree.collectLeafRows

/-- Every `srs.leafRows` list equals `sparseLeafRows srs.U` mapped over `srs.segments`. -/
theorem SparseRowSampler.leafRows_eq {I R : ℕ} (srs : SparseRowSampler I R) :
    srs.leafRows = srs.segments.map fun seg ↦ sparseLeafRows srs.U seg.1 seg.2 :=
  srs.valid.collectLeafRows_eq

/-- Actual scalar storage footprint of `srs : SparseRowSampler I R`: leaf nonzero entries plus
cached internal `leftGram`s and optional `rootGram`. -/
noncomputable def SparseRowSampler.storageScalars {I R : ℕ} (srs : SparseRowSampler I R) : ℕ :=
  matrixNnz srs.U + (srs.tree.internalCount + if srs.rootGram.isSome then 1 else 0) * R ^ 2

/-- Definitional expansion of `SparseRowSampler.storageScalars`. -/
theorem SparseRowSampler.storageScalars_def {I R : ℕ} (srs : SparseRowSampler I R) :
    srs.storageScalars =
      matrixNnz srs.U +
        (srs.tree.internalCount + if srs.rootGram.isSome then 1 else 0) * R ^ 2 := by rfl

/-- Constructs a `SparseRowSampler I R` from `U : Matrix (Fin I) (Fin R) ℝ`, `0 < I`, `0 < R`. -/
noncomputable def buildSparseRowSampler {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) : SparseRowSampler I R :=
  let segs := sparseGreedySegments U
  let res := buildSparsePairAux U segs.length segs
  { U := U
    hI := hI
    hR := hR
    tree := res.1
    rootGram := if res.1.internalCount = 0 then none else some res.2
    root_lo := (buildSparseSegTree_all U hI hR).1
    root_hi := (buildSparseSegTree_all U hI hR).2.1
    valid := (buildSparseSegTree_all U hI hR).2.2.2.2.2.1
    rootGram_none_iff := by
      split_ifs with h0
      · simp [h0]
      · simp [h0]
    rootGram_some_eq := fun G hG ↦ by
      by_cases h0 : res.1.internalCount = 0
      · simp [h0] at hG
      · simp only [h0, ↓reduceIte, Option.some.injEq] at hG
        subst hG
        exact (buildSparseSegTree_all U hI hR).2.2.2.2.2.2 }

@[simp, grind =]
theorem buildSparseRowSampler_U {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) : (buildSparseRowSampler U hI hR).U = U := by rfl

@[simp, grind =]
theorem buildSparseRowSampler_tree {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) :
    (buildSparseRowSampler U hI hR).tree = buildSparseSegTree U hI hR := by rfl

/-- Segment list of `buildSparseRowSampler U hI hR` equals `sparseGreedySegments U`. -/
theorem buildSparseRowSampler_segments {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) :
    (buildSparseRowSampler U hI hR).segments = sparseGreedySegments U :=
  buildSparseSegTree_collectSegments U hI hR

/-- `(buildSparseRowSampler U hI hR).rootGram = none` iff `sparseGreedySegments U` has length
`≤ 1`. -/
theorem buildSparseRowSampler_rootGram_none_iff {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) :
    (buildSparseRowSampler U hI hR).rootGram = none ↔ (sparseGreedySegments U).length ≤ 1 := by
  rw [(buildSparseRowSampler U hI hR).rootGram_none_iff, buildSparseRowSampler_tree,
    buildSparseSegTree_internalCount]
  have hpos := sparseGreedySegments_length_pos U hI hR
  omega

/-- When `srs.rootGram = some G`, `G` equals `srs.Uᵀ * srs.U`. -/
theorem SparseRowSampler.rootGram_eq_transpose_mul_self {I R : ℕ} (srs : SparseRowSampler I R)
    {G : Matrix (Fin R) (Fin R) ℝ} (hG : srs.rootGram = some G) : G = srs.Uᵀ * srs.U := by
  rw [srs.rootGram_some_eq G hG, segmentGram_zero_self]

/-- In any single-leaf sparse row sampler (`srs.rootGram = none`), `srs.segments.length = 1` and
`matrixNnz srs.U ≤ R ^ 2`. -/
theorem SparseRowSampler.singleLeaf_nnz_le {I R : ℕ} (srs : SparseRowSampler I R)
    (hnone : srs.rootGram = none) :
    srs.segments.length = 1 ∧ matrixNnz srs.U ≤ R ^ 2 := by
  have hic0 : srs.tree.internalCount = 0 := srs.rootGram_none_iff.mp hnone
  rcases htree : srs.tree with ⟨lo, hi, rows⟩ | ⟨lo, mid, hi, leftGram, l, r⟩
  · have hv := srs.valid
    have hlo := srs.root_lo
    have hhi := srs.root_hi
    rw [htree] at hv hlo hhi
    simp only [SparseSegTree.leaf_lo] at hlo
    simp only [SparseSegTree.leaf_hi] at hhi
    cases hv with
    | leaf _ _ hcap _ =>
      refine ⟨by rw [SparseRowSampler.segments_def, htree, SparseSegTree.leaf_collectSegments,
        List.length_singleton], ?_⟩
      rw [hlo, hhi] at hcap
      simpa only [segmentNnz_zero_self] using hcap
  · rw [htree, SparseSegTree.node_internalCount] at hic0
    omega

/-! ### 2. Zero-Skipping Sparse Search and Exact Distributional Pushforward -/

/-- Recursive linear scan over cached nonzero row indices `rows : List (Fin I)` with running
prefix mass `acc` and uniform threshold `d`. -/
noncomputable def sparseScanAux {I : ℕ} (w : Fin I → ℝ) (fallback : ℕ) :
    List (Fin I) → ℝ → ℝ → ℕ
  | [], _, _ => fallback
  | [s], _, _ => s.1
  | s :: s' :: rest, acc, d =>
    if d < acc + w s then s.1 else sparseScanAux w fallback (s' :: rest) (acc + w s) d

private theorem sparseScanAux_lt_hi {I : ℕ} (w : Fin I → ℝ)
    {fallback hi : ℕ} (hfb : fallback < hi) :
    ∀ (rows : List (Fin I)), (∀ s ∈ rows, s.1 < hi) → ∀ acc d,
      sparseScanAux w fallback rows acc d < hi
  | [], _, _, _ => hfb
  | [s], hhi, _, _ => hhi s (List.mem_singleton_self s)
  | s :: s' :: rest, hhi, acc, d => by
    simp only [sparseScanAux]
    split_ifs
    · exact hhi s (List.mem_cons_self ..)
    · exact sparseScanAux_lt_hi w hfb (s' :: rest)
        (fun x hx ↦ hhi x (List.mem_cons_of_mem s hx)) (acc + w s) d

private theorem sparseScanAux_spec {I : ℕ} (w : Fin I → ℝ) (fallback : ℕ) :
    ∀ (rows : List (Fin I)), rows ≠ [] → ∀ {acc d : ℝ},
      acc ≤ d → d < acc + (rows.map w).sum →
      ∃ (pref suff : List (Fin I)) (s : Fin I),
        rows = pref ++ s :: suff ∧
        sparseScanAux w fallback rows acc d = s.1 ∧
        acc + (pref.map w).sum ≤ d ∧ d < acc + (pref.map w).sum + w s
  | [], hne, _, _, _, _ => False.elim (hne rfl)
  | [s], _, _, _, hle, hlt => by
    refine ⟨[], [], s, rfl, rfl, by simpa using hle, ?_⟩
    simpa [add_zero] using hlt
  | s :: s' :: rest, _, acc, d, hle, hlt => by
    simp only [sparseScanAux]
    split_ifs with hstop
    · exact ⟨[], s' :: rest, s, rfl, rfl, by simpa using hle, by simpa using hstop⟩
    · have hlt' : d < (acc + w s) + ((s' :: rest).map w).sum := by
        rw [List.map_cons, List.sum_cons] at hlt; linarith
      obtain ⟨pref, suff, r, hsplit, hres, hlo, hhi⟩ :=
        sparseScanAux_spec w fallback (s' :: rest) (by simp) (not_lt.mp hstop) hlt'
      refine ⟨s :: pref, suff, r, by simp [hsplit], hres, ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons]; linarith
      · rw [List.map_cons, List.sum_cons]; linarith

/-- Recursive sparse segment-tree search traversing internal nodes via cached `leftGram` (`Y =
Matrix.of 1`) and directly scanning the leaf's cached nonzero row list `rows` via `sparseRowDot`. -/
noncomputable def SparseSegTree.searchFrom {I R : ℕ} (t : SparseSegTree I R)
    (U : Matrix (Fin I) (Fin R) ℝ) (h : Fin R → ℝ) (C low d : ℝ) : ℕ :=
  match t with
  | .leaf lo _ rows =>
    sparseScanAux (fun s ↦ C⁻¹ * (sparseRowDot U h s) ^ 2) lo rows low d
  | .node _ _ _ leftGram left right =>
    let cutoff := low + branchThreshold h C leftGram (Matrix.of 1)
    if d < cutoff then left.searchFrom U h C low d
    else right.searchFrom U h C cutoff d

@[simp, grind =]
theorem SparseSegTree.searchFrom_leaf {I R : ℕ} (lo hi : ℕ) (rows : List (Fin I))
    (U : Matrix (Fin I) (Fin R) ℝ) (h : Fin R → ℝ) (C low d : ℝ) :
    (SparseSegTree.leaf lo hi rows : SparseSegTree I R).searchFrom U h C low d =
      sparseScanAux (fun s ↦ C⁻¹ * (sparseRowDot U h s) ^ 2) lo rows low d := by rfl

@[simp, grind =]
theorem SparseSegTree.searchFrom_node {I R : ℕ} (lo mid hi : ℕ)
    (leftGram : Matrix (Fin R) (Fin R) ℝ) (left right : SparseSegTree I R)
    (U : Matrix (Fin I) (Fin R) ℝ) (h : Fin R → ℝ) (C low d : ℝ) :
    (SparseSegTree.node lo mid hi leftGram left right).searchFrom U h C low d =
      let cutoff := low + branchThreshold h C leftGram (Matrix.of 1)
      if d < cutoff then left.searchFrom U h C low d
      else right.searchFrom U h C cutoff d := by rfl

/-- For any sparse-valid tree `t`, `t.searchFrom` returns an index strictly below `t.hi`. -/
theorem SparseSegTree.searchFrom_lt_hi {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    {t : SparseSegTree I R} (ht : t.IsSparseValid U) (h : Fin R → ℝ) (C low d : ℝ) :
    t.searchFrom U h C low d < t.hi := by
  induction ht generalizing low with
  | @leaf lo hi rows hlo _ _ hrows =>
    rw [SparseSegTree.searchFrom_leaf, SparseSegTree.leaf_hi, hrows]
    exact sparseScanAux_lt_hi _ hlo (sparseLeafRows U lo hi)
      (fun s hs ↦ ((mem_sparseLeafRows U lo hi s).mp hs).2.1) low d
  | @node lo mid hi leftGram left right _ h2 _ _ hl1 _ hr1 _ _ _ ihl ihr =>
    rw [SparseSegTree.searchFrom_node, SparseSegTree.node_hi]
    dsimp only; split_ifs
    · exact lt_trans (hl1 ▸ ihl low) h2
    · exact hr1 ▸ ihr _

/-- Query normalizing constant `C` computed from cached `srs.rootGram` when `1 < L` or by
summing `(sparseRowDot srs.U h s) ^ 2` over cached leaf `rows` when `rootGram = none`. -/
noncomputable def sparseSamplerC {I R : ℕ} (srs : SparseRowSampler I R)
    (h : Fin R → ℝ) : ℝ :=
  match srs.rootGram, srs.tree with
  | some G, _ => genInner (Matrix.vecMulVec h h) G (Matrix.of 1)
  | none, .leaf _ _ rows => (rows.map fun s ↦ (sparseRowDot srs.U h s) ^ 2).sum
  | none, .node _ _ _ _ _ _ => 0

private theorem sparseSamplerC_eq_rowNormConst {I R : ℕ} (srs : SparseRowSampler I R)
    (h : Fin R → ℝ) : sparseSamplerC srs h = rowNormConst h srs.U (Matrix.of 1) := by
  rcases hrg : srs.rootGram with _ | G
  · have hic0 : srs.tree.internalCount = 0 := srs.rootGram_none_iff.mp hrg
    rcases htree : srs.tree with ⟨lo, hi, rows⟩ | ⟨lo, mid, hi, leftGram, l, r⟩
    · have hv := srs.valid
      have hlo := srs.root_lo
      have hhi := srs.root_hi
      rw [htree] at hv hlo hhi
      simp only [SparseSegTree.leaf_lo] at hlo
      simp only [SparseSegTree.leaf_hi] at hhi
      cases hv with
      | leaf _ _ _ hrows =>
        rw [sparseSamplerC, hrg, htree, hrows, hlo, hhi]
        dsimp only
        rw [sparseLeafRows_list_sum_eq_sum_filter (sparseLeafRows_nodup srs.U 0 I),
          rowNormConst_eq_sum_rowQuadWeight]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hmem : s ∈ sparseLeafRows srs.U 0 I
        · rw [ite_eq_left hmem, rowQuadWeight_allOnes_eq_sparseRowDot_sq]
        · have hz : rowNnz srs.U s = 0 := by
            by_contra hnz
            exact hmem ((mem_sparseLeafRows srs.U 0 I s).mpr
              ⟨Nat.zero_le _, s.2, Nat.pos_of_ne_zero hnz⟩)
          rw [ite_eq_right hmem, rowQuadWeight_eq_zero_of_rowNnz_eq_zero _ _ _ hz]
    · rw [htree, SparseSegTree.node_internalCount] at hic0
      omega
  · rw [sparseSamplerC, hrg, srs.rootGram_eq_transpose_mul_self hrg, rowNormConst_def]

/-- Draws a row index in `Fin I` from `srs : SparseRowSampler I R` given `h` and `d ∈ [0, 1)`.
Reads `rootGram` when cached (`1 < L`), or sums `(sparseRowDot U h s)^2` over cached leaf `rows`
in scratch when `rootGram = none` (`L = 1`, zero cached Gram matrices). -/
noncomputable def sparseQuerySample {I R : ℕ} (srs : SparseRowSampler I R)
    (h : Fin R → ℝ) (d : ℝ) : Fin I :=
  ⟨srs.tree.searchFrom srs.U h (sparseSamplerC srs h) 0 d,
    lt_of_lt_of_eq (SparseSegTree.searchFrom_lt_hi srs.U srs.valid h _ 0 d) srs.root_hi⟩

/-- Definitional coordinate expansion of `sparseQuerySample`. -/
theorem sparseQuerySample_def {I R : ℕ} (srs : SparseRowSampler I R)
    (h : Fin R → ℝ) (d : ℝ) :
    (sparseQuerySample srs h d).1 =
      srs.tree.searchFrom srs.U h (sparseSamplerC srs h) 0 d := by rfl

private theorem sparseLeafRows_sum_rowDist {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (h : Fin R → ℝ) {lo hi : ℕ} (hle : lo ≤ hi) :
    ((sparseLeafRows U lo hi).map (rowDist h U (Matrix.of 1))).sum =
      prefixSum (rowDist h U (Matrix.of 1)) hi - prefixSum (rowDist h U (Matrix.of 1)) lo := by
  classical
  set q := rowDist h U (Matrix.of 1)
  rw [sparseLeafRows_list_sum_eq_sum_filter (sparseLeafRows_nodup U lo hi), prefixSum_sub_eq q hle]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hmem : s ∈ sparseLeafRows U lo hi
  · have hm := (mem_sparseLeafRows U lo hi s).mp hmem
    simp [hmem, hm.1, hm.2.1]
  · simp only [hmem, ↓reduceIte]
    by_cases h1 : lo ≤ s.1 ∧ s.1 < hi
    · have hnot : ¬ (0 < rowNnz U s) := fun hp ↦
        hmem ((mem_sparseLeafRows U lo hi s).mpr ⟨h1.1, h1.2, hp⟩)
      have hz : rowNnz U s = 0 := by omega
      simp [h1, q, rowDist_eq_zero_of_rowNnz_eq_zero h U (Matrix.of 1) hz]
    · rw [ite_eq_right h1]

private theorem sparseLeafRows_pref_sum_rowDist {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (h : Fin R → ℝ) {lo hi : ℕ} {pref suff : List (Fin I)} {r : Fin I}
    (hsplit : sparseLeafRows U lo hi = pref ++ r :: suff) :
    (pref.map (rowDist h U (Matrix.of 1))).sum =
      prefixSum (rowDist h U (Matrix.of 1)) r.1 - prefixSum (rowDist h U (Matrix.of 1)) lo := by
  classical
  set q := rowDist h U (Matrix.of 1)
  have hnd_all := sparseLeafRows_nodup U lo hi
  rw [hsplit] at hnd_all
  have hnd_pref : pref.Nodup := (List.nodup_append.mp hnd_all).1
  have hr_mem : r ∈ sparseLeafRows U lo hi := by simp [hsplit]
  have hr_bounds := (mem_sparseLeafRows U lo hi r).mp hr_mem
  have hpw := sparseLeafRows_pairwise_lt U lo hi
  rw [hsplit] at hpw
  obtain ⟨_, hcons, hcross⟩ := List.pairwise_append.mp hpw
  obtain ⟨hsuff, _⟩ := List.pairwise_cons.mp hcons
  rw [sparseLeafRows_list_sum_eq_sum_filter hnd_pref, prefixSum_sub_eq q hr_bounds.1]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hsp : s ∈ pref
  · have hslt : s.1 < r.1 := Fin.lt_def.mp (hcross s hsp r (List.mem_cons_self ..))
    have hs_all : s ∈ sparseLeafRows U lo hi := by simp [hsplit, hsp]
    have hlo_s := ((mem_sparseLeafRows U lo hi s).mp hs_all).1
    simp [hsp, hlo_s, hslt]
  · simp only [hsp, ↓reduceIte]
    by_cases h1 : lo ≤ s.1 ∧ s.1 < r.1
    · have hslt : s < r := Fin.lt_def.mpr h1.2
      have hs_not_all : s ∉ sparseLeafRows U lo hi := by
        rw [hsplit, List.mem_append, List.mem_cons]
        rintro (hp | rfl | hs)
        · exact hsp hp
        · exact lt_irrefl _ hslt
        · exact lt_asymm hslt (hsuff s hs)
      have hshi : s.1 < hi := lt_trans h1.2 hr_bounds.2.1
      have hz : rowNnz U s = 0 := by
        by_contra hnz
        exact hs_not_all ((mem_sparseLeafRows U lo hi s).mpr ⟨h1.1, hshi, Nat.pos_of_ne_zero hnz⟩)
      simp [h1, q, rowDist_eq_zero_of_rowNnz_eq_zero h U (Matrix.of 1) hz]
    · rw [ite_eq_right h1]

private theorem sparseSearchStep_invariant {I R : ℕ} {U : Matrix (Fin I) (Fin R) ℝ}
    {lo mid hi : ℕ} {leftGram : Matrix (Fin R) (Fin R) ℝ} {left right : SparseSegTree I R}
    (ht : (SparseSegTree.node lo mid hi leftGram left right).IsSparseValid U)
    (h : Fin R → ℝ) {low d : ℝ}
    (hlow : low = prefixSum (rowDist h U (Matrix.of 1)) lo)
    (hd : prefixSum (rowDist h U (Matrix.of 1)) lo ≤ d ∧
      d < prefixSum (rowDist h U (Matrix.of 1)) hi) :
    let q := rowDist h U (Matrix.of 1)
    let C := rowNormConst h U (Matrix.of 1)
    let cutoff := low + branchThreshold h C leftGram (Matrix.of 1)
    (d < cutoff →
      low = prefixSum q left.lo ∧ prefixSum q left.lo ≤ d ∧ d < prefixSum q left.hi) ∧
    (¬ (d < cutoff) →
      cutoff = prefixSum q right.lo ∧ prefixSum q right.lo ≤ d ∧ d < prefixSum q right.hi) := by
  cases ht with
  | node h1 _ _ hl0 hl1 hr0 hr1 hlg _ _ =>
    intro q C cutoff
    have hcut : cutoff = prefixSum q mid := by
      dsimp only [cutoff, C]
      rw [hlow, hlg, branchThreshold_segmentGram]
      simp_rw [← rowDist_def]
      rw [← prefixSum_sub_eq q h1.le]
      ring
    refine ⟨fun hlt ↦ ?_, fun hnlt ↦ ?_⟩
    · rw [hl0, hl1]; exact ⟨hlow, hd.1, hcut ▸ hlt⟩
    · rw [hr0, hr1, hcut]; exact ⟨rfl, not_lt.mp (hcut ▸ hnlt), hd.2⟩

/-- Prefix-interval invariant for `SparseSegTree.searchFrom`: if `low = prefixSum q t.lo` and
`prefixSum q t.lo ≤ d < prefixSum q t.hi`, then `s = t.searchFrom U h C low d` satisfies
`t.lo ≤ s < t.hi` and `prefixSum q s ≤ d < prefixSum q (s + 1)`. -/
theorem SparseSegTree.searchFrom_spec {I R : ℕ} {U : Matrix (Fin I) (Fin R) ℝ}
    {t : SparseSegTree I R} (ht : t.IsSparseValid U) (h : Fin R → ℝ) {low d : ℝ}
    (hlow : low = prefixSum (rowDist h U (Matrix.of 1)) t.lo)
    (hd : prefixSum (rowDist h U (Matrix.of 1)) t.lo ≤ d ∧
      d < prefixSum (rowDist h U (Matrix.of 1)) t.hi) :
    let q := rowDist h U (Matrix.of 1)
    let s := t.searchFrom U h (rowNormConst h U (Matrix.of 1)) low d
    t.lo ≤ s ∧ s < t.hi ∧ prefixSum q s ≤ d ∧ d < prefixSum q (s + 1) := by
  induction ht generalizing low with
  | @leaf lo hi rows hlohi _ _ hrows =>
    intro q s
    simp only [SparseSegTree.leaf_lo, SparseSegTree.leaf_hi] at hlow hd ⊢
    set C := rowNormConst h U (Matrix.of 1)
    have hq_eq : (fun x : Fin I ↦ C⁻¹ * (sparseRowDot U h x) ^ 2) = q := by
      ext x; simp [q, rowDist_def, C, rowQuadWeight_allOnes_eq_sparseRowDot_sq]
    have htot : (rows.map q).sum = prefixSum q hi - prefixSum q lo := by
      rw [hrows]; exact sparseLeafRows_sum_rowDist U h hlohi.le
    have hne : rows ≠ [] := by
      intro hemp; rw [hemp, List.map_nil, List.sum_nil] at htot; linarith [hd.1, hd.2]
    have hlt_all : d < low + (rows.map (fun x ↦ C⁻¹ * (sparseRowDot U h x) ^ 2)).sum := by
      rw [hq_eq, htot, hlow]; linarith [hd.2]
    obtain ⟨pref, suff, r, hsplit, hres, hr_lo, hr_hi⟩ :=
      sparseScanAux_spec (fun x ↦ C⁻¹ * (sparseRowDot U h x) ^ 2) lo rows hne (hlow ▸ hd.1) hlt_all
    rw [hq_eq] at hr_lo hr_hi
    have hqr : C⁻¹ * (sparseRowDot U h r) ^ 2 = q r := congrFun hq_eq r
    have hpref : (pref.map q).sum = prefixSum q r.1 - prefixSum q lo :=
      sparseLeafRows_pref_sum_rowDist U h (hrows ▸ hsplit)
    have hr_mem : r ∈ sparseLeafRows U lo hi := by rw [← hrows, hsplit]; simp
    have hr_b := (mem_sparseLeafRows U lo hi r).mp hr_mem
    have hs_eq : s = r.1 := hres
    rw [hs_eq]
    refine ⟨hr_b.1, hr_b.2.1, ?_, ?_⟩
    · linarith
    · rw [prefixSum_succ q r.2, Fin.eta]; linarith
  | @node lo mid hi leftGram left right h1 h2 hhi hl0 hl1 hr0 hr1 hlg hleft hright ihl ihr =>
    intro q s
    rw [SparseSegTree.node_lo] at hlow hd ⊢
    rw [SparseSegTree.node_hi] at hd ⊢
    have hstep := sparseSearchStep_invariant
      (.node h1 h2 hhi hl0 hl1 hr0 hr1 hlg hleft hright) h hlow hd
    dsimp only at hstep
    dsimp only [s]
    rw [SparseSegTree.searchFrom_node]
    dsimp only; split_ifs with hlt
    · obtain ⟨hL1, hL2, hL3⟩ := hstep.1 hlt
      obtain ⟨hA, hB, hC, hD⟩ := ihl hL1 ⟨hL2, hL3⟩
      exact ⟨hl0 ▸ hA, lt_trans (hl1 ▸ hB) h2, hC, hD⟩
    · obtain ⟨hR1, hR2, hR3⟩ := hstep.2 hlt
      obtain ⟨hA, hB, hC, hD⟩ := ihr hR1 ⟨hR2, hR3⟩
      exact ⟨le_trans h1.le (hr0 ▸ hA), hr1 ▸ hB, hC, hD⟩

/-- **Exactness Theorem**: for every `d ∈ Set.Ico (0 : ℝ) 1` and
`0 < rowNormConst h srs.U (Matrix.of 1)`, `sparseQuerySample srs h d` returns the exact same
`Fin I` index as `exactInversionSample srs.hI (rowDist h srs.U (Matrix.of 1)) d`. -/
theorem sparseQuerySample_eq_exactInversionSample {I R : ℕ} (srs : SparseRowSampler I R)
    {h : Fin R → ℝ} (hC : 0 < rowNormConst h srs.U (Matrix.of 1))
    {d : ℝ} (hd : d ∈ Set.Ico (0 : ℝ) 1) :
    sparseQuerySample srs h d =
      exactInversionSample srs.hI (rowDist h srs.U (Matrix.of 1)) d := by
  set q := rowDist h srs.U (Matrix.of 1)
  have hq0 : ∀ s, 0 ≤ q s := rowDist_nonneg allOnes_posSemidef
  have hq1 : ∑ s : Fin I, q s = 1 := sum_rowDist_eq_one hC.ne'
  have hd_tree : prefixSum q srs.tree.lo ≤ d ∧ d < prefixSum q srs.tree.hi := by
    rw [srs.root_lo, srs.root_hi, prefixSum_zero, prefixSum_self, hq1]; exact hd
  obtain ⟨_, _, h1, h2⟩ := srs.tree.searchFrom_spec srs.valid h
    (by rw [srs.root_lo, prefixSum_zero]) hd_tree
  have hq_spec : prefixSum q (sparseQuerySample srs h d).1 ≤ d ∧
      d < prefixSum q ((sparseQuerySample srs h d).1 + 1) := by
    rw [sparseQuerySample_def, sparseSamplerC_eq_rowNormConst]; exact ⟨h1, h2⟩
  exact ((exactInversionSample_eq_iff srs.hI hq0 hq1 hd _).mpr hq_spec).symm

/-- Prefix-interval characterization of `sparseQuerySample srs h d = s` on `d ∈ [0, 1)`. -/
theorem sparseQuerySample_eq_iff {I R : ℕ} (srs : SparseRowSampler I R)
    {h : Fin R → ℝ} (hC : 0 < rowNormConst h srs.U (Matrix.of 1))
    {d : ℝ} (hd : d ∈ Set.Ico (0 : ℝ) 1) (s : Fin I) :
    sparseQuerySample srs h d = s ↔
      prefixSum (rowDist h srs.U (Matrix.of 1)) s.1 ≤ d ∧
      d < prefixSum (rowDist h srs.U (Matrix.of 1)) (s.1 + 1) := by
  rw [sparseQuerySample_eq_exactInversionSample srs hC hd,
    exactInversionSample_eq_iff srs.hI (rowDist_nonneg allOnes_posSemidef)
      (sum_rowDist_eq_one hC.ne') hd]

private lemma measurable_sparseScanAux {I : ℕ} (w : Fin I → ℝ) (fallback : ℕ) :
    ∀ (rows : List (Fin I)) (acc : ℝ),
      Measurable (fun d : ℝ ↦ sparseScanAux w fallback rows acc d)
  | [], _ => measurable_const
  | [_], _ => measurable_const
  | s :: s' :: rest, acc =>
    Measurable.ite measurableSet_Iio measurable_const
      (measurable_sparseScanAux w fallback (s' :: rest) (acc + w s))

private lemma measurable_sparseSearchFrom {I R : ℕ} (t : SparseSegTree I R)
    (U : Matrix (Fin I) (Fin R) ℝ) (h : Fin R → ℝ) (C low : ℝ) :
    Measurable (fun d : ℝ ↦ t.searchFrom U h C low d) := by
  induction t generalizing low with
  | leaf lo _ rows => exact measurable_sparseScanAux _ lo rows low
  | node _ _ _ leftGram left right ihl ihr =>
    exact Measurable.ite measurableSet_Iio (ihl low)
      (ihr (low + branchThreshold h C leftGram (Matrix.of 1)))

/-- Measurability of `sparseQuerySample srs h` as a function of `d : ℝ`. -/
theorem measurable_sparseQuerySample {I R : ℕ} (srs : SparseRowSampler I R) (h : Fin R → ℝ) :
    Measurable (fun d : ℝ ↦ sparseQuerySample srs h d) := by
  have hm := measurable_sparseSearchFrom srs.tree srs.U h (sparseSamplerC srs h) 0
  intro t _
  have hpre : (fun d : ℝ ↦ sparseQuerySample srs h d) ⁻¹' t =
      (fun d : ℝ ↦ srs.tree.searchFrom srs.U h (sparseSamplerC srs h) 0 d) ⁻¹'
        (Fin.val '' t) := by
    ext d; simp only [Set.mem_preimage, Set.mem_image]
    refine ⟨fun hd ↦ ⟨_, hd, (sparseQuerySample_def srs h d)⟩, fun ⟨s, hs, hval⟩ ↦ ?_⟩
    exact (Fin.ext ((sparseQuerySample_def srs h d).trans hval.symm)) ▸ hs
  rw [hpre]; exact hm (Set.toFinite (Fin.val '' t)).measurableSet

/-- Distributional correctness: pushing forward Lebesgue measure on `[0, 1)` under
`sparseQuerySample srs h` yields `(rowDistPMF allOnes_posSemidef hC).toMeasure`. -/
theorem map_volume_Ico_sparseQuerySample {I R : ℕ} (srs : SparseRowSampler I R)
    (h : Fin R → ℝ) (hC : 0 < rowNormConst h srs.U (Matrix.of 1)) :
    (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)).map (fun d ↦ sparseQuerySample srs h d) =
      (rowDistPMF allOnes_posSemidef hC).toMeasure := by
  let rsDense := buildRowSampler srs.U (Matrix.of 1) allOnes_posSemidef srs.hR srs.hI
  have hC' : 0 < rowNormConst h rsDense.U rsDense.Y := by
    rwa [buildRowSampler_U, buildRowSampler_Y]
  have hae : (fun d ↦ sparseQuerySample srs h d)
      =ᵐ[MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)]
      (fun d ↦ rsDense.querySample h d) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with d hd
    rw [sparseQuerySample_eq_exactInversionSample srs hC hd,
      rsDense.querySample_eq_exactInversionSample hC' hd,
      buildRowSampler_U, buildRowSampler_Y]
  rw [MeasureTheory.Measure.map_congr hae, rsDense.map_volume_Ico_querySample h hC']
  congr 1
  ext s
  dsimp only [rsDense]
  rw [rowDistPMF_apply, rowDistPMF_apply, rowDist_def, rowDist_def,
    rowQuadWeight_def, rowQuadWeight_def, rowNormConst_def, rowNormConst_def,
    buildRowSampler_U, buildRowSampler_Y]

end Papers.arxiv_2301_12584
