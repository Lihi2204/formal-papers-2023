module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathleen O'Hara, Dennis Stanton, "Notes for
   Neighborly Partitions", arXiv:2307.06786v1, https://arxiv.org/abs/2307.06786v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06786.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The Reduced Graph `G'_λ` and Another Realization of `sign(λ)` (`arXiv:2307.06786`, §5)

This module formalizes Section 5 of Kathleen O'Hara and Dennis Stanton,
*Notes for Neighborly Partitions* (`arXiv:2307.06786`):
1. **Chain edge deletion rules & Definition 5.1 (`isDeletedChainEdgeIndex`, `reducedGraph`)**.
2. **Example 5.2 (`example5_2Pair`, `example5_2_reducedGraph`)**.
3. **Proposition 5.3 (`reducedGraph_edgeFinset_card`, `sign_eq_neg_one_pow_reducedGraph_edges`)**.
4. **Proposition 5.4 (`\label{sixprop}`, `ReducedCompType`, `sixprop`)**.
-/

public section

namespace Papers.arxiv_2307_06786

open scoped BigOperators

/-! ## §5.1 Chain Edge Deletion Rule -/

/-- **Chain edge deletion predicate (`main.tex:426-432, 448-452, 463-464`)**:
In a subchain of `L` edges `{e_1, …, e_L}` from left to right (`1 ≤ i ≤ L`, 1-indexed):
1. If `L % 3 = 2` (`L = 3m + 2`): delete `{e_3, e_6, …, e_{L-2}}`.
2. If `L % 6 = 1` (`L = 6m + 1`): delete `{e_3, e_6, …, e_{3m}} ∪ {e_{3m+2}, …, e_{6m-1}}`.
3. If `L % 6 = 4` (`L = 6m + 4`): delete `{e_3, e_6, …, e_{3m+3}} ∪ {e_{3m+5}, …, e_{6m+2}}`. -/
@[expose] def isDeletedChainEdgeIndex (L i : ℕ) : Bool :=
  if L % 3 == 2 then decide (1 ≤ i ∧ i ≤ L - 2 ∧ i % 3 = 0)
  else if L % 6 == 1 then
    decide ((1 ≤ i ∧ i ≤ 3 * (L / 6) ∧ i % 3 = 0) ∨ (3 * (L / 6) + 2 ≤ i ∧ i ≤ L - 2 ∧ i % 3 = 2))
  else if L % 6 == 4 then
    decide ((1 ≤ i ∧ i ≤ 3 * (L / 6 + 1) ∧ i % 3 = 0) ∨
      (3 * (L / 6 + 1) + 2 ≤ i ∧ i ≤ L - 2 ∧ i % 3 = 2))
  else false

/-- Every deleted edge index in a subchain of length `L` satisfies `3 ≤ i` and `i + 1 ≤ L`. -/
theorem isDeletedChainEdgeIndex_bounds {L i : ℕ} (h : isDeletedChainEdgeIndex L i = true) :
    3 ≤ i ∧ i + 1 ≤ L := by
  unfold isDeletedChainEdgeIndex at h; split_ifs at h with h1 h2 h3 <;> rw [decide_eq_true_eq] at h
  · rw [beq_iff_eq] at h1; omega
  · rw [beq_iff_eq] at h2; omega
  · rw [beq_iff_eq] at h3; omega

@[simp] theorem isDeletedChainEdgeIndex_zero (L : ℕ) : isDeletedChainEdgeIndex L 0 = false := by
  rcases Bool.eq_false_or_eq_true (isDeletedChainEdgeIndex L 0) with h | h
  · have := isDeletedChainEdgeIndex_bounds h; omega
  · exact h

@[simp] theorem isDeletedChainEdgeIndex_one (L : ℕ) : isDeletedChainEdgeIndex L 1 = false := by
  rcases Bool.eq_false_or_eq_true (isDeletedChainEdgeIndex L 1) with h | h
  · have := isDeletedChainEdgeIndex_bounds h; omega
  · exact h

@[simp] theorem isDeletedChainEdgeIndex_two (L : ℕ) : isDeletedChainEdgeIndex L 2 = false := by
  rcases Bool.eq_false_or_eq_true (isDeletedChainEdgeIndex L 2) with h | h
  · have := isDeletedChainEdgeIndex_bounds h; omega
  · exact h

@[simp] theorem isDeletedChainEdgeIndex_self (L : ℕ) : isDeletedChainEdgeIndex L L = false := by
  rcases Bool.eq_false_or_eq_true (isDeletedChainEdgeIndex L L) with h | h
  · have := isDeletedChainEdgeIndex_bounds h; omega
  · exact h

/-- In any admissible subchain of length `L ≥ 3`, the third edge `e_3` is deleted. -/
theorem isDeletedChainEdgeIndex_three {L : ℕ} (hmod : L % 3 ≠ 0) (hL : 3 ≤ L) :
    isDeletedChainEdgeIndex L 3 = true := by
  unfold isDeletedChainEdgeIndex; split_ifs with h1 h2 h3
  · rw [beq_iff_eq] at h1; rw [decide_eq_true_eq]; omega
  · rw [beq_iff_eq] at h2; rw [decide_eq_true_eq]; left; omega
  · rw [beq_iff_eq] at h3; rw [decide_eq_true_eq]; left; omega
  · rw [beq_iff_eq] at h1 h2 h3; omega

/-- In any admissible subchain of length `L ≥ 3`, at least one of `e_{L-2}` or `e_{L-1}` is
deleted. -/
theorem isDeletedChainEdgeIndex_sub_two_or_sub_one {L : ℕ} (hmod : L % 3 ≠ 0) (hL : 3 ≤ L) :
    isDeletedChainEdgeIndex L (L - 2) = true ∨ isDeletedChainEdgeIndex L (L - 1) = true := by
  unfold isDeletedChainEdgeIndex; split_ifs with h1 h2 h3
  · rw [beq_iff_eq] at h1; left; rw [decide_eq_true_eq]; omega
  · rw [beq_iff_eq] at h2; left; rw [decide_eq_true_eq]; right; omega
  · rw [beq_iff_eq] at h3; by_cases hm : L / 6 = 0
    · right; rw [decide_eq_true_eq]; left; omega
    · left; rw [decide_eq_true_eq]; right; omega
  · rw [beq_iff_eq] at h1 h2 h3; omega

/-- No two consecutive edges `e_i, e_{i+1}` in a subchain are both deleted. -/
theorem not_isDeletedChainEdgeIndex_succ (L i : ℕ) :
    ¬ (isDeletedChainEdgeIndex L i = true ∧ isDeletedChainEdgeIndex L (i + 1) = true) := by
  rintro ⟨h1, h2⟩; unfold isDeletedChainEdgeIndex at h1 h2
  split_ifs at h1 h2 with c1 c2 c3 <;> (rw [decide_eq_true_eq] at h1 h2; omega)

/-- Of any three consecutive edges in an admissible subchain, at least one is deleted. -/
theorem isDeletedChainEdgeIndex_of_three_consecutive {L i : ℕ} (hmod : L % 3 ≠ 0)
    (hi : 1 ≤ i) (hL : i + 2 ≤ L) :
    isDeletedChainEdgeIndex L i = true ∨ isDeletedChainEdgeIndex L (i + 1) = true ∨
      isDeletedChainEdgeIndex L (i + 2) = true := by
  unfold isDeletedChainEdgeIndex; split_ifs with c1 c2 c3
  · rw [beq_iff_eq] at c1; simp only [decide_eq_true_eq]; omega
  · rw [beq_iff_eq] at c2; simp only [decide_eq_true_eq]; omega
  · rw [beq_iff_eq] at c3; simp only [decide_eq_true_eq]; omega
  · rw [beq_iff_eq] at c1 c2 c3; omega

/-- The finite set of 1-based indices `i ∈ [1, L]` of deleted edges in a subchain of length `L`. -/
@[expose] def deletedChainEdges (L : ℕ) : Finset ℕ :=
  (Finset.Icc 1 L).filter fun i ↦ isDeletedChainEdgeIndex L i

@[simp] theorem mem_deletedChainEdges {L i : ℕ} :
    i ∈ deletedChainEdges L ↔ isDeletedChainEdgeIndex L i = true := by
  rw [deletedChainEdges, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by have := isDeletedChainEdgeIndex_bounds h; omega, h⟩⟩

private def deletedEdgeAt (L k : ℕ) : ℕ :=
  if L % 3 == 2 then 3 * (k + 1)
  else if L % 6 == 1 then if k < L / 6 then 3 * (k + 1) else 3 * k + 2
  else if k < L / 6 + 1 then 3 * (k + 1) else 3 * k + 2

private theorem deletedEdgeAt_strictMono (L : ℕ) : StrictMono (deletedEdgeAt L) := by
  intro a b hab; unfold deletedEdgeAt; split_ifs <;> omega

private theorem deletedChainEdges_eq_image (L : ℕ) (hmod : L % 3 ≠ 0) :
    deletedChainEdges L = (Finset.range (L / 3)).image (deletedEdgeAt L) := by
  ext i; rw [mem_deletedChainEdges, Finset.mem_image]; constructor
  · intro hi; unfold isDeletedChainEdgeIndex at hi; split_ifs at hi with c1 c2 c3
    · rw [beq_iff_eq] at c1; rw [decide_eq_true_eq] at hi
      refine ⟨i / 3 - 1, Finset.mem_range.mpr (by omega), ?_⟩
      unfold deletedEdgeAt; simp only [beq_iff_eq, c1, ↓reduceIte]; omega
    · rw [beq_iff_eq] at c2; rw [decide_eq_true_eq] at hi; have hc1 : L % 3 ≠ 2 := by omega
      rcases hi with hi | hi
      · refine ⟨i / 3 - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hlt : i / 3 - 1 < L / 6 := by omega
        unfold deletedEdgeAt; simp only [beq_iff_eq, hc1, c2, hlt, ↓reduceIte]; omega
      · refine ⟨i / 3, Finset.mem_range.mpr (by omega), ?_⟩
        have hlt : ¬ i / 3 < L / 6 := by omega
        unfold deletedEdgeAt; simp only [beq_iff_eq, hc1, c2, hlt, ↓reduceIte]; omega
    · rw [beq_iff_eq] at c3; rw [decide_eq_true_eq] at hi
      have hc1 : L % 3 ≠ 2 := by omega
      have hc2 : L % 6 ≠ 1 := by omega
      rcases hi with hi | hi
      · refine ⟨i / 3 - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hlt : i / 3 - 1 < L / 6 + 1 := by omega
        unfold deletedEdgeAt; simp only [beq_iff_eq, hc1, hc2, hlt, ↓reduceIte]; omega
      · refine ⟨i / 3, Finset.mem_range.mpr (by omega), ?_⟩
        have hlt : ¬ i / 3 < L / 6 + 1 := by omega
        unfold deletedEdgeAt; simp only [beq_iff_eq, hc1, hc2, hlt, ↓reduceIte]; omega
  · rintro ⟨k, hk, rfl⟩; rw [Finset.mem_range] at hk
    unfold isDeletedChainEdgeIndex deletedEdgeAt; split_ifs with c1 c2 c3 c4 c5
    · rw [beq_iff_eq] at c1; rw [decide_eq_true_eq]; omega
    · rw [beq_iff_eq] at c2; rw [decide_eq_true_eq]; left; omega
    · rw [beq_iff_eq] at c2; rw [decide_eq_true_eq]; right; omega
    · rw [beq_iff_eq] at c4; rw [decide_eq_true_eq]; left; omega
    · rw [beq_iff_eq] at c4; rw [decide_eq_true_eq]; right; omega
    · rw [beq_iff_eq] at c1 c2 c4; omega

/-- In any subchain of length `L` with `L % 3 ≠ 0`, `L / 3` edges are deleted. -/
theorem card_deletedChainEdges {L : ℕ} (hmod : L % 3 ≠ 0) :
    (deletedChainEdges L).card = L / 3 := by
  rw [deletedChainEdges_eq_image L hmod,
    Finset.card_image_of_injective _ (deletedEdgeAt_strictMono L).injective, Finset.card_range]

/-- The number of remaining edges in an admissible subchain of length `L` is `L - L / 3`. -/
theorem card_remainingChainEdges {L : ℕ} (hmod : L % 3 ≠ 0) :
    ((Finset.Icc 1 L).filter fun i ↦ !isDeletedChainEdgeIndex L i).card = L - L / 3 := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc 1 L) (fun i ↦ isDeletedChainEdgeIndex L i = true)
  have h2 : ((Finset.Icc 1 L).filter fun i ↦ !isDeletedChainEdgeIndex L i) =
      (Finset.Icc 1 L).filter (fun i ↦ ¬isDeletedChainEdgeIndex L i = true) := by ext i; simp
  rw [h2]; rw [← deletedChainEdges, card_deletedChainEdges hmod, Nat.card_Icc] at hpart; omega

/-! ## §5.2 Local Subchain Coordinates, Definition 5.1 (`reducedGraph`), and Example 5.2 -/

/-- Number of edges in the subchain of `x ↔ x + 1` strictly to the left of `x ↔ x + 1`. -/
@[expose] def leftChainDist (mu1 mu2 : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => if x + 1 ∈ mu2 then 1 else if x ∈ mu1 then leftChainDist mu1 mu2 x + 1 else 0

/-- Auxiliary structural recursion for `rightChainDist`. -/
@[expose] def rightChainDistAux (mu1 mu2 : Finset ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, y =>
    if y ∈ mu2 then 1 else if y + 1 ∈ mu1 then rightChainDistAux mu1 mu2 fuel (y + 1) + 1 else 0

/-- Number of edges in the subchain of `(y - 1) ↔ y` strictly to the right of `(y - 1) ↔ y`. -/
@[expose] def rightChainDist (mu1 mu2 : Finset ℕ) (y : ℕ) : ℕ :=
  rightChainDistAux mu1 mu2 (mu1.sup id + mu2.sup id + 1 - y) y

theorem rightChainDist_eq (mu1 mu2 : Finset ℕ) (y : ℕ) :
    rightChainDist mu1 mu2 y =
      if y ∈ mu2 then 1 else if y + 1 ∈ mu1 then rightChainDist mu1 mu2 (y + 1) + 1 else 0 := by
  unfold rightChainDist; by_cases hy2 : y ∈ mu2
  · have hle : y ≤ mu2.sup id := Finset.le_sup (f := id) hy2
    obtain ⟨k, hk⟩ : ∃ k, mu1.sup id + mu2.sup id + 1 - y = k + 1 :=
      ⟨mu1.sup id + mu2.sup id - y, by omega⟩
    rw [hk, rightChainDistAux]; simp [hy2]
  · by_cases hy1 : y + 1 ∈ mu1
    · have hle : y + 1 ≤ mu1.sup id := Finset.le_sup (f := id) hy1
      have hk : mu1.sup id + mu2.sup id + 1 - y =
          (mu1.sup id + mu2.sup id + 1 - (y + 1)) + 1 := by omega
      rw [hk, rightChainDistAux]
    · cases mu1.sup id + mu2.sup id + 1 - y <;> simp [rightChainDistAux, hy2, hy1]

/-- The 1-based position `i` of the backbone edge `x ↔ x + 1` in its subchain. -/
@[expose] def chainEdgeIndex (mu1 mu2 : Finset ℕ) (x : ℕ) : ℕ := leftChainDist mu1 mu2 x + 1

theorem chainEdgeIndex_def (mu1 mu2 : Finset ℕ) (x : ℕ) :
    chainEdgeIndex mu1 mu2 x = leftChainDist mu1 mu2 x + 1 := rfl

/-- The total edge length `L` of the subchain containing the backbone edge `x ↔ x + 1`. -/
@[expose] def chainEdgeLength (mu1 mu2 : Finset ℕ) (x : ℕ) : ℕ :=
  leftChainDist mu1 mu2 x + 1 + rightChainDist mu1 mu2 (x + 1)

/-- Whether the backbone edge `x ↔ x + 1` is deleted when forming `G'_λ` from `G_λ`. -/
@[expose] def isDeletedBackboneEdge (mu1 mu2 : Finset ℕ) (x : ℕ) : Bool :=
  isDeletedChainEdgeIndex (chainEdgeLength mu1 mu2 x) (chainEdgeIndex mu1 mu2 x)

theorem isDeletedBackboneEdge_def (mu1 mu2 : Finset ℕ) (x : ℕ) :
    isDeletedBackboneEdge mu1 mu2 x =
      isDeletedChainEdgeIndex (chainEdgeLength mu1 mu2 x) (chainEdgeIndex mu1 mu2 x) := rfl

/-- Undeleted backbone adjacency in `G'_λ` (`Definition 5.1, main.tex:434-436`). -/
@[expose] def IsReducedBackboneAdj {mu1 mu2 : Finset ℕ} (u v : GraphVertex mu1 mu2) : Prop :=
  ∃ (x y : {x : ℕ // x ∈ mu1}), u = Sum.inl x ∧ v = Sum.inl y ∧
    ((x.1 + 1 = y.1 ∧ !isDeletedBackboneEdge mu1 mu2 x.1) ∨
     (y.1 + 1 = x.1 ∧ !isDeletedBackboneEdge mu1 mu2 y.1))

instance instDecidableIsReducedBackboneAdj {mu1 mu2 : Finset ℕ} (u v : GraphVertex mu1 mu2) :
    Decidable (IsReducedBackboneAdj u v) :=
  inferInstanceAs (Decidable (∃ (x y : {x : ℕ // x ∈ mu1}), u = Sum.inl x ∧ v = Sum.inl y ∧
    ((x.1 + 1 = y.1 ∧ !isDeletedBackboneEdge mu1 mu2 x.1) ∨
     (y.1 + 1 = x.1 ∧ !isDeletedBackboneEdge mu1 mu2 y.1))))

/-- **Definition 5.1 (`main.tex:434-436`)**: The reduced graph `G'_λ` obtained from `G_λ` by
deleting the designated backbone edges in each subchain while preserving all hanging edges. -/
@[expose] def reducedGraph (p : NeighborlyPair) : SimpleGraph (GraphVertex p.mu1 p.mu2) where
  Adj u v := IsReducedBackboneAdj u v ∨ IsHangingAdj u v
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨x, y, rfl, rfl, hxy⟩ | (⟨x, y, rfl, rfl, hxy⟩ | ⟨x, y, rfl, rfl, hxy⟩)
    · exact Or.inl ⟨y, x, rfl, rfl, hxy.symm⟩
    · exact Or.inr (Or.inr ⟨y, x, rfl, rfl, hxy.symm⟩)
    · exact Or.inr (Or.inl ⟨y, x, rfl, rfl, hxy.symm⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨x, y, hu, hv, hxy⟩ | (⟨x, y, hu, hv, _⟩ | ⟨x, y, hu, hv, _⟩)
    · cases hu.symm.trans hv; omega
    · exact Sum.inl_ne_inr (hu.symm.trans hv)
    · exact Sum.inr_ne_inl (hu.symm.trans hv)⟩

instance instDecidableRelReducedGraphAdj (p : NeighborlyPair) :
    DecidableRel (reducedGraph p).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (IsReducedBackboneAdj u v ∨ IsHangingAdj u v))

@[simp] theorem reducedGraph_adj (p : NeighborlyPair) (u v : GraphVertex p.mu1 p.mu2) :
    (reducedGraph p).Adj u v ↔ IsReducedBackboneAdj u v ∨ IsHangingAdj u v := by rfl

/-- `G'_λ` is a subgraph of `G_λ`. -/
theorem reducedGraph_le_partitionGraph (p : NeighborlyPair) :
    reducedGraph p ≤ partitionGraph p.mu1 p.mu2 := by
  intro u v h; rcases h with ⟨x, y, rfl, rfl, ⟨h1, _⟩ | ⟨h2, _⟩⟩ | h
  · exact Or.inl ⟨x, y, rfl, rfl, Or.inl h1⟩
  · exact Or.inl ⟨x, y, rfl, rfl, Or.inr h2⟩
  · exact Or.inr h

/-- Every hanging edge of `G_λ` is preserved in `G'_λ` (`main.tex:464`). -/
theorem hanging_adj_reducedGraph (p : NeighborlyPair) {u v : GraphVertex p.mu1 p.mu2}
    (h : IsHangingAdj u v) : (reducedGraph p).Adj u v := Or.inr h

/-- Every edge of `G_λ` that is deleted in `G'_λ` is a backbone edge `x ↔ x + 1`. -/
theorem deleted_edge_isBackboneAdj (p : NeighborlyPair) {u v : GraphVertex p.mu1 p.mu2}
    (hG : (partitionGraph p.mu1 p.mu2).Adj u v) (hnot : ¬(reducedGraph p).Adj u v) :
    IsBackboneAdj u v := hG.elim id fun hH ↦ False.elim (hnot (Or.inr hH))

/-- **Example 5.2 (`main.tex:438-462`)**: `λ = ((1, 2, 3, 4, 5, 6, 7), (1, 3, 6))`. -/
@[expose] def example5_2Pair : NeighborlyPair :=
  ⟨{1, 2, 3, 4, 5, 6, 7}, {1, 3, 6}, by decide, by decide, by decide⟩

/-- **Example 5.2 (`main.tex:438-462`)**: For `λ = ((1, 2, 3, 4, 5, 6, 7), (1, 3, 6))`, `SIG(G_λ)`
is `[1, 4, 5, 2]`, the deleted backbone edges are `2 ↔ 3` and `4 ↔ 5`, and `G'_λ` has `7` edges. -/
theorem example5_2_reducedGraph :
    sigList example5_2Pair.mu1 example5_2Pair.mu2 = [1, 4, 5, 2] ∧
    example5_2Pair.IsAdmissible ∧
    (example5_2Pair.mu1.filter fun x ↦
      x + 1 ∈ example5_2Pair.mu1 ∧ isDeletedBackboneEdge example5_2Pair.mu1 example5_2Pair.mu2 x) =
      {2, 4} ∧
    (reducedGraph example5_2Pair).edgeFinset.card = 7 ∧ example5_2Pair.sign = -1 := by decide

/-- **Literal Section 5 chain edge-deletion rule (`main.tex:429-431`)**:
Matches `main.tex:429-431` verbatim, where item 3 (`n = 6m + 4`) writes
`{e_3, e_6, ..., e_{3m}} ∪ {e_{3m+2}, ..., e_{6m+2}}`. -/
@[expose] def isDeletedChainEdgeIndexLiteral (L i : ℕ) : Bool :=
  if L % 3 == 2 then decide (1 ≤ i ∧ i ≤ L - 2 ∧ i % 3 = 0)
  else if L % 6 == 1 then
    decide ((1 ≤ i ∧ i ≤ 3 * (L / 6) ∧ i % 3 = 0) ∨ (3 * (L / 6) + 2 ≤ i ∧ i ≤ L - 2 ∧ i % 3 = 2))
  else if L % 6 == 4 then
    decide ((1 ≤ i ∧ i ≤ 3 * (L / 6) ∧ i % 3 = 0) ∨ (3 * (L / 6) + 2 ≤ i ∧ i ≤ L - 2 ∧ i % 3 = 2))
  else false

/-- Literal backbone edge-deletion indicator corresponding to `isDeletedChainEdgeIndexLiteral`. -/
@[expose] def isDeletedBackboneEdgeLiteral (mu1 mu2 : Finset ℕ) (x : ℕ) : Bool :=
  isDeletedChainEdgeIndexLiteral (chainEdgeLength mu1 mu2 x) (chainEdgeIndex mu1 mu2 x)

/-- Undeleted backbone adjacency under the literal `main.tex:429-431` deletion rule. -/
@[expose] def IsReducedBackboneAdjLiteral {mu1 mu2 : Finset ℕ} (u v : GraphVertex mu1 mu2) : Prop :=
  ∃ (x y : {x : ℕ // x ∈ mu1}), u = Sum.inl x ∧ v = Sum.inl y ∧
    ((x.1 + 1 = y.1 ∧ !isDeletedBackboneEdgeLiteral mu1 mu2 x.1) ∨
     (y.1 + 1 = x.1 ∧ !isDeletedBackboneEdgeLiteral mu1 mu2 y.1))

instance instDecidableIsReducedBackboneAdjLiteral {mu1 mu2 : Finset ℕ}
    (u v : GraphVertex mu1 mu2) : Decidable (IsReducedBackboneAdjLiteral u v) :=
  inferInstanceAs (Decidable (∃ (x y : {x : ℕ // x ∈ mu1}), u = Sum.inl x ∧ v = Sum.inl y ∧
    ((x.1 + 1 = y.1 ∧ !isDeletedBackboneEdgeLiteral mu1 mu2 x.1) ∨
     (y.1 + 1 = x.1 ∧ !isDeletedBackboneEdgeLiteral mu1 mu2 y.1))))

/-- Reduced graph formed by applying the literal `main.tex:429-431` deletion rule to `G_λ`. -/
@[expose] def reducedGraphLiteral (p : NeighborlyPair) : SimpleGraph (GraphVertex p.mu1 p.mu2) where
  Adj u v := IsReducedBackboneAdjLiteral u v ∨ IsHangingAdj u v
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨x, y, rfl, rfl, hxy⟩ | (⟨x, y, rfl, rfl, hxy⟩ | ⟨x, y, rfl, rfl, hxy⟩)
    · exact Or.inl ⟨y, x, rfl, rfl, hxy.symm⟩
    · exact Or.inr (Or.inr ⟨y, x, rfl, rfl, hxy.symm⟩)
    · exact Or.inr (Or.inl ⟨y, x, rfl, rfl, hxy.symm⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨x, y, hu, hv, _⟩ | (⟨x, y, hu, hv, _⟩ | ⟨x, y, hu, hv, _⟩)
    · cases hu.symm.trans hv; omega
    · exact Sum.inl_ne_inr (hu.symm.trans hv)
    · exact Sum.inr_ne_inl (hu.symm.trans hv)⟩

instance instDecidableRelReducedGraphLiteralAdj (p : NeighborlyPair) :
    DecidableRel (reducedGraphLiteral p).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (IsReducedBackboneAdjLiteral u v ∨ IsHangingAdj u v))

/-- **Counterexample to Literal Section 5 `n = 6m + 4` Deletion Rule (`main.tex:431`)**:
For `m = 0` (`L = 4`), `isDeletedChainEdgeIndexLiteral 4` deletes `e_2` and preserves `e_3`
(contradicting `main.tex:463`), whereas `isDeletedChainEdgeIndex 4` deletes `e_3` and preserves
`e_2`. Consequently:
1. On `example5_2Pair` (`((1, 2, 3, 4, 5, 6, 7), (1, 3, 6))`), the literal rule deletes backbone
   edges `{1, 4}` (`1 ↔ 2` and `4 ↔ 5`) instead of `{2, 4}` (`2 ↔ 3` and `4 ↔ 5`), contradicting
   Example 5.2 (`main.tex:448-449`).
2. On the admissible neighborly partition `p = ((1, 2, 3), (1, 3))`, the literal reduced graph
   deletes `1 ↔ 2`, leaving first component `1 ↔ 1` while vertex `2` remains (`2 < 3`),
   contradicting Proof of Proposition 4.2 Case 1 (`main.tex:509`).
3. On the admissible neighborly partition `q = ((1, 2, 3, 4, 5), ∅)`, the literal reduced graph
   deletes `2 ↔ 3`, leaving first component `1 ↔ 2` while vertex `3` remains (`3 < 4`),
   contradicting Proof of Proposition 4.2 Case 2 (`main.tex:511`). -/
theorem literal_chain_deletion_6m4_counterexample :
    (isDeletedChainEdgeIndexLiteral 4 2 = true ∧ isDeletedChainEdgeIndexLiteral 4 3 = false) ∧
    (isDeletedChainEdgeIndex 4 2 = false ∧ isDeletedChainEdgeIndex 4 3 = true) ∧
    (example5_2Pair.mu1.filter fun x ↦
      x + 1 ∈ example5_2Pair.mu1 ∧
        isDeletedBackboneEdgeLiteral example5_2Pair.mu1 example5_2Pair.mu2 x) = {1, 4} ∧
    (∃ p : NeighborlyPair, p.IsAdmissible ∧
      p.mu1 = {1, 2, 3} ∧ p.mu2 = {1, 3} ∧
      isDeletedBackboneEdgeLiteral p.mu1 p.mu2 1 = true ∧
      ∀ h1 : 1 ∈ p.mu1, ∀ v : GraphVertex p.mu1 p.mu2,
        (reducedGraphLiteral p).Adj (Sum.inl ⟨1, h1⟩) v →
          ∃ h1' : 1 ∈ p.mu2, v = Sum.inr ⟨1, h1'⟩) ∧
    (∃ q : NeighborlyPair, q.IsAdmissible ∧
      q.mu1 = {1, 2, 3, 4, 5} ∧ q.mu2 = ∅ ∧
      isDeletedBackboneEdgeLiteral q.mu1 q.mu2 2 = true ∧
      ∀ h2 : 2 ∈ q.mu1, ∀ v : GraphVertex q.mu1 q.mu2,
        (reducedGraphLiteral q).Adj (Sum.inl ⟨2, h2⟩) v →
          ∃ h1 : 1 ∈ q.mu1, v = Sum.inl ⟨1, h1⟩) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · refine ⟨⟨{1, 2, 3}, {1, 3}, by decide, by decide, by decide⟩, by decide, rfl, rfl,
      by decide, ?_⟩
    decide
  · refine ⟨⟨{1, 2, 3, 4, 5}, ∅, by decide, by decide, by decide⟩, by decide, rfl, rfl,
      by decide, ?_⟩
    decide

/-! ## §5.3 Subchain Decomposition of Runs and Proposition 5.3 -/

/-- Two strictly increasing lists of natural numbers with the same elements are equal. -/
theorem eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact False.elim (List.not_mem_nil ((hmem b).mpr List.mem_cons_self))
  | cons a as ih =>
    cases l₂ with
    | nil => exact False.elim (List.not_mem_nil ((hmem a).mp List.mem_cons_self))
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with h | ha
        · exact h
        · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with h | hb
          · exact h.symm
          · have := h₂.1 a ha; have := h₁.1 b hb; omega
      rw [← hab] at h₂ hmem ⊢; congr 1; apply ih h₁.2 h₂.2; intro x
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | hx'
        · exact False.elim (Nat.lt_irrefl x (h₁.1 x hx))
        · exact hx'
      · rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | hx'
        · exact False.elim (Nat.lt_irrefl x (h₂.1 x hx))
        · exact hx'

theorem sortedList_def (s : Finset ℕ) :
    sortedList s = (List.range (s.sup id + 1)).filter (· ∈ s) := rfl
@[simp] theorem extendRun_nil (k cur : ℕ) : extendRun k cur [] = [(k, cur)] := rfl
@[simp] theorem extendRun_cons (k cur x : ℕ) (xs : List ℕ) :
    extendRun k cur (x :: xs) =
      if x = cur + 1 then extendRun k x xs else (k, cur) :: extendRun x x xs := rfl
@[simp] theorem runsOfSorted_nil : runsOfSorted [] = [] := rfl
@[simp] theorem runsOfSorted_cons (x : ℕ) (xs : List ℕ) :
    runsOfSorted (x :: xs) = extendRun x x xs := rfl
theorem mu2InRun_def (mu2 : Finset ℕ) (k n : ℕ) :
    mu2InRun mu2 k n = (List.range' k (n + 1 - k)).filter (· ∈ mu2) := rfl
theorem sigList_def (mu1 mu2 : Finset ℕ) :
    sigList mu1 mu2 = (runsOf mu1).flatMap fun c ↦ sigChainList c.1 c.2 (mu2InRun mu2 c.1 c.2) :=
  rfl
theorem countOneModThree_def (mu1 mu2 : Finset ℕ) :
    countOneModThree mu1 mu2 = (sigList mu1 mu2).countP fun x ↦ x % 3 == 1 := rfl
theorem sortedList_pairwise_lt (s : Finset ℕ) : (sortedList s).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range
theorem mu2InRun_pairwise_lt (mu2 : Finset ℕ) (k n : ℕ) :
    (mu2InRun mu2 k n).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range'

@[simp] theorem mem_mu2InRun {mu2 : Finset ℕ} {k n x : ℕ} (hkn : k ≤ n) :
    x ∈ mu2InRun mu2 k n ↔ (k ≤ x ∧ x ≤ n) ∧ x ∈ mu2 := by
  rw [mu2InRun_def, List.mem_filter, List.mem_range', decide_eq_true_eq]
  exact ⟨fun ⟨⟨i, _, _⟩, hx⟩ ↦ ⟨⟨by omega, by omega⟩, hx⟩,
    fun ⟨⟨_, _⟩, hx⟩ ↦ ⟨⟨x - k, by omega, by omega⟩, hx⟩⟩

private theorem extendRun_props (k cur : ℕ) (xs : List ℕ)
    (hk : k ≤ cur) (hxs : xs.Pairwise (· < ·)) (hgt : ∀ x ∈ xs, cur < x) :
    (∀ c ∈ extendRun k cur xs, k ≤ c.1 ∧ c.1 ≤ c.2) ∧
    (extendRun k cur xs).Pairwise (fun c1 c2 ↦ c1.2 + 1 < c2.1) ∧
    (∀ x, (∃ c ∈ extendRun k cur xs, c.1 ≤ x ∧ x ≤ c.2) ↔ (k ≤ x ∧ x ≤ cur) ∨ x ∈ xs) := by
  induction xs generalizing k cur with
  | nil =>
    refine ⟨?_, by simp, fun x ↦ by simp⟩
    simp only [extendRun_nil, List.mem_singleton, forall_eq]; exact ⟨le_rfl, hk⟩
  | cons y ys ih =>
    rw [List.pairwise_cons] at hxs; have hcury : cur < y := hgt y List.mem_cons_self
    rw [extendRun_cons]; split_ifs with hy
    · subst hy; obtain ⟨h1, h2, h3⟩ := ih k (cur + 1) (by omega) hxs.2 (fun z hz ↦ hxs.1 z hz)
      refine ⟨h1, h2, fun x ↦ (h3 x).trans ?_⟩; rw [List.mem_cons]
      exact ⟨fun h ↦ h.elim (fun h ↦ if hxc : x = cur + 1 then Or.inr (Or.inl hxc)
        else Or.inl ⟨h.1, by omega⟩) (Or.inr ∘ Or.inr),
        fun h ↦ h.elim (fun h ↦ Or.inl ⟨h.1, by omega⟩)
          (fun h ↦ h.elim (fun _ ↦ Or.inl ⟨by omega, by omega⟩) Or.inr)⟩
    · obtain ⟨h1, h2, h3⟩ := ih y y le_rfl hxs.2 (fun z hz ↦ hxs.1 z hz)
      refine ⟨fun c hc ↦ ?_, ?_, fun x ↦ ?_⟩
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨le_rfl, hk⟩
        · obtain ⟨hyc, hcc⟩ := h1 c hc; exact ⟨by omega, hcc⟩
      · rw [List.pairwise_cons]; exact ⟨fun c hc ↦ by have := (h1 c hc).1; omega, h2⟩
      · simp only [List.mem_cons, exists_eq_or_imp, h3 x]
        exact ⟨fun h ↦ h.elim Or.inl (fun h ↦ h.elim (fun _ ↦ Or.inr (Or.inl (by omega)))
          (Or.inr ∘ Or.inr)),
          fun h ↦ h.elim Or.inl (fun h ↦ h.elim (fun _ ↦ Or.inr (Or.inl ⟨by omega, by omega⟩))
            (Or.inr ∘ Or.inr))⟩

private theorem runsOf_props (mu1 : Finset ℕ) :
    (∀ c ∈ runsOf mu1, c.1 ≤ c.2) ∧ (runsOf mu1).Pairwise (fun c1 c2 ↦ c1.2 + 1 < c2.1) ∧
    (∀ x, (∃ c ∈ runsOf mu1, c.1 ≤ x ∧ x ≤ c.2) ↔ x ∈ mu1) := by
  rw [runsOf_def]; have hsort := sortedList_pairwise_lt mu1
  cases h : sortedList mu1 with
  | nil =>
    rw [runsOfSorted_nil]; exact ⟨by simp, List.Pairwise.nil, fun x ↦ ⟨by simp,
      fun hx ↦ False.elim (List.not_mem_nil (h ▸ mem_sortedList.mpr hx))⟩⟩
  | cons a as =>
    rw [runsOfSorted_cons]; rw [h, List.pairwise_cons] at hsort
    obtain ⟨h1, h2, h3⟩ := extendRun_props a a as le_rfl hsort.2 hsort.1
    refine ⟨fun c hc ↦ (h1 c hc).2, h2, fun x ↦ (h3 x).trans ?_⟩
    rw [← mem_sortedList, h, List.mem_cons]
    exact ⟨fun hx ↦ hx.elim (fun _ ↦ Or.inl (by omega)) Or.inr,
      fun hx ↦ hx.elim (fun _ ↦ Or.inl (by omega)) Or.inr⟩

theorem mem_runsOf_le {mu1 : Finset ℕ} {c : ℕ × ℕ} (hc : c ∈ runsOf mu1) : c.1 ≤ c.2 :=
  (runsOf_props mu1).1 c hc
theorem runsOf_pairwise_lt (mu1 : Finset ℕ) :
    (runsOf mu1).Pairwise (fun c1 c2 ↦ c1.2 + 1 < c2.1) := (runsOf_props mu1).2.1
theorem mem_mu1_iff_exists_run {mu1 : Finset ℕ} {x : ℕ} :
    x ∈ mu1 ↔ ∃ c ∈ runsOf mu1, c.1 ≤ x ∧ x ≤ c.2 := ((runsOf_props mu1).2.2 x).symm
theorem mem_runsOf_mem_mu1 {mu1 : Finset ℕ} {c : ℕ × ℕ} (hc : c ∈ runsOf mu1)
    {x : ℕ} (hx1 : c.1 ≤ x) (hx2 : x ≤ c.2) : x ∈ mu1 :=
  mem_mu1_iff_exists_run.mpr ⟨c, hc, hx1, hx2⟩

private theorem pairwise_rel_of_mem {α : Type*} {R : α → α → Prop} {l : List α}
    (hp : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : R a b ∨ R b a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    exacts [False.elim (hne rfl), Or.inl (hp.1 b hb'), Or.inr (hp.1 a ha'), ih hp.2 ha' hb']

theorem mem_runsOf_pred_notMem {mu1 : Finset ℕ} (h0 : 0 ∉ mu1) {c : ℕ × ℕ}
    (hc : c ∈ runsOf mu1) : c.1 - 1 ∉ mu1 := by
  intro hmem; have hle := mem_runsOf_le hc
  have hpos : 0 < c.1 := Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ mem_runsOf_mem_mu1 hc le_rfl hle)
  obtain ⟨c', hc', h1, h2⟩ := mem_mu1_iff_exists_run.mp hmem; have hle' := mem_runsOf_le hc'
  by_cases hcc : c = c'
  · subst hcc; omega
  · rcases pairwise_rel_of_mem (runsOf_pairwise_lt mu1) hc hc' hcc with hlt | hgt <;> omega

theorem mem_runsOf_succ_notMem {mu1 : Finset ℕ} {c : ℕ × ℕ} (hc : c ∈ runsOf mu1) :
    c.2 + 1 ∉ mu1 := by
  intro hmem; have hle := mem_runsOf_le hc
  obtain ⟨c', hc', h1, h2⟩ := mem_mu1_iff_exists_run.mp hmem; have hle' := mem_runsOf_le hc'
  by_cases hcc : c = c'
  · subst hcc; omega
  · rcases pairwise_rel_of_mem (runsOf_pairwise_lt mu1) hc hc' hcc with hlt | hgt <;> omega

private theorem leftChainDist_add_of_no_mu2 (mu1 mu2 : Finset ℕ) {a : ℕ} (ha : 1 ≤ a) :
    ∀ d : ℕ, (∀ z, a ≤ z ∧ z < a + d → z ∈ mu1) → (∀ z, a < z ∧ z ≤ a + d → z ∉ mu2) →
      leftChainDist mu1 mu2 (a + d) = d + leftChainDist mu1 mu2 a
  | 0, _, _ => by simp
  | d + 1, h1, h2 => by
    have hnot2 : a + d + 1 ∉ mu2 := h2 (a + d + 1) ⟨by omega, by omega⟩
    have hmem1 : a + d ∈ mu1 := h1 (a + d) ⟨by omega, by omega⟩
    have ih := leftChainDist_add_of_no_mu2 mu1 mu2 ha d
      (fun z hz ↦ h1 z ⟨hz.1, by omega⟩) (fun z hz ↦ h2 z ⟨hz.1, by omega⟩)
    rw [← Nat.add_assoc, leftChainDist]; simp only [hnot2, hmem1, ↓reduceIte, ih]; omega

private theorem rightChainDist_sub_of_no_mu2 (mu1 mu2 : Finset ℕ) (b : ℕ) :
    ∀ d : ℕ, d ≤ b → (∀ z, b - d < z ∧ z ≤ b → z ∈ mu1) → (∀ z, b - d ≤ z ∧ z < b → z ∉ mu2) →
      rightChainDist mu1 mu2 (b - d) = d + rightChainDist mu1 mu2 b
  | 0, _, _, _ => by simp
  | d + 1, hle, h1, h2 => by
    have hnot2 : b - (d + 1) ∉ mu2 := h2 (b - (d + 1)) ⟨le_rfl, by omega⟩
    have hmem1 : b - d ∈ mu1 := h1 (b - d) ⟨by omega, by omega⟩
    have hsub : b - (d + 1) + 1 = b - d := by omega
    have ih := rightChainDist_sub_of_no_mu2 mu1 mu2 b d (by omega)
      (fun z hz ↦ h1 z ⟨by omega, hz.2⟩) (fun z hz ↦ h2 z ⟨by omega, hz.2⟩)
    rw [rightChainDist_eq, hsub]; simp only [hnot2, hmem1, ↓reduceIte, ih]; omega

private theorem subchain_interval_coords (mu1 mu2 : Finset ℕ) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (h1 : ∀ z, a ≤ z ∧ z ≤ b → z ∈ mu1)
    (h2 : ∀ z, a < z ∧ z < b → z ∉ mu2) {x : ℕ} (hx : x ∈ Finset.Ico a b) :
    chainEdgeIndex mu1 mu2 x = (x - a) + (leftChainDist mu1 mu2 a + 1) ∧
    chainEdgeLength mu1 mu2 x = (b - a) + leftChainDist mu1 mu2 a + rightChainDist mu1 mu2 b := by
  rw [Finset.mem_Ico] at hx
  have hleft := leftChainDist_add_of_no_mu2 mu1 mu2 ha (x - a)
    (fun z hz ↦ h1 z ⟨hz.1, by omega⟩) (fun z hz ↦ h2 z ⟨hz.1, by omega⟩)
  have hright := rightChainDist_sub_of_no_mu2 mu1 mu2 b (b - (x + 1)) (by omega)
    (fun z hz ↦ h1 z ⟨by omega, hz.2⟩) (fun z hz ↦ h2 z ⟨by omega, hz.2⟩)
  have hxa : a + (x - a) = x := by omega
  have hxb : b - (b - (x + 1)) = x + 1 := by omega
  rw [hxa] at hleft; rw [hxb] at hright; unfold chainEdgeIndex chainEdgeLength; omega

private theorem card_subchain_interval_filter (mu1 mu2 : Finset ℕ) {a b ld rd : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (h1 : ∀ z, a ≤ z ∧ z ≤ b → z ∈ mu1)
    (h2 : ∀ z, a < z ∧ z < b → z ∉ mu2) (hld : ld ≤ 1) (hrd : rd ≤ 1)
    (hcoords : a < b → leftChainDist mu1 mu2 a = ld ∧ rightChainDist mu1 mu2 b = rd)
    (hmod : ((b - a) + ld + rd) % 3 ≠ 0) :
    ((Finset.Ico a b).filter fun x ↦ !isDeletedBackboneEdge mu1 mu2 x).card + ld + rd =
    let L := (b - a) + ld + rd; L - L / 3 := by
  set L := (b - a) + ld + rd
  have hdel_eq : ((Finset.Ico a b).filter fun x ↦ isDeletedBackboneEdge mu1 mu2 x).image
      (fun x ↦ (x - a) + (ld + 1)) = deletedChainEdges L := by
    ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico, mem_deletedChainEdges]
    constructor
    · rintro ⟨x, ⟨⟨hax, hxb⟩, hdel⟩, rfl⟩; obtain ⟨hld_eq, hrd_eq⟩ := hcoords (by omega)
      obtain ⟨hi, hL⟩ := subchain_interval_coords mu1 mu2 ha hab h1 h2
        (Finset.mem_Ico.mpr ⟨hax, hxb⟩)
      dsimp [isDeletedBackboneEdge] at hdel; rwa [hi, hL, hld_eq, hrd_eq] at hdel
    · intro hi; have hbds := isDeletedChainEdgeIndex_bounds hi
      obtain ⟨hld_eq, hrd_eq⟩ := hcoords (by omega)
      refine ⟨a + (i - (ld + 1)), ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      obtain ⟨hidx, hL⟩ := subchain_interval_coords mu1 mu2 ha hab h1 h2
        (x := a + (i - (ld + 1))) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      dsimp [isDeletedBackboneEdge]; have hidx' : a + (i - (ld + 1)) - a + (ld + 1) = i := by omega
      rw [hidx, hL, hld_eq, hrd_eq, hidx']; exact hi
  have hdel_card : ((Finset.Ico a b).filter fun x ↦ isDeletedBackboneEdge mu1 mu2 x).card =
      L / 3 := by
    rw [← card_deletedChainEdges hmod, ← hdel_eq, Finset.card_image_of_injOn]
    intro x hx y hy hxy; simp only [Finset.coe_filter, Finset.mem_Ico] at hx hy
    have := hx.1.1; have := hy.1.1; dsimp at hxy; omega
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.Ico a b) (fun x ↦ isDeletedBackboneEdge mu1 mu2 x = true)
  have h2 : ((Finset.Ico a b).filter fun x ↦ !isDeletedBackboneEdge mu1 mu2 x) =
      (Finset.Ico a b).filter (fun x ↦ ¬isDeletedBackboneEdge mu1 mu2 x = true) := by ext x; simp
  rw [h2]; rw [Nat.card_Ico] at hpart; dsimp only; omega

theorem leftChainDist_succ (mu1 mu2 : Finset ℕ) (x : ℕ) :
    leftChainDist mu1 mu2 (x + 1) =
      if x + 1 ∈ mu2 then 1 else if x ∈ mu1 then leftChainDist mu1 mu2 x + 1 else 0 := rfl

theorem chainEdgeLength_def (mu1 mu2 : Finset ℕ) (x : ℕ) :
    chainEdgeLength mu1 mu2 x = leftChainDist mu1 mu2 x + 1 + rightChainDist mu1 mu2 (x + 1) := rfl

theorem leftChainDist_of_mem_mu2 (mu1 mu2 : Finset ℕ) {a : ℕ} (ha : 1 ≤ a)
    (hmem : a ∈ mu2) : leftChainDist mu1 mu2 a = 1 := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩; simp [leftChainDist, hmem]

theorem leftChainDist_of_run_start (mu1 mu2 : Finset ℕ) {k : ℕ} (hk : 1 ≤ k)
    (hnot2 : k ∉ mu2) (hnot1 : k - 1 ∉ mu1) : leftChainDist mu1 mu2 k = 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hnot1; simp [leftChainDist, hnot2, hnot1]

theorem rightChainDist_of_mem_mu2 (mu1 mu2 : Finset ℕ) {b : ℕ} (hmem : b ∈ mu2) :
    rightChainDist mu1 mu2 b = 1 := by rw [rightChainDist_eq]; simp [hmem]

theorem rightChainDist_of_run_end (mu1 mu2 : Finset ℕ) {n : ℕ}
    (hnot2 : n ∉ mu2) (hnot1 : n + 1 ∉ mu1) : rightChainDist mu1 mu2 n = 0 := by
  rw [rightChainDist_eq]; simp [hnot2, hnot1]

private theorem sigChainAux_interval_props (mu1 mu2 : Finset ℕ) (n : ℕ) (hn1 : n + 1 ∉ mu1) :
    ∀ (rest : List ℕ) (prev : ℕ), 1 ≤ prev → prev ≤ n → prev ∈ mu2 →
      (∀ z, prev ≤ z ∧ z ≤ n → z ∈ mu1) → rest.Pairwise (· < ·) →
      (∀ z, z ∈ rest ↔ (prev < z ∧ z ≤ n) ∧ z ∈ mu2) →
      (∀ L ∈ sigChainAux prev n rest, L % 3 ≠ 0) →
      ((Finset.Ico prev n).filter fun x ↦ !isDeletedBackboneEdge mu1 mu2 x).card +
        (2 * rest.length + 1) = ((sigChainAux prev n rest).map fun L ↦ L - L / 3).sum ∧
      ∀ x ∈ Finset.Ico prev n, chainEdgeLength mu1 mu2 x ∈ sigChainAux prev n rest
  | [], prev, hprev1, hprevn, hprev2, hmu1, _, hiff, hmod => by
    have hno : ∀ z, prev < z ∧ z ≤ n → z ∉ mu2 := fun z hz h2 ↦
      List.not_mem_nil ((hiff z).mpr ⟨hz, h2⟩)
    have hcard := card_subchain_interval_filter mu1 mu2 (ld := 1) (rd := 0)
      hprev1 hprevn hmu1 (fun z hz ↦ hno z ⟨hz.1, by omega⟩) le_rfl (by omega)
      (fun hlt ↦ ⟨leftChainDist_of_mem_mu2 mu1 mu2 hprev1 hprev2,
        rightChainDist_of_run_end mu1 mu2 (hno n ⟨hlt, le_rfl⟩) hn1⟩)
      (by simpa using hmod (n - prev + 1) (by simp))
    refine ⟨?_, fun x hx ↦ ?_⟩
    · simp only [sigChainAux_nil, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]; dsimp at hcard; omega
    · simp only [sigChainAux_nil, List.mem_singleton]
      have hlt : prev < n := by rw [Finset.mem_Ico] at hx; omega
      obtain ⟨_, hL⟩ := subchain_interval_coords mu1 mu2 hprev1 hprevn hmu1
        (fun z hz ↦ hno z ⟨hz.1, by omega⟩) hx
      rw [hL, leftChainDist_of_mem_mu2 mu1 mu2 hprev1 hprev2,
        rightChainDist_of_run_end mu1 mu2 (hno n ⟨hlt, le_rfl⟩) hn1]
  | next :: rest, prev, hprev1, hprevn, hprev2, hmu1, hpair, hiff, hmod => by
    rw [List.pairwise_cons] at hpair
    obtain ⟨⟨hprev_next, hnext_n⟩, hnext2⟩ := (hiff next).mp List.mem_cons_self
    have hno : ∀ z, prev < z ∧ z < next → z ∉ mu2 := fun z hz h2 ↦ by
      rcases List.mem_cons.mp ((hiff z).mpr ⟨⟨hz.1, by omega⟩, h2⟩) with rfl | hz'
      · omega
      · have := hpair.1 z hz'; omega
    have hiff' : ∀ z, z ∈ rest ↔ (next < z ∧ z ≤ n) ∧ z ∈ mu2 := fun z ↦
      ⟨fun hz ↦ ⟨⟨hpair.1 z hz, ((hiff z).mp (List.mem_cons_of_mem next hz)).1.2⟩,
        ((hiff z).mp (List.mem_cons_of_mem next hz)).2⟩,
       fun ⟨⟨h1, h2⟩, h3⟩ ↦
        (List.mem_cons.mp ((hiff z).mpr ⟨⟨by omega, h2⟩, h3⟩)).resolve_left (by omega)⟩
    have hcard1 := card_subchain_interval_filter mu1 mu2 (a := prev) (b := next) (ld := 1) (rd := 1)
      hprev1 (by omega) (fun z hz ↦ hmu1 z ⟨hz.1, by omega⟩) hno le_rfl le_rfl
      (fun _ ↦ ⟨leftChainDist_of_mem_mu2 mu1 mu2 hprev1 hprev2,
        rightChainDist_of_mem_mu2 mu1 mu2 hnext2⟩)
      (by simpa using hmod (next - prev + 2) List.mem_cons_self)
    obtain ⟨hcard2, hlen2⟩ := sigChainAux_interval_props mu1 mu2 n hn1 rest next
      (by omega) hnext_n hnext2 (fun z hz ↦ hmu1 z ⟨by omega, hz.2⟩) hpair.2 hiff'
      (fun L hL ↦ hmod L (List.mem_cons_of_mem _ hL))
    have hsplit : Finset.Ico prev n = Finset.Ico prev next ∪ Finset.Ico next n :=
      (Finset.Ico_union_Ico_eq_Ico (by omega) hnext_n).symm
    have hcard_union :
        ((Finset.Ico prev n).filter fun x ↦ !isDeletedBackboneEdge mu1 mu2 x).card =
        ((Finset.Ico prev next).filter fun x ↦ !isDeletedBackboneEdge mu1 mu2 x).card +
        ((Finset.Ico next n).filter fun x ↦ !isDeletedBackboneEdge mu1 mu2 x).card := by
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive prev next n))]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · simp only [sigChainAux_cons, List.length_cons, List.map_cons, List.sum_cons]
      dsimp at hcard1; omega
    · rw [hsplit, Finset.mem_union] at hx; rcases hx with hx1 | hx2
      · obtain ⟨_, hL⟩ := subchain_interval_coords mu1 mu2 hprev1 (by omega)
          (fun z hz ↦ hmu1 z ⟨hz.1, by omega⟩) hno hx1
        rw [hL, leftChainDist_of_mem_mu2 mu1 mu2 hprev1 hprev2,
          rightChainDist_of_mem_mu2 mu1 mu2 hnext2]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hlen2 x hx2)

private theorem sigChainList_run_props (p : NeighborlyPair) {c : ℕ × ℕ} (hc : c ∈ runsOf p.mu1)
    (hmod : ∀ L ∈ sigChainList c.1 c.2 (mu2InRun p.mu2 c.1 c.2), L % 3 ≠ 0) :
    ((Finset.Ico c.1 c.2).filter fun x ↦ !isDeletedBackboneEdge p.mu1 p.mu2 x).card +
      2 * (mu2InRun p.mu2 c.1 c.2).length =
      ((sigChainList c.1 c.2 (mu2InRun p.mu2 c.1 c.2)).map fun L ↦ L - L / 3).sum ∧
    ∀ x ∈ Finset.Ico c.1 c.2,
      chainEdgeLength p.mu1 p.mu2 x ∈ sigChainList c.1 c.2 (mu2InRun p.mu2 c.1 c.2) := by
  rcases c with ⟨k, n⟩; dsimp at hmod ⊢
  have hkn : k ≤ n := mem_runsOf_le hc
  have hk_mem : k ∈ p.mu1 := mem_runsOf_mem_mu1 hc le_rfl hkn
  have hk1 : 1 ≤ k := p.pos_mu1 k hk_mem
  have hk_pred : k - 1 ∉ p.mu1 := mem_runsOf_pred_notMem p.zero_notMem_mu1 hc
  have hn_succ : n + 1 ∉ p.mu1 := mem_runsOf_succ_notMem hc
  have hmu1 : ∀ z, k ≤ z ∧ z ≤ n → z ∈ p.mu1 := fun z hz ↦ mem_runsOf_mem_mu1 hc hz.1 hz.2
  have hpair := mu2InRun_pairwise_lt p.mu2 k n
  have hiff : ∀ z, z ∈ mu2InRun p.mu2 k n ↔ (k ≤ z ∧ z ≤ n) ∧ z ∈ p.mu2 := fun z ↦ mem_mu2InRun hkn
  cases ha : mu2InRun p.mu2 k n with
  | nil =>
    have hmod' : ∀ L ∈ sigChainList k n [], L % 3 ≠ 0 := ha ▸ hmod
    have hno : ∀ z, k ≤ z ∧ z ≤ n → z ∉ p.mu2 := fun z hz h2 ↦
      List.not_mem_nil (ha ▸ (hiff z).mpr ⟨hz, h2⟩)
    have hcard := card_subchain_interval_filter p.mu1 p.mu2 (a := k) (b := n) (ld := 0) (rd := 0)
      hk1 hkn hmu1 (fun z hz ↦ hno z ⟨by omega, by omega⟩) (by omega) (by omega)
      (fun _ ↦ ⟨leftChainDist_of_run_start p.mu1 p.mu2 hk1 (hno k ⟨le_rfl, hkn⟩) hk_pred,
        rightChainDist_of_run_end p.mu1 p.mu2 (hno n ⟨hkn, le_rfl⟩) hn_succ⟩)
      (by simpa using hmod' (n - k) (by simp))
    refine ⟨?_, fun x hx ↦ ?_⟩
    · simp only [sigChainList_nil, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]; dsimp at hcard; omega
    · simp only [sigChainList_nil, List.mem_singleton]
      obtain ⟨_, hL⟩ := subchain_interval_coords p.mu1 p.mu2 hk1 hkn hmu1
        (fun z hz ↦ hno z ⟨by omega, by omega⟩) hx
      rw [hL, leftChainDist_of_run_start p.mu1 p.mu2 hk1 (hno k ⟨le_rfl, hkn⟩) hk_pred,
        rightChainDist_of_run_end p.mu1 p.mu2 (hno n ⟨hkn, le_rfl⟩) hn_succ]; omega
  | cons a1 rest =>
    have hmod' : ∀ L ∈ sigChainList k n (a1 :: rest), L % 3 ≠ 0 := ha ▸ hmod
    rw [ha, List.pairwise_cons] at hpair
    obtain ⟨⟨hka1, ha1n⟩, ha1_2⟩ := (hiff a1).mp (ha ▸ List.mem_cons_self)
    have hno : ∀ z, k ≤ z ∧ z < a1 → z ∉ p.mu2 := fun z hz h2 ↦ by
      rcases List.mem_cons.mp (ha ▸ (hiff z).mpr ⟨⟨hz.1, by omega⟩, h2⟩) with rfl | hz'
      · omega
      · have := hpair.1 z hz'; omega
    have hiff' : ∀ z, z ∈ rest ↔ (a1 < z ∧ z ≤ n) ∧ z ∈ p.mu2 := fun z ↦
      ⟨fun hz ↦ ⟨⟨hpair.1 z hz, ((hiff z).mp (ha ▸ List.mem_cons_of_mem a1 hz)).1.2⟩,
        ((hiff z).mp (ha ▸ List.mem_cons_of_mem a1 hz)).2⟩,
       fun ⟨⟨h1, h2⟩, h3⟩ ↦
        (List.mem_cons.mp (ha ▸ (hiff z).mpr ⟨⟨by omega, h2⟩, h3⟩)).resolve_left (by omega)⟩
    have hcard1 := card_subchain_interval_filter p.mu1 p.mu2 (a := k) (b := a1) (ld := 0) (rd := 1)
      hk1 hka1 (fun z hz ↦ hmu1 z ⟨hz.1, by omega⟩) (fun z hz ↦ hno z ⟨by omega, hz.2⟩)
      (by omega) le_rfl
      (fun hlt ↦ ⟨leftChainDist_of_run_start p.mu1 p.mu2 hk1 (hno k ⟨le_rfl, hlt⟩) hk_pred,
        rightChainDist_of_mem_mu2 p.mu1 p.mu2 ha1_2⟩)
      (by simpa using hmod' (a1 - k + 1) List.mem_cons_self)
    obtain ⟨hcard2, hlen2⟩ := sigChainAux_interval_props p.mu1 p.mu2 n hn_succ rest a1
      (by omega) ha1n ha1_2 (fun z hz ↦ hmu1 z ⟨by omega, hz.2⟩) hpair.2 hiff'
      (fun L hL ↦ hmod' L (List.mem_cons_of_mem _ hL))
    have hsplit : Finset.Ico k n = Finset.Ico k a1 ∪ Finset.Ico a1 n :=
      (Finset.Ico_union_Ico_eq_Ico hka1 ha1n).symm
    have hcard_union :
        ((Finset.Ico k n).filter fun x ↦ !isDeletedBackboneEdge p.mu1 p.mu2 x).card =
        ((Finset.Ico k a1).filter fun x ↦ !isDeletedBackboneEdge p.mu1 p.mu2 x).card +
        ((Finset.Ico a1 n).filter fun x ↦ !isDeletedBackboneEdge p.mu1 p.mu2 x).card := by
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive k a1 n))]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · simp only [sigChainList_cons, List.length_cons, List.map_cons, List.sum_cons]
      dsimp at hcard1; omega
    · rw [hsplit, Finset.mem_union] at hx; rcases hx with hx1 | hx2
      · have hlt : k < a1 := by rw [Finset.mem_Ico] at hx1; omega
        obtain ⟨_, hL⟩ := subchain_interval_coords p.mu1 p.mu2 hk1 hka1
          (fun z hz ↦ hmu1 z ⟨hz.1, by omega⟩) (fun z hz ↦ hno z ⟨by omega, hz.2⟩) hx1
        rw [hL, leftChainDist_of_run_start p.mu1 p.mu2 hk1 (hno k ⟨le_rfl, hlt⟩) hk_pred,
          rightChainDist_of_mem_mu2 p.mu1 p.mu2 ha1_2]
        have : a1 - k + 0 + 1 = a1 - k + 1 := by omega
        rw [this]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hlen2 x hx2)

/-- For every backbone edge `x ↔ x + 1` in `G_p`, its subchain length belongs to `sigList`. -/
theorem chainEdgeLength_mem_sigList (p : NeighborlyPair) {x : ℕ}
    (hx1 : x ∈ p.mu1) (hx2 : x + 1 ∈ p.mu1) (hp : p.IsAdmissible) :
    chainEdgeLength p.mu1 p.mu2 x ∈ sigList p.mu1 p.mu2 := by
  obtain ⟨c, hc, hcx1, hcx2⟩ := mem_mu1_iff_exists_run.mp hx1
  have hlt : x < c.2 := by
    by_contra h; exact mem_runsOf_succ_notMem hc ((by omega : x = c.2) ▸ hx2)
  exact List.mem_flatMap.mpr ⟨c, hc,
    (sigChainList_run_props p hc (fun L hL ↦ hp L (List.mem_flatMap.mpr ⟨c, hc, hL⟩))).2 x
      (Finset.mem_Ico.mpr ⟨hcx1, hlt⟩)⟩

private def runsCover (runs : List (ℕ × ℕ)) : Finset ℕ :=
  runs.foldr (fun c acc ↦ Finset.Icc c.1 c.2 ∪ acc) ∅

private theorem mem_runsCover {runs : List (ℕ × ℕ)} {x : ℕ} :
    x ∈ runsCover runs ↔ ∃ c ∈ runs, c.1 ≤ x ∧ x ≤ c.2 := by
  induction runs with
  | nil => simp [runsCover]
  | cons c cs ih =>
    rw [runsCover, List.foldr_cons, Finset.mem_union, Finset.mem_Icc, ← runsCover, ih]; simp

private theorem runsCover_runsOf (mu1 : Finset ℕ) : runsCover (runsOf mu1) = mu1 := by
  ext x; rw [mem_runsCover, mem_mu1_iff_exists_run]

private theorem card_inter_runsCover (S : Finset ℕ) :
    ∀ (runs : List (ℕ × ℕ)), runs.Pairwise (fun c1 c2 ↦ c1.2 + 1 < c2.1) →
      (S ∩ runsCover runs).card = (runs.map fun c ↦ (S ∩ Finset.Icc c.1 c.2).card).sum
  | [], _ => by simp [runsCover]
  | c :: cs, hpair => by
    rw [List.pairwise_cons] at hpair
    simp only [runsCover, List.foldr_cons, Finset.inter_union_distrib_left, List.map_cons,
      List.sum_cons]
    rw [Finset.card_union_of_disjoint, ← runsCover, ← card_inter_runsCover S cs hpair.2]
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_inter, Finset.mem_Icc] at hx1
    rw [Finset.mem_inter, ← runsCover, mem_runsCover] at hx2
    obtain ⟨c', hc', h1, _⟩ := hx2.2; have := hpair.1 c' hc'; omega

private theorem length_mu2InRun_eq_card (mu2 : Finset ℕ) (k n : ℕ) :
    (mu2InRun mu2 k n).length = (mu2 ∩ Finset.Icc k n).card := by
  rw [← List.toFinset_card_of_nodup (mu2InRun_pairwise_lt mu2 k n).nodup]; congr 1; ext x
  simp only [List.mem_toFinset, mu2InRun_def, List.mem_filter, List.mem_range',
    decide_eq_true_eq, Finset.mem_inter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, _, _⟩, hx⟩ ↦ ⟨hx, by omega, by omega⟩,
    fun ⟨hx, _, _⟩ ↦ ⟨⟨x - k, by omega, by omega⟩, hx⟩⟩

private def retainedBackboneStarts (mu1 mu2 : Finset ℕ) : Finset ℕ :=
  mu1.filter fun x ↦ x + 1 ∈ mu1 ∧ !isDeletedBackboneEdge mu1 mu2 x

private theorem retainedBackboneStarts_card_add_two_mul_mu2_card
    (p : NeighborlyPair) (hp : p.IsAdmissible) :
    (retainedBackboneStarts p.mu1 p.mu2).card + 2 * p.mu2.card =
      ((sigList p.mu1 p.mu2).map fun L ↦ L - L / 3).sum := by
  have hB : (retainedBackboneStarts p.mu1 p.mu2).card =
      ((runsOf p.mu1).map fun c ↦
        ((Finset.Ico c.1 c.2).filter fun x ↦ !isDeletedBackboneEdge p.mu1 p.mu2 x).card).sum := by
    have hcov := card_inter_runsCover (retainedBackboneStarts p.mu1 p.mu2)
      (runsOf p.mu1) (runsOf_pairwise_lt p.mu1)
    have hsub : retainedBackboneStarts p.mu1 p.mu2 ⊆ p.mu1 := Finset.filter_subset _ _
    rw [runsCover_runsOf, Finset.inter_eq_left.mpr hsub] at hcov; rw [hcov]; congr 1
    apply List.map_congr_left; intro c hc; congr 1; ext x
    simp only [Finset.mem_inter, retainedBackboneStarts, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Ico]
    refine ⟨fun ⟨⟨_, hx1, hdel⟩, hkx, hxn⟩ ↦ ⟨⟨hkx, ?_⟩, hdel⟩,
      fun ⟨⟨hkx, hxn⟩, hdel⟩ ↦ ⟨⟨mem_runsOf_mem_mu1 hc hkx (by omega),
        mem_runsOf_mem_mu1 hc (by omega) (by omega), hdel⟩, hkx, by omega⟩⟩
    by_contra h; exact mem_runsOf_succ_notMem hc ((by omega : x = c.2) ▸ hx1)
  have hM : p.mu2.card =
      ((runsOf p.mu1).map fun c ↦ (mu2InRun p.mu2 c.1 c.2).length).sum := by
    have hcov := card_inter_runsCover p.mu2 (runsOf p.mu1) (runsOf_pairwise_lt p.mu1)
    rw [runsCover_runsOf, Finset.inter_eq_left.mpr p.mu2_subset] at hcov; rw [hcov]; congr 1
    exact List.map_congr_left fun c _ ↦ (length_mu2InRun_eq_card p.mu2 c.1 c.2).symm
  have hpoint : ∀ c ∈ runsOf p.mu1,
      ((Finset.Ico c.1 c.2).filter fun x ↦ !isDeletedBackboneEdge p.mu1 p.mu2 x).card +
        2 * (mu2InRun p.mu2 c.1 c.2).length =
      ((sigChainList c.1 c.2 (mu2InRun p.mu2 c.1 c.2)).map fun L ↦ L - L / 3).sum :=
    fun c hc ↦ (sigChainList_run_props p hc
      (fun L hL ↦ hp L (List.mem_flatMap.mpr ⟨c, hc, hL⟩))).1
  rw [hB, hM, sigList_def, List.map_flatMap]
  generalize runsOf p.mu1 = runs at hpoint ⊢
  induction runs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append]
    have hc := hpoint c List.mem_cons_self
    have hcs := ih (fun c' hc' ↦ hpoint c' (List.mem_cons_of_mem _ hc'))
    omega

private theorem reducedGraph_edgeFinset_card_eq_retained_add_mu2 (p : NeighborlyPair) :
    (reducedGraph p).edgeFinset.card =
      (retainedBackboneStarts p.mu1 p.mu2).card + p.mu2.card := by
  let fB : {x // x ∈ retainedBackboneStarts p.mu1 p.mu2} → Sym2 (GraphVertex p.mu1 p.mu2) :=
    fun x ↦
      have hx : x.1 ∈ p.mu1 ∧ x.1 + 1 ∈ p.mu1 ∧ !isDeletedBackboneEdge p.mu1 p.mu2 x.1 := by
        simpa [retainedBackboneStarts] using x.2
      s(Sum.inl ⟨x.1, hx.1⟩, Sum.inl ⟨x.1 + 1, hx.2.1⟩)
  let fH : {y // y ∈ p.mu2} → Sym2 (GraphVertex p.mu1 p.mu2) :=
    fun y ↦ s(Sum.inl ⟨y.1, p.mu2_subset y.2⟩, Sum.inr ⟨y.1, y.2⟩)
  let B := (retainedBackboneStarts p.mu1 p.mu2).attach.image fB
  let H := p.mu2.attach.image fH
  have hEq : (reducedGraph p).edgeFinset = B ∪ H := by
    ext e; simp only [Finset.mem_union, B, H, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, reducedGraph_adj]
      rintro (⟨x, y, rfl, rfl, ⟨hxy, hdel⟩ | ⟨hyx, hdel⟩⟩ |
        (⟨x, y, rfl, rfl, hxy⟩ | ⟨x, y, rfl, rfl, hxy⟩))
      · left; have hy : ⟨x.1 + 1, hxy ▸ y.2⟩ = y := Subtype.ext hxy
        exact ⟨⟨x.1, Finset.mem_filter.mpr ⟨x.2, hxy ▸ y.2, hdel⟩⟩, by dsimp [fB]; rw [hy]⟩
      · left; have hx : ⟨y.1 + 1, hyx ▸ x.2⟩ = x := Subtype.ext hyx
        exact ⟨⟨y.1, Finset.mem_filter.mpr ⟨y.2, hyx ▸ x.2, hdel⟩⟩,
          by dsimp [fB]; rw [hx, Sym2.eq_swap]⟩
      · right; have hx : ⟨y.1, p.mu2_subset y.2⟩ = x := Subtype.ext hxy.symm
        exact ⟨y, by dsimp [fH]; rw [hx]⟩
      · right; have hy : ⟨x.1, p.mu2_subset x.2⟩ = y := Subtype.ext hxy
        exact ⟨x, by dsimp [fH]; rw [hy, Sym2.eq_swap]⟩
    · rintro (⟨⟨x, hx⟩, rfl⟩ | ⟨⟨y, hy⟩, rfl⟩)
      · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, reducedGraph_adj]
        have hx' : x ∈ p.mu1 ∧ x + 1 ∈ p.mu1 ∧ !isDeletedBackboneEdge p.mu1 p.mu2 x := by
          simpa [retainedBackboneStarts] using hx
        exact Or.inl ⟨⟨x, hx'.1⟩, ⟨x + 1, hx'.2.1⟩, rfl, rfl, Or.inl ⟨rfl, hx'.2.2⟩⟩
      · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, reducedGraph_adj]
        exact Or.inr (Or.inl ⟨⟨y, p.mu2_subset hy⟩, ⟨y, hy⟩, rfl, rfl, rfl⟩)
  have hDisj : Disjoint B H := by
    rw [Finset.disjoint_left]; intro e heB heH
    simp only [B, H, Finset.mem_image, Finset.mem_attach, true_and, fB, fH] at heB heH
    obtain ⟨x, hx⟩ := heB; obtain ⟨y, hy⟩ := heH
    rcases Sym2.eq_iff.mp (hx.trans hy.symm) with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Sum.inl_ne_inr h2
    · exact Sum.inl_ne_inr h1
  have hB_card : B.card = (retainedBackboneStarts p.mu1 p.mu2).card := by
    dsimp [B]; rw [Finset.card_image_of_injective, Finset.card_attach]; intro x₁ x₂ h
    dsimp [fB] at h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · injection h1 with h1'; injection h1' with h1''; exact Subtype.ext h1''
    · injection h1 with h1'; injection h1' with hx1
      injection h2 with h2'; injection h2' with hx2; omega
  have hH_card : H.card = p.mu2.card := by
    dsimp [H]; rw [Finset.card_image_of_injective, Finset.card_attach]; intro y₁ y₂ h
    dsimp [fH] at h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · injection h2 with h2'
    · exact False.elim (Sum.inl_ne_inr h1)
  rw [hEq, Finset.card_union_of_disjoint hDisj, hB_card, hH_card]

/-- For any admissible `p`, `#edges(G'_p) + |p.mu2|` equals `∑_{L ∈ SIG(G_p)} (L - L / 3)`. -/
theorem reducedGraph_edgeFinset_card_add_mu2_card (p : NeighborlyPair) (hp : p.IsAdmissible) :
    (reducedGraph p).edgeFinset.card + p.mu2.card =
      ((sigList p.mu1 p.mu2).map fun L ↦ L - L / 3).sum := by
  have h1 := reducedGraph_edgeFinset_card_eq_retained_add_mu2 p
  have h2 := retainedBackboneStarts_card_add_two_mul_mu2_card p hp
  omega

/-- Edge count formula for `G'_p` (`main.tex:477-481`). -/
theorem reducedGraph_edgeFinset_card (p : NeighborlyPair) (hp : p.IsAdmissible) :
    (reducedGraph p).edgeFinset.card =
      ((sigList p.mu1 p.mu2).map fun L ↦ L - L / 3).sum - p.mu2.card := by
  have h := reducedGraph_edgeFinset_card_add_mu2_card p hp; omega

private theorem neg_one_pow_remaining_eq (L : ℕ) (_hmod : L % 3 ≠ 0) :
    (-1 : ℤ) ^ (L - L / 3) = (-1 : ℤ) ^ (if L % 3 == 1 then 1 else 0) := by
  by_cases h1 : L % 3 = 1
  · have hodd : Odd (L - L / 3) := ⟨(L - L / 3) / 2, by omega⟩; rw [hodd.neg_one_pow]; simp [h1]
  · have heven : Even (L - L / 3) := ⟨(L - L / 3) / 2, by omega⟩; rw [heven.neg_one_pow]; simp [h1]

private theorem neg_one_pow_sum_remaining (l : List ℕ) (hmod : ∀ L ∈ l, L % 3 ≠ 0) :
    (-1 : ℤ) ^ (l.map fun L ↦ L - L / 3).sum = (-1 : ℤ) ^ (l.countP fun L ↦ L % 3 == 1) := by
  induction l with
  | nil => simp
  | cons L ls ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, pow_add]
    rw [neg_one_pow_remaining_eq L (hmod L List.mem_cons_self),
      ih (fun x hx ↦ hmod x (List.mem_cons_of_mem _ hx)), mul_comm]

/-- **Proposition 5.3 (`main.tex:467-482`)**:
For any admissible neighborly partition `p`, $\mathrm{sign}(p) = (-1)^{\# E(G'_p)}$. -/
theorem sign_eq_neg_one_pow_reducedGraph_edges (p : NeighborlyPair) (hp : p.IsAdmissible) :
    p.sign = (-1 : ℤ) ^ (reducedGraph p).edgeFinset.card := by
  have hsum := reducedGraph_edgeFinset_card_add_mu2_card p hp
  have hpow := neg_one_pow_sum_remaining (sigList p.mu1 p.mu2) hp
  rw [← hsum, pow_add] at hpow
  rw [NeighborlyPair.sign_def, countOneModThree_def, pow_add, ← hpow, mul_assoc]
  have hsq : (-1 : ℤ) ^ p.mu2.card * (-1 : ℤ) ^ p.mu2.card = 1 := by
    rw [← pow_add, ← two_mul]; exact (even_two_mul p.mu2.card).neg_one_pow
  rw [hsq, mul_one]

/-! ## §5.4 Proposition 5.4 (`\label{sixprop}`): The Six Connected Component Types of `G'_λ` -/

/-- **Proposition 5.4 component types (`\label{sixprop}`, `main.tex:489-498`)**:
Every connected component of `G'_λ` has one of six forms for some `a ≥ 1`. -/
inductive ReducedCompType : Type
  | hangPair (a : ℕ)
  | backboneEdge (a : ℕ)
  | leftHangTriple (a : ℕ)
  | rightHangTriple (a : ℕ)
  | backboneTriple (a : ℕ)
  | midHangQuad (a : ℕ)
  deriving DecidableEq, Repr

/-- The minimum backbone part label `a` of a `ReducedCompType`. -/
@[expose] def ReducedCompType.baseLabel : ReducedCompType → ℕ
  | .hangPair a | .backboneEdge a | .leftHangTriple a
  | .rightHangTriple a | .backboneTriple a | .midHangQuad a => a

/-- The set of backbone labels (`μ₁`-vertices) of a `ReducedCompType`. -/
@[expose] def compBackbone : ReducedCompType → Finset ℕ
  | .hangPair a => {a}
  | .backboneEdge a | .leftHangTriple a | .rightHangTriple a => {a, a + 1}
  | .backboneTriple a | .midHangQuad a => {a, a + 1, a + 2}

/-- The set of hanging labels (`μ₂`-vertices) of a `ReducedCompType`. -/
@[expose] def compHanging : ReducedCompType → Finset ℕ
  | .hangPair a | .leftHangTriple a => {a}
  | .backboneEdge _ | .backboneTriple _ => ∅
  | .rightHangTriple a | .midHangQuad a => {a + 1}

/-- Boolean membership of a vertex of `G'_p` in a component shape `c : ReducedCompType`. -/
@[expose] def inCompType (c : ReducedCompType) {mu1 mu2 : Finset ℕ} : GraphVertex mu1 mu2 → Bool
  | Sum.inl x => decide (x.1 ∈ compBackbone c)
  | Sum.inr y => decide (y.1 ∈ compHanging c)

/-- The vertex set in `G'_p` of a component shape `c : ReducedCompType`. -/
@[expose] def compVertexFinset (p : NeighborlyPair) (c : ReducedCompType) :
    Finset (GraphVertex p.mu1 p.mu2) :=
  Finset.univ.filter fun v ↦ inCompType c v

/-- In an admissible neighborly partition, no two consecutive integers can both belong to `μ₂`. -/
theorem not_mem_mu2_succ (p : NeighborlyPair) (hp : p.IsAdmissible) {x : ℕ} (hx : x ∈ p.mu2) :
    x + 1 ∉ p.mu2 := by
  intro hx1; have h1 : x ∈ p.mu1 := p.mu2_subset hx; have h2 : x + 1 ∈ p.mu1 := p.mu2_subset hx1
  have hmem := chainEdgeLength_mem_sigList p h1 h2 hp
  have hL3 : chainEdgeLength p.mu1 p.mu2 x = 3 := by
    unfold chainEdgeLength; rw [leftChainDist_of_mem_mu2 p.mu1 p.mu2 (p.pos_mu1 x h1) hx,
      rightChainDist_of_mem_mu2 p.mu1 p.mu2 hx1]
  exact hp 3 (hL3 ▸ hmem) rfl

/-- Undeleted backbone edge predicate on `ℕ` labels: `x ↔ x + 1` is an edge of `G'_p`. -/
@[expose] def HasRBB (p : NeighborlyPair) (x : ℕ) : Prop :=
  x ∈ p.mu1 ∧ x + 1 ∈ p.mu1 ∧ isDeletedBackboneEdge p.mu1 p.mu2 x = false

@[simp] theorem hasRBB_iff (p : NeighborlyPair) (x : ℕ) :
    HasRBB p x ↔ x ∈ p.mu1 ∧ x + 1 ∈ p.mu1 ∧ isDeletedBackboneEdge p.mu1 p.mu2 x = false :=
  Iff.rfl

instance instDecidableHasRBB (p : NeighborlyPair) (x : ℕ) : Decidable (HasRBB p x) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem chainEdge_succ_of_notMem_mu2 (p : NeighborlyPair) {x : ℕ}
    (hx0 : x ∈ p.mu1) (hx2 : x + 2 ∈ p.mu1) (hnot2 : x + 1 ∉ p.mu2) :
    chainEdgeIndex p.mu1 p.mu2 (x + 1) = chainEdgeIndex p.mu1 p.mu2 x + 1 ∧
    chainEdgeLength p.mu1 p.mu2 (x + 1) = chainEdgeLength p.mu1 p.mu2 x := by
  have hL : leftChainDist p.mu1 p.mu2 (x + 1) = leftChainDist p.mu1 p.mu2 x + 1 := by
    simp [leftChainDist, hnot2, hx0]
  have hx2' : x + 1 + 1 ∈ p.mu1 := hx2
  have hR : rightChainDist p.mu1 p.mu2 (x + 1) = rightChainDist p.mu1 p.mu2 (x + 1 + 1) + 1 := by
    rw [rightChainDist_eq]; simp [hnot2, hx2']
  unfold chainEdgeIndex chainEdgeLength; omega

private theorem hasRBB_or_pred_of_notMem_mu2 (p : NeighborlyPair)
    {x : ℕ} (hx1 : x ∈ p.mu1) (hx2 : x ∉ p.mu2) :
    HasRBB p (x - 1) ∨ HasRBB p x := by
  have hpos : 1 ≤ x := p.pos_mu1 x hx1
  by_cases hprev : x - 1 ∈ p.mu1
  · by_cases hnext : x + 1 ∈ p.mu1
    · have hsub : x - 1 + 1 = x := by omega
      have hsub2 : x - 1 + 2 = x + 1 := by omega
      obtain ⟨hidx, hlen⟩ := chainEdge_succ_of_notMem_mu2 p (x := x - 1) hprev
        (hsub2.symm ▸ hnext) (hsub.symm ▸ hx2)
      rw [hsub] at hidx hlen
      rcases Bool.eq_false_or_eq_true (isDeletedBackboneEdge p.mu1 p.mu2 (x - 1)) with hd1 | hd1
      · rcases Bool.eq_false_or_eq_true (isDeletedBackboneEdge p.mu1 p.mu2 x) with hd2 | hd2
        · dsimp [isDeletedBackboneEdge] at hd1 hd2; rw [hlen, hidx] at hd2
          exact False.elim (not_isDeletedChainEdgeIndex_succ _ _ ⟨hd1, hd2⟩)
        · exact Or.inr ⟨hx1, hnext, hd2⟩
      · exact Or.inl ⟨hprev, hsub.symm ▸ hx1, hd1⟩
    · left; have hsub : x - 1 + 1 = x := by omega
      have hR : rightChainDist p.mu1 p.mu2 x = 0 := rightChainDist_of_run_end p.mu1 p.mu2 hx2 hnext
      have hEq : chainEdgeIndex p.mu1 p.mu2 (x - 1) = chainEdgeLength p.mu1 p.mu2 (x - 1) := by
        unfold chainEdgeIndex chainEdgeLength; rw [hsub, hR]
      exact ⟨hprev, hsub.symm ▸ hx1, by simp [isDeletedBackboneEdge, hEq]⟩
  · have hnext : x + 1 ∈ p.mu1 := by
      by_contra hnext; exact hx2 (p.singleton_mem_mu2 x hx1 hprev hnext)
    right; have hL : leftChainDist p.mu1 p.mu2 x = 0 :=
      leftChainDist_of_run_start p.mu1 p.mu2 hpos hx2 hprev
    have hEq : chainEdgeIndex p.mu1 p.mu2 x = 1 := by unfold chainEdgeIndex; omega
    exact ⟨hx1, hnext, by simp [isDeletedBackboneEdge, hEq]⟩

private theorem not_hasRBB_succ_of_mem_mu2 (p : NeighborlyPair) (hp : p.IsAdmissible)
    {x : ℕ} (hx : x ∈ p.mu2) : ¬ HasRBB p (x + 1) := by
  rintro ⟨h1, h2, hdel⟩
  have hx0 : x ∈ p.mu1 := p.mu2_subset hx
  have hnot2 : x + 1 ∉ p.mu2 := not_mem_mu2_succ p hp hx
  obtain ⟨hidx, _⟩ := chainEdge_succ_of_notMem_mu2 p hx0 h2 hnot2
  have hL : leftChainDist p.mu1 p.mu2 x = 1 :=
    leftChainDist_of_mem_mu2 p.mu1 p.mu2 (p.pos_mu1 x hx0) hx
  have hidx3 : chainEdgeIndex p.mu1 p.mu2 (x + 1) = 3 := by
    unfold chainEdgeIndex at hidx ⊢; omega
  have hlen3 : 3 ≤ chainEdgeLength p.mu1 p.mu2 (x + 1) := by
    unfold chainEdgeLength; unfold chainEdgeIndex at hidx3; omega
  have hmod := hp _ (chainEdgeLength_mem_sigList p h1 h2 hp)
  have hdel3 := isDeletedChainEdgeIndex_three hmod hlen3
  dsimp [isDeletedBackboneEdge] at hdel; rw [hidx3, hdel3] at hdel; contradiction

private theorem not_hasRBB_pred_of_mem_mu2 (p : NeighborlyPair) (hp : p.IsAdmissible)
    {x : ℕ} (hx : x + 2 ∈ p.mu2) (h1 : HasRBB p (x + 1)) : ¬ HasRBB p x := by
  rintro ⟨h0a, h0b, h0del⟩; rcases h1 with ⟨h1a, h1b, h1del⟩
  have hnot2 : x + 1 ∉ p.mu2 := fun hmem ↦ not_mem_mu2_succ p hp hmem hx
  obtain ⟨hidx, hlen⟩ := chainEdge_succ_of_notMem_mu2 p h0a h1b hnot2
  have hR : rightChainDist p.mu1 p.mu2 (x + 1 + 1) = 1 := rightChainDist_of_mem_mu2 p.mu1 p.mu2 hx
  have hR1 : rightChainDist p.mu1 p.mu2 (x + 1) = 2 := by
    rw [rightChainDist_eq]; simp [hnot2, h1b, hR]
  have hL3 : 3 ≤ chainEdgeLength p.mu1 p.mu2 x := by unfold chainEdgeLength; omega
  have hidx_x : chainEdgeIndex p.mu1 p.mu2 x = chainEdgeLength p.mu1 p.mu2 x - 2 := by
    unfold chainEdgeIndex chainEdgeLength; omega
  have hidx_x1 : chainEdgeIndex p.mu1 p.mu2 (x + 1) = chainEdgeLength p.mu1 p.mu2 x - 1 := by omega
  have hmod : chainEdgeLength p.mu1 p.mu2 x % 3 ≠ 0 :=
    hp _ (chainEdgeLength_mem_sigList p h0a h0b hp)
  dsimp [isDeletedBackboneEdge] at h0del h1del
  rw [hidx_x] at h0del; rw [hlen, hidx_x1] at h1del
  rcases isDeletedChainEdgeIndex_sub_two_or_sub_one hmod hL3 with hd | hd
  · rw [hd] at h0del; contradiction
  · rw [hd] at h1del; contradiction

private theorem not_hasRBB_three (p : NeighborlyPair) (hp : p.IsAdmissible) (x : ℕ) :
    ¬ (HasRBB p x ∧ HasRBB p (x + 1) ∧ HasRBB p (x + 2)) := by
  rintro ⟨h0, h1, h2⟩
  have hnot1 : x + 1 ∉ p.mu2 := fun hm ↦ not_hasRBB_succ_of_mem_mu2 p hp hm h2
  have hnot2 : x + 2 ∉ p.mu2 := fun hm ↦ not_hasRBB_pred_of_mem_mu2 p hp hm h1 h0
  rcases h0 with ⟨h0a, h0b, h0del⟩; rcases h1 with ⟨h1a, h1b, h1del⟩
  rcases h2 with ⟨h2a, h2b, h2del⟩
  obtain ⟨hidx1, hlen1⟩ := chainEdge_succ_of_notMem_mu2 p h0a h1b hnot1
  obtain ⟨hidx2, hlen2⟩ := chainEdge_succ_of_notMem_mu2 p h1a h2b hnot2
  have hi1 : 1 ≤ chainEdgeIndex p.mu1 p.mu2 x := by unfold chainEdgeIndex; omega
  have hle2 : chainEdgeIndex p.mu1 p.mu2 (x + 1 + 1) ≤
      chainEdgeLength p.mu1 p.mu2 (x + 1 + 1) := by unfold chainEdgeIndex chainEdgeLength; omega
  have hiL : chainEdgeIndex p.mu1 p.mu2 x + 2 ≤ chainEdgeLength p.mu1 p.mu2 x := by omega
  have hmod : chainEdgeLength p.mu1 p.mu2 x % 3 ≠ 0 :=
    hp _ (chainEdgeLength_mem_sigList p h0a h0b hp)
  dsimp [isDeletedBackboneEdge] at h0del h1del h2del
  rw [hlen1, hidx1] at h1del; rw [hlen2, hlen1, hidx2, hidx1] at h2del
  rcases isDeletedChainEdgeIndex_of_three_consecutive hmod hi1 hiL with hd | hd | hd
  · rw [hd] at h0del; contradiction
  · rw [hd] at h1del; contradiction
  · rw [hd] at h2del; contradiction

/-- The component shape of `G'_p` starting at a left-endpoint backbone part `a ∈ p.mu1`. -/
@[expose] def compOfStart (p : NeighborlyPair) (a : ℕ) : ReducedCompType :=
  if HasRBB p a then
    if HasRBB p (a + 1) then
      if a + 1 ∈ p.mu2 then .midHangQuad a else .backboneTriple a
    else if a ∈ p.mu2 then .leftHangTriple a
    else if a + 1 ∈ p.mu2 then .rightHangTriple a
    else .backboneEdge a
  else .hangPair a

theorem compOfStart_def (p : NeighborlyPair) (a : ℕ) :
    compOfStart p a =
      if HasRBB p a then
        if HasRBB p (a + 1) then
          if a + 1 ∈ p.mu2 then .midHangQuad a else .backboneTriple a
        else if a ∈ p.mu2 then .leftHangTriple a
        else if a + 1 ∈ p.mu2 then .rightHangTriple a
        else .backboneEdge a
      else .hangPair a := rfl

@[simp] theorem compOfStart_baseLabel (p : NeighborlyPair) (a : ℕ) :
    (compOfStart p a).baseLabel = a := by unfold compOfStart; split_ifs <;> rfl

private theorem compBackbone_compOfStart (p : NeighborlyPair) (a : ℕ) :
    compBackbone (compOfStart p a) =
      if HasRBB p a then if HasRBB p (a + 1) then {a, a + 1, a + 2} else {a, a + 1} else {a} := by
  unfold compOfStart; split_ifs <;> rfl

private theorem compOfStart_backbone_step (p : NeighborlyPair) (hp : p.IsAdmissible)
    {a : ℕ} (ha : a ∈ p.mu1) (hprev : ¬ HasRBB p (a - 1)) {x : ℕ} (hx : HasRBB p x) :
    x ∈ compBackbone (compOfStart p a) ↔ x + 1 ∈ compBackbone (compOfStart p a) := by
  have hpos : 1 ≤ a := p.pos_mu1 a ha; rw [compBackbone_compOfStart]; split_ifs with h0 h1
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    have hno2 : ¬ HasRBB p (a + 2) := fun h2' ↦ not_hasRBB_three p hp a ⟨h0, h1, h2'⟩
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | rfl); exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), (hno2 hx).elim]
    · rintro (h | h | h)
      · exact (hprev ((by omega : x = a - 1) ▸ hx)).elim
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
  · simp only [Finset.mem_insert, Finset.mem_singleton]; refine ⟨?_, ?_⟩
    · rintro (rfl | rfl); exacts [Or.inr rfl, (h1 hx).elim]
    · rintro (h | h); exacts [(hprev ((by omega : x = a - 1) ▸ hx)).elim, Or.inl (by omega)]
  · simp only [Finset.mem_singleton]
    exact ⟨fun h ↦ (h0 (h ▸ hx)).elim, fun h ↦ (hprev ((by omega : x = a - 1) ▸ hx)).elim⟩

private theorem compOfStart_mem_hanging_iff (p : NeighborlyPair) (hp : p.IsAdmissible)
    {a : ℕ} (ha : a ∈ p.mu1) (hprev : ¬ HasRBB p (a - 1)) (b : ℕ) :
    b ∈ compHanging (compOfStart p a) ↔ b ∈ compBackbone (compOfStart p a) ∧ b ∈ p.mu2 := by
  unfold compOfStart; split_ifs with h0 h1 h2 h3 h4
  · simp only [compHanging, compBackbone, Finset.mem_insert, Finset.mem_singleton]
    have hna : a ∉ p.mu2 := fun hm ↦ not_hasRBB_succ_of_mem_mu2 p hp hm h1
    have hna2 : a + 2 ∉ p.mu2 := fun hm ↦ not_hasRBB_pred_of_mem_mu2 p hp hm h1 h0
    refine ⟨fun h ↦ ⟨Or.inr (Or.inl h), h ▸ h2⟩, ?_⟩
    rintro ⟨rfl | rfl | rfl, hm⟩; exacts [(hna hm).elim, rfl, (hna2 hm).elim]
  · simp only [compHanging, compBackbone, Finset.notMem_empty, Finset.mem_insert,
      Finset.mem_singleton, false_iff, not_and]
    rintro (rfl | rfl | rfl)
    exacts [fun hm ↦ not_hasRBB_succ_of_mem_mu2 p hp hm h1, h2,
      fun hm ↦ not_hasRBB_pred_of_mem_mu2 p hp hm h1 h0]
  · simp only [compHanging, compBackbone, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ ⟨Or.inl h, h ▸ h3⟩, ?_⟩
    rintro ⟨rfl | rfl, hm⟩; exacts [rfl, (not_mem_mu2_succ p hp h3 hm).elim]
  · simp only [compHanging, compBackbone, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ ⟨Or.inr h, h ▸ h4⟩, ?_⟩
    rintro ⟨rfl | rfl, hm⟩; exacts [(h3 hm).elim, rfl]
  · simp only [compHanging, compBackbone, Finset.notMem_empty, Finset.mem_insert,
      Finset.mem_singleton, false_iff, not_and]
    rintro (rfl | rfl); exacts [h3, h4]
  · simp only [compHanging, compBackbone, Finset.mem_singleton]
    have ha2 : a ∈ p.mu2 := by
      by_contra hna; exact (hasRBB_or_pred_of_notMem_mu2 p ha hna).elim hprev h0
    exact ⟨fun h ↦ ⟨h, h.symm ▸ ha2⟩, fun h ↦ h.1⟩

private theorem compOfStart_subset (p : NeighborlyPair) (hp : p.IsAdmissible)
    {a : ℕ} (ha : a ∈ p.mu1) (hprev : ¬ HasRBB p (a - 1)) :
    compBackbone (compOfStart p a) ⊆ p.mu1 ∧ compHanging (compOfStart p a) ⊆ p.mu2 := by
  refine ⟨?_, fun b hb ↦ ((compOfStart_mem_hanging_iff p hp ha hprev b).mp hb).2⟩
  intro b hb; rw [compBackbone_compOfStart] at hb
  split_ifs at hb with h0 h1 <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  · rcases hb with rfl | rfl | rfl; exacts [ha, h0.2.1, h1.2.1]
  · rcases hb with rfl | rfl; exacts [ha, h0.2.1]
  · subst hb; exact ha

private theorem compOfStart_adj_iff (p : NeighborlyPair) (hp : p.IsAdmissible)
    {a : ℕ} (ha : a ∈ p.mu1) (hprev : ¬ HasRBB p (a - 1))
    {u w : GraphVertex p.mu1 p.mu2} (hadj : (reducedGraph p).Adj u w) :
    u ∈ compVertexFinset p (compOfStart p a) ↔ w ∈ compVertexFinset p (compOfStart p a) := by
  simp only [compVertexFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hadj with ⟨x, y, rfl, rfl, hbb⟩ | (⟨x, y, rfl, rfl, hxy⟩ | ⟨y, x, rfl, rfl, hyx⟩)
  · simp only [inCompType, decide_eq_true_eq]
    rcases hbb with ⟨hxy, hdel⟩ | ⟨hyx, hdel⟩ <;> rw [Bool.not_eq_true'] at hdel
    · rw [← hxy]; exact compOfStart_backbone_step p hp ha hprev ⟨x.2, hxy ▸ y.2, hdel⟩
    · rw [← hyx]; exact (compOfStart_backbone_step p hp ha hprev ⟨y.2, hyx ▸ x.2, hdel⟩).symm
  · simp only [inCompType, decide_eq_true_eq, hxy,
      compOfStart_mem_hanging_iff p hp ha hprev y.1, and_iff_left y.2]
  · simp only [inCompType, decide_eq_true_eq, ← hyx,
      compOfStart_mem_hanging_iff p hp ha hprev y.1, and_iff_left y.2]

private theorem compOfStart_reachable_of_mem (p : NeighborlyPair) (hp : p.IsAdmissible)
    {a : ℕ} (ha : a ∈ p.mu1) (hprev : ¬ HasRBB p (a - 1))
    {w : GraphVertex p.mu1 p.mu2} (hw : w ∈ compVertexFinset p (compOfStart p a)) :
    (reducedGraph p).Reachable (Sum.inl ⟨a, ha⟩) w := by
  have hbb_adj : ∀ {x y : {z : ℕ // z ∈ p.mu1}},
      x.1 + 1 = y.1 → isDeletedBackboneEdge p.mu1 p.mu2 x.1 = false →
      (reducedGraph p).Adj (Sum.inl x) (Sum.inl y) := fun hxy hdel ↦
    Or.inl ⟨_, _, rfl, rfl, Or.inl ⟨hxy, by simp [hdel]⟩⟩
  have hbb_reach : ∀ x : {z : ℕ // z ∈ p.mu1},
      x.1 ∈ compBackbone (compOfStart p a) →
      (reducedGraph p).Reachable (Sum.inl ⟨a, ha⟩) (Sum.inl x) := by
    intro x hx; rw [compBackbone_compOfStart] at hx
    split_ifs at hx with h0 h1 <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    · rcases hx with h | h | h
      · have : (⟨a, ha⟩ : {z : ℕ // z ∈ p.mu1}) = x := Subtype.ext h.symm; rw [this]
      · exact (hbb_adj h.symm h0.2.2).reachable
      · exact (hbb_adj (y := ⟨a + 1, h0.2.1⟩) rfl h0.2.2).reachable.trans
          (hbb_adj h.symm h1.2.2).reachable
    · rcases hx with h | h
      · have : (⟨a, ha⟩ : {z : ℕ // z ∈ p.mu1}) = x := Subtype.ext h.symm; rw [this]
      · exact (hbb_adj h.symm h0.2.2).reachable
    · have : (⟨a, ha⟩ : {z : ℕ // z ∈ p.mu1}) = x := Subtype.ext hx.symm; rw [this]
  simp only [compVertexFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  rcases w with x | y
  · simp only [inCompType, decide_eq_true_eq] at hw; exact hbb_reach x hw
  · simp only [inCompType, decide_eq_true_eq] at hw
    have hbb : y.1 ∈ compBackbone (compOfStart p a) :=
      ((compOfStart_mem_hanging_iff p hp ha hprev y.1).mp hw).1
    have hadj : (reducedGraph p).Adj (Sum.inl ⟨y.1, p.mu2_subset y.2⟩) (Sum.inr y) :=
      Or.inr (Or.inl ⟨_, _, rfl, rfl, rfl⟩)
    exact (hbb_reach ⟨y.1, p.mu2_subset y.2⟩ hbb).trans hadj.reachable

/-- **Proposition 5.4 (`\label{sixprop}`, `main.tex:489-498`)**:
For any admissible neighborly partition `p` and any vertex `v` of `G'_p`, the connected component
of `v` in `G'_p` has vertex set `compVertexFinset p c` for one of the six `ReducedCompType`s `c`
with `1 ≤ c.baseLabel`, `compBackbone c ⊆ p.mu1`, and `compHanging c ⊆ p.mu2`. -/
theorem sixprop (p : NeighborlyPair) (hp : p.IsAdmissible) (v : GraphVertex p.mu1 p.mu2) :
    ∃ c : ReducedCompType, 1 ≤ c.baseLabel ∧
      compBackbone c ⊆ p.mu1 ∧ compHanging c ⊆ p.mu2 ∧
      ∀ w : GraphVertex p.mu1 p.mu2,
        (reducedGraph p).Reachable v w ↔ w ∈ compVertexFinset p c := by
  have hex : ∃ a ∈ p.mu1, ¬ HasRBB p (a - 1) ∧ v ∈ compVertexFinset p (compOfStart p a) := by
    let x : ℕ := match v with | Sum.inl xv => xv.1 | Sum.inr yv => yv.1
    have hx : x ∈ p.mu1 := by rcases v with xv | yv; exacts [xv.2, p.mu2_subset yv.2]
    have hmem_of_bb : ∀ a : ℕ, a ∈ p.mu1 → ¬ HasRBB p (a - 1) →
        x ∈ compBackbone (compOfStart p a) → v ∈ compVertexFinset p (compOfStart p a) := by
      intro a ha hprev hbb
      simp only [compVertexFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases v with xv | yv <;> simp only [inCompType, decide_eq_true_eq]
      · exact hbb
      · exact (compOfStart_mem_hanging_iff p hp ha hprev yv.1).mpr ⟨hbb, yv.2⟩
    have hself : ∀ a : ℕ, a ∈ compBackbone (compOfStart p a) := fun a ↦ by
      rw [compBackbone_compOfStart]; split_ifs <;> simp
    by_cases h1 : HasRBB p (x - 1)
    · have hsub1 : x - 1 + 1 = x := by have := p.pos_mu1 x hx; omega
      by_cases h2 : HasRBB p (x - 2)
      · have hsub2 : x - 2 + 1 = x - 1 := by have := p.pos_mu1 (x - 1) h1.1; omega
        have h3 : ¬ HasRBB p (x - 2 - 1) := fun h3 ↦ by
          have hsub3 : x - 2 - 1 + 1 = x - 2 := by have := p.pos_mu1 (x - 2) h2.1; omega
          have hsub3' : x - 2 - 1 + 2 = x - 1 := by omega
          exact not_hasRBB_three p hp (x - 2 - 1) ⟨h3, hsub3.symm ▸ h2, hsub3'.symm ▸ h1⟩
        refine ⟨x - 2, h2.1, h3, hmem_of_bb (x - 2) h2.1 h3 ?_⟩
        have ha1 := hsub2 ▸ (compOfStart_backbone_step p hp h2.1 h3 h2).mp (hself (x - 2))
        exact hsub1 ▸ (compOfStart_backbone_step p hp h2.1 h3 h1).mp ha1
      · refine ⟨x - 1, h1.1, h2, hmem_of_bb (x - 1) h1.1 h2 ?_⟩
        exact hsub1 ▸ (compOfStart_backbone_step p hp h1.1 h2 h1).mp (hself (x - 1))
    · exact ⟨x, hx, h1, hmem_of_bb x hx h1 (hself x)⟩
  rcases hex with ⟨a, ha, hprev, hv⟩
  refine ⟨compOfStart p a, by rw [compOfStart_baseLabel]; exact p.pos_mu1 a ha,
    (compOfStart_subset p hp ha hprev).1, (compOfStart_subset p hp ha hprev).2, fun w ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨walk⟩; induction walk with
    | nil => exact hv
    | cons hadj _ ih => exact ih ((compOfStart_adj_iff p hp ha hprev hadj).mp hv)
  · intro hw
    exact (compOfStart_reachable_of_mem p hp ha hprev hv).symm.trans
      (compOfStart_reachable_of_mem p hp ha hprev hw)

/-- Connected-component formulation of **Proposition 5.4 (`\label{sixprop}`, `main.tex:489-498`)**:
every connected component `K` of `G'_p` is supported on `compVertexFinset p c`. -/
theorem sixprop_connectedComponent (p : NeighborlyPair) (hp : p.IsAdmissible)
    (K : (reducedGraph p).ConnectedComponent) :
    ∃ c : ReducedCompType, 1 ≤ c.baseLabel ∧
      compBackbone c ⊆ p.mu1 ∧ compHanging c ⊆ p.mu2 ∧
      ∀ w : GraphVertex p.mu1 p.mu2,
        (reducedGraph p).connectedComponentMk w = K ↔ w ∈ compVertexFinset p c := by
  induction K using SimpleGraph.ConnectedComponent.ind with
  | h v =>
    rcases sixprop p hp v with ⟨c, hbase, hbb, hhang, hiff⟩
    refine ⟨c, hbase, hbb, hhang, fun w ↦ ?_⟩
    rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm, hiff]

end Papers.arxiv_2307_06786

end
