module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Coloured and Dependent Planar Matchings of Random Bipartite Graphs",
arXiv:2301.04798 (v1), https://arxiv.org/abs/2301.04798. Original paper copyright (c) 2023
Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Planar, Rainbow, and Segmented Matchings in Complete Bipartite Graphs

Combinatorial foundations for planar matchings in `completeBipartiteGraph α β`, rainbow planar
matchings under edge labelings, and bottom `1`-regular subgraphs with segmented planar matchings.

## Main declarations

* `completeBipartiteEdgeEquiv`: equivalence `(completeBipartiteGraph α β).edgeSet ≃ α × β`.
* `matchingSize` and `IsPlanarBipartiteMatching`: edge-set cardinality
  `Nat.card W.edgeSet` and non-crossing bipartite matching predicate.
* `planarBipartiteMatchingEquivFinsetPair` and `natCard_planarBipartiteMatching_fin`: size-`m`
  planar matching bijection and count.
* `IsRainbowPlanarMatching`, `maxRainbowPlanarMatchingSize`, and
  `maxRainbowPlanarMatchingSizeWithout`: rainbow planar matchings, maximum size, diagonal lower
  bound, and `(1, 0)` leave-one-out self-bounding inequalities.
* `IsBottomOneRegular`, `subgraphOfEmbedding`, and `bottomOneRegularEquivEmbedding`:
  equivalence between bottom `1`-regular subgraphs and embeddings `Fin n ↪ Fin k`, of cardinality
  `k.descFactorial n`.
* `maxPlanarMatchingSize`, `bottomSegment`, `topSegment`, `HasSegmentHit`,
  `IsSegmentedPlanarMatching`, and `segmentedHitCount`: maximum planar matching
  size, LIS characterization, and ordered-block / segmented lower bounds.
* `figureOnePlanarMatching`: concrete `5`-edge planar matching benchmark on `K_{9,9}`.

## Source correspondence

* Section 2: `IsPlanarBipartiteMatching`, `matchingSize`, Figure 1
  (`\label{fig_match_ax}`, `figureOnePlanarMatching`), Definition 2.1 (`\label{def_2}`,
  `IsRainbowPlanarMatching`), `R_n` (`maxRainbowPlanarMatchingSize`), `\eqref{fn_c}`
  (`natCard_planarBipartiteMatching_fin_diag`), `card_image_diag_le_maxRainbowPlanarMatchingSize`,
  and `sum_sub_maxRainbowPlanarMatchingSizeWithout_le`.
* Section 3: `\mathcal{G}_{k,n}` (`IsBottomOneRegular`,
  `bottomOneRegularEquivEmbedding`, `natCard_bottomOneRegular_eq_descFactorial`), `T_n`
  (`maxPlanarMatchingSize`), LIS (`le_maxPlanarMatchingSize_subgraphOfEmbedding_iff`), and
  `\eqref{x_def}` (`IsSegmentedPlanarMatching`, `segmentedHitCount`,
  `segmentedHitCount_le_maxPlanarMatchingSize`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_04798

open SimpleGraph

/-! ### Complete bipartite graph edges and general matching utilities -/

section BipartiteEdges

variable {α β : Type*}

/-- Adjacency in `completeBipartiteGraph α β` is decidable without decidable equality on `α` or `β`,
since it depends only on `Sum` side tags. -/
scoped instance instDecidableRelCompleteBipartiteGraphAdj (α β : Type*) :
    DecidableRel (completeBipartiteGraph α β).Adj :=
  fun v w ↦ inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

@[scoped simp]
theorem not_adj_inl_inl (W : (completeBipartiteGraph α β).Subgraph) (i₁ i₂ : α) :
    ¬ W.Adj (Sum.inl i₁) (Sum.inl i₂) := fun h ↦ by simpa using W.adj_sub h

@[scoped simp]
theorem not_adj_inr_inr (W : (completeBipartiteGraph α β).Subgraph) (j₁ j₂ : β) :
    ¬ W.Adj (Sum.inr j₁) (Sum.inr j₂) := fun h ↦ by simpa using W.adj_sub h

/-- Canonical equivalence between the edge set of `completeBipartiteGraph α β` and `α × β`,
pairing the undirected edge `s(Sum.inl i, Sum.inr j)` with `(i, j)`. -/
def completeBipartiteEdgeEquiv (α β : Type*) : (completeBipartiteGraph α β).edgeSet ≃ α × β where
  toFun e := e.1.fromRelNdrec (sym := (completeBipartiteGraph α β).symm) e.2
    (fun
      | .inl i, .inr j, _ | .inr j, .inl i, _ => (i, j)
      | .inl _, .inl _, h | .inr _, .inr _, h => (by simp at h : False).elim)
    (by rintro (i | j) (i' | j') h <;> simp at h ⊢)
  invFun p := ⟨s(.inl p.1, .inr p.2), Or.inl ⟨rfl, rfl⟩⟩
  left_inv := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | h u v =>
    rcases u with i | j <;> rcases v with i' | j'
    · simp at he
    · rfl
    · exact Subtype.ext Sym2.eq_swap
    · simp at he
  right_inv := fun ⟨_, _⟩ ↦ rfl

@[simp, grind =]
theorem completeBipartiteEdgeEquiv_apply_inl_inr (i : α) (j : β)
    (h : s(Sum.inl i, Sum.inr j) ∈ (completeBipartiteGraph α β).edgeSet) :
    completeBipartiteEdgeEquiv α β ⟨s(Sum.inl i, Sum.inr j), h⟩ = (i, j) := rfl

@[simp, grind =]
theorem completeBipartiteEdgeEquiv_apply_inr_inl (j : β) (i : α)
    (h : s(Sum.inr j, Sum.inl i) ∈ (completeBipartiteGraph α β).edgeSet) :
    completeBipartiteEdgeEquiv α β ⟨s(Sum.inr j, Sum.inl i), h⟩ = (i, j) := rfl

@[simp, grind =]
theorem completeBipartiteEdgeEquiv_symm_apply (p : α × β) :
    (completeBipartiteEdgeEquiv α β).symm p =
      ⟨s(Sum.inl p.1, Sum.inr p.2), Or.inl ⟨rfl, rfl⟩⟩ := rfl

/-- `Nat.card` of `(completeBipartiteGraph α β).edgeSet` equals `Nat.card α * Nat.card β`. -/
theorem natCard_edgeSet_completeBipartiteGraph (α β : Type*) :
    Nat.card (completeBipartiteGraph α β).edgeSet = Nat.card α * Nat.card β := by
  rw [Nat.card_congr (completeBipartiteEdgeEquiv α β), Nat.card_prod]

/-- `Fintype.card` of `(completeBipartiteGraph α β).edgeSet` equals
`Fintype.card α * Fintype.card β`. -/
theorem card_edgeSet_completeBipartiteGraph [Fintype α] [Fintype β]
    [Fintype (completeBipartiteGraph α β).edgeSet] :
    Fintype.card (completeBipartiteGraph α β).edgeSet = Fintype.card α * Fintype.card β := by
  rw [← Fintype.card_prod, Fintype.card_congr (completeBipartiteEdgeEquiv α β)]

end BipartiteEdges

section GeneralMatching

variable {V : Type*} {G : SimpleGraph V}

/-- The empty subgraph `⊥` is a matching. -/
theorem IsMatching_bot : (⊥ : G.Subgraph).IsMatching := fun _ hv ↦ hv.elim

private theorem IsMatching_ext_edgeSet {M₁ M₂ : G.Subgraph}
    (h₁ : M₁.IsMatching) (h₂ : M₂.IsMatching) (h : M₁.edgeSet = M₂.edgeSet) : M₁ = M₂ :=
  Subgraph.IsMatching.injOn_edgeSet h₁ h₂ h

private theorem IsMatching_ext_adj {M₁ M₂ : G.Subgraph}
    (h₁ : M₁.IsMatching) (h₂ : M₂.IsMatching) (h : ∀ u v, M₁.Adj u v ↔ M₂.Adj u v) : M₁ = M₂ :=
  IsMatching_ext_edgeSet h₁ h₂ (Set.ext <| Sym2.ind h)

/-- Remove a set of edges `S` from a subgraph `W` and restrict `verts` to the support of the
remaining edges so that `Subgraph.IsMatching` is preserved. -/
def eraseEdges (W : G.Subgraph) (S : Set (Sym2 V)) : G.Subgraph :=
  (W.deleteEdges S).induce (W.deleteEdges S).support

theorem eraseEdges_def (W : G.Subgraph) (S : Set (Sym2 V)) :
    (eraseEdges W) S = (W.deleteEdges S).induce (W.deleteEdges S).support := rfl

@[simp]
theorem eraseEdges_verts (W : G.Subgraph) (S : Set (Sym2 V)) :
    ((eraseEdges W) S).verts = (W.deleteEdges S).support := rfl

@[simp, grind =]
theorem eraseEdges_adj (W : G.Subgraph) (S : Set (Sym2 V)) (u v : V) :
    ((eraseEdges W) S).Adj u v ↔ W.Adj u v ∧ s(u, v) ∉ S := by
  simp only [eraseEdges, Subgraph.induce_adj, Subgraph.mem_support, Subgraph.deleteEdges_adj]
  exact ⟨fun ⟨_, _, h⟩ ↦ h,
    fun h ↦ ⟨⟨v, h⟩, ⟨u, h.1.symm, fun hm ↦ h.2 (Sym2.eq_swap ▸ hm)⟩, h⟩⟩

@[simp]
theorem edgeSet_eraseEdges (W : G.Subgraph) (S : Set (Sym2 V)) :
    ((eraseEdges W) S).edgeSet = W.edgeSet \ S := by ext e; induction e using Sym2.ind; simp

theorem eraseEdges_le (W : G.Subgraph) (S : Set (Sym2 V)) : (eraseEdges W) S ≤ W :=
  ⟨(W.deleteEdges S).support_subset_verts, fun _ _ h ↦ (((eraseEdges_adj W) S _ _).mp h).1⟩

/-- Erasing edges via `eraseEdges` preserves `Subgraph.IsMatching`. -/
theorem IsMatching_eraseEdges {W : G.Subgraph} (hW : W.IsMatching)
    (S : Set (Sym2 V)) : ((eraseEdges W) S).IsMatching :=
  fun u ⟨v, huv⟩ ↦ ⟨v, ((eraseEdges_adj W) S u v).mpr huv,
    fun w huw ↦ (hW.eq_of_adj_left huv.1 (((eraseEdges_adj W) S u w).mp huw).1).symm⟩

/-- The size (number of edges) of a subgraph `W`, defined as `Nat.card W.edgeSet`. -/
noncomputable def matchingSize (W : G.Subgraph) : ℕ := Nat.card W.edgeSet

theorem matchingSize_def (W : G.Subgraph) : (matchingSize W) = Nat.card W.edgeSet := rfl

@[simp, grind =]
theorem matchingSize_bot : matchingSize (⊥ : G.Subgraph) = 0 := by simp [matchingSize]

@[simp]
theorem matchingSize_subgraphOfAdj {u v : V} (h : G.Adj u v) :
    matchingSize (G.subgraphOfAdj h) = 1 := by simp [matchingSize]

/-- Subgraph inclusion is monotone with respect to `matchingSize` on finite vertex types. -/
theorem matchingSize_mono [Finite V] {W₁ W₂ : G.Subgraph} (h : W₁ ≤ W₂) :
    (matchingSize W₁) ≤ (matchingSize W₂) := by
  simp only [matchingSize, Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard (Subgraph.edgeSet_mono h) (Set.toFinite _)

/-- Removing a single edge in `W.edgeSet` via `eraseEdges` decreases `matchingSize` by `1`. -/
theorem matchingSize_eraseEdges_singleton [Finite V] {W : G.Subgraph} {e : Sym2 V}
    (he : e ∈ W.edgeSet) : (matchingSize ((eraseEdges W) {e})) + 1 = (matchingSize W) := by
  simp only [matchingSize, edgeSet_eraseEdges, Nat.card_coe_set_eq]
  exact Set.ncard_sdiff_singleton_add_one he (Set.toFinite _)

/-- Every matching `W` on a finite vertex type contains a sub-matching `W' ≤ W` of any prescribed
size `m ≤ (matchingSize W)`. -/
theorem IsMatching_exists_le_matchingSize_eq [Finite V] {W : G.Subgraph}
    (hW : W.IsMatching) {m : ℕ} (hm : m ≤ (matchingSize W)) :
    ∃ W' ≤ W, W'.IsMatching ∧ (matchingSize W') = m := by
  have hfin : W.edgeSet.Finite := Set.toFinite W.edgeSet
  have hcard : hfin.toFinset.card = (matchingSize W) := by
    rw [matchingSize, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq (hcard ▸ hm)
  refine ⟨(eraseEdges W) (W.edgeSet \ (t : Set (Sym2 V))),
    (eraseEdges_le W) _, (IsMatching_eraseEdges hW) _, ?_⟩
  have hedge : ((eraseEdges W) (W.edgeSet \ (t : Set (Sym2 V)))).edgeSet = (t : Set (Sym2 V)) := by
    rw [edgeSet_eraseEdges, Set.sdiff_sdiff_right_self]
    exact Set.inter_eq_right.mpr fun e he ↦ hfin.mem_toFinset.mp (htsub he)
  rw [matchingSize, hedge, Nat.card_coe_set_eq, Set.ncard_coe_finset, htcard]

end GeneralMatching

section BipartiteMatchingCard

variable {α β : Type*}

/-- Equivalence between `W.edgeSet` and the set of adjacent `(i, j) : α × β` pairs for any
subgraph `W` of `completeBipartiteGraph α β`. -/
def edgeSetEquivAdjPairs (W : (completeBipartiteGraph α β).Subgraph) :
    W.edgeSet ≃ {p : α × β | W.Adj (Sum.inl p.1) (Sum.inr p.2)} where
  toFun := fun ⟨e, he⟩ ↦ ⟨completeBipartiteEdgeEquiv α β ⟨e, W.edgeSet_subset he⟩, by
    induction e using Sym2.ind with | h u v =>
    rcases u with i | j <;> rcases v with i' | j'
    · exact ((not_adj_inl_inl W) _ _ he).elim
    · exact he
    · exact he.symm
    · exact ((not_adj_inr_inr W) _ _ he).elim⟩
  invFun p := ⟨s(Sum.inl p.1.1, Sum.inr p.1.2), p.2⟩
  left_inv := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | h u v =>
    rcases u with i | j <;> rcases v with i' | j'
    · exact ((not_adj_inl_inl W) _ _ he).elim
    · rfl
    · exact Subtype.ext Sym2.eq_swap
    · exact ((not_adj_inr_inr W) _ _ he).elim
  right_inv _ := rfl

/-- `Nat.card` of adjacent `(i, j)` pairs of `W` equals `(matchingSize W)`. -/
theorem natCard_adjPairs_eq_matchingSize (W : (completeBipartiteGraph α β).Subgraph) :
    Nat.card {p : α × β | W.Adj (Sum.inl p.1) (Sum.inr p.2)} = (matchingSize W) :=
  (Nat.card_congr (edgeSetEquivAdjPairs W)).symm

/-- In a matching of `completeBipartiteGraph α β`, two matched edges agree on their left endpoints
if and only if they agree on their right endpoints. -/
theorem IsMatching_inl_eq_iff_inr_eq {W : (completeBipartiteGraph α β).Subgraph}
    (hW : W.IsMatching) {i₁ i₂ : α} {j₁ j₂ : β}
    (h₁ : W.Adj (Sum.inl i₁) (Sum.inr j₁)) (h₂ : W.Adj (Sum.inl i₂) (Sum.inr j₂)) :
    i₁ = i₂ ↔ j₁ = j₂ :=
  ⟨fun h ↦ Sum.inr.inj (hW.eq_of_adj_left (h ▸ h₁) h₂),
   fun h ↦ Sum.inl.inj (hW.eq_of_adj_right h₁ (h ▸ h₂))⟩

/-- Equivalence between matched pairs of a bipartite matching `W` and its matched left vertices. -/
noncomputable def IsMatching_adjPairsEquivLeft {W : (completeBipartiteGraph α β).Subgraph}
    (hW : W.IsMatching) :
    {p : α × β | W.Adj (Sum.inl p.1) (Sum.inr p.2)} ≃
      {i : α | ∃ j : β, W.Adj (Sum.inl i) (Sum.inr j)} :=
  Equiv.ofBijective (fun p ↦ ⟨p.1.1, p.1.2, p.2⟩)
    ⟨fun ⟨⟨_, _⟩, h₁⟩ ⟨⟨_, _⟩, h₂⟩ heq ↦ Subtype.ext (Prod.ext (congrArg Subtype.val heq)
      (((IsMatching_inl_eq_iff_inr_eq hW) h₁ h₂).mp (congrArg Subtype.val heq))),
     fun ⟨i, j, hij⟩ ↦ ⟨⟨(i, j), hij⟩, rfl⟩⟩

/-- Equivalence between matched pairs of a bipartite matching `W` and its matched right vertices. -/
noncomputable def IsMatching_adjPairsEquivRight {W : (completeBipartiteGraph α β).Subgraph}
    (hW : W.IsMatching) :
    {p : α × β | W.Adj (Sum.inl p.1) (Sum.inr p.2)} ≃
      {j : β | ∃ i : α, W.Adj (Sum.inl i) (Sum.inr j)} :=
  Equiv.ofBijective (fun p ↦ ⟨p.1.2, p.1.1, p.2⟩)
    ⟨fun ⟨⟨_, _⟩, h₁⟩ ⟨⟨_, _⟩, h₂⟩ heq ↦ Subtype.ext (Prod.ext
      (((IsMatching_inl_eq_iff_inr_eq hW) h₁ h₂).mpr (congrArg Subtype.val heq))
      (congrArg Subtype.val heq)),
     fun ⟨j, i, hij⟩ ↦ ⟨⟨(i, j), hij⟩, rfl⟩⟩

/-- `Nat.card` of matched left vertices of a matching `W` equals `(matchingSize W)`. -/
theorem IsMatching_natCard_leftMatched_eq_matchingSize
    {W : (completeBipartiteGraph α β).Subgraph} (hW : W.IsMatching) :
    Nat.card {i : α | ∃ j : β, W.Adj (Sum.inl i) (Sum.inr j)} = (matchingSize W) := by
  rw [← (natCard_adjPairs_eq_matchingSize W), ← Nat.card_congr (IsMatching_adjPairsEquivLeft hW)]

/-- `Nat.card` of matched right vertices of a matching `W` equals `(matchingSize W)`. -/
theorem IsMatching_natCard_rightMatched_eq_matchingSize
    {W : (completeBipartiteGraph α β).Subgraph} (hW : W.IsMatching) :
    Nat.card {j : β | ∃ i : α, W.Adj (Sum.inl i) (Sum.inr j)} = (matchingSize W) := by
  rw [← (natCard_adjPairs_eq_matchingSize W), ← Nat.card_congr (IsMatching_adjPairsEquivRight hW)]

/-- The finset of matched left vertices of `W : (completeBipartiteGraph α β).Subgraph`. -/
noncomputable def leftMatchedFinset [Finite α]
    (W : (completeBipartiteGraph α β).Subgraph) : Finset α :=
  (Set.toFinite {i : α | ∃ j : β, W.Adj (Sum.inl i) (Sum.inr j)}).toFinset

/-- The finset of matched right vertices of `W : (completeBipartiteGraph α β).Subgraph`. -/
noncomputable def rightMatchedFinset [Finite β]
    (W : (completeBipartiteGraph α β).Subgraph) : Finset β :=
  (Set.toFinite {j : β | ∃ i : α, W.Adj (Sum.inl i) (Sum.inr j)}).toFinset

@[simp, grind =]
theorem mem_leftMatchedFinset [Finite α]
    (W : (completeBipartiteGraph α β).Subgraph) (i : α) :
    i ∈ (leftMatchedFinset W) ↔ ∃ j : β, W.Adj (Sum.inl i) (Sum.inr j) := by
  simp [leftMatchedFinset]

@[simp, grind =]
theorem mem_rightMatchedFinset [Finite β]
    (W : (completeBipartiteGraph α β).Subgraph) (j : β) :
    j ∈ (rightMatchedFinset W) ↔ ∃ i : α, W.Adj (Sum.inl i) (Sum.inr j) := by
  simp [rightMatchedFinset]

@[simp]
theorem IsMatching_card_leftMatchedFinset [Finite α]
    {W : (completeBipartiteGraph α β).Subgraph} (hW : W.IsMatching) :
    (leftMatchedFinset W).card = (matchingSize W) := by
  rw [← (IsMatching_natCard_leftMatched_eq_matchingSize hW), Nat.card_coe_set_eq,
    leftMatchedFinset, ← Set.ncard_eq_toFinset_card]

@[simp]
theorem IsMatching_card_rightMatchedFinset [Finite β]
    {W : (completeBipartiteGraph α β).Subgraph} (hW : W.IsMatching) :
    (rightMatchedFinset W).card = (matchingSize W) := by
  rw [← (IsMatching_natCard_rightMatched_eq_matchingSize hW), Nat.card_coe_set_eq,
    rightMatchedFinset, ← Set.ncard_eq_toFinset_card]

/-- The size of any matching in `completeBipartiteGraph α β` is at most `Fintype.card α`. -/
theorem IsMatching_matchingSize_le_card_left [Fintype α]
    {W : (completeBipartiteGraph α β).Subgraph} (hW : W.IsMatching) :
    (matchingSize W) ≤ Fintype.card α :=
  (IsMatching_card_leftMatchedFinset hW) ▸ Finset.card_le_univ _

/-- The size of any matching in `completeBipartiteGraph α β` is at most `Fintype.card β`. -/
theorem IsMatching_matchingSize_le_card_right [Fintype β]
    {W : (completeBipartiteGraph α β).Subgraph} (hW : W.IsMatching) :
    (matchingSize W) ≤ Fintype.card β :=
  (IsMatching_card_rightMatchedFinset hW) ▸ Finset.card_le_univ _

end BipartiteMatchingCard

/-! ### Planar bipartite matchings and exact enumeration -/

section PlanarBipartiteMatching

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- A subgraph `W` of `completeBipartiteGraph α β` is a planar bipartite matching if it is a
matching and its matched edges are strictly order-preserving (`i₁ < i₂ → j₁ < j₂`). -/
def IsPlanarBipartiteMatching (W : (completeBipartiteGraph α β).Subgraph) : Prop :=
  W.IsMatching ∧ ∀ ⦃i₁ i₂ : α⦄ ⦃j₁ j₂ : β⦄,
    W.Adj (Sum.inl i₁) (Sum.inr j₁) → W.Adj (Sum.inl i₂) (Sum.inr j₂) → i₁ < i₂ → j₁ < j₂

theorem isPlanarBipartiteMatching_def (W : (completeBipartiteGraph α β).Subgraph) :
    (IsPlanarBipartiteMatching W) = (W.IsMatching ∧ ∀ ⦃i₁ i₂ : α⦄ ⦃j₁ j₂ : β⦄,
      W.Adj (Sum.inl i₁) (Sum.inr j₁) → W.Adj (Sum.inl i₂) (Sum.inr j₂) → i₁ < i₂ → j₁ < j₂) := rfl

@[simp, grind =]
theorem isPlanarBipartiteMatching_iff (W : (completeBipartiteGraph α β).Subgraph) :
    (IsPlanarBipartiteMatching W) ↔ W.IsMatching ∧ ∀ ⦃i₁ i₂ : α⦄ ⦃j₁ j₂ : β⦄,
      W.Adj (Sum.inl i₁) (Sum.inr j₁) → W.Adj (Sum.inl i₂) (Sum.inr j₂) → i₁ < i₂ → j₁ < j₂ :=
  Iff.rfl

theorem IsPlanarBipartiteMatching.isMatching
    {W : (completeBipartiteGraph α β).Subgraph} (hW : (IsPlanarBipartiteMatching W)) :
    W.IsMatching := hW.1

/-- The empty subgraph `⊥` is a planar bipartite matching. -/
theorem IsPlanarBipartiteMatching.bot :
    IsPlanarBipartiteMatching (⊥ : (completeBipartiteGraph α β).Subgraph) :=
  ⟨IsMatching_bot, fun _ _ _ _ h₁ _ _ ↦ h₁.elim⟩

/-- Any single-edge subgraph of `completeBipartiteGraph α β` is a planar bipartite matching. -/
theorem IsPlanarBipartiteMatching.subgraphOfAdj {u v : α ⊕ β}
    (h : (completeBipartiteGraph α β).Adj u v) :
    IsPlanarBipartiteMatching ((completeBipartiteGraph α β).subgraphOfAdj h) := by
  refine ⟨Subgraph.IsMatching.subgraphOfAdj h, fun i₁ i₂ j₁ j₂ h₁ h₂ hlt ↦ ?_⟩
  rw [subgraphOfAdj_adj] at h₁ h₂
  rcases Sym2.eq_iff.mp (h₁.symm.trans h₂) with ⟨hi, _⟩ | ⟨hi, _⟩
  · exact absurd (Sum.inl.inj hi) hlt.ne
  · exact nomatch hi

/-- In a planar bipartite matching, left endpoints are strictly ordered iff right endpoints are. -/
theorem IsPlanarBipartiteMatching.lt_iff_lt
    {W : (completeBipartiteGraph α β).Subgraph} (hW : (IsPlanarBipartiteMatching W))
    {i₁ i₂ : α} {j₁ j₂ : β}
    (h₁ : W.Adj (Sum.inl i₁) (Sum.inr j₁)) (h₂ : W.Adj (Sum.inl i₂) (Sum.inr j₂)) :
    i₁ < i₂ ↔ j₁ < j₂ := by
  refine ⟨hW.2 h₁ h₂, fun hj ↦ ?_⟩
  rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
  · exact hi
  · exact absurd (((IsMatching_inl_eq_iff_inr_eq hW.isMatching) h₁ h₂).mp rfl) hj.ne
  · exact absurd (hW.2 h₂ h₁ hi) (lt_asymm hj)

/-- In a planar bipartite matching, left endpoints coincide iff right endpoints coincide. -/
theorem IsPlanarBipartiteMatching.eq_iff_eq
    {W : (completeBipartiteGraph α β).Subgraph} (hW : (IsPlanarBipartiteMatching W))
    {i₁ i₂ : α} {j₁ j₂ : β}
    (h₁ : W.Adj (Sum.inl i₁) (Sum.inr j₁)) (h₂ : W.Adj (Sum.inl i₂) (Sum.inr j₂)) :
    i₁ = i₂ ↔ j₁ = j₂ := (IsMatching_inl_eq_iff_inr_eq hW.isMatching) h₁ h₂

/-- Any sub-matching `W' ≤ W` of a planar bipartite matching `W` is a planar bipartite matching. -/
theorem IsPlanarBipartiteMatching.of_le_of_isMatching
    {W W' : (completeBipartiteGraph α β).Subgraph}
    (hW : (IsPlanarBipartiteMatching W)) (hle : W' ≤ W) (hW' : W'.IsMatching) :
    (IsPlanarBipartiteMatching W') := ⟨hW', fun _ _ _ _ h₁ h₂ hlt ↦ hW.2 (hle.2 h₁) (hle.2 h₂) hlt⟩

/-- Erasing edges via `eraseEdges` preserves `IsPlanarBipartiteMatching`. -/
theorem IsPlanarBipartiteMatching.eraseEdges
    {W : (completeBipartiteGraph α β).Subgraph} (hW : (IsPlanarBipartiteMatching W))
    (S : Set (Sym2 (α ⊕ β))) : (IsPlanarBipartiteMatching ((eraseEdges W) S)) :=
  hW.of_le_of_isMatching ((eraseEdges_le W) S) ((IsMatching_eraseEdges hW.isMatching) S)

/-- Every planar bipartite matching `W` on finite vertex parts contains a planar sub-matching
`W' ≤ W` of any prescribed size `m ≤ (matchingSize W)`. -/
theorem IsPlanarBipartiteMatching.exists_le_matchingSize_eq
    [Finite α] [Finite β] {W : (completeBipartiteGraph α β).Subgraph}
    (hW : (IsPlanarBipartiteMatching W)) {m : ℕ} (hm : m ≤ (matchingSize W)) :
    ∃ W' ≤ W, (IsPlanarBipartiteMatching W') ∧ (matchingSize W') = m :=
  let ⟨W', hle, hW'm, hsize⟩ := (IsMatching_exists_le_matchingSize_eq hW.isMatching) hm
  ⟨W', hle, hW.of_le_of_isMatching hle hW'm, hsize⟩

/-- Construct a planar bipartite matching of size `m` from two order embeddings `f : Fin m ↪o α`
and `g : Fin m ↪o β`, pairing `Sum.inl (f r)` with `Sum.inr (g r)` for each `r : Fin m`. -/
def planarMatchingOfOrderEmb {m : ℕ} (f : Fin m ↪o α) (g : Fin m ↪o β) :
    (completeBipartiteGraph α β).Subgraph where
  verts := (Sum.inl '' Set.range f) ∪ (Sum.inr '' Set.range g)
  Adj u v := (∃ r : Fin m, u = Sum.inl (f r) ∧ v = Sum.inr (g r)) ∨
    (∃ r : Fin m, u = Sum.inr (g r) ∧ v = Sum.inl (f r))
  adj_sub := by rintro u v (⟨r, rfl, rfl⟩ | ⟨r, rfl, rfl⟩) <;> simp
  edge_vert := by
    rintro u v (⟨r, rfl, rfl⟩ | ⟨r, rfl, rfl⟩)
    · exact Or.inl ⟨f r, ⟨r, rfl⟩, rfl⟩
    · exact Or.inr ⟨g r, ⟨r, rfl⟩, rfl⟩
  symm.symm _ _ h := h.elim (fun ⟨r, hu, hv⟩ ↦ Or.inr ⟨r, hv, hu⟩)
    (fun ⟨r, hu, hv⟩ ↦ Or.inl ⟨r, hv, hu⟩)

@[simp]
theorem planarMatchingOfOrderEmb_verts {m : ℕ} (f : Fin m ↪o α) (g : Fin m ↪o β) :
    (planarMatchingOfOrderEmb f g).verts =
      (Sum.inl '' Set.range f) ∪ (Sum.inr '' Set.range g) := rfl

@[simp, grind =]
theorem planarMatchingOfOrderEmb_adj_inl_inr {m : ℕ} (f : Fin m ↪o α) (g : Fin m ↪o β)
    (i : α) (j : β) :
    (planarMatchingOfOrderEmb f g).Adj (Sum.inl i) (Sum.inr j) ↔
      ∃ r : Fin m, f r = i ∧ g r = j := by
  simp only [planarMatchingOfOrderEmb, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
    exists_false, or_false]
  exact exists_congr fun _ ↦ and_congr eq_comm eq_comm

@[simp, grind =]
theorem planarMatchingOfOrderEmb_adj_inr_inl {m : ℕ} (f : Fin m ↪o α) (g : Fin m ↪o β)
    (j : β) (i : α) :
    (planarMatchingOfOrderEmb f g).Adj (Sum.inr j) (Sum.inl i) ↔
      ∃ r : Fin m, f r = i ∧ g r = j := by
  rw [Subgraph.adj_comm, planarMatchingOfOrderEmb_adj_inl_inr]

private theorem mem_edgeSet_planarMatchingOfOrderEmb {m : ℕ} (f : Fin m ↪o α) (g : Fin m ↪o β)
    {e : Sym2 (α ⊕ β)} (he : e ∈ (planarMatchingOfOrderEmb f g).edgeSet) :
    ∃ r : Fin m, e = s(Sum.inl (f r), Sum.inr (g r)) := by
  induction e using Sym2.ind with | h u v =>
  rcases u with i | j <;> rcases v with i' | j'
  · exact ((not_adj_inl_inl (planarMatchingOfOrderEmb f g)) _ _ he).elim
  · obtain ⟨r, rfl, rfl⟩ := (planarMatchingOfOrderEmb_adj_inl_inr f g i j').mp he; exact ⟨r, rfl⟩
  · obtain ⟨r, rfl, rfl⟩ := (planarMatchingOfOrderEmb_adj_inr_inl f g j i').mp he
    exact ⟨r, Sym2.eq_swap⟩
  · exact ((not_adj_inr_inr (planarMatchingOfOrderEmb f g)) _ _ he).elim

/-- `planarMatchingOfOrderEmb f g` is a planar bipartite matching. -/
theorem isPlanarBipartiteMatching_planarMatchingOfOrderEmb {m : ℕ}
    (f : Fin m ↪o α) (g : Fin m ↪o β) :
    (IsPlanarBipartiteMatching (planarMatchingOfOrderEmb f g)) := by
  refine ⟨?_, fun i₁ i₂ j₁ j₂ h₁ h₂ hlt ↦ ?_⟩
  · rintro u (⟨_, ⟨r, rfl⟩, rfl⟩ | ⟨_, ⟨r, rfl⟩, rfl⟩)
    · refine ⟨Sum.inr (g r),
        (planarMatchingOfOrderEmb_adj_inl_inr f g _ _).mpr ⟨r, rfl, rfl⟩, ?_⟩
      rintro (i' | j') h
      · exact ((not_adj_inl_inl (planarMatchingOfOrderEmb f g)) _ _ h).elim
      · obtain ⟨r', hr', rfl⟩ := (planarMatchingOfOrderEmb_adj_inl_inr f g _ _).mp h
        rw [f.injective hr']
    · refine ⟨Sum.inl (f r),
        (planarMatchingOfOrderEmb_adj_inr_inl f g _ _).mpr ⟨r, rfl, rfl⟩, ?_⟩
      rintro (i' | j') h
      · obtain ⟨r', rfl, hr'⟩ := (planarMatchingOfOrderEmb_adj_inr_inl f g _ _).mp h
        rw [g.injective hr']
      · exact ((not_adj_inr_inr (planarMatchingOfOrderEmb f g)) _ _ h).elim
  · obtain ⟨r₁, rfl, rfl⟩ := (planarMatchingOfOrderEmb_adj_inl_inr f g _ _).mp h₁
    obtain ⟨r₂, rfl, rfl⟩ := (planarMatchingOfOrderEmb_adj_inl_inr f g _ _).mp h₂
    exact g.lt_iff_lt.mpr (f.lt_iff_lt.mp hlt)

/-- `planarMatchingOfOrderEmb f g` has `matchingSize` equal to `m`. -/
@[simp, grind =]
theorem matchingSize_planarMatchingOfOrderEmb {m : ℕ} (f : Fin m ↪o α) (g : Fin m ↪o β) :
    (matchingSize (planarMatchingOfOrderEmb f g)) = m := by
  rw [← (natCard_adjPairs_eq_matchingSize (planarMatchingOfOrderEmb f g))]
  have heq : {p : α × β | (planarMatchingOfOrderEmb f g).Adj (Sum.inl p.1) (Sum.inr p.2)} ≃
      Fin m :=
    (Equiv.ofBijective (fun r : Fin m ↦ ⟨(f r, g r), by simp⟩)
      ⟨fun r₁ r₂ h ↦ f.injective (congrArg (fun x ↦ x.1.1) h),
       fun ⟨⟨i, j⟩, hij⟩ ↦ by
         obtain ⟨r, rfl, rfl⟩ := (planarMatchingOfOrderEmb_adj_inl_inr f g i j).mp hij
         exact ⟨r, rfl⟩⟩).symm
  rw [Nat.card_congr heq, Nat.card_fin]

/-- `planarMatchingOfOrderEmb f g ≤ G` iff every paired edge belongs to `G`. -/
theorem planarMatchingOfOrderEmb_le_iff {m : ℕ} (f : Fin m ↪o α) (g : Fin m ↪o β)
    (G : (completeBipartiteGraph α β).Subgraph) :
    planarMatchingOfOrderEmb f g ≤ G ↔ ∀ r : Fin m, G.Adj (Sum.inl (f r)) (Sum.inr (g r)) := by
  refine ⟨fun h r ↦ h.2 ((planarMatchingOfOrderEmb_adj_inl_inr f g _ _).mpr ⟨r, rfl, rfl⟩),
    fun h ↦ ⟨?_, ?_⟩⟩
  · rintro u (⟨_, ⟨r, rfl⟩, rfl⟩ | ⟨_, ⟨r, rfl⟩, rfl⟩)
    · exact (h r).fst_mem
    · exact (h r).snd_mem
  · rintro (i | j) (i' | j') hadj
    · exact ((not_adj_inl_inl (planarMatchingOfOrderEmb f g)) _ _ hadj).elim
    · obtain ⟨r, rfl, rfl⟩ := (planarMatchingOfOrderEmb_adj_inl_inr f g _ _).mp hadj; exact h r
    · obtain ⟨r, rfl, rfl⟩ := (planarMatchingOfOrderEmb_adj_inr_inl f g _ _).mp hadj
      exact (h r).symm
    · exact ((not_adj_inr_inr (planarMatchingOfOrderEmb f g)) _ _ hadj).elim

end PlanarBipartiteMatching

section PlanarMatchingEquiv

section Equiv

variable {α β : Type*} [Finite α] [LinearOrder α] [Finite β] [LinearOrder β]

/-- Explicit equivalence between planar bipartite matchings of size `m` in
`completeBipartiteGraph α β` and pairs `(s, t)` of `m`-element finsets in `α` and `β`, pairing
`s.orderEmbOfFin hs` with `t.orderEmbOfFin ht`. -/
noncomputable def planarBipartiteMatchingEquivFinsetPair (m : ℕ) :
    {W : (completeBipartiteGraph α β).Subgraph //
      (IsPlanarBipartiteMatching W) ∧ (matchingSize W) = m} ≃
      {s : Finset α // s.card = m} × {t : Finset β // t.card = m} where
  toFun W :=
    (⟨leftMatchedFinset W.1, (IsMatching_card_leftMatchedFinset W.2.1.isMatching).trans W.2.2⟩,
     ⟨rightMatchedFinset W.1, (IsMatching_card_rightMatchedFinset W.2.1.isMatching).trans W.2.2⟩)
  invFun st :=
    ⟨planarMatchingOfOrderEmb (st.1.1.orderEmbOfFin st.1.2) (st.2.1.orderEmbOfFin st.2.2),
     isPlanarBipartiteMatching_planarMatchingOfOrderEmb _ _,
     matchingSize_planarMatchingOfOrderEmb _ _⟩
  left_inv := by
    rintro ⟨W, hWp, hm⟩; apply Subtype.ext; dsimp only
    set s := (leftMatchedFinset W); set t := (rightMatchedFinset W)
    have hs : s.card = m := (IsMatching_card_leftMatchedFinset hWp.isMatching).trans hm
    have ht : t.card = m := (IsMatching_card_rightMatchedFinset hWp.isMatching).trans hm
    refine IsMatching_ext_adj (isPlanarBipartiteMatching_planarMatchingOfOrderEmb
      (s.orderEmbOfFin hs) (t.orderEmbOfFin ht)).isMatching hWp.isMatching ?_
    have hex : ∀ r : Fin m, ∃ j : β, W.Adj (Sum.inl (s.orderEmbOfFin hs r)) (Sum.inr j) :=
      fun r ↦ ((mem_leftMatchedFinset W) _).mp (s.orderEmbOfFin_mem hs r)
    let g₀ : Fin m → β := fun r ↦ (hex r).choose
    have hg₀_adj : ∀ r : Fin m, W.Adj (Sum.inl (s.orderEmbOfFin hs r)) (Sum.inr (g₀ r)) :=
      fun r ↦ (hex r).choose_spec
    have hg₀_mem : ∀ r : Fin m, g₀ r ∈ t :=
      fun r ↦ ((mem_rightMatchedFinset W) _).mpr ⟨s.orderEmbOfFin hs r, hg₀_adj r⟩
    have hg₀_mono : StrictMono g₀ := fun r₁ r₂ hlt ↦
      hWp.2 (hg₀_adj r₁) (hg₀_adj r₂) ((s.orderEmbOfFin hs).lt_iff_lt.mpr hlt)
    have hg₀_eq : g₀ = t.orderEmbOfFin ht := Finset.orderEmbOfFin_unique ht hg₀_mem hg₀_mono
    have hadj_iff : ∀ (i : α) (j : β),
        (planarMatchingOfOrderEmb (s.orderEmbOfFin hs) (t.orderEmbOfFin ht)).Adj
          (Sum.inl i) (Sum.inr j) ↔ W.Adj (Sum.inl i) (Sum.inr j) := by
      intro i j; rw [planarMatchingOfOrderEmb_adj_inl_inr]
      refine ⟨fun ⟨r, hr₁, hr₂⟩ ↦ hr₁ ▸ hr₂ ▸ congrFun hg₀_eq r ▸ hg₀_adj r, fun hij ↦ ?_⟩
      have hi : i ∈ Set.range (s.orderEmbOfFin hs) := by
        rw [Finset.range_orderEmbOfFin]; exact ((mem_leftMatchedFinset W) i).mpr ⟨j, hij⟩
      obtain ⟨r, rfl⟩ := hi
      exact ⟨r, rfl, congrFun hg₀_eq r ▸
        ((IsMatching_inl_eq_iff_inr_eq hWp.isMatching) (hg₀_adj r) hij).mp rfl⟩
    rintro (i | j) (i' | j')
    · simp
    · exact hadj_iff i j'
    · rw [Subgraph.adj_comm, Subgraph.adj_comm W]; exact hadj_iff i' j
    · simp
  right_inv := by
    rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> ext x
    · simp only [mem_leftMatchedFinset, planarMatchingOfOrderEmb_adj_inl_inr]
      refine ⟨fun ⟨_, r, hr, _⟩ ↦ hr ▸ s.orderEmbOfFin_mem hs r, fun hx ↦ ?_⟩
      have hmem : x ∈ Set.range (s.orderEmbOfFin hs) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨r, rfl⟩ := hmem; exact ⟨t.orderEmbOfFin ht r, r, rfl, rfl⟩
    · simp only [mem_rightMatchedFinset, planarMatchingOfOrderEmb_adj_inl_inr]
      refine ⟨fun ⟨_, r, _, hr⟩ ↦ hr ▸ t.orderEmbOfFin_mem ht r, fun hx ↦ ?_⟩
      have hmem : x ∈ Set.range (t.orderEmbOfFin ht) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨r, rfl⟩ := hmem; exact ⟨s.orderEmbOfFin hs r, r, rfl, rfl⟩

@[simp]
theorem planarBipartiteMatchingEquivFinsetPair_apply_fst (m : ℕ)
    (W : {W : (completeBipartiteGraph α β).Subgraph //
      (IsPlanarBipartiteMatching W) ∧ (matchingSize W) = m}) :
    ((planarBipartiteMatchingEquivFinsetPair m W).1 : Finset α) = leftMatchedFinset W.1 := rfl

@[simp]
theorem planarBipartiteMatchingEquivFinsetPair_apply_snd (m : ℕ)
    (W : {W : (completeBipartiteGraph α β).Subgraph //
      (IsPlanarBipartiteMatching W) ∧ (matchingSize W) = m}) :
    ((planarBipartiteMatchingEquivFinsetPair m W).2 : Finset β) = rightMatchedFinset W.1 := rfl

@[simp]
theorem planarBipartiteMatchingEquivFinsetPair_symm_apply (m : ℕ)
    (st : {s : Finset α // s.card = m} × {t : Finset β // t.card = m}) :
    ((planarBipartiteMatchingEquivFinsetPair m).symm st :
      (completeBipartiteGraph α β).Subgraph) =
      planarMatchingOfOrderEmb (st.1.1.orderEmbOfFin st.1.2) (st.2.1.orderEmbOfFin st.2.2) := rfl

end Equiv

private theorem natCard_finset_card_eq (γ : Type*) [Fintype γ] (m : ℕ) :
    Nat.card {s : Finset γ // s.card = m} = (Fintype.card γ).choose m := by
  classical
  rw [Nat.card_congr
      { toFun := fun (s : {s : Finset γ // s.card = m}) ↦
          (⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩ :
            Finset.powersetCard m (Finset.univ : Finset γ))
        invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
    Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- The number of planar bipartite matchings of size `m` in `completeBipartiteGraph α β` equals
`(Fintype.card α).choose m * (Fintype.card β).choose m`. -/
theorem natCard_planarBipartiteMatching_eq {α β : Type*}
    [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β] (m : ℕ) :
    Nat.card {W : (completeBipartiteGraph α β).Subgraph //
      (IsPlanarBipartiteMatching W) ∧ (matchingSize W) = m} =
      (Fintype.card α).choose m * (Fintype.card β).choose m := by
  rw [Nat.card_congr (planarBipartiteMatchingEquivFinsetPair m), Nat.card_prod,
    natCard_finset_card_eq α m, natCard_finset_card_eq β m]

/-- Exact count of size-`m` planar matchings in `completeBipartiteGraph (Fin n) (Fin k)`. -/
theorem natCard_planarBipartiteMatching_fin (n k m : ℕ) :
    Nat.card {W : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph //
      (IsPlanarBipartiteMatching W) ∧ (matchingSize W) = m} = n.choose m * k.choose m := by
  simpa using natCard_planarBipartiteMatching_eq (α := Fin n) (β := Fin k) m

/-- Exact count of size-`m` planar matchings in `completeBipartiteGraph (Fin n) (Fin n)`. -/
theorem natCard_planarBipartiteMatching_fin_diag (n m : ℕ) :
    Nat.card {W : (completeBipartiteGraph (Fin n) (Fin n)).Subgraph //
      (IsPlanarBipartiteMatching W) ∧ (matchingSize W) = m} = (n.choose m) ^ 2 := by
  rw [natCard_planarBipartiteMatching_fin, sq]

end PlanarMatchingEquiv

section PlanarMatchingBenchmarks

/-- Construct the subgraph of `completeBipartiteGraph α β` spanned by a set `S` of vertex pairs
`(i, j) : α × β` (with no isolated vertices). -/
def bipartiteSubgraphOfPairs {α β : Type*} (S : Set (α × β)) :
    (completeBipartiteGraph α β).Subgraph where
  verts := (Sum.inl '' (Prod.fst '' S)) ∪ (Sum.inr '' (Prod.snd '' S))
  Adj u v := (∃ p ∈ S, u = Sum.inl p.1 ∧ v = Sum.inr p.2) ∨
    (∃ p ∈ S, u = Sum.inr p.2 ∧ v = Sum.inl p.1)
  adj_sub := by rintro u v (⟨p, _, rfl, rfl⟩ | ⟨p, _, rfl, rfl⟩) <;> simp
  edge_vert := by
    rintro u v (⟨p, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩)
    · exact Or.inl ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩
    · exact Or.inr ⟨p.2, ⟨p, hp, rfl⟩, rfl⟩
  symm.symm _ _ h := h.elim (fun ⟨p, hp, hu, hv⟩ ↦ Or.inr ⟨p, hp, hv, hu⟩)
    (fun ⟨p, hp, hu, hv⟩ ↦ Or.inl ⟨p, hp, hv, hu⟩)

@[simp, grind =]
theorem bipartiteSubgraphOfPairs_adj_inl_inr {α β : Type*} (S : Set (α × β)) (i : α) (j : β) :
    (bipartiteSubgraphOfPairs S).Adj (Sum.inl i) (Sum.inr j) ↔ (i, j) ∈ S := by
  simp only [bipartiteSubgraphOfPairs, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    and_false, exists_false, or_false]
  exact ⟨fun ⟨⟨_, _⟩, hp, hi, hj⟩ ↦ by cases hi; cases hj; exact hp,
    fun h ↦ ⟨(i, j), h, rfl, rfl⟩⟩

private theorem bipartiteSubgraphOfPairs_eq_planarMatchingOfOrderEmb {α β : Type*}
    [LinearOrder α] [LinearOrder β] {m : ℕ} (f : Fin m ↪o α) (g : Fin m ↪o β) :
    bipartiteSubgraphOfPairs (Set.range fun r : Fin m ↦ (f r, g r)) =
      planarMatchingOfOrderEmb f g := by
  ext u v
  · rcases u with i | j <;> simp [bipartiteSubgraphOfPairs]
  · rcases u with i | j <;> rcases v with i' | j' <;> simp [Subgraph.adj_comm]

/-- The illustrative planar matching on `completeBipartiteGraph (Fin 9) (Fin 9)` consisting of the
five non-crossing edges `(0, 1), (3, 2), (4, 4), (6, 5), (8, 6)`. -/
def figureOnePlanarMatching : (completeBipartiteGraph (Fin 9) (Fin 9)).Subgraph :=
  bipartiteSubgraphOfPairs {(0, 1), (3, 2), (4, 4), (6, 5), (8, 6)}

/-- Benchmark verification that `figureOnePlanarMatching` on `K_{9,9}` is a valid
`IsPlanarBipartiteMatching` of size `5`. -/
theorem isPlanarBipartiteMatching_figureOnePlanarMatching :
    (IsPlanarBipartiteMatching figureOnePlanarMatching) ∧
      (matchingSize figureOnePlanarMatching) = 5 := by
  have hf : StrictMono (![0, 3, 4, 6, 8] : Fin 5 → Fin 9) := by decide
  have hg : StrictMono (![1, 2, 4, 5, 6] : Fin 5 → Fin 9) := by decide
  let f₀ : Fin 5 ↪o Fin 9 := OrderEmbedding.ofStrictMono ![0, 3, 4, 6, 8] hf
  let g₀ : Fin 5 ↪o Fin 9 := OrderEmbedding.ofStrictMono ![1, 2, 4, 5, 6] hg
  have hset : ({(0, 1), (3, 2), (4, 4), (6, 5), (8, 6)} : Set (Fin 9 × Fin 9)) =
      Set.range fun r : Fin 5 ↦ (f₀ r, g₀ r) := by
    ext ⟨i, j⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Prod.mk.injEq,
      Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
    change ((i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 2) ∨ (i = 4 ∧ j = 4) ∨
        (i = 6 ∧ j = 5) ∨ i = 8 ∧ j = 6) ↔
      (0 = i ∧ 1 = j) ∨ (3 = i ∧ 2 = j) ∨ (4 = i ∧ 4 = j) ∨ (6 = i ∧ 5 = j) ∨ 8 = i ∧ 6 = j
    tauto
  rw [figureOnePlanarMatching, hset, bipartiteSubgraphOfPairs_eq_planarMatchingOfOrderEmb]
  exact ⟨isPlanarBipartiteMatching_planarMatchingOfOrderEmb f₀ g₀,
    matchingSize_planarMatchingOfOrderEmb f₀ g₀⟩

/-- Negative sanity check: the two crossing edges `(0, 1)` and `(1, 0)` in `K_{2,2}` form a valid
matching of size `2` that is not a planar bipartite matching. -/
theorem exists_isMatching_not_isPlanarBipartiteMatching :
    ∃ W : (completeBipartiteGraph (Fin 2) (Fin 2)).Subgraph,
      W.IsMatching ∧ (matchingSize W) = 2 ∧ ¬ (IsPlanarBipartiteMatching W) := by
  let W := bipartiteSubgraphOfPairs ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2))
  have hW : W.IsMatching := by
    rintro (i | j) _
    · refine ⟨Sum.inr (1 - i), by fin_cases i <;> simp [W], ?_⟩
      rintro (i' | j') hadj
      · exact ((not_adj_inl_inl W) _ _ hadj).elim
      · fin_cases i <;> fin_cases j' <;> simp [W] at hadj ⊢
    · refine ⟨Sum.inl (1 - j), by dsimp only; rw [Subgraph.adj_comm]; fin_cases j <;> simp [W], ?_⟩
      rintro (i' | j') hadj
      · rw [Subgraph.adj_comm] at hadj; fin_cases j <;> fin_cases i' <;> simp [W] at hadj ⊢
      · exact ((not_adj_inr_inr W) _ _ hadj).elim
  refine ⟨W, hW, ?_, fun hWp ↦ ?_⟩
  · rw [← (natCard_adjPairs_eq_matchingSize W)]
    have hset : {p : Fin 2 × Fin 2 | W.Adj (Sum.inl p.1) (Sum.inr p.2)} = {(0, 1), (1, 0)} := by
      ext ⟨i, j⟩; simp [W]
    rw [hset, Nat.card_coe_set_eq, Set.ncard_pair (by simp)]
  · have h01 : W.Adj (Sum.inl 0) (Sum.inr 1) := by simp [W]
    have h10 : W.Adj (Sum.inl 1) (Sum.inr 0) := by simp [W]
    exact absurd (hWp.2 h01 h10 (by omega)) (by omega)

end PlanarMatchingBenchmarks

/-! ### Rainbow planar matchings and `maxRainbowPlanarMatchingSize` -/

section RainbowPlanarMatching

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β]

/-- A subgraph `W` of `completeBipartiteGraph α β` is a rainbow planar matching under `c` if `W`
is a planar bipartite matching and `c` is injective on the edges of `W`. -/
def IsRainbowPlanarMatching (W : (completeBipartiteGraph α β).Subgraph)
    (c : (completeBipartiteGraph α β).EdgeLabeling γ) : Prop :=
  (IsPlanarBipartiteMatching W) ∧
    Set.InjOn c {e : (completeBipartiteGraph α β).edgeSet | (e : Sym2 (α ⊕ β)) ∈ W.edgeSet}

theorem isRainbowPlanarMatching_def (W : (completeBipartiteGraph α β).Subgraph)
    (c : (completeBipartiteGraph α β).EdgeLabeling γ) :
    (IsRainbowPlanarMatching W) c = ((IsPlanarBipartiteMatching W) ∧
      Set.InjOn c {e | (e : Sym2 (α ⊕ β)) ∈ W.edgeSet}) := rfl

@[simp, grind =]
theorem isRainbowPlanarMatching_iff (W : (completeBipartiteGraph α β).Subgraph)
    (c : (completeBipartiteGraph α β).EdgeLabeling γ) :
    (IsRainbowPlanarMatching W) c ↔ (IsPlanarBipartiteMatching W) ∧
      Set.InjOn c {e : (completeBipartiteGraph α β).edgeSet | (e : Sym2 (α ⊕ β)) ∈ W.edgeSet} :=
  Iff.rfl

theorem IsRainbowPlanarMatching.isPlanarBipartiteMatching
    {W : (completeBipartiteGraph α β).Subgraph} {c : (completeBipartiteGraph α β).EdgeLabeling γ}
    (hW : (IsRainbowPlanarMatching W) c) : (IsPlanarBipartiteMatching W) := hW.1

theorem IsRainbowPlanarMatching.isMatching
    {W : (completeBipartiteGraph α β).Subgraph} {c : (completeBipartiteGraph α β).EdgeLabeling γ}
    (hW : (IsRainbowPlanarMatching W) c) : W.IsMatching := hW.1.isMatching

/-- The empty subgraph `⊥` is a rainbow planar matching for any edge labeling `c`. -/
theorem IsRainbowPlanarMatching.bot (c : (completeBipartiteGraph α β).EdgeLabeling γ) :
    IsRainbowPlanarMatching (⊥ : (completeBipartiteGraph α β).Subgraph) c :=
  ⟨IsPlanarBipartiteMatching.bot, by simp [Set.InjOn]⟩

/-- Any single-edge subgraph of `completeBipartiteGraph α β` is a rainbow planar matching. -/
theorem IsRainbowPlanarMatching.subgraphOfAdj
    (c : (completeBipartiteGraph α β).EdgeLabeling γ) {u v : α ⊕ β}
    (h : (completeBipartiteGraph α β).Adj u v) :
    IsRainbowPlanarMatching ((completeBipartiteGraph α β).subgraphOfAdj h) c := by
  refine ⟨IsPlanarBipartiteMatching.subgraphOfAdj h, fun e₁ he₁ e₂ he₂ _ ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, edgeSet_subgraphOfAdj, Set.mem_singleton_iff] at he₁ he₂
  exact Subtype.ext (he₁.trans he₂.symm)

/-- Any sub-matching `W' ≤ W` of a rainbow planar matching `W` is a rainbow planar matching. -/
theorem IsRainbowPlanarMatching.of_le_of_isMatching
    {W W' : (completeBipartiteGraph α β).Subgraph} {c : (completeBipartiteGraph α β).EdgeLabeling γ}
    (hW : (IsRainbowPlanarMatching W) c) (hle : W' ≤ W) (hW' : W'.IsMatching) :
    (IsRainbowPlanarMatching W') c :=
  ⟨hW.1.of_le_of_isMatching hle hW', hW.2.mono fun _ he ↦ Subgraph.edgeSet_mono hle he⟩

/-- Erasing edges via `eraseEdges` preserves `IsRainbowPlanarMatching`. -/
theorem IsRainbowPlanarMatching.eraseEdges
    {W : (completeBipartiteGraph α β).Subgraph} {c : (completeBipartiteGraph α β).EdgeLabeling γ}
    (hW : (IsRainbowPlanarMatching W) c) (S : Set (Sym2 (α ⊕ β))) :
    (IsRainbowPlanarMatching ((eraseEdges W) S)) c :=
  hW.of_le_of_isMatching ((eraseEdges_le W) S) ((IsMatching_eraseEdges hW.isMatching) S)

/-- Every rainbow planar matching `W` on finite vertex parts contains a rainbow planar
sub-matching `W' ≤ W` of any prescribed size `m ≤ (matchingSize W)`. -/
theorem IsRainbowPlanarMatching.exists_le_matchingSize_eq [Finite α] [Finite β]
    {W : (completeBipartiteGraph α β).Subgraph} {c : (completeBipartiteGraph α β).EdgeLabeling γ}
    (hW : (IsRainbowPlanarMatching W) c) {m : ℕ} (hm : m ≤ (matchingSize W)) :
    ∃ W' ≤ W, (IsRainbowPlanarMatching W') c ∧ (matchingSize W') = m :=
  let ⟨W', hle, hW'm, hsize⟩ := (IsMatching_exists_le_matchingSize_eq hW.isMatching) hm
  ⟨W', hle, hW.of_le_of_isMatching hle hW'm, hsize⟩

/-- Maximum size of a rainbow planar matching in `completeBipartiteGraph α β` under `c`. -/
noncomputable def maxRainbowPlanarMatchingSize
    (c : (completeBipartiteGraph α β).EdgeLabeling γ) : ℕ :=
  sSup (matchingSize ''
    {W : (completeBipartiteGraph α β).Subgraph | (IsRainbowPlanarMatching W) c})

theorem maxRainbowPlanarMatchingSize_def (c : (completeBipartiteGraph α β).EdgeLabeling γ) :
    maxRainbowPlanarMatchingSize c = sSup (matchingSize ''
      {W : (completeBipartiteGraph α β).Subgraph | (IsRainbowPlanarMatching W) c}) := rfl

/-- Maximum size of a rainbow planar matching under `c` avoiding a specified edge `e`. -/
noncomputable def maxRainbowPlanarMatchingSizeWithout (e : (completeBipartiteGraph α β).edgeSet)
    (c : (completeBipartiteGraph α β).EdgeLabeling γ) : ℕ :=
  sSup (matchingSize '' {W : (completeBipartiteGraph α β).Subgraph |
    (IsRainbowPlanarMatching W) c ∧ (e : Sym2 (α ⊕ β)) ∉ W.edgeSet})

theorem maxRainbowPlanarMatchingSizeWithout_def (e : (completeBipartiteGraph α β).edgeSet)
    (c : (completeBipartiteGraph α β).EdgeLabeling γ) :
    maxRainbowPlanarMatchingSizeWithout e c = sSup (matchingSize ''
      {W : (completeBipartiteGraph α β).Subgraph |
        (IsRainbowPlanarMatching W) c ∧ (e : Sym2 (α ⊕ β)) ∉ W.edgeSet}) := rfl

/-- Coordinate-independence: `maxRainbowPlanarMatchingSizeWithout e c` depends only on `e' ≠ e`. -/
theorem maxRainbowPlanarMatchingSizeWithout_congr (e : (completeBipartiteGraph α β).edgeSet)
    {c₁ c₂ : (completeBipartiteGraph α β).EdgeLabeling γ} (h : ∀ e' ≠ e, c₁ e' = c₂ e') :
    maxRainbowPlanarMatchingSizeWithout e c₁ = maxRainbowPlanarMatchingSizeWithout e c₂ := by
  suffices hset : {W : (completeBipartiteGraph α β).Subgraph |
      (IsRainbowPlanarMatching W) c₁ ∧ (e : Sym2 (α ⊕ β)) ∉ W.edgeSet} =
      {W | (IsRainbowPlanarMatching W) c₂ ∧ (e : Sym2 (α ⊕ β)) ∉ W.edgeSet} by
    rw [maxRainbowPlanarMatchingSizeWithout, maxRainbowPlanarMatchingSizeWithout, hset]
  ext W; simp only [Set.mem_ofPred_eq, isRainbowPlanarMatching_iff]
  exact ⟨fun ⟨⟨hWp, hinj⟩, he⟩ ↦ ⟨⟨hWp, fun e₁ he₁ e₂ he₂ hc₂ ↦ hinj he₁ he₂
      (by rw [h e₁ (fun h' ↦ he (h' ▸ he₁)), h e₂ (fun h' ↦ he (h' ▸ he₂)), hc₂])⟩, he⟩,
    fun ⟨⟨hWp, hinj⟩, he⟩ ↦ ⟨⟨hWp, fun e₁ he₁ e₂ he₂ hc₁ ↦ hinj he₁ he₂
      (by rw [← h e₁ (fun h' ↦ he (h' ▸ he₁)), ← h e₂ (fun h' ↦ he (h' ▸ he₂)), hc₁])⟩, he⟩⟩

/-- Updating the color of edge `e` leaves `maxRainbowPlanarMatchingSizeWithout e` unchanged. -/
@[simp]
theorem maxRainbowPlanarMatchingSizeWithout_update (e : (completeBipartiteGraph α β).edgeSet)
    (c : (completeBipartiteGraph α β).EdgeLabeling γ) (col : γ) :
    maxRainbowPlanarMatchingSizeWithout e (Function.update c e col) =
      maxRainbowPlanarMatchingSizeWithout e c :=
  maxRainbowPlanarMatchingSizeWithout_congr e fun _ hne ↦ Function.update_of_ne hne col c

end RainbowPlanarMatching

section FiniteRainbowPlanarMatching

variable {α β γ : Type*} [Finite α] [LinearOrder α] [Finite β] [LinearOrder β]

/-- There exists a rainbow planar matching attaining `maxRainbowPlanarMatchingSize c`. -/
theorem exists_isRainbowPlanarMatching_matchingSize_eq
    (c : (completeBipartiteGraph α β).EdgeLabeling γ) :
    ∃ W : (completeBipartiteGraph α β).Subgraph,
      (IsRainbowPlanarMatching W) c ∧ (matchingSize W) = maxRainbowPlanarMatchingSize c := by
  obtain ⟨W, hW, heq⟩ := Nat.sSup_mem (s := matchingSize ''
      {W : (completeBipartiteGraph α β).Subgraph | (IsRainbowPlanarMatching W) c})
    ⟨0, ⊥, IsRainbowPlanarMatching.bot c, matchingSize_bot⟩
    (Set.toFinite _).bddAbove
  exact ⟨W, hW, heq⟩

/-- Every rainbow planar matching has size at most `maxRainbowPlanarMatchingSize c`. -/
theorem IsRainbowPlanarMatching.matchingSize_le
    {W : (completeBipartiteGraph α β).Subgraph} {c : (completeBipartiteGraph α β).EdgeLabeling γ}
    (hW : (IsRainbowPlanarMatching W) c) : (matchingSize W) ≤ maxRainbowPlanarMatchingSize c :=
  le_csSup (Set.toFinite _).bddAbove ⟨W, hW, rfl⟩

/-- `m ≤ maxRainbowPlanarMatchingSize c` iff some rainbow planar matching has size at least `m`. -/
theorem le_maxRainbowPlanarMatchingSize_iff (c : (completeBipartiteGraph α β).EdgeLabeling γ)
    (m : ℕ) :
    m ≤ maxRainbowPlanarMatchingSize c ↔
      ∃ W : (completeBipartiteGraph α β).Subgraph,
        (IsRainbowPlanarMatching W) c ∧ m ≤ (matchingSize W) :=
  ⟨fun hm ↦ let ⟨W, hW, heq⟩ := exists_isRainbowPlanarMatching_matchingSize_eq c
    ⟨W, hW, heq.symm ▸ hm⟩, fun ⟨_, hW, hm⟩ ↦ hm.trans hW.matchingSize_le⟩

/-- By edge-deletion heredity, `m ≤ maxRainbowPlanarMatchingSize c` iff there exists a rainbow
planar matching of exact size `m`. -/
theorem le_maxRainbowPlanarMatchingSize_iff_exists_eq
    (c : (completeBipartiteGraph α β).EdgeLabeling γ) (m : ℕ) :
    m ≤ maxRainbowPlanarMatchingSize c ↔
      ∃ W : (completeBipartiteGraph α β).Subgraph,
        (IsRainbowPlanarMatching W) c ∧ (matchingSize W) = m := by
  refine ⟨fun hm ↦ ?_, fun ⟨_, hW, heq⟩ ↦ heq ▸ hW.matchingSize_le⟩
  obtain ⟨W, hW, heq⟩ := exists_isRainbowPlanarMatching_matchingSize_eq c
  obtain ⟨W', -, hW', hsize⟩ := hW.exists_le_matchingSize_eq (heq.symm ▸ hm)
  exact ⟨W', hW', hsize⟩

/-- `maxRainbowPlanarMatchingSize c` is bounded above by the total number of available colors. -/
theorem maxRainbowPlanarMatchingSize_le_card_colors [Fintype γ]
    (c : (completeBipartiteGraph α β).EdgeLabeling γ) :
    maxRainbowPlanarMatchingSize c ≤ Fintype.card γ := by
  obtain ⟨W, hW, heq⟩ := exists_isRainbowPlanarMatching_matchingSize_eq c
  rw [← heq, matchingSize, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective
    (fun e : W.edgeSet ↦ c ⟨e.1, W.edgeSet_subset e.2⟩) fun e₁ e₂ hc ↦
      Subtype.ext (Subtype.mk.inj
        (@hW.2 ⟨e₁.1, W.edgeSet_subset e₁.2⟩ e₁.2 ⟨e₂.1, W.edgeSet_subset e₂.2⟩ e₂.2 hc))

/-- When both parts are nonempty, `1 ≤ maxRainbowPlanarMatchingSize c`. -/
theorem one_le_maxRainbowPlanarMatchingSize [Nonempty α] [Nonempty β]
    (c : (completeBipartiteGraph α β).EdgeLabeling γ) : 1 ≤ maxRainbowPlanarMatchingSize c := by
  obtain ⟨i⟩ := ‹Nonempty α›; obtain ⟨j⟩ := ‹Nonempty β›
  have hadj : (completeBipartiteGraph α β).Adj (Sum.inl i) (Sum.inr j) := Or.inl ⟨rfl, rfl⟩
  simpa using (IsRainbowPlanarMatching.subgraphOfAdj c hadj).matchingSize_le

/-- Attainment of `maxRainbowPlanarMatchingSizeWithout e c`. -/
theorem exists_isRainbowPlanarMatching_without_matchingSize_eq
    (e : (completeBipartiteGraph α β).edgeSet) (c : (completeBipartiteGraph α β).EdgeLabeling γ) :
    ∃ W : (completeBipartiteGraph α β).Subgraph,
      (IsRainbowPlanarMatching W) c ∧ (e : Sym2 (α ⊕ β)) ∉ W.edgeSet ∧
        (matchingSize W) = maxRainbowPlanarMatchingSizeWithout e c := by
  obtain ⟨W, ⟨hW, hne⟩, heq⟩ := Nat.sSup_mem (s := matchingSize ''
      {W : (completeBipartiteGraph α β).Subgraph |
        (IsRainbowPlanarMatching W) c ∧ (e : Sym2 (α ⊕ β)) ∉ W.edgeSet})
    ⟨0, ⊥, ⟨IsRainbowPlanarMatching.bot c, by simp⟩, matchingSize_bot⟩
    (Set.toFinite _).bddAbove
  exact ⟨W, hW, hne, heq⟩

/-- Any rainbow planar matching avoiding `e` has size at most
`maxRainbowPlanarMatchingSizeWithout e c`. -/
theorem IsRainbowPlanarMatching.matchingSize_le_without
    {W : (completeBipartiteGraph α β).Subgraph} {e : (completeBipartiteGraph α β).edgeSet}
    {c : (completeBipartiteGraph α β).EdgeLabeling γ}
    (hW : (IsRainbowPlanarMatching W) c) (he : (e : Sym2 (α ⊕ β)) ∉ W.edgeSet) :
    (matchingSize W) ≤ maxRainbowPlanarMatchingSizeWithout e c :=
  le_csSup (Set.toFinite _).bddAbove ⟨W, ⟨hW, he⟩, rfl⟩

/-- `maxRainbowPlanarMatchingSizeWithout e c` never exceeds `maxRainbowPlanarMatchingSize c`. -/
theorem maxRainbowPlanarMatchingSizeWithout_le (e : (completeBipartiteGraph α β).edgeSet)
    (c : (completeBipartiteGraph α β).EdgeLabeling γ) :
    maxRainbowPlanarMatchingSizeWithout e c ≤ maxRainbowPlanarMatchingSize c := by
  obtain ⟨W, hW, -, heq⟩ := exists_isRainbowPlanarMatching_without_matchingSize_eq e c
  exact heq ▸ hW.matchingSize_le

/-- Bounded unit jump: removing `e` decreases `maxRainbowPlanarMatchingSize` by at most `1`. -/
theorem maxRainbowPlanarMatchingSize_le_without_add_one (e : (completeBipartiteGraph α β).edgeSet)
    (c : (completeBipartiteGraph α β).EdgeLabeling γ) :
    maxRainbowPlanarMatchingSize c ≤ maxRainbowPlanarMatchingSizeWithout e c + 1 := by
  obtain ⟨W, hW, heq⟩ := exists_isRainbowPlanarMatching_matchingSize_eq c; rw [← heq]
  by_cases he : (e : Sym2 (α ⊕ β)) ∈ W.edgeSet
  · rw [← matchingSize_eraseEdges_singleton he]
    exact Nat.add_le_add_right ((hW.eraseEdges _).matchingSize_le_without (by simp)) 1
  · exact (hW.matchingSize_le_without he).trans (Nat.le_succ _)

end FiniteRainbowPlanarMatching

section RainbowCardBounds

/-- `maxRainbowPlanarMatchingSize c` is bounded above by `Fintype.card α`. -/
theorem maxRainbowPlanarMatchingSize_le_card_left {α β γ : Type*}
    [Fintype α] [LinearOrder α] [Finite β] [LinearOrder β]
    (c : (completeBipartiteGraph α β).EdgeLabeling γ) :
    maxRainbowPlanarMatchingSize c ≤ Fintype.card α := by
  obtain ⟨W, hW, heq⟩ := exists_isRainbowPlanarMatching_matchingSize_eq c
  exact heq ▸ (IsMatching_matchingSize_le_card_left hW.isMatching)

/-- `maxRainbowPlanarMatchingSize c` is bounded above by `Fintype.card β`. -/
theorem maxRainbowPlanarMatchingSize_le_card_right {α β γ : Type*}
    [Finite α] [LinearOrder α] [Fintype β] [LinearOrder β]
    (c : (completeBipartiteGraph α β).EdgeLabeling γ) :
    maxRainbowPlanarMatchingSize c ≤ Fintype.card β := by
  obtain ⟨W, hW, heq⟩ := exists_isRainbowPlanarMatching_matchingSize_eq c
  exact heq ▸ (IsMatching_matchingSize_le_card_right hW.isMatching)

/-- Vertical/diagonal lower bound: on `completeBipartiteGraph α α`, the number of distinct colors
on diagonal edges `s(Sum.inl i, Sum.inr i)` is at most `maxRainbowPlanarMatchingSize c`. -/
theorem natCard_range_diag_le_maxRainbowPlanarMatchingSize {α γ : Type*}
    [Finite α] [LinearOrder α] (c : (completeBipartiteGraph α α).EdgeLabeling γ) :
    Nat.card (Set.range fun i : α ↦ c ⟨s(Sum.inl i, Sum.inr i), Or.inl ⟨rfl, rfl⟩⟩) ≤
      maxRainbowPlanarMatchingSize c := by
  classical
  cases nonempty_fintype α
  let d : α → γ := fun i ↦ c ⟨s(Sum.inl i, Sum.inr i), Or.inl ⟨rfl, rfl⟩⟩
  let C : Finset γ := Finset.univ.image d
  let rep : C → α := fun y ↦ (Finset.mem_image.mp y.2).choose
  have hrep : ∀ y : C, d (rep y) = y.1 := fun y ↦ (Finset.mem_image.mp y.2).choose_spec.2
  have hrep_inj : Function.Injective rep := fun y₁ y₂ h ↦
    Subtype.ext (by rw [← hrep y₁, ← hrep y₂, h])
  let s : Finset α := Finset.univ.image rep
  have hscard : s.card = C.card := by
    rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_coe]
  let f := s.orderEmbOfFin hscard
  have hWrainbow : (IsRainbowPlanarMatching (planarMatchingOfOrderEmb f f)) c := by
    refine ⟨isPlanarBipartiteMatching_planarMatchingOfOrderEmb f f, ?_⟩
    rintro ⟨e₁, he₁⟩ h₁ ⟨e₂, he₂⟩ h₂ hceq; apply Subtype.ext
    obtain ⟨r₁, hr₁⟩ := mem_edgeSet_planarMatchingOfOrderEmb f f h₁
    obtain ⟨r₂, hr₂⟩ := mem_edgeSet_planarMatchingOfOrderEmb f f h₂
    have hc₁ : c ⟨e₁, he₁⟩ = d (f r₁) := congrArg c (Subtype.ext hr₁)
    have hc₂ : c ⟨e₂, he₂⟩ = d (f r₂) := congrArg c (Subtype.ext hr₂)
    have hd_eq : d (f r₁) = d (f r₂) := hc₁.symm.trans (hceq.trans hc₂)
    obtain ⟨y₁, -, hy₁⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem hscard r₁)
    obtain ⟨y₂, -, hy₂⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem hscard r₂)
    have hfeq : f r₁ = f r₂ := by
      have hy_eq : y₁ = y₂ := Subtype.ext (by rw [← hrep y₁, ← hrep y₂, hy₁, hy₂, hd_eq])
      exact hy₁.symm.trans (congrArg rep hy_eq |>.trans hy₂)
    rw [hr₁, hr₂, hfeq]
  have hrange : (C : Set γ) = Set.range d := by ext y; simp [C]
  rw [← hrange, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  simpa using hWrainbow.matchingSize_le

/-- Vertical/diagonal lower bound on `completeBipartiteGraph (Fin n) (Fin n)` in `Finset.image`
form. -/
theorem card_image_diag_le_maxRainbowPlanarMatchingSize {γ : Type*} [DecidableEq γ] {n : ℕ}
    (c : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling γ) :
    (Finset.univ.image
      (fun i : Fin n ↦ c ⟨s(Sum.inl i, Sum.inr i), Or.inl ⟨rfl, rfl⟩⟩)).card ≤
      maxRainbowPlanarMatchingSize c := by
  have hcoe : ((Finset.univ.image (fun i : Fin n ↦
      c ⟨s(Sum.inl i, Sum.inr i), Or.inl ⟨rfl, rfl⟩⟩) : Finset γ) : Set γ) =
      Set.range (fun i : Fin n ↦ c ⟨s(Sum.inl i, Sum.inr i), Or.inl ⟨rfl, rfl⟩⟩) := by ext y; simp
  rw [← Set.ncard_coe_finset, hcoe, ← Nat.card_coe_set_eq]
  exact natCard_range_diag_le_maxRainbowPlanarMatchingSize c

/-- `(1, 0)`-self-bounding inequality: summing the leave-one-out drops over all edges `e` of
`completeBipartiteGraph α β` yields at most `maxRainbowPlanarMatchingSize c`. -/
theorem sum_sub_maxRainbowPlanarMatchingSizeWithout_le {α β γ : Type*}
    [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
    (c : (completeBipartiteGraph α β).EdgeLabeling γ) :
    ∑ e : (completeBipartiteGraph α β).edgeSet,
      ((maxRainbowPlanarMatchingSize c : ℝ) - (maxRainbowPlanarMatchingSizeWithout e c : ℝ)) ≤
      (maxRainbowPlanarMatchingSize c : ℝ) := by
  classical
  obtain ⟨W, hW, heq⟩ := exists_isRainbowPlanarMatching_matchingSize_eq c
  have hterm : ∀ e : (completeBipartiteGraph α β).edgeSet,
      ((maxRainbowPlanarMatchingSize c : ℝ) - (maxRainbowPlanarMatchingSizeWithout e c : ℝ)) ≤
      if (e : Sym2 (α ⊕ β)) ∈ W.edgeSet then (1 : ℝ) else 0 := by
    intro e; split_ifs with he
    · exact sub_le_iff_le_add'.mpr
        (by exact_mod_cast maxRainbowPlanarMatchingSize_le_without_add_one e c)
    · rw [le_antisymm (maxRainbowPlanarMatchingSizeWithout_le e c)
        (heq ▸ hW.matchingSize_le_without he), sub_self]
  calc
    ∑ e : (completeBipartiteGraph α β).edgeSet,
        ((maxRainbowPlanarMatchingSize c : ℝ) - (maxRainbowPlanarMatchingSizeWithout e c : ℝ))
      ≤ ∑ e : (completeBipartiteGraph α β).edgeSet,
          if (e : Sym2 (α ⊕ β)) ∈ W.edgeSet then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun e _ ↦ hterm e
    _ = ((Finset.univ.filter fun e : (completeBipartiteGraph α β).edgeSet ↦
          (e : Sym2 (α ⊕ β)) ∈ W.edgeSet).card : ℝ) := by rw [Finset.sum_boole]
    _ = (maxRainbowPlanarMatchingSize c : ℝ) := by
        congr 1; rw [← heq, matchingSize, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr
          { toFun := fun e ↦ ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩
            invFun := fun e ↦ ⟨⟨e.1, W.edgeSet_subset e.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

end RainbowCardBounds

/-! ### Dependent `1`-regular subgraphs, `maxPlanarMatchingSize`, LIS, and segmented matchings -/

section BottomOneRegular

/-- A subgraph `G` of `completeBipartiteGraph α β` is bottom `1`-regular if it is spanning, each
bottom vertex is adjacent to a unique top vertex, and each top vertex is adjacent to at most one
bottom vertex. -/
def IsBottomOneRegular {α β : Type*} (G : (completeBipartiteGraph α β).Subgraph) : Prop :=
  G.verts = Set.univ ∧ (∀ i : α, ∃! j : β, G.Adj (Sum.inl i) (Sum.inr j)) ∧
    (∀ j : β, ∀ i₁ i₂ : α, G.Adj (Sum.inl i₁) (Sum.inr j) → G.Adj (Sum.inl i₂) (Sum.inr j) →
      i₁ = i₂)

theorem isBottomOneRegular_def {α β : Type*}
    (G : (completeBipartiteGraph α β).Subgraph) :
    (IsBottomOneRegular G) = (G.verts = Set.univ ∧
      (∀ i : α, ∃! j : β, G.Adj (Sum.inl i) (Sum.inr j)) ∧
      (∀ j : β, ∀ i₁ i₂ : α, G.Adj (Sum.inl i₁) (Sum.inr j) → G.Adj (Sum.inl i₂) (Sum.inr j) →
        i₁ = i₂)) := rfl

@[simp, grind =]
theorem isBottomOneRegular_iff {α β : Type*}
    (G : (completeBipartiteGraph α β).Subgraph) :
    (IsBottomOneRegular G) ↔ G.verts = Set.univ ∧
      (∀ i : α, ∃! j : β, G.Adj (Sum.inl i) (Sum.inr j)) ∧
      (∀ j : β, ∀ i₁ i₂ : α, G.Adj (Sum.inl i₁) (Sum.inr j) → G.Adj (Sum.inl i₂) (Sum.inr j) →
        i₁ = i₂) := Iff.rfl

/-- Spanning bottom `1`-regular subgraph of `completeBipartiteGraph α β` induced by `π : α ↪ β`. -/
def subgraphOfEmbedding {α β : Type*} (π : α ↪ β) : (completeBipartiteGraph α β).Subgraph where
  verts := Set.univ
  Adj u v := (∃ i : α, u = Sum.inl i ∧ v = Sum.inr (π i)) ∨
    (∃ i : α, u = Sum.inr (π i) ∧ v = Sum.inl i)
  adj_sub := by rintro u v (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩) <;> simp
  edge_vert _ := Set.mem_univ _
  symm.symm _ _ h := h.elim (fun ⟨i, hu, hv⟩ ↦ Or.inr ⟨i, hv, hu⟩)
    (fun ⟨i, hu, hv⟩ ↦ Or.inl ⟨i, hv, hu⟩)

@[simp]
theorem subgraphOfEmbedding_verts {α β : Type*} (π : α ↪ β) :
    (subgraphOfEmbedding π).verts = Set.univ := rfl

@[simp, grind =]
theorem subgraphOfEmbedding_adj_inl_inr {α β : Type*} (π : α ↪ β) (i : α) (j : β) :
    (subgraphOfEmbedding π).Adj (Sum.inl i) (Sum.inr j) ↔ π i = j := by
  simp only [subgraphOfEmbedding, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
    exists_false, or_false]
  exact ⟨fun ⟨_, hi', hj'⟩ ↦ hi' ▸ hj'.symm, fun h ↦ ⟨i, rfl, h.symm⟩⟩

@[simp, grind =]
theorem subgraphOfEmbedding_adj_inr_inl {α β : Type*} (π : α ↪ β) (j : β) (i : α) :
    (subgraphOfEmbedding π).Adj (Sum.inr j) (Sum.inl i) ↔ π i = j := by
  rw [Subgraph.adj_comm, subgraphOfEmbedding_adj_inl_inr]

/-- `subgraphOfEmbedding π` is bottom `1`-regular. -/
theorem isBottomOneRegular_subgraphOfEmbedding {α β : Type*} (π : α ↪ β) :
    (IsBottomOneRegular (subgraphOfEmbedding π)) :=
  ⟨rfl, fun i ↦ ⟨π i, (subgraphOfEmbedding_adj_inl_inr π i (π i)).mpr rfl,
     fun _ hj ↦ ((subgraphOfEmbedding_adj_inl_inr π i _).mp hj).symm⟩,
   fun _ _ _ h₁ h₂ ↦ π.injective (((subgraphOfEmbedding_adj_inl_inr π _ _).mp h₁).trans
     ((subgraphOfEmbedding_adj_inl_inr π _ _).mp h₂).symm)⟩

/-- Canonical equivalence between bottom `1`-regular subgraphs of
`completeBipartiteGraph (Fin n) (Fin k)` and embeddings `Fin n ↪ Fin k`. -/
noncomputable def bottomOneRegularEquivEmbedding (k n : ℕ) :
    {G : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph // (IsBottomOneRegular G)} ≃
      (Fin n ↪ Fin k) where
  toFun G := ⟨fun i ↦ (G.2.2.1 i).choose, by
    intro i₁ i₂ heq; dsimp only at heq
    exact G.2.2.2 _ i₁ i₂ (G.2.2.1 i₁).choose_spec.1 (heq ▸ (G.2.2.1 i₂).choose_spec.1)⟩
  invFun π := ⟨subgraphOfEmbedding π, isBottomOneRegular_subgraphOfEmbedding π⟩
  left_inv := by
    rintro ⟨G, hverts, hex, hinj⟩; apply Subtype.ext; ext u v
    · simp [hverts]
    · rcases u with i | j <;> rcases v with i' | j'
      · simp
      · simp only [subgraphOfEmbedding_adj_inl_inr]
        exact ⟨fun h ↦ h ▸ (hex i).choose_spec.1, fun h ↦ ((hex i).choose_spec.2 j' h).symm⟩
      · rw [Subgraph.adj_comm, Subgraph.adj_comm G]; simp only [subgraphOfEmbedding_adj_inl_inr]
        exact ⟨fun h ↦ h ▸ (hex i').choose_spec.1, fun h ↦ ((hex i').choose_spec.2 j h).symm⟩
      · simp
  right_inv π := by
    apply Function.Embedding.ext; intro i
    exact ((subgraphOfEmbedding_adj_inl_inr π i _).mp
      ((isBottomOneRegular_subgraphOfEmbedding π).2.1 i).choose_spec.1).symm

@[simp]
theorem bottomOneRegularEquivEmbedding_symm_apply (k n : ℕ) (π : Fin n ↪ Fin k) :
    ((bottomOneRegularEquivEmbedding k n).symm π :
      (completeBipartiteGraph (Fin n) (Fin k)).Subgraph) = subgraphOfEmbedding π := rfl

@[simp]
theorem adj_bottomOneRegularEquivEmbedding {k n : ℕ}
    (G : {G : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph // (IsBottomOneRegular G)})
    (i : Fin n) : G.1.Adj (Sum.inl i) (Sum.inr (bottomOneRegularEquivEmbedding k n G i)) :=
  (G.2.2.1 i).choose_spec.1

@[simp]
theorem bottomOneRegularEquivEmbedding_apply_eq_iff {k n : ℕ}
    (G : {G : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph // (IsBottomOneRegular G)})
    (i : Fin n) (j : Fin k) :
    bottomOneRegularEquivEmbedding k n G i = j ↔ G.1.Adj (Sum.inl i) (Sum.inr j) :=
  ⟨fun h ↦ h ▸ adj_bottomOneRegularEquivEmbedding G i,
   fun h ↦ ((G.2.2.1 i).choose_spec.2 j h).symm⟩

/-- The set of bottom `1`-regular subgraphs of `completeBipartiteGraph (Fin n) (Fin k)` has
cardinality `k.descFactorial n`. -/
theorem natCard_bottomOneRegular_eq_descFactorial (k n : ℕ) :
    Nat.card {G : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph // (IsBottomOneRegular G)} =
      k.descFactorial n := by
  rw [Nat.card_congr (bottomOneRegularEquivEmbedding k n), Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

end BottomOneRegular

section MaxPlanarMatchingSizeDefs

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Maximum size of a planar bipartite matching contained in `G`. -/
noncomputable def maxPlanarMatchingSize
    (G : (completeBipartiteGraph α β).Subgraph) : ℕ :=
  sSup (matchingSize ''
    {W : (completeBipartiteGraph α β).Subgraph | W ≤ G ∧ (IsPlanarBipartiteMatching W)})

theorem maxPlanarMatchingSize_def (G : (completeBipartiteGraph α β).Subgraph) :
    (maxPlanarMatchingSize G) = sSup (matchingSize ''
      {W : (completeBipartiteGraph α β).Subgraph | W ≤ G ∧ (IsPlanarBipartiteMatching W)}) := rfl

/-- Selecting one edge from each strictly ordered block `(B b, T b)` containing an edge of `G`
produces a planar bipartite matching `W ≤ G` supported inside the diagonal blocks. -/
theorem exists_planarMatching_of_orderedBlocks
    (G : (completeBipartiteGraph α β).Subgraph) {m : ℕ} (B : Fin m → Set α) (T : Fin m → Set β)
    [DecidablePred fun b : Fin m ↦ ∃ z ∈ B b, ∃ w ∈ T b, G.Adj (Sum.inl z) (Sum.inr w)]
    (hB : ∀ ⦃b₁ b₂ : Fin m⦄, b₁ < b₂ → ∀ z₁ ∈ B b₁, ∀ z₂ ∈ B b₂, z₁ < z₂)
    (hT : ∀ ⦃b₁ b₂ : Fin m⦄, b₁ < b₂ → ∀ w₁ ∈ T b₁, ∀ w₂ ∈ T b₂, w₁ < w₂) :
    ∃ W ≤ G, (IsPlanarBipartiteMatching W) ∧
      (∀ ⦃z : α⦄ ⦃w : β⦄, W.Adj (Sum.inl z) (Sum.inr w) → ∃ b : Fin m, z ∈ B b ∧ w ∈ T b) ∧
      (matchingSize W) =
        ∑ b : Fin m, if (∃ z ∈ B b, ∃ w ∈ T b, G.Adj (Sum.inl z) (Sum.inr w)) then 1 else 0 := by
  let H : Finset (Fin m) :=
    Finset.univ.filter fun b : Fin m ↦ ∃ z ∈ B b, ∃ w ∈ T b, G.Adj (Sum.inl z) (Sum.inr w)
  let emb : Fin H.card ↪o Fin m := H.orderEmbOfFin rfl
  have hemb : ∀ r : Fin H.card, ∃ z ∈ B (emb r), ∃ w ∈ T (emb r), G.Adj (Sum.inl z) (Sum.inr w) :=
    fun r ↦ (Finset.mem_filter.mp (H.orderEmbOfFin_mem rfl r)).2
  let zFn : Fin H.card → α := fun r ↦ (hemb r).choose
  have hzFn : ∀ r : Fin H.card, zFn r ∈ B (emb r) := fun r ↦ (hemb r).choose_spec.1
  let wFn : Fin H.card → β := fun r ↦ (hemb r).choose_spec.2.choose
  have hwFn : ∀ r : Fin H.card, wFn r ∈ T (emb r) := fun r ↦ (hemb r).choose_spec.2.choose_spec.1
  have hadj : ∀ r : Fin H.card, G.Adj (Sum.inl (zFn r)) (Sum.inr (wFn r)) :=
    fun r ↦ (hemb r).choose_spec.2.choose_spec.2
  let f : Fin H.card ↪o α := OrderEmbedding.ofStrictMono zFn fun _ _ hlt ↦
    hB (emb.lt_iff_lt.mpr hlt) _ (hzFn _) _ (hzFn _)
  let g : Fin H.card ↪o β := OrderEmbedding.ofStrictMono wFn fun _ _ hlt ↦
    hT (emb.lt_iff_lt.mpr hlt) _ (hwFn _) _ (hwFn _)
  refine ⟨planarMatchingOfOrderEmb f g, (planarMatchingOfOrderEmb_le_iff f g G).mpr hadj,
    isPlanarBipartiteMatching_planarMatchingOfOrderEmb f g,
    fun z w hzw ↦ let ⟨r, hr₁, hr₂⟩ := (planarMatchingOfOrderEmb_adj_inl_inr f g z w).mp hzw
      ⟨emb r, hr₁ ▸ hzFn r, hr₂ ▸ hwFn r⟩, ?_⟩
  rw [matchingSize_planarMatchingOfOrderEmb, Finset.sum_boole, Nat.cast_id]

end MaxPlanarMatchingSizeDefs

section MaxPlanarMatchingSizeFinite

variable {α β : Type*} [Finite α] [LinearOrder α] [Finite β] [LinearOrder β]

/-- Attainment: `G` contains a planar bipartite matching of size `(maxPlanarMatchingSize G)`. -/
theorem exists_isPlanarBipartiteMatching_matchingSize_eq
    (G : (completeBipartiteGraph α β).Subgraph) :
    ∃ W ≤ G, (IsPlanarBipartiteMatching W) ∧ (matchingSize W) = (maxPlanarMatchingSize G) := by
  obtain ⟨W, ⟨hle, hW⟩, heq⟩ := Nat.sSup_mem (s := matchingSize ''
      {W : (completeBipartiteGraph α β).Subgraph | W ≤ G ∧ (IsPlanarBipartiteMatching W)})
    ⟨0, ⊥, ⟨bot_le, IsPlanarBipartiteMatching.bot⟩, matchingSize_bot⟩
    (Set.toFinite _).bddAbove
  exact ⟨W, hle, hW, heq⟩

/-- Every planar bipartite matching `W ≤ G` has size at most `(maxPlanarMatchingSize G)`. -/
theorem IsPlanarBipartiteMatching.matchingSize_le_maxPlanarMatchingSize
    {G W : (completeBipartiteGraph α β).Subgraph}
    (hW : (IsPlanarBipartiteMatching W)) (hle : W ≤ G) :
    (matchingSize W) ≤ (maxPlanarMatchingSize G) :=
  le_csSup (Set.toFinite _).bddAbove ⟨W, ⟨hle, hW⟩, rfl⟩

/-- `m ≤ (maxPlanarMatchingSize G)` iff `G` contains a planar matching of size at least `m`. -/
theorem le_maxPlanarMatchingSize_iff
    (G : (completeBipartiteGraph α β).Subgraph) (m : ℕ) :
    m ≤ (maxPlanarMatchingSize G) ↔ ∃ W ≤ G, (IsPlanarBipartiteMatching W) ∧ m ≤ (matchingSize W) :=
  ⟨fun hm ↦ let ⟨W, hle, hW, heq⟩ := (exists_isPlanarBipartiteMatching_matchingSize_eq G)
    ⟨W, hle, hW, heq.symm ▸ hm⟩,
   fun ⟨_, hle, hW, hm⟩ ↦ hm.trans (hW.matchingSize_le_maxPlanarMatchingSize hle)⟩

/-- Hereditary characterization: `m ≤ (maxPlanarMatchingSize G)` iff `G` contains a planar bipartite
matching of exact size `m`. -/
theorem le_maxPlanarMatchingSize_iff_exists_eq
    (G : (completeBipartiteGraph α β).Subgraph) (m : ℕ) :
    m ≤ (maxPlanarMatchingSize G) ↔
      ∃ W ≤ G, (IsPlanarBipartiteMatching W) ∧ (matchingSize W) = m := by
  refine ⟨fun hm ↦ ?_,
    fun ⟨_, hle, hW, heq⟩ ↦ heq ▸ hW.matchingSize_le_maxPlanarMatchingSize hle⟩
  obtain ⟨W, hle, hW, heq⟩ := (exists_isPlanarBipartiteMatching_matchingSize_eq G)
  obtain ⟨W', hle', hW', hsize⟩ := hW.exists_le_matchingSize_eq (heq.symm ▸ hm)
  exact ⟨W', hle'.trans hle, hW', hsize⟩

/-- `maxPlanarMatchingSize` is monotone with respect to subgraph inclusion. -/
theorem maxPlanarMatchingSize_mono
    {G₁ G₂ : (completeBipartiteGraph α β).Subgraph} (h : G₁ ≤ G₂) :
    (maxPlanarMatchingSize G₁) ≤ (maxPlanarMatchingSize G₂) := by
  obtain ⟨W, hle, hW, heq⟩ := (exists_isPlanarBipartiteMatching_matchingSize_eq G₁)
  exact heq ▸ hW.matchingSize_le_maxPlanarMatchingSize (hle.trans h)

/-- Longest strictly increasing subsequence (LIS) characterization:
`m ≤ (maxPlanarMatchingSize (subgraphOfEmbedding π))` iff `π` admits an `m`-element finset `s` with
`StrictMonoOn π s`. -/
theorem le_maxPlanarMatchingSize_subgraphOfEmbedding_iff (π : α ↪ β) (m : ℕ) :
    m ≤ (maxPlanarMatchingSize (subgraphOfEmbedding π)) ↔
      ∃ s : Finset α, s.card = m ∧ StrictMonoOn π s := by
  rw [le_maxPlanarMatchingSize_iff_exists_eq]; refine ⟨?_, ?_⟩
  · rintro ⟨W, hle, hWp, hm⟩
    refine ⟨(leftMatchedFinset W), (IsMatching_card_leftMatchedFinset hWp.isMatching).trans hm,
      fun i₁ hi₁ i₂ hi₂ hlt ↦ ?_⟩
    rw [Finset.mem_coe, mem_leftMatchedFinset] at hi₁ hi₂
    obtain ⟨j₁, hj₁⟩ := hi₁; obtain ⟨j₂, hj₂⟩ := hi₂
    rw [(subgraphOfEmbedding_adj_inl_inr π i₁ j₁).mp (hle.2 hj₁),
      (subgraphOfEmbedding_adj_inl_inr π i₂ j₂).mp (hle.2 hj₂)]
    exact hWp.2 hj₁ hj₂ hlt
  · rintro ⟨s, hs, hmono⟩
    let f : Fin m ↪o α := s.orderEmbOfFin hs
    let g : Fin m ↪o β := OrderEmbedding.ofStrictMono (fun r ↦ π (f r)) fun r₁ r₂ hlt ↦
      hmono (s.orderEmbOfFin_mem hs r₁) (s.orderEmbOfFin_mem hs r₂) (f.lt_iff_lt.mpr hlt)
    exact ⟨planarMatchingOfOrderEmb f g,
      (planarMatchingOfOrderEmb_le_iff f g _).mpr fun _ ↦
        (subgraphOfEmbedding_adj_inl_inr π _ _).mpr rfl,
      isPlanarBipartiteMatching_planarMatchingOfOrderEmb f g,
      matchingSize_planarMatchingOfOrderEmb f g⟩

/-- Exact equality form of the LIS characterization of
`(maxPlanarMatchingSize (subgraphOfEmbedding π))`. -/
theorem maxPlanarMatchingSize_subgraphOfEmbedding_eq_iff (π : α ↪ β) (m : ℕ) :
    (maxPlanarMatchingSize (subgraphOfEmbedding π)) = m ↔
      (∃ s : Finset α, s.card = m ∧ StrictMonoOn π s) ∧
        ∀ s : Finset α, StrictMonoOn π s → s.card ≤ m := by
  refine ⟨fun h ↦ ⟨(le_maxPlanarMatchingSize_subgraphOfEmbedding_iff π m).mp h.symm.le,
    fun s hs ↦ ?_⟩, fun ⟨hex, hub⟩ ↦ le_antisymm ?_
      ((le_maxPlanarMatchingSize_subgraphOfEmbedding_iff π m).mpr hex)⟩
  · rw [← h, le_maxPlanarMatchingSize_subgraphOfEmbedding_iff]; exact ⟨s, rfl, hs⟩
  · obtain ⟨s, hs, hmono⟩ := (le_maxPlanarMatchingSize_subgraphOfEmbedding_iff π
      (maxPlanarMatchingSize (subgraphOfEmbedding π))).mp le_rfl
    exact hs ▸ hub s hmono

/-- General ordered-block lower bound: if `B` and `T` are strictly ordered families of bottom and
top blocks, then the number of blocks `(B b, T b)` containing an edge of `G` is at most
`(maxPlanarMatchingSize G)`. -/
theorem blockHitCount_le_maxPlanarMatchingSize
    (G : (completeBipartiteGraph α β).Subgraph) {m : ℕ} (B : Fin m → Set α) (T : Fin m → Set β)
    [DecidablePred fun b : Fin m ↦ ∃ z ∈ B b, ∃ w ∈ T b, G.Adj (Sum.inl z) (Sum.inr w)]
    (hB : ∀ ⦃b₁ b₂ : Fin m⦄, b₁ < b₂ → ∀ z₁ ∈ B b₁, ∀ z₂ ∈ B b₂, z₁ < z₂)
    (hT : ∀ ⦃b₁ b₂ : Fin m⦄, b₁ < b₂ → ∀ w₁ ∈ T b₁, ∀ w₂ ∈ T b₂, w₁ < w₂) :
    (∑ b : Fin m, if (∃ z ∈ B b, ∃ w ∈ T b, G.Adj (Sum.inl z) (Sum.inr w)) then 1 else 0) ≤
      (maxPlanarMatchingSize G) := by
  obtain ⟨W, hle, hWp, -, hsize⟩ := (exists_planarMatching_of_orderedBlocks G) B T hB hT
  exact hsize ▸ hWp.matchingSize_le_maxPlanarMatchingSize hle

end MaxPlanarMatchingSizeFinite

section MaxPlanarMatchingSizeCardBounds

/-- `(maxPlanarMatchingSize G)` is bounded above by `Fintype.card α`. -/
theorem maxPlanarMatchingSize_le_card_left {α β : Type*}
    [Fintype α] [LinearOrder α] [Finite β] [LinearOrder β]
    (G : (completeBipartiteGraph α β).Subgraph) : (maxPlanarMatchingSize G) ≤ Fintype.card α := by
  obtain ⟨W, -, hW, heq⟩ := (exists_isPlanarBipartiteMatching_matchingSize_eq G)
  exact heq ▸ (IsMatching_matchingSize_le_card_left hW.isMatching)

/-- `(maxPlanarMatchingSize G)` is bounded above by `Fintype.card β`. -/
theorem maxPlanarMatchingSize_le_card_right {α β : Type*}
    [Finite α] [LinearOrder α] [Fintype β] [LinearOrder β]
    (G : (completeBipartiteGraph α β).Subgraph) : (maxPlanarMatchingSize G) ≤ Fintype.card β := by
  obtain ⟨W, -, hW, heq⟩ := (exists_isPlanarBipartiteMatching_matchingSize_eq G)
  exact heq ▸ (IsMatching_matchingSize_le_card_right hW.isMatching)

/-- On `completeBipartiteGraph (Fin n) (Fin k)`, `(maxPlanarMatchingSize G) ≤ n`. -/
theorem maxPlanarMatchingSize_le_left {n k : ℕ}
    (G : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph) : (maxPlanarMatchingSize G) ≤ n := by
  simpa using (maxPlanarMatchingSize_le_card_left G)

/-- On `completeBipartiteGraph (Fin n) (Fin k)`, `(maxPlanarMatchingSize G) ≤ k`. -/
theorem maxPlanarMatchingSize_le_right {n k : ℕ}
    (G : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph) : (maxPlanarMatchingSize G) ≤ k := by
  simpa using (maxPlanarMatchingSize_le_card_right G)

end MaxPlanarMatchingSizeCardBounds

/-! ### Segmented planar matchings -/

section SegmentedPlanarMatching

/-- The `i`-th contiguous bottom segment `{z : Fin n | i * t ≤ z.1 ∧ z.1 < (i + 1) * t}`. -/
def bottomSegment (n t i : ℕ) : Set (Fin n) := {z : Fin n | i * t ≤ z.1 ∧ z.1 < (i + 1) * t}

theorem bottomSegment_def (n t i : ℕ) :
    bottomSegment n t i = {z : Fin n | i * t ≤ z.1 ∧ z.1 < (i + 1) * t} := rfl

@[simp, grind =]
theorem mem_bottomSegment {n t i : ℕ} {z : Fin n} :
    z ∈ bottomSegment n t i ↔ i * t ≤ z.1 ∧ z.1 < (i + 1) * t := Iff.rfl

/-- The `j`-th contiguous top segment `{w : Fin k | j * s ≤ w.1 ∧ w.1 < (j + 1) * s}`. -/
def topSegment (k s j : ℕ) : Set (Fin k) := {w : Fin k | j * s ≤ w.1 ∧ w.1 < (j + 1) * s}

theorem topSegment_def (k s j : ℕ) :
    topSegment k s j = {w : Fin k | j * s ≤ w.1 ∧ w.1 < (j + 1) * s} := rfl

@[simp, grind =]
theorem mem_topSegment {k s j : ℕ} {w : Fin k} :
    w ∈ topSegment k s j ↔ j * s ≤ w.1 ∧ w.1 < (j + 1) * s := Iff.rfl

/-- Event predicate that `G` has an edge between `bottomSegment n t i` and `topSegment k s i`. -/
def HasSegmentHit {n k : ℕ}
    (G : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph) (t s i : ℕ) : Prop :=
  ∃ z ∈ bottomSegment n t i, ∃ w ∈ topSegment k s i, G.Adj (Sum.inl z) (Sum.inr w)

theorem hasSegmentHit_def {n k : ℕ}
    (G : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph) (t s i : ℕ) :
    (HasSegmentHit G) t s i =
      (∃ z ∈ bottomSegment n t i, ∃ w ∈ topSegment k s i, G.Adj (Sum.inl z) (Sum.inr w)) := rfl

@[simp, grind =]
theorem hasSegmentHit_iff {n k : ℕ}
    (G : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph) (t s i : ℕ) :
    (HasSegmentHit G) t s i ↔
      ∃ z ∈ bottomSegment n t i, ∃ w ∈ topSegment k s i, G.Adj (Sum.inl z) (Sum.inr w) := Iff.rfl

/-- Segment-hit characterization for `subgraphOfEmbedding π`. -/
@[grind =]
theorem hasSegmentHit_subgraphOfEmbedding {n k : ℕ} (π : Fin n ↪ Fin k) (t s i : ℕ) :
    (HasSegmentHit (subgraphOfEmbedding π)) t s i ↔
      ∃ z : Fin n, i * t ≤ z.1 ∧ z.1 < (i + 1) * t ∧ i * s ≤ (π z).1 ∧ (π z).1 < (i + 1) * s := by
  simp only [hasSegmentHit_iff, mem_bottomSegment, mem_topSegment,
    subgraphOfEmbedding_adj_inl_inr]
  exact ⟨fun ⟨z, ⟨hz₁, hz₂⟩, _, ⟨hw₁, hw₂⟩, rfl⟩ ↦ ⟨z, hz₁, hz₂, hw₁, hw₂⟩,
    fun ⟨z, hz₁, hz₂, hπ₁, hπ₂⟩ ↦ ⟨z, ⟨hz₁, hz₂⟩, π z, ⟨hπ₁, hπ₂⟩, rfl⟩⟩

/-- A subgraph `W` of `completeBipartiteGraph (Fin n) (Fin k)` is a `(t, s)`-segmented planar
matching if `W` is a planar bipartite matching and every edge of `W` connects `bottomSegment n t i`
to `topSegment k s i` for some segment index `i < min (n / t) (k / s)`. -/
def IsSegmentedPlanarMatching {n k : ℕ}
    (W : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph) (t s : ℕ) : Prop :=
  (IsPlanarBipartiteMatching W) ∧ ∀ ⦃z : Fin n⦄ ⦃w : Fin k⦄, W.Adj (Sum.inl z) (Sum.inr w) →
    ∃ i < min (n / t) (k / s), z ∈ bottomSegment n t i ∧ w ∈ topSegment k s i

theorem isSegmentedPlanarMatching_def {n k : ℕ}
    (W : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph) (t s : ℕ) :
    (IsSegmentedPlanarMatching W) t s =
      ((IsPlanarBipartiteMatching W) ∧ ∀ ⦃z : Fin n⦄ ⦃w : Fin k⦄, W.Adj (Sum.inl z) (Sum.inr w) →
        ∃ i < min (n / t) (k / s), z ∈ bottomSegment n t i ∧ w ∈ topSegment k s i) := rfl

@[simp, grind =]
theorem isSegmentedPlanarMatching_iff {n k : ℕ}
    (W : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph) (t s : ℕ) :
    (IsSegmentedPlanarMatching W) t s ↔
      (IsPlanarBipartiteMatching W) ∧ ∀ ⦃z : Fin n⦄ ⦃w : Fin k⦄, W.Adj (Sum.inl z) (Sum.inr w) →
        ∃ i < min (n / t) (k / s), z ∈ bottomSegment n t i ∧ w ∈ topSegment k s i := Iff.rfl

theorem IsSegmentedPlanarMatching.isPlanarBipartiteMatching {n k : ℕ}
    {W : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph} {t s : ℕ}
    (hW : (IsSegmentedPlanarMatching W) t s) : (IsPlanarBipartiteMatching W) := hW.1

/-- Number of segment pairs `(bottomSegment n t i, topSegment k s i)` for
`0 ≤ i < min (n / t) (k / s)` containing at least one edge of `G`. -/
noncomputable def segmentedHitCount {n k : ℕ}
    (G : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph) (t s : ℕ) : ℕ := by
  classical
  exact ∑ i ∈ Finset.range (min (n / t) (k / s)), if (HasSegmentHit G) t s i then 1 else 0

theorem segmentedHitCount_def {n k : ℕ}
    (G : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph) (t s : ℕ)
    [DecidablePred ((HasSegmentHit G) t s)] :
    (segmentedHitCount G) t s =
      ∑ i ∈ Finset.range (min (n / t) (k / s)), if (HasSegmentHit G) t s i then 1 else 0 := by
  rw [segmentedHitCount]; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr

/-- When `n / t ≤ k / s`, `(segmentedHitCount G) t s` sums over `Finset.range (n / t)`. -/
theorem segmentedHitCount_eq_sum_range {n k : ℕ}
    (G : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph) {t s : ℕ}
    [DecidablePred ((HasSegmentHit G) t s)] (h : n / t ≤ k / s) :
    (segmentedHitCount G) t s =
      ∑ i ∈ Finset.range (n / t), if (HasSegmentHit G) t s i then 1 else 0 := by
  rw [(segmentedHitCount_def G) t s, Nat.min_eq_left h]

private theorem segment_strict_order {N w : ℕ} {i₁ i₂ : ℕ} (hlt : i₁ < i₂)
    {x₁ x₂ : Fin N} (hx₁ : i₁ * w ≤ x₁.1 ∧ x₁.1 < (i₁ + 1) * w)
    (hx₂ : i₂ * w ≤ x₂.1 ∧ x₂.1 < (i₂ + 1) * w) : x₁ < x₂ :=
  Fin.mk_lt_mk.mpr (lt_of_lt_of_le hx₁.2 ((Nat.mul_le_mul_right w hlt).trans hx₂.1))

/-- Every subgraph `G` of `completeBipartiteGraph (Fin n) (Fin k)` contains a `(t, s)`-segmented
planar matching of size `(segmentedHitCount G) t s`. -/
theorem exists_isSegmentedPlanarMatching_matchingSize_eq {n k : ℕ}
    (G : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph) (t s : ℕ) :
    ∃ W ≤ G, (IsSegmentedPlanarMatching W) t s ∧ (matchingSize W) = (segmentedHitCount G) t s := by
  classical
  let m := min (n / t) (k / s)
  obtain ⟨W, hle, hWp, hseg, hsize⟩ := (exists_planarMatching_of_orderedBlocks G)
    (fun b : Fin m ↦ bottomSegment n t b.1) (fun b : Fin m ↦ topSegment k s b.1)
    (fun _ _ hlt _ hz₁ _ hz₂ ↦ segment_strict_order hlt hz₁ hz₂)
    (fun _ _ hlt _ hw₁ _ hw₂ ↦ segment_strict_order hlt hw₁ hw₂)
  refine ⟨W, hle, ⟨hWp, fun _ _ hzw ↦ let ⟨b, hzb, hwb⟩ := hseg hzw; ⟨b.1, b.2, hzb, hwb⟩⟩, ?_⟩
  rw [hsize, (segmentedHitCount_def G) t s, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [hasSegmentHit_iff]

/-- Segmented planar matching lower bound: `(segmentedHitCount G) t s ≤ (maxPlanarMatchingSize G)`,
deduced via the general ordered-block bound `blockHitCount_le_maxPlanarMatchingSize`. -/
theorem segmentedHitCount_le_maxPlanarMatchingSize {n k : ℕ}
    (G : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph) (t s : ℕ) :
    (segmentedHitCount G) t s ≤ (maxPlanarMatchingSize G) := by
  classical
  let m := min (n / t) (k / s)
  have hle := (blockHitCount_le_maxPlanarMatchingSize G)
    (fun b : Fin m ↦ bottomSegment n t b.1) (fun b : Fin m ↦ topSegment k s b.1)
    (fun _ _ hlt _ hz₁ _ hz₂ ↦ segment_strict_order hlt hz₁ hz₂)
    (fun _ _ hlt _ hw₁ _ hw₂ ↦ segment_strict_order hlt hw₁ hw₂)
  have hsum : (segmentedHitCount G) t s = ∑ b : Fin m,
      if (∃ z ∈ bottomSegment n t b.1, ∃ w ∈ topSegment k s b.1, G.Adj (Sum.inl z) (Sum.inr w))
      then 1 else 0 := by
    rw [(segmentedHitCount_def G) t s, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [hasSegmentHit_iff]
  exact hsum ▸ hle

end SegmentedPlanarMatching

end Papers.arxiv_2301_04798
