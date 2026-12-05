module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, "On the maximum
   number of connected induced subgraphs of a graph", arXiv:2303.01964 (v1),
   https://arxiv.org/abs/2303.01964v1. Original paper copyright (c) 2023 Audace A. V. Dossou-Olory,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Papers.arxiv_2303_01964.ConnectedInducedSubgraphs

import Mathlib.Tactic.Ring

/-!
# Extremal Connected Induced Subgraph Counts for Independence, Vertex Cover, and Chromatic Number

This module formalizes the extremal characterizations of the maximum number $\eta(G)$ of connected
induced subgraphs among finite simple graphs of prescribed order $n$ with:
1. prescribed independence number $\alpha(G) = \alpha$, uniquely maximized by the split complete
   graph $H_{n, \alpha} = K_{n - \alpha} \vee \overline{K_\alpha}$
   (`splitCompleteGraph`),
2. prescribed vertex cover number $\beta(G) = \beta$, uniquely maximized by $H_{n, n - \beta}$ via
   Gallai's identity $\alpha(G) + \beta(G) = |V(G)|$, and
3. prescribed chromatic number $\chi(G) = l$, uniquely maximized by the Turán graph $T_{n, l}$
   (`SimpleGraph.turanGraph`).

## Main declarations

- **Gallai's identity**:
  `indepNum_add_vertexCoverNum`,
  `indepNum_add_toNat_vertexCoverNum`.
- **Split complete graph $H_{n, \alpha}$ and exact evaluations**:
  `splitCompleteGraph`, `splitCompleteGraph_def`,
  `splitCompleteGraph_adj`, `instDecidableRelSplitCompleteGraphAdj`,
  `splitCompleteGraph_zero_right`, `splitCompleteGraph_self`,
  `indepNum_splitCompleteGraph`, `vertexCoverNum_splitCompleteGraph`,
  `connectedInducedSubgraphCount_splitCompleteGraph`.
- **Extremal bounds for independence number and vertex cover number**:
  `connectedInducedSubgraphCount_lt_splitCompleteGraph_of_indepNum`,
  `connectedInducedSubgraphCount_lt_splitCompleteGraph_of_vertexCoverNum`.
- **Complete multipartite graphs by fiber map, dyadic convexity, and Turán graph**:
  `completeMultipartiteBy`, `completeMultipartiteBy_def`,
  `completeMultipartiteBy_adj`, `instDecidableRelCompleteMultipartiteByAdj`,
  `le_completeMultipartiteBy_of_coloring`,
  `connectedInducedSubgraphCount_completeMultipartiteBy`,
  `sum_two_pow_le_of_balanced`,
  `sum_two_pow_lt_of_balanced_of_not_balanced`,
  `forall_sum_two_pow_le_iff_balanced`,
  `nonempty_iso_completeMultipartiteBy_of_balanced`,
  `nonempty_iso_turanGraph_of_balanced`,
  `chromaticNumber_turanGraph`,
  `connectedInducedSubgraphCount_turanGraph`,
  `connectedInducedSubgraphCount_lt_turanGraph_of_chromaticNumber`.
- **Concrete order-$4$ realizations**:
  `indepNum_cycleGraph_four`, `vertexCoverNum_cycleGraph_four`,
  `not_nonempty_iso_cycleGraph_four_splitCompleteGraph`,
  `connectedInducedSubgraphCount_cycleGraph_four_lt_splitCompleteGraph`,
  `connectedInducedSubgraphCount_cycleGraph_four_lt_splitCompleteGraph_sub`,
  `chromaticNumber_starGraph_fin_four`,
  `not_nonempty_iso_starGraph_fin_four_turanGraph`,
  `connectedInducedSubgraphCount_starGraph_fin_four_lt_turanGraph`,
  `not_nonempty_iso_pathGraph_four_turanGraph`,
  `connectedInducedSubgraphCount_pathGraph_four_lt_turanGraph`.

## Source correspondence

- `arXiv:2303.01964v1`:
  - Section 1 (Preliminaries: independent sets, independence number $\alpha(G)$, vertex covers,
    vertex cover number $\beta(G)$, $l$-colorability, and chromatic number).
  - Section 2, Proposition 2.2 ($H_{n, \alpha}$ and $H_{n, n - \beta}$ uniquely maximize $\eta(G)$
    for fixed order and independence number or vertex cover number, together with Gallai's identity
    $\alpha + \beta = n$).
  - Section 2, Theorem 2.4 (Turán graph $T_{n, l}$ uniquely maximizes $\eta(G)$ for fixed order $n$
    and chromatic number $l$).

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2303_01964

open SimpleGraph

/-! ### Gallai's identity for independence and vertex cover numbers -/

section Gallai

/-- Gallai's identity in `ℕ∞`: for every simple graph `G` on a finite vertex type `V`, the sum of
the independence number and the vertex cover number equals the cardinality of `V`. -/
theorem indepNum_add_vertexCoverNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G.indepNum : ℕ∞) + G.vertexCoverNum = ENat.card V := by
  classical
  have := Fintype.ofFinite V
  rw [ENat.card_eq_coe_fintype_card]
  apply le_antisymm
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    have hcov : G.IsVertexCover (↑(sᶜ : Finset V) : Set V) := by
      rw [Finset.coe_compl, isVertexCover_compl]
      exact hs.isIndepSet
    have hle := hcov.vertexCoverNum_le
    rw [Set.encard_coe_eq_coe_finsetCard] at hle
    have hcard : #s + #(sᶜ) = Fintype.card V := Finset.card_add_card_compl s
    calc
      (G.indepNum : ℕ∞) + G.vertexCoverNum
        ≤ (#s : ℕ∞) + (#(sᶜ) : ℕ∞) := by
          rw [← hs.card_eq]
          exact add_le_add_right hle _
      _ = ((#s + #(sᶜ) : ℕ) : ℕ∞) := (Nat.cast_add #s #(sᶜ)).symm
      _ = (Fintype.card V : ℕ∞) := by rw [hcard]
  · obtain ⟨c, hc_card, hc_cov⟩ := vertexCoverNum_exists G
    let t : Finset V := c.toFinset
    have ht_coe : (t : Set V) = c := Set.coe_toFinset c
    have ht_card : (#t : ℕ∞) = G.vertexCoverNum := by
      rw [← Set.encard_coe_eq_coe_finsetCard, ht_coe, hc_card]
    have hind : G.IsIndepSet (↑(tᶜ : Finset V) : Set V) := by
      rw [Finset.coe_compl, ht_coe, isIndepSet_compl_iff_isVertexCover]
      exact hc_cov
    have hle : #(tᶜ) ≤ G.indepNum := hind.card_le_indepNum
    have hcard : #(tᶜ) + #t = Fintype.card V := by
      rw [add_comm, Finset.card_add_card_compl]
    calc
      (Fintype.card V : ℕ∞) = ((#(tᶜ) + #t : ℕ) : ℕ∞) := by rw [hcard]
      _ = (#(tᶜ) : ℕ∞) + (#t : ℕ∞) := Nat.cast_add _ _
      _ ≤ (G.indepNum : ℕ∞) + G.vertexCoverNum := by
        rw [ht_card]
        exact add_le_add_left (Nat.cast_le.mpr hle) _

/-- Natural-number form of Gallai's identity $\alpha(G) + \beta(G) = |V(G)|$ on a finite vertex
type. -/
theorem indepNum_add_toNat_vertexCoverNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.indepNum + G.vertexCoverNum.toNat = Nat.card V := by
  have h := (indepNum_add_vertexCoverNum G)
  rw [ENat.card_eq_coe_natCard, ← ENat.natCast_toNat vertexCoverNum_ne_top_of_finite,
    ← Nat.cast_add, Nat.cast_inj] at h
  exact h

end Gallai

/-! ### Split complete graph $H_{n, \alpha}$ and extremal bounds -/

section SplitCompleteGraph

/-- The split complete graph $H_{n, \alpha} = K_{n - \alpha} \vee \overline{K_\alpha}$ on `Fin n`,
whose first `n - α` vertices form a clique of universal vertices and whose remaining `α` vertices
form an independent set adjacent to every vertex of the clique. -/
def splitCompleteGraph (n α : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (i.val < n - α ∨ j.val < n - α)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Explicit structure unfolding of `splitCompleteGraph`. -/
theorem splitCompleteGraph_def (n α : ℕ) :
    splitCompleteGraph n α =
      { Adj := fun i j ↦ i ≠ j ∧ (i.val < n - α ∨ j.val < n - α)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := (rfl)

@[simp, grind =] theorem splitCompleteGraph_adj {n α : ℕ} {i j : Fin n} :
    (splitCompleteGraph n α).Adj i j ↔ i ≠ j ∧ (i.val < n - α ∨ j.val < n - α) := .rfl

/-- Decidable adjacency relation on `splitCompleteGraph n α`. -/
instance instDecidableRelSplitCompleteGraphAdj (n α : ℕ) :
    DecidableRel (splitCompleteGraph n α).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ (i.val < n - α ∨ j.val < n - α)))

@[simp] theorem splitCompleteGraph_zero_right (n : ℕ) : splitCompleteGraph n 0 = ⊤ := by
  ext i j; simp [i.isLt]

@[simp] theorem splitCompleteGraph_self (n : ℕ) : splitCompleteGraph n n = ⊥ := by
  ext i j; simp

private def splitIndepEquiv {n α : ℕ} (hle : α ≤ n) :
    Fin α ≃ ({i : Fin n | n - α ≤ i.val} : Set (Fin n)) where
  toFun k := ⟨⟨n - α + k.val, by omega⟩, by dsimp; omega⟩
  invFun i := ⟨i.1.val - (n - α), by have := i.1.isLt; have : n - α ≤ i.1.val := i.2; omega⟩
  left_inv k := by ext; dsimp; omega
  right_inv i := by ext; dsimp; have : n - α ≤ i.1.val := i.2; omega

private lemma natCard_splitIndep {n α : ℕ} (hle : α ≤ n) :
    Nat.card ({i : Fin n | n - α ≤ i.val} : Set (Fin n)) = α := by
  rw [← Nat.card_congr (splitIndepEquiv hle), Nat.card_fin]

private lemma isIndepSet_splitIndep (n α : ℕ) :
    (splitCompleteGraph n α).IsIndepSet {i : Fin n | n - α ≤ i.val} := by
  intro i hi j hj _ hadj
  have hi' : n - α ≤ i.val := hi
  have hj' : n - α ≤ j.val := hj
  rw [splitCompleteGraph_adj] at hadj
  rcases hadj.2 with h | h <;> omega

/-- For $1 \le \alpha \le n$, the split complete graph $H_{n, \alpha}$ has independence number
$\alpha$. -/
theorem indepNum_splitCompleteGraph {n α : ℕ} (hα : 1 ≤ α) (hle : α ≤ n) :
    (splitCompleteGraph n α).indepNum = α := by
  classical
  let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ n - α ≤ i.val
  have hI_coe : (I : Set (Fin n)) = {i : Fin n | n - α ≤ i.val} := by ext i; simp [I]
  have hI_card : #I = α := by
    have hcard := natCard_splitIndep hle
    rwa [← hI_coe, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hcard
  have hI_indep : (splitCompleteGraph n α).IsIndepSet (I : Set (Fin n)) :=
    hI_coe ▸ isIndepSet_splitIndep n α
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (splitCompleteGraph n α).exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    by_cases hex : ∃ u ∈ S, u.val < n - α
    · obtain ⟨u, huS, hu⟩ := hex
      have hsub : S ⊆ {u} := by
        intro v hvS
        rw [Finset.mem_singleton]
        by_contra hvu
        exact hS.isIndepSet huS hvS (Ne.symm hvu) ⟨Ne.symm hvu, .inl hu⟩
      exact le_trans (Finset.card_le_card hsub) (by simpa using hα)
    · push Not at hex
      have hsub : S ⊆ I := fun v hvS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hex v hvS⟩
      exact hI_card ▸ Finset.card_le_card hsub
  · exact hI_card ▸ hI_indep.card_le_indepNum

/-- For $\beta < n$, the split complete graph $H_{n, n - \beta}$ has vertex cover number $\beta$. -/
theorem vertexCoverNum_splitCompleteGraph {n β : ℕ} (hβ : β < n) :
    (splitCompleteGraph n (n - β)).vertexCoverNum = β := by
  have hind : (splitCompleteGraph n (n - β)).indepNum = n - β :=
    indepNum_splitCompleteGraph (by omega) (Nat.sub_le n β)
  have hgal := indepNum_add_toNat_vertexCoverNum (splitCompleteGraph n (n - β))
  rw [hind, Nat.card_fin] at hgal
  have htoNat : (splitCompleteGraph n (n - β)).vertexCoverNum.toNat = β := by omega
  rw [← ENat.natCast_toNat vertexCoverNum_ne_top_of_finite, htoNat]

private def powersetSubsetEquiv {V : Type*} (A : Set V) :
    Set A ≃ {S : Set V | S ⊆ A} where
  toFun T := ⟨Subtype.val '' T, Subtype.coe_image_subset A T⟩
  invFun S := Subtype.val ⁻¹' S.1
  left_inv T := Set.preimage_image_eq T Subtype.val_injective
  right_inv S := Subtype.ext (by
    dsimp only
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr S.2])

/-- For $\alpha \le n$, the number of connected induced subgraphs of $H_{n, \alpha}$ is
$2^n - 2^\alpha + \alpha$. -/
theorem connectedInducedSubgraphCount_splitCompleteGraph {n α : ℕ} (hle : α ≤ n) :
    connectedInducedSubgraphCount (splitCompleteGraph n α) = 2 ^ n - 2 ^ α + α := by
  let I : Set (Fin n) := {i : Fin n | n - α ≤ i.val}
  let P : Set (Set (Fin n)) := {S : Set (Fin n) | S ⊆ I}
  let Q : Set (Set (Fin n)) := Set.range (fun v : I ↦ ({v.1} : Set (Fin n)))
  have heq : (connectedInducedSubgraphSet (splitCompleteGraph n α)) = Pᶜ ∪ Q := by
    ext S
    simp only [P, Q, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_range,
      Subtype.exists]
    by_cases hSI : S ⊆ I
    · simp only [hSI, not_true_eq_false, false_or]
      have hind : (splitCompleteGraph n α).IsIndepSet S := (isIndepSet_splitIndep n α).mono hSI
      rw [mem_connectedInducedSubgraphSet_iff_of_isIndepSet hind]
      exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, hSI (hv ▸ Set.mem_singleton v), hv.symm⟩,
        fun ⟨v, _, hv⟩ ↦ ⟨v, hv.symm⟩⟩
    · simp only [hSI, not_false_eq_true, true_or, iff_true]
      have hex : ∃ u ∈ S, u.val < n - α := by
        by_contra! hall
        exact hSI fun u hu ↦ hall u hu
      obtain ⟨u, huS, hu⟩ := hex
      exact mem_connectedInducedSubgraphSet_of_forall_adj huS fun v _ hvu ↦
        ⟨hvu.symm, .inl hu⟩
  have hdisj : Disjoint Pᶜ Q := by
    rw [Set.disjoint_left]
    rintro S hSP ⟨v, rfl⟩
    exact hSP (Set.singleton_subset_iff.mpr v.2)
  have hcardP : P.ncard = 2 ^ α := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (powersetSubsetEquiv I),
      Nat.card_eq_fintype_card, Fintype.card_set, ← Nat.card_eq_fintype_card,
      natCard_splitIndep hle]
  have hcardPc : Pᶜ.ncard = 2 ^ n - 2 ^ α := by
    have hsum := Set.ncard_add_ncard_compl P
    have huniv : Nat.card (Set (Fin n)) = 2 ^ n := by
      rw [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]
    rw [hcardP, huniv] at hsum
    omega
  have hinj : Function.Injective (fun v : I ↦ ({v.1} : Set (Fin n))) :=
    fun _ _ h ↦ Subtype.ext (Set.singleton_injective h)
  have hcardQ : Q.ncard = α := by
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj, natCard_splitIndep hle]
  rw [connectedInducedSubgraphCount_def, heq, Nat.card_coe_set_eq, Set.ncard_union_eq hdisj,
    hcardPc, hcardQ]

/-- Every finite simple graph `G` of order `n` and independence number `α` not isomorphic to
`splitCompleteGraph n α` has strictly fewer connected induced subgraphs than
`splitCompleteGraph n α`. -/
theorem connectedInducedSubgraphCount_lt_splitCompleteGraph_of_indepNum
    {V : Type*} [Finite V] (G : SimpleGraph V) {n α : ℕ}
    (hn : Nat.card V = n) (hα : G.indepNum = α)
    (hne : ¬ Nonempty (G ≃g splitCompleteGraph n α)) :
    connectedInducedSubgraphCount G < connectedInducedSubgraphCount (splitCompleteGraph n α) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hcardV : Fintype.card V = n := by rwa [← Nat.card_eq_fintype_card]
  have hs_card : #s = α := hs.card_eq.trans hα
  have hle : α ≤ n := hs_card ▸ hcardV ▸ s.card_le_univ
  let e₁ : {v : V // v ∉ s} ≃ Fin (n - α) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_coe, hs_card, hcardV])
  let e₂ : {v : V // v ∈ s} ≃ Fin α :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs_card])
  let f : V ≃ Fin n :=
    (Equiv.sumCompl (· ∈ s)).symm.trans
      ((Equiv.sumComm _ _).trans
        (((e₁.sumCongr e₂).trans finSumFinEquiv).trans (finCongr (Nat.sub_add_cancel hle))))
  have hf_lt : ∀ v : V, v ∉ s → (f v).val < n - α := by
    intro v hv
    have hsymm : (Equiv.sumCompl (· ∈ s)).symm v = Sum.inr ⟨v, hv⟩ := by
      apply (Equiv.sumCompl (· ∈ s)).injective
      simp [Equiv.sumCompl, hv]
    change (finCongr (Nat.sub_add_cancel hle)
      (finSumFinEquiv ((e₁.sumCongr e₂) ((Equiv.sumComm _ _)
        ((Equiv.sumCompl (· ∈ s)).symm v))))).val < n - α
    rw [hsymm]
    simp [(e₁ ⟨v, hv⟩).isLt]
  have hmap_le : G.map f.toEmbedding ≤ splitCompleteGraph n α := by
    intro i j hadj
    rw [map_adj] at hadj
    obtain ⟨u, v, huv, rfl, rfl⟩ := hadj
    refine ⟨f.injective.ne huv.ne, ?_⟩
    by_contra! hnot
    have hu : u ∈ s := by by_contra h; exact (lt_irrefl _) (lt_of_lt_of_le (hf_lt u h) hnot.1)
    have hv : v ∈ s := by by_contra h; exact (lt_irrefl _) (lt_of_lt_of_le (hf_lt v h) hnot.2)
    exact hs.isIndepSet hu hv huv.ne huv
  have hmap_ne : G.map f.toEmbedding ≠ splitCompleteGraph n α :=
    fun heq ↦ hne ⟨heq ▸ Iso.map f G⟩
  rw [← connectedInducedSubgraphCount_map_toEmbedding f G]
  exact connectedInducedSubgraphCount_lt_of_le_of_ne hmap_le hmap_ne

/-- Every finite simple graph `G` of order `n` and vertex cover number `β` not isomorphic to
`splitCompleteGraph n (n - β)` has strictly fewer connected induced subgraphs than
`splitCompleteGraph n (n - β)`. -/
theorem connectedInducedSubgraphCount_lt_splitCompleteGraph_of_vertexCoverNum
    {V : Type*} [Finite V] (G : SimpleGraph V) {n β : ℕ}
    (hn : Nat.card V = n) (hβ : G.vertexCoverNum = β)
    (hne : ¬ Nonempty (G ≃g splitCompleteGraph n (n - β))) :
    (connectedInducedSubgraphCount G) <
      (connectedInducedSubgraphCount (splitCompleteGraph n (n - β))) := by
  have hgal := (indepNum_add_vertexCoverNum G)
  rw [hβ, ENat.card_eq_coe_natCard, hn, ← Nat.cast_add, Nat.cast_inj] at hgal
  exact connectedInducedSubgraphCount_lt_splitCompleteGraph_of_indepNum G hn (by omega) hne

end SplitCompleteGraph

/-! ### Complete multipartite graphs by fiber map, dyadic convexity, and Turán graph -/

section CompleteMultipartiteAndTuran

/-- The complete multipartite graph on `V` partitioned by the fibers of `c : V → α`: two vertices
are adjacent if and only if `c` assigns them distinct values. -/
def completeMultipartiteBy {V α : Type*} (c : V → α) : SimpleGraph V where
  Adj u v := c u ≠ c v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Explicit structure unfolding of `completeMultipartiteBy`. -/
theorem completeMultipartiteBy_def {V α : Type*} (c : V → α) :
    completeMultipartiteBy c =
      { Adj := fun u v ↦ c u ≠ c v
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h rfl⟩ } := (rfl)

@[simp, grind =] theorem completeMultipartiteBy_adj {V α : Type*} {c : V → α} {u v : V} :
    (completeMultipartiteBy c).Adj u v ↔ c u ≠ c v := .rfl

/-- Decidable adjacency relation on `completeMultipartiteBy c`. -/
instance instDecidableRelCompleteMultipartiteByAdj {V α : Type*} (c : V → α) [DecidableEq α] :
    DecidableRel (completeMultipartiteBy c).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (c u ≠ c v))

/-- Every proper `α`-coloring `C : G.Coloring α` embeds `G` as a spanning subgraph of
`completeMultipartiteBy C`. -/
theorem le_completeMultipartiteBy_of_coloring {V α : Type*} {G : SimpleGraph V}
    (C : G.Coloring α) : G ≤ completeMultipartiteBy C :=
  fun _ _ hadj ↦ C.valid hadj

private lemma mem_connectedInducedSubgraphSet_completeMultipartiteBy_of_ne {V α : Type*}
    {c : V → α} {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) (hne : c u ≠ c v) :
    S ∈ (connectedInducedSubgraphSet (completeMultipartiteBy c)) := by
  rw [mem_connectedInducedSubgraphSet_iff]
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  refine ⟨fun ⟨w, hw⟩ ⟨z, hz⟩ ↦ ?_⟩
  suffices ∀ x : S, (completeMultipartiteBy c |>.induce S).Reachable ⟨u, hu⟩ x from
    (this ⟨w, hw⟩).symm.trans (this ⟨z, hz⟩)
  rintro ⟨x, hx⟩
  by_cases hux : c u ≠ c x
  · exact Adj.reachable hux
  · push Not at hux
    have hvx : c v ≠ c x := fun hvx ↦ hne (hux.trans hvx.symm)
    exact (Adj.reachable (G := (completeMultipartiteBy c).induce S) (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)
      hne).trans (Adj.reachable hvx)

private noncomputable def monoNonemptyEquivSigma {V α : Type*} (c : V → α) :
    (Σ i : α, {T : Set {v : V // c v = i} // T.Nonempty}) ≃
      {S : Set V | S.Nonempty ∧ ∃ i : α, S ⊆ c ⁻¹' {i}} := by
  refine Equiv.ofBijective
    (fun p ↦ ⟨Subtype.val '' p.2.1, p.2.2.image Subtype.val, p.1, by
      rintro _ ⟨⟨v, hv⟩, _, rfl⟩
      exact hv⟩)
    ⟨?_, ?_⟩
  · rintro ⟨i₁, ⟨T₁, hT₁⟩⟩ ⟨i₂, ⟨T₂, hT₂⟩⟩ heq
    have himg : (Subtype.val '' T₁ : Set V) = Subtype.val '' T₂ := congrArg Subtype.val heq
    obtain ⟨⟨u, hu₁⟩, huT₁⟩ := hT₁
    have hu_mem : u ∈ (Subtype.val '' T₂ : Set V) := himg ▸ ⟨⟨u, hu₁⟩, huT₁, rfl⟩
    obtain ⟨⟨w, hw₂⟩, _, rfl⟩ := hu_mem
    have hi : i₁ = i₂ := hu₁.symm.trans hw₂
    subst hi
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    exact Set.image_injective.mpr Subtype.val_injective himg
  · rintro ⟨S, ⟨u, hu⟩, ⟨i, hSi⟩⟩
    refine ⟨⟨i, ⟨Subtype.val ⁻¹' S, ⟨⟨u, hSi hu⟩, hu⟩⟩⟩, Subtype.ext ?_⟩
    dsimp only
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
    exact ⟨fun ⟨_, _, hx, h⟩ ↦ h ▸ hx, fun hx ↦ ⟨x, hSi hx, hx, rfl⟩⟩

private lemma natCard_nonempty_set {X : Type*} [Finite X] :
    Nat.card {T : Set X | T.Nonempty} = 2 ^ Nat.card X - 1 := by
  have heq : {T : Set X | T.Nonempty} = connectedInducedSubgraphSet (⊤ : SimpleGraph X) := by
    ext T
    exact mem_connectedInducedSubgraphSet_top_iff.symm
  rw [heq, ← connectedInducedSubgraphCount_def, connectedInducedSubgraphCount_top]

/-- Exact connected induced subgraph count identity for `completeMultipartiteBy c` on a finite
vertex type `V` and finite color type `α`: subsets contained in a single fiber are independent sets
contributing the singletons (`Nat.card V` in total, with empty fibers contributing `2 ^ 0 - 1 = 0`),
while every subset meeting at least two fibers induces a connected subgraph of diameter at most
`2`. -/
theorem connectedInducedSubgraphCount_completeMultipartiteBy {V α : Type*} [Finite V] [Fintype α]
    (c : V → α) :
    (connectedInducedSubgraphCount (completeMultipartiteBy c)) +
        ∑ i : α, (2 ^ Nat.card {v : V // c v = i} - 1) =
      (2 ^ Nat.card V - 1) + Nat.card V := by
  let Mono : Set (Set V) := {S : Set V | S.Nonempty ∧ ∃ i : α, S ⊆ c ⁻¹' {i}}
  let Poly : Set (Set V) := {S : Set V | ∃ u ∈ S, ∃ v ∈ S, c u ≠ c v}
  let Sing : Set (Set V) := (connectedInducedSubgraphSet (⊥ : SimpleGraph V))
  have hNonempty_eq : {S : Set V | S.Nonempty} = Mono ∪ Poly := by
    ext S
    simp only [Mono, Poly, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, ?_⟩
    · by_cases hex : ∃ v ∈ S, c u ≠ c v
      · obtain ⟨v, hv, hne⟩ := hex
        exact .inr ⟨u, hu, v, hv, hne⟩
      · push Not at hex
        exact .inl ⟨⟨u, hu⟩, c u, fun v hv ↦ (hex v hv).symm⟩
    · rintro (⟨hne, _⟩ | ⟨u, hu, _⟩)
      · exact hne
      · exact ⟨u, hu⟩
  have hdisj_MP : Disjoint Mono Poly := by
    rw [Set.disjoint_left]
    rintro S ⟨_, i, hSi⟩ ⟨u, hu, v, hv, hne⟩
    exact hne ((hSi hu).trans (hSi hv).symm)
  have hcard_MP : Mono.ncard + Poly.ncard = 2 ^ Nat.card V - 1 := by
    rw [← Set.ncard_union_eq hdisj_MP, ← hNonempty_eq, ← Nat.card_coe_set_eq, natCard_nonempty_set]
  have hConn_eq : (connectedInducedSubgraphSet (completeMultipartiteBy c)) = Poly ∪ Sing := by
    ext S
    simp only [Poly, Sing, Set.mem_union, Set.mem_ofPred_eq,
      mem_connectedInducedSubgraphSet_bot_iff]
    refine ⟨fun hS ↦ ?_, ?_⟩
    · by_cases hP : ∃ u ∈ S, ∃ v ∈ S, c u ≠ c v
      · exact .inl hP
      · push Not at hP
        have hind : (completeMultipartiteBy c).IsIndepSet S :=
          fun u hu v hv _ hadj ↦ hadj (hP u hu v hv)
        exact .inr ((mem_connectedInducedSubgraphSet_iff_of_isIndepSet hind).mp hS)
    · rintro (⟨u, hu, v, hv, hne⟩ | ⟨v, rfl⟩)
      · exact mem_connectedInducedSubgraphSet_completeMultipartiteBy_of_ne hu hv hne
      · exact singleton_mem_connectedInducedSubgraphSet v
  have hdisj_PS : Disjoint Poly Sing := by
    rw [Set.disjoint_left]
    rintro S ⟨u, hu, v, hv, hne⟩ hSing
    obtain ⟨w, rfl⟩ := mem_connectedInducedSubgraphSet_bot_iff.mp hSing
    exact hne (congrArg c ((Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm))
  have hcard_Conn :
      connectedInducedSubgraphCount (completeMultipartiteBy c) = Poly.ncard + Nat.card V := by
    rw [connectedInducedSubgraphCount_def, hConn_eq, Nat.card_coe_set_eq,
      Set.ncard_union_eq hdisj_PS, ← Nat.card_coe_set_eq Sing, ← connectedInducedSubgraphCount_def,
      connectedInducedSubgraphCount_bot]
  have hcard_Mono : Mono.ncard = ∑ i : α, (2 ^ Nat.card {v : V // c v = i} - 1) := by
    classical
    have := Fintype.ofFinite V
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (monoNonemptyEquivSigma c),
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.card_eq_fintype_card.symm.trans natCard_nonempty_set
  omega

/-! #### Strict convexity of $x \mapsto 2^x$ and balanced multipartite isomorphism -/

private lemma two_pow_step_lt {a b : ℕ} (h : b + 1 < a) :
    2 ^ (a - 1) + 2 ^ (b + 1) < 2 ^ a + 2 ^ b := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hpow : 2 ^ b < 2 ^ a' := Nat.pow_lt_pow_right (by omega) (by omega)
  have h1 : 2 ^ (a' + 1) = 2 ^ a' * 2 := pow_succ 2 a'
  have h2 : 2 ^ (b + 1) = 2 ^ b * 2 := pow_succ 2 b
  omega

private lemma exists_step_sum_two_pow_lt {l : ℕ} {s : Fin l → ℕ}
    (hnot : ¬ ∀ i j : Fin l, s i ≤ s j + 1) :
    ∃ s' : Fin l → ℕ, (∑ i, s' i = ∑ i, s i) ∧ (∑ i, 2 ^ s' i < ∑ i, 2 ^ s i) := by
  push Not at hnot
  obtain ⟨i₀, j₀, hij⟩ := hnot
  have hne : i₀ ≠ j₀ := fun h ↦ by subst h; omega
  let s' : Fin l → ℕ := Function.update (Function.update s i₀ (s i₀ - 1)) j₀ (s j₀ + 1)
  have hs'_i₀ : s' i₀ = s i₀ - 1 := by
    simp [s', Function.update_of_ne hne]
  have hs'_j₀ : s' j₀ = s j₀ + 1 := by
    simp [s']
  have hs'_other : ∀ k : Fin l, k ≠ i₀ → k ≠ j₀ → s' k = s k := by
    intro k hki hkj
    simp [s', Function.update_of_ne hkj, Function.update_of_ne hki]
  let R : Finset (Fin l) := (Finset.univ.erase i₀).erase j₀
  have hsum_split : ∀ f : Fin l → ℕ,
      ∑ k : Fin l, f k = f j₀ + (f i₀ + ∑ k ∈ R, f k) := by
    intro f
    have hj : j₀ ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₀⟩
    have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)).symm
    have h2 := (Finset.add_sum_erase (Finset.univ.erase i₀) f hj).symm
    change ∑ x ∈ Finset.univ.erase i₀, f x = f j₀ + ∑ k ∈ R, f k at h2
    omega
  have hR_eq : ∑ k ∈ R, s' k = ∑ k ∈ R, s k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_erase.mp hk
    have hk'' := Finset.mem_erase.mp hk'.2
    exact hs'_other k hk''.1 hk'.1
  have hR_pow_eq : ∑ k ∈ R, 2 ^ s' k = ∑ k ∈ R, 2 ^ s k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_erase.mp hk
    have hk'' := Finset.mem_erase.mp hk'.2
    rw [hs'_other k hk''.1 hk'.1]
  refine ⟨s', ?_, ?_⟩
  · rw [hsum_split s', hsum_split s, hs'_i₀, hs'_j₀, hR_eq]
    omega
  · rw [hsum_split (fun k ↦ 2 ^ s' k), hsum_split (fun k ↦ 2 ^ s k), hs'_i₀, hs'_j₀, hR_pow_eq]
    have hlt := two_pow_step_lt hij
    omega

private lemma card_large_of_balanced {l n : ℕ} {s : Fin l → ℕ}
    (hs : ∑ i, s i = n) (hbal : ∀ i j, s i ≤ s j + 1) :
    #{i : Fin l | s i = n / l + 1} = n % l ∧
      ∀ i : Fin l, s i = n / l ∨ s i = n / l + 1 := by
  have heq : Set.EquitableOn (↑(Finset.univ : Finset (Fin l)) : Set (Fin l)) s :=
    fun i j _ _ ↦ hbal i j
  have hall : ∀ i : Fin l, s i = n / l ∨ s i = n / l + 1 := fun i ↦ by
    simpa [hs] using Finset.equitableOn_iff.mp heq i (Finset.mem_univ i)
  refine ⟨?_, hall⟩
  have hnot : Finset.univ.filter (fun i : Fin l ↦ ¬ s i = n / l + 1) =
      Finset.univ.filter (fun i : Fin l ↦ s i = n / l) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hall i with h | h <;> omega
  have hsum := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin l))
    (fun i : Fin l ↦ s i = n / l + 1) s).symm
  rw [hs, Finset.sum_const_nat (m := n / l + 1) (fun _ h ↦ (Finset.mem_filter.mp h).2),
    hnot, Finset.sum_const_nat (m := n / l) (fun _ h ↦ (Finset.mem_filter.mp h).2),
    ← hnot] at hsum
  have hcards := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin l))) (p := fun i : Fin l ↦ s i = n / l + 1)
  rw [Finset.card_univ, Fintype.card_fin] at hcards
  set a := #{i : Fin l | s i = n / l + 1}
  set b := #{i : Fin l | ¬ s i = n / l + 1}
  have hlin : a * (n / l + 1) + b * (n / l) = (a + b) * (n / l) + a := by ring
  rw [hlin, hcards] at hsum
  have hdiv := Nat.div_add_mod n l
  omega

private lemma exists_perm_of_balanced {l n : ℕ} {s₁ s₂ : Fin l → ℕ}
    (hs₁ : ∑ i, s₁ i = n) (hs₂ : ∑ i, s₂ i = n)
    (hb₁ : ∀ i j, s₁ i ≤ s₁ j + 1) (hb₂ : ∀ i j, s₂ i ≤ s₂ j + 1) :
    ∃ σ : Equiv.Perm (Fin l), ∀ i, s₁ i = s₂ (σ i) := by
  rcases Nat.eq_zero_or_pos l with rfl | _hl
  · exact ⟨Equiv.refl (Fin 0), fun i ↦ i.elim0⟩
  · obtain ⟨hc₁, hall₁⟩ := card_large_of_balanced hs₁ hb₁
    obtain ⟨hc₂, hall₂⟩ := card_large_of_balanced hs₂ hb₂
    let p₁ : Fin l → Prop := fun i ↦ s₁ i = n / l + 1
    let p₂ : Fin l → Prop := fun i ↦ s₂ i = n / l + 1
    have hcard_pos : Fintype.card {i : Fin l // p₁ i} = Fintype.card {i : Fin l // p₂ i} := by
      rw [Fintype.card_subtype, Fintype.card_subtype, hc₁, hc₂]
    have hcard_neg : Fintype.card {i : Fin l // ¬ p₁ i} = Fintype.card {i : Fin l // ¬ p₂ i} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard_pos]
    let ePos : {i : Fin l // p₁ i} ≃ {i : Fin l // p₂ i} := Fintype.equivOfCardEq hcard_pos
    let eNeg : {i : Fin l // ¬ p₁ i} ≃ {i : Fin l // ¬ p₂ i} := Fintype.equivOfCardEq hcard_neg
    let σ : Equiv.Perm (Fin l) :=
      (Equiv.sumCompl p₁).symm.trans ((ePos.sumCongr eNeg).trans (Equiv.sumCompl p₂))
    refine ⟨σ, fun i ↦ ?_⟩
    by_cases hi : p₁ i
    · have hsymm : (Equiv.sumCompl p₁).symm i = Sum.inl ⟨i, hi⟩ := by
        apply (Equiv.sumCompl p₁).injective
        simp [Equiv.sumCompl, hi]
      have hσ : σ i = (ePos ⟨i, hi⟩).1 := by
        change Equiv.sumCompl p₂ ((ePos.sumCongr eNeg) ((Equiv.sumCompl p₁).symm i)) = _
        rw [hsymm]
        rfl
      have h₂ : p₂ (σ i) := hσ ▸ (ePos ⟨i, hi⟩).2
      exact hi.trans h₂.symm
    · have hsymm : (Equiv.sumCompl p₁).symm i = Sum.inr ⟨i, hi⟩ := by
        apply (Equiv.sumCompl p₁).injective
        simp [Equiv.sumCompl, hi]
      have hσ : σ i = (eNeg ⟨i, hi⟩).1 := by
        change Equiv.sumCompl p₂ ((ePos.sumCongr eNeg) ((Equiv.sumCompl p₁).symm i)) = _
        rw [hsymm]
        rfl
      have h₂ : ¬ p₂ (σ i) := hσ ▸ (eNeg ⟨i, hi⟩).2
      have hv₁ : s₁ i = n / l := (hall₁ i).resolve_right hi
      have hv₂ : s₂ (σ i) = n / l := (hall₂ (σ i)).resolve_right h₂
      exact hv₁.trans hv₂.symm

/-- Among `Fin l`-tuples of natural numbers with the same sum, any balanced tuple `t`
(`∀ i j, t i ≤ t j + 1`) minimizes $\sum_i 2^{t_i}$. -/
theorem sum_two_pow_le_of_balanced {l : ℕ} {t s : Fin l → ℕ}
    (ht : ∀ i j, t i ≤ t j + 1) (hsum : ∑ i, t i = ∑ i, s i) :
    ∑ i, 2 ^ t i ≤ ∑ i, 2 ^ s i := by
  suffices ∀ E : ℕ, ∀ s' : Fin l → ℕ, ∑ i, 2 ^ s' i = E → ∑ i, t i = ∑ i, s' i →
      ∑ i, 2 ^ t i ≤ E from
    this (∑ i, 2 ^ s i) s rfl hsum
  intro E
  induction E using Nat.strong_induction_on with
  | ind E ih =>
    intro s' hE hsum'
    by_cases hbal : ∀ i j, s' i ≤ s' j + 1
    · obtain ⟨σ, hσ⟩ := exists_perm_of_balanced hsum' rfl ht hbal
      have heq : ∑ i, 2 ^ t i = ∑ i, 2 ^ s' i := by
        simp_rw [hσ]
        exact Equiv.sum_comp σ fun i ↦ 2 ^ s' i
      exact (heq.trans hE).le
    · obtain ⟨s'', hs''_sum, hs''_lt⟩ := exists_step_sum_two_pow_lt hbal
      rw [hE] at hs''_lt
      exact le_trans (ih (∑ i, 2 ^ s'' i) hs''_lt s'' rfl (hsum'.trans hs''_sum.symm)) hs''_lt.le

/-- Strict dyadic convexity: if `t` is balanced (`∀ i j, t i ≤ t j + 1`), `s` has the same sum as
`t`, and `s` is not balanced, then $\sum_i 2^{t_i} < \sum_i 2^{s_i}$. -/
theorem sum_two_pow_lt_of_balanced_of_not_balanced {l : ℕ} {t s : Fin l → ℕ}
    (ht : ∀ i j, t i ≤ t j + 1) (hsum : ∑ i, t i = ∑ i, s i)
    (hs : ¬ ∀ i j, s i ≤ s j + 1) :
    ∑ i, 2 ^ t i < ∑ i, 2 ^ s i := by
  obtain ⟨s', hs'_sum, hs'_lt⟩ := exists_step_sum_two_pow_lt hs
  exact lt_of_le_of_lt (sum_two_pow_le_of_balanced ht (hsum.trans hs'_sum.symm)) hs'_lt

/-- Characterization of minimizers of $\sum_i 2^{s_i}$ at fixed total sum $\sum_i s_i = n$: a tuple
`s : Fin l → ℕ` minimizes $\sum_i 2^{s_i}$ if and only if its entries differ pairwise by at most
`1`. -/
theorem forall_sum_two_pow_le_iff_balanced {l n : ℕ} {s : Fin l → ℕ} (hs : ∑ i, s i = n) :
    (∀ t : Fin l → ℕ, ∑ i, t i = n → ∑ i, 2 ^ s i ≤ ∑ i, 2 ^ t i) ↔
      ∀ i j, s i ≤ s j + 1 := by
  refine ⟨fun hmin ↦ ?_, fun hbal t ht ↦ sum_two_pow_le_of_balanced hbal (hs.trans ht.symm)⟩
  by_contra hnot
  obtain ⟨s', hs'_sum, hs'_lt⟩ := exists_step_sum_two_pow_lt hnot
  exact (lt_irrefl _) (lt_of_lt_of_le hs'_lt (hmin s' (hs'_sum.trans hs)))

private lemma sum_natCard_fibers {V α : Type*} [Finite V] [Fintype α] (c : V → α) :
    ∑ i : α, Nat.card {v : V // c v = i} = Nat.card V := by
  classical
  have := Fintype.ofFinite V
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv c), Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ Nat.card_eq_fintype_card

/-- Any two maps `c₁ : V₁ → Fin l` and `c₂ : V₂ → Fin l` on finite vertex types of the same
cardinality `n` with balanced fiber sizes induce isomorphic complete multipartite graphs. -/
theorem nonempty_iso_completeMultipartiteBy_of_balanced {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {n l : ℕ} {c₁ : V₁ → Fin l} {c₂ : V₂ → Fin l}
    (hV₁ : Nat.card V₁ = n) (hV₂ : Nat.card V₂ = n)
    (hb₁ : ∀ i j : Fin l, Nat.card {v : V₁ // c₁ v = i} ≤ Nat.card {v : V₁ // c₁ v = j} + 1)
    (hb₂ : ∀ i j : Fin l, Nat.card {v : V₂ // c₂ v = i} ≤ Nat.card {v : V₂ // c₂ v = j} + 1) :
    Nonempty (completeMultipartiteBy c₁ ≃g completeMultipartiteBy c₂) := by
  classical
  have := Fintype.ofFinite V₁
  have := Fintype.ofFinite V₂
  have hsum₁ : ∑ i : Fin l, Nat.card {v : V₁ // c₁ v = i} = n :=
    (sum_natCard_fibers c₁).trans hV₁
  have hsum₂ : ∑ i : Fin l, Nat.card {v : V₂ // c₂ v = i} = n :=
    (sum_natCard_fibers c₂).trans hV₂
  obtain ⟨σ, hσ⟩ := exists_perm_of_balanced hsum₁ hsum₂ hb₁ hb₂
  have heq_card : ∀ i : Fin l,
      Fintype.card {v : V₁ // c₁ v = i} = Fintype.card {v : V₂ // c₂ v = σ i} := by
    intro i
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hσ i
  let efib : ∀ i : Fin l, {v : V₁ // c₁ v = i} ≃ {v : V₂ // c₂ v = σ i} :=
    fun i ↦ Fintype.equivOfCardEq (heq_card i)
  let φ : V₁ ≃ V₂ :=
    (Equiv.sigmaFiberEquiv c₁).symm.trans
      ((Equiv.sigmaCongr σ efib).trans (Equiv.sigmaFiberEquiv c₂))
  have hφ_color : ∀ v : V₁, c₂ (φ v) = σ (c₁ v) := fun v ↦ (efib (c₁ v) ⟨v, rfl⟩).2
  refine ⟨{ toEquiv := φ, map_rel_iff' := ?_ }⟩
  intro u v
  simp only [completeMultipartiteBy_adj, hφ_color, σ.injective.ne_iff]

private def turanModMap (n l : ℕ) (hl : 1 ≤ l) (v : Fin n) : Fin l :=
  ⟨v.val % l, Nat.mod_lt _ (by omega)⟩

private lemma completeMultipartiteBy_turanModMap {n l : ℕ} (hl : 1 ≤ l) :
    completeMultipartiteBy (turanModMap n l hl) = turanGraph n l := by
  ext u v
  simp [turanModMap, turanGraph_adj, Fin.ext_iff]

private def turanFiberEquiv {n l : ℕ} (hl : 1 ≤ l) (i : Fin l) :
    Fin (if i.val < n % l then n / l + 1 else n / l) ≃
      {v : Fin n // turanModMap n l hl v = i} where
  toFun k := ⟨⟨k.val * l + i.val, by
    have hdiv := Nat.div_add_mod n l
    have hi := i.isLt; have hk := k.isLt
    have hexp0 : (n / l) * l = l * (n / l) := by ring
    split_ifs at hk with hlt
    · have hmul : k.val * l ≤ (n / l) * l := Nat.mul_le_mul_right l (by omega)
      omega
    · have hmul : (k.val + 1) * l ≤ (n / l) * l := Nat.mul_le_mul_right l (by omega)
      have hexp : (k.val + 1) * l = k.val * l + l := by ring
      omega⟩, by
    ext; dsimp [turanModMap]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]⟩
  invFun v := ⟨v.1.val / l, by
    have hv : v.1.val % l = i.val := congrArg Fin.val v.2
    have hdiv_v := Nat.div_add_mod v.1.val l
    have hdiv_n := Nat.div_add_mod n l
    have hmod : n % l < l := Nat.mod_lt n (by omega)
    have hv_lt := v.1.isLt; have hi := i.isLt
    have hexp2 : (v.1.val / l) * l = l * (v.1.val / l) := by ring
    split_ifs with hlt <;> by_contra! hge
    · have hmul : (n / l + 1) * l ≤ (v.1.val / l) * l := Nat.mul_le_mul_right l hge
      have hexp : (n / l + 1) * l = l * (n / l) + l := by ring
      omega
    · have hmul : (n / l) * l ≤ (v.1.val / l) * l := Nat.mul_le_mul_right l hge
      have hexp : (n / l) * l = l * (n / l) := by ring
      omega⟩
  left_inv k := by
    ext; dsimp
    have hl0 : 0 < l := by omega
    have h1 : k.val * l + i.val = i.val + l * k.val := by ring
    rw [h1, Nat.add_mul_div_left _ _ hl0, Nat.div_eq_of_lt i.isLt, zero_add]
  right_inv v := by
    ext; dsimp
    have hv : v.1.val % l = i.val := congrArg Fin.val v.2
    have hdiv_v := Nat.div_add_mod v.1.val l
    have hexp : v.1.val / l * l = l * (v.1.val / l) := by ring
    omega

private lemma natCard_turanFiber {n l : ℕ} (hl : 1 ≤ l) (i : Fin l) :
    Nat.card {v : Fin n // turanModMap n l hl v = i} =
      if i.val < n % l then n / l + 1 else n / l := by
  rw [← Nat.card_congr (turanFiberEquiv hl i), Nat.card_fin]

private lemma balanced_turanModMap {n l : ℕ} (hl : 1 ≤ l) :
    ∀ i j : Fin l,
      Nat.card {v : Fin n // turanModMap n l hl v = i} ≤
        Nat.card {v : Fin n // turanModMap n l hl v = j} + 1 := fun i j ↦ by
  rw [natCard_turanFiber hl i, natCard_turanFiber hl j]; split_ifs <;> omega

/-- For $1 \le l$, any map `c : V → Fin l` on a finite type `V` of cardinality `n` with balanced
fiber sizes induces a complete multipartite graph isomorphic to `turanGraph n l`. -/
theorem nonempty_iso_turanGraph_of_balanced {V : Type*} [Finite V] {n l : ℕ}
    {c : V → Fin l} (hl : 1 ≤ l) (hn : Nat.card V = n)
    (hb : ∀ i j : Fin l, Nat.card {v : V // c v = i} ≤ Nat.card {v : V // c v = j} + 1) :
    Nonempty (completeMultipartiteBy c ≃g turanGraph n l) := by
  rw [← completeMultipartiteBy_turanModMap hl]
  exact nonempty_iso_completeMultipartiteBy_of_balanced hn (Nat.card_fin n) hb
    (balanced_turanModMap hl)

/-- For $1 \le l \le n$, the Turán graph `turanGraph n l` has chromatic number `l`. -/
theorem chromaticNumber_turanGraph {n l : ℕ} (hl : 1 ≤ l) (hle : l ≤ n) :
    (turanGraph n l).chromaticNumber = l := by
  have : NeZero l := ⟨by omega⟩
  apply le_antisymm (Colorable.turanGraph n l).chromaticNumber_le
  let emb : Fin l → Fin n := fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
  refine le_chromaticNumber_of_pairwise_adj (by simp) emb fun i j hij ↦ ?_
  dsimp [emb]
  rw [turanGraph_adj, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
  exact Fin.val_ne_of_ne hij

/-- Closed-form connected induced subgraph identity for the Turán graph `turanGraph n l` when
$1 \le l$. -/
theorem connectedInducedSubgraphCount_turanGraph {n l : ℕ} (hl : 1 ≤ l) :
    (connectedInducedSubgraphCount (turanGraph n l)) +
        ((n % l) * (2 ^ (n / l + 1) - 1) + (l - n % l) * (2 ^ (n / l) - 1)) =
      (2 ^ n - 1) + n := by
  have hcount := connectedInducedSubgraphCount_completeMultipartiteBy (turanModMap n l hl)
  rw [completeMultipartiteBy_turanModMap hl, Nat.card_fin] at hcount
  have hsum : ∑ i : Fin l, (2 ^ Nat.card {v : Fin n // turanModMap n l hl v = i} - 1) =
      (n % l) * (2 ^ (n / l + 1) - 1) + (l - n % l) * (2 ^ (n / l) - 1) := by
    simp_rw [natCard_turanFiber hl]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin l))
      (fun i : Fin l ↦ i.val < n % l)
      (fun i : Fin l ↦ 2 ^ (if i.val < n % l then n / l + 1 else n / l) - 1)).symm
    rw [hsplit]
    have h1 : ∑ x ∈ Finset.univ.filter (fun i : Fin l ↦ i.val < n % l),
        (2 ^ (if x.val < n % l then n / l + 1 else n / l) - 1) =
        #{i : Fin l | i.val < n % l} * (2 ^ (n / l + 1) - 1) := by
      refine Finset.sum_const_nat fun x hx ↦ ?_
      simp only [(Finset.mem_filter.mp hx).2, ↓reduceIte]
    have h2 : ∑ x ∈ Finset.univ.filter (fun i : Fin l ↦ ¬ i.val < n % l),
        (2 ^ (if x.val < n % l then n / l + 1 else n / l) - 1) =
        #{i : Fin l | ¬ i.val < n % l} * (2 ^ (n / l) - 1) := by
      refine Finset.sum_const_nat fun x hx ↦ ?_
      simp only [(Finset.mem_filter.mp hx).2, ↓reduceIte]
    have hmod : n % l < l := Nat.mod_lt n (by omega)
    have hcard_lt : #{i : Fin l | i.val < n % l} = n % l := by
      let e : Fin (n % l) ≃ {i : Fin l // i.val < n % l} :=
        { toFun := fun k ↦ ⟨⟨k.val, lt_trans k.isLt hmod⟩, k.isLt⟩
          invFun := fun i ↦ ⟨i.1.val, i.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]
    have hcard_ge : #{i : Fin l | ¬ i.val < n % l} = l - n % l := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin l))) (p := fun i : Fin l ↦ i.val < n % l)
      rw [Finset.card_univ, Fintype.card_fin, hcard_lt] at htot
      omega
    rw [h1, h2, hcard_lt, hcard_ge]
  rwa [hsum] at hcount

/-- Every finite simple graph `G` of order `n` and chromatic number `l` not isomorphic to
`turanGraph n l` has strictly fewer connected induced subgraphs than `turanGraph n l`. -/
theorem connectedInducedSubgraphCount_lt_turanGraph_of_chromaticNumber
    {V : Type*} [Finite V] (G : SimpleGraph V) {n l : ℕ}
    (hn : Nat.card V = n) (hl : G.chromaticNumber = l)
    (hne : ¬ Nonempty (G ≃g turanGraph n l)) :
    connectedInducedSubgraphCount G < connectedInducedSubgraphCount (turanGraph n l) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · have hl0 : G.chromaticNumber = 0 := by simpa using hl
    have hemp : IsEmpty V := (chromaticNumber_eq_zero_iff (G := G)).mp hl0
    have hn0 : n = 0 := by rw [← hn, Nat.card_of_isEmpty]
    subst hn0
    exact (hne ⟨{ toEquiv := Equiv.equivOfIsEmpty V (Fin 0)
                  map_rel_iff' := fun {a} ↦ isEmptyElim a }⟩).elim
  · have hcol : G.Colorable l := chromaticNumber_le_iff_colorable.mp (le_of_eq hl)
    obtain ⟨C⟩ := hcol
    have hle_C : G ≤ completeMultipartiteBy C := le_completeMultipartiteBy_of_coloring C
    let s : Fin l → ℕ := fun i ↦ Nat.card {v : V // C v = i}
    let t : Fin l → ℕ := fun i ↦ Nat.card {v : Fin n // turanModMap n l hl_pos v = i}
    have hs_sum : ∑ i, s i = n := (sum_natCard_fibers C).trans hn
    have ht_sum : ∑ i, t i = n :=
      (sum_natCard_fibers (turanModMap n l hl_pos)).trans (Nat.card_fin n)
    have ht_bal : ∀ i j, t i ≤ t j + 1 := balanced_turanModMap hl_pos
    by_cases hs_bal : ∀ i j, s i ≤ s j + 1
    · obtain ⟨e⟩ := nonempty_iso_turanGraph_of_balanced hl_pos hn hs_bal
      have hG_ne : G ≠ completeMultipartiteBy C := fun heq ↦ hne ⟨heq ▸ e⟩
      calc
        connectedInducedSubgraphCount G
          < connectedInducedSubgraphCount (completeMultipartiteBy C) :=
            connectedInducedSubgraphCount_lt_of_le_of_ne hle_C hG_ne
        _ = connectedInducedSubgraphCount (turanGraph n l) :=
            connectedInducedSubgraphCount_eq_of_iso e
    · have hpow_lt : ∑ i, 2 ^ t i < ∑ i, 2 ^ s i :=
        sum_two_pow_lt_of_balanced_of_not_balanced ht_bal (ht_sum.trans hs_sum.symm) hs_bal
      have hsub_add : ∀ f : Fin l → ℕ, ∑ i : Fin l, (2 ^ f i - 1) + l = ∑ i : Fin l, 2 ^ f i := by
        intro f
        calc
          ∑ i : Fin l, (2 ^ f i - 1) + l
            = ∑ i : Fin l, (2 ^ f i - 1) + ∑ _i : Fin l, 1 := by simp
          _ = ∑ i : Fin l, (2 ^ f i - 1 + 1) := Finset.sum_add_distrib.symm
          _ = ∑ i : Fin l, 2 ^ f i :=
              Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel Nat.one_le_two_pow
      have hsum_sub_lt : ∑ i, (2 ^ t i - 1) < ∑ i, (2 ^ s i - 1) := by
        have hs' := hsub_add s
        have ht' := hsub_add t
        omega
      have hcount_C := connectedInducedSubgraphCount_completeMultipartiteBy C
      rw [hn] at hcount_C
      have hcount_T := connectedInducedSubgraphCount_completeMultipartiteBy (turanModMap n l hl_pos)
      rw [completeMultipartiteBy_turanModMap hl_pos, Nat.card_fin] at hcount_T
      have hC_lt_T : (connectedInducedSubgraphCount (completeMultipartiteBy C)) <
          (connectedInducedSubgraphCount (turanGraph n l)) := by
        change (connectedInducedSubgraphCount (completeMultipartiteBy C)) + ∑ i, (2 ^ s i - 1) = _
          at hcount_C
        change (connectedInducedSubgraphCount (turanGraph n l)) + ∑ i, (2 ^ t i - 1) = _
          at hcount_T
        omega
      exact lt_of_le_of_lt (connectedInducedSubgraphCount_mono hle_C) hC_lt_T

end CompleteMultipartiteAndTuran

/-! ### Concrete order-$4$ realizations -/

section ExamplesFin4

/-- The $4$-cycle `cycleGraph 4` has independence number $2$. -/
theorem indepNum_cycleGraph_four : (cycleGraph 4).indepNum = 2 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (cycleGraph 4).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    have hall : ∀ t : Finset (Fin 4), (cycleGraph 4).IsIndepSet (t : Set (Fin 4)) → #t ≤ 2 := by
      decide
    exact hall s hs.isIndepSet
  · have hind : (cycleGraph 4).IsIndepSet (↑({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by decide
    simpa using hind.card_le_indepNum

/-- The $4$-cycle `cycleGraph 4` has vertex cover number $2$. -/
theorem vertexCoverNum_cycleGraph_four : (cycleGraph 4).vertexCoverNum = 2 := by
  have hgal := (indepNum_add_toNat_vertexCoverNum (cycleGraph 4))
  rw [indepNum_cycleGraph_four, Nat.card_fin] at hgal
  have hto : (cycleGraph 4).vertexCoverNum.toNat = 2 := by omega
  rw [← ENat.natCast_toNat vertexCoverNum_ne_top_of_finite, hto]; rfl

/-- The $4$-cycle `cycleGraph 4` is not isomorphic to `splitCompleteGraph 4 2`. -/
theorem not_nonempty_iso_cycleGraph_four_splitCompleteGraph :
    ¬ Nonempty (cycleGraph 4 ≃g splitCompleteGraph 4 2) := by
  rintro ⟨e⟩
  have hadd2 : ∀ u : Fin 4, u + 2 ≠ u := by decide
  have hnot_cyc : ∀ u : Fin 4, ¬ (cycleGraph 4).Adj u (u + 2) := by decide
  let u : Fin 4 := e.symm 0
  have hne : e (u + 2) ≠ 0 := by
    intro h
    exact hadd2 u (by simpa [u] using congrArg e.symm h)
  have hadj_split : (splitCompleteGraph 4 2).Adj (e u) (e (u + 2)) := by
    have heu : e u = 0 := e.apply_symm_apply 0
    rw [heu, splitCompleteGraph_adj]
    exact ⟨hne.symm, .inl (by decide)⟩
  exact hnot_cyc u (e.map_adj_iff.mp hadj_split)

/-- Concrete order-$4$, $\alpha = 2$ realization of the independence-number extremal bound on
`cycleGraph 4` ($13 < 14$). -/
theorem connectedInducedSubgraphCount_cycleGraph_four_lt_splitCompleteGraph :
    (connectedInducedSubgraphCount (cycleGraph 4)) <
      (connectedInducedSubgraphCount (splitCompleteGraph 4 2)) :=
  connectedInducedSubgraphCount_lt_splitCompleteGraph_of_indepNum (cycleGraph 4)
    (Nat.card_fin 4) indepNum_cycleGraph_four not_nonempty_iso_cycleGraph_four_splitCompleteGraph

/-- Concrete order-$4$, $\beta = 2$ realization of the vertex-cover-number extremal bound on
`cycleGraph 4` ($13 < 14$). -/
theorem connectedInducedSubgraphCount_cycleGraph_four_lt_splitCompleteGraph_sub :
    (connectedInducedSubgraphCount (cycleGraph 4)) <
      (connectedInducedSubgraphCount (splitCompleteGraph 4 (4 - 2))) :=
  connectedInducedSubgraphCount_lt_splitCompleteGraph_of_vertexCoverNum (cycleGraph 4)
    (Nat.card_fin 4) vertexCoverNum_cycleGraph_four
    not_nonempty_iso_cycleGraph_four_splitCompleteGraph

/-- The star graph `starGraph (0 : Fin 4)` has chromatic number $2$. -/
theorem chromaticNumber_starGraph_fin_four : (starGraph (0 : Fin 4)).chromaticNumber = 2 := by
  apply le_antisymm
  · have hcol : (starGraph (0 : Fin 4)).Colorable 2 := by
      refine ⟨Coloring.mk (fun v : Fin 4 ↦ if v = 0 then (0 : Fin 2) else 1) ?_⟩
      intro u v hadj
      rw [starGraph_adj] at hadj
      rcases hadj.2 with rfl | rfl
      · simp [hadj.1.symm]
      · simp [hadj.1]
    exact hcol.chromaticNumber_le
  · have hadj : (starGraph (0 : Fin 4)).Adj 0 1 := by simp
    exact two_le_chromaticNumber_of_adj hadj

/-- The star graph `starGraph (0 : Fin 4)` is not isomorphic to `turanGraph 4 2`. -/
theorem not_nonempty_iso_starGraph_fin_four_turanGraph :
    ¬ Nonempty (starGraph (0 : Fin 4) ≃g turanGraph 4 2) := by
  rintro ⟨e⟩
  have hadd2 : ∀ z : Fin 4, z + 2 ≠ z := by decide
  have hnot_turan : ∀ z : Fin 4, ¬ (turanGraph 4 2).Adj z (z + 2) := by decide
  let w : Fin 4 := e 0 + 2
  have hw_ne : e.symm w ≠ 0 := by
    intro h
    exact hadd2 (e 0) (by simpa [w] using congrArg e h)
  have hadj_star : (starGraph (0 : Fin 4)).Adj 0 (e.symm w) :=
    starGraph_adj.mpr ⟨hw_ne.symm, .inl rfl⟩
  have hadj_turan : (turanGraph 4 2).Adj (e 0) w := by
    have h := e.map_adj_iff.mpr hadj_star
    rwa [e.apply_symm_apply] at h
  exact hnot_turan (e 0) hadj_turan

/-- Concrete order-$4$, $\chi = 2$ realization of the chromatic-number extremal bound on
`starGraph (0 : Fin 4)` ($11 < 13$). -/
theorem connectedInducedSubgraphCount_starGraph_fin_four_lt_turanGraph :
    (connectedInducedSubgraphCount (starGraph (0 : Fin 4))) <
      (connectedInducedSubgraphCount (turanGraph 4 2)) :=
  connectedInducedSubgraphCount_lt_turanGraph_of_chromaticNumber (starGraph (0 : Fin 4))
    (Nat.card_fin 4) chromaticNumber_starGraph_fin_four
    not_nonempty_iso_starGraph_fin_four_turanGraph

/-- The $4$-vertex path graph `pathGraph 4` is not isomorphic to `turanGraph 4 2`. -/
theorem not_nonempty_iso_pathGraph_four_turanGraph :
    ¬ Nonempty (pathGraph 4 ≃g turanGraph 4 2) := by
  rintro ⟨e⟩
  have ht1 : ∀ z : Fin 4, (turanGraph 4 2).Adj z (z + 1) := by decide
  have ht3 : ∀ z : Fin 4, (turanGraph 4 2).Adj z (z + 3) := by decide
  have hp0 : ∀ x : Fin 4, (pathGraph 4).Adj 0 x → x = 1 := by decide
  have hne13 : ∀ z : Fin 4, z + 1 ≠ z + 3 := by decide
  let z : Fin 4 := e 0
  have hp1 : (pathGraph 4).Adj 0 (e.symm (z + 1)) := by
    rw [← e.map_adj_iff, e.apply_symm_apply]
    exact ht1 z
  have hp3 : (pathGraph 4).Adj 0 (e.symm (z + 3)) := by
    rw [← e.map_adj_iff, e.apply_symm_apply]
    exact ht3 z
  exact hne13 z (e.symm.injective ((hp0 _ hp1).trans (hp0 _ hp3).symm))

/-- Concrete order-$4$, $\chi = 2$ realization of the chromatic-number extremal bound on
`pathGraph 4` ($10 < 13$). -/
theorem connectedInducedSubgraphCount_pathGraph_four_lt_turanGraph :
    (connectedInducedSubgraphCount (pathGraph 4)) <
      (connectedInducedSubgraphCount (turanGraph 4 2)) :=
  connectedInducedSubgraphCount_lt_turanGraph_of_chromaticNumber (pathGraph 4)
    (Nat.card_fin 4) (chromaticNumber_pathGraph 4 (by omega))
    not_nonempty_iso_pathGraph_four_turanGraph

end ExamplesFin4

end Papers.arxiv_2303_01964
