module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikio Ichishima, Francesc A.
   Muntaner-Batle, Yukio Takahashi, "A method to compute the strength using bounds",
   arXiv:2311.14923, https://arxiv.org/abs/2311.14923. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14923.Defs

import Mathlib.Tactic.FinCases

/-!
# Connected Bipartite Uniqueness, Matchings, and Bound Separation for `arXiv:2311.14923`

Formalizes Section 2's bipartite results from `main.tex`:
- `\label{result_2}` (`result_2`): uniqueness of the bipartition of a connected bipartite graph;
- `\label{result_4}` (`result_4`): `β(G) = m` for a bipartite graph with parts of sizes
  `|U| = m ≥ n = |W|` and a matching of order `2n`;
- `\label{theorem_Francesc}` (`theorem_Francesc` and `theorem_Francesc_lt`): bound separation
  `|V(G)| + δ(G) < 2|V(G)| - β(G)` when `G ≇ K_{m,n}` (repaired from `"perfect matching of
  order 2n"` to `"matching of order 2n"`; see `Errata.lean`);
- `k32MinusEdge` and `theorem_Francesc_witness`: concrete non-vacuity witness `K_{3,2} - e`.

## Main declarations

- `Papers.arxiv_2311_14923.result_2`,
- `Papers.arxiv_2311_14923.result_4`,
- `Papers.arxiv_2311_14923.theorem_Francesc_lt`,
- `Papers.arxiv_2311_14923.theorem_Francesc`,
- `Papers.arxiv_2311_14923.k32MinusEdge`,
- `Papers.arxiv_2311_14923.theorem_Francesc_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2311_14923

open SimpleGraph

/-- **Uniqueness of connected bipartition**: if `G` is connected and
`(U₁, W₁)` and `(U₂, W₂)` are full vertex-set bipartitions of `G`, then they agree up to
swapping the two parts. -/
theorem result_2 {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {U₁ W₁ U₂ W₂ : Set V} (hb₁ : G.IsBipartiteWith U₁ W₁) (hu₁ : U₁ ∪ W₁ = Set.univ)
    (hb₂ : G.IsBipartiteWith U₂ W₂) (hu₂ : U₂ ∪ W₂ = Set.univ) :
    (U₁ = U₂ ∧ W₁ = W₂) ∨ (U₁ = W₂ ∧ W₁ = U₂) :=
  IsBipartiteWith.eq_or_eq_swap_of_connected hconn hb₁ hu₁ hb₂ hu₂

/-- **Independence number of a bipartite graph with a large matching**:
if `G` is a finite bipartite graph with full bipartition `(U, W)` of sizes `|U| = m` and `|W| = n`
and contains a matching `M` on `2 * n` vertices, then `β(G) = m`. (Once the bipartition `(U, W)`
is fixed, connectedness and `m ≥ n ≥ 1` are not needed, slightly generalizing the source
statement.) -/
theorem result_4 {V : Type*} [Finite V] {G : SimpleGraph V}
    {U W : Set V} (hb : G.IsBipartiteWith U W) (hu : U ∪ W = Set.univ)
    {m n : ℕ} (hm : Nat.card U = m) (hn : Nat.card W = n)
    {M : G.Subgraph} (hM : M.IsMatching) (hcard : Nat.card M.verts = 2 * n) :
    G.indepNum = m :=
  hb.indepNum_eq_of_isMatching hu hm hn hM hcard

/-- **Bipartite bound-separation theorem, strict form** (`\label{theorem_Francesc}`, repaired
from `"perfect matching"` to `"matching of order 2n"`): if `G` is a finite bipartite graph with
full bipartition `(U, W)` of sizes `|U| = m ≥ n = |W|` (`1 ≤ n`), admits a matching of order
`2 * n`, and is not isomorphic to `completeBipartiteGraph U W`, then
`|V(G)| + δ(G) < 2|V(G)| - β(G)`. -/
theorem theorem_Francesc_lt {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U W : Set V} (hb : G.IsBipartiteWith U W) (hu : U ∪ W = Set.univ)
    {m n : ℕ} (hm : Nat.card U = m) (hn : Nat.card W = n) (hn1 : 1 ≤ n) (hnm : n ≤ m)
    {M : G.Subgraph} (hM : M.IsMatching) (hcard : Nat.card M.verts = 2 * n)
    (hnot_kmn : ¬ Nonempty (G ≃g completeBipartiteGraph U W)) :
    Fintype.card V + G.minDegree < 2 * Fintype.card V - G.indepNum :=
  hb.card_add_minDegree_lt_two_mul_card_sub_indepNum hu hm hn hn1 hnm hM hcard hnot_kmn

/-- **Bipartite bound-separation theorem** (`\label{theorem_Francesc}`, repaired from
`"perfect matching"` to `"matching of order 2n"`):
`|V(G)| + δ(G) ≠ 2|V(G)| - β(G)`. -/
theorem theorem_Francesc {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U W : Set V} (hb : G.IsBipartiteWith U W) (hu : U ∪ W = Set.univ)
    {m n : ℕ} (hm : Nat.card U = m) (hn : Nat.card W = n) (hn1 : 1 ≤ n) (hnm : n ≤ m)
    {M : G.Subgraph} (hM : M.IsMatching) (hcard : Nat.card M.verts = 2 * n)
    (hnot_kmn : ¬ Nonempty (G ≃g completeBipartiteGraph U W)) :
    Fintype.card V + G.minDegree ≠ 2 * Fintype.card V - G.indepNum :=
  ne_of_lt (theorem_Francesc_lt hb hu hm hn hn1 hnm hM hcard hnot_kmn)

/-- Concrete graph `K_{3,2} - e` on `Fin 3 ⊕ Fin 2`, obtained by deleting the edge between
`Sum.inl 2` and `Sum.inr 1` from `completeBipartiteGraph (Fin 3) (Fin 2)`. -/
def k32MinusEdge : SimpleGraph (Fin 3 ⊕ Fin 2) where
  Adj u v := (completeBipartiteGraph (Fin 3) (Fin 2)).Adj u v ∧
    ¬ ((u = Sum.inl 2 ∧ v = Sum.inr 1) ∨ (u = Sum.inr 1 ∧ v = Sum.inl 2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 (by tauto)⟩⟩
  loopless := ⟨fun u h ↦ (completeBipartiteGraph (Fin 3) (Fin 2)).loopless.irrefl u h.1⟩

/-- Decidable adjacency instance for `k32MinusEdge`. -/
instance instDecidableRelK32MinusEdgeAdj : DecidableRel k32MinusEdge.Adj :=
  fun u v ↦
    let _ : Decidable ((completeBipartiteGraph (Fin 3) (Fin 2)).Adj u v) :=
      inferInstanceAs (Decidable ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)))
    inferInstanceAs (Decidable ((completeBipartiteGraph (Fin 3) (Fin 2)).Adj u v ∧
      ¬ ((u = Sum.inl 2 ∧ v = Sum.inr 1) ∨ (u = Sum.inr 1 ∧ v = Sum.inl 2))))

/-- `k32MinusEdge` is connected. -/
theorem k32MinusEdge_connected : k32MinusEdge.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hto0 : ∀ w : Fin 3 ⊕ Fin 2, k32MinusEdge.Reachable w (Sum.inl 0) := by
    rintro (i | j)
    · have h1 : k32MinusEdge.Adj (Sum.inl i) (Sum.inr 0) := by
        simp [k32MinusEdge]
      have h2 : k32MinusEdge.Adj (Sum.inr 0) (Sum.inl 0) := by
        simp [k32MinusEdge]
      exact (Adj.reachable h1).trans (Adj.reachable h2)
    · have h1 : k32MinusEdge.Adj (Sum.inr j) (Sum.inl 0) := by
        simp [k32MinusEdge]
      exact Adj.reachable h1
  exact (hto0 u).trans (hto0 v).symm

/-- `k32MinusEdge` is bipartite with full parts `Set.range Sum.inl` (size `3`) and
`Set.range Sum.inr` (size `2`). -/
theorem k32MinusEdge_isBipartiteWith :
    k32MinusEdge.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      Set.range Sum.inl ∪ Set.range Sum.inr = (Set.univ : Set (Fin 3 ⊕ Fin 2)) ∧
      Nat.card (Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 2)) = 3 ∧
      Nat.card (Set.range (Sum.inr : Fin 2 → Fin 3 ⊕ Fin 2)) = 2 := by
  refine ⟨⟨(Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ by cases h1.trans h2.symm),
      ?_⟩, ?_, ?_, ?_⟩
  · rintro (i | j) (i' | j') hadj
    · simp [k32MinusEdge] at hadj
    · exact Or.inl ⟨⟨i, rfl⟩, ⟨j', rfl⟩⟩
    · exact Or.inr ⟨⟨j, rfl⟩, ⟨i', rfl⟩⟩
    · simp [k32MinusEdge] at hadj
  · ext (i | j) <;> simp
  · rw [Nat.card_congr (Equiv.ofInjective _ Sum.inl_injective).symm,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [Nat.card_congr (Equiv.ofInjective _ Sum.inr_injective).symm,
      Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `k32MinusEdge` is not isomorphic to `completeBipartiteGraph (Set.range Sum.inl)
(Set.range Sum.inr)`. -/
theorem k32MinusEdge_not_iso_completeBipartite :
    ¬ Nonempty (k32MinusEdge ≃g
      completeBipartiteGraph (Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 2))
        (Set.range (Sum.inr : Fin 2 → Fin 3 ⊕ Fin 2))) := by
  have hnbr : k32MinusEdge.neighborFinset (Sum.inl 2) = {Sum.inr 0} := by
    ext (i | j)
    · rw [Finset.mem_singleton, mem_neighborFinset]
      simp [k32MinusEdge]
    · rw [Finset.mem_singleton, mem_neighborFinset]
      fin_cases j <;> simp [k32MinusEdge]
  have hdeg1 : k32MinusEdge.degree (Sum.inl 2) = 1 := by
    rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_singleton]
  classical
  rintro ⟨e⟩
  let K := completeBipartiteGraph (Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 2))
    (Set.range (Sum.inr : Fin 2 → Fin 3 ⊕ Fin 2))
  have hdeg_ge2 : ∀ x : ↑(Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 2)) ⊕
      ↑(Set.range (Sum.inr : Fin 2 → Fin 3 ⊕ Fin 2)), 2 ≤ K.degree x := by
    rintro (⟨_, i, rfl⟩ | ⟨_, j, rfl⟩)
    · let S : Finset (↑(Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 2)) ⊕
          ↑(Set.range (Sum.inr : Fin 2 → Fin 3 ⊕ Fin 2))) :=
        {Sum.inr ⟨Sum.inr 0, ⟨0, rfl⟩⟩, Sum.inr ⟨Sum.inr 1, ⟨1, rfl⟩⟩}
      have hS_sub : S ⊆ K.neighborFinset (Sum.inl ⟨Sum.inl i, ⟨i, rfl⟩⟩) := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton, S] at hy
        rcases hy with rfl | rfl <;> simp [K]
      have hS_card : S.card = 2 := Finset.card_pair (by simp [Subtype.ext_iff])
      rw [← card_neighborFinset_eq_degree]
      exact hS_card.symm.trans_le (Finset.card_le_card hS_sub)
    · let S : Finset (↑(Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 2)) ⊕
          ↑(Set.range (Sum.inr : Fin 2 → Fin 3 ⊕ Fin 2))) :=
        {Sum.inl ⟨Sum.inl 0, ⟨0, rfl⟩⟩, Sum.inl ⟨Sum.inl 1, ⟨1, rfl⟩⟩}
      have hS_sub : S ⊆ K.neighborFinset (Sum.inr ⟨Sum.inr j, ⟨j, rfl⟩⟩) := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton, S] at hy
        rcases hy with rfl | rfl <;> simp [K]
      have hS_card : S.card = 2 := Finset.card_pair (by simp [Subtype.ext_iff])
      rw [← card_neighborFinset_eq_degree]
      exact hS_card.symm.trans_le (Finset.card_le_card hS_sub)
  have heq : K.degree (e (Sum.inl 2)) = k32MinusEdge.degree (Sum.inl 2) :=
    e.degree_eq (Sum.inl 2)
  have h2 := hdeg_ge2 (e (Sum.inl 2))
  omega

/-- Explicit `4`-vertex matching in `k32MinusEdge` pairing `Sum.inl 0 ↔ Sum.inr 0` and
`Sum.inl 1 ↔ Sum.inr 1`. -/
def k32MinusEdgeMatching : k32MinusEdge.Subgraph where
  verts := {Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1}
  Adj u v :=
    (u = Sum.inl 0 ∧ v = Sum.inr 0) ∨ (u = Sum.inr 0 ∧ v = Sum.inl 0) ∨
    (u = Sum.inl 1 ∧ v = Sum.inr 1) ∨ (u = Sum.inr 1 ∧ v = Sum.inl 1)
  adj_sub {u v} h := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [k32MinusEdge]
  edge_vert {u v} h := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩

/-- `k32MinusEdgeMatching` is a matching of order `4` in `k32MinusEdge`. -/
theorem k32MinusEdgeMatching_isMatching :
    k32MinusEdgeMatching.IsMatching ∧ Nat.card k32MinusEdgeMatching.verts = 4 := by
  refine ⟨fun v hv ↦ ?_, ?_⟩
  · change v ∈ ({Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1} : Set (Fin 3 ⊕ Fin 2)) at hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · refine ⟨Sum.inr 0, by simp [k32MinusEdgeMatching], fun y hy ↦ ?_⟩
      rcases hy with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · rfl
      all_goals simp at h
    · refine ⟨Sum.inr 1, by simp [k32MinusEdgeMatching], fun y hy ↦ ?_⟩
      rcases hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
      · simp at h
      · simp at h
      · rfl
      · simp at h
    · refine ⟨Sum.inl 0, by simp [k32MinusEdgeMatching], fun y hy ↦ ?_⟩
      rcases hy with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · simp at h
      · rfl
      all_goals simp at h
    · refine ⟨Sum.inl 1, by simp [k32MinusEdgeMatching], fun y hy ↦ ?_⟩
      rcases hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
      · simp at h
      · simp at h
      · simp at h
      · rfl
  · classical
    let S : Finset (Fin 3 ⊕ Fin 2) := {Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1}
    have hset : k32MinusEdgeMatching.verts = (S : Set (Fin 3 ⊕ Fin 2)) := by
      simp [k32MinusEdgeMatching, S]
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide

/-- **Joint non-vacuity witness for `theorem_Francesc`**: `k32MinusEdge` (`K_{3,2} - e`)
satisfies every hypothesis of `theorem_Francesc` (as well as connectedness), and attains
`|V| + δ = 6 < 7 = 2|V| - β`. -/
theorem theorem_Francesc_witness :
    k32MinusEdge.Connected ∧
      Fintype.card (Fin 3 ⊕ Fin 2) + k32MinusEdge.minDegree <
        2 * Fintype.card (Fin 3 ⊕ Fin 2) - k32MinusEdge.indepNum := by
  obtain ⟨hb, hu, hm, hn⟩ := k32MinusEdge_isBipartiteWith
  obtain ⟨hM, hcard⟩ := k32MinusEdgeMatching_isMatching
  exact ⟨k32MinusEdge_connected,
    theorem_Francesc_lt hb hu hm hn (by omega) (by omega) hM hcard
      k32MinusEdge_not_iso_completeBipartite⟩

end Papers.arxiv_2311_14923
