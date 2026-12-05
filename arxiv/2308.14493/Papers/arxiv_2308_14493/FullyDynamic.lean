module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hriday G, Pranav Saikiran Sista, Apurba
   Das, "Efficient Batch Dynamic Graphlet Counting", arXiv:2308.14493,
   https://arxiv.org/abs/2308.14493. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14493.Incremental

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Card

/-!
# Fully Dynamic Batch Graphlet Counting: Algorithm 2 (`FDGC`) and Lemma 2

This module formalizes the fully dynamic batch graphlet counting algorithm **FDGC** (Algorithm
2, `main.tex:273-315`), **Lemma 2** (`main.tex:317-331`), the general
size-$k$ fully dynamic batch update problem (**Problem 1**, `main.tex:145-147`), and the
overlap-cancellation batch preprocessing described in Section 5 (`main.tex:386`) of Hriday G,
Pranav Saikiran Sista, and Apurba Das, *"Efficient Batch Dynamic Graphlet Counting"*
(`arXiv:2308.14493`).

## Main definitions

- `Papers.arxiv_2308_14493.DynamicBatch` and `DynamicBatch.ValidFor`: a fully dynamic batch
  $\mathcal{B} = (\mathcal{A}, \mathcal{D})$ of edges to add and edges to delete, together with
  the Section 3 standing validity conditions (`Disjoint G.edgeSet A` and `D ⊆ G.edgeSet`,
  `main.tex:126`).
- `Papers.arxiv_2308_14493.applyBatch`: fully dynamic graph update
  $G' = (G \setminus \mathcal{D}) \cup \mathcal{A}$ (`main.tex:146, 310`).
- `Papers.arxiv_2308_14493.fdLocalH`, `fdGraphA`, and `fdGraphB`: the local subgraphs
  $H = \bigcup_{e \in \mathcal{A} \cup \mathcal{D}} G[N_r^G(e)]$,
  $\mathcal{G}_a = (H \setminus \mathcal{D}) \cup \mathcal{A}$, and
  $\mathcal{G}_b = (H \setminus \mathcal{A}) \cup \mathcal{D}$ (`main.tex:281, 295-297`).
- `Papers.arxiv_2308_14493.DynamicBatchFin`, `fdgcGraphA`, `fdgcGraphB`, `fdgcStep`, and
  `fdgcStream`: computable Algorithm 2 (`FDGC`) calling `pgd`.
- `Papers.arxiv_2308_14493.normalizeBatch`: overlap cancellation and normalization preprocessing
  (`main.tex:386`).

## Main results

- `Papers.arxiv_2308_14493.fullyDynamic_copyCount_update_of_between`: general size-$k$ fully
  dynamic sandwich theorem for any connected pattern of size $k \ge 2$ and hop radius $r \ge k - 1$
  (covering both the literal union $H = \bigcup_{e \in \mathcal{A} \cup \mathcal{D}} G[N_r^G(e)]$
  and the induced-on-union variant).
- `Papers.arxiv_2308_14493.fullyDynamic_copyCount_update_general`: general size-$k$ fully
  dynamic update identity (`Problem 1`).
- `Papers.arxiv_2308_14493.lemma2_fullyDynamic_graphlet4_update` (and `_nat`): **Lemma 2**
  single-batch update identity $\mathcal{F}_4^{G'} = \mathcal{F}_4^G + \mathcal{C}_a -
  \mathcal{C}_b$.
- `Papers.arxiv_2308_14493.fdgcStep_correct`, `fdgcStream_correct`, and
  `fdgcStream_from_empty_correct`: complete single-batch and multi-batch stream correctness of
  Algorithm 2 (`FDGC`).
-/

public section

namespace Papers.arxiv_2308_14493

open SimpleGraph

/-! ### 1. Dynamic Batches, Graph Update, and Preprocessing (`main.tex:126, 145-147, 386`) -/

section Batches

variable {V : Type*}

/-- A fully dynamic batch $\mathcal{B} = (\mathcal{A}, \mathcal{D})$ consisting of a set of edges
`add` to insert and a set of edges `del` to delete (`main.tex:146, 281`). -/
@[ext]
structure DynamicBatch (V : Type*) where
  /-- Edges $\mathcal{A}$ to be added. -/
  add : Set (Sym2 V)
  /-- Edges $\mathcal{D}$ to be deleted. -/
  del : Set (Sym2 V)

/-- Standing batch validity condition (`main.tex:126`): every edge in `add` is a new edge not
currently in `G`, and every edge in `del` is an existing edge of `G`. -/
def DynamicBatch.ValidFor (b : DynamicBatch V) (G : SimpleGraph V) : Prop :=
  Disjoint G.edgeSet b.add ∧ b.del ⊆ G.edgeSet

/-- Characterization of `DynamicBatch.ValidFor`. -/
theorem DynamicBatch.validFor_iff {b : DynamicBatch V} {G : SimpleGraph V} :
    b.ValidFor G ↔ Disjoint G.edgeSet b.add ∧ b.del ⊆ G.edgeSet := by
  rfl

/-- Validity implies `add` and `del` are disjoint. -/
theorem DynamicBatch.ValidFor.disjoint_add_del {b : DynamicBatch V} {G : SimpleGraph V}
    (h : b.ValidFor G) : Disjoint b.add b.del :=
  (h.1.mono_left h.2).symm

/-- Fully dynamic graph update $G' = (G \setminus \mathcal{D}) \cup \mathcal{A}$
(`main.tex:146, 310`). -/
def applyBatch (G : SimpleGraph V) (A D : Set (Sym2 V)) : SimpleGraph V :=
  (G.deleteEdges D) ⊔ SimpleGraph.fromEdgeSet A

/-- Adjacency characterization of `applyBatch`. -/
theorem applyBatch_adj {G : SimpleGraph V} {A D : Set (Sym2 V)} {u v : V} :
    (applyBatch G A D).Adj u v ↔ (G.Adj u v ∧ s(u, v) ∉ D) ∨ (s(u, v) ∈ A ∧ u ≠ v) := by
  simp [applyBatch, SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj]

/-- When `A` and `D` are disjoint, adding `A` then deleting `D` (`main.tex:146`) coincides with
deleting `D` then adding `A` (`main.tex:310`). -/
theorem applyBatch_eq_add_delete {G : SimpleGraph V} {A D : Set (Sym2 V)} (hAD : Disjoint A D) :
    applyBatch G A D = (applyAdd G A).deleteEdges D := by
  ext u v
  rw [applyBatch_adj, SimpleGraph.deleteEdges_adj, applyAdd_adj]
  constructor
  · rintro (⟨hG, hnD⟩ | ⟨hA, hne⟩)
    · exact ⟨Or.inl hG, hnD⟩
    · exact ⟨Or.inr ⟨hA, hne⟩, Set.disjoint_left.mp hAD hA⟩
  · rintro ⟨hG | ⟨hA, hne⟩, hnD⟩
    · exact Or.inl ⟨hG, hnD⟩
    · exact Or.inr ⟨hA, hne⟩

/-- When `D = ∅`, `applyBatch` reduces to incremental `applyAdd`. -/
@[simp]
theorem applyBatch_empty_del (G : SimpleGraph V) (A : Set (Sym2 V)) :
    applyBatch G A ∅ = applyAdd G A := by
  ext u v
  simp [applyBatch_adj, applyAdd_adj]

/-- When `A = ∅`, `applyBatch` reduces to pure edge deletion `G.deleteEdges D`. -/
@[simp]
theorem applyBatch_empty_add (G : SimpleGraph V) (D : Set (Sym2 V)) :
    applyBatch G ∅ D = G.deleteEdges D := by
  simp [applyBatch]

/-- Batch preprocessing (`main.tex:386`): cancels edges present in both raw add/delete sets and
removes no-op insertions/deletions relative to `G`. -/
def normalizeBatch (G : SimpleGraph V) (A D : Set (Sym2 V)) : DynamicBatch V where
  add := (A \ D) \ G.edgeSet
  del := (D \ A) ∩ G.edgeSet

/-- The normalized batch is always valid for `G`. -/
theorem normalizeBatch_validFor (G : SimpleGraph V) (A D : Set (Sym2 V)) :
    (normalizeBatch G A D).ValidFor G := by
  refine ⟨?_, Set.inter_subset_right⟩
  exact Set.disjoint_left.mpr fun _ he hmem ↦ hmem.2 he

/-- Applying `normalizeBatch G A D` yields the exact same updated graph as applying the
overlap-cancelled sets `(A \ D, D \ A)`. -/
theorem applyBatch_normalizeBatch (G : SimpleGraph V) (A D : Set (Sym2 V)) :
    applyBatch G (normalizeBatch G A D).add (normalizeBatch G A D).del =
      applyBatch G (A \ D) (D \ A) := by
  ext u v
  simp only [applyBatch_adj, normalizeBatch, Set.mem_sdiff, Set.mem_inter_iff,
    SimpleGraph.mem_edgeSet]
  by_cases hG : G.Adj u v
  · by_cases hA : s(u, v) ∈ A <;> by_cases hD : s(u, v) ∈ D <;> simp [hG, hA, hD]
  · by_cases hA : s(u, v) ∈ A <;> by_cases hD : s(u, v) ∈ D <;> simp [hG, hA, hD]

end Batches

/-! ### 2. Local Subgraphs $H$, $\mathcal{G}_a$, $\mathcal{G}_b$ (`main.tex:281, 295-297`) -/

section FullyDynamicLocal

variable {V : Type*}

/-- Subgraph of `⊤ : SimpleGraph V` carrying the non-diagonal edges of `S` and their incident
vertices. -/
def edgeBatchSubgraph (S : Set (Sym2 V)) : (⊤ : SimpleGraph V).Subgraph where
  verts := {v : V | ∃ w : V, (SimpleGraph.fromEdgeSet S).Adj v w}
  Adj := (SimpleGraph.fromEdgeSet S).Adj
  adj_sub h := h.ne
  edge_vert h := ⟨_, h⟩
  symm := (SimpleGraph.fromEdgeSet S).symm

/-- Adjacency of `edgeBatchSubgraph S` coincides with `(SimpleGraph.fromEdgeSet S).Adj`. -/
@[simp]
theorem edgeBatchSubgraph_adj (S : Set (Sym2 V)) (u v : V) :
    (edgeBatchSubgraph S).Adj u v ↔ s(u, v) ∈ S ∧ u ≠ v := by
  change (SimpleGraph.fromEdgeSet S).Adj u v ↔ _
  exact SimpleGraph.fromEdgeSet_adj S

/-- The spanning graph of `edgeBatchSubgraph S` is `SimpleGraph.fromEdgeSet S`. -/
@[simp]
theorem edgeBatchSubgraph_spanningCoe (S : Set (Sym2 V)) :
    (edgeBatchSubgraph S).spanningCoe = SimpleGraph.fromEdgeSet S := by
  ext u v
  exact Iff.rfl

/-- The local subgraph $H = \bigcup_{e \in \mathcal{A} \cup \mathcal{D}} G[N_r^G(e)]$
(`main.tex:281, 295`), computed in the pre-update graph `G`. -/
def fdLocalH (G : SimpleGraph V) (A D : Set (Sym2 V)) (r : ℕ := 3) :
    (⊤ : SimpleGraph V).Subgraph :=
  localSubgraph G (A ∪ D) r

/-- The local subgraph $\mathcal{G}_a = (H \setminus \mathcal{D}) \cup \mathcal{A}$
(`main.tex:281, 296`). -/
def fdGraphA (G : SimpleGraph V) (A D : Set (Sym2 V)) (r : ℕ := 3) :
    (⊤ : SimpleGraph V).Subgraph :=
  ((fdLocalH G A D r).deleteEdges D) ⊔ edgeBatchSubgraph A

/-- The local subgraph $\mathcal{G}_b = (H \setminus \mathcal{A}) \cup \mathcal{D}$
(`main.tex:281, 297`). -/
def fdGraphB (G : SimpleGraph V) (A D : Set (Sym2 V)) (r : ℕ := 3) :
    (⊤ : SimpleGraph V).Subgraph :=
  ((fdLocalH G A D r).deleteEdges A) ⊔ edgeBatchSubgraph D

/-- Vertex set of `fdGraphA G A D r` equals `(fdLocalH G A D r).verts`. -/
theorem fdGraphA_verts (G : SimpleGraph V) (A D : Set (Sym2 V)) (r : ℕ) :
    (fdGraphA G A D r).verts = (fdLocalH G A D r).verts := by
  ext v
  simp only [fdGraphA, SimpleGraph.Subgraph.verts_sup, SimpleGraph.Subgraph.deleteEdges_verts,
    Set.mem_union, or_iff_left_iff_imp]
  rintro ⟨w, hvw⟩
  rw [SimpleGraph.fromEdgeSet_adj] at hvw
  rw [fdLocalH, localSubgraph_verts]
  exact Set.mem_biUnion (Or.inl hvw.1) (mem_edgeNeighborhood_of_mem (Sym2.mem_mk_left v w) r)

/-- Vertex set of `fdGraphB G A D r` equals `(fdLocalH G A D r).verts`. -/
theorem fdGraphB_verts (G : SimpleGraph V) (A D : Set (Sym2 V)) (r : ℕ) :
    (fdGraphB G A D r).verts = (fdLocalH G A D r).verts := by
  ext v
  simp only [fdGraphB, SimpleGraph.Subgraph.verts_sup, SimpleGraph.Subgraph.deleteEdges_verts,
    Set.mem_union, or_iff_left_iff_imp]
  rintro ⟨w, hvw⟩
  rw [SimpleGraph.fromEdgeSet_adj] at hvw
  rw [fdLocalH, localSubgraph_verts]
  exact Set.mem_biUnion (Or.inr hvw.1) (mem_edgeNeighborhood_of_mem (Sym2.mem_mk_left v w) r)

/-! ### 3. Key Walk-Minimality Lemma and Fully Dynamic Sandwich Theorem -/

private lemma exists_edge_neighborhood_of_connected_after {G : SimpleGraph V}
    {A D : Set (Sym2 V)} {S : Set V} [Fintype S]
    (hconn : ((applyBatch G A D).induce S).Connected)
    {u₀ v₀ : V} (hu₀ : u₀ ∈ S) (hv₀ : v₀ ∈ S) (huv₀ : u₀ ≠ v₀) (he₀ : s(u₀, v₀) ∈ A ∪ D)
    {r : ℕ} (hr : Fintype.card S - 1 ≤ r)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : G.Adj x y) :
    ∃ e ∈ A ∪ D, x ∈ edgeNeighborhood G e r ∧ y ∈ edgeNeighborhood G e r := by
  classical
  let G' := applyBatch G A D
  let U : Set V := {u ∈ S | ∃ w ∈ S, u ≠ w ∧ s(u, w) ∈ A ∪ D}
  have hu₀U : u₀ ∈ U := ⟨hu₀, v₀, hv₀, huv₀, he₀⟩
  have h1r : 1 ≤ r := by
    have hcard2 : 2 ≤ Fintype.card S := by
      have hne : (⟨u₀, hu₀⟩ : S) ≠ ⟨v₀, hv₀⟩ := fun h ↦ huv₀ (congrArg Subtype.val h)
      have _ : Nontrivial S := ⟨⟨⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, hne⟩⟩
      exact Fintype.one_lt_card
    omega
  -- Helper: if a vertex `a ∈ U` is adjacent in `G` to `b`, then both lie in an edge neighborhood.
  have hmemU : ∀ {a b : V}, a ∈ U → G.Adj a b →
      ∃ e ∈ A ∪ D, a ∈ edgeNeighborhood G e r ∧ b ∈ edgeNeighborhood G e r := by
    rintro a b ⟨_, w, _, _, haw⟩ hab
    refine ⟨s(a, w), haw, mem_edgeNeighborhood_of_mem (Sym2.mem_mk_left a w) r,
      mem_edgeNeighborhood.mpr ⟨a, Sym2.mem_mk_left a w, ?_⟩⟩
    rw [mem_kHopNeighborhood_iff_exists_walk]
    exact ⟨hab.toWalk, by simpa using h1r⟩
  by_cases hxU : x ∈ U
  · exact hmemU hxU hxy
  by_cases hyU : y ∈ U
  · obtain ⟨e, he, hy', hx'⟩ := hmemU hyU hxy.symm
    exact ⟨e, he, hx', hy'⟩
  -- Neither `x` nor `y` belongs to `U`. Take a shortest walk in `G'[S]` from `x` to `U`.
  let ReachLen (n : ℕ) : Prop :=
    ∃ u : S, u.1 ∈ U ∧ ∃ p : (G'.induce S).Walk ⟨x, hx⟩ u, p.length = n
  have hex : ∃ n, ReachLen n := by
    obtain ⟨w⟩ := hconn ⟨x, hx⟩ ⟨u₀, hu₀⟩
    exact ⟨w.length, ⟨u₀, hu₀⟩, hu₀U, w, rfl⟩
  let n₀ := Nat.find hex
  have hmin : ∀ m < n₀, ¬ReachLen m := fun m hm ↦ Nat.find_min hex hm
  obtain ⟨u, huU, p₀, hp₀_len⟩ := Nat.find_spec hex
  -- Replace `p₀` with `p₀.bypass` (still a path of minimum length `n₀`).
  let pPath : (G'.induce S).Path ⟨x, hx⟩ u := ⟨p₀.bypass, p₀.bypass_isPath⟩
  have hp_len : pPath.1.length = n₀ := by
    have hle : pPath.1.length ≤ n₀ := (SimpleGraph.Walk.length_bypass_le_length p₀).trans_eq hp₀_len
    by_contra hne
    exact hmin pPath.1.length (by omega) ⟨u, huU, pPath.1, rfl⟩
  have hp_nodup : pPath.1.support.Nodup := pPath.2.support_nodup
  -- Every vertex `z ∈ pPath.1.support` with `z ≠ u` satisfies `z.1 ∉ U`.
  have hno_early_U : ∀ z : S, z ∈ pPath.1.support → z ≠ u → z.1 ∉ U := by
    intro z hz hzu hzU
    let q := pPath.1.takeUntil z hz
    have hlt : q.length < pPath.1.length := by
      have hdecomp := pPath.1.take_spec hz
      have hsum : q.length + (pPath.1.dropUntil z hz).length = pPath.1.length := by
        rw [← SimpleGraph.Walk.length_append, hdecomp]
      have hdrop_pos : 0 < (pPath.1.dropUntil z hz).length := by
        cases hdrop : pPath.1.dropUntil z hz with
        | nil => exact absurd rfl hzu
        | cons _ _ => simp
      omega
    exact hmin q.length (hp_len ▸ hlt) ⟨z, hzU, q, rfl⟩
  -- Every path `q` in `G'[S]` whose non-final vertices avoid `U` transfers to a walk in `G`.
  have htransferPath : ∀ {a b : S} (q : (G'.induce S).Walk a b),
      q.IsPath → (∀ z : S, z ∈ q.support → z ≠ b → z.1 ∉ U) →
      ∃ qG : G.Walk a.1 b.1, qG.length = q.length := by
    intro a b q hq
    induction q with
    | nil =>
      intro _
      exact ⟨.nil, rfl⟩
    | @cons a₁ a₂ b₁ hadj q' ih =>
      intro havoid
      have hne_end : a₁ ≠ b₁ := by
        intro heq
        subst heq
        have hnd := hq.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (SimpleGraph.Walk.end_mem_support q')
      have ha₁_not_U : a₁.1 ∉ U :=
        havoid a₁ (SimpleGraph.Walk.start_mem_support _) hne_end
      have hGadj : G.Adj a₁.1 a₂.1 := by
        have hstep : G'.Adj a₁.1 a₂.1 := hadj
        rw [applyBatch_adj] at hstep
        rcases hstep with ⟨hG, _⟩ | ⟨hA, hne⟩
        · exact hG
        · exact absurd ⟨a₁.2, a₂.1, a₂.2, hne, Or.inl hA⟩ ha₁_not_U
      have havoid' : ∀ z : S, z ∈ q'.support → z ≠ b₁ → z.1 ∉ U :=
        fun z hz hne ↦ havoid z (List.mem_cons_of_mem a₁ hz) hne
      obtain ⟨qG', hlen'⟩ := ih hq.of_cons havoid'
      exact ⟨.cons hGadj qG', by simp [hlen']⟩
  -- Transfer `pPath.1` into `G`.
  obtain ⟨pG, hpG_len⟩ := htransferPath pPath.1 pPath.2 hno_early_U
  -- Since `u.1 ∈ U`, obtain an edge `e = s(u.1, w) ∈ A ∪ D` with `w ∈ S`, `u.1 ≠ w`.
  obtain ⟨_, w, hwS, huw, heuw⟩ := huU
  have hwU : w ∈ U := ⟨hwS, u.1, u.2, huw.symm, by rwa [Sym2.eq_swap]⟩
  have hw_not_supp : (⟨w, hwS⟩ : S) ∉ pPath.1.support := by
    intro hmem
    have hne : (⟨w, hwS⟩ : S) ≠ u := fun h ↦ huw (congrArg Subtype.val h).symm
    exact hno_early_U ⟨w, hwS⟩ hmem hne hwU
  -- Bound the support length using `w ∉ pPath.1.support` (and `y ∉ pPath.1.support` if applicable).
  let suppFinset : Finset S := pPath.1.support.toFinset
  have hsupp_card : suppFinset.card = pPath.1.length + 1 := by
    rw [List.toFinset_card_of_nodup hp_nodup, SimpleGraph.Walk.length_support]
  by_cases hy_supp : (⟨y, hy⟩ : S) ∈ pPath.1.support
  · -- Subcase A: `y` lies on `pPath`.
    have hle_card : suppFinset.card + 1 ≤ Fintype.card S := by
      have hw_not_fin : (⟨w, hwS⟩ : S) ∉ suppFinset := by
        simpa [suppFinset] using hw_not_supp
      have hcard_ins : (insert (⟨w, hwS⟩ : S) suppFinset).card = suppFinset.card + 1 :=
        Finset.card_insert_of_notMem hw_not_fin
      rw [← hcard_ins]
      exact Finset.card_le_univ _
    have hp_le_r : pPath.1.length ≤ r := by omega
    -- Subwalk from `y` to `u` along `pPath` also transfers to `G` and has length ≤ `r`.
    let qy := pPath.1.dropUntil ⟨y, hy⟩ hy_supp
    have hqy_path : qy.IsPath := pPath.2.dropUntil hy_supp
    have hqy_sub : ∀ z : S, z ∈ qy.support → z ∈ pPath.1.support :=
      fun z hz ↦ SimpleGraph.Walk.support_dropUntil_subset_support pPath.1 hy_supp hz
    obtain ⟨qyG, hqyG_len⟩ :=
      htransferPath qy hqy_path (fun z hz hne ↦ hno_early_U z (hqy_sub z hz) hne)
    have hqy_le : qy.length ≤ pPath.1.length := by
      have hdecomp := pPath.1.take_spec hy_supp
      have hsum : (pPath.1.takeUntil ⟨y, hy⟩ hy_supp).length + qy.length = pPath.1.length := by
        rw [← SimpleGraph.Walk.length_append, hdecomp]
      omega
    refine ⟨s(u.1, w), heuw,
      mem_edgeNeighborhood.mpr ⟨u.1, Sym2.mem_mk_left u.1 w, ?_⟩,
      mem_edgeNeighborhood.mpr ⟨u.1, Sym2.mem_mk_left u.1 w, ?_⟩⟩
    · rw [mem_kHopNeighborhood_iff_exists_walk]
      exact ⟨pG.reverse, by rw [SimpleGraph.Walk.length_reverse, hpG_len]; exact hp_le_r⟩
    · rw [mem_kHopNeighborhood_iff_exists_walk]
      exact ⟨qyG.reverse, by rw [SimpleGraph.Walk.length_reverse, hqyG_len]; omega⟩
  · -- Subcase B: `y ∉ pPath.support`, so `y` and `w` are distinct vertices outside `suppFinset`.
    have hyw : (⟨y, hy⟩ : S) ≠ ⟨w, hwS⟩ := by
      intro h
      have : y = w := congrArg Subtype.val h
      exact hyU (this ▸ hwU)
    have hle_card : suppFinset.card + 2 ≤ Fintype.card S := by
      have hw_not_fin : (⟨w, hwS⟩ : S) ∉ suppFinset := by
        simpa [suppFinset] using hw_not_supp
      have hy_not_fin : (⟨y, hy⟩ : S) ∉ suppFinset := by
        simpa [suppFinset] using hy_supp
      have hy_not_ins : (⟨y, hy⟩ : S) ∉ insert (⟨w, hwS⟩ : S) suppFinset := by
        simp [hyw, hy_not_fin]
      have hcard_ins : (insert (⟨y, hy⟩ : S) (insert (⟨w, hwS⟩ : S) suppFinset)).card =
          suppFinset.card + 2 := by
        rw [Finset.card_insert_of_notMem hy_not_ins, Finset.card_insert_of_notMem hw_not_fin]
      rw [← hcard_ins]
      exact Finset.card_le_univ _
    have hp_succ_le_r : pPath.1.length + 1 ≤ r := by omega
    refine ⟨s(u.1, w), heuw,
      mem_edgeNeighborhood.mpr ⟨u.1, Sym2.mem_mk_left u.1 w, ?_⟩,
      mem_edgeNeighborhood.mpr ⟨u.1, Sym2.mem_mk_left u.1 w, ?_⟩⟩
    · rw [mem_kHopNeighborhood_iff_exists_walk]
      exact ⟨pG.reverse, by rw [SimpleGraph.Walk.length_reverse, hpG_len]; omega⟩
    · rw [mem_kHopNeighborhood_iff_exists_walk]
      exact ⟨pG.reverse.concat hxy, by
        rw [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_reverse, hpG_len]
        exact hp_succ_le_r⟩

private lemma exists_edge_neighborhood_of_connected_before {G : SimpleGraph V}
    {A D : Set (Sym2 V)} {S : Set V} [Fintype S]
    (hconn : (G.induce S).Connected)
    {u₀ v₀ : V} (hu₀ : u₀ ∈ S) (he₀ : s(u₀, v₀) ∈ A ∪ D)
    {r : ℕ} (hr : Fintype.card S - 1 ≤ r)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ e ∈ A ∪ D, x ∈ edgeNeighborhood G e r ∧ y ∈ edgeNeighborhood G e r := by
  classical
  have hreach : ∀ v ∈ S, v ∈ kHopNeighborhood G u₀ r := by
    intro v hv
    obtain ⟨w⟩ := hconn ⟨u₀, hu₀⟩ ⟨v, hv⟩
    let p := w.toPath
    have hlt : p.1.length < Fintype.card S := p.2.length_lt
    have hle : p.1.length ≤ r := by omega
    rw [mem_kHopNeighborhood_iff_exists_walk]
    let f : G.induce S →g G := { toFun := Subtype.val, map_rel' := id }
    exact ⟨p.1.map f, by rw [SimpleGraph.Walk.length_map]; exact hle⟩
  exact ⟨s(u₀, v₀), he₀,
    mem_edgeNeighborhood.mpr ⟨u₀, Sym2.mem_mk_left u₀ v₀, hreach x hx⟩,
    mem_edgeNeighborhood.mpr ⟨u₀, Sym2.mem_mk_left u₀ v₀, hreach y hy⟩⟩

/-- **General size-$k$ fully dynamic sandwich theorem**: for any connected pattern `P` on `k ≥ 2`
vertices, hop radius `r ≥ k - 1`, valid batch `(A, D)` (`Disjoint G.edgeSet A` and
`D ⊆ G.edgeSet`), and any local subgraph `H` sandwiched between `fdLocalH G A D r` and `G`
(`fdLocalH G A D r ≤ H` and `H.spanningCoe ≤ G`), setting
`Ga = (H.deleteEdges D) ⊔ edgeBatchSubgraph A` and
`Gb = (H.deleteEdges A) ⊔ edgeBatchSubgraph D` yields
`count (applyBatch G A D) P + count Gb.coe P = count G P + count Ga.coe P`. -/
theorem fullyDynamic_copyCount_update_of_between {W : Type*} [Finite V] [Fintype W] [Nontrivial W]
    (G : SimpleGraph V) (A D : Set (Sym2 V))
    (hA : Disjoint G.edgeSet A) (hD : D ⊆ G.edgeSet)
    {r : ℕ} (hr : Fintype.card W - 1 ≤ r)
    (H : (⊤ : SimpleGraph V).Subgraph)
    (hlo : fdLocalH G A D r ≤ H) (hhi : H.spanningCoe ≤ G)
    (P : SimpleGraph W) (hconn : P.Connected) :
    inducedCopyCount (applyBatch G A D) P +
        inducedCopyCount ((H.deleteEdges A) ⊔ edgeBatchSubgraph D).coe P =
      inducedCopyCount G P +
        inducedCopyCount ((H.deleteEdges D) ⊔ edgeBatchSubgraph A).coe P := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let G' := applyBatch G A D
  let Ga := (H.deleteEdges D) ⊔ edgeBatchSubgraph A
  let Gb := (H.deleteEdges A) ⊔ edgeBatchSubgraph D
  have hAD : Disjoint A D := (hA.mono_left hD).symm
  have hGa_adj : ∀ u v : V,
      Ga.spanningCoe.Adj u v ↔ (H.Adj u v ∧ s(u, v) ∉ D) ∨ (s(u, v) ∈ A ∧ u ≠ v) := by
    intro u v
    simp [Ga, SimpleGraph.Subgraph.deleteEdges_adj]
  have hGb_adj : ∀ u v : V,
      Gb.spanningCoe.Adj u v ↔ (H.Adj u v ∧ s(u, v) ∉ A) ∨ (s(u, v) ∈ D ∧ u ≠ v) := by
    intro u v
    simp [Gb, SimpleGraph.Subgraph.deleteEdges_adj]
  have hGa_le : Ga.spanningCoe ≤ G' := by
    intro u v huv
    rw [hGa_adj] at huv
    rw [applyBatch_adj]
    rcases huv with ⟨hH, hnD⟩ | hA'
    · exact Or.inl ⟨hhi hH, hnD⟩
    · exact Or.inr hA'
  have hGb_le : Gb.spanningCoe ≤ G := by
    intro u v huv
    rw [hGb_adj] at huv
    rcases huv with ⟨hH, _⟩ | ⟨hmemD, _⟩
    · exact hhi hH
    · exact hD hmemD
  rw [inducedCopyCount_subgraph_coe_eq_spanningCoe Ga hconn,
    inducedCopyCount_subgraph_coe_eq_spanningCoe Gb hconn]
  refine inducedCopyCount_diff_eq_of_pointwise G' G Ga.spanningCoe Gb.spanningCoe P fun S ↦ ?_
  by_cases htouch : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ s(u, v) ∈ A ∪ D
  · right
    rcases htouch with ⟨u₀, hu₀, v₀, hv₀, huv₀, he₀⟩
    by_cases hgood :
        ((G'.induce S).Connected ∨ (G.induce S).Connected) ∧ Fintype.card S = Fintype.card W
    · obtain ⟨hconnAny, hcardS⟩ := hgood
      have hrS : Fintype.card S - 1 ≤ r := hcardS ▸ hr
      have hH_eq_G : ∀ x ∈ S, ∀ y ∈ S, H.Adj x y ↔ G.Adj x y := by
        intro x hx y hy
        refine ⟨fun hH ↦ hhi hH, fun hG ↦ ?_⟩
        have hloc : ∃ e ∈ A ∪ D, x ∈ edgeNeighborhood G e r ∧ y ∈ edgeNeighborhood G e r := by
          rcases hconnAny with hconnAfter | hconnBefore
          · exact exists_edge_neighborhood_of_connected_after hconnAfter hu₀ hv₀ huv₀ he₀ hrS
              hx hy hG
          · exact exists_edge_neighborhood_of_connected_before hconnBefore hu₀ he₀ hrS hx hy
        rcases hloc with ⟨e, he, hxe, hye⟩
        exact hlo.2 (localSubgraph_adj.mpr ⟨e, he, hxe, hye, hG⟩)
      have hGa_eq : Ga.spanningCoe.induce S = G'.induce S := by
        ext ⟨x, hx⟩ ⟨y, hy⟩
        change Ga.spanningCoe.Adj x y ↔ G'.Adj x y
        rw [hGa_adj, applyBatch_adj, hH_eq_G x hx y hy]
      have hGb_eq : Gb.spanningCoe.induce S = G.induce S := by
        ext ⟨x, hx⟩ ⟨y, hy⟩
        change Gb.spanningCoe.Adj x y ↔ G.Adj x y
        rw [hGb_adj, hH_eq_G x hx y hy]
        constructor
        · rintro (⟨hG, _⟩ | ⟨hmemD, _⟩)
          · exact hG
          · exact hD hmemD
        · intro hG
          exact Or.inl ⟨hG, fun hmemA ↦ Set.disjoint_left.mp hA hG hmemA⟩
      rw [hGa_eq, hGb_eq]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · have hnoAfter : ∀ K : SimpleGraph V, K ≤ G' → ¬Nonempty (P ≃g K.induce S) := by
        rintro K hKG ⟨e⟩
        apply hgood
        refine ⟨Or.inl (induce_connected_mono hKG (e.connected_iff.mp hconn)), ?_⟩
        exact (Fintype.card_congr e.toEquiv).symm
      have hnoBefore : ∀ K : SimpleGraph V, K ≤ G → ¬Nonempty (P ≃g K.induce S) := by
        rintro K hKG ⟨e⟩
        apply hgood
        refine ⟨Or.inr (induce_connected_mono hKG (e.connected_iff.mp hconn)), ?_⟩
        exact (Fintype.card_congr e.toEquiv).symm
      exact ⟨iff_of_false (hnoAfter G' le_rfl) (hnoAfter Ga.spanningCoe hGa_le),
        iff_of_false (hnoBefore G le_rfl) (hnoBefore Gb.spanningCoe hGb_le)⟩
  · left
    push Not at htouch
    have hnotA : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → s(x, y) ∉ A :=
      fun x hx y hy hne hmem ↦ htouch x hx y hy hne (Or.inl hmem)
    have hnotD : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → s(x, y) ∉ D :=
      fun x hx y hy hne hmem ↦ htouch x hx y hy hne (Or.inr hmem)
    have hG_eq : G'.induce S = G.induce S := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      change G'.Adj x y ↔ G.Adj x y
      rw [applyBatch_adj]
      constructor
      · rintro (⟨hG, _⟩ | ⟨hmemA, hne⟩)
        · exact hG
        · exact absurd hmemA (hnotA x hx y hy hne)
      · intro hG
        exact Or.inl ⟨hG, hnotD x hx y hy hG.ne⟩
    have hLocal_eq : Ga.spanningCoe.induce S = Gb.spanningCoe.induce S := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      change Ga.spanningCoe.Adj x y ↔ Gb.spanningCoe.Adj x y
      rw [hGa_adj, hGb_adj]
      constructor
      · rintro (⟨hH, _⟩ | ⟨hmemA, hne⟩)
        · exact Or.inl ⟨hH, hnotA x hx y hy (hhi hH).ne⟩
        · exact absurd hmemA (hnotA x hx y hy hne)
      · rintro (⟨hH, _⟩ | ⟨hmemD, hne⟩)
        · exact Or.inl ⟨hH, hnotD x hx y hy (hhi hH).ne⟩
        · exact absurd hmemD (hnotD x hx y hy hne)
    rw [hG_eq, hLocal_eq]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- **General size-$k$ fully dynamic batch update theorem** (`Problem 1`, `main.tex:145-147`):
for any connected pattern `P` on `k ≥ 2` vertices, hop radius `r ≥ k - 1`, and valid batch
`(A, D)`, the updated count equals
`count G P + count (fdGraphA G A D r).coe P - count (fdGraphB G A D r).coe P`. -/
theorem fullyDynamic_copyCount_update_general {W : Type*} [Finite V] [Fintype W] [Nontrivial W]
    (G : SimpleGraph V) (A D : Set (Sym2 V))
    (hA : Disjoint G.edgeSet A) (hD : D ⊆ G.edgeSet)
    {r : ℕ} (hr : Fintype.card W - 1 ≤ r)
    (P : SimpleGraph W) (hconn : P.Connected) :
    (inducedCopyCount (applyBatch G A D) P : ℤ) =
      (inducedCopyCount G P : ℤ) + (inducedCopyCount (fdGraphA G A D r).coe P : ℤ) -
        (inducedCopyCount (fdGraphB G A D r).coe P : ℤ) := by
  have hnat := fullyDynamic_copyCount_update_of_between G A D hA hD hr (fdLocalH G A D r)
    le_rfl (localSubgraph_spanningCoe_le G (A ∪ D) r) P hconn
  have hz : ((inducedCopyCount (applyBatch G A D) P +
      inducedCopyCount (fdGraphB G A D r).coe P : ℕ) : ℤ) =
      ((inducedCopyCount G P + inducedCopyCount (fdGraphA G A D r).coe P : ℕ) : ℤ) :=
    congrArg Nat.cast hnat
  push_cast at hz
  omega

/-- **Lemma 2** (`main.tex:317-331`), natural-number identity:
$\mathcal{F}_4^{G'} + \mathcal{C}_b = \mathcal{F}_4^G + \mathcal{C}_a$. -/
theorem lemma2_fullyDynamic_graphlet4_update_nat [Finite V]
    (G : SimpleGraph V) (A D : Set (Sym2 V))
    (hA : Disjoint G.edgeSet A) (hD : D ⊆ G.edgeSet) (g : Graphlet4) :
    graphlet4Freq (applyBatch G A D) g + graphlet4Freq (fdGraphB G A D 3).coe g =
      graphlet4Freq G g + graphlet4Freq (fdGraphA G A D 3).coe g := by
  simp only [graphlet4Freq_eq_inducedCopyCount]
  exact fullyDynamic_copyCount_update_of_between G A D hA hD (by simp) (fdLocalH G A D 3)
    le_rfl (localSubgraph_spanningCoe_le G (A ∪ D) 3) g.toSimpleGraph g.connected

/-- **Lemma 2** (`main.tex:317-331`): Algorithm 2 (`FDGC`) correctly updates the global 4-node
graphlet frequency vector in a single fully dynamic batch:
$\mathcal{F}_4^{G'} = \mathcal{F}_4^G + \mathcal{C}_a - \mathcal{C}_b$. -/
theorem lemma2_fullyDynamic_graphlet4_update [Finite V]
    (G : SimpleGraph V) (A D : Set (Sym2 V))
    (hA : Disjoint G.edgeSet A) (hD : D ⊆ G.edgeSet) (g : Graphlet4) :
    graphlet4FreqInt (applyBatch G A D) g =
      graphlet4FreqInt G g + graphlet4FreqInt (fdGraphA G A D 3).coe g -
        graphlet4FreqInt (fdGraphB G A D 3).coe g := by
  have hnat := lemma2_fullyDynamic_graphlet4_update_nat G A D hA hD g
  simp only [graphlet4FreqInt_eq]
  omega

/-- Lemma 2 also holds for the induced-on-union variant
$H_{\mathrm{ind}} = G\left[\bigcup_{e \in \mathcal{A} \cup \mathcal{D}} N_3^G(e)\right]$. -/
theorem lemma2_fullyDynamic_graphlet4_update_induced [Finite V]
    (G : SimpleGraph V) (A D : Set (Sym2 V))
    (hA : Disjoint G.edgeSet A) (hD : D ⊆ G.edgeSet) (g : Graphlet4) :
    graphlet4FreqInt (applyBatch G A D) g =
      graphlet4FreqInt G g +
        graphlet4FreqInt
          (((localInducedSubgraph G (A ∪ D) 3).deleteEdges D) ⊔ edgeBatchSubgraph A).coe g -
        graphlet4FreqInt
          (((localInducedSubgraph G (A ∪ D) 3).deleteEdges A) ⊔ edgeBatchSubgraph D).coe g := by
  have hnat := fullyDynamic_copyCount_update_of_between G A D hA hD (by simp)
    (localInducedSubgraph G (A ∪ D) 3)
    (localSubgraph_le_localInducedSubgraph G (A ∪ D) 3)
    (localInducedSubgraph_spanningCoe_le G (A ∪ D) 3) g.toSimpleGraph g.connected
  simp only [graphlet4FreqInt_eq, graphlet4Freq_eq_inducedCopyCount]
  omega

end FullyDynamicLocal

/-! ### 4. Computable Algorithm 2 (`FDGC`, `main.tex:283-315`) -/

section ComputableFDGC

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite fully dynamic batch $\mathcal{B} = (\mathcal{A}, \mathcal{D})$ with finite edge sets
for computable Algorithm 2 (`FDGC`). -/
@[ext]
structure DynamicBatchFin (V : Type*) where
  /-- Finite set of edges $\mathcal{A}$ to add. -/
  add : Finset (Sym2 V)
  /-- Finite set of edges $\mathcal{D}$ to delete. -/
  del : Finset (Sym2 V)

/-- Coercion of `DynamicBatchFin` to `DynamicBatch`. -/
@[expose]
def DynamicBatchFin.toDynamicBatch (b : DynamicBatchFin V) : DynamicBatch V :=
  ⟨(b.add : Set (Sym2 V)), (b.del : Set (Sym2 V))⟩

/-- Decidable adjacency for `applyBatch G (A : Set (Sym2 V)) (D : Set (Sym2 V))`. -/
instance instDecidableRelApplyBatch (G : SimpleGraph V) [DecidableRel G.Adj]
    (A D : Finset (Sym2 V)) :
    DecidableRel (applyBatch G (A : Set (Sym2 V)) (D : Set (Sym2 V))).Adj := fun u v ↦
  decidable_of_iff ((G.Adj u v ∧ s(u, v) ∉ D) ∨ (s(u, v) ∈ A ∧ u ≠ v))
    (by simp [applyBatch_adj])

/-- Computable `G_a = (H \ D) ∪ A` on `localVertsFinset G (A ∪ D) 3` (`main.tex:296`). -/
@[expose]
def fdgcGraphA (G : SimpleGraph V) [DecidableRel G.Adj] (A D : Finset (Sym2 V)) :
    SimpleGraph (localVertsFinset G (A ∪ D) 3) where
  Adj x y :=
    ((localSubgraphComp G (A ∪ D) 3).Adj x y ∧ s(x.1, y.1) ∉ D) ∨
      (s(x.1, y.1) ∈ A ∧ x.1 ≠ y.1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hadj, hnD⟩ | ⟨hA, hne⟩
    · exact Or.inl ⟨hadj.symm, by rwa [Sym2.eq_swap]⟩
    · exact Or.inr ⟨by rwa [Sym2.eq_swap], hne.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨hadj, _⟩ | ⟨_, hne⟩
    · exact (localSubgraphComp G (A ∪ D) 3).loopless.irrefl x hadj
    · exact hne rfl⟩

/-- Decidable adjacency for `fdgcGraphA`. -/
instance instDecidableRelFdgcGraphA (G : SimpleGraph V) [DecidableRel G.Adj]
    (A D : Finset (Sym2 V)) :
    DecidableRel (fdgcGraphA G A D).Adj := by
  intro x y
  unfold fdgcGraphA
  infer_instance

/-- Computable `G_b = (H \ A) ∪ D` on `localVertsFinset G (A ∪ D) 3` (`main.tex:297`). -/
@[expose]
def fdgcGraphB (G : SimpleGraph V) [DecidableRel G.Adj] (A D : Finset (Sym2 V)) :
    SimpleGraph (localVertsFinset G (A ∪ D) 3) where
  Adj x y :=
    ((localSubgraphComp G (A ∪ D) 3).Adj x y ∧ s(x.1, y.1) ∉ A) ∨
      (s(x.1, y.1) ∈ D ∧ x.1 ≠ y.1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hadj, hnA⟩ | ⟨hD, hne⟩
    · exact Or.inl ⟨hadj.symm, by rwa [Sym2.eq_swap]⟩
    · exact Or.inr ⟨by rwa [Sym2.eq_swap], hne.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨hadj, _⟩ | ⟨_, hne⟩
    · exact (localSubgraphComp G (A ∪ D) 3).loopless.irrefl x hadj
    · exact hne rfl⟩

/-- Decidable adjacency for `fdgcGraphB`. -/
instance instDecidableRelFdgcGraphB (G : SimpleGraph V) [DecidableRel G.Adj]
    (A D : Finset (Sym2 V)) :
    DecidableRel (fdgcGraphB G A D).Adj := by
  intro x y
  unfold fdgcGraphB
  infer_instance

/-- Vertex-set agreement between computable `localVertsFinset G (A ∪ D) 3` and `fdGraphA`. -/
theorem coe_fdgcVerts_eq_fdGraphA_verts (G : SimpleGraph V) [DecidableRel G.Adj]
    (A D : Finset (Sym2 V)) :
    (localVertsFinset G (A ∪ D) 3 : Set V) =
      (fdGraphA G (A : Set (Sym2 V)) (D : Set (Sym2 V)) 3).verts := by
  rw [fdGraphA_verts, fdLocalH, ← Finset.coe_union, ← coe_localVertsFinset]

/-- Vertex-set agreement between computable `localVertsFinset G (A ∪ D) 3` and `fdGraphB`. -/
theorem coe_fdgcVerts_eq_fdGraphB_verts (G : SimpleGraph V) [DecidableRel G.Adj]
    (A D : Finset (Sym2 V)) :
    (localVertsFinset G (A ∪ D) 3 : Set V) =
      (fdGraphB G (A : Set (Sym2 V)) (D : Set (Sym2 V)) 3).verts := by
  rw [fdGraphB_verts, fdLocalH, ← Finset.coe_union, ← coe_localVertsFinset]

/-- Canonical isomorphism between computable `fdgcGraphA` and `(fdGraphA G A D 3).coe`. -/
def fdgcGraphAIso (G : SimpleGraph V) [DecidableRel G.Adj] (A D : Finset (Sym2 V)) :
    fdgcGraphA G A D ≃g (fdGraphA G (A : Set (Sym2 V)) (D : Set (Sym2 V)) 3).coe where
  toEquiv :=
    { toFun := fun ⟨v, hv⟩ ↦
        ⟨v, (coe_fdgcVerts_eq_fdGraphA_verts G A D) ▸ Finset.mem_coe.mpr hv⟩
      invFun := fun ⟨v, hv⟩ ↦
        ⟨v, Finset.mem_coe.mp ((coe_fdgcVerts_eq_fdGraphA_verts G A D).symm ▸ hv)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    intro x y
    change (fdGraphA G (A : Set (Sym2 V)) (D : Set (Sym2 V)) 3).Adj x.1 y.1 ↔
      (fdgcGraphA G A D).Adj x y
    simp only [fdGraphA, fdLocalH, SimpleGraph.Subgraph.sup_adj,
      SimpleGraph.Subgraph.deleteEdges_adj, localSubgraph_adj, edgeBatchSubgraph_adj,
      fdgcGraphA, localSubgraphComp_adj, ← Finset.coe_union, Finset.mem_coe, ← coe_edgeHopFinset]

/-- Canonical isomorphism between computable `fdgcGraphB` and `(fdGraphB G A D 3).coe`. -/
def fdgcGraphBIso (G : SimpleGraph V) [DecidableRel G.Adj] (A D : Finset (Sym2 V)) :
    fdgcGraphB G A D ≃g (fdGraphB G (A : Set (Sym2 V)) (D : Set (Sym2 V)) 3).coe where
  toEquiv :=
    { toFun := fun ⟨v, hv⟩ ↦
        ⟨v, (coe_fdgcVerts_eq_fdGraphB_verts G A D) ▸ Finset.mem_coe.mpr hv⟩
      invFun := fun ⟨v, hv⟩ ↦
        ⟨v, Finset.mem_coe.mp ((coe_fdgcVerts_eq_fdGraphB_verts G A D).symm ▸ hv)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    intro x y
    change (fdGraphB G (A : Set (Sym2 V)) (D : Set (Sym2 V)) 3).Adj x.1 y.1 ↔
      (fdgcGraphB G A D).Adj x y
    simp only [fdGraphB, fdLocalH, SimpleGraph.Subgraph.sup_adj,
      SimpleGraph.Subgraph.deleteEdges_adj, localSubgraph_adj, edgeBatchSubgraph_adj,
      fdgcGraphB, localSubgraphComp_adj, ← Finset.coe_union, Finset.mem_coe, ← coe_edgeHopFinset]

/-- Single batch iteration of **Algorithm 2 (`FDGC`,
`main.tex:295-310`)**: builds $H$, $\mathcal{G}_a = (H \setminus \mathcal{D}) \cup \mathcal{A}$,
$\mathcal{G}_b = (H \setminus \mathcal{A}) \cup \mathcal{D}$, computes
$\mathcal{C}_a = \mathrm{PGD}(\mathcal{G}_a)$ and $\mathcal{C}_b = \mathrm{PGD}(\mathcal{G}_b)$,
and returns $\mathcal{F}_4 + (\mathcal{C}_a - \mathcal{C}_b)$. -/
@[expose]
def fdgcStep (G : SimpleGraph V) [DecidableRel G.Adj] (F4 : Graphlet4 → ℤ)
    (b : DynamicBatchFin V) : Graphlet4 → ℤ :=
  let ca := pgdInt (fdgcGraphA G b.add b.del)
  let cb := pgdInt (fdgcGraphB G b.add b.del)
  fun g ↦ F4 g + (ca g - cb g)

/-- Correctness of a single batch iteration `fdgcStep` of Algorithm 2 (`FDGC`). -/
theorem fdgcStep_correct (G : SimpleGraph V) [DecidableRel G.Adj] (F4 : Graphlet4 → ℤ)
    (hF4 : ∀ g, F4 g = graphlet4FreqInt G g) (b : DynamicBatchFin V)
    (hvalid : b.toDynamicBatch.ValidFor G) (g : Graphlet4) :
    fdgcStep G F4 b g =
      graphlet4FreqInt (applyBatch G (b.add : Set (Sym2 V)) (b.del : Set (Sym2 V))) g := by
  simp only [fdgcStep, pgdInt_eq_graphlet4FreqInt, hF4 g]
  have hA : graphlet4FreqInt (fdgcGraphA G b.add b.del) g =
      graphlet4FreqInt (fdGraphA G (b.add : Set (Sym2 V)) (b.del : Set (Sym2 V)) 3).coe g := by
    simp only [graphlet4FreqInt_eq]
    exact congrArg Nat.cast (graphlet4Freq_congr (fdgcGraphAIso G b.add b.del) g)
  have hB : graphlet4FreqInt (fdgcGraphB G b.add b.del) g =
      graphlet4FreqInt (fdGraphB G (b.add : Set (Sym2 V)) (b.del : Set (Sym2 V)) 3).coe g := by
    simp only [graphlet4FreqInt_eq]
    exact congrArg Nat.cast (graphlet4Freq_congr (fdgcGraphBIso G b.add b.del) g)
  rw [hA, hB, lemma2_fullyDynamic_graphlet4_update G (b.add : Set (Sym2 V))
    (b.del : Set (Sym2 V)) hvalid.1 hvalid.2 g]
  omega

/-- Result of applying a stream of fully dynamic batches to an initial graph `G`. -/
@[expose]
def applyBatchStream (G : SimpleGraph V) : List (DynamicBatchFin V) → SimpleGraph V
  | [] => G
  | b :: rest =>
    applyBatchStream (applyBatch G (b.add : Set (Sym2 V)) (b.del : Set (Sym2 V))) rest

/-- Validity predicate for a fully dynamic stream: every batch is valid for the current graph at
the time it arrives (`main.tex:126`). -/
def FullyDynamicStreamValid (G : SimpleGraph V) : List (DynamicBatchFin V) → Prop
  | [] => True
  | b :: rest =>
    b.toDynamicBatch.ValidFor G ∧
      FullyDynamicStreamValid (applyBatch G (b.add : Set (Sym2 V)) (b.del : Set (Sym2 V))) rest

/-- Full **Algorithm 2 (`FDGC`, `main.tex:283-315`)** iterating over a
stream of fully dynamic batches starting from graph `G` with current count vector `F4`. -/
@[expose]
def fdgcStream (G : SimpleGraph V) [DecidableRel G.Adj] (F4 : Graphlet4 → ℤ) :
    List (DynamicBatchFin V) → (Graphlet4 → ℤ)
  | [] => F4
  | b :: rest =>
    fdgcStream (applyBatch G (b.add : Set (Sym2 V)) (b.del : Set (Sym2 V)))
      (fdgcStep G F4 b) rest

/-- **Lemma 2 (Stream Form)** (`main.tex:317-331`): Algorithm 2 (`FDGC`) correctly maintains the
global 4-node graphlet frequency vector across any valid stream of fully dynamic batches. -/
theorem fdgcStream_correct (G : SimpleGraph V) [DecidableRel G.Adj] (F4 : Graphlet4 → ℤ)
    (hF4 : ∀ g, F4 g = graphlet4FreqInt G g) (batches : List (DynamicBatchFin V))
    (hvalid : FullyDynamicStreamValid G batches) (g : Graphlet4) :
    fdgcStream G F4 batches g = graphlet4FreqInt (applyBatchStream G batches) g := by
  induction batches generalizing G F4 with
  | nil => exact hF4 g
  | cons b rest ih =>
    rcases hvalid with ⟨hb, hrest⟩
    exact ih (applyBatch G (b.add : Set (Sym2 V)) (b.del : Set (Sym2 V))) (fdgcStep G F4 b)
      (fun g' ↦ fdgcStep_correct G F4 hF4 b hb g') hrest

/-- **Algorithm 2 (`FDGC`) correctness from empty initialization** (`main.tex:286`): initializing
`G = ⊥` and `F4 = [0, 0, 0, 0, 0, 0]` maintains exact global 4-node graphlet counts over any valid
fully dynamic stream. -/
theorem fdgcStream_from_empty_correct (batches : List (DynamicBatchFin V))
    (hvalid : FullyDynamicStreamValid (⊥ : SimpleGraph V) batches) (g : Graphlet4) :
    fdgcStream (⊥ : SimpleGraph V) (fun _ ↦ 0) batches g =
      graphlet4FreqInt (applyBatchStream (⊥ : SimpleGraph V) batches) g :=
  fdgcStream_correct (⊥ : SimpleGraph V) (fun _ ↦ 0) (fun g' ↦ by simp) batches hvalid g

end ComputableFDGC

end Papers.arxiv_2308_14493
