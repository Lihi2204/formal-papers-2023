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

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Papers.arxiv_2308_14493.PGD

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card

/-!
# Local $k$-Hop Neighborhoods, Algorithm 1 (`IGC`), and Lemma 1

This module formalizes $k$-hop neighborhoods (`main.tex:138`), local edge-neighborhood subgraphs,
the incremental batch graphlet counting algorithm **IGC** (Algorithm 1,
`main.tex:214-251`), and **Lemma 1** (`\label{lemma-1}`, `main.tex:253-265`) of Hriday G,
Pranav Saikiran Sista, and Apurba Das, *"Efficient Batch Dynamic Graphlet Counting"*
(`arXiv:2308.14493`).

## Main definitions

- `Papers.arxiv_2308_14493.kHopNeighborhood`: the $r$-hop closed neighborhood $N_r(u)$ of a
  vertex `u` in `G` via `SimpleGraph.edist` (guarding against `SimpleGraph.dist`'s `0` default on
  unreachable pairs).
- `Papers.arxiv_2308_14493.edgeNeighborhood`: the edge $r$-hop neighborhood
  $W_e = N_r(u) \cup N_r(v)$ for $e = \{u, v\}$.
- `Papers.arxiv_2308_14493.localSubgraph`: the union of per-edge induced subgraphs
  $\bigcup_{e \in B} G[N_r(e)]$, and `localInducedSubgraph`: the induced subgraph on
  $\bigcup_{e \in B} N_r(e)$.
- `Papers.arxiv_2308_14493.applyAdd`: incremental graph update $G' = G + \mathcal{B}$.
- `Papers.arxiv_2308_14493.incGraphA` and `incGraphB`: the local subgraphs $\mathcal{G}_a$ and
  $\mathcal{G}_b = \mathcal{G}_a \setminus \mathcal{B}$ (`main.tex:217`).
- `Papers.arxiv_2308_14493.kHopFinset`, `igcGraphA`, `igcGraphB`, `igcStep`, and `igcStream`:
  computable BFS local-subgraph construction and Algorithm 1 (`IGC`) calling `pgd`.

## Main results

- `Papers.arxiv_2308_14493.inducedCopyCount_diff_eq_of_pointwise`: shared pointwise indicator
  cancellation theorem for local-update identities.
- `Papers.arxiv_2308_14493.incremental_copyCount_update_of_between`: general size-$k$ sandwich
  theorem covering both the literal union $\mathcal{G}_a = \bigcup_{e \in \mathcal{B}} g_e$ and
  the induced-on-union variant for any connected pattern of size $k \ge 2$ and radius $r \ge k - 1$.
- `Papers.arxiv_2308_14493.lemma1_incremental_graphlet4_update` (and `_nat`): **Lemma 1**
  ($\mathcal{F}_4^{G'} = \mathcal{F}_4^G + \mathcal{C}_a - \mathcal{C}_b$).
- `Papers.arxiv_2308_14493.igcStep_correct`, `igcStream_correct`, and
  `igcStream_from_empty_correct`: full single-batch and multi-batch stream correctness of
  Algorithm 1 (`IGC`).
-/

public section

namespace Papers.arxiv_2308_14493

open SimpleGraph

/-! ### 1. $r$-Hop Neighborhoods and Local Subgraphs (`main.tex:138, 217`) -/

section LocalSubgraphs

variable {V : Type*}

/-- The closed $r$-hop neighborhood $N_r(u) = \{v \in V \mid \mathrm{edist}_G(u, v) \le r\}$
(`main.tex:138`). Using `SimpleGraph.edist` avoids the totalized `dist = 0` trap for unreachable
vertices. -/
def kHopNeighborhood (G : SimpleGraph V) (u : V) (r : ℕ) : Set V :=
  {v : V | G.edist u v ≤ r}

/-- Membership characterization of `kHopNeighborhood`. -/
theorem mem_kHopNeighborhood {G : SimpleGraph V} {u v : V} {r : ℕ} :
    v ∈ kHopNeighborhood G u r ↔ G.edist u v ≤ r := by
  rfl

/-- Walk-length characterization of `kHopNeighborhood`: `v ∈ N_r(u)` iff there is a walk of length
at most `r` from `u` to `v`. -/
theorem mem_kHopNeighborhood_iff_exists_walk {G : SimpleGraph V} {u v : V} {r : ℕ} :
    v ∈ kHopNeighborhood G u r ↔ ∃ p : G.Walk u v, p.length ≤ r := by
  rw [mem_kHopNeighborhood]
  constructor
  · intro hed
    have hne : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) hed
    have hr : G.Reachable u v := SimpleGraph.edist_ne_top_iff_reachable.mp hne
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    refine ⟨p, ?_⟩
    rw [hp]
    rw [← hr.coe_dist_eq_edist] at hed
    exact Nat.cast_le.mp hed
  · rintro ⟨p, hp⟩
    exact (SimpleGraph.edist_le p).trans (Nat.cast_le.mpr hp)

/-- Every vertex lies in its own $r$-hop neighborhood. -/
theorem mem_kHopNeighborhood_self (G : SimpleGraph V) (u : V) (r : ℕ) :
    u ∈ kHopNeighborhood G u r := by
  rw [mem_kHopNeighborhood, SimpleGraph.edist_self]
  exact zero_le

/-- Monotonicity of `kHopNeighborhood` in the hop radius `r`. -/
@[gcongr]
theorem kHopNeighborhood_mono (G : SimpleGraph V) (u : V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    kHopNeighborhood G u r₁ ⊆ kHopNeighborhood G u r₂ := by
  intro v hv
  rw [mem_kHopNeighborhood] at hv ⊢
  exact hv.trans (Nat.cast_le.mpr hr)

/-- Monotonicity of `kHopNeighborhood` in the graph `G`. -/
theorem kHopNeighborhood_mono_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) (u : V) (r : ℕ) :
    kHopNeighborhood G₁ u r ⊆ kHopNeighborhood G₂ u r := by
  intro v hv
  rw [mem_kHopNeighborhood] at hv ⊢
  exact (SimpleGraph.edist_anti hG).trans hv

/-- The $r$-hop neighborhood of an unordered edge $e = \{u, v\}$:
$W_e = N_r(u) \cup N_r(v)$ (`main.tex:217, 295`). -/
def edgeNeighborhood (G : SimpleGraph V) (e : Sym2 V) (r : ℕ) : Set V :=
  {v : V | ∃ u ∈ e, v ∈ kHopNeighborhood G u r}

/-- Membership characterization of `edgeNeighborhood`. -/
theorem mem_edgeNeighborhood {G : SimpleGraph V} {e : Sym2 V} {r : ℕ} {v : V} :
    v ∈ edgeNeighborhood G e r ↔ ∃ u ∈ e, v ∈ kHopNeighborhood G u r := by
  rfl

/-- Explicit union form $N_r(u) \cup N_r(v)$ of `edgeNeighborhood` on a pair `s(u, v)`. -/
theorem edgeNeighborhood_mk (G : SimpleGraph V) (u v : V) (r : ℕ) :
    edgeNeighborhood G s(u, v) r = kHopNeighborhood G u r ∪ kHopNeighborhood G v r := by
  ext x
  simp [mem_edgeNeighborhood, Sym2.mem_iff]

/-- Every endpoint of `e` belongs to `edgeNeighborhood G e r`. -/
theorem mem_edgeNeighborhood_of_mem {G : SimpleGraph V} {e : Sym2 V} {u : V} (hu : u ∈ e)
    (r : ℕ) : u ∈ edgeNeighborhood G e r :=
  ⟨u, hu, mem_kHopNeighborhood_self G u r⟩

/-- Embed any `SimpleGraph V` as a spanning subgraph of `⊤ : SimpleGraph V`. -/
def toTopSubgraph (G : SimpleGraph V) : (⊤ : SimpleGraph V).Subgraph where
  verts := Set.univ
  Adj := G.Adj
  adj_sub h := h.ne
  edge_vert _ := Set.mem_univ _
  symm := G.symm

/-- Adjacency of `toTopSubgraph G` coincides with `G.Adj`. -/
@[simp]
theorem toTopSubgraph_adj (G : SimpleGraph V) (u v : V) :
    (toTopSubgraph G).Adj u v ↔ G.Adj u v := by
  rfl

/-- Vertex set of `toTopSubgraph G` is `Set.univ`. -/
@[simp]
theorem toTopSubgraph_verts (G : SimpleGraph V) :
    (toTopSubgraph G).verts = Set.univ := by
  rfl

/-- The local subgraph $\bigcup_{e \in B} G[N_r(e)]$ constructed by taking the union of per-edge
induced $r$-hop neighborhoods (`main.tex:217, 281, 295`). -/
def localSubgraph (G : SimpleGraph V) (B : Set (Sym2 V)) (r : ℕ) : (⊤ : SimpleGraph V).Subgraph :=
  ⨆ e ∈ B, (toTopSubgraph G).induce (edgeNeighborhood G e r)

/-- Vertex set of `localSubgraph G B r`. -/
theorem localSubgraph_verts (G : SimpleGraph V) (B : Set (Sym2 V)) (r : ℕ) :
    (localSubgraph G B r).verts = ⋃ e ∈ B, edgeNeighborhood G e r := by
  simp [localSubgraph]

/-- Adjacency characterization of `localSubgraph G B r`. -/
theorem localSubgraph_adj {G : SimpleGraph V} {B : Set (Sym2 V)} {r : ℕ} {u v : V} :
    (localSubgraph G B r).Adj u v ↔
      ∃ e ∈ B, u ∈ edgeNeighborhood G e r ∧ v ∈ edgeNeighborhood G e r ∧ G.Adj u v := by
  simp only [localSubgraph, SimpleGraph.Subgraph.iSup_adj, SimpleGraph.Subgraph.induce_adj,
    toTopSubgraph_adj]
  constructor
  · rintro ⟨e, he, hu, hv, hadj⟩
    exact ⟨e, he, hu, hv, hadj⟩
  · rintro ⟨e, he, hu, hv, hadj⟩
    exact ⟨e, he, hu, hv, hadj⟩

/-- Every edge of `localSubgraph G B r` is an edge of `G`. -/
theorem localSubgraph_spanningCoe_le (G : SimpleGraph V) (B : Set (Sym2 V)) (r : ℕ) :
    (localSubgraph G B r).spanningCoe ≤ G := by
  intro u v huv
  rw [SimpleGraph.Subgraph.spanningCoe_adj, localSubgraph_adj] at huv
  rcases huv with ⟨_, _, _, _, h⟩
  exact h

/-- The induced-on-union local subgraph $G\left[\bigcup_{e \in B} N_r(e)\right]$. -/
def localInducedSubgraph (G : SimpleGraph V) (B : Set (Sym2 V)) (r : ℕ) :
    (⊤ : SimpleGraph V).Subgraph :=
  (toTopSubgraph G).induce (⋃ e ∈ B, edgeNeighborhood G e r)

/-- The per-edge union `localSubgraph` is contained in `localInducedSubgraph`. -/
theorem localSubgraph_le_localInducedSubgraph (G : SimpleGraph V) (B : Set (Sym2 V)) (r : ℕ) :
    localSubgraph G B r ≤ localInducedSubgraph G B r := by
  refine iSup₂_le fun e he ↦ ?_
  refine SimpleGraph.Subgraph.induce_mono_right ?_
  exact Set.subset_biUnion_of_mem (u := fun x ↦ edgeNeighborhood G x r) he

/-- Every edge of `localInducedSubgraph G B r` is an edge of `G`. -/
theorem localInducedSubgraph_spanningCoe_le (G : SimpleGraph V) (B : Set (Sym2 V)) (r : ℕ) :
    (localInducedSubgraph G B r).spanningCoe ≤ G := by
  intro u v huv
  exact huv.2.2

/-! ### 2. Shared Pointwise Indicator Cancellation Lemma -/

/-- **Pointwise cancellation lemma**: if for every vertex subset `S : Set V`, either the
global pair `(G₁, G₂)` and local pair `(H₁, H₂)` agree internally (`G₁[S] ≅ P ↔ G₂[S] ≅ P` and
`H₁[S] ≅ P ↔ H₂[S] ≅ P`) or the global and local graphs match directly (`G₁[S] ≅ P ↔ H₁[S] ≅ P`
and `G₂[S] ≅ P ↔ H₂[S] ≅ P`), then `count G₁ P + count H₂ P = count G₂ P + count H₁ P`. -/
theorem inducedCopyCount_diff_eq_of_pointwise {W : Type*} [Finite V]
    (G₁ G₂ H₁ H₂ : SimpleGraph V) (P : SimpleGraph W)
    (hpt : ∀ S : Set V,
      ((Nonempty (P ≃g G₁.induce S) ↔ Nonempty (P ≃g G₂.induce S)) ∧
        (Nonempty (P ≃g H₁.induce S) ↔ Nonempty (P ≃g H₂.induce S))) ∨
      ((Nonempty (P ≃g G₁.induce S) ↔ Nonempty (P ≃g H₁.induce S)) ∧
        (Nonempty (P ≃g G₂.induce S) ↔ Nonempty (P ≃g H₂.induce S)))) :
    inducedCopyCount G₁ P + inducedCopyCount H₂ P =
      inducedCopyCount G₂ P + inducedCopyCount H₁ P := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [inducedCopyCount_eq_card_finset G₁ P, inducedCopyCount_eq_card_finset H₂ P,
    inducedCopyCount_eq_card_finset G₂ P, inducedCopyCount_eq_card_finset H₁ P]
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rcases hpt (S : Set V) with ⟨h12, h34⟩ | ⟨h13, h24⟩
  · by_cases p1 : Nonempty (P ≃g G₁.induce (S : Set V)) <;>
      by_cases p3 : Nonempty (P ≃g H₁.induce (S : Set V)) <;>
      simp [p1, p3, ← h12, ← h34]
  · by_cases p1 : Nonempty (P ≃g G₁.induce (S : Set V)) <;>
      by_cases p2 : Nonempty (P ≃g G₂.induce (S : Set V)) <;>
      simp [p1, p2, ← h13, ← h24]

/-- Monotonicity of induced-subgraph connectivity under adding edges to the host graph. -/
theorem induce_connected_mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) {S : Set V}
    (hconn : (G₁.induce S).Connected) : (G₂.induce S).Connected := by
  have _ : Nonempty S := hconn.nonempty
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨w⟩ := hconn u v
  let f : G₁.induce S →g G₂.induce S := { toFun := id, map_rel' := fun hadj ↦ h hadj }
  exact ⟨w.map f⟩

end LocalSubgraphs

/-! ### 3. Incremental Stream Maintenance and Lemma 1 (`main.tex:214-265`) -/

section IncrementalMath

variable {V : Type*}

/-- Incremental graph update $G' = G + \mathcal{B} = (V, E \cup \mathcal{B})$
(`main.tex:217, 232`). -/
def applyAdd (G : SimpleGraph V) (B : Set (Sym2 V)) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet B

/-- Adjacency characterization of `applyAdd`. -/
theorem applyAdd_adj {G : SimpleGraph V} {B : Set (Sym2 V)} {u v : V} :
    (applyAdd G B).Adj u v ↔ G.Adj u v ∨ (s(u, v) ∈ B ∧ u ≠ v) := by
  simp [applyAdd, SimpleGraph.fromEdgeSet_adj]

/-- The original graph `G` is a subgraph of `applyAdd G B`. -/
theorem le_applyAdd (G : SimpleGraph V) (B : Set (Sym2 V)) :
    G ≤ applyAdd G B :=
  le_sup_left

/-- Deleting a disjoint batch of new edges `B` from `applyAdd G B` recovers `G`. -/
theorem applyAdd_deleteEdges {G : SimpleGraph V} {B : Set (Sym2 V)}
    (hB : Disjoint G.edgeSet B) :
    (applyAdd G B).deleteEdges B = G := by
  ext u v
  rw [SimpleGraph.deleteEdges_adj, applyAdd_adj]
  constructor
  · rintro ⟨hG | ⟨hmem, _⟩, hnot⟩
    · exact hG
    · exact absurd hmem hnot
  · intro hG
    refine ⟨Or.inl hG, fun hmem ↦ Set.disjoint_left.mp hB hG hmem⟩

/-- The local subgraph $\mathcal{G}_a = \bigcup_{e \in \mathcal{B}} G'[N_r^{G'}(e)]$
(`main.tex:217, 233`), with default radius `r = 3` for size-4 graphlets. -/
def incGraphA (G : SimpleGraph V) (B : Set (Sym2 V)) (r : ℕ := 3) :
    (⊤ : SimpleGraph V).Subgraph :=
  localSubgraph (applyAdd G B) B r

/-- The local subgraph $\mathcal{G}_b = \mathcal{G}_a \setminus \mathcal{B}$
(`main.tex:217, 234`), with default radius `r = 3` for size-4 graphlets. -/
def incGraphB (G : SimpleGraph V) (B : Set (Sym2 V)) (r : ℕ := 3) :
    (⊤ : SimpleGraph V).Subgraph :=
  (incGraphA G B r).deleteEdges B

private lemma kHopNeighborhood_of_induce_connected {G : SimpleGraph V} {S : Set V}
    [Fintype S] (hconn : (G.induce S).Connected) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    {r : ℕ} (hr : Fintype.card S - 1 ≤ r) :
    v ∈ kHopNeighborhood G u r := by
  classical
  obtain ⟨w⟩ := hconn ⟨u, hu⟩ ⟨v, hv⟩
  let p := w.toPath
  have hlt : p.1.length < Fintype.card S := p.2.length_lt
  have hle : p.1.length ≤ r := by omega
  rw [mem_kHopNeighborhood_iff_exists_walk]
  let f : G.induce S →g G := { toFun := Subtype.val, map_rel' := id }
  exact ⟨p.1.map f, by rw [SimpleGraph.Walk.length_map]; exact hle⟩

/-- **General size-$k$ incremental sandwich theorem**: for any connected pattern `P` on `k ≥ 2`
vertices, any hop radius `r ≥ k - 1`, any batch of new edges `B` disjoint from `G.edgeSet`, and
any local subgraph `Ga` satisfying `incGraphA G B r ≤ Ga` and `Ga.spanningCoe ≤ applyAdd G B`,
setting `Gb = Ga.deleteEdges B` gives
`count (G + B) P + count Gb.coe P = count G P + count Ga.coe P`. -/
theorem incremental_copyCount_update_of_between {W : Type*} [Finite V] [Fintype W] [Nontrivial W]
    (G : SimpleGraph V) (B : Set (Sym2 V)) (hB : Disjoint G.edgeSet B)
    {r : ℕ} (hr : Fintype.card W - 1 ≤ r)
    (Ga : (⊤ : SimpleGraph V).Subgraph)
    (hlo : incGraphA G B r ≤ Ga) (hhi : Ga.spanningCoe ≤ applyAdd G B)
    (P : SimpleGraph W) (hconn : P.Connected) :
    inducedCopyCount (applyAdd G B) P + inducedCopyCount (Ga.deleteEdges B).coe P =
      inducedCopyCount G P + inducedCopyCount Ga.coe P := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let G' := applyAdd G B
  let Gb := Ga.deleteEdges B
  rw [inducedCopyCount_subgraph_coe_eq_spanningCoe Ga hconn,
    inducedCopyCount_subgraph_coe_eq_spanningCoe Gb hconn]
  refine inducedCopyCount_diff_eq_of_pointwise G' G Ga.spanningCoe Gb.spanningCoe P fun S ↦ ?_
  by_cases htouch : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ s(u, v) ∈ B
  · right
    rcases htouch with ⟨u₀, hu₀, v₀, hv₀, huv₀, he₀⟩
    by_cases hgood : (G'.induce S).Connected ∧ Fintype.card S = Fintype.card W
    · obtain ⟨hconnS, hcardS⟩ := hgood
      have hSsub : S ⊆ edgeNeighborhood G' s(u₀, v₀) r := by
        intro x hx
        refine ⟨u₀, Sym2.mem_mk_left u₀ v₀, ?_⟩
        exact kHopNeighborhood_of_induce_connected hconnS hu₀ hx (hcardS ▸ hr)
      have hGa_adj : ∀ x ∈ S, ∀ y ∈ S, Ga.spanningCoe.Adj x y ↔ G'.Adj x y := by
        intro x hx y hy
        exact ⟨fun hxy ↦ hhi hxy, fun hxy ↦
          hlo.2 (localSubgraph_adj.mpr ⟨s(u₀, v₀), he₀, hSsub hx, hSsub hy, hxy⟩)⟩
      have hGa_eq : Ga.spanningCoe.induce S = G'.induce S := by
        ext ⟨x, hx⟩ ⟨y, hy⟩
        exact hGa_adj x hx y hy
      have hGb_eq : Gb.spanningCoe.induce S = G.induce S := by
        have hdel : Gb.spanningCoe = Ga.spanningCoe.deleteEdges B :=
          (SimpleGraph.Subgraph.deleteEdges_spanningCoe_eq (G' := Ga) (s := B)).symm
        ext ⟨x, hx⟩ ⟨y, hy⟩
        change Gb.spanningCoe.Adj x y ↔ G.Adj x y
        rw [hdel, SimpleGraph.deleteEdges_adj, hGa_adj x hx y hy, ← SimpleGraph.deleteEdges_adj,
          applyAdd_deleteEdges hB]
      rw [hGa_eq, hGb_eq]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · have hno : ∀ K : SimpleGraph V, K ≤ G' → ¬Nonempty (P ≃g K.induce S) := by
        rintro K hKG ⟨e⟩
        apply hgood
        refine ⟨induce_connected_mono hKG (e.connected_iff.mp hconn), ?_⟩
        exact (Fintype.card_congr e.toEquiv).symm
      have hGb_le : Gb.spanningCoe ≤ G' :=
        (SimpleGraph.Subgraph.spanningCoe_deleteEdges_le Ga B).trans hhi
      exact ⟨iff_of_false (hno G' le_rfl) (hno Ga.spanningCoe hhi),
        iff_of_false (hno G (le_applyAdd G B)) (hno Gb.spanningCoe hGb_le)⟩
  · left
    push Not at htouch
    have hG_eq : G'.induce S = G.induce S := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      change G'.Adj x y ↔ G.Adj x y
      rw [applyAdd_adj]
      refine ⟨?_, Or.inl⟩
      rintro (hG | ⟨hmem, hne⟩)
      · exact hG
      · exact absurd hmem (htouch x hx y hy hne)
    have hLocal_eq : Ga.spanningCoe.induce S = Gb.spanningCoe.induce S := by
      have hdel : Gb.spanningCoe = Ga.spanningCoe.deleteEdges B :=
        (SimpleGraph.Subgraph.deleteEdges_spanningCoe_eq (G' := Ga) (s := B)).symm
      ext ⟨x, hx⟩ ⟨y, hy⟩
      change Ga.spanningCoe.Adj x y ↔ Gb.spanningCoe.Adj x y
      rw [hdel, SimpleGraph.deleteEdges_adj]
      exact ⟨fun h ↦ ⟨h, htouch x hx y hy h.ne⟩, fun h ↦ h.1⟩
    rw [hG_eq, hLocal_eq]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- **General size-$k$ incremental batch update theorem** (`Problem 1` / generalized `Lemma 1`):
for any connected pattern `P` on `k ≥ 2` vertices and hop radius `r ≥ k - 1`,
`count (G + B) P = count G P + count (incGraphA G B r).coe P - count (incGraphB G B r).coe P`. -/
theorem incremental_copyCount_update_general {W : Type*} [Finite V] [Fintype W] [Nontrivial W]
    (G : SimpleGraph V) (B : Set (Sym2 V)) (hB : Disjoint G.edgeSet B)
    {r : ℕ} (hr : Fintype.card W - 1 ≤ r)
    (P : SimpleGraph W) (hconn : P.Connected) :
    (inducedCopyCount (applyAdd G B) P : ℤ) =
      (inducedCopyCount G P : ℤ) + (inducedCopyCount (incGraphA G B r).coe P : ℤ) -
        (inducedCopyCount (incGraphB G B r).coe P : ℤ) := by
  have hnat := incremental_copyCount_update_of_between G B hB hr (incGraphA G B r)
    le_rfl (localSubgraph_spanningCoe_le (applyAdd G B) B r) P hconn
  have hz : ((inducedCopyCount (applyAdd G B) P +
      inducedCopyCount (incGraphB G B r).coe P : ℕ) : ℤ) =
      ((inducedCopyCount G P + inducedCopyCount (incGraphA G B r).coe P : ℕ) : ℤ) :=
    congrArg Nat.cast hnat
  push_cast at hz
  omega

/-- **Lemma 1** (`\label{lemma-1}`, `main.tex:253-265`), natural-number identity:
$\mathcal{F}_4^{G'} + \mathcal{C}_b = \mathcal{F}_4^G + \mathcal{C}_a$. -/
theorem lemma1_incremental_graphlet4_update_nat [Finite V]
    (G : SimpleGraph V) (B : Set (Sym2 V)) (hB : Disjoint G.edgeSet B) (g : Graphlet4) :
    graphlet4Freq (applyAdd G B) g + graphlet4Freq (incGraphB G B 3).coe g =
      graphlet4Freq G g + graphlet4Freq (incGraphA G B 3).coe g := by
  simp only [graphlet4Freq_eq_inducedCopyCount]
  exact incremental_copyCount_update_of_between G B hB (by simp) (incGraphA G B 3)
    le_rfl (localSubgraph_spanningCoe_le (applyAdd G B) B 3) g.toSimpleGraph g.connected

/-- **Lemma 1** (`\label{lemma-1}`, `main.tex:253-265`): suppose a batch of new edges $\mathcal{B}$
is added to $\mathcal{G} = (\mathcal{V}, \mathcal{E})$ producing $\mathcal{G}' = \mathcal{G} +
\mathcal{B}$. Then $\mathcal{F}_4^{\mathcal{G}'} = \mathcal{F}_4^{\mathcal{G}} + \mathcal{C}_a -
\mathcal{C}_b$. -/
theorem lemma1_incremental_graphlet4_update [Finite V]
    (G : SimpleGraph V) (B : Set (Sym2 V)) (hB : Disjoint G.edgeSet B) (g : Graphlet4) :
    graphlet4FreqInt (applyAdd G B) g =
      graphlet4FreqInt G g + graphlet4FreqInt (incGraphA G B 3).coe g -
        graphlet4FreqInt (incGraphB G B 3).coe g := by
  have hnat := lemma1_incremental_graphlet4_update_nat G B hB g
  simp only [graphlet4FreqInt_eq]
  omega

/-- Lemma 1 also holds for the induced-on-union local subgraph
$G'[\bigcup_{e \in \mathcal{B}} N_3^{G'}(e)]$. -/
theorem lemma1_incremental_graphlet4_update_induced [Finite V]
    (G : SimpleGraph V) (B : Set (Sym2 V)) (hB : Disjoint G.edgeSet B) (g : Graphlet4) :
    graphlet4FreqInt (applyAdd G B) g =
      graphlet4FreqInt G g +
        graphlet4FreqInt (localInducedSubgraph (applyAdd G B) B 3).coe g -
        graphlet4FreqInt ((localInducedSubgraph (applyAdd G B) B 3).deleteEdges B).coe g := by
  have hnat := incremental_copyCount_update_of_between G B hB (by simp)
    (localInducedSubgraph (applyAdd G B) B 3)
    (localSubgraph_le_localInducedSubgraph (applyAdd G B) B 3)
    (localInducedSubgraph_spanningCoe_le (applyAdd G B) B 3) g.toSimpleGraph g.connected
  simp only [graphlet4FreqInt_eq, graphlet4Freq_eq_inducedCopyCount]
  omega

end IncrementalMath

/-! ### 4. Computable BFS and Algorithm 1 (`IGC`, `main.tex:221-251`) -/

section ComputableIGC

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Computable BFS construction of the closed $r$-hop neighborhood $N_r(u)$ as a `Finset V`. -/
@[expose]
def kHopFinset (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℕ → Finset V
  | 0 => {u}
  | r + 1 =>
    let prev := kHopFinset G u r
    prev ∪ prev.biUnion fun w ↦ G.neighborFinset w

/-- Exact agreement between computable BFS `kHopFinset` and mathematical `kHopNeighborhood`. -/
theorem coe_kHopFinset (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (r : ℕ) :
    (kHopFinset G u r : Set V) = kHopNeighborhood G u r := by
  induction r with
  | zero =>
    ext v
    simp only [kHopFinset, Finset.coe_singleton, Set.mem_singleton_iff,
      mem_kHopNeighborhood_iff_exists_walk, Nat.le_zero]
    constructor
    · rintro rfl; exact ⟨.nil, rfl⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
  | succ r ih =>
    ext v
    simp only [kHopFinset, Finset.coe_union, Finset.coe_biUnion, Set.mem_union,
      Set.mem_iUnion, Finset.mem_coe, SimpleGraph.mem_neighborFinset, ih,
      mem_kHopNeighborhood_iff_exists_walk]
    constructor
    · rintro (⟨p, hp⟩ | ⟨w, ⟨p, hp⟩, hwv⟩)
      · exact ⟨p, Nat.le_succ_of_le hp⟩
      · exact ⟨p.concat hwv, by rw [SimpleGraph.Walk.length_concat]; omega⟩
    · rintro ⟨p, hp⟩
      cases hrp : p.length with
      | zero =>
        left
        exact ⟨p, by omega⟩
      | succ m =>
        cases hrev : p.reverse with
        | nil =>
          have hlen : p.reverse.length = 0 := by rw [hrev]; rfl
          rw [SimpleGraph.Walk.length_reverse] at hlen
          omega
        | @cons _ w _ hvw q =>
          right
          refine ⟨w, ⟨q.reverse, ?_⟩, hvw.symm⟩
          have hlen : p.length = q.length + 1 := by
            have := congrArg SimpleGraph.Walk.length hrev
            simpa [SimpleGraph.Walk.length_reverse] using this
          rw [SimpleGraph.Walk.length_reverse]
          omega

/-- Computable $r$-hop neighborhood of an edge $e \in \mathrm{Sym2}\, V$. -/
@[expose]
def edgeHopFinset (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) (r : ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ ∃ u : V, u ∈ e ∧ v ∈ kHopFinset G u r

/-- Exact agreement between `edgeHopFinset` and `edgeNeighborhood`. -/
theorem coe_edgeHopFinset (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) (r : ℕ) :
    (edgeHopFinset G e r : Set V) = edgeNeighborhood G e r := by
  ext v
  simp only [edgeHopFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_edgeNeighborhood]
  constructor
  · rintro ⟨u, hu, hv⟩
    exact ⟨u, hu, by rw [← coe_kHopFinset]; exact hv⟩
  · rintro ⟨u, hu, hv⟩
    exact ⟨u, hu, by rw [← coe_kHopFinset] at hv; exact hv⟩

/-- Computable vertex set of `localSubgraph G (B : Set (Sym2 V)) r`. -/
@[expose]
def localVertsFinset (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset (Sym2 V))
    (r : ℕ) : Finset V :=
  B.biUnion fun e ↦ edgeHopFinset G e r

/-- Exact agreement between `localVertsFinset` and `(localSubgraph G B r).verts`. -/
theorem coe_localVertsFinset (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset (Sym2 V))
    (r : ℕ) :
    (localVertsFinset G B r : Set V) = (localSubgraph G (B : Set (Sym2 V)) r).verts := by
  ext v
  simp [localVertsFinset, localSubgraph_verts, ← coe_edgeHopFinset]

/-- Computable `SimpleGraph` on `localVertsFinset G B r` matching `(localSubgraph G B r).coe`. -/
@[expose]
def localSubgraphComp (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset (Sym2 V))
    (r : ℕ) : SimpleGraph (localVertsFinset G B r) where
  Adj x y := ∃ e ∈ B, x.1 ∈ edgeHopFinset G e r ∧ y.1 ∈ edgeHopFinset G e r ∧ G.Adj x.1 y.1
  symm := ⟨fun _ _ ⟨e, he, hx, hy, hadj⟩ ↦ ⟨e, he, hy, hx, hadj.symm⟩⟩
  loopless := ⟨fun x ⟨_, _, _, _, hadj⟩ ↦ G.loopless.irrefl x.1 hadj⟩

/-- Decidable adjacency for `localSubgraphComp`. -/
instance instDecidableRelLocalSubgraphComp (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset (Sym2 V)) (r : ℕ) :
    DecidableRel (localSubgraphComp G B r).Adj := by
  intro x y
  unfold localSubgraphComp
  infer_instance

/-- Adjacency characterization of `localSubgraphComp`. -/
theorem localSubgraphComp_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset (Sym2 V)} {r : ℕ} {x y : localVertsFinset G B r} :
    (localSubgraphComp G B r).Adj x y ↔
      ∃ e ∈ B, x.1 ∈ edgeHopFinset G e r ∧ y.1 ∈ edgeHopFinset G e r ∧ G.Adj x.1 y.1 := by
  rfl

/-- Canonical isomorphism between `localSubgraphComp G B r` and `(localSubgraph G B r).coe`. -/
def localSubgraphCompIso (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset (Sym2 V))
    (r : ℕ) :
    localSubgraphComp G B r ≃g (localSubgraph G (B : Set (Sym2 V)) r).coe where
  toEquiv :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v, (coe_localVertsFinset G B r) ▸ Finset.mem_coe.mpr hv⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_coe.mp ((coe_localVertsFinset G B r).symm ▸ hv)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    intro x y
    change (localSubgraph G (B : Set (Sym2 V)) r).Adj x.1 y.1 ↔
      ∃ e ∈ B, x.1 ∈ edgeHopFinset G e r ∧ y.1 ∈ edgeHopFinset G e r ∧ G.Adj x.1 y.1
    rw [localSubgraph_adj]
    simp only [Finset.mem_coe, ← coe_edgeHopFinset]

/-- Decidable adjacency for `applyAdd G (B : Set (Sym2 V))`. -/
instance instDecidableRelApplyAdd (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset (Sym2 V)) :
    DecidableRel (applyAdd G (B : Set (Sym2 V))).Adj := fun u v ↦
  decidable_of_iff (G.Adj u v ∨ (s(u, v) ∈ B ∧ u ≠ v)) (by simp [applyAdd_adj])

/-- Computable `G_a` for Algorithm 1 (`IGC`, `main.tex:233`). -/
@[expose]
def igcGraphA (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset (Sym2 V)) :
    SimpleGraph (localVertsFinset (applyAdd G (B : Set (Sym2 V))) B 3) :=
  localSubgraphComp (applyAdd G (B : Set (Sym2 V))) B 3

/-- Decidable adjacency for `igcGraphA`. -/
instance instDecidableRelIgcGraphA (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset (Sym2 V)) :
    DecidableRel (igcGraphA G B).Adj :=
  instDecidableRelLocalSubgraphComp (applyAdd G (B : Set (Sym2 V))) B 3

/-- Vertex-set agreement between computable `localVertsFinset` and `incGraphA`. -/
theorem coe_igcVerts_eq_incGraphA_verts (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset (Sym2 V)) :
    (localVertsFinset (applyAdd G (B : Set (Sym2 V))) B 3 : Set V) =
      (incGraphA G (B : Set (Sym2 V)) 3).verts :=
  coe_localVertsFinset (applyAdd G (B : Set (Sym2 V))) B 3

/-- Canonical isomorphism between computable `igcGraphA` and `(incGraphA G B 3).coe`. -/
def igcGraphAIso (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset (Sym2 V)) :
    igcGraphA G B ≃g (incGraphA G (B : Set (Sym2 V)) 3).coe :=
  localSubgraphCompIso (applyAdd G (B : Set (Sym2 V))) B 3

/-- Computable `G_b = G_a \ B` for Algorithm 1 (`IGC`, `main.tex:234`). -/
@[expose]
def igcGraphB (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset (Sym2 V)) :
    SimpleGraph (localVertsFinset (applyAdd G (B : Set (Sym2 V))) B 3) where
  Adj x y := (igcGraphA G B).Adj x y ∧ s(x.1, y.1) ∉ B
  symm := ⟨fun _ _ ⟨h, hn⟩ ↦ ⟨h.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun x ⟨h, _⟩ ↦ (igcGraphA G B).loopless.irrefl x h⟩

/-- Decidable adjacency for `igcGraphB`. -/
instance instDecidableRelIgcGraphB (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset (Sym2 V)) :
    DecidableRel (igcGraphB G B).Adj := by
  intro x y
  unfold igcGraphB
  infer_instance

/-- Canonical isomorphism between computable `igcGraphB` and `(incGraphB G B 3).coe`. -/
def igcGraphBIso (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset (Sym2 V)) :
    igcGraphB G B ≃g (incGraphB G (B : Set (Sym2 V)) 3).coe where
  toEquiv :=
    { toFun := fun ⟨v, hv⟩ ↦
        ⟨v, by
          change v ∈ (incGraphA G (B : Set (Sym2 V)) 3).verts
          rw [incGraphA, ← coe_localVertsFinset]
          exact hv⟩
      invFun := fun ⟨v, hv⟩ ↦
        ⟨v, by
          change v ∈ (incGraphA G (B : Set (Sym2 V)) 3).verts at hv
          rw [incGraphA, ← coe_localVertsFinset] at hv
          exact hv⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    intro x y
    change (incGraphB G (B : Set (Sym2 V)) 3).Adj x.1 y.1 ↔
      (igcGraphA G B).Adj x y ∧ s(x.1, y.1) ∉ B
    simp only [incGraphB, incGraphA, SimpleGraph.Subgraph.deleteEdges_adj, localSubgraph_adj,
      Finset.mem_coe, ← coe_edgeHopFinset, igcGraphA, localSubgraphComp]

/-- Single batch iteration of **Algorithm 1 (`IGC`, `main.tex:232-246`)**:
updates $\mathcal{G} \gets \mathcal{G} + \mathcal{B}$, constructs $\mathcal{G}_a$ and
$\mathcal{G}_b$, computes $\mathcal{C}_a = \mathrm{PGD}(\mathcal{G}_a)$ and
$\mathcal{C}_b = \mathrm{PGD}(\mathcal{G}_b)$, and returns $\mathcal{F}_4 + (\mathcal{C}_a -
\mathcal{C}_b)$. -/
@[expose]
def igcStep (G : SimpleGraph V) [DecidableRel G.Adj] (F4 : Graphlet4 → ℤ)
    (B : Finset (Sym2 V)) : Graphlet4 → ℤ :=
  let ca := pgdInt (igcGraphA G B)
  let cb := pgdInt (igcGraphB G B)
  fun g ↦ F4 g + (ca g - cb g)

/-- Correctness of a single batch iteration `igcStep` of Algorithm 1 (`IGC`). -/
theorem igcStep_correct (G : SimpleGraph V) [DecidableRel G.Adj] (F4 : Graphlet4 → ℤ)
    (hF4 : ∀ g, F4 g = graphlet4FreqInt G g) (B : Finset (Sym2 V))
    (hB : Disjoint G.edgeSet (B : Set (Sym2 V))) (g : Graphlet4) :
    igcStep G F4 B g = graphlet4FreqInt (applyAdd G (B : Set (Sym2 V))) g := by
  simp only [igcStep, pgdInt_eq_graphlet4FreqInt, hF4 g]
  have hA : graphlet4FreqInt (igcGraphA G B) g =
      graphlet4FreqInt (incGraphA G (B : Set (Sym2 V)) 3).coe g := by
    simp only [graphlet4FreqInt_eq]
    exact congrArg Nat.cast
      (graphlet4Freq_congr (localSubgraphCompIso (applyAdd G (B : Set (Sym2 V))) B 3) g)
  have hB' : graphlet4FreqInt (igcGraphB G B) g =
      graphlet4FreqInt (incGraphB G (B : Set (Sym2 V)) 3).coe g := by
    simp only [graphlet4FreqInt_eq]
    exact congrArg Nat.cast (graphlet4Freq_congr (igcGraphBIso G B) g)
  rw [hA, hB', lemma1_incremental_graphlet4_update G (B : Set (Sym2 V)) hB g]
  omega

/-- Result of applying a stream of incremental edge batches to an initial graph `G`. -/
@[expose]
def applyAddStream (G : SimpleGraph V) : List (Finset (Sym2 V)) → SimpleGraph V
  | [] => G
  | B :: rest => applyAddStream (applyAdd G (B : Set (Sym2 V))) rest

/-- Validity predicate for a stream of incremental batches: every batch consists of new edges
disjoint from the current graph at the time it arrives (`main.tex:126, 254`). -/
def IncrementalStreamValid (G : SimpleGraph V) : List (Finset (Sym2 V)) → Prop
  | [] => True
  | B :: rest =>
    Disjoint G.edgeSet (B : Set (Sym2 V)) ∧
      IncrementalStreamValid (applyAdd G (B : Set (Sym2 V))) rest

/-- Full **Algorithm 1 (`IGC`, `main.tex:221-251`)** iterating over a list of
incremental edge batches starting from graph `G` with current count vector `F4`. -/
@[expose]
def igcStream (G : SimpleGraph V) [DecidableRel G.Adj] (F4 : Graphlet4 → ℤ) :
    List (Finset (Sym2 V)) → (Graphlet4 → ℤ)
  | [] => F4
  | B :: rest =>
    igcStream (applyAdd G (B : Set (Sym2 V))) (igcStep G F4 B) rest

/-- **Stream correctness of Algorithm 1 (`IGC`)**: starting from any graph `G` with accurate count
vector `F4`, processing any valid incremental batch stream maintains the exact global 4-node
graphlet frequency vector. -/
theorem igcStream_correct (G : SimpleGraph V) [DecidableRel G.Adj] (F4 : Graphlet4 → ℤ)
    (hF4 : ∀ g, F4 g = graphlet4FreqInt G g) (batches : List (Finset (Sym2 V)))
    (hvalid : IncrementalStreamValid G batches) (g : Graphlet4) :
    igcStream G F4 batches g = graphlet4FreqInt (applyAddStream G batches) g := by
  induction batches generalizing G F4 with
  | nil => exact hF4 g
  | cons B rest ih =>
    rcases hvalid with ⟨hB, hrest⟩
    exact ih (applyAdd G (B : Set (Sym2 V))) (igcStep G F4 B)
      (fun g' ↦ igcStep_correct G F4 hF4 B hB g') hrest

/-- **Algorithm 1 (`IGC`) correctness from empty initialization** (`main.tex:224`): initializing
`G = ⊥` and `F4 = [0, 0, 0, 0, 0, 0]` maintains exact global 4-node graphlet counts over any valid
incremental edge-batch stream. -/
theorem igcStream_from_empty_correct (batches : List (Finset (Sym2 V)))
    (hvalid : IncrementalStreamValid (⊥ : SimpleGraph V) batches) (g : Graphlet4) :
    igcStream (⊥ : SimpleGraph V) (fun _ ↦ 0) batches g =
      graphlet4FreqInt (applyAddStream (⊥ : SimpleGraph V) batches) g :=
  igcStream_correct (⊥ : SimpleGraph V) (fun _ ↦ 0) (fun g' ↦ by simp) batches hvalid g

end ComputableIGC

end Papers.arxiv_2308_14493
