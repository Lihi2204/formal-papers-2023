module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I-Cheng Liao, Hsueh-I Lu, "A Simple
   2-Approximation for Maximum-Leaf Spanning Tree", arXiv:2303.03125,
   https://arxiv.org/abs/2303.03125, DOI: https://doi.org/10.1142/S0129054123420029. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for Liao–Lu's 2-Approximation Maximum-Leaf Spanning Tree Algorithm

This module defines the graph-theoretic notions, partial-tree expansion operations, execution
traces, rank function, and same-rank forest from Sections 2 and 3 of I-Cheng Liao and Hsueh-I Lu,
*A Simple 2-Approximation for Maximum-Leaf Spanning Tree* (`arXiv:2303.03125`, `main.tex`).

## Main definitions

- `Papers.arxiv_2303_03125.leafSet`, `internalSet`, `isolatedSet`: vertex degree classes `L(H)`,
  `V₂(H)`, and `V₀(H)` (`main.tex:178-181`).
- `Papers.arxiv_2303_03125.outsideNeighbors`, `expandSubgraph`: unspanned neighbors `V_T(u)` and
  one-step expansion `T ∪ E_T(u)` (`main.tex:185-189, 224`).
- `Papers.arxiv_2303_03125.W2`, `W1`, `W0`: the three priority sets of expandable vertices
  (`main.tex:199-207`).
- `Papers.arxiv_2303_03125.TreeAlgoTrace`: faithful execution trace of Algorithm `tree(G)`
  (`main.tex:209-230`, Figure 1).
- `Papers.arxiv_2303_03125.TreeAlgoTrace.outputTree`, `rank`, `uniqueRankSet`, `rankForest`,
  `largeCompCount`: output spanning tree `T`, vertex rank `r(v)`, unique-rank set `U`, same-rank
  spanning forest `F`, and number `k` of components of `F` with at least three vertices
  (`main.tex:267-386`).

## Main results

- `Papers.arxiv_2303_03125.TreeAlgoTrace.isSubtree_tree`: every intermediate graph `T^(i)` is a
  subtree of `G`.
- `Papers.arxiv_2303_03125.TreeAlgoTrace.isSpanningTree_outputTree`: the returned graph `T` is a
  spanning tree of `G` (`main.tex:235-236`).
-/

public section

namespace Papers.arxiv_2303_03125

open SimpleGraph

section GraphDegreeClasses

variable {V : Type*}

/-- The set `L(H)` of leaves (degree-1 vertices) of a simple graph `H` (`main.tex:178-181`). -/
@[expose] def leafSet (H : SimpleGraph V) : Set V :=
  {u : V | (H.neighborSet u).ncard = 1}

/-- The set `V₂(H)` of vertices of degree at least `2` in `H` (`main.tex:178-180`). -/
@[expose] def internalSet (H : SimpleGraph V) : Set V :=
  {u : V | 2 ≤ (H.neighborSet u).ncard}

/-- The set `V₀(H)` of isolated (degree-0) vertices of `H` (`main.tex:178-180`). -/
@[expose] def isolatedSet (H : SimpleGraph V) : Set V :=
  {u : V | (H.neighborSet u).ncard = 0}

@[simp]
theorem mem_leafSet {H : SimpleGraph V} {u : V} :
    u ∈ leafSet H ↔ (H.neighborSet u).ncard = 1 :=
  Iff.rfl

@[simp]
theorem mem_internalSet {H : SimpleGraph V} {u : V} :
    u ∈ internalSet H ↔ 2 ≤ (H.neighborSet u).ncard :=
  Iff.rfl

@[simp]
theorem mem_isolatedSet {H : SimpleGraph V} {u : V} :
    u ∈ isolatedSet H ↔ (H.neighborSet u).ncard = 0 :=
  Iff.rfl

theorem ncard_neighborSet_eq_degree [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) :
    (H.neighborSet u).ncard = H.degree u := by
  calc
    (H.neighborSet u).ncard = ((H.neighborFinset u : Set V)).ncard := by
      rw [H.coe_neighborFinset u]
    _ = (H.neighborFinset u).card := Set.ncard_coe_finset _
    _ = H.degree u := card_neighborFinset_eq_degree H u

theorem leafSet_eq_coe_leaves [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    leafSet H = (H.leaves : Set V) := by
  ext u
  rw [mem_leafSet, Finset.mem_coe, SimpleGraph.mem_leaves_iff, ncard_neighborSet_eq_degree]

theorem ncard_leafSet_eq_card_leaves [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    (leafSet H).ncard = H.leaves.card := by
  rw [leafSet_eq_coe_leaves, Set.ncard_coe_finset]

theorem mem_leafSet_iff_existsUnique_adj [Finite V] {H : SimpleGraph V} {u : V} :
    u ∈ leafSet H ↔ ∃! v : V, H.Adj u v := by
  classical
  have := Fintype.ofFinite V
  rw [mem_leafSet, ncard_neighborSet_eq_degree, SimpleGraph.degree_eq_one_iff_existsUnique_adj]

theorem mem_leafSet_iff_isTerminalVertex [Finite V] {H : SimpleGraph V} {u : V} :
    u ∈ leafSet H ↔ H.IsTerminalVertex u := by
  rw [mem_leafSet_iff_existsUnique_adj, SimpleGraph.isTerminalVertex_def]

theorem mem_isolatedSet_iff_forall_not_adj [Finite V] {H : SimpleGraph V} {u : V} :
    u ∈ isolatedSet H ↔ ∀ v : V, ¬H.Adj u v := by
  rw [mem_isolatedSet, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  rfl

theorem leafSet_disjoint_internalSet (H : SimpleGraph V) :
    Disjoint (leafSet H) (internalSet H) := by
  rw [Set.disjoint_left]
  intro u hu1 hu2
  simp only [mem_leafSet, mem_internalSet] at hu1 hu2
  omega

theorem leafSet_disjoint_isolatedSet (H : SimpleGraph V) :
    Disjoint (leafSet H) (isolatedSet H) := by
  rw [Set.disjoint_left]
  intro u hu1 hu0
  simp only [mem_leafSet, mem_isolatedSet] at hu1 hu0
  omega

theorem internalSet_disjoint_isolatedSet (H : SimpleGraph V) :
    Disjoint (internalSet H) (isolatedSet H) := by
  rw [Set.disjoint_left]
  intro u hu2 hu0
  simp only [mem_internalSet, mem_isolatedSet] at hu2 hu0
  omega

theorem mem_isolated_or_leaf_or_internal (H : SimpleGraph V) (u : V) :
    u ∈ isolatedSet H ∨ u ∈ leafSet H ∨ u ∈ internalSet H := by
  simp only [mem_isolatedSet, mem_leafSet, mem_internalSet]
  omega

end GraphDegreeClasses

section Expansion

variable {V : Type*} (G : SimpleGraph V)

/-- Unspanned neighbors `V_T(u) = {v ∈ V(G) \ V(T) : uv ∈ E(G)}` of `u` relative to a subgraph `T`
(`main.tex:185-187`). -/
@[expose] def outsideNeighbors (T : G.Subgraph) (u : V) : Set V :=
  {v : V | v ∉ T.verts ∧ G.Adj u v}

@[simp]
theorem mem_outsideNeighbors {T : G.Subgraph} {u v : V} :
    v ∈ outsideNeighbors G T u ↔ v ∉ T.verts ∧ G.Adj u v :=
  Iff.rfl

theorem outsideNeighbors_anti {T₁ T₂ : G.Subgraph} (h : T₁.verts ⊆ T₂.verts) (u : V) :
    outsideNeighbors G T₂ u ⊆ outsideNeighbors G T₁ u :=
  fun _ hv ↦ ⟨fun hx ↦ hv.1 (h hx), hv.2⟩

/-- Expanding `T` at `u` (`T ∪ E_T(u)` in `main.tex:224`): adds all vertices in `V_T(u)` and links
each directly to `u` (leaves `T` unchanged if `u ∉ T.verts`). -/
def expandSubgraph (T : G.Subgraph) (u : V) : G.Subgraph where
  verts := T.verts ∪ {v : V | u ∈ T.verts ∧ v ∈ outsideNeighbors G T u}
  Adj x y :=
    T.Adj x y ∨
      (u ∈ T.verts ∧
        ((x = u ∧ y ∈ outsideNeighbors G T u) ∨ (y = u ∧ x ∈ outsideNeighbors G T u)))
  adj_sub := by
    intro x y h
    rcases h with h | ⟨_, ⟨rfl, hy⟩ | ⟨rfl, hx⟩⟩
    · exact T.adj_sub h
    · exact hy.2
    · exact hx.2.symm
  edge_vert := by
    intro x y h
    rcases h with h | ⟨hu, ⟨rfl, _⟩ | ⟨rfl, hx⟩⟩
    · exact Or.inl (T.edge_vert h)
    · exact Or.inl hu
    · exact Or.inr ⟨hu, hx⟩
  symm := ⟨by
    intro x y h
    rcases h with h | ⟨hu, ⟨rfl, hy⟩ | ⟨rfl, hx⟩⟩
    · exact Or.inl (T.adj_symm h)
    · exact Or.inr ⟨hu, Or.inr ⟨rfl, hy⟩⟩
    · exact Or.inr ⟨hu, Or.inl ⟨rfl, hx⟩⟩⟩

theorem le_expandSubgraph (T : G.Subgraph) (u : V) : T ≤ expandSubgraph G T u :=
  ⟨Set.subset_union_left, fun _ _ h ↦ Or.inl h⟩

theorem verts_expandSubgraph {T : G.Subgraph} {u : V} (hu : u ∈ T.verts) :
    (expandSubgraph G T u).verts = T.verts ∪ outsideNeighbors G T u := by
  ext v
  simp [expandSubgraph, hu]

theorem adj_expandSubgraph {T : G.Subgraph} {u : V} (hu : u ∈ T.verts) {x y : V} :
    (expandSubgraph G T u).Adj x y ↔
      T.Adj x y ∨ (x = u ∧ y ∈ outsideNeighbors G T u) ∨ (y = u ∧ x ∈ outsideNeighbors G T u) := by
  simp [expandSubgraph, hu]

theorem outsideNeighbors_expandSubgraph_self {T : G.Subgraph} {u : V} (hu : u ∈ T.verts) :
    outsideNeighbors G (expandSubgraph G T u) u = ∅ := by
  ext v
  simp only [mem_outsideNeighbors, verts_expandSubgraph G hu, Set.mem_union, not_or,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hvT, hvOut⟩, hadj⟩
  exact hvOut ⟨hvT, hadj⟩

theorem outsideNeighbors_expandSubgraph_of_singleton {T : G.Subgraph} {u v : V}
    (hu : u ∈ T.verts) (hv : outsideNeighbors G T u = {v}) :
    outsideNeighbors G (expandSubgraph G T u) v = outsideNeighbors G T v := by
  ext w
  simp only [mem_outsideNeighbors, verts_expandSubgraph G hu, hv, Set.mem_union,
    Set.mem_singleton_iff, not_or]
  exact ⟨fun ⟨⟨hwT, _⟩, hvw⟩ ↦ ⟨hwT, hvw⟩, fun ⟨hwT, hvw⟩ ↦ ⟨⟨hwT, hvw.ne'⟩, hvw⟩⟩

/-- If `T` is a subtree of `G` and `u ∈ T.verts`, then expanding `T` at `u` produces a subtree. -/
theorem isSubtree_expandSubgraph {T : G.Subgraph} (hT : T.IsSubtree) {u : V} (hu : u ∈ T.verts) :
    (expandSubgraph G T u).IsSubtree := by
  let T' := expandSubgraph G T u
  have hconn : T'.Connected := by
    rw [Subgraph.connected_iff', connected_iff_exists_forall_reachable]
    refine ⟨⟨u, (le_expandSubgraph G T u).1 hu⟩, fun x ↦ ?_⟩
    have hx : x.1 ∈ T.verts ∨ x.1 ∈ outsideNeighbors G T u := by
      simpa [T', verts_expandSubgraph G hu] using x.2
    rcases hx with hxT | hxOut
    · have hreach : T.coe.Reachable ⟨u, hu⟩ ⟨x.1, hxT⟩ := hT.connected ⟨u, hu⟩ ⟨x.1, hxT⟩
      exact hreach.map (Subgraph.inclusion (le_expandSubgraph G T u))
    · have hadj : T'.coe.Adj ⟨u, (le_expandSubgraph G T u).1 hu⟩ x := by
        rw [Subgraph.coe_adj, adj_expandSubgraph G hu]
        exact Or.inr (Or.inl ⟨rfl, hxOut⟩)
      exact hadj.reachable
  have hacyc : T'.coe.IsAcyclic := by
    intro x c hc
    have hnot_out : ∀ y : T'.verts, y.1 ∈ outsideNeighbors G T u → y ∉ c.support := by
      intro y hyOut hyMem
      have hsub : (T'.coe.neighborSet y).Subsingleton := by
        intro z₁ hz₁ z₂ hz₂
        rw [mem_neighborSet, Subgraph.coe_adj, adj_expandSubgraph G hu] at hz₁ hz₂
        have hz₁u : z₁.1 = u := by
          rcases hz₁ with hTadj | ⟨hyu, _⟩ | ⟨hz₁u, _⟩
          · exact False.elim (hyOut.1 (T.edge_vert hTadj))
          · exact False.elim (hyOut.1 (hyu ▸ hu))
          · exact hz₁u
        have hz₂u : z₂.1 = u := by
          rcases hz₂ with hTadj | ⟨hyu, _⟩ | ⟨hz₂u, _⟩
          · exact False.elim (hyOut.1 (T.edge_vert hTadj))
          · exact False.elim (hyOut.1 (hyu ▸ hu))
          · exact hz₂u
        exact Subtype.ext (hz₁u.trans hz₂u.symm)
      by_cases hyx : y = x
      · subst hyx
        classical
        cases c with
        | nil => exact hc.ne_nil rfl
        | @cons _ z _ hyz p =>
          have hzy : z ≠ y := hyz.ne'
          have hzMem : z ∈ (Walk.cons hyz p).support :=
            List.mem_cons_of_mem _ (Walk.start_mem_support p)
          have hc' : ((Walk.cons hyz p).rotate z hzMem).IsCycle := hc.rotate hzMem
          have hyMem' : y ∈ ((Walk.cons hyz p).rotate z hzMem).support :=
            (Walk.mem_support_rotate_iff (Walk.cons hyz p) z hzMem).mpr hyMem
          exact hc'.isTrail.notMem_support_of_subsingleton_neighborSet hzy.symm hzy.symm hsub hyMem'
      · exact hc.isTrail.notMem_support_of_subsingleton_neighborSet hyx hyx hsub hyMem
    have hxT : x.1 ∈ T.verts := by
      have hx' : x.1 ∈ T.verts ∨ x.1 ∈ outsideNeighbors G T u := by
        simpa [T', verts_expandSubgraph G hu] using x.2
      exact hx'.resolve_right fun hout ↦ hnot_out x hout (Walk.start_mem_support c)
    have hlift : ∀ {a b : T'.verts} (p : T'.coe.Walk a b),
        (∀ y ∈ p.support, y.1 ∈ T.verts) →
        ∀ (ha : a.1 ∈ T.verts) (hb : b.1 ∈ T.verts),
        ∃ q : T.coe.Walk ⟨a.1, ha⟩ ⟨b.1, hb⟩,
          q.map (Subgraph.inclusion (le_expandSubgraph G T u)) = p := by
      intro a b p hp ha hb
      induction p with
      | nil => exact ⟨.nil, rfl⟩
      | @cons a₁ b₁ c₁ hab p' ih =>
        have hb₁ : b₁.1 ∈ T.verts :=
          hp b₁ (List.mem_cons_of_mem _ (Walk.start_mem_support p'))
        have hadjT : T.coe.Adj ⟨a₁.1, ha⟩ ⟨b₁.1, hb₁⟩ := by
          rw [Subgraph.coe_adj]
          rw [Subgraph.coe_adj, adj_expandSubgraph G hu] at hab
          rcases hab with h | ⟨_, hOut⟩ | ⟨_, hOut⟩
          · exact h
          · exact False.elim (hOut.1 hb₁)
          · exact False.elim (hOut.1 ha)
        obtain ⟨q', hq'⟩ := ih (fun y hy ↦ hp y (List.mem_cons_of_mem _ hy)) hb₁ hb
        refine ⟨.cons hadjT q', ?_⟩
        rw [Walk.map_cons, hq']
        rfl
    have hsuppT : ∀ y ∈ c.support, y.1 ∈ T.verts := by
      intro y hy
      have hy' : y.1 ∈ T.verts ∨ y.1 ∈ outsideNeighbors G T u := by
        simpa [T', verts_expandSubgraph G hu] using y.2
      exact hy'.resolve_right fun hout ↦ hnot_out y hout hy
    obtain ⟨q, hq⟩ := hlift c hsuppT hxT hxT
    have hqcyc : q.IsCycle := Walk.IsCycle.of_map (hq ▸ hc)
    exact hT.isAcyclic q hqcyc
  exact (Subgraph.isSubtree_iff).mpr ⟨hconn, hacyc⟩

/-- Priority class `W₂(T)`: vertices `u ∈ V(T)` with `|V_T(u)| ≥ 2` (`main.tex:199-200`). -/
@[expose] def W2 (T : G.Subgraph) : Set V :=
  {u : V | u ∈ T.verts ∧ 2 ≤ (outsideNeighbors G T u).ncard}

/-- Priority class `W₁(T)`: vertices `u ∈ V(T)` with `|V_T(u)| = 1` and
`|V_{T ∪ E_T(u)}(v_T(u))| ≥ 2` (`main.tex:202-203`). -/
@[expose] def W1 (T : G.Subgraph) : Set V :=
  {u : V | u ∈ T.verts ∧ (outsideNeighbors G T u).ncard = 1 ∧
    ∃ v ∈ outsideNeighbors G T u,
      2 ≤ (outsideNeighbors G (expandSubgraph G T u) v).ncard}

/-- Priority class `W₀(T)`: vertices `u ∈ V(T)` with `|V_T(u)| = 1` and
`|V_{T ∪ E_T(u)}(v_T(u))| ≤ 1` (`main.tex:205-206`). -/
@[expose] def W0 (T : G.Subgraph) : Set V :=
  {u : V | u ∈ T.verts ∧ (outsideNeighbors G T u).ncard = 1 ∧
    ∃ v ∈ outsideNeighbors G T u,
      (outsideNeighbors G (expandSubgraph G T u) v).ncard ≤ 1}

theorem mem_W2_iff {T : G.Subgraph} {u : V} :
    u ∈ W2 G T ↔ u ∈ T.verts ∧ 2 ≤ (outsideNeighbors G T u).ncard :=
  Iff.rfl

theorem mem_W1_iff {T : G.Subgraph} {u : V} :
    u ∈ W1 G T ↔ u ∈ T.verts ∧ (outsideNeighbors G T u).ncard = 1 ∧
      ∃ v ∈ outsideNeighbors G T u,
        2 ≤ (outsideNeighbors G (expandSubgraph G T u) v).ncard :=
  Iff.rfl

theorem mem_W0_iff {T : G.Subgraph} {u : V} :
    u ∈ W0 G T ↔ u ∈ T.verts ∧ (outsideNeighbors G T u).ncard = 1 ∧
      ∃ v ∈ outsideNeighbors G T u,
        (outsideNeighbors G (expandSubgraph G T u) v).ncard ≤ 1 :=
  Iff.rfl

theorem W2_disjoint_W1 (T : G.Subgraph) : Disjoint (W2 G T) (W1 G T) := by
  rw [Set.disjoint_left]
  intro u hu2 hu1
  have := hu2.2
  have := hu1.2.1
  omega

theorem W2_disjoint_W0 (T : G.Subgraph) : Disjoint (W2 G T) (W0 G T) := by
  rw [Set.disjoint_left]
  intro u hu2 hu0
  have := hu2.2
  have := hu0.2.1
  omega

theorem W1_disjoint_W0 (T : G.Subgraph) : Disjoint (W1 G T) (W0 G T) := by
  rw [Set.disjoint_left]
  intro u hu1 hu0
  obtain ⟨_, hcard, v₁, hv₁, hge⟩ := hu1
  obtain ⟨_, _, v₀, hv₀, hle⟩ := hu0
  obtain ⟨v, hsing⟩ := Set.ncard_eq_one.mp hcard
  have heq₁ : v₁ = v := by simpa [hsing] using hv₁
  have heq₀ : v₀ = v := by simpa [hsing] using hv₀
  subst heq₁ heq₀
  omega

/-- Every vertex `u ∈ V(T)` with a nonempty outside neighborhood belongs to `W₂(T) ∪ W₁(T) ∪ W₀(T)`.
-/
theorem mem_W2_or_W1_or_W0 [Finite V] {T : G.Subgraph} {u : V}
    (hu : u ∈ T.verts) (hne : (outsideNeighbors G T u).Nonempty) :
    u ∈ W2 G T ∨ u ∈ W1 G T ∨ u ∈ W0 G T := by
  have hpos : 0 < (outsideNeighbors G T u).ncard :=
    Set.ncard_pos (Set.toFinite _) |>.mpr hne
  by_cases h2 : 2 ≤ (outsideNeighbors G T u).ncard
  · exact Or.inl ⟨hu, h2⟩
  · have h1 : (outsideNeighbors G T u).ncard = 1 := by omega
    obtain ⟨v, hv⟩ := hne
    by_cases hv2 : 2 ≤ (outsideNeighbors G (expandSubgraph G T u) v).ncard
    · exact Or.inr (Or.inl ⟨hu, h1, v, hv, hv2⟩)
    · exact Or.inr (Or.inr ⟨hu, h1, v, hv, by omega⟩)

/-- If `T₁.verts ⊆ T₂.verts` and `W₂(T₁) = ∅`, then no vertex of `T₁` lies in `W₂(T₂)`. -/
theorem notMem_W2_of_W2_eq_empty [Finite V] {T₁ T₂ : G.Subgraph}
    (hsub : T₁.verts ⊆ T₂.verts) (hW2 : W2 G T₁ = ∅) {u : V} (hu : u ∈ T₁.verts) :
    u ∉ W2 G T₂ := by
  intro hu2
  have hle : (outsideNeighbors G T₂ u).ncard ≤ (outsideNeighbors G T₁ u).ncard :=
    Set.ncard_le_ncard (outsideNeighbors_anti G hsub u) (Set.toFinite _)
  have : u ∈ W2 G T₁ := ⟨hu, le_trans hu2.2 hle⟩
  rw [hW2] at this
  exact this

/-- If `T₁.verts ⊆ T₂.verts` and `W₂(T₁) = W₁(T₁) = ∅`, then no vertex of `T₁` lies in `W₁(T₂)`. -/
theorem notMem_W1_of_W2_W1_eq_empty [Finite V] {T₁ T₂ : G.Subgraph}
    (hsub : T₁.verts ⊆ T₂.verts) (hW2 : W2 G T₁ = ∅) (hW1 : W1 G T₁ = ∅)
    {u : V} (hu : u ∈ T₁.verts) : u ∉ W1 G T₂ := by
  intro hu1
  obtain ⟨hu2, hcard2, v, hv2, hvge2⟩ := hu1
  have hv1 : v ∈ outsideNeighbors G T₁ u := outsideNeighbors_anti G hsub u hv2
  have hle1 : (outsideNeighbors G T₁ u).ncard ≤ 1 := by
    by_contra h
    push Not at h
    have : u ∈ W2 G T₁ := ⟨hu, by omega⟩
    rw [hW2] at this
    exact this
  have hpos1 : 1 ≤ (outsideNeighbors G T₁ u).ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv1⟩)
  have hcard1 : (outsideNeighbors G T₁ u).ncard = 1 := le_antisymm hle1 hpos1
  have hsing1 : outsideNeighbors G T₁ u = {v} := by
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hcard1
    have : v = w := by simpa [hw] using hv1
    subst this
    exact hw
  have hsing2 : outsideNeighbors G T₂ u = {v} := by
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hcard2
    have : v = w := by simpa [hw] using hv2
    subst this
    exact hw
  have hvle : (outsideNeighbors G (expandSubgraph G T₂ u) v).ncard ≤
      (outsideNeighbors G (expandSubgraph G T₁ u) v).ncard := by
    rw [outsideNeighbors_expandSubgraph_of_singleton G hu2 hsing2,
      outsideNeighbors_expandSubgraph_of_singleton G hu hsing1]
    exact Set.ncard_le_ncard (outsideNeighbors_anti G hsub v) (Set.toFinite _)
  have : u ∈ W1 G T₁ := ⟨hu, hcard1, v, hv1, le_trans hvge2 hvle⟩
  rw [hW1] at this
  exact this

end Expansion

section Trace

variable {V : Type*}

/-- A faithful execution trace of Algorithm `tree(G)` (`main.tex:209-230`, Figure 1) starting from
a root vertex `a` with `d_G(a) ≥ 2`. -/
structure TreeAlgoTrace (G : SimpleGraph V) (a : V) where
  /-- Number of expansion iterations performed until `V(T) = V(G)`. -/
  steps : ℕ
  /-- Partial trees `T^(0), T^(1), ..., T^(steps)` produced by the algorithm. -/
  tree : Fin (steps + 1) → G.Subgraph
  /-- Vertex `u_i` at which `T^(i)` is expanded in iteration `i`. -/
  expanded : Fin steps → V
  /-- Total order recording when each vertex joined `V(T)` (used for LIFO selection in `W₀`). -/
  joinOrder : V → ℕ
  /-- Standing hypothesis `d_G(a) ≥ 2` (`main.tex:184-185`). -/
  deg_root_ge_two : 2 ≤ (G.neighborSet a).ncard
  /-- Initial tree `T^(0) = {a}` (`main.tex:214-215`). -/
  tree_zero : tree 0 = G.singletonSubgraph a
  /-- Iteration `i` expands `T^(i)` at `expanded i` (`main.tex:224`). -/
  tree_succ : ∀ i : Fin steps,
    tree i.succ = expandSubgraph G (tree i.castSucc) (expanded i)
  /-- Priority choice rule: `W₂` first, then `W₁`, then most-recently-joined vertex of `W₀`
  (`main.tex:218-223`). -/
  choice_rule : ∀ i : Fin steps,
    let T := tree i.castSucc
    let u := expanded i
    ((W2 G T).Nonempty → u ∈ W2 G T) ∧
    (W2 G T = ∅ → (W1 G T).Nonempty → u ∈ W1 G T) ∧
    (W2 G T = ∅ → W1 G T = ∅ → u ∈ W0 G T ∧ ∀ w ∈ W0 G T, joinOrder w ≤ joinOrder u)
  /-- Distinct vertices have distinct join timestamps. -/
  joinOrder_injective : Function.Injective joinOrder
  /-- Every vertex already in `T^(i)` joined strictly before every vertex outside `T^(i)`. -/
  joinOrder_step_lt : ∀ (i : Fin steps) {x y : V},
    x ∈ (tree i.castSucc).verts → y ∉ (tree i.castSucc).verts → joinOrder x < joinOrder y
  /-- Termination condition `V(T^(steps)) = V(G)` (`main.tex:217`). -/
  verts_last : (tree (Fin.last steps)).verts = Set.univ

namespace TreeAlgoTrace

variable {G : SimpleGraph V} {a : V} (tr : TreeAlgoTrace G a)

theorem expanded_mem_W2_or_W1_or_W0 (i : Fin tr.steps) :
    tr.expanded i ∈ W2 G (tr.tree i.castSucc) ∨
      tr.expanded i ∈ W1 G (tr.tree i.castSucc) ∨
      tr.expanded i ∈ W0 G (tr.tree i.castSucc) := by
  have hc := tr.choice_rule i
  by_cases h2 : (W2 G (tr.tree i.castSucc)).Nonempty
  · exact Or.inl (hc.1 h2)
  · have h2e : W2 G (tr.tree i.castSucc) = ∅ := Set.not_nonempty_iff_eq_empty.mp h2
    by_cases h1 : (W1 G (tr.tree i.castSucc)).Nonempty
    · exact Or.inr (Or.inl (hc.2.1 h2e h1))
    · have h1e : W1 G (tr.tree i.castSucc) = ∅ := Set.not_nonempty_iff_eq_empty.mp h1
      exact Or.inr (Or.inr (hc.2.2 h2e h1e).1)

theorem expanded_mem_verts (i : Fin tr.steps) :
    tr.expanded i ∈ (tr.tree i.castSucc).verts := by
  rcases tr.expanded_mem_W2_or_W1_or_W0 i with h | h | h
  · exact h.1
  · exact h.1
  · exact h.1

theorem outsideNeighbors_expanded_nonempty [Finite V] (i : Fin tr.steps) :
    (outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i)).Nonempty := by
  rw [← Set.ncard_pos (Set.toFinite _)]
  rcases tr.expanded_mem_W2_or_W1_or_W0 i with h | h | h
  · have := h.2; omega
  · have := h.2.1; omega
  · have := h.2.1; omega

theorem tree_mono {i j : Fin (tr.steps + 1)} (hij : i ≤ j) : tr.tree i ≤ tr.tree j := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hij
  have : ∀ m (hi : i.1 + m ≤ tr.steps), tr.tree i ≤ tr.tree ⟨i.1 + m, Nat.lt_succ_of_le hi⟩ := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
      intro hi
      have h1 := ih (Nat.le_of_succ_le hi)
      have h2 := le_expandSubgraph G
        (tr.tree ⟨i.1 + m, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩)
        (tr.expanded ⟨i.1 + m, hi⟩)
      have h3 := tr.tree_succ ⟨i.1 + m, hi⟩
      exact h1.trans (h3 ▸ h2)
  have hle : i.1 + k ≤ tr.steps := by
    have := j.2
    omega
  have hfin : (⟨i.1 + k, Nat.lt_succ_of_le hle⟩ : Fin (tr.steps + 1)) = j := Fin.ext hk.symm
  simpa [hfin] using this k hle

theorem verts_mono {i j : Fin (tr.steps + 1)} (hij : i ≤ j) :
    (tr.tree i).verts ⊆ (tr.tree j).verts :=
  (tr.tree_mono hij).1

theorem root_mem_verts (i : Fin (tr.steps + 1)) : a ∈ (tr.tree i).verts := by
  have ha0 : a ∈ (tr.tree 0).verts := by simp [tr.tree_zero]
  exact tr.verts_mono (Fin.zero_le i) ha0

theorem isSubtree_tree (i : Fin (tr.steps + 1)) : (tr.tree i).IsSubtree := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero =>
    change (tr.tree 0).IsSubtree
    rw [tr.tree_zero]
    exact Subgraph.isSubtree_singletonSubgraph G a
  | succ k ih =>
    have hk' : k < tr.steps := Nat.lt_of_succ_lt_succ hk
    have hsucc : (⟨k + 1, hk⟩ : Fin (tr.steps + 1)) = (⟨k, hk'⟩ : Fin tr.steps).succ := rfl
    rw [hsucc, tr.tree_succ]
    exact isSubtree_expandSubgraph G (ih (Nat.lt_of_succ_lt hk))
      (tr.expanded_mem_verts ⟨k, hk'⟩)

/-- The final spanning tree `T` returned by Algorithm `tree(G)` (`main.tex:225, 267`). -/
def outputTree : SimpleGraph V :=
  (tr.tree (Fin.last tr.steps)).spanningCoe

theorem outputTree_adj_iff {x y : V} :
    tr.outputTree.Adj x y ↔ (tr.tree (Fin.last tr.steps)).Adj x y :=
  Iff.rfl

theorem outputTree_le : tr.outputTree ≤ G :=
  fun _ _ h ↦ (tr.tree (Fin.last tr.steps)).adj_sub h

/-- The returned graph `T` is a spanning tree of `G` (`main.tex:235-236`). -/
theorem isSpanningTree_outputTree : G.IsSpanningTree tr.outputTree := by
  refine ⟨tr.outputTree_le, ?_⟩
  have hsub := tr.isSubtree_tree (Fin.last tr.steps)
  let e : (tr.tree (Fin.last tr.steps)).coe ≃g tr.outputTree :=
    { toEquiv :=
        { toFun := Subtype.val
          invFun := fun v ↦ ⟨v, tr.verts_last ▸ Set.mem_univ v⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  have : Nonempty V := ⟨a⟩
  refine ⟨⟨fun x y ↦ ?_⟩, ?_⟩
  · have h := hsub.isTree.connected (e.symm x) (e.symm y)
    exact h.map e.toHom
  · intro x c hc
    exact hsub.isTree.isAcyclic (c.map e.symm.toHom) (hc.map e.symm.injective)

theorem steps_pos [Finite V] : 0 < tr.steps := by
  by_contra h
  have h0 : tr.steps = 0 := by omega
  have hall : (tr.tree 0).verts = Set.univ := by
    have hfin : (0 : Fin (tr.steps + 1)) = Fin.last tr.steps := Fin.ext h0.symm
    rw [hfin, tr.verts_last]
  have hne : (G.neighborSet a).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by have := tr.deg_root_ge_two; omega)
  obtain ⟨v, hv⟩ := hne
  have hvmem : v ∈ (tr.tree 0).verts := by rw [hall]; trivial
  rw [tr.tree_zero] at hvmem
  have hva : v = a := by simpa [SimpleGraph.singletonSubgraph] using hvmem
  exact G.loopless.irrefl a (hva ▸ hv)

theorem expanded_zero [Finite V] : tr.expanded ⟨0, tr.steps_pos⟩ = a := by
  have h := tr.expanded_mem_verts ⟨0, tr.steps_pos⟩
  change tr.expanded ⟨0, tr.steps_pos⟩ ∈ (tr.tree 0).verts at h
  rw [tr.tree_zero] at h
  simpa [SimpleGraph.singletonSubgraph] using h

/-- Stepwise rank assignment `r_i : V → ℕ` after `i` iterations (`main.tex:275-285`). -/
noncomputable def rankAtAux (tr : TreeAlgoTrace G a) : (k : ℕ) → k ≤ tr.steps → V → ℕ
  | 0, _, _ => 1
  | k + 1, hk, v =>
      let prev := rankAtAux tr k (Nat.le_of_succ_le hk)
      let i : Fin tr.steps := ⟨k, hk⟩
      let T := tr.tree i.castSucc
      let u := tr.expanded i
      by
        classical
        exact if v ∈ outsideNeighbors G T u then
          if u ∈ W2 G T then prev u else 1 + sSup (prev '' T.verts)
        else prev v

/-- Rank function `r : V → ℕ` defined by the algorithm (`main.tex:275-285`). -/
noncomputable def rank (v : V) : ℕ :=
  rankAtAux tr tr.steps le_rfl v

@[simp]
theorem rankAtAux_zero (h : 0 ≤ tr.steps) (v : V) : rankAtAux tr 0 h v = 1 := by
  rfl

theorem rankAtAux_succ_of_notMem {k : ℕ} (hk : k + 1 ≤ tr.steps) {v : V}
    (hv : v ∉ outsideNeighbors G (tr.tree (⟨k, hk⟩ : Fin tr.steps).castSucc)
      (tr.expanded ⟨k, hk⟩)) :
    rankAtAux tr (k + 1) hk v = rankAtAux tr k (Nat.le_of_succ_le hk) v := by
  rw [rankAtAux]
  simp only [hv, ↓reduceIte]

theorem rankAtAux_succ_of_mem_W2 {k : ℕ} (hk : k + 1 ≤ tr.steps) {v : V}
    (hv : v ∈ outsideNeighbors G (tr.tree (⟨k, hk⟩ : Fin tr.steps).castSucc)
      (tr.expanded ⟨k, hk⟩))
    (hW2 : tr.expanded ⟨k, hk⟩ ∈ W2 G (tr.tree (⟨k, hk⟩ : Fin tr.steps).castSucc)) :
    rankAtAux tr (k + 1) hk v = rankAtAux tr k (Nat.le_of_succ_le hk) (tr.expanded ⟨k, hk⟩) := by
  rw [rankAtAux]
  simp only [hv, hW2, ↓reduceIte]

theorem rankAtAux_succ_of_mem_not_W2 {k : ℕ} (hk : k + 1 ≤ tr.steps) {v : V}
    (hv : v ∈ outsideNeighbors G (tr.tree (⟨k, hk⟩ : Fin tr.steps).castSucc)
      (tr.expanded ⟨k, hk⟩))
    (hW2 : tr.expanded ⟨k, hk⟩ ∉ W2 G (tr.tree (⟨k, hk⟩ : Fin tr.steps).castSucc)) :
    rankAtAux tr (k + 1) hk v =
      1 + sSup (rankAtAux tr k (Nat.le_of_succ_le hk) ''
        (tr.tree (⟨k, hk⟩ : Fin tr.steps).castSucc).verts) := by
  rw [rankAtAux]
  simp only [hv, hW2, ↓reduceIte]

theorem rank_eq_rankAtAux (v : V) : tr.rank v = rankAtAux tr tr.steps le_rfl v := by
  rfl

/-- The set `U` of vertices having unique ranks (`main.tex:291-292`). -/
@[expose] def uniqueRankSet : Set V :=
  {v : V | ∀ w : V, tr.rank w = tr.rank v → w = v}

@[simp]
theorem mem_uniqueRankSet {v : V} :
    v ∈ tr.uniqueRankSet ↔ ∀ w : V, tr.rank w = tr.rank v → w = v :=
  Iff.rfl

/-- The spanning forest `F` obtained from `T` by deleting all edges `uv` with `r(u) ≠ r(v)`
(`main.tex:349-350`). -/
@[expose] def rankForest : SimpleGraph V where
  Adj u v := tr.outputTree.Adj u v ∧ tr.rank u = tr.rank v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ tr.outputTree.loopless.irrefl _ h.1⟩

@[simp]
theorem rankForest_adj_iff {u v : V} :
    tr.rankForest.Adj u v ↔ tr.outputTree.Adj u v ∧ tr.rank u = tr.rank v :=
  Iff.rfl

theorem rankForest_le_outputTree : tr.rankForest ≤ tr.outputTree :=
  fun _ _ h ↦ h.1

theorem rankForest_le : tr.rankForest ≤ G :=
  tr.rankForest_le_outputTree.trans tr.outputTree_le

theorem isAcyclic_rankForest : tr.rankForest.IsAcyclic :=
  tr.isSpanningTree_outputTree.2.isAcyclic.anti tr.rankForest_le_outputTree

/-- The number `k` of connected components of `F` having at least three vertices
(`main.tex:380-381`). -/
noncomputable def largeCompCount : ℕ :=
  ({c : tr.rankForest.ConnectedComponent | 3 ≤ c.supp.ncard}).ncard

theorem largeCompCount_eq_ncard :
    tr.largeCompCount = ({c : tr.rankForest.ConnectedComponent | 3 ≤ c.supp.ncard}).ncard := by
  rfl

/-- The parent `p(v)` of `v` in `T` rooted at `a` (`main.tex:269`). -/
noncomputable def parent (v : V) : V :=
  tr.isSpanningTree_outputTree.2.parent a v

theorem parent_eq_isTree_parent (v : V) :
    tr.parent v = tr.isSpanningTree_outputTree.2.parent a v := by
  rfl

theorem parent_root : tr.parent a = a :=
  tr.isSpanningTree_outputTree.2.parent_self a

theorem adj_parent {v : V} (hv : v ≠ a) : tr.outputTree.Adj v (tr.parent v) :=
  tr.isSpanningTree_outputTree.2.adj_parent a hv

theorem outputTree_adj_iff_parent {x y : V} :
    tr.outputTree.Adj x y ↔ (x ≠ a ∧ tr.parent x = y) ∨ (y ≠ a ∧ tr.parent y = x) :=
  tr.isSpanningTree_outputTree.2.adj_iff_parent a

end TreeAlgoTrace

end Trace

end Papers.arxiv_2303_03125
