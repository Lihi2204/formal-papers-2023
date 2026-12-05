module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Lledó, Ignacio Sevillano,
   "Geometric and spectral analysis on weighted digraphs", arXiv:2305.16773 (v1),
   https://arxiv.org/abs/2305.16773, DOI: https://doi.org/10.1016/j.laa.2024.01.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16773.Defs
public import PaperLib.Combinatorics.Digraph.Unilateral
public import PaperLib.Combinatorics.Digraph.Acyclic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Order.Zorn

/-!
# Directed Connectivity, Maximal Chains, Sources, Sinks, and Directed Components

Connectivity theory for weighted multidigraphs in Section 3.1 of *Geometric and spectral analysis
on weighted digraphs* (`arXiv:2305.16773v1`), built on `WeightedDigraph.adjDigraph` and the
canonical digraph connectivity, strong component, and unilateral digraph APIs.

## Main declarations

- `WeightedDigraph.Reaches`, `WeightedDigraph.DirectedPath`, `WeightedDigraph.IsDConnected`,
  `WeightedDigraph.IsStronglyConnected`, `WeightedDigraph.SCC`: directed paths, reachability
  preorder, unilateral (`d`-connected) and strong connectivity, and strongly connected components.
- `WeightedDigraph.IsChain`, `WeightedDigraph.IsMaximalChain`, `WeightedDigraph.IsChainLowerBound`,
  `WeightedDigraph.IsChainUpperBound`, `WeightedDigraph.isDConnected_iff_unique_maximal_chain`:
  chains, maximal chains, and the unique-maximal-chain characterization of `d`-connectedness.
- `WeightedDigraph.IsSourceSCC`, `WeightedDigraph.IsSinkSCC`, `WeightedDigraph.stream`,
  `WeightedDigraph.existsUnique_sink_induce_of_isMaximalChain`,
  `WeightedDigraph.existsUnique_source_induce_of_isMaximalChain`,
  `WeightedDigraph.exists_connected_source_sink`: sources, sinks, streams, maximal-chain bounds,
  and existence of connected source–sink pairs.
- `WeightedDigraph.AreConnectedSourceSink`, `WeightedDigraph.dirComponentVerts`,
  `WeightedDigraph.dirComponentWalkVerts`, `WeightedDigraph.vertex_partition_source_sink_stream`,
  `WeightedDigraph.unique_dirComponentVerts_iff`,
  `WeightedDigraph.IsDConnected.unique_source_and_sink`:
  directed components, disjoint source/sink/stream decomposition, and consequences of
  `d`-connectedness.

## Source correspondence

- `main.tex`:
  - `\label{def:dir_path}` and following remark: `Reaches`, `DirectedPath`,
    `reaches_iff_nonempty_directedPath`, `IsDConnected`, `IsStronglyConnected`, `SCC`,
    `isStronglyConnected_iff_subsingleton_scc`, `scc_iUnion_carrier`,
    `scc_pairwise_disjoint_carrier`, `IsStronglyConnected.isDConnected`, `reaches_isPreorder`.
  - `\label{def:prechains}`, `\label{prop:d_con_one_mp}`: `IsChain`, `IsMaximalChain`,
    `IsChainLowerBound`, `IsChainUpperBound`, `exists_maximal_chain_superset`,
    `isDConnected_iff_unique_maximal_chain`.
  - `\label{def:sink_source}` and following remark: `IsSourceSCC`, `IsSinkSCC`, `stream`,
    `isSourceSCC_iff_outArcs_empty`, `isSinkSCC_iff_inArcs_empty`,
    `symmetric_connected_source_sink_stream`.
  - `\label{prop:ss_mp}`: `existsUnique_sink_induce_of_isMaximalChain`,
    `existsUnique_source_induce_of_isMaximalChain`,
    `isChainUpperBound_of_mem_induce_isSinkSCC`, `isChainLowerBound_of_mem_induce_isSourceSCC`.
  - `\label{prop:ss_existence}`: `exists_connected_source_sink`.
  - `\label{def:dir_comp}`,
    `\label{rem:dir_com:dcomp_fs}`: `dirComponentVerts`, `dirComponentWalkVerts`,
    `iUnion_dirComponentWalkVerts`, `ncard_sources_le_ncard_connectedSourceSink`,
    `ncard_sinks_le_ncard_connectedSourceSink`, `vertex_partition_source_sink_stream`,
    `unique_dirComponentVerts_iff`, `exists_not_covered_by_simple_dirComponentVerts`.
  - `\label{prop:d-connected}`: `IsDConnected.unique_source_and_sink`,
    `IsDConnected.unique_dirComponentVerts`.

## Formalization notes

- In `\label{rem:dir_com}` (i), the covering decomposition $G = \bigcup_j \vec{G}_j'$ holds when
  directed components include all vertices on directed walks from a source $F$ to a sink $S$
  (`dirComponentWalkVerts`), whereas under the strict vertex-disjoint directed path definition
  of `\label{def:dir_path}` (`dirComponentVerts`) a cycle vertex attached to an interior vertex
  need not be covered, as witnessed by `exists_not_covered_by_simple_dirComponentVerts`.
-/

public section

namespace Papers.arxiv_2305_16773

namespace WeightedDigraph

open Relation

variable {V A : Type*}

/-! ### Directed Paths, Reachability, `d`-Connectedness, Strong Connectivity, and SCCs -/

section ReachabilityAndSCC

/-- Reachability preorder `u ⇝ v` in a weighted digraph `G`: existence of a directed walk (and
equivalently a simple directed path) from `u` to `v` in `G.adjDigraph`. -/
def Reaches (G : WeightedDigraph V A) (u v : V) : Prop :=
  ReflTransGen G.adjDigraph.Adj u v

theorem reaches_def (G : WeightedDigraph V A) (u v : V) :
    G.Reaches u v = ReflTransGen G.adjDigraph.Adj u v := by
  rw [Reaches]

@[simp] theorem reaches_iff {G : WeightedDigraph V A} {u v : V} :
    G.Reaches u v ↔ ReflTransGen G.adjDigraph.Adj u v := by
  rw [Reaches]

theorem reaches_refl (G : WeightedDigraph V A) (v : V) : G.Reaches v v :=
  reaches_iff.mpr .refl

theorem reaches_trans {G : WeightedDigraph V A} {u v w : V}
    (huv : G.Reaches u v) (hvw : G.Reaches v w) : G.Reaches u w :=
  reaches_iff.mpr ((reaches_iff.mp huv).trans (reaches_iff.mp hvw))

theorem reaches_of_adj {G : WeightedDigraph V A} {u v : V} (h : G.adjDigraph.Adj u v) :
    G.Reaches u v :=
  reaches_iff.mpr (.single h)

theorem reaches_of_arc {G : WeightedDigraph V A} {u v : V} (a : A)
    (hsrc : G.graph.src a = u) (htgt : G.graph.tgt a = v) : G.Reaches u v :=
  reaches_of_adj ((G.adjDigraph_adj u v).mpr ⟨a, hsrc, htgt⟩)

theorem reaches_reverse_iff {G : WeightedDigraph V A} {u v : V} :
    G.reverse.Reaches u v ↔ G.Reaches v u := by
  rw [reaches_iff, reaches_iff, adjDigraph_reverse, Digraph.reflTransGen_reverse_iff]

theorem reaches_induce_imp {G : WeightedDigraph V A} {U : Set V} {u v : U}
    (h : (G.induce U).Reaches u v) : G.Reaches u.1 v.1 := by
  rw [reaches_iff, adjDigraph_induce] at h
  rw [reaches_iff]
  induction h with
  | refl => exact .refl
  | tail _ hxy ih => exact ih.tail (Digraph.induce_adj.mp hxy)

/-- Reachability `u ⇝ v` is a preorder (reflexive and transitive relation) on `V`. -/
theorem reaches_isPreorder (G : WeightedDigraph V A) : IsPreorder V G.Reaches :=
  { refl := G.reaches_refl
    trans := fun _ _ _ ↦ G.reaches_trans }

/-- An explicit simple directed path `v_0, a_1, v_1, ..., a_p, v_p` from `u` to `v` in a weighted
multidigraph `G`, with no repeated vertices and matching arc endpoints. -/
structure DirectedPath (G : WeightedDigraph V A) (u v : V) where
  /-- Vertex sequence `[v_0, ..., v_p]`. -/
  verts : List V
  /-- Arc sequence `[a_1, ..., a_p]`. -/
  arcs : List A
  /-- The vertex sequence has one more entry than the arc sequence. -/
  length_verts : verts.length = arcs.length + 1
  /-- Vertices along the path are pairwise distinct. -/
  nodup : verts.Nodup
  /-- The path starts at `u`. -/
  head_eq : verts.head? = some u
  /-- The path ends at `v`. -/
  getLast_eq : verts.getLast? = some v
  /-- Every arc `a_j` runs from `v_{j-1}` to `v_j`. -/
  arc_spec : ∀ (i : ℕ) (hi : i < arcs.length),
    G.graph.src (arcs[i]'hi) = verts[i]'(by omega) ∧
      G.graph.tgt (arcs[i]'hi) = verts[i + 1]'(by omega)

/-- The vertex list of a multidigraph `DirectedPath` is a canonical simple directed path in
`G.adjDigraph`. -/
theorem DirectedPath.isDirectedPathFromTo {G : WeightedDigraph V A} {u v : V}
    (p : G.DirectedPath u v) : G.adjDigraph.IsDirectedPathFromTo p.verts u v := by
  rw [Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff]
  refine ⟨⟨?_, p.nodup, ?_⟩, p.head_eq, p.getLast_eq⟩
  · intro hnil
    have hlen := p.length_verts
    simp [hnil] at hlen
  · rw [List.isChain_iff_getElem]
    intro i hi
    have hi' : i < p.arcs.length := by have := p.length_verts; omega
    exact (G.adjDigraph_adj _ _).mpr ⟨p.arcs[i]'hi', p.arc_spec i hi'⟩

/-- Existence of an explicit multidigraph directed path is equivalent to existence of a simple
directed path in `G.adjDigraph`. -/
theorem nonempty_directedPath_iff_exists_isDirectedPathFromTo {G : WeightedDigraph V A} {u v : V} :
    Nonempty (G.DirectedPath u v) ↔ ∃ P : List V, G.adjDigraph.IsDirectedPathFromTo P u v := by
  constructor
  · rintro ⟨p⟩
    exact ⟨p.verts, p.isDirectedPathFromTo⟩
  · rintro ⟨P, hP⟩
    have hchain := List.isChain_iff_getElem.mp hP.isDirectedPath.isChain
    have hlen_pos : 0 < P.length := hP.isDirectedPath.length_pos
    have hstep : ∀ i : Fin (P.length - 1),
        ∃ a : A, G.graph.src a = P[i.1]'(by omega) ∧ G.graph.tgt a = P[i.1 + 1]'(by omega) :=
      fun i ↦ (G.adjDigraph_adj _ _).mp (hchain i.1 (by omega))
    let arcs : List A := List.ofFn fun i : Fin (P.length - 1) ↦ Classical.choose (hstep i)
    refine ⟨{
      verts := P
      arcs := arcs
      length_verts := by simp [arcs]; omega
      nodup := hP.isDirectedPath.nodup
      head_eq := hP.head?_eq
      getLast_eq := hP.getLast?_eq
      arc_spec := fun i hi ↦ ?_ }⟩
    have hi' : i < P.length - 1 := by simpa [arcs] using hi
    have hget : arcs[i]'hi = Classical.choose (hstep ⟨i, hi'⟩) := by
      simp [arcs]
    rw [hget]
    exact Classical.choose_spec (hstep ⟨i, hi'⟩)

theorem reaches_iff_exists_isDirectedPathFromTo {G : WeightedDigraph V A} {u v : V} :
    G.Reaches u v ↔ ∃ P : List V, G.adjDigraph.IsDirectedPathFromTo P u v := by
  rw [reaches_iff, Digraph.reflTransGen_iff_exists_isDirectedPathFromTo]

theorem reaches_iff_nonempty_directedPath {G : WeightedDigraph V A} {u v : V} :
    G.Reaches u v ↔ Nonempty (G.DirectedPath u v) := by
  rw [reaches_iff_exists_isDirectedPathFromTo,
    nonempty_directedPath_iff_exists_isDirectedPathFromTo]

/-- A weighted digraph `G` is `d`-connected (unilateral) if for every pair of vertices `u, v`,
either `u ⇝ v` or `v ⇝ u`. -/
def IsDConnected (G : WeightedDigraph V A) : Prop :=
  G.adjDigraph.IsUnilateral

theorem isDConnected_def (G : WeightedDigraph V A) :
    G.IsDConnected = G.adjDigraph.IsUnilateral := by
  rw [IsDConnected]

@[simp] theorem isDConnected_iff {G : WeightedDigraph V A} :
    G.IsDConnected ↔ G.adjDigraph.IsUnilateral := by
  rw [IsDConnected]

theorem isDConnected_iff_forall_reaches {G : WeightedDigraph V A} :
    G.IsDConnected ↔ ∀ u v : V, G.Reaches u v ∨ G.Reaches v u := by
  simp only [isDConnected_iff, Digraph.isUnilateral_iff_forall_reflTransGen, reaches_iff]

theorem isDConnected_reverse_iff {G : WeightedDigraph V A} :
    G.reverse.IsDConnected ↔ G.IsDConnected := by
  simp only [isDConnected_iff, adjDigraph_reverse, Digraph.isUnilateral_reverse_iff]

/-- A weighted digraph `G` is strongly connected if `u ⇝ v` holds for all `u, v : V`. -/
def IsStronglyConnected (G : WeightedDigraph V A) : Prop :=
  G.adjDigraph.IsStronglyConnected

theorem isStronglyConnected_def (G : WeightedDigraph V A) :
    G.IsStronglyConnected = G.adjDigraph.IsStronglyConnected := by
  rw [IsStronglyConnected]

@[simp] theorem isStronglyConnected_iff {G : WeightedDigraph V A} :
    G.IsStronglyConnected ↔ G.adjDigraph.IsStronglyConnected := by
  rw [IsStronglyConnected]

theorem isStronglyConnected_iff_forall_reaches {G : WeightedDigraph V A} :
    G.IsStronglyConnected ↔ ∀ u v : V, G.Reaches u v := by
  simp only [isStronglyConnected_iff, Digraph.isStronglyConnected_iff_forall_reflTransGen,
    reaches_iff]

theorem isStronglyConnected_reverse_iff {G : WeightedDigraph V A} :
    G.reverse.IsStronglyConnected ↔ G.IsStronglyConnected := by
  simp only [isStronglyConnected_iff, adjDigraph_reverse, Digraph.isStronglyConnected_reverse_iff]

theorem IsStronglyConnected.isDConnected {G : WeightedDigraph V A} (h : G.IsStronglyConnected) :
    G.IsDConnected :=
  isDConnected_iff.mpr (isStronglyConnected_iff.mp h).isUnilateral

/-- Strongly connected components of `G`, reusing `Digraph.SCC`. -/
abbrev SCC (G : WeightedDigraph V A) : Type _ :=
  G.adjDigraph.SCC

/-- A digraph is strongly connected iff its type of strongly connected components is a
subsingleton. -/
theorem isStronglyConnected_iff_subsingleton_scc (G : WeightedDigraph V A) :
    G.IsStronglyConnected ↔ Subsingleton G.SCC := by
  rw [isStronglyConnected_iff_forall_reaches]
  constructor
  · intro h
    refine ⟨fun C₁ C₂ ↦ ?_⟩
    obtain ⟨u, rfl⟩ := G.adjDigraph.toSCC_surjective C₁
    obtain ⟨v, rfl⟩ := G.adjDigraph.toSCC_surjective C₂
    exact Digraph.toSCC_eq_iff.mpr ⟨reaches_iff.mp (h u v), reaches_iff.mp (h v u)⟩
  · intro h u v
    have heq : G.adjDigraph.toSCC u = G.adjDigraph.toSCC v := Subsingleton.elim _ _
    exact reaches_iff.mpr (Digraph.toSCC_eq_iff.mp heq).1

/-- A nonempty digraph is strongly connected iff it has a unique strongly connected component. -/
theorem isStronglyConnected_iff_unique_scc [Nonempty V] (G : WeightedDigraph V A) :
    G.IsStronglyConnected ↔ ∃! C : G.SCC, C.carrier = Set.univ := by
  rw [isStronglyConnected_iff_subsingleton_scc]
  constructor
  · intro hsub
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨G.adjDigraph.toSCC v₀, ?_, fun C _ ↦ Subsingleton.elim C _⟩
    ext v
    simp only [Digraph.SCC.mem_carrier, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  · rintro ⟨C, hC, _⟩
    refine ⟨fun C₁ C₂ ↦ ?_⟩
    obtain ⟨u, rfl⟩ := G.adjDigraph.toSCC_surjective C₁
    obtain ⟨v, rfl⟩ := G.adjDigraph.toSCC_surjective C₂
    have hu : G.adjDigraph.toSCC u = C := by
      have : u ∈ C.carrier := by rw [hC]; trivial
      exact Digraph.SCC.mem_carrier.mp this
    have hv : G.adjDigraph.toSCC v = C := by
      have : v ∈ C.carrier := by rw [hC]; trivial
      exact Digraph.SCC.mem_carrier.mp this
    exact hu.trans hv.symm

theorem scc_iUnion_carrier (G : WeightedDigraph V A) :
    (⋃ C : G.SCC, C.carrier) = Set.univ :=
  Digraph.SCC.iUnion_carrier G.adjDigraph

theorem scc_pairwise_disjoint_carrier (G : WeightedDigraph V A) :
    Pairwise (fun C₁ C₂ : G.SCC ↦ Disjoint C₁.carrier C₂.carrier) :=
  Digraph.SCC.pairwise_disjoint_carrier G.adjDigraph

theorem scc_isStronglyConnected_induce (G : WeightedDigraph V A) (C : G.SCC) :
    (G.induce C.carrier).IsStronglyConnected := by
  rw [isStronglyConnected_iff, adjDigraph_induce]
  exact Digraph.isStronglyConnected_induce_scc C

/-- Strongly connected component carriers are precisely the maximal nonempty strongly connected
induced vertex subsets. -/
theorem exists_scc_carrier_eq_iff {G : WeightedDigraph V A} {U : Set V} :
    (∃ C : G.SCC, C.carrier = U) ↔
      U.Nonempty ∧ (G.induce U).IsStronglyConnected ∧
        ∀ W : Set V, (G.induce W).IsStronglyConnected → U ⊆ W → W = U := by
  constructor
  · rintro ⟨C, rfl⟩
    refine ⟨C.carrier_nonempty, G.scc_isStronglyConnected_induce C, fun W hW hsub ↦ ?_⟩
    apply Set.Subset.antisymm _ hsub
    intro w hw
    obtain ⟨u, hu⟩ := C.carrier_nonempty
    have hwu : G.Reaches w u :=
      reaches_induce_imp (isStronglyConnected_iff_forall_reaches.mp hW ⟨w, hw⟩ ⟨u, hsub hu⟩)
    have huw : G.Reaches u w :=
      reaches_induce_imp (isStronglyConnected_iff_forall_reaches.mp hW ⟨u, hsub hu⟩ ⟨w, hw⟩)
    have heq : G.adjDigraph.toSCC w = G.adjDigraph.toSCC u :=
      Digraph.toSCC_eq_iff.mpr ⟨reaches_iff.mp hwu, reaches_iff.mp huw⟩
    rw [Digraph.SCC.mem_carrier, heq, ← Digraph.SCC.mem_carrier]
    exact hu
  · rintro ⟨⟨u, hu⟩, hsc, hmax⟩
    refine ⟨G.adjDigraph.toSCC u, ?_⟩
    have hsub : U ⊆ (G.adjDigraph.toSCC u).carrier := by
      intro w hw
      have hwu : G.Reaches w u :=
        reaches_induce_imp (isStronglyConnected_iff_forall_reaches.mp hsc ⟨w, hw⟩ ⟨u, hu⟩)
      have huw : G.Reaches u w :=
        reaches_induce_imp (isStronglyConnected_iff_forall_reaches.mp hsc ⟨u, hu⟩ ⟨w, hw⟩)
      exact Digraph.SCC.mem_carrier.mpr
        (Digraph.toSCC_eq_iff.mpr ⟨reaches_iff.mp hwu, reaches_iff.mp huw⟩)
    exact hmax _ (G.scc_isStronglyConnected_induce _) hsub

end ReachabilityAndSCC

/-! ### Chains and Maximal Chains -/

section Chains

/-- A chain in `G` is a vertex subset `U ⊆ V` pairwise comparable under `G.Reaches`. -/
def IsChain (G : WeightedDigraph V A) (U : Set V) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, G.Reaches u v ∨ G.Reaches v u

theorem isChain_def (G : WeightedDigraph V A) (U : Set V) :
    G.IsChain U = ∀ u ∈ U, ∀ v ∈ U, G.Reaches u v ∨ G.Reaches v u := by
  rw [IsChain]

@[simp] theorem isChain_iff {G : WeightedDigraph V A} {U : Set V} :
    G.IsChain U ↔ ∀ u ∈ U, ∀ v ∈ U, G.Reaches u v ∨ G.Reaches v u := by
  rw [IsChain]

theorem isChain_empty (G : WeightedDigraph V A) : G.IsChain ∅ := by
  simp

theorem isChain_singleton (G : WeightedDigraph V A) (v : V) : G.IsChain {v} := by
  simp [Relation.ReflTransGen.refl]

theorem IsChain.mono {G : WeightedDigraph V A} {U W : Set V} (hsub : U ⊆ W) (hW : G.IsChain W) :
    G.IsChain U :=
  isChain_iff.mpr fun u hu v hv ↦ isChain_iff.mp hW u (hsub hu) v (hsub hv)

theorem isChain_reverse_iff {G : WeightedDigraph V A} {U : Set V} :
    G.reverse.IsChain U ↔ G.IsChain U := by
  simp only [isChain_iff, reaches_reverse_iff, or_comm]

/-- A maximal chain in `G` is a chain with no proper chain superset. -/
def IsMaximalChain (G : WeightedDigraph V A) (U : Set V) : Prop :=
  G.IsChain U ∧ ∀ W : Set V, G.IsChain W → U ⊆ W → W = U

theorem isMaximalChain_def (G : WeightedDigraph V A) (U : Set V) :
    G.IsMaximalChain U = (G.IsChain U ∧ ∀ W : Set V, G.IsChain W → U ⊆ W → W = U) := by
  rw [IsMaximalChain]

@[simp] theorem isMaximalChain_iff {G : WeightedDigraph V A} {U : Set V} :
    G.IsMaximalChain U ↔ G.IsChain U ∧ ∀ W : Set V, G.IsChain W → U ⊆ W → W = U := by
  rw [IsMaximalChain]

theorem isMaximalChain_reverse_iff {G : WeightedDigraph V A} {U : Set V} :
    G.reverse.IsMaximalChain U ↔ G.IsMaximalChain U := by
  simp only [isMaximalChain_iff, isChain_reverse_iff]

theorem IsMaximalChain.nonempty [Nonempty V] {G : WeightedDigraph V A} {U : Set V}
    (hU : G.IsMaximalChain U) : U.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have heq : ({v₀} : Set V) = U :=
    (isMaximalChain_iff.mp hU).2 {v₀} (G.isChain_singleton v₀) (by simp [hemp])
  rw [hemp] at heq
  exact Set.singleton_ne_empty v₀ heq

/-- A lower bound of a chain `U` is a vertex `v ∈ U` reaching every vertex of `U`. -/
def IsChainLowerBound (G : WeightedDigraph V A) (U : Set V) (v : V) : Prop :=
  v ∈ U ∧ ∀ u ∈ U, G.Reaches v u

theorem isChainLowerBound_def (G : WeightedDigraph V A) (U : Set V) (v : V) :
    G.IsChainLowerBound U v = (v ∈ U ∧ ∀ u ∈ U, G.Reaches v u) := by
  rw [IsChainLowerBound]

@[simp] theorem isChainLowerBound_iff {G : WeightedDigraph V A} {U : Set V} {v : V} :
    G.IsChainLowerBound U v ↔ v ∈ U ∧ ∀ u ∈ U, G.Reaches v u := by
  rw [IsChainLowerBound]

/-- An upper bound of a chain `U` is a vertex `v ∈ U` reached from every vertex of `U`. -/
def IsChainUpperBound (G : WeightedDigraph V A) (U : Set V) (v : V) : Prop :=
  v ∈ U ∧ ∀ u ∈ U, G.Reaches u v

theorem isChainUpperBound_def (G : WeightedDigraph V A) (U : Set V) (v : V) :
    G.IsChainUpperBound U v = (v ∈ U ∧ ∀ u ∈ U, G.Reaches u v) := by
  rw [IsChainUpperBound]

@[simp] theorem isChainUpperBound_iff {G : WeightedDigraph V A} {U : Set V} {v : V} :
    G.IsChainUpperBound U v ↔ v ∈ U ∧ ∀ u ∈ U, G.Reaches u v := by
  rw [IsChainUpperBound]

theorem isChainLowerBound_reverse_iff {G : WeightedDigraph V A} {U : Set V} {v : V} :
    G.reverse.IsChainLowerBound U v ↔ G.IsChainUpperBound U v := by
  simp only [isChainLowerBound_iff, isChainUpperBound_iff, reaches_reverse_iff]

theorem isChainUpperBound_reverse_iff {G : WeightedDigraph V A} {U : Set V} {v : V} :
    G.reverse.IsChainUpperBound U v ↔ G.IsChainLowerBound U v := by
  simp only [isChainLowerBound_iff, isChainUpperBound_iff, reaches_reverse_iff]

/-- Every chain in `G` extends to a maximal chain (via Zorn's lemma). -/
theorem exists_maximal_chain_superset {G : WeightedDigraph V A} {U : Set V} (hU : G.IsChain U) :
    ∃ W : Set V, U ⊆ W ∧ G.IsMaximalChain W := by
  have hzorn : ∀ c ⊆ {W : Set V | G.IsChain W}, _root_.IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {W : Set V | G.IsChain W}, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hchain _
    refine ⟨⋃₀ c, isChain_iff.mpr fun u hu v hv ↦ ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    obtain ⟨A, hAc, huA⟩ := Set.mem_sUnion.mp hu
    obtain ⟨B, hBc, hvB⟩ := Set.mem_sUnion.mp hv
    rcases hchain.total hAc hBc with hAB | hBA
    · exact isChain_iff.mp (hc hBc) u (hAB huA) v hvB
    · exact isChain_iff.mp (hc hAc) u huA v (hBA hvB)
  obtain ⟨W, hUW, hmax⟩ := zorn_subset_nonempty {W : Set V | G.IsChain W} hzorn U hU
  refine ⟨W, hUW, isMaximalChain_iff.mpr ⟨hmax.prop, fun X hX hWX ↦ ?_⟩⟩
  exact Set.Subset.antisymm (hmax.le_of_ge hX hWX) hWX

/-- Every vertex belongs to at least one maximal chain. -/
theorem exists_maximal_chain_mem (G : WeightedDigraph V A) (v : V) :
    ∃ W : Set V, v ∈ W ∧ G.IsMaximalChain W := by
  obtain ⟨W, hsub, hmax⟩ := G.exists_maximal_chain_superset (G.isChain_singleton v)
  exact ⟨W, hsub rfl, hmax⟩

/-- A weighted digraph `G` is `d`-connected if and only if it has a unique maximal chain. -/
theorem isDConnected_iff_unique_maximal_chain (G : WeightedDigraph V A) :
    G.IsDConnected ↔ ∃! U : Set V, G.IsMaximalChain U := by
  rw [isDConnected_iff_forall_reaches]
  constructor
  · intro hd
    have huniv : G.IsChain Set.univ := isChain_iff.mpr fun u _ v _ ↦ hd u v
    refine ⟨Set.univ, isMaximalChain_iff.mpr ⟨huniv, fun W _ hsub ↦ Set.univ_subset_iff.mp hsub⟩,
      fun U hU ↦ ((isMaximalChain_iff.mp hU).2 Set.univ huniv (Set.subset_univ U)).symm⟩
  · rintro ⟨U, hU, huniq⟩ u v
    obtain ⟨Wu, huW, hmaxu⟩ := G.exists_maximal_chain_mem u
    obtain ⟨Wv, hvW, hmaxv⟩ := G.exists_maximal_chain_mem v
    have huU : u ∈ U := huniq Wu hmaxu ▸ huW
    have hvU : v ∈ U := huniq Wv hmaxv ▸ hvW
    exact isChain_iff.mp (isMaximalChain_iff.mp hU).1 u huU v hvU

private theorem mem_isMaximalChain_of_between_empty {G : WeightedDigraph V A} {U : Set V}
    (hU : G.IsMaximalChain U) {u v w : V} (hu : u ∈ U) (hv : v ∈ U)
    (huw : G.Reaches u w) (hwv : G.Reaches w v)
    (hno : ∀ x ∈ U, G.Reaches u x → G.Reaches x v → G.Reaches x u ∨ G.Reaches v x) :
    w ∈ U := by
  have hchain : G.IsChain (insert w U) := by
    rw [isChain_iff]
    have hcmp : ∀ y ∈ U, G.Reaches y w ∨ G.Reaches w y := by
      intro y hy
      by_cases hyu : G.Reaches y u
      · exact .inl (G.reaches_trans hyu huw)
      · have huy : G.Reaches u y :=
          ((isChain_iff.mp (isMaximalChain_iff.mp hU).1 y hy u hu).resolve_left hyu)
        by_cases hvy : G.Reaches v y
        · exact .inr (G.reaches_trans hwv hvy)
        · have hyv : G.Reaches y v :=
            ((isChain_iff.mp (isMaximalChain_iff.mp hU).1 y hy v hv).resolve_right hvy)
          rcases hno y hy huy hyv with h1 | h2
          · exact (hyu h1).elim
          · exact (hvy h2).elim
    rintro a (rfl | ha) b (rfl | hb)
    · exact .inl (G.reaches_refl _)
    · exact (hcmp b hb).symm
    · exact hcmp a ha
    · exact isChain_iff.mp (isMaximalChain_iff.mp hU).1 a ha b hb
  have heq : insert w U = U :=
    (isMaximalChain_iff.mp hU).2 (insert w U) hchain (Set.subset_insert w U)
  rw [← heq]
  exact Set.mem_insert w U

private theorem induce_reaches_of_between_empty {G : WeightedDigraph V A} {U : Set V}
    (hU : G.IsMaximalChain U) {u v : U}
    (hno : ∀ x ∈ U, G.Reaches u.1 x → G.Reaches x v.1 → G.Reaches x u.1 ∨ G.Reaches v.1 x)
    (huv : G.Reaches u.1 v.1) : (G.induce U).Reaches u v := by
  have haux : ∀ {b : V}, ReflTransGen G.adjDigraph.Adj u.1 b → G.Reaches b v.1 →
      ∃ hb : b ∈ U, (G.induce U).Reaches u ⟨b, hb⟩ := by
    intro b h
    induction h with
    | refl =>
      intro _
      exact ⟨u.2, (G.induce U).reaches_refl u⟩
    | @tail x y hux hxy ih =>
      intro hyv
      have hxv : G.Reaches x v.1 := G.reaches_trans (G.reaches_of_adj hxy) hyv
      obtain ⟨hx, hux'⟩ := ih hxv
      have huy : G.Reaches u.1 y := reaches_iff.mpr (.tail hux hxy)
      have hy : y ∈ U := mem_isMaximalChain_of_between_empty hU u.2 v.2 huy hyv hno
      refine ⟨hy, (G.induce U).reaches_trans hux' (reaches_of_adj ?_)⟩
      rw [adjDigraph_induce, Digraph.induce_adj]
      exact hxy
  obtain ⟨hv', hreach⟩ := haux (reaches_iff.mp huv) (G.reaches_refl v.1)
  exact hreach

/-- In a finite digraph, reachability inside the subdigraph induced by a maximal chain `U` agrees
with ambient reachability in `G`. -/
theorem induce_reaches_iff_of_isMaximalChain [Finite V] {G : WeightedDigraph V A} {U : Set V}
    (hU : G.IsMaximalChain U) (u v : U) :
    (G.induce U).Reaches u v ↔ G.Reaches u.1 v.1 := by
  classical
  refine ⟨reaches_induce_imp, fun huv ↦ ?_⟩
  have : Fintype V := Fintype.ofFinite V
  let between : U → U → Finset U := fun a b ↦
    Finset.univ.filter fun x : U ↦
      G.Reaches a.1 x.1 ∧ G.Reaches x.1 b.1 ∧ ¬ G.Reaches x.1 a.1 ∧ ¬ G.Reaches b.1 x.1
  have hmain : ∀ n : ℕ, ∀ a b : U, (between a b).card = n →
      G.Reaches a.1 b.1 → (G.induce U).Reaches a b := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b hcard hab
      by_cases hempty : (between a b).Nonempty
      · obtain ⟨x, hx⟩ := hempty
        have hx' := (Finset.mem_filter.mp hx).2
        have hlt_ax : (between a x).card < (between a b).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
          · have hy' := (Finset.mem_filter.mp hy).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy'.1, G.reaches_trans hy'.2.1 hx'.2.1,
              hy'.2.2.1, fun hby ↦ hx'.2.2.2 (G.reaches_trans hby hy'.2.1)⟩
          · have hxax : x ∈ between a x := heq ▸ hx
            exact (Finset.mem_filter.mp hxax).2.2.2.2 (G.reaches_refl x.1)
        have hlt_xb : (between x b).card < (between a b).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
          · have hy' := (Finset.mem_filter.mp hy).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, G.reaches_trans hx'.1 hy'.1, hy'.2.1,
              fun hya ↦ hx'.2.2.1 (G.reaches_trans hy'.1 hya), hy'.2.2.2⟩
          · have hxxb : x ∈ between x b := heq ▸ hx
            exact (Finset.mem_filter.mp hxxb).2.2.2.1 (G.reaches_refl x.1)
        exact (G.induce U).reaches_trans
          (ih (between a x).card (hcard ▸ hlt_ax) a x rfl hx'.1)
          (ih (between x b).card (hcard ▸ hlt_xb) x b rfl hx'.2.1)
      · rw [Finset.not_nonempty_iff_eq_empty] at hempty
        refine induce_reaches_of_between_empty hU (fun x hx hax hxb ↦ ?_) hab
        by_contra hnot
        push Not at hnot
        have hmem : (⟨x, hx⟩ : U) ∈ between a b :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax, hxb, hnot.1, hnot.2⟩
        simp [hempty] at hmem
  exact hmain (between u v).card u v rfl huv

/-- The subdigraph induced by a finite maximal chain is `d`-connected. -/
theorem isDConnected_induce_of_isMaximalChain [Finite V] {G : WeightedDigraph V A} {U : Set V}
    (hU : G.IsMaximalChain U) : (G.induce U).IsDConnected := by
  rw [isDConnected_iff_forall_reaches]
  intro u v
  simp only [induce_reaches_iff_of_isMaximalChain hU]
  exact isChain_iff.mp (isMaximalChain_iff.mp hU).1 u.1 u.2 v.1 v.2

end Chains

/-! ### Sources, Sinks, and Stream -/

section SourcesSinksStream

/-- A source `F ⊆ V` of `G` is the vertex set of an SCC with no incoming arcs from `Fᶜ`. -/
def IsSourceSCC (G : WeightedDigraph V A) (F : Set V) : Prop :=
  (∃ C : G.SCC, C.carrier = F) ∧ ∀ a : A, G.graph.tgt a ∈ F → G.graph.src a ∈ F

theorem isSourceSCC_def (G : WeightedDigraph V A) (F : Set V) :
    G.IsSourceSCC F =
      ((∃ C : G.SCC, C.carrier = F) ∧ ∀ a : A, G.graph.tgt a ∈ F → G.graph.src a ∈ F) := by
  rw [IsSourceSCC]

@[simp] theorem isSourceSCC_iff {G : WeightedDigraph V A} {F : Set V} :
    G.IsSourceSCC F ↔
      (∃ C : G.SCC, C.carrier = F) ∧ ∀ a : A, G.graph.tgt a ∈ F → G.graph.src a ∈ F := by
  rw [IsSourceSCC]

/-- A sink `S ⊆ V` of `G` is the vertex set of an SCC with no outgoing arcs into `Sᶜ`. -/
def IsSinkSCC (G : WeightedDigraph V A) (S : Set V) : Prop :=
  (∃ C : G.SCC, C.carrier = S) ∧ ∀ a : A, G.graph.src a ∈ S → G.graph.tgt a ∈ S

theorem isSinkSCC_def (G : WeightedDigraph V A) (S : Set V) :
    G.IsSinkSCC S =
      ((∃ C : G.SCC, C.carrier = S) ∧ ∀ a : A, G.graph.src a ∈ S → G.graph.tgt a ∈ S) := by
  rw [IsSinkSCC]

@[simp] theorem isSinkSCC_iff {G : WeightedDigraph V A} {S : Set V} :
    G.IsSinkSCC S ↔
      (∃ C : G.SCC, C.carrier = S) ∧ ∀ a : A, G.graph.src a ∈ S → G.graph.tgt a ∈ S := by
  rw [IsSinkSCC]

theorem isSourceSCC_iff_outArcs_empty [Fintype A] {G : WeightedDigraph V A} {F : Set V} :
    G.IsSourceSCC F ↔ (∃ C : G.SCC, C.carrier = F) ∧ G.outArcs F Fᶜ = ∅ := by
  rw [isSourceSCC_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [mem_outArcs, Set.mem_compl_iff, not_and, not_not]

theorem isSinkSCC_iff_inArcs_empty [Fintype A] {G : WeightedDigraph V A} {S : Set V} :
    G.IsSinkSCC S ↔ (∃ C : G.SCC, C.carrier = S) ∧ G.inArcs S Sᶜ = ∅ := by
  rw [isSinkSCC_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [mem_inArcs, Set.mem_compl_iff, not_and, not_not]

/-- Bridge between `WeightedDigraph.IsSinkSCC` and `Digraph.SCC.IsSink`. -/
theorem isSinkSCC_iff_exists_scc_isSink {G : WeightedDigraph V A} {S : Set V} :
    G.IsSinkSCC S ↔ ∃ C : G.SCC, C.IsSink ∧ C.carrier = S := by
  rw [isSinkSCC_iff]
  constructor
  · rintro ⟨⟨C, rfl⟩, hclosed⟩
    refine ⟨C, Digraph.SCC.isSink_iff_forall_adj.mpr fun u hu v huv ↦ ?_, rfl⟩
    obtain ⟨a, rfl, rfl⟩ := (G.adjDigraph_adj u v).mp huv
    exact hclosed a hu
  · rintro ⟨C, hsink, rfl⟩
    refine ⟨⟨C, rfl⟩, fun a ha ↦ ?_⟩
    exact hsink.mem_carrier_of_adj ha ((G.adjDigraph_adj _ _).mpr ⟨a, rfl, rfl⟩)

theorem isStronglyConnected_induce_reverse_iff {G : WeightedDigraph V A} {U : Set V} :
    (G.reverse.induce U).IsStronglyConnected ↔ (G.induce U).IsStronglyConnected := by
  have hstep : ∀ u v : U,
      (G.reverse.induce U).adjDigraph.Adj u v ↔ (G.induce U).adjDigraph.Adj v u := by
    intro u v
    simp [adjDigraph_induce, Digraph.induce_adj, adjDigraph_reverse]
  have hreach : ∀ u v : U, (G.reverse.induce U).Reaches u v ↔ (G.induce U).Reaches v u := by
    intro u v
    rw [reaches_iff, reaches_iff]
    constructor
    · intro h
      induction h with
      | refl => exact .refl
      | tail _ hxy ih => exact .head ((hstep _ _).mp hxy) ih
    · intro h
      induction h with
      | refl => exact .refl
      | tail _ hxy ih => exact .head ((hstep _ _).mpr hxy) ih
  simp only [isStronglyConnected_iff_forall_reaches]
  exact ⟨fun h u v ↦ (hreach v u).mp (h v u), fun h u v ↦ (hreach u v).mpr (h v u)⟩

/-- A vertex set `F` is a source of `G` iff it is a sink of the reversed digraph `G.reverse`. -/
theorem isSourceSCC_iff_reverse_isSinkSCC {G : WeightedDigraph V A} {F : Set V} :
    G.IsSourceSCC F ↔ G.reverse.IsSinkSCC F := by
  rw [isSourceSCC_iff, isSinkSCC_iff]
  refine and_congr ?_ (by simp only [reverse_src, reverse_tgt])
  simp only [exists_scc_carrier_eq_iff, isStronglyConnected_induce_reverse_iff]

theorem isSinkSCC_reverse_iff {G : WeightedDigraph V A} {S : Set V} :
    G.reverse.IsSinkSCC S ↔ G.IsSourceSCC S :=
  isSourceSCC_iff_reverse_isSinkSCC.symm

theorem isSourceSCC_reverse_iff {G : WeightedDigraph V A} {F : Set V} :
    G.reverse.IsSourceSCC F ↔ G.IsSinkSCC F := by
  rw [isSourceSCC_iff_reverse_isSinkSCC, reverse_reverse]

theorem IsSinkSCC.nonempty {G : WeightedDigraph V A} {S : Set V} (hS : G.IsSinkSCC S) :
    S.Nonempty := by
  obtain ⟨C, _, rfl⟩ := isSinkSCC_iff_exists_scc_isSink.mp hS
  exact C.carrier_nonempty

theorem IsSourceSCC.nonempty {G : WeightedDigraph V A} {F : Set V} (hF : G.IsSourceSCC F) :
    F.Nonempty :=
  (isSourceSCC_iff_reverse_isSinkSCC.mp hF).nonempty

theorem IsSinkSCC.reaches_mem {G : WeightedDigraph V A} {S : Set V} (hS : G.IsSinkSCC S)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) : G.Reaches u v := by
  obtain ⟨C, _, rfl⟩ := isSinkSCC_iff_exists_scc_isSink.mp hS
  exact reaches_iff.mpr (Digraph.SCC.reflTransGen_of_mem_carrier hu hv)

theorem IsSourceSCC.reaches_mem {G : WeightedDigraph V A} {F : Set V} (hF : G.IsSourceSCC F)
    {u v : V} (hu : u ∈ F) (hv : v ∈ F) : G.Reaches u v :=
  reaches_reverse_iff.mp ((isSourceSCC_iff_reverse_isSinkSCC.mp hF).reaches_mem hv hu)

theorem IsSinkSCC.mem_of_reaches {G : WeightedDigraph V A} {S : Set V} (hS : G.IsSinkSCC S)
    {u v : V} (hu : u ∈ S) (huv : G.Reaches u v) : v ∈ S := by
  obtain ⟨C, hsink, rfl⟩ := isSinkSCC_iff_exists_scc_isSink.mp hS
  exact hsink.mem_carrier_of_reflTransGen hu (reaches_iff.mp huv)

theorem IsSourceSCC.mem_of_reaches {G : WeightedDigraph V A} {F : Set V} (hF : G.IsSourceSCC F)
    {u v : V} (hv : v ∈ F) (huv : G.Reaches u v) : u ∈ F :=
  (isSourceSCC_iff_reverse_isSinkSCC.mp hF).mem_of_reaches hv (reaches_reverse_iff.mpr huv)

theorem IsSinkSCC.disjoint_of_ne {G : WeightedDigraph V A} {S₁ S₂ : Set V}
    (h₁ : G.IsSinkSCC S₁) (h₂ : G.IsSinkSCC S₂) (hne : S₁ ≠ S₂) : Disjoint S₁ S₂ := by
  obtain ⟨C₁, _, rfl⟩ := isSinkSCC_iff_exists_scc_isSink.mp h₁
  obtain ⟨C₂, _, rfl⟩ := isSinkSCC_iff_exists_scc_isSink.mp h₂
  exact Digraph.SCC.disjoint_carrier_of_ne fun heq ↦ hne (congrArg Digraph.SCC.carrier heq)

theorem IsSourceSCC.disjoint_of_ne {G : WeightedDigraph V A} {F₁ F₂ : Set V}
    (h₁ : G.IsSourceSCC F₁) (h₂ : G.IsSourceSCC F₂) (hne : F₁ ≠ F₂) : Disjoint F₁ F₂ := by
  obtain ⟨⟨C₁, rfl⟩, _⟩ := isSourceSCC_iff.mp h₁
  obtain ⟨⟨C₂, rfl⟩, _⟩ := isSourceSCC_iff.mp h₂
  exact Digraph.SCC.disjoint_carrier_of_ne fun heq ↦ hne (congrArg Digraph.SCC.carrier heq)

theorem IsSourceSCC.disjoint_isSinkSCC_of_ne {G : WeightedDigraph V A} {F S : Set V}
    (hF : G.IsSourceSCC F) (hS : G.IsSinkSCC S) (hne : F ≠ S) : Disjoint F S := by
  obtain ⟨⟨C₁, rfl⟩, _⟩ := isSourceSCC_iff.mp hF
  obtain ⟨⟨C₂, rfl⟩, _⟩ := isSinkSCC_iff.mp hS
  exact Digraph.SCC.disjoint_carrier_of_ne fun heq ↦ hne (congrArg Digraph.SCC.carrier heq)

/-- Union of all source SCCs of `G`. -/
def sourceUnion (G : WeightedDigraph V A) : Set V :=
  ⋃ F ∈ {F : Set V | G.IsSourceSCC F}, F

theorem sourceUnion_def (G : WeightedDigraph V A) :
    G.sourceUnion = ⋃ F ∈ {F : Set V | G.IsSourceSCC F}, F := by
  rw [sourceUnion]

@[simp] theorem mem_sourceUnion {G : WeightedDigraph V A} {v : V} :
    v ∈ G.sourceUnion ↔ ∃ F : Set V, G.IsSourceSCC F ∧ v ∈ F := by
  rw [sourceUnion]
  simp

/-- Union of all sink SCCs of `G`. -/
def sinkUnion (G : WeightedDigraph V A) : Set V :=
  ⋃ S ∈ {S : Set V | G.IsSinkSCC S}, S

theorem sinkUnion_def (G : WeightedDigraph V A) :
    G.sinkUnion = ⋃ S ∈ {S : Set V | G.IsSinkSCC S}, S := by
  rw [sinkUnion]

@[simp] theorem mem_sinkUnion {G : WeightedDigraph V A} {v : V} :
    v ∈ G.sinkUnion ↔ ∃ S : Set V, G.IsSinkSCC S ∧ v ∈ S := by
  rw [sinkUnion]
  simp

@[simp] theorem sourceUnion_reverse (G : WeightedDigraph V A) :
    G.reverse.sourceUnion = G.sinkUnion := by
  ext v
  simp only [mem_sourceUnion, mem_sinkUnion, isSourceSCC_reverse_iff]

@[simp] theorem sinkUnion_reverse (G : WeightedDigraph V A) :
    G.reverse.sinkUnion = G.sourceUnion := by
  ext v
  simp only [mem_sinkUnion, mem_sourceUnion, isSinkSCC_reverse_iff]

/-- The stream `T` of `G`: vertices belonging to neither a source nor a sink of `G`. -/
def stream (G : WeightedDigraph V A) : Set V :=
  {v : V | (∀ F : Set V, G.IsSourceSCC F → v ∉ F) ∧ (∀ S : Set V, G.IsSinkSCC S → v ∉ S)}

theorem stream_def (G : WeightedDigraph V A) :
    G.stream =
      {v : V | (∀ F : Set V, G.IsSourceSCC F → v ∉ F) ∧ (∀ S : Set V, G.IsSinkSCC S → v ∉ S)} := by
  rw [stream]

@[simp] theorem mem_stream {G : WeightedDigraph V A} {v : V} :
    v ∈ G.stream ↔
      (∀ F : Set V, G.IsSourceSCC F → v ∉ F) ∧ (∀ S : Set V, G.IsSinkSCC S → v ∉ S) := by
  rw [stream]
  exact .rfl

@[simp] theorem stream_reverse (G : WeightedDigraph V A) :
    G.reverse.stream = G.stream := by
  ext v
  simp only [mem_stream, isSourceSCC_reverse_iff, isSinkSCC_reverse_iff, and_comm]

/-- A symmetric (unoriented) weakly connected weighted digraph is strongly connected. -/
theorem isStronglyConnected_of_isSymmetric_connected {G : WeightedDigraph V A}
    (hsymm : G.adjDigraph.IsSymmetric)
    (hconn : G.adjDigraph.toSimpleGraphInclusive.Connected) : G.IsStronglyConnected := by
  rw [isStronglyConnected_iff_forall_reaches]
  intro u v
  obtain ⟨w⟩ := hconn u v
  rw [reaches_iff]
  induction w with
  | nil => exact .refl
  | @cons a b c hab _ ih =>
    have hadj : G.adjDigraph.Adj a b := by
      rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hab
      rcases hab with ⟨_, h1 | h2⟩
      · exact h1
      · exact hsymm h2
    exact .head hadj ih

/-- Remark after Definition `def:sink_source`: a symmetric weakly connected digraph has a unique
SCC equal to `Set.univ`, which is both a source and a sink, and its stream is empty. -/
theorem symmetric_connected_source_sink_stream {G : WeightedDigraph V A}
    (hsymm : G.adjDigraph.IsSymmetric)
    (hconn : G.adjDigraph.toSimpleGraphInclusive.Connected) :
    (∃! C : G.SCC, C.carrier = Set.univ) ∧
      G.IsSourceSCC Set.univ ∧ G.IsSinkSCC Set.univ ∧ G.stream = ∅ := by
  have : Nonempty V := hconn.nonempty
  have hsc : G.IsStronglyConnected := isStronglyConnected_of_isSymmetric_connected hsymm hconn
  have huniq : ∃! C : G.SCC, C.carrier = Set.univ :=
    (G.isStronglyConnected_iff_unique_scc).mp hsc
  have ⟨C, hC, _⟩ := huniq
  have hsrc : G.IsSourceSCC Set.univ := isSourceSCC_iff.mpr ⟨⟨C, hC⟩, fun _ _ ↦ Set.mem_univ _⟩
  have hsnk : G.IsSinkSCC Set.univ := isSinkSCC_iff.mpr ⟨⟨C, hC⟩, fun _ _ ↦ Set.mem_univ _⟩
  refine ⟨huniq, hsrc, hsnk, ?_⟩
  ext v
  simp only [mem_stream, Set.mem_empty_iff_false, iff_false, not_and, not_forall, not_not]
  intro hF
  exact (hF Set.univ hsrc (Set.mem_univ v)).elim

/-- Proposition `prop:ss_mp` (ii, sink part): every vertex in a sink of the subdigraph induced by a
finite maximal chain `U` is an upper bound of `U`. -/
theorem isChainUpperBound_of_mem_induce_isSinkSCC [Finite V] {G : WeightedDigraph V A} {U : Set V}
    (hU : G.IsMaximalChain U) {S : Set U} (hS : (G.induce U).IsSinkSCC S) {v : U} (hv : v ∈ S) :
    G.IsChainUpperBound U v.1 := by
  refine isChainUpperBound_iff.mpr ⟨v.2, fun u hu ↦ ?_⟩
  rcases isChain_iff.mp (isMaximalChain_iff.mp hU).1 u hu v.1 v.2 with huv | hvu
  · exact huv
  · have hvu' : (G.induce U).Reaches v ⟨u, hu⟩ :=
      (induce_reaches_iff_of_isMaximalChain hU v ⟨u, hu⟩).mpr hvu
    have huS : (⟨u, hu⟩ : U) ∈ S := hS.mem_of_reaches hv hvu'
    exact reaches_induce_imp (hS.reaches_mem huS hv)

/-- Proposition `prop:ss_mp` (ii, source part): every vertex in a source of the subdigraph induced
by a finite maximal chain `U` is a lower bound of `U`. -/
theorem isChainLowerBound_of_mem_induce_isSourceSCC [Finite V] {G : WeightedDigraph V A} {U : Set V}
    (hU : G.IsMaximalChain U) {F : Set U} (hF : (G.induce U).IsSourceSCC F) {v : U} (hv : v ∈ F) :
    G.IsChainLowerBound U v.1 := by
  refine isChainLowerBound_iff.mpr ⟨v.2, fun u hu ↦ ?_⟩
  rcases isChain_iff.mp (isMaximalChain_iff.mp hU).1 v.1 v.2 u hu with hvu | huv
  · exact hvu
  · have huv' : (G.induce U).Reaches ⟨u, hu⟩ v :=
      (induce_reaches_iff_of_isMaximalChain hU ⟨u, hu⟩ v).mpr huv
    have huF : (⟨u, hu⟩ : U) ∈ F := hF.mem_of_reaches hv huv'
    exact reaches_induce_imp (hF.reaches_mem hv huF)

/-- Proposition `prop:ss_mp` (i, sink part): the subdigraph induced by a maximal chain of a finite
nonempty digraph has a unique sink. -/
theorem existsUnique_sink_induce_of_isMaximalChain [Finite V] [Nonempty V]
    {G : WeightedDigraph V A} {U : Set V} (hU : G.IsMaximalChain U) :
    ∃! S : Set U, (G.induce U).IsSinkSCC S := by
  obtain ⟨u₀, hu₀⟩ := hU.nonempty
  obtain ⟨C, hCsink, _⟩ :=
    Digraph.exists_isSink_le (G.induce U).adjDigraph ((G.induce U).adjDigraph.toSCC ⟨u₀, hu₀⟩)
  refine ⟨C.carrier, isSinkSCC_iff_exists_scc_isSink.mpr ⟨C, hCsink, rfl⟩, fun S hS ↦ ?_⟩
  by_contra hne
  have hdisj : Disjoint S C.carrier :=
    hS.disjoint_of_ne (isSinkSCC_iff_exists_scc_isSink.mpr ⟨C, hCsink, rfl⟩) hne
  obtain ⟨s, hs⟩ := hS.nonempty
  obtain ⟨c, hc⟩ := C.carrier_nonempty
  have hsc : G.Reaches s.1 c.1 :=
    (isChainUpperBound_iff.mp
      (isChainUpperBound_of_mem_induce_isSinkSCC hU
        (isSinkSCC_iff_exists_scc_isSink.mpr ⟨C, hCsink, rfl⟩) hc)).2 s.1 s.2
  have hcS : c ∈ S :=
    hS.mem_of_reaches hs ((induce_reaches_iff_of_isMaximalChain hU s c).mpr hsc)
  exact Set.disjoint_left.mp hdisj hcS hc

/-- Proposition `prop:ss_mp` (i, source part): the subdigraph induced by a maximal chain of a
finite nonempty digraph has a unique source. -/
theorem existsUnique_source_induce_of_isMaximalChain [Finite V] [Nonempty V]
    {G : WeightedDigraph V A} {U : Set V} (hU : G.IsMaximalChain U) :
    ∃! F : Set U, (G.induce U).IsSourceSCC F := by
  obtain ⟨u₀, hu₀⟩ := hU.nonempty
  obtain ⟨C, hCsink, _⟩ :=
    Digraph.exists_isSink_le (G.induce U).reverse.adjDigraph
      ((G.induce U).reverse.adjDigraph.toSCC ⟨u₀, hu₀⟩)
  have hF₀ : (G.induce U).IsSourceSCC C.carrier :=
    isSourceSCC_iff_reverse_isSinkSCC.mpr (isSinkSCC_iff_exists_scc_isSink.mpr ⟨C, hCsink, rfl⟩)
  refine ⟨C.carrier, hF₀, fun F hF ↦ ?_⟩
  by_contra hne
  have hdisj : Disjoint F C.carrier := hF.disjoint_of_ne hF₀ hne
  obtain ⟨f, hf⟩ := hF.nonempty
  obtain ⟨c, hc⟩ := C.carrier_nonempty
  have hcf : G.Reaches c.1 f.1 :=
    (isChainLowerBound_iff.mp (isChainLowerBound_of_mem_induce_isSourceSCC hU hF₀ hc)).2 f.1 f.2
  have hcF : c ∈ F :=
    hF.mem_of_reaches hf ((induce_reaches_iff_of_isMaximalChain hU c f).mpr hcf)
  exact Set.disjoint_left.mp hdisj hcF hc

/-- In a finite digraph, every vertex can reach some sink SCC. -/
theorem exists_sink_reached_from_vertex [Finite V] (G : WeightedDigraph V A) (v : V) :
    ∃ S : Set V, G.IsSinkSCC S ∧ ∃ s ∈ S, G.Reaches v s := by
  obtain ⟨C, hCsink, hle⟩ := Digraph.exists_isSink_le G.adjDigraph (G.adjDigraph.toSCC v)
  obtain ⟨s, hs⟩ := C.carrier_nonempty
  have hvs : G.Reaches v s := by
    rw [reaches_iff, ← Digraph.toSCC_le_iff, Digraph.SCC.mem_carrier.mp hs]
    exact hle
  exact ⟨C.carrier, isSinkSCC_iff_exists_scc_isSink.mpr ⟨C, hCsink, rfl⟩, s, hs, hvs⟩

/-- In a finite digraph, every vertex is reached from some source SCC. -/
theorem exists_source_reaches_vertex [Finite V] (G : WeightedDigraph V A) (v : V) :
    ∃ F : Set V, G.IsSourceSCC F ∧ ∃ f ∈ F, G.Reaches f v := by
  obtain ⟨F, hF, f, hf, hvf⟩ := G.reverse.exists_sink_reached_from_vertex v
  exact ⟨F, isSinkSCC_reverse_iff.mp hF, f, hf, reaches_reverse_iff.mp hvf⟩

/-- Proposition `prop:ss_existence`: every finite nonempty weighted digraph has at least one source
and one sink connected by a directed path. -/
theorem exists_connected_source_sink [Finite V] [Nonempty V] (G : WeightedDigraph V A) :
    ∃ F S : Set V, G.IsSourceSCC F ∧ G.IsSinkSCC S ∧ ∃ f ∈ F, ∃ s ∈ S, G.Reaches f s := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨F, hF, f, hf, hfv⟩ := G.exists_source_reaches_vertex v₀
  obtain ⟨S, hS, s, hs, hvs⟩ := G.exists_sink_reached_from_vertex v₀
  exact ⟨F, S, hF, hS, f, hf, s, hs, G.reaches_trans hfv hvs⟩

theorem exists_sink_reached_from_source [Finite V] {G : WeightedDigraph V A} {F : Set V}
    (hF : G.IsSourceSCC F) :
    ∃ S : Set V, G.IsSinkSCC S ∧ ∃ f ∈ F, ∃ s ∈ S, G.Reaches f s := by
  obtain ⟨f, hf⟩ := hF.nonempty
  obtain ⟨S, hS, s, hs, hfs⟩ := G.exists_sink_reached_from_vertex f
  exact ⟨S, hS, f, hf, s, hs, hfs⟩

theorem exists_source_reaches_sink [Finite V] {G : WeightedDigraph V A} {S : Set V}
    (hS : G.IsSinkSCC S) :
    ∃ F : Set V, G.IsSourceSCC F ∧ ∃ f ∈ F, ∃ s ∈ S, G.Reaches f s := by
  obtain ⟨s, hs⟩ := hS.nonempty
  obtain ⟨F, hF, f, hf, hfs⟩ := G.exists_source_reaches_vertex s
  exact ⟨F, hF, f, hf, s, hs, hfs⟩

end SourcesSinksStream

/-! ### Directed Components, Disjoint Decomposition, and `d`-Connectedness -/

section DirectedComponents

/-- Predicate expressing that `(F, S)` is a source–sink pair connected by a directed path. -/
def AreConnectedSourceSink (G : WeightedDigraph V A) (F S : Set V) : Prop :=
  G.IsSourceSCC F ∧ G.IsSinkSCC S ∧ ∃ f ∈ F, ∃ s ∈ S, G.Reaches f s

theorem areConnectedSourceSink_def (G : WeightedDigraph V A) (F S : Set V) :
    G.AreConnectedSourceSink F S =
      (G.IsSourceSCC F ∧ G.IsSinkSCC S ∧ ∃ f ∈ F, ∃ s ∈ S, G.Reaches f s) := by
  rw [AreConnectedSourceSink]

@[simp] theorem areConnectedSourceSink_iff {G : WeightedDigraph V A} {F S : Set V} :
    G.AreConnectedSourceSink F S ↔
      G.IsSourceSCC F ∧ G.IsSinkSCC S ∧ ∃ f ∈ F, ∃ s ∈ S, G.Reaches f s := by
  rw [AreConnectedSourceSink]

theorem AreConnectedSourceSink.forall_reaches {G : WeightedDigraph V A} {F S : Set V}
    (h : G.AreConnectedSourceSink F S) {f s : V} (hf : f ∈ F) (hs : s ∈ S) : G.Reaches f s := by
  obtain ⟨hF, hS, f₀, hf₀, s₀, hs₀, h0⟩ := areConnectedSourceSink_iff.mp h
  exact G.reaches_trans (hF.reaches_mem hf hf₀) (G.reaches_trans h0 (hS.reaches_mem hs₀ hs))

/-- Vertices of the directed component of `(F, S)` via simple directed paths: vertices lying on
at least one simple directed path from some `f ∈ F`
to some `s ∈ S`. -/
def dirComponentVerts (G : WeightedDigraph V A) (F S : Set V) : Set V :=
  {v : V | ∃ f ∈ F, ∃ s ∈ S, ∃ P : List V,
    G.adjDigraph.IsDirectedPathFromTo P f s ∧ v ∈ P}

theorem dirComponentVerts_def (G : WeightedDigraph V A) (F S : Set V) :
    G.dirComponentVerts F S =
      {v : V | ∃ f ∈ F, ∃ s ∈ S, ∃ P : List V,
        G.adjDigraph.IsDirectedPathFromTo P f s ∧ v ∈ P} := by
  rw [dirComponentVerts]

@[simp] theorem mem_dirComponentVerts {G : WeightedDigraph V A} {F S : Set V} {v : V} :
    v ∈ G.dirComponentVerts F S ↔
      ∃ f ∈ F, ∃ s ∈ S, ∃ P : List V,
        G.adjDigraph.IsDirectedPathFromTo P f s ∧ v ∈ P := by
  rw [dirComponentVerts]
  exact .rfl

/-- Directed component subdigraph induced by `G.dirComponentVerts F S`. -/
abbrev dirComponent (G : WeightedDigraph V A) (F S : Set V) :=
  G.induce (G.dirComponentVerts F S)

/-- Vertices lying on at least one directed walk from `F` to `S`, i.e. `{v | ∃ f ∈ F, ∃ s ∈ S,
f ⇝ v ∧ v ⇝ s}`. -/
def dirComponentWalkVerts (G : WeightedDigraph V A) (F S : Set V) : Set V :=
  {v : V | ∃ f ∈ F, ∃ s ∈ S, G.Reaches f v ∧ G.Reaches v s}

theorem dirComponentWalkVerts_def (G : WeightedDigraph V A) (F S : Set V) :
    G.dirComponentWalkVerts F S =
      {v : V | ∃ f ∈ F, ∃ s ∈ S, G.Reaches f v ∧ G.Reaches v s} := by
  rw [dirComponentWalkVerts]

@[simp] theorem mem_dirComponentWalkVerts {G : WeightedDigraph V A} {F S : Set V} {v : V} :
    v ∈ G.dirComponentWalkVerts F S ↔ ∃ f ∈ F, ∃ s ∈ S, G.Reaches f v ∧ G.Reaches v s := by
  rw [dirComponentWalkVerts]
  exact .rfl

private theorem reaches_of_mem_isDirectedPathFromTo {G : WeightedDigraph V A} {P : List V}
    {u v w : V} (hP : G.adjDigraph.IsDirectedPathFromTo P u v) (hw : w ∈ P) :
    G.Reaches u w ∧ G.Reaches w v := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  constructor
  · rw [reaches_iff_exists_isDirectedPathFromTo]
    refine ⟨P.take (k + 1), Digraph.isDirectedPathFromTo_iff.mpr
      ⟨hP.isDirectedPath.take (by omega), ?_, ?_⟩⟩
    · rw [List.head?_take]
      simpa using hP.head?_eq
    · rw [List.getLast?_eq_some_getLast (hP.isDirectedPath.take (by omega)).ne_nil]
      congr 1
      rw [List.getLast_eq_getElem]
      have hlen : (P.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
      simp [hlen]
  · rw [reaches_iff_exists_isDirectedPathFromTo]
    refine ⟨P.drop k, Digraph.isDirectedPathFromTo_iff.mpr
      ⟨hP.isDirectedPath.drop hk, ?_, ?_⟩⟩
    · rw [List.head?_drop]
      simp [hk]
    · rw [List.getLast?_drop]
      simpa [show ¬ P.length ≤ k by omega] using hP.getLast?_eq

theorem dirComponentVerts_subset_dirComponentWalkVerts (G : WeightedDigraph V A) (F S : Set V) :
    G.dirComponentVerts F S ⊆ G.dirComponentWalkVerts F S := by
  intro v hv
  obtain ⟨f, hf, s, hs, P, hP, hvP⟩ := mem_dirComponentVerts.mp hv
  obtain ⟨hfv, hvs⟩ := reaches_of_mem_isDirectedPathFromTo hP hvP
  exact mem_dirComponentWalkVerts.mpr ⟨f, hf, s, hs, hfv, hvs⟩

theorem source_subset_dirComponentVerts {G : WeightedDigraph V A} {F S : Set V}
    (h : G.AreConnectedSourceSink F S) : F ⊆ G.dirComponentVerts F S := by
  intro f hf
  obtain ⟨_, hS, _, _, s, hs, _⟩ := areConnectedSourceSink_iff.mp h
  obtain ⟨P, hP⟩ := reaches_iff_exists_isDirectedPathFromTo.mp (h.forall_reaches hf hs)
  exact mem_dirComponentVerts.mpr ⟨f, hf, s, hs, P, hP, List.mem_of_head? hP.head?_eq⟩

theorem sink_subset_dirComponentVerts {G : WeightedDigraph V A} {F S : Set V}
    (h : G.AreConnectedSourceSink F S) : S ⊆ G.dirComponentVerts F S := by
  intro s hs
  obtain ⟨hF, _, f, hf, _, _, _⟩ := areConnectedSourceSink_iff.mp h
  obtain ⟨P, hP⟩ := reaches_iff_exists_isDirectedPathFromTo.mp (h.forall_reaches hf hs)
  exact mem_dirComponentVerts.mpr ⟨f, hf, s, hs, P, hP, List.mem_of_getLast? hP.getLast?_eq⟩

theorem disjoint_source_dirComponentWalkVerts_of_ne {G : WeightedDigraph V A}
    {F₁ F₂ S₂ : Set V} (h₁ : G.IsSourceSCC F₁) (h₂ : G.AreConnectedSourceSink F₂ S₂)
    (hne : F₁ ≠ F₂) : Disjoint F₁ (G.dirComponentWalkVerts F₂ S₂) := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨f₂, hf₂, _, _, hf₂v, _⟩ := mem_dirComponentWalkVerts.mp hv₂
  have hf₂₁ : f₂ ∈ F₁ := h₁.mem_of_reaches hv₁ hf₂v
  exact Set.disjoint_left.mp (h₁.disjoint_of_ne (areConnectedSourceSink_iff.mp h₂).1 hne) hf₂₁ hf₂

theorem disjoint_sink_dirComponentWalkVerts_of_ne {G : WeightedDigraph V A}
    {S₁ F₂ S₂ : Set V} (h₁ : G.IsSinkSCC S₁) (h₂ : G.AreConnectedSourceSink F₂ S₂)
    (hne : S₁ ≠ S₂) : Disjoint S₁ (G.dirComponentWalkVerts F₂ S₂) := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨_, _, s₂, hs₂, _, hvs₂⟩ := mem_dirComponentWalkVerts.mp hv₂
  have hs₂₁ : s₂ ∈ S₁ := h₁.mem_of_reaches hv₁ hvs₂
  exact Set.disjoint_left.mp (h₁.disjoint_of_ne (areConnectedSourceSink_iff.mp h₂).2.1 hne) hs₂₁ hs₂

/-- Connected source–sink pairs are uniquely determined by their simple-path directed component
vertex set. -/
theorem eq_of_dirComponentVerts_eq {G : WeightedDigraph V A} {F₁ S₁ F₂ S₂ : Set V}
    (h₁ : G.AreConnectedSourceSink F₁ S₁) (h₂ : G.AreConnectedSourceSink F₂ S₂)
    (heq : G.dirComponentVerts F₁ S₁ = G.dirComponentVerts F₂ S₂) : F₁ = F₂ ∧ S₁ = S₂ := by
  constructor
  · by_contra hne
    obtain ⟨f₁, hf₁⟩ := (areConnectedSourceSink_iff.mp h₁).1.nonempty
    have hmem : f₁ ∈ G.dirComponentWalkVerts F₂ S₂ :=
      G.dirComponentVerts_subset_dirComponentWalkVerts F₂ S₂
        (heq ▸ G.source_subset_dirComponentVerts h₁ hf₁)
    exact Set.disjoint_left.mp
      (disjoint_source_dirComponentWalkVerts_of_ne (areConnectedSourceSink_iff.mp h₁).1 h₂ hne)
      hf₁ hmem
  · by_contra hne
    obtain ⟨s₁, hs₁⟩ := (areConnectedSourceSink_iff.mp h₁).2.1.nonempty
    have hmem : s₁ ∈ G.dirComponentWalkVerts F₂ S₂ :=
      G.dirComponentVerts_subset_dirComponentWalkVerts F₂ S₂
        (heq ▸ G.sink_subset_dirComponentVerts h₁ hs₁)
    exact Set.disjoint_left.mp
      (disjoint_sink_dirComponentWalkVerts_of_ne (areConnectedSourceSink_iff.mp h₁).2.1 h₂ hne)
      hs₁ hmem

/-- Remark `rem:dir_com` (i) for directed walks: every vertex of a finite digraph lies in at least
one walk-based directed component. -/
theorem iUnion_dirComponentWalkVerts [Finite V] (G : WeightedDigraph V A) :
    (⋃ p : {p : Set V × Set V // G.AreConnectedSourceSink p.1 p.2},
      G.dirComponentWalkVerts p.1.1 p.1.2) = Set.univ := by
  ext v
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨F, hF, f, hf, hfv⟩ := G.exists_source_reaches_vertex v
  obtain ⟨S, hS, s, hs, hvs⟩ := G.exists_sink_reached_from_vertex v
  refine ⟨⟨(F, S), areConnectedSourceSink_iff.mpr ⟨hF, hS, f, hf, s, hs, G.reaches_trans hfv hvs⟩⟩,
    mem_dirComponentWalkVerts.mpr ⟨f, hf, s, hs, hfv, hvs⟩⟩

/-- Remark `rem:dir_com` (i) for arcs: every arc of a finite digraph has both endpoints in some
walk-based directed component. -/
theorem exists_dirComponentWalkVerts_of_arc [Finite V] (G : WeightedDigraph V A) (a : A) :
    ∃ F S : Set V, G.AreConnectedSourceSink F S ∧
      G.graph.src a ∈ G.dirComponentWalkVerts F S ∧
        G.graph.tgt a ∈ G.dirComponentWalkVerts F S := by
  obtain ⟨F, hF, f, hf, hfsrc⟩ := G.exists_source_reaches_vertex (G.graph.src a)
  obtain ⟨S, hS, s, hs, htgts⟩ := G.exists_sink_reached_from_vertex (G.graph.tgt a)
  have harc : G.Reaches (G.graph.src a) (G.graph.tgt a) := G.reaches_of_arc a rfl rfl
  refine ⟨F, S, areConnectedSourceSink_iff.mpr
      ⟨hF, hS, f, hf, s, hs, G.reaches_trans hfsrc (G.reaches_trans harc htgts)⟩,
    mem_dirComponentWalkVerts.mpr ⟨f, hf, s, hs, hfsrc, G.reaches_trans harc htgts⟩,
    mem_dirComponentWalkVerts.mpr ⟨f, hf, s, hs, G.reaches_trans hfsrc harc, htgts⟩⟩

/-- Remark `rem:dir_com` (i) cardinality bound `f ≤ c`: the number of sources does not exceed the
number of connected source–sink pairs (directed components). -/
theorem ncard_sources_le_ncard_connectedSourceSink [Finite V] (G : WeightedDigraph V A) :
    {F : Set V | G.IsSourceSCC F}.ncard ≤
      {p : Set V × Set V | G.AreConnectedSourceSink p.1 p.2}.ncard := by
  have hsub : {F : Set V | G.IsSourceSCC F} ⊆
      Prod.fst '' {p : Set V × Set V | G.AreConnectedSourceSink p.1 p.2} := by
    intro F hF
    obtain ⟨S, hS, f, hf, s, hs, hfs⟩ := G.exists_sink_reached_from_source hF
    exact ⟨(F, S), areConnectedSourceSink_iff.mpr ⟨hF, hS, f, hf, s, hs, hfs⟩, rfl⟩
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

/-- Remark `rem:dir_com` (i) cardinality bound `s ≤ c`: the number of sinks does not exceed the
number of connected source–sink pairs (directed components). -/
theorem ncard_sinks_le_ncard_connectedSourceSink [Finite V] (G : WeightedDigraph V A) :
    {S : Set V | G.IsSinkSCC S}.ncard ≤
      {p : Set V × Set V | G.AreConnectedSourceSink p.1 p.2}.ncard := by
  have hsub : {S : Set V | G.IsSinkSCC S} ⊆
      Prod.snd '' {p : Set V × Set V | G.AreConnectedSourceSink p.1 p.2} := by
    intro S hS
    obtain ⟨F, hF, f, hf, s, hs, hfs⟩ := G.exists_source_reaches_sink hS
    exact ⟨(F, S), areConnectedSourceSink_iff.mpr ⟨hF, hS, f, hf, s, hs, hfs⟩, rfl⟩
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

/-- Remark `rem:dir_com` (ii): if no source coincides with a sink, then
`V` decomposes as the pairwise disjoint union of sinks, sources, and the stream. -/
theorem vertex_partition_source_sink_stream (G : WeightedDigraph V A)
    (hdisj : ∀ F S : Set V, G.IsSourceSCC F → G.IsSinkSCC S → F ≠ S) :
    G.sinkUnion ∪ G.sourceUnion ∪ G.stream = Set.univ ∧
      Disjoint G.sinkUnion G.sourceUnion ∧
      Disjoint G.sinkUnion G.stream ∧
      Disjoint G.sourceUnion G.stream := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_union, mem_sinkUnion, mem_sourceUnion, mem_stream, Set.mem_univ, iff_true]
    by_cases hS : ∃ S : Set V, G.IsSinkSCC S ∧ v ∈ S
    · exact .inl (.inl hS)
    · by_cases hF : ∃ F : Set V, G.IsSourceSCC F ∧ v ∈ F
      · exact .inl (.inr hF)
      · exact .inr ⟨fun F hF' hvF ↦ hF ⟨F, hF', hvF⟩, fun S hS' hvS ↦ hS ⟨S, hS', hvS⟩⟩
  · rw [Set.disjoint_left]
    intro v hvS hvF
    obtain ⟨S, hS, hvS⟩ := mem_sinkUnion.mp hvS
    obtain ⟨F, hF, hvF⟩ := mem_sourceUnion.mp hvF
    exact Set.disjoint_left.mp (hF.disjoint_isSinkSCC_of_ne hS (hdisj F S hF hS)) hvF hvS
  · rw [Set.disjoint_left]
    intro v hvS hvT
    obtain ⟨S, hS, hvS⟩ := mem_sinkUnion.mp hvS
    exact (mem_stream.mp hvT).2 S hS hvS
  · rw [Set.disjoint_left]
    intro v hvF hvT
    obtain ⟨F, hF, hvF⟩ := mem_sourceUnion.mp hvF
    exact (mem_stream.mp hvT).1 F hF hvF

/-- Under the disjointness hypothesis of `\label{rer_com:decom}`, the complement of all sources is
the disjoint union of the stream and all sinks. -/
theorem compl_sourceUnion_eq_of_disjoint (G : WeightedDigraph V A)
    (hdisj : ∀ F S : Set V, G.IsSourceSCC F → G.IsSinkSCC S → F ≠ S) :
    G.sourceUnionᶜ = G.stream ∪ G.sinkUnion := by
  obtain ⟨hcov, hSF, _, hFT⟩ := G.vertex_partition_source_sink_stream hdisj
  ext v
  simp only [Set.mem_compl_iff, Set.mem_union]
  constructor
  · intro hvF
    have hv : v ∈ G.sinkUnion ∪ G.sourceUnion ∪ G.stream := by rw [hcov]; trivial
    rcases hv with (hvS | hvF') | hvT
    · exact .inr hvS
    · exact (hvF hvF').elim
    · exact .inl hvT
  · rintro (hvT | hvS) hvF
    · exact Set.disjoint_left.mp hFT hvF hvT
    · exact Set.disjoint_left.mp hSF hvS hvF

/-- Under the disjointness hypothesis of `\label{rer_com:decom}`, the complement of all sinks is
the disjoint union of the stream and all sources. -/
theorem compl_sinkUnion_eq_of_disjoint (G : WeightedDigraph V A)
    (hdisj : ∀ F S : Set V, G.IsSourceSCC F → G.IsSinkSCC S → F ≠ S) :
    G.sinkUnionᶜ = G.stream ∪ G.sourceUnion := by
  have hrev := G.reverse.compl_sourceUnion_eq_of_disjoint fun F S hF hS heq ↦
    hdisj S F (isSinkSCC_reverse_iff.mp hS) (isSourceSCC_reverse_iff.mp hF) heq.symm
  simpa using hrev

/-- Remark `rem:dir_com` (iii): a finite nonempty digraph has a
unique connected source–sink pair iff it has a unique source and a unique sink. -/
theorem unique_connectedSourceSink_iff [Finite V] [Nonempty V] (G : WeightedDigraph V A) :
    (∃! p : Set V × Set V, G.AreConnectedSourceSink p.1 p.2) ↔
      (∃! F : Set V, G.IsSourceSCC F) ∧ (∃! S : Set V, G.IsSinkSCC S) := by
  constructor
  · rintro ⟨⟨F, S⟩, hFS, huniq⟩
    have hF : G.IsSourceSCC F := (areConnectedSourceSink_iff.mp hFS).1
    have hS : G.IsSinkSCC S := (areConnectedSourceSink_iff.mp hFS).2.1
    refine ⟨⟨F, hF, fun F' hF' ↦ ?_⟩, ⟨S, hS, fun S' hS' ↦ ?_⟩⟩
    · obtain ⟨S', hS', f', hf', s', hs', hreach⟩ := G.exists_sink_reached_from_source hF'
      have heq := huniq (F', S')
        (areConnectedSourceSink_iff.mpr ⟨hF', hS', f', hf', s', hs', hreach⟩)
      exact congrArg Prod.fst heq
    · obtain ⟨F', hF', f', hf', s', hs', hreach⟩ := G.exists_source_reaches_sink hS'
      have heq := huniq (F', S')
        (areConnectedSourceSink_iff.mpr ⟨hF', hS', f', hf', s', hs', hreach⟩)
      exact congrArg Prod.snd heq
  · rintro ⟨⟨F, hF, huniqF⟩, ⟨S, hS, huniqS⟩⟩
    obtain ⟨F₀, S₀, hF₀, hS₀, f₀, hf₀, s₀, hs₀, hreach⟩ := G.exists_connected_source_sink
    have hFF₀ : F₀ = F := huniqF F₀ hF₀
    have hSS₀ : S₀ = S := huniqS S₀ hS₀
    subst hFF₀ hSS₀
    refine ⟨(F₀, S₀), areConnectedSourceSink_iff.mpr ⟨hF₀, hS₀, f₀, hf₀, s₀, hs₀, hreach⟩, ?_⟩
    rintro ⟨F', S'⟩ h'
    exact Prod.ext (huniqF F' (areConnectedSourceSink_iff.mp h').1)
      (huniqS S' (areConnectedSourceSink_iff.mp h').2.1)

/-- Remark `rem:dir_com` (iii) stated directly on directed component vertex sets: a finite nonempty
digraph has a unique directed component iff it has a unique source and a unique sink. -/
theorem unique_dirComponentVerts_iff [Finite V] [Nonempty V] (G : WeightedDigraph V A) :
    (∃! U : Set V, ∃ F S : Set V, G.AreConnectedSourceSink F S ∧ U = G.dirComponentVerts F S) ↔
      (∃! F : Set V, G.IsSourceSCC F) ∧ (∃! S : Set V, G.IsSinkSCC S) := by
  rw [← unique_connectedSourceSink_iff]
  constructor
  · rintro ⟨U, ⟨F, S, hFS, rfl⟩, huniq⟩
    refine ⟨(F, S), hFS, fun ⟨F', S'⟩ hFS' ↦ ?_⟩
    have heq : G.dirComponentVerts F' S' = G.dirComponentVerts F S :=
      huniq _ ⟨F', S', hFS', rfl⟩
    obtain ⟨rfl, rfl⟩ := G.eq_of_dirComponentVerts_eq hFS' hFS heq
    rfl
  · rintro ⟨⟨F, S⟩, hFS, huniq⟩
    refine ⟨G.dirComponentVerts F S, ⟨F, S, hFS, rfl⟩, ?_⟩
    rintro U ⟨F', S', hFS', rfl⟩
    have heq : (F', S') = (F, S) := huniq (F', S') hFS'
    cases heq
    rfl

/-- Proposition `prop:d-connected`: every finite nonempty `d`-connected digraph has a unique source
and a unique sink. -/
theorem IsDConnected.unique_source_and_sink [Finite V] [Nonempty V] {G : WeightedDigraph V A}
    (h : G.IsDConnected) :
    (∃! F : Set V, G.IsSourceSCC F) ∧ (∃! S : Set V, G.IsSinkSCC S) := by
  obtain ⟨F₀, S₀, hF₀, hS₀, _⟩ := G.exists_connected_source_sink
  have hreach := isDConnected_iff_forall_reaches.mp h
  refine ⟨⟨F₀, hF₀, fun F hF ↦ ?_⟩, ⟨S₀, hS₀, fun S hS ↦ ?_⟩⟩
  · by_contra hne
    obtain ⟨f, hf⟩ := hF.nonempty
    obtain ⟨f₀, hf₀⟩ := hF₀.nonempty
    have hdisj := hF.disjoint_of_ne hF₀ hne
    rcases hreach f f₀ with h1 | h2
    · exact Set.disjoint_left.mp hdisj hf (hF₀.mem_of_reaches hf₀ h1)
    · exact Set.disjoint_left.mp hdisj (hF.mem_of_reaches hf h2) hf₀
  · by_contra hne
    obtain ⟨s, hs⟩ := hS.nonempty
    obtain ⟨s₀, hs₀⟩ := hS₀.nonempty
    have hdisj := hS.disjoint_of_ne hS₀ hne
    rcases hreach s s₀ with h1 | h2
    · exact Set.disjoint_left.mp hdisj (hS.mem_of_reaches hs h1) hs₀
    · exact Set.disjoint_left.mp hdisj hs (hS₀.mem_of_reaches hs₀ h2)

/-- Proposition `prop:d-connected` (directed-component form): every finite nonempty `d`-connected
digraph has a unique directed component. -/
theorem IsDConnected.unique_dirComponentVerts [Finite V] [Nonempty V] {G : WeightedDigraph V A}
    (h : G.IsDConnected) :
    ∃! U : Set V, ∃ F S : Set V, G.AreConnectedSourceSink F S ∧ U = G.dirComponentVerts F S :=
  (G.unique_dirComponentVerts_iff).mpr h.unique_source_and_sink

/-- Counterexample showing that Remark `rem:dir_com` (i)'s covering claim `⋃_j V_j' = V` fails for
vertex-disjoint simple directed paths (`dirComponentVerts`): on `{0, 1, 2, 3}` with arcs
`0 → 1, 1 → 2, 2 → 1, 1 → 3`, vertex `2` belongs to no simple directed path from the unique source
`{0}` to the unique sink `{3}`. -/
theorem exists_not_covered_by_simple_dirComponentVerts :
    ∃ G : WeightedDigraph (Fin 4) (Fin 4),
      (⋃ p : {p : Set (Fin 4) × Set (Fin 4) // G.AreConnectedSourceSink p.1 p.2},
        G.dirComponentVerts p.1.1 p.1.2) ≠ Set.univ := by
  let dm : DirectedMultigraph (Fin 4) (Fin 4) :=
    { src := ![0, 1, 2, 1]
      tgt := ![1, 2, 1, 3] }
  let G : WeightedDigraph (Fin 4) (Fin 4) := ofCombinatorial dm
  have hadj : ∀ u v : Fin 4, G.adjDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3) := by
    intro u v
    rw [adjDigraph_adj]
    simp only [G, ofCombinatorial_graph, dm, Fin.exists_fin_succ, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false]
    tauto
  have hno_in_zero : ∀ u : Fin 4, ¬ G.adjDigraph.Adj u 0 := by
    intro u h; rw [hadj] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> contradiction
  have hno_out_three : ∀ v : Fin 4, ¬ G.adjDigraph.Adj 3 v := by
    intro v h; rw [hadj] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
  have hreach0 : ∀ v : Fin 4, G.Reaches v 0 → v = 0 := by
    intro v h
    rw [reaches_iff] at h
    cases h with
    | refl => rfl
    | tail _ hlast => exact (hno_in_zero _ hlast).elim
  have hreach3 : ∀ v : Fin 4, G.Reaches 3 v → v = 3 := by
    intro v hw
    rw [reaches_iff] at hw
    induction hw with
    | refl => rfl
    | tail _ hxy ih =>
      subst ih
      exact (hno_out_three _ hxy).elim
  have h0_to_all : ∀ v : Fin 4, G.Reaches 0 v := by
    intro v
    fin_cases v
    · exact G.reaches_refl 0
    · exact G.reaches_of_adj ((hadj 0 1).mpr (.inl ⟨rfl, rfl⟩))
    · exact G.reaches_trans (G.reaches_of_adj ((hadj 0 1).mpr (.inl ⟨rfl, rfl⟩)))
        (G.reaches_of_adj ((hadj 1 2).mpr (.inr (.inl ⟨rfl, rfl⟩))))
    · exact G.reaches_trans (G.reaches_of_adj ((hadj 0 1).mpr (.inl ⟨rfl, rfl⟩)))
        (G.reaches_of_adj ((hadj 1 3).mpr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
  have hall_to_3 : ∀ v : Fin 4, G.Reaches v 3 := by
    intro v
    fin_cases v
    · exact h0_to_all 3
    · exact G.reaches_of_adj ((hadj 1 3).mpr (.inr (.inr (.inr ⟨rfl, rfl⟩))))
    · exact G.reaches_trans (G.reaches_of_adj ((hadj 2 1).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
        (G.reaches_of_adj ((hadj 1 3).mpr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
    · exact G.reaches_refl 3
  have hsource_eq : ∀ F : Set (Fin 4), G.IsSourceSCC F → F = {0} := by
    intro F hF
    obtain ⟨f, hf⟩ := hF.nonempty
    have h0F : (0 : Fin 4) ∈ F := hF.mem_of_reaches hf (h0_to_all f)
    ext v
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hv ↦ hreach0 v (hF.reaches_mem hv h0F), fun hv ↦ hv ▸ h0F⟩
  have hsink_eq : ∀ S : Set (Fin 4), G.IsSinkSCC S → S = {3} := by
    intro S hS
    obtain ⟨s, hs⟩ := hS.nonempty
    have h3S : (3 : Fin 4) ∈ S := hS.mem_of_reaches hs (hall_to_3 s)
    ext v
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hv ↦ hreach3 v (hS.reaches_mem h3S hv), fun hv ↦ hv ▸ h3S⟩
  refine ⟨G, fun heq ↦ ?_⟩
  have h2mem : (2 : Fin 4) ∈ ⋃ p : {p : Set (Fin 4) × Set (Fin 4) //
      G.AreConnectedSourceSink p.1 p.2}, G.dirComponentVerts p.1.1 p.1.2 := by
    rw [heq]; trivial
  obtain ⟨⟨⟨F, S⟩, hFS⟩, hv⟩ := Set.mem_iUnion.mp h2mem
  obtain ⟨f, hf, s, hs, P, hP, h2P⟩ := mem_dirComponentVerts.mp hv
  have hf0 : f = 0 := by simpa [hsource_eq F (areConnectedSourceSink_iff.mp hFS).1] using hf
  have hs3 : s = 3 := by simpa [hsink_eq S (areConnectedSourceSink_iff.mp hFS).2.1] using hs
  subst hf0 hs3
  obtain ⟨k, hk, hPk⟩ := List.getElem_of_mem h2P
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    have hhead : P.head? = some (P[0]'hk) := by
      cases P with
      | nil => simp at hk
      | cons _ _ => rfl
    have : (0 : Fin 4) = 2 :=
      Option.some.inj (hP.head?_eq.symm.trans (hhead.trans (congrArg some hPk)))
    contradiction
  have hk_lt : k + 1 < P.length := by
    by_contra hge
    have hlast_idx : k = P.length - 1 := by omega
    have hlast : P.getLast? = some (P[k]'hk) := by
      rw [List.getLast?_eq_some_getLast hP.isDirectedPath.ne_nil, List.getLast_eq_getElem]
      congr 1; simp [hlast_idx]
    have : (3 : Fin 4) = 2 :=
      Option.some.inj (hP.getLast?_eq.symm.trans (hlast.trans (congrArg some hPk)))
    contradiction
  have hchain := List.isChain_iff_getElem.mp hP.isDirectedPath.isChain
  have hprev : G.adjDigraph.Adj (P[k - 1]'(by omega)) 2 := by
    have := hchain (k - 1) (by omega)
    simpa [Nat.sub_add_cancel hk_pos, hPk] using this
  have hnext : G.adjDigraph.Adj 2 (P[k + 1]'hk_lt) := by
    have := hchain k (by omega)
    simpa [hPk] using this
  have hprev1 : P[k - 1]'(by omega) = 1 := by
    rw [hadj] at hprev
    rcases hprev with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · contradiction
    · exact h
    · contradiction
    · contradiction
  have hnext1 : P[k + 1]'hk_lt = 1 := by
    rw [hadj] at hnext
    rcases hnext with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · contradiction
    · contradiction
    · exact h
    · contradiction
  have hinj := List.nodup_iff_injective_getElem.mp hP.isDirectedPath.nodup
  have heq : (⟨k - 1, by omega⟩ : Fin P.length) = ⟨k + 1, hk_lt⟩ :=
    hinj (hprev1.trans hnext1.symm)
  simp at heq

end DirectedComponents

end WeightedDigraph

end Papers.arxiv_2305_16773
