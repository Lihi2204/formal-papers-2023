module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Carlos
   Vilchis-Alfaro, "Dynamic cycles in edge-colored multigraphs", arXiv:2303.02548,
   https://arxiv.org/abs/2303.02548, DOI: https://doi.org/10.1007/s00373-024-02868-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02548.Basic
public import PaperLib.Combinatorics.Graph.Biadjacency

import Papers.arxiv_2303_02548.DynamicOrePaths
import Papers.arxiv_2303_02548.DynamicOreCycles
import Papers.arxiv_2303_02548.HamiltonianDynamic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps

/-!
# Properly Colored Hamiltonian Cycles in Edge-Colored Multigraphs

This module formalizes the reduction from $c$-edge-colored multigraphs to $H$-colored multigraphs
with $H = K_c$ (`toLoopedGraph (⊤ : SimpleGraph C)`), along with monochromatic and parallel-free
specializations of dynamic $H$-walks, and proves the properly colored (PC) Hamiltonian cycle
corollaries and color-degree theorem of Galeana-Sánchez and Vilchis-Alfaro (`arXiv:2303.02548`).

## Main declarations

* `isProperlyColoredWalk`, `isProperlyColoredClosedWalk`, `isProperlyColoredTrail`,
  `isProperlyColoredPath`, `isProperlyColoredCycle`: properly colored multigraph walks, trails,
  paths, and cycles on `Graph V E`.
* `isMonochromaticWalk`, `isHWalk_iff_isMonochromaticWalk_of_adj_iff_eq`: monochromatic walks as
  $H$-walks over pure-loop color graphs.
* `exists_hWalk_of_isDynamicHWalk_of_subsingleton_linkEdgeSet`: reduction of dynamic $H$-walks to
  standard $H$-walks in multigraphs without parallel edges.
* `incidentColors`, `two_le_ncard_incidentColors_iff`, `three_le_ncard_incidentColors_iff`,
  `auxGraph_top_isCompleteKPartite_of_pos`, `isDynamicEdgeSet_top_iff`: bridge between
  $K_c$-colorings, incident color sets, dynamic edge sets, and $H$-walks.
* `properlyColoredHamiltonianCycle_of_ore`, `properlyColoredHamiltonianCycle_of_ore_forall`,
  `properlyColoredHamiltonianCycle_of_dirac`: Ore- and Dirac-type PC Hamiltonian cycle
  corollaries.
* `colorNeighbors_deleteEdges_singleton_of_same_color`,
  `colorDegree_deleteEdges_singleton_of_same_color`,
  `encard_linkEdgeSet_le_card_of_no_same_color_parallel`: invariance of $\delta_i(x)$ when
  removing a duplicate same-color parallel edge, and resulting multiplicity bound.
* `dynamicDegree_dirac_colorDegree_claim`, `properlyColoredHamiltonianCycle_of_colorDegree`,
  `properlyColoredHamiltonianCycle_of_colorDegree_fin`: the $c \ge 3$ color-degree claim and PC
  Hamiltonian cycle theorem.

## Source correspondence

Corresponds to Section 1 (`main.tex` lines 80 and 93) and Section 3 (`main.tex` lines 359–390) of
`main.tex` (`arXiv:2303.02548`).

## Formalization Notes

None.
-/

public section

open Set
open scoped Graph

namespace Papers.arxiv_2303_02548

section ProperlyColoredBridge

variable {V E C : Type*} {G : Graph V E}

private lemma isCompleteMultipartite_top (C : Type*) :
    (⊤ : SimpleGraph C).IsCompleteMultipartite := by
  refine ⟨fun a b c hab hbc hac ↦ ?_⟩
  simp only [SimpleGraph.top_adj, not_not] at hab hbc hac
  exact hac (hab.trans hbc)

private lemma toLoopedGraph_top_adj :
    (toLoopedGraph (⊤ : SimpleGraph C)).Adj = (· ≠ ·) := by
  ext x y
  simp

/-- A multigraph walk `p : G.Walk u v` is *properly colored* under `col : E(G) → C` if no two
consecutive traversed edges share the same color. -/
def isProperlyColoredWalk {u v : V} (p : G.Walk u v) (col : E(G) → C) : Prop :=
  (p.edgesAttach.map col).IsChain (· ≠ ·)

/-- Definitional expansion of `isProperlyColoredWalk`. -/
theorem isProperlyColoredWalk_def {u v : V} (p : G.Walk u v) (col : E(G) → C) :
    isProperlyColoredWalk p col ↔ (p.edgesAttach.map col).IsChain (· ≠ ·) := by
  rfl

@[simp]
theorem isProperlyColoredWalk_nil {u : V} (col : E(G) → C) :
    isProperlyColoredWalk (Graph.Walk.nil : G.Walk u u) col := by
  simp [isProperlyColoredWalk]

@[simp]
theorem isProperlyColoredWalk_cons {u w v : V} (e : E) (h : G.IsLink e u w) (p : G.Walk w v)
    (col : E(G) → C) :
    isProperlyColoredWalk (.cons e h p) col ↔
      (∀ f ∈ p.edgesAttach.head?, col ⟨e, h.edge_mem⟩ ≠ col f) ∧
        isProperlyColoredWalk p col := by
  rw [isProperlyColoredWalk, Graph.Walk.edgesAttach_cons, List.map_cons, List.isChain_cons]
  rw [List.head?_map]
  simp only [Option.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rfl

/-- A nonempty closed multigraph walk `p : G.Walk u u` is *properly colored* if it is a properly
colored walk whose last and first edges also have distinct colors. -/
def isProperlyColoredClosedWalk {u : V} (p : G.Walk u u) (col : E(G) → C) : Prop :=
  p ≠ .nil ∧ isProperlyColoredWalk p col ∧
    ∀ a ∈ p.edgesAttach.getLast?, ∀ b ∈ p.edgesAttach.head?, col a ≠ col b

/-- Definitional expansion of `isProperlyColoredClosedWalk`. -/
theorem isProperlyColoredClosedWalk_def {u : V} (p : G.Walk u u) (col : E(G) → C) :
    isProperlyColoredClosedWalk p col ↔
      p ≠ .nil ∧ isProperlyColoredWalk p col ∧
        ∀ a ∈ p.edgesAttach.getLast?, ∀ b ∈ p.edgesAttach.head?, col a ≠ col b := by
  rfl

/-- A multigraph trail that is properly colored. -/
def isProperlyColoredTrail {u v : V} (p : G.Walk u v) (col : E(G) → C) : Prop :=
  p.IsTrail ∧ isProperlyColoredWalk p col

/-- Definitional expansion of `isProperlyColoredTrail`. -/
theorem isProperlyColoredTrail_def {u v : V} (p : G.Walk u v) (col : E(G) → C) :
    isProperlyColoredTrail p col ↔ p.IsTrail ∧ isProperlyColoredWalk p col := by
  rfl

/-- A multigraph path that is properly colored. -/
def isProperlyColoredPath {u v : V} (p : G.Walk u v) (col : E(G) → C) : Prop :=
  p.IsPath ∧ isProperlyColoredWalk p col

/-- Definitional expansion of `isProperlyColoredPath`. -/
theorem isProperlyColoredPath_def {u v : V} (p : G.Walk u v) (col : E(G) → C) :
    isProperlyColoredPath p col ↔ p.IsPath ∧ isProperlyColoredWalk p col := by
  rfl

/-- A multigraph cycle that is a properly colored closed walk. -/
def isProperlyColoredCycle {u : V} (p : G.Walk u u) (col : E(G) → C) : Prop :=
  p.IsCycle ∧ isProperlyColoredClosedWalk p col

/-- Definitional expansion of `isProperlyColoredCycle`. -/
theorem isProperlyColoredCycle_def {u : V} (p : G.Walk u u) (col : E(G) → C) :
    isProperlyColoredCycle p col ↔ p.IsCycle ∧ isProperlyColoredClosedWalk p col := by
  rfl

@[simp]
theorem isHWalk_top_iff {u v : V} (p : G.Walk u v) (col : E(G) → C) :
    isHWalk p (toLoopedGraph (⊤ : SimpleGraph C)) col ↔ isProperlyColoredWalk p col := by
  rw [isHWalk_def, isProperlyColoredWalk_def, toLoopedGraph_top_adj]

@[simp]
theorem isClosedHWalk_top_iff {u : V} (p : G.Walk u u) (col : E(G) → C) :
    isClosedHWalk p (toLoopedGraph (⊤ : SimpleGraph C)) col ↔
      isProperlyColoredClosedWalk p col := by
  simp [isClosedHWalk_def, isProperlyColoredClosedWalk_def]

@[simp]
theorem isHTrail_top_iff {u v : V} (p : G.Walk u v) (col : E(G) → C) :
    isHTrail p (toLoopedGraph (⊤ : SimpleGraph C)) col ↔ isProperlyColoredTrail p col := by
  simp [isHTrail_def, isProperlyColoredTrail_def]

@[simp]
theorem isHPath_top_iff {u v : V} (p : G.Walk u v) (col : E(G) → C) :
    isHPath p (toLoopedGraph (⊤ : SimpleGraph C)) col ↔ isProperlyColoredPath p col := by
  simp [isHPath_def, isProperlyColoredPath_def]

@[simp]
theorem isHCycle_top_iff {u : V} (p : G.Walk u u) (col : E(G) → C) :
    isHCycle p (toLoopedGraph (⊤ : SimpleGraph C)) col ↔ isProperlyColoredCycle p col := by
  simp [isHCycle_def, isProperlyColoredCycle_def]

/-- A multigraph walk `p : G.Walk u v` is *monochromatic* under `col : E(G) → C` if every pair of
consecutive traversed edges has the same color. -/
def isMonochromaticWalk {u v : V} (p : G.Walk u v) (col : E(G) → C) : Prop :=
  (p.edgesAttach.map col).IsChain (· = ·)

/-- Definitional expansion of `isMonochromaticWalk`. -/
theorem isMonochromaticWalk_def {u v : V} (p : G.Walk u v) (col : E(G) → C) :
    isMonochromaticWalk p col ↔ (p.edgesAttach.map col).IsChain (· = ·) := by
  rfl

/-- When the color graph `H` has loops on every color and no edges between distinct colors, an
`H`-walk is equivalently a monochromatic walk. -/
theorem isHWalk_iff_isMonochromaticWalk_of_adj_iff_eq {u v : V} (p : G.Walk u v)
    (H : LoopedGraph C) (col : E(G) → C) (hH : ∀ x y : C, H.Adj x y ↔ x = y) :
    isHWalk p H col ↔ isMonochromaticWalk p col := by
  have hadj : H.Adj = (· = ·) := by
    ext x y
    exact hH x y
  rw [isHWalk_def, isMonochromaticWalk_def, hadj]

private lemma exists_hWalk_with_head_of_subsingleton_linkEdgeSet
    (hsub : ∀ u v : V, (G.linkEdgeSet u v).Subsingleton) (H : LoopedGraph C) (col : E(G) → C)
    {u v : V} (W : DynamicWalk G u v) (hW : W.IsDynamicHWalk H col) :
    ∃ p : G.Walk u v,
      p.support = W.support ∧ isHWalk p H col ∧ p.edgesAttach.head? = W.firstEdge? := by
  induction W with
  | nil => exact ⟨.nil, by simp, isHWalk_nil H col, by simp⟩
  | @cons a w _ es hne hlink rest ih =>
    obtain ⟨p_rest, hsup, hwalk, hhead⟩ := ih hW.1
    let e := es.head hne
    have he : G.IsLink e a w := hlink e (List.head_mem hne)
    refine ⟨.cons e he p_rest, by simp [hsup], ?_, ?_⟩
    · rw [isHWalk_cons]
      refine ⟨fun f hf ↦ ?_, hwalk⟩
      rw [hhead] at hf
      have hadj := hW.2 f hf
      have he_eq : e = es.getLast hne :=
        hsub a w ((Graph.mem_linkEdgeSet_iff G a w e).mpr he)
          ((Graph.mem_linkEdgeSet_iff G a w _).mpr (hlink _ (List.getLast_mem hne)))
      have hsub_eq : (⟨e, he.edge_mem⟩ : E(G)) =
          ⟨es.getLast hne, (hlink _ (List.getLast_mem hne)).edge_mem⟩ := Subtype.ext he_eq
      rwa [hsub_eq]
    · rw [Graph.Walk.edgesAttach_cons, List.head?_cons, DynamicWalk.firstEdge?_cons_eq]

private lemma changes_eq_zero_of_subsingleton_linkEdgeSet
    (hsub : ∀ u v : V, (G.linkEdgeSet u v).Subsingleton)
    {u v : V} (W : DynamicWalk G u v) (hnodup : W.edges.Nodup) : W.changes = 0 := by
  induction W with
  | nil => rfl
  | @cons a w _ es hne hlink rest ih =>
    rw [DynamicWalk.edges_cons, List.nodup_append] at hnodup
    have hes_len : es.length = 1 := by
      rcases es with _ | ⟨e₁, _ | ⟨e₂, t⟩⟩
      · exact (hne rfl).elim
      · rfl
      · exfalso
        have hab : e₁ = e₂ := hsub a w
          ((Graph.mem_linkEdgeSet_iff G a w e₁).mpr (hlink e₁ List.mem_cons_self))
          ((Graph.mem_linkEdgeSet_iff G a w e₂).mpr
            (hlink e₂ (List.mem_cons_of_mem e₁ List.mem_cons_self)))
        exact (List.nodup_cons.mp hnodup.1).1 (hab ▸ List.mem_cons_self)
    rw [DynamicWalk.changes_cons, hes_len, ih hnodup.2.1]

/-- In a multigraph without parallel edges (`(G.linkEdgeSet u v).Subsingleton` for all `u, v`),
every dynamic `H`-walk admits a standard `H`-walk with the same vertex support, and every
edge-simple dynamic walk has zero changes. -/
theorem exists_hWalk_of_isDynamicHWalk_of_subsingleton_linkEdgeSet
    (hsub : ∀ u v : V, (G.linkEdgeSet u v).Subsingleton) (H : LoopedGraph C) (col : E(G) → C)
    {u v : V} {W : DynamicWalk G u v} (hW : W.IsDynamicHWalk H col) :
    (∃ p : G.Walk u v, p.support = W.support ∧ isHWalk p H col) ∧
      (W.edges.Nodup → W.changes = 0) := by
  obtain ⟨p, hsup, hwalk, -⟩ :=
    exists_hWalk_with_head_of_subsingleton_linkEdgeSet hsub H col W hW
  exact ⟨⟨p, hsup, hwalk⟩, changes_eq_zero_of_subsingleton_linkEdgeSet hsub W⟩

/-- For `H = K_c` (`toLoopedGraph (⊤ : SimpleGraph C)`), `E_{uv}` is an adjacent-dynamic edge set
iff `E_{uv}` contains two parallel edges of distinct colors. -/
theorem isAdjDynamicEdgeSet_top_iff (G : Graph V E) (col : E(G) → C) (u v : V) :
    IsAdjDynamicEdgeSet G (toLoopedGraph (⊤ : SimpleGraph C)) col u v ↔
      ∃ e f : E(G), G.IsLink e.1 u v ∧ G.IsLink f.1 u v ∧ col e ≠ col f := by
  constructor
  · rintro ⟨e, f, -, he, hf, hadj⟩
    exact ⟨e, f, he, hf, by simpa using hadj⟩
  · rintro ⟨e, f, he, hf, hne⟩
    exact ⟨e, f, fun h ↦ hne (congrArg col h), he, hf, by simpa using hne⟩

/-- For `H = K_c` (`toLoopedGraph (⊤ : SimpleGraph C)`), `E_{uv}` is a dynamic edge set iff
`E_{uv}` contains two parallel edges of distinct colors. -/
theorem isDynamicEdgeSet_top_iff (G : Graph V E) (col : E(G) → C) (u v : V) :
    IsDynamicEdgeSet G (toLoopedGraph (⊤ : SimpleGraph C)) col u v ↔
      ∃ e f : E(G), G.IsLink e.1 u v ∧ G.IsLink f.1 u v ∧ col e ≠ col f := by
  have hcm : (toLoopedGraph (⊤ : SimpleGraph C)).toSimpleGraph.IsCompleteMultipartite := by
    rw [toSimpleGraph_toLoopedGraph]
    exact isCompleteMultipartite_top C
  rw [isDynamicEdgeSet_iff_isAdjDynamicEdgeSet_of_loopless_completeMultipartite
    _ (loopSet_toLoopedGraph ⊤) hcm]
  exact isAdjDynamicEdgeSet_top_iff G col u v

/-- Set of colors appearing on edges of `G` incident with vertex `u`. -/
def incidentColors (G : Graph V E) (col : E(G) → C) (u : V) : Set C :=
  {i : C | ∃ e : E(G), G.Inc e.1 u ∧ col e = i}

/-- Definitional expansion of `incidentColors`. -/
theorem incidentColors_def (G : Graph V E) (col : E(G) → C) (u : V) :
    incidentColors G col u = {i : C | ∃ e : E(G), G.Inc e.1 u ∧ col e = i} := by
  ext i
  rfl

@[simp]
theorem mem_incidentColors (G : Graph V E) (col : E(G) → C) (u : V) (i : C) :
    i ∈ incidentColors G col u ↔ ∃ e : E(G), G.Inc e.1 u ∧ col e = i := by
  rfl

/-- A color `i` appears among the edges incident with `u` iff the `i`-th color neighborhood of `u`
is nonempty. -/
theorem mem_incidentColors_iff_colorNeighbors_nonempty (G : Graph V E) (col : E(G) → C)
    (u : V) (i : C) :
    i ∈ incidentColors G col u ↔ (colorNeighbors G col i u).Nonempty := by
  constructor
  · rintro ⟨e, ⟨y, hy⟩, rfl⟩
    exact ⟨y, e, hy, rfl⟩
  · rintro ⟨y, e, hy, rfl⟩
    exact ⟨e, hy.inc_left, rfl⟩

/-- Over a finite color type `C`, a vertex `u` is incident with at least two distinct colors iff
`u` is incident with two edges of distinct colors. -/
theorem two_le_ncard_incidentColors_iff [Finite C] (G : Graph V E) (col : E(G) → C) (u : V) :
    2 ≤ (incidentColors G col u).ncard ↔
      ∃ e₁ e₂ : E(G), G.Inc e₁.1 u ∧ G.Inc e₂.1 u ∧ col e₁ ≠ col e₂ := by
  have hlt : 2 ≤ (incidentColors G col u).ncard ↔ 1 < (incidentColors G col u).ncard := by omega
  rw [hlt, Set.one_lt_ncard_iff (Set.toFinite _)]
  constructor
  · rintro ⟨_, _, ⟨e₁, he₁, rfl⟩, ⟨e₂, he₂, rfl⟩, hne⟩
    exact ⟨e₁, e₂, he₁, he₂, hne⟩
  · rintro ⟨e₁, e₂, he₁, he₂, hne⟩
    exact ⟨col e₁, col e₂, ⟨e₁, he₁, rfl⟩, ⟨e₂, he₂, rfl⟩, hne⟩

/-- Over a finite color type `C`, a vertex `u` is incident with at least three distinct colors iff
`u` is incident with three edges of pairwise distinct colors. -/
theorem three_le_ncard_incidentColors_iff [Finite C] (G : Graph V E) (col : E(G) → C) (u : V) :
    3 ≤ (incidentColors G col u).ncard ↔
      ∃ e₁ e₂ e₃ : E(G), G.Inc e₁.1 u ∧ G.Inc e₂.1 u ∧ G.Inc e₃.1 u ∧
        col e₁ ≠ col e₂ ∧ col e₁ ≠ col e₃ ∧ col e₂ ≠ col e₃ := by
  have hlt : 3 ≤ (incidentColors G col u).ncard ↔ 2 < (incidentColors G col u).ncard := by omega
  rw [hlt, Set.two_lt_ncard_iff (Set.toFinite _)]
  constructor
  · rintro ⟨_, _, _, ⟨e₁, he₁, rfl⟩, ⟨e₂, he₂, rfl⟩, ⟨e₃, he₃, rfl⟩, h12, h13, h23⟩
    exact ⟨e₁, e₂, e₃, he₁, he₂, he₃, h12, h13, h23⟩
  · rintro ⟨e₁, e₂, e₃, he₁, he₂, he₃, h12, h13, h23⟩
    exact ⟨col e₁, col e₂, col e₃, ⟨e₁, he₁, rfl⟩, ⟨e₂, he₂, rfl⟩, ⟨e₃, he₃, rfl⟩,
      h12, h13, h23⟩

/-- When `(incidentColors G col u).Finite`, the auxiliary graph `auxGraph G K_c col u` is
complete `k`-partite with `k = (incidentColors G col u).ncard` parts. -/
theorem auxGraph_top_isCompleteKPartite (G : Graph V E) (col : E(G) → C) (u : V)
    (hfin : (incidentColors G col u).Finite) :
    IsCompleteKPartite (auxGraph G (toLoopedGraph (⊤ : SimpleGraph C)) col u)
      (incidentColors G col u).ncard := by
  classical
  have : Finite (incidentColors G col u) := hfin
  let κ : (incidentColors G col u) ≃ Fin (incidentColors G col u).ncard :=
    Finite.equivFinOfCardEq (by simp [Set.ncard_def])
  refine ⟨fun a ↦ κ ⟨col a.1, a.1, a.2, rfl⟩, fun j ↦ ?_, fun a b ↦ ?_⟩
  · obtain ⟨i, hi⟩ := (κ.symm j).2
    exact ⟨⟨i, hi.1⟩, by simp [hi.2]⟩
  · constructor
    · intro hadj
      rw [auxGraph_adj] at hadj
      intro heq
      have hcol : col a.1 = col b.1 := by simpa using congrArg (fun x ↦ (κ.symm x).1) heq
      have hadj' : col a.1 ≠ col b.1 := by simpa using hadj.2
      exact hadj' hcol
    · intro hne
      have hcol : col a.1 ≠ col b.1 := fun h ↦ hne (congrArg κ (Subtype.ext h))
      refine ⟨fun hab ↦ hcol (congrArg (fun x ↦ col x.1) hab), ?_⟩
      simpa using hcol

/-- Positive `ncard` of `incidentColors G col u` automatically yields finiteness and hence
complete `(incidentColors G col u).ncard`-partiteness of `auxGraph G K_c col u`. -/
theorem auxGraph_top_isCompleteKPartite_of_pos (G : Graph V E) (col : E(G) → C) (u : V)
    (hpos : 0 < (incidentColors G col u).ncard) :
    IsCompleteKPartite (auxGraph G (toLoopedGraph (⊤ : SimpleGraph C)) col u)
      (incidentColors G col u).ncard :=
  auxGraph_top_isCompleteKPartite G col u (Set.finite_of_ncard_pos hpos)

end ProperlyColoredBridge

section ProperlyColoredCorollaries

variable {V E C : Type*}

/-- **Ore-type properly colored Hamiltonian cycle corollary (non-dynamic-pair form)**: if every
vertex of a finite loopless multigraph is incident to at least two distinct colors, at least one
vertex is incident to at least three distinct colors, and every pair of distinct vertices not
joined by differently colored parallel edges satisfies `|V(G)| + 1 ≤ δ_{dym}(x) + δ_{dym}(y)`,
then `G` admits a properly colored Hamiltonian cycle. -/
theorem properlyColoredHamiltonianCycle_of_ore (G : Graph V E) [G.Loopless]
    (col : E(G) → C) [Finite V(G)]
    (h2 : ∀ u ∈ V(G), 2 ≤ (incidentColors G col u).ncard)
    (h3 : ∃ x₀ ∈ V(G), 3 ≤ (incidentColors G col x₀).ncard)
    (hore : ∀ x ∈ V(G), ∀ y ∈ V(G), x ≠ y →
      ¬ IsDynamicEdgeSet G (toLoopedGraph (⊤ : SimpleGraph C)) col x y →
        V(G).ncard + 1 ≤
          dynamicDegree G (toLoopedGraph (⊤ : SimpleGraph C)) col x +
          dynamicDegree G (toLoopedGraph (⊤ : SimpleGraph C)) col y) :
    ∃ (u : V) (Cy : G.Walk u u),
      isProperlyColoredCycle Cy col ∧ ∀ w ∈ V(G), w ∈ Cy.support := by
  let H := toLoopedGraph (⊤ : SimpleGraph C)
  have hloop : H.loopSet = ∅ := loopSet_toLoopedGraph ⊤
  have hcm : H.toSimpleGraph.IsCompleteMultipartite := by
    rw [toSimpleGraph_toLoopedGraph]
    exact isCompleteMultipartite_top C
  obtain ⟨x₀, hx₀, hx₀_3⟩ := h3
  have hpart : ∀ u ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H col u) k := fun u hu ↦
    ⟨(incidentColors G col u).ncard, h2 u hu,
      auxGraph_top_isCompleteKPartite_of_pos G col u (by have := h2 u hu; omega)⟩
  have hk3 : ∃ x₀ ∈ V(G), ∃ k ≥ 3, IsCompleteKPartite (auxGraph G H col x₀) k :=
    ⟨x₀, hx₀, (incidentColors G col x₀).ncard, hx₀_3,
      auxGraph_top_isCompleteKPartite_of_pos G col x₀ (by omega)⟩
  obtain ⟨u, Cy, hCy, hspan⟩ :=
    hamiltonianHCycle_of_ore_k3_loopless_completeMultipartite
      G H hloop hcm col hpart hk3 hore
  exact ⟨u, Cy, (isHCycle_top_iff Cy col).mp hCy, hspan⟩

/-- **All-pairs Ore-type properly colored Hamiltonian cycle corollary**: specialization requiring
`|V(G)| + 1 ≤ δ_{dym}(x) + δ_{dym}(y)` for all pairs of distinct vertices `x ≠ y` in `V(G)`. -/
theorem properlyColoredHamiltonianCycle_of_ore_forall (G : Graph V E) [G.Loopless]
    (col : E(G) → C) [Finite V(G)]
    (h2 : ∀ u ∈ V(G), 2 ≤ (incidentColors G col u).ncard)
    (h3 : ∃ x₀ ∈ V(G), 3 ≤ (incidentColors G col x₀).ncard)
    (hore : ∀ x ∈ V(G), ∀ y ∈ V(G), x ≠ y →
      V(G).ncard + 1 ≤
        dynamicDegree G (toLoopedGraph (⊤ : SimpleGraph C)) col x +
        dynamicDegree G (toLoopedGraph (⊤ : SimpleGraph C)) col y) :
    ∃ (u : V) (Cy : G.Walk u u),
      isProperlyColoredCycle Cy col ∧ ∀ w ∈ V(G), w ∈ Cy.support :=
  properlyColoredHamiltonianCycle_of_ore G col h2 h3 fun x hx y hy hxy _ ↦
    hore x hx y hy hxy

/-- **Dirac-type properly colored Hamiltonian cycle corollary**: if every vertex of a finite
loopless multigraph is incident to at least two distinct colors, at least one vertex is incident
to at least three distinct colors, and `|V(G)| + 1 ≤ 2 * δ_{dym}(x)` for every `x ∈ V(G)`, then
`G` admits a properly colored Hamiltonian cycle. -/
theorem properlyColoredHamiltonianCycle_of_dirac (G : Graph V E) [G.Loopless]
    (col : E(G) → C) [Finite V(G)]
    (h2 : ∀ u ∈ V(G), 2 ≤ (incidentColors G col u).ncard)
    (h3 : ∃ x₀ ∈ V(G), 3 ≤ (incidentColors G col x₀).ncard)
    (hdirac : ∀ x ∈ V(G),
      V(G).ncard + 1 ≤ 2 * dynamicDegree G (toLoopedGraph (⊤ : SimpleGraph C)) col x) :
    ∃ (u : V) (Cy : G.Walk u u),
      isProperlyColoredCycle Cy col ∧ ∀ w ∈ V(G), w ∈ Cy.support := by
  refine properlyColoredHamiltonianCycle_of_ore G col h2 h3 fun x hx y hy _ _ ↦ ?_
  have hx' := hdirac x hx
  have hy' := hdirac y hy
  omega

end ProperlyColoredCorollaries

section ColorDegreeDeletionAndDirac

variable {V E C : Type*}

/-- Deleting one of two parallel edges of the same color preserves all color neighborhoods
`colorNeighbors`. -/
theorem colorNeighbors_deleteEdges_singleton_of_same_color (G : Graph V E) (col : E(G) → C)
    {x u : V} {e f : E(G)} (hef : e ≠ f) (he : G.IsLink e.1 x u) (hf : G.IsLink f.1 x u)
    (hcol : col e = col f) (i : C) (z : V) :
    colorNeighbors (G.deleteEdges {e.1})
      (fun g ↦ col ⟨g.1, (Graph.deleteEdges_le (G := G) (F := {e.1})).edgeSet_mono g.2⟩) i z =
      colorNeighbors G col i z := by
  ext y
  simp only [mem_colorNeighbors]
  constructor
  · rintro ⟨g, hg_link, rfl⟩
    rw [Graph.deleteEdges_isLink] at hg_link
    exact ⟨⟨g.1, Graph.deleteEdges_le.edgeSet_mono g.2⟩, hg_link.1, rfl⟩
  · rintro ⟨g, hg_link, hgi⟩
    by_cases hge : g.1 = e.1
    · have hge' : g = e := Subtype.ext hge
      rw [hge'] at hg_link hgi
      have hf_ne : f.1 ∉ ({e.1} : Set E) := fun h ↦ hef (Subtype.ext h.symm)
      have hf_del : (G.deleteEdges {e.1}).IsLink f.1 z y := by
        rw [Graph.deleteEdges_isLink]
        refine ⟨?_, hf_ne⟩
        rcases hg_link.left_eq_or_eq he with hzx | hzu
        · subst hzx
          have hyu : y = u := hg_link.right_unique he
          exact hyu ▸ hf
        · subst hzu
          have hyx : y = x := hg_link.right_unique he.symm
          exact hyx ▸ hf.symm
      exact ⟨⟨f.1, hf_del.edge_mem⟩, hf_del, hcol.symm.trans hgi⟩
    · have hg_del : (G.deleteEdges {e.1}).IsLink g.1 z y := by
        rw [Graph.deleteEdges_isLink]
        exact ⟨hg_link, hge⟩
      exact ⟨⟨g.1, hg_del.edge_mem⟩, hg_del, hgi⟩

/-- Deleting one of two parallel edges of the same color preserves all color degrees
`colorDegree`. -/
theorem colorDegree_deleteEdges_singleton_of_same_color (G : Graph V E) (col : E(G) → C)
    {x u : V} {e f : E(G)} (hef : e ≠ f) (he : G.IsLink e.1 x u) (hf : G.IsLink f.1 x u)
    (hcol : col e = col f) (i : C) (z : V) :
    colorDegree (G.deleteEdges {e.1})
      (fun g ↦ col ⟨g.1, (Graph.deleteEdges_le (G := G) (F := {e.1})).edgeSet_mono g.2⟩) i z =
      colorDegree G col i z := by
  simp only [colorDegree_def,
    colorNeighbors_deleteEdges_singleton_of_same_color G col hef he hf hcol i z]

private lemma edgesAttach_mapLe_map {G₁ G₂ : Graph V E} (hle : G₁ ≤ G₂)
    (col : E(G₂) → C) {u v : V} (p : G₁.Walk u v) :
    (p.mapLe hle).edgesAttach.map col =
      p.edgesAttach.map (fun g ↦ col ⟨g.1, hle.edgeSet_mono g.2⟩) := by
  induction p with
  | nil => simp
  | cons _ _ _ ih => simp [ih]

/-- A properly colored Hamiltonian cycle in `G.deleteEdges F` maps directly to a properly colored
Hamiltonian cycle in `G`. -/
theorem properlyColoredHamiltonianCycle_of_deleteEdges (G : Graph V E) (F : Set E)
    (col : E(G) → C) {u : V} {Cy : (G.deleteEdges F).Walk u u}
    (hCy : isProperlyColoredCycle Cy
      (fun g ↦ col ⟨g.1, (Graph.deleteEdges_le (G := G) (F := F)).edgeSet_mono g.2⟩))
    (hspan : ∀ w ∈ V(G.deleteEdges F), w ∈ Cy.support) :
    ∃ Cy' : G.Walk u u, isProperlyColoredCycle Cy' col ∧ ∀ w ∈ V(G), w ∈ Cy'.support := by
  let hle := Graph.deleteEdges_le (G := G) (F := F)
  let col' : E(G.deleteEdges F) → C := fun g ↦ col ⟨g.1, hle.edgeSet_mono g.2⟩
  let Cy' := Cy.mapLe hle
  have hmap_edges : Cy'.edgesAttach.map col = Cy.edgesAttach.map col' :=
    edgesAttach_mapLe_map hle col Cy
  have hwalk : isProperlyColoredWalk Cy' col := by
    rw [isProperlyColoredWalk_def, hmap_edges]
    exact hCy.2.2.1
  have hhead : Cy'.edgesAttach.head?.map col = Cy.edgesAttach.head?.map col' := by
    rw [← List.head?_map, ← List.head?_map, hmap_edges]
  have hlast : Cy'.edgesAttach.getLast?.map col = Cy.edgesAttach.getLast?.map col' := by
    rw [← List.getLast?_map, ← List.getLast?_map, hmap_edges]
  refine ⟨Cy', ⟨(Graph.Walk.isCycle_mapLe hle Cy).mpr hCy.1, ?_, hwalk, ?_⟩, fun w hw ↦ ?_⟩
  · intro hnil
    have hnil' : (Cy.mapLe hle).Nil := by
      rw [show Cy.mapLe hle = .nil from hnil]
      exact .nil
    exact hCy.2.1 ((Graph.Walk.mapLe_nil_iff hle Cy).mp hnil').eq_nil
  · intro a ha b hb
    have ha' : col a ∈ Cy'.edgesAttach.getLast?.map col := Option.mem_map_of_mem col ha
    have hb' : col b ∈ Cy'.edgesAttach.head?.map col := Option.mem_map_of_mem col hb
    rw [hlast, Option.mem_map] at ha'
    rw [hhead, Option.mem_map] at hb'
    obtain ⟨a₀, ha₀, hca⟩ := ha'
    obtain ⟨b₀, hb₀, hcb⟩ := hb'
    rw [← hca, ← hcb]
    exact hCy.2.2.2 a₀ ha₀ b₀ hb₀
  · rw [Graph.Walk.support_mapLe_eq_support]
    exact hspan w (by simpa using hw)

/-- When no two parallel edges share the same color, every link edge set has cardinality at most
`Fintype.card C`. -/
theorem encard_linkEdgeSet_le_card_of_no_same_color_parallel (G : Graph V E) [Fintype C]
    (col : E(G) → C)
    (hinj : ∀ u v : V, ∀ e f : E(G), e ≠ f → G.IsLink e.1 u v → G.IsLink f.1 u v →
      col e ≠ col f)
    (u v : V) : (G.linkEdgeSet u v).encard ≤ (Fintype.card C : ℕ∞) := by
  classical
  let φ : G.linkEdgeSet u v → C := fun e ↦
    col ⟨e.1, ((Graph.mem_linkEdgeSet_iff G u v e.1).mp e.2).edge_mem⟩
  have hinj' : Function.Injective φ := by
    intro e₁ e₂ heq
    by_contra hne
    have h₁ := (Graph.mem_linkEdgeSet_iff G u v e₁.1).mp e₁.2
    have h₂ := (Graph.mem_linkEdgeSet_iff G u v e₂.1).mp e₂.2
    have hene : (⟨e₁.1, h₁.edge_mem⟩ : E(G)) ≠ ⟨e₂.1, h₂.edge_mem⟩ :=
      fun h ↦ hne (Subtype.ext (congrArg (fun z : E(G) ↦ z.1) h))
    exact hinj u v _ _ hene h₁ h₂ heq
  have : Finite (G.linkEdgeSet u v) := Finite.of_injective φ hinj'
  have hfin : (G.linkEdgeSet u v).Finite := Set.toFinite _
  rw [← hfin.cast_ncard_eq]
  norm_cast
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective φ hinj'

private lemma isProperlyColored_claim_aux {V E C : Type*} (G : Graph V E) [G.Loopless]
    [Fintype C] (hc : 3 ≤ Fintype.card C) (col : E(G) → C) (hV : V(G).Nonempty) [Finite V(G)]
    (hmult : ∀ u ∈ V(G), ∀ v ∈ V(G),
      (G.linkEdgeSet u v).encard ≤ ((Fintype.card C - 1 : ℕ) : ℕ∞))
    (hdeg : ∀ x ∈ V(G), ∀ i : C, V(G).ncard ≤ 2 * colorDegree G col i x) :
    ∀ x ∈ V(G),
      V(G).ncard + 1 ≤ 2 * dynamicDegree G (toLoopedGraph (⊤ : SimpleGraph C)) col x := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  let H := toLoopedGraph (⊤ : SimpleGraph C)
  intro x hx
  by_contra hlt
  change ¬ V(G).ncard + 1 ≤ 2 * dynamicDegree G H col x at hlt
  have hk_le : 2 * dynamicDegree G H col x ≤ V(G).ncard := by omega
  let PSet := {p : V(G) × C // p.1.1 ∈ colorNeighbors G col p.2 x}
  let eCol : PSet ≃ Σ i : C, {y : V(G) // y.1 ∈ colorNeighbors G col i x} :=
    { toFun := fun p ↦ ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
      invFun := fun s ↦ ⟨⟨s.2.1, s.1⟩, s.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  let eVert : PSet ≃ Σ y : V(G), {i : C // y.1 ∈ colorNeighbors G col i x} :=
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun s ↦ ⟨⟨s.1, s.2.1⟩, s.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hcol_card : ∀ i : C,
      Fintype.card {y : V(G) // y.1 ∈ colorNeighbors G col i x} = colorDegree G col i x := by
    intro i
    let hs := (Set.toFinite V(G)).subset (colorNeighbors_subset_vertexSet G col i x)
    rw [colorDegree_def, Set.ncard_eq_toFinset_card _ hs, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun y ↦ ⟨y.1.1, (hs.mem_toFinset).mpr y.2⟩
        invFun := fun z ↦ ⟨⟨z.1, colorNeighbors_subset_vertexSet G col i x
          ((hs.mem_toFinset).mp z.2)⟩, (hs.mem_toFinset).mp z.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcard_lower : Fintype.card C * V(G).ncard ≤ 2 * Fintype.card PSet := by
    have h1 : Fintype.card PSet = ∑ i : C, colorDegree G col i x := by
      rw [Fintype.card_congr eCol, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun i _ ↦ hcol_card i
    calc Fintype.card C * V(G).ncard
      _ = ∑ _ : C, V(G).ncard := by simp
      _ ≤ ∑ i : C, 2 * colorDegree G col i x := Finset.sum_le_sum fun i _ ↦ hdeg x hx i
      _ = 2 * ∑ i : C, colorDegree G col i x := (Finset.mul_sum _ _ _).symm
      _ = 2 * Fintype.card PSet := by rw [h1]
  let f : V(G) → ℕ := fun y ↦ Fintype.card {i : C // y.1 ∈ colorNeighbors G col i x}
  have hcard_eq_vert : Fintype.card PSet = ∑ y : V(G), f y := by
    rw [Fintype.card_congr eVert, Fintype.card_sigma]
  have hf_self : f ⟨x, hx⟩ = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun i ↦ by
      obtain ⟨e, he, -⟩ := (mem_colorNeighbors G col i.1 x x).mp i.2
      exact G.not_isLoopAt e.1 x he⟩
  have hf_dyn : ∀ y : V(G), f y ≤ Fintype.card C - 1 := by
    intro y
    have hm := (Set.encard_le_coe_iff_finite_ncard_le).mp (hmult x hx y.1 y.2)
    have : Fintype (G.linkEdgeSet x y.1) := hm.1.fintype
    have hinj : Function.Injective (fun i : {i : C // y.1 ∈ colorNeighbors G col i x} ↦
        let hex := (mem_colorNeighbors G col i.1 x y.1).mp i.2
        (⟨(Classical.choose hex).1,
          (Graph.mem_linkEdgeSet_iff G x y.1 _).mpr (Classical.choose_spec hex).1⟩ :
            G.linkEdgeSet x y.1)) := by
      intro i₁ i₂ heq
      have hspec₁ := Classical.choose_spec ((mem_colorNeighbors G col i₁.1 x y.1).mp i₁.2)
      have hspec₂ := Classical.choose_spec ((mem_colorNeighbors G col i₂.1 x y.1).mp i₂.2)
      have hval : (Classical.choose ((mem_colorNeighbors G col i₁.1 x y.1).mp i₁.2)).1 =
          (Classical.choose ((mem_colorNeighbors G col i₂.1 x y.1).mp i₂.2)).1 :=
        congrArg (fun z : G.linkEdgeSet x y.1 ↦ z.1) heq
      have he_eq : Classical.choose ((mem_colorNeighbors G col i₁.1 x y.1).mp i₁.2) =
          Classical.choose ((mem_colorNeighbors G col i₂.1 x y.1).mp i₂.2) :=
        Subtype.ext hval
      exact Subtype.ext (hspec₁.2.symm.trans (he_eq ▸ hspec₂.2))
    have hle : f y ≤ Fintype.card (G.linkEdgeSet x y.1) := Fintype.card_le_of_injective _ hinj
    have hlink_card : Fintype.card (G.linkEdgeSet x y.1) = (G.linkEdgeSet x y.1).ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hhm2 : (G.linkEdgeSet x y.1).ncard ≤ Fintype.card C - 1 := hm.2
    omega
  have hf_nondyn : ∀ y : V(G), ¬ IsDynamicEdgeSet G H col x y.1 → f y ≤ 1 := by
    intro y hnot
    rw [Fintype.card_le_one_iff_subsingleton]
    refine ⟨fun i₁ i₂ ↦ ?_⟩
    by_contra hne
    obtain ⟨e₁, he₁, hc₁⟩ := (mem_colorNeighbors G col i₁.1 x y.1).mp i₁.2
    obtain ⟨e₂, he₂, hc₂⟩ := (mem_colorNeighbors G col i₂.1 x y.1).mp i₂.2
    have hcol_ne : col e₁ ≠ col e₂ := fun h ↦ hne (Subtype.ext (hc₁.symm.trans (h.trans hc₂)))
    exact hnot ((isDynamicEdgeSet_top_iff G col x y.1).mpr ⟨e₁, e₂, he₁, he₂, hcol_ne⟩)
  let D : Finset V(G) := Finset.univ.filter fun y : V(G) ↦ IsDynamicEdgeSet G H col x y.1
  let ND : Finset V(G) :=
    Finset.univ.filter fun y : V(G) ↦ y.1 ≠ x ∧ ¬ IsDynamicEdgeSet G H col x y.1
  have hD_card : D.card = dynamicDegree G H col x := by
    rw [dynamicDegree_def, Set.ncard_eq_toFinset_card _
      ((Set.toFinite V(G)).subset (dynamicNeighbors_subset_vertexSet G H col x))]
    refine Finset.card_bij (fun y _ ↦ y.1) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ ?_)
    · rw [Finset.mem_filter] at hy
      exact (Set.Finite.mem_toFinset _).mpr hy.2
    · rw [Set.Finite.mem_toFinset, mem_dynamicNeighbors] at hz
      exact ⟨⟨z, dynamicNeighbors_subset_vertexSet G H col x hz⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
  have hpart_univ : Finset.univ = insert ⟨x, hx⟩ (D ∪ ND) := by
    ext y
    simp only [D, ND, Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      Subtype.ext_iff, true_and, true_iff]
    by_cases hyx : y.1 = x
    · exact Or.inl hyx
    · right
      by_cases hdyn : IsDynamicEdgeSet G H col x y.1
      · exact Or.inl hdyn
      · exact Or.inr ⟨hyx, hdyn⟩
  have hx_not_mem : (⟨x, hx⟩ : V(G)) ∉ D ∪ ND := by
    simp only [D, ND, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    exact ⟨isDynamicEdgeSet_not_self H col x, fun h ↦ h.1 rfl⟩
  have hD_ND_disj : Disjoint D ND := by
    rw [Finset.disjoint_left]
    intro y hyD hyND
    rw [Finset.mem_filter] at hyD hyND
    exact hyND.2.2 hyD.2
  have hcard_sum : 1 + D.card + ND.card = V(G).ncard := by
    have huniv_eq : (Finset.univ : Finset V(G)).card = V(G).ncard := by
      rw [Finset.card_univ, ← ncard_vertexSet_eq_fintypeCard G]
    rw [← huniv_eq, hpart_univ, Finset.card_insert_of_notMem hx_not_mem,
      Finset.card_union_of_disjoint hD_ND_disj]
    omega
  have hsum_upper : ∑ y : V(G), f y ≤ (Fintype.card C - 1) * D.card + ND.card := by
    calc ∑ y : V(G), f y
      _ = ∑ y ∈ insert (⟨x, hx⟩ : V(G)) (D ∪ ND), f y := by rw [← hpart_univ]
      _ = f ⟨x, hx⟩ + (∑ y ∈ D, f y + ∑ y ∈ ND, f y) := by
        rw [Finset.sum_insert hx_not_mem, Finset.sum_union hD_ND_disj]
      _ = ∑ y ∈ D, f y + ∑ y ∈ ND, f y := by rw [hf_self, Nat.zero_add]
      _ ≤ ∑ _ ∈ D, (Fintype.card C - 1) + ∑ _ ∈ ND, 1 := by
        gcongr with y hy y hy
        · exact hf_dyn y
        · rw [Finset.mem_filter] at hy
          exact hf_nondyn y hy.2.2
      _ = (Fintype.card C - 1) * D.card + ND.card := by
        simp [Finset.sum_const, smul_eq_mul, mul_comm]
  have hV_pos : 1 ≤ V(G).ncard := by
    obtain ⟨u₀, hu₀⟩ := hV
    exact (Set.ncard_pos (Set.toFinite V(G))).mpr ⟨u₀, hu₀⟩
  let c := Fintype.card C
  let n := V(G).ncard
  let k := dynamicDegree G H col x
  have hc3 : 3 ≤ c := hc
  have hcm1 : c - 1 = (c - 2) + 1 := by omega
  have hmul_ineq : (c - 2) * (2 * k) ≤ (c - 2) * n := Nat.mul_le_mul_left (c - 2) hk_le
  have hc_id : c * n = (c - 2) * n + 2 * n := by
    have hsplit : (c - 2) + 2 = c := by omega
    calc c * n
      _ = ((c - 2) + 2) * n := by rw [hsplit]
      _ = (c - 2) * n + 2 * n := add_mul (c - 2) 2 n
  have hfinal : c * n ≤ (c - 2) * n + 2 * D.card + 2 * ND.card := by
    have hstep : 2 * Fintype.card PSet ≤ 2 * ((c - 1) * D.card + ND.card) := by
      rw [hcard_eq_vert]
      exact Nat.mul_le_mul_left 2 hsum_upper
    have hcard_lower' : c * n ≤ 2 * Fintype.card PSet := hcard_lower
    calc c * n
      _ ≤ 2 * ((c - 1) * D.card + ND.card) := hcard_lower'.trans hstep
      _ = (c - 2) * (2 * k) + 2 * D.card + 2 * ND.card := by rw [hcm1, hD_card]; ring
      _ ≤ (c - 2) * n + 2 * D.card + 2 * ND.card := by omega
  have hcard_sum' : 1 + D.card + ND.card = n := hcard_sum
  have hV_pos' : 1 ≤ n := hV_pos
  omega

/-- **Color-degree claim**: if `3 ≤ Fintype.card C`, every vertex pair in a finite nonempty
loopless multigraph has at most `Fintype.card C - 1` parallel edges, and `|V(G)| ≤ 2 * δ_i(x)`
for every vertex `x` and every color `i : C`, then `|V(G)| + 1 ≤ 2 * δ_{dym}(x)` for every
`x ∈ V(G)`. -/
theorem dynamicDegree_dirac_colorDegree_claim (G : Graph V E) [G.Loopless] [Fintype C]
    (hc : 3 ≤ Fintype.card C) (col : E(G) → C) (hV : V(G).Nonempty) [Finite V(G)]
    (hmult : ∀ u ∈ V(G), ∀ v ∈ V(G),
      (G.linkEdgeSet u v).encard ≤ ((Fintype.card C - 1 : ℕ) : ℕ∞))
    (hdeg : ∀ x ∈ V(G), ∀ i : C, V(G).ncard ≤ 2 * colorDegree G col i x) :
    ∀ x ∈ V(G),
      V(G).ncard + 1 ≤ 2 * dynamicDegree G (toLoopedGraph (⊤ : SimpleGraph C)) col x :=
  isProperlyColored_claim_aux G hc col hV hmult hdeg

/-- **Color-degree properly colored Hamiltonian cycle theorem (general finite color type)**: if
`3 ≤ Fintype.card C`, every vertex pair in a finite nonempty loopless multigraph has at most
`Fintype.card C - 1` parallel edges, and `|V(G)| ≤ 2 * δ_i(x)` for every `x ∈ V(G)` and `i : C`,
then `G` admits a properly colored Hamiltonian cycle. -/
theorem properlyColoredHamiltonianCycle_of_colorDegree (G : Graph V E) [G.Loopless] [Fintype C]
    (hc : 3 ≤ Fintype.card C) (col : E(G) → C) (hV : V(G).Nonempty) [Finite V(G)]
    (hmult : ∀ u ∈ V(G), ∀ v ∈ V(G),
      (G.linkEdgeSet u v).encard ≤ ((Fintype.card C - 1 : ℕ) : ℕ∞))
    (hdeg : ∀ x ∈ V(G), ∀ i : C, V(G).ncard ≤ 2 * colorDegree G col i x) :
    ∃ (u : V) (Cy : G.Walk u u),
      isProperlyColoredCycle Cy col ∧ ∀ w ∈ V(G), w ∈ Cy.support := by
  have hclaim := dynamicDegree_dirac_colorDegree_claim G hc col hV hmult hdeg
  have hV_pos : 1 ≤ V(G).ncard := by
    obtain ⟨x₀, hx₀⟩ := hV
    exact (Set.ncard_pos (Set.toFinite V(G))).mpr ⟨x₀, hx₀⟩
  have hinc_all : ∀ x ∈ V(G), incidentColors G col x = Set.univ := by
    intro x hx
    ext i
    simp only [Set.mem_univ, iff_true, mem_incidentColors_iff_colorNeighbors_nonempty]
    have hci : 1 ≤ colorDegree G col i x := by
      have := hdeg x hx i
      omega
    rw [colorDegree_def] at hci
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  have h2 : ∀ u ∈ V(G), 2 ≤ (incidentColors G col u).ncard := by
    intro u hu
    rw [hinc_all u hu, Set.ncard_univ, Nat.card_eq_fintype_card]
    omega
  obtain ⟨x₀, hx₀⟩ := hV
  have h3 : ∃ x₀ ∈ V(G), 3 ≤ (incidentColors G col x₀).ncard := by
    refine ⟨x₀, hx₀, ?_⟩
    rw [hinc_all x₀ hx₀, Set.ncard_univ, Nat.card_eq_fintype_card]
    exact hc
  exact properlyColoredHamiltonianCycle_of_dirac G col h2 h3 hclaim

/-- **`Fin c`-colored specialization of `properlyColoredHamiltonianCycle_of_colorDegree`** for
`c`-edge-colored multigraphs (`3 ≤ c`). -/
theorem properlyColoredHamiltonianCycle_of_colorDegree_fin {c : ℕ} (hc : 3 ≤ c)
    (G : Graph V E) [G.Loopless] (col : E(G) → Fin c) (hV : V(G).Nonempty) [Finite V(G)]
    (hmult : ∀ u ∈ V(G), ∀ v ∈ V(G), (G.linkEdgeSet u v).encard ≤ ((c - 1 : ℕ) : ℕ∞))
    (hdeg : ∀ x ∈ V(G), ∀ i : Fin c, V(G).ncard ≤ 2 * colorDegree G col i x) :
    ∃ (u : V) (Cy : G.Walk u u),
      isProperlyColoredCycle Cy col ∧ ∀ w ∈ V(G), w ∈ Cy.support :=
  properlyColoredHamiltonianCycle_of_colorDegree G (by simpa using hc) col hV
    (by simpa using hmult) hdeg

end ColorDegreeDeletionAndDirac

end Papers.arxiv_2303_02548
