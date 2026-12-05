module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Gong, Zhi-Zhong Chen, Guohui Lin,
   Zhaohui Zhan, "An Approximation Algorithm for Covering Vertices by 4^+-Paths",
   arXiv:2304.12779, https://arxiv.org/abs/2304.12779. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12779.Phase1Step1

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Phase 1, Step 1.2: Completing $H$ and Lemma 3

This module formalizes Step 1.2 of Section 3.1 and **Lemma 3 (`lemma03`, `main.tex:400`)** of
Gong–Chen–Lin–Zhan (`arXiv:2304.12779`):

- Adding all edges `{u, v} ∈ E(G)` between outside vertices `u ∈ V(G) \ V(H)` and endpoints `v` of
  edge components of `H` transforms each edge component into an edge, a triangle, or a star while
  leaving `M` unchanged.
- `Phase1Result`: packages the resulting component decomposition `comps : List (HComp G)`,
  proving all four parts of Lemma 3 as well as `opt(G[V(B)]) = 0` for every bad component `B`
  (`Phase1Result.bad_no_geFourPath`, `Phase1Result.opt_bad_eq_zero`).

## Main definitions

- `HComp`: the four connected component types of `H` after Step 1.2 ($5$-path, edge, triangle,
  star), together with `HComp.isBad` (Definition 3), `HComp.IsAnchor` (Definition 7),
  `HComp.IsInternalNonMiddle`, and `HComp.IsStarSatellite`.
- `Phase1Result`: post-Step-1.2 graph `H` and maximum matching `M` satisfying Lemma 3.
- `step12`: executes Step 1.2 on any terminal `Phase11State`.

## Main results

- `step12`, `exists_phase1Result`: **Lemma 3** (`main.tex:400`).
- `Phase1Result.bad_no_geFourPath`, `Phase1Result.opt_bad_eq_zero`: no bad component contains a
  $4^+$-path in `G[V(B)]`.
-/

public section

namespace Papers.arxiv_2304_12779

open SimpleGraph

section Step12

variable {V : Type*}

/-- The four connected-component types of `H` after Step 1.2 (Lemma 3(2)). -/
inductive HComp (G : SimpleGraph V) where
  /-- A $5$-path component `v₁ - v₂ - v₃ - v₄ - v₅` with `{v₁, v₂}, {v₄, v₅} ∈ M`. -/
  | fivePath (p : FivePathComp G)
  /-- An edge component `{v, w}` with `{v, w} ∈ M`. -/
  | edge (e : EdgeComp G)
  /-- A triangle `{v, w, u}` with `{v, w} ∈ M` and outside vertex `u` adjacent to both `v, w`. -/
  | triangle (v w u : V) (nodup : [v, w, u].Nodup)
      (adj_vw : G.Adj v w) (adj_vu : G.Adj v u) (adj_wu : G.Adj w u)
  /-- A star with center `c`, matched satellite `mSat` (`{c, mSat} ∈ M`), and nonempty set
  `extraSats` of additional satellites (all adjacent to `c`). -/
  | star (c mSat : V) (extraSats : Set V)
      (hnonempty : extraSats.Nonempty)
      (hc_notMem : c ∉ extraSats) (hm_notMem : mSat ∉ extraSats)
      (adj_cm : G.Adj c mSat) (adj_extra : ∀ u ∈ extraSats, G.Adj c u)

/-- Vertex set of a post-Step-1.2 component of `H`. -/
def HComp.verts {G : SimpleGraph V} : HComp G → Set V
  | .fivePath p => p.verts
  | .edge e => e.verts
  | .triangle v w u _ _ _ _ => {v, w, u}
  | .star c mSat extraSats _ _ _ _ _ => insert c (insert mSat extraSats)

/-- Matched vertices `V(K) ∩ V(M)` inside a post-Step-1.2 component `K` of `H`. -/
def HComp.matchedVerts {G : SimpleGraph V} : HComp G → Set V
  | .fivePath p => {p.v₁, p.v₂, p.v₄, p.v₅}
  | .edge e => {e.v, e.w}
  | .triangle v w _ _ _ _ _ => {v, w}
  | .star c mSat _ _ _ _ _ _ => {c, mSat}

/-- The subgraph of `H` spanned by a component `K`. -/
def HComp.toSubgraph {G : SimpleGraph V} : HComp G → G.Subgraph
  | .fivePath p => p.toSubgraph
  | .edge e => e.toSubgraph
  | .triangle v w u _ hvw hvu hwu =>
    G.subgraphOfAdj hvw ⊔ G.subgraphOfAdj hvu ⊔ G.subgraphOfAdj hwu
  | .star c mSat extraSats _ _ _ hcm hextra =>
    { verts := insert c (insert mSat extraSats)
      Adj := fun x y =>
        (x = c ∧ (y = mSat ∨ y ∈ extraSats)) ∨ (y = c ∧ (x = mSat ∨ x ∈ extraSats))
      adj_sub := by
        rintro x y (⟨rfl, rfl | hy⟩ | ⟨rfl, rfl | hx⟩)
        exacts [hcm, hextra y hy, hcm.symm, (hextra x hx).symm]
      edge_vert := by
        rintro x y (⟨rfl, _⟩ | ⟨rfl, rfl | hx⟩)
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)
      symm := ⟨fun _ _ h => by rcases h with h | h; exacts [Or.inr h, Or.inl h]⟩ }

/-- The matching subgraph `M ∩ E(K)` inside a component `K`. -/
def HComp.matchingSubgraph {G : SimpleGraph V} : HComp G → G.Subgraph
  | .fivePath p => p.matchingSubgraph
  | .edge e => e.toSubgraph
  | .triangle _ _ _ _ hvw _ _ => G.subgraphOfAdj hvw
  | .star _ _ _ _ _ _ hcm _ => G.subgraphOfAdj hcm

/-- Predicate for a $5$-path component of `H`. -/
def HComp.isFivePath {G : SimpleGraph V} : HComp G → Prop
  | .fivePath _ => True
  | _ => False

/-- Predicate for a **bad component** of `H` (**Definition 3**, `main.tex:443`): not a $5$-path. -/
def HComp.isBad {G : SimpleGraph V} (K : HComp G) : Prop := ¬K.isFivePath

/-- Predicate for a triangle component of `H`. -/
def HComp.isTriangle {G : SimpleGraph V} : HComp G → Prop
  | .triangle _ _ _ _ _ _ _ => True
  | _ => False

/-- Predicate for a star component of `H`. -/
def HComp.isStar {G : SimpleGraph V} : HComp G → Prop
  | .star _ _ _ _ _ _ _ _ => True
  | _ => False

/-- Predicate for an edge component of `H`. -/
def HComp.isEdge {G : SimpleGraph V} : HComp G → Prop
  | .edge _ => True
  | _ => False

/-- `v` is an internal non-middle vertex (`v₂` or `v₄`) of a $5$-path component `K`. -/
def HComp.IsInternalNonMiddle {G : SimpleGraph V} : HComp G → V → Prop
  | .fivePath p, x => x = p.v₂ ∨ x = p.v₄
  | _, _ => False

/-- `v` is a satellite vertex of a star component `K`. -/
def HComp.IsStarSatellite {G : SimpleGraph V} : HComp G → V → Prop
  | .star _ mSat extraSats _ _ _ _ _, x => x = mSat ∨ x ∈ extraSats
  | _, _ => False

/-- `v` is an anchor candidate of `K` when `K` serves as a center element (Definition 7): any
vertex of a $5$-path or edge, or the unique center vertex of a star. -/
def HComp.IsAnchor {G : SimpleGraph V} : HComp G → V → Prop
  | .fivePath p, x => x ∈ p.verts
  | .edge e, x => x ∈ e.verts
  | .star c _ _ _ _ _ _ _, x => x = c
  | .triangle _ _ _ _ _ _ _, _ => False

/-- Equation lemmas for `HComp.verts`. -/
theorem HComp.verts_fivePath {G : SimpleGraph V} (p : FivePathComp G) :
    (HComp.fivePath p).verts = p.verts := by rfl

/-- Equation lemma for `HComp.verts` on an edge component. -/
theorem HComp.verts_edge {G : SimpleGraph V} (e : EdgeComp G) :
    (HComp.edge e).verts = e.verts := by rfl

/-- Equation lemma for `HComp.verts` on a triangle component. -/
theorem HComp.verts_triangle {G : SimpleGraph V} (v w u : V) (hnd : [v, w, u].Nodup)
    (hvw : G.Adj v w) (hvu : G.Adj v u) (hwu : G.Adj w u) :
    (HComp.triangle v w u hnd hvw hvu hwu).verts = {v, w, u} := by rfl

/-- Equation lemma for `HComp.verts` on a star component. -/
theorem HComp.verts_star {G : SimpleGraph V} (c mSat : V) (extraSats : Set V)
    (hne : extraSats.Nonempty) (hcn : c ∉ extraSats) (hmn : mSat ∉ extraSats)
    (hcm : G.Adj c mSat) (hextra : ∀ u ∈ extraSats, G.Adj c u) :
    (HComp.star c mSat extraSats hne hcn hmn hcm hextra).verts =
      insert c (insert mSat extraSats) := by rfl

/-- Characterization of `HComp.isBad`. -/
theorem HComp.isBad_iff {G : SimpleGraph V} {K : HComp G} : K.isBad ↔ ¬K.isFivePath := by rfl

/-- A $5$-path component satisfies `isFivePath`. -/
@[simp]
theorem HComp.isFivePath_fivePath {G : SimpleGraph V} (p : FivePathComp G) :
    (HComp.fivePath p).isFivePath := by trivial

/-- An edge component is bad. -/
@[simp]
theorem HComp.isBad_edge {G : SimpleGraph V} (e : EdgeComp G) : (HComp.edge e).isBad := by
  intro h; exact h

/-- A triangle component is bad. -/
@[simp]
theorem HComp.isBad_triangle {G : SimpleGraph V} (v w u : V) (hnd : [v, w, u].Nodup)
    (hvw : G.Adj v w) (hvu : G.Adj v u) (hwu : G.Adj w u) :
    (HComp.triangle v w u hnd hvw hvu hwu).isBad := by
  intro h; exact h

/-- A star component is bad. -/
@[simp]
theorem HComp.isBad_star {G : SimpleGraph V} (c mSat : V) (extraSats : Set V)
    (hne : extraSats.Nonempty) (hcn : c ∉ extraSats) (hmn : mSat ∉ extraSats)
    (hcm : G.Adj c mSat) (hextra : ∀ u ∈ extraSats, G.Adj c u) :
    (HComp.star c mSat extraSats hne hcn hmn hcm hextra).isBad := by
  intro h; exact h

/-- A triangle component satisfies `isTriangle`. -/
@[simp]
theorem HComp.isTriangle_triangle {G : SimpleGraph V} (v w u : V) (hnd : [v, w, u].Nodup)
    (hvw : G.Adj v w) (hvu : G.Adj v u) (hwu : G.Adj w u) :
    (HComp.triangle v w u hnd hvw hvu hwu).isTriangle := by trivial

/-- Adjacency characterization of `toSubgraph` on a $5$-path component. -/
theorem HComp.toSubgraph_fivePath_adj_iff {G : SimpleGraph V} {p : FivePathComp G} {x y : V} :
    (HComp.fivePath p).toSubgraph.Adj x y ↔ p.toSubgraph.Adj x y := by rfl

/-- Adjacency characterization of `toSubgraph` on an edge component. -/
theorem HComp.toSubgraph_edge_adj_iff {G : SimpleGraph V} {e : EdgeComp G} {x y : V} :
    (HComp.edge e).toSubgraph.Adj x y ↔ e.toSubgraph.Adj x y := by rfl

/-- Adjacency characterization of `toSubgraph` on a triangle component. -/
theorem HComp.toSubgraph_triangle_adj_iff {G : SimpleGraph V} {v w u : V} {hnd : [v, w, u].Nodup}
    {hvw : G.Adj v w} {hvu : G.Adj v u} {hwu : G.Adj w u} {x y : V} :
    (HComp.triangle v w u hnd hvw hvu hwu).toSubgraph.Adj x y ↔
      s(x, y) = s(v, w) ∨ s(x, y) = s(v, u) ∨ s(x, y) = s(w, u) := by
  simp only [HComp.toSubgraph, Subgraph.sup_adj, subgraphOfAdj_adj, Sym2.eq_iff, or_assoc]
  constructor <;>
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    simp

/-- Adjacency characterization of `toSubgraph` on a star component. -/
theorem HComp.toSubgraph_star_adj_iff {G : SimpleGraph V} {c mSat : V} {extraSats : Set V}
    {hne : extraSats.Nonempty} {hcn : c ∉ extraSats} {hmn : mSat ∉ extraSats}
    {hcm : G.Adj c mSat} {hextra : ∀ u ∈ extraSats, G.Adj c u} {x y : V} :
    (HComp.star c mSat extraSats hne hcn hmn hcm hextra).toSubgraph.Adj x y ↔
      (x = c ∧ (y = mSat ∨ y ∈ extraSats)) ∨ (y = c ∧ (x = mSat ∨ x ∈ extraSats)) := by rfl

/-- A $5$-path component is not a triangle. -/
theorem HComp.not_isTriangle_of_isFivePath {G : SimpleGraph V} {K : HComp G}
    (h5 : K.isFivePath) : ¬K.isTriangle := by
  cases K with
  | fivePath _ => intro h; exact h
  | edge _ => exact h5.elim
  | triangle _ _ _ _ _ _ _ => exact h5.elim
  | star _ _ _ _ _ _ _ _ => exact h5.elim

/-- Every vertex of a $5$-path component is an anchor candidate. -/
theorem HComp.isAnchor_of_isFivePath {G : SimpleGraph V} {K : HComp G} {v : V}
    (h5 : K.isFivePath) (hv : v ∈ K.verts) : K.IsAnchor v := by
  cases K with
  | fivePath _ => exact hv
  | edge _ => exact h5.elim
  | triangle _ _ _ _ _ _ _ => exact h5.elim
  | star _ _ _ _ _ _ _ _ => exact h5.elim

/-- Every vertex of an edge component is an anchor candidate. -/
theorem HComp.isAnchor_of_isEdge {G : SimpleGraph V} {K : HComp G} {v : V}
    (he : K.isEdge) (hv : v ∈ K.verts) : K.IsAnchor v := by
  cases K with
  | fivePath _ => exact he.elim
  | edge _ => exact hv
  | triangle _ _ _ _ _ _ _ => exact he.elim
  | star _ _ _ _ _ _ _ _ => exact he.elim

/-- No vertex of a triangle component is an anchor candidate. -/
theorem HComp.not_isTriangle_of_isAnchor {G : SimpleGraph V} {K : HComp G} {v : V}
    (hv : K.IsAnchor v) : ¬K.isTriangle := by
  cases K with
  | fivePath _ => intro h; exact h
  | edge _ => intro h; exact h
  | triangle _ _ _ _ _ _ _ => exact hv.elim
  | star _ _ _ _ _ _ _ _ => intro h; exact h

/-- Every anchor of a star component is its center vertex (and belongs to `K.matchedVerts`). -/
theorem HComp.isAnchor_star_iff {G : SimpleGraph V} {c mSat : V} {extraSats : Set V}
    {hne : extraSats.Nonempty} {hcn : c ∉ extraSats} {hmn : mSat ∉ extraSats}
    {hcm : G.Adj c mSat} {hextra : ∀ u ∈ extraSats, G.Adj c u} {v : V} :
    (HComp.star c mSat extraSats hne hcn hmn hcm hextra).IsAnchor v ↔ v = c := by rfl

/-- Characterization of `HComp.IsStarSatellite` on a star component. -/
theorem HComp.isStarSatellite_star_iff {G : SimpleGraph V} {c mSat : V} {extraSats : Set V}
    {hne : extraSats.Nonempty} {hcn : c ∉ extraSats} {hmn : mSat ∉ extraSats}
    {hcm : G.Adj c mSat} {hextra : ∀ u ∈ extraSats, G.Adj c u} {v : V} :
    (HComp.star c mSat extraSats hne hcn hmn hcm hextra).IsStarSatellite v ↔
      v = mSat ∨ v ∈ extraSats := by rfl

/-- Characterization of `HComp.IsInternalNonMiddle` on a $5$-path component. -/
theorem HComp.isInternalNonMiddle_fivePath_iff {G : SimpleGraph V} {p : FivePathComp G} {v : V} :
    (HComp.fivePath p).IsInternalNonMiddle v ↔ v = p.v₂ ∨ v = p.v₄ := by rfl

/-- Characterization of `HComp.IsAnchor` on a $5$-path component. -/
theorem HComp.isAnchor_fivePath_iff {G : SimpleGraph V} {p : FivePathComp G} {v : V} :
    (HComp.fivePath p).IsAnchor v ↔ v ∈ p.verts := by rfl

/-- Characterization of `HComp.IsAnchor` on an edge component. -/
theorem HComp.isAnchor_edge_iff {G : SimpleGraph V} {e : EdgeComp G} {v : V} :
    (HComp.edge e).IsAnchor v ↔ v ∈ e.verts := by rfl

/-- Characterization of `HComp.matchedVerts` on a $5$-path component. -/
theorem HComp.matchedVerts_fivePath {G : SimpleGraph V} (p : FivePathComp G) :
    (HComp.fivePath p).matchedVerts = {p.v₁, p.v₂, p.v₄, p.v₅} := by rfl

/-- Characterization of `HComp.matchedVerts` on an edge component. -/
theorem HComp.matchedVerts_edge {G : SimpleGraph V} (e : EdgeComp G) :
    (HComp.edge e).matchedVerts = {e.v, e.w} := by rfl

/-- Characterization of `HComp.matchedVerts` on a triangle component. -/
theorem HComp.matchedVerts_triangle {G : SimpleGraph V} (v w u : V) (hnd : [v, w, u].Nodup)
    (hvw : G.Adj v w) (hvu : G.Adj v u) (hwu : G.Adj w u) :
    (HComp.triangle v w u hnd hvw hvu hwu).matchedVerts = {v, w} := by rfl

/-- Characterization of `HComp.matchedVerts` on a star component. -/
theorem HComp.matchedVerts_star {G : SimpleGraph V} (c mSat : V) (extraSats : Set V)
    (hne : extraSats.Nonempty) (hcn : c ∉ extraSats) (hmn : mSat ∉ extraSats)
    (hcm : G.Adj c mSat) (hextra : ∀ u ∈ extraSats, G.Adj c u) :
    (HComp.star c mSat extraSats hne hcn hmn hcm hextra).matchedVerts = {c, mSat} := by rfl

/-- Every anchor candidate of `K` belongs to `K.verts`. -/
theorem HComp.mem_verts_of_isAnchor {G : SimpleGraph V} {K : HComp G} {v : V}
    (hv : K.IsAnchor v) : v ∈ K.verts := by
  cases K with
  | fivePath p => exact hv
  | edge e => exact hv
  | triangle _ _ _ _ _ _ _ => exact hv.elim
  | star c _ _ _ _ _ _ _ =>
    change v = c at hv
    rw [hv]
    exact Set.mem_insert c _

/-- Every internal non-middle vertex of `K` belongs to `K.verts` and implies `K.isFivePath`. -/
theorem HComp.isFivePath_of_isInternalNonMiddle {G : SimpleGraph V} {K : HComp G} {v : V}
    (hv : K.IsInternalNonMiddle v) : K.isFivePath ∧ v ∈ K.verts := by
  cases K with
  | fivePath p =>
    refine ⟨trivial, ?_⟩
    rcases hv with rfl | rfl <;> simp [HComp.verts, FivePathComp.verts_eq]
  | edge _ => exact hv.elim
  | triangle _ _ _ _ _ _ _ => exact hv.elim
  | star _ _ _ _ _ _ _ _ => exact hv.elim

/-- Every non-anchor vertex of a non-triangle component `K` is a star satellite. -/
theorem HComp.isStarSatellite_of_not_isAnchor {G : SimpleGraph V} {K : HComp G} {v : V}
    (hv : v ∈ K.verts) (hntri : ¬K.isTriangle) (hna : ¬K.IsAnchor v) :
    K.IsStarSatellite v := by
  cases K with
  | fivePath _ => exact absurd hv hna
  | edge _ => exact absurd hv hna
  | triangle _ _ _ _ _ _ _ => exact absurd trivial hntri
  | star c _ _ _ _ _ _ _ =>
    rcases hv with rfl | hv'
    · exact absurd rfl hna
    · exact hv'

/-- A $5$-path component has `4` matched vertices. -/
theorem HComp.ncard_matchedVerts_of_isFivePath {G : SimpleGraph V} {K : HComp G}
    (h5 : K.isFivePath) : K.matchedVerts.ncard = 4 := by
  cases K with
  | fivePath p =>
    simp only [HComp.matchedVerts]
    have hnd := p.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have h12 : ({p.v₁, p.v₂} : Set V).ncard = 2 := Set.ncard_pair hnd.1.1
    have h45 : ({p.v₄, p.v₅} : Set V).ncard = 2 := Set.ncard_pair hnd.2.2.2.1
    have hd : Disjoint ({p.v₁, p.v₂} : Set V) {p.v₄, p.v₅} := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact hnd.1.2.2.1 h
      · exact hnd.1.2.2.2 h
      · exact hnd.2.1.2.1 h
      · exact hnd.2.1.2.2 h
    have hun : ({p.v₁, p.v₂, p.v₄, p.v₅} : Set V) = {p.v₁, p.v₂} ∪ {p.v₄, p.v₅} := by
      ext x; simp; tauto
    rw [hun, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), h12, h45]
  | edge _ => exact h5.elim
  | triangle _ _ _ _ _ _ _ => exact h5.elim
  | star _ _ _ _ _ _ _ _ => exact h5.elim

/-- Every bad component has `2` matched vertices. -/
theorem HComp.ncard_matchedVerts_of_isBad {G : SimpleGraph V} {K : HComp G}
    (hbad : K.isBad) : K.matchedVerts.ncard = 2 := by
  cases K with
  | fivePath _ => exact absurd trivial hbad
  | edge e => exact Set.ncard_pair e.adj.ne
  | triangle _ _ _ _ hvw _ _ => exact Set.ncard_pair hvw.ne
  | star _ _ _ _ _ _ hcm _ => exact Set.ncard_pair hcm.ne

/-- The vertex set of `K.toSubgraph` equals `K.verts`. -/
theorem HComp.verts_toSubgraph {G : SimpleGraph V} (K : HComp G) :
    K.toSubgraph.verts = K.verts := by
  cases K with
  | fivePath p => exact p.verts_toSubgraph
  | edge e =>
    simp [HComp.toSubgraph, EdgeComp.toSubgraph_eq, HComp.verts, EdgeComp.verts_eq,
      subgraphOfAdj_verts]
  | triangle v w u _ _ _ _ =>
    ext x
    simp [HComp.toSubgraph, HComp.verts, subgraphOfAdj_verts]
    tauto
  | star _ _ _ _ _ _ _ _ => rfl

/-- The vertex set of `K.matchingSubgraph` equals `K.matchedVerts`. -/
theorem HComp.verts_matchingSubgraph {G : SimpleGraph V} (K : HComp G) :
    K.matchingSubgraph.verts = K.matchedVerts := by
  cases K with
  | fivePath p => exact p.verts_matchingSubgraph
  | edge e =>
    simp [HComp.matchingSubgraph, EdgeComp.toSubgraph_eq, HComp.matchedVerts, subgraphOfAdj_verts]
  | triangle _ _ _ _ _ _ _ =>
    simp [HComp.matchingSubgraph, HComp.matchedVerts, subgraphOfAdj_verts]
  | star _ _ _ _ _ _ _ _ =>
    simp [HComp.matchingSubgraph, HComp.matchedVerts, subgraphOfAdj_verts]

/-- `K.matchingSubgraph` is always a matching. -/
theorem HComp.isMatching_matchingSubgraph {G : SimpleGraph V} (K : HComp G) :
    K.matchingSubgraph.IsMatching := by
  cases K with
  | fivePath p => exact p.isMatching_matchingSubgraph
  | edge e => exact e.isMatching_toSubgraph
  | triangle v w _ _ hvw _ _ =>
    have h := EdgeComp.isMatching_toSubgraph ⟨v, w, hvw⟩
    rwa [EdgeComp.toSubgraph_eq] at h
  | star c mSat _ _ _ _ hcm _ =>
    have h := EdgeComp.isMatching_toSubgraph ⟨c, mSat, hcm⟩
    rwa [EdgeComp.toSubgraph_eq] at h

/-- `K.matchingSubgraph ≤ K.toSubgraph`. -/
theorem HComp.matchingSubgraph_le {G : SimpleGraph V} (K : HComp G) :
    K.matchingSubgraph ≤ K.toSubgraph := by
  cases K with
  | fivePath p => exact p.matchingSubgraph_le
  | edge e => exact le_refl _
  | triangle _ _ _ _ _ _ _ => exact le_trans le_sup_left le_sup_left
  | star c mSat extraSats _ _ _ hcm _ =>
    constructor
    · intro x hx
      simp only [HComp.matchingSubgraph, subgraphOfAdj_verts, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · intro x y hxy
      simp only [HComp.matchingSubgraph, subgraphOfAdj_adj, Sym2.eq_iff] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exact Or.inr ⟨rfl, Or.inl rfl⟩

/-- Every component `K` of `H` is connected as a subgraph of `G`. -/
theorem HComp.connected {G : SimpleGraph V} (K : HComp G) : K.toSubgraph.Connected := by
  cases K with
  | fivePath p =>
    have hv1 : p.v₁ ∈ p.toSubgraph.verts := by
      rw [p.verts_toSubgraph, p.verts_eq]; simp
    have hv2 : p.v₂ ∈ p.toSubgraph.verts := by
      rw [p.verts_toSubgraph, p.verts_eq]; simp
    have hv3 : p.v₃ ∈ p.toSubgraph.verts := by
      rw [p.verts_toSubgraph, p.verts_eq]; simp
    have hv4 : p.v₄ ∈ p.toSubgraph.verts := by
      rw [p.verts_toSubgraph, p.verts_eq]; simp
    have hv5 : p.v₅ ∈ p.toSubgraph.verts := by
      rw [p.verts_toSubgraph, p.verts_eq]; simp
    have h12 : p.toSubgraph.coe.Adj ⟨p.v₁, hv1⟩ ⟨p.v₂, hv2⟩ := p.toSubgraph_adj₁₂
    have h23 : p.toSubgraph.coe.Adj ⟨p.v₂, hv2⟩ ⟨p.v₃, hv3⟩ := p.toSubgraph_adj₂₃
    have h34 : p.toSubgraph.coe.Adj ⟨p.v₃, hv3⟩ ⟨p.v₄, hv4⟩ := p.toSubgraph_adj₃₄
    have h45 : p.toSubgraph.coe.Adj ⟨p.v₄, hv4⟩ ⟨p.v₅, hv5⟩ := p.toSubgraph_adj₄₅
    have hreach : ∀ x (hx : x ∈ p.toSubgraph.verts),
        p.toSubgraph.coe.Reachable ⟨p.v₁, hv1⟩ ⟨x, hx⟩ := by
      intro x hx
      have hx' : x ∈ ({p.v₁, p.v₂, p.v₃, p.v₄, p.v₅} : Set V) := by
        rwa [p.verts_toSubgraph, p.verts_eq] at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      rcases hx' with rfl | rfl | rfl | rfl | rfl
      · exact Reachable.refl _
      · exact h12.reachable
      · exact h12.reachable.trans h23.reachable
      · exact (h12.reachable.trans h23.reachable).trans h34.reachable
      · exact ((h12.reachable.trans h23.reachable).trans h34.reachable).trans h45.reachable
    exact ⟨{ preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => (hreach a ha).symm.trans (hreach b hb)
             nonempty := ⟨⟨p.v₁, hv1⟩⟩ }⟩
  | edge e =>
    have hv : e.v ∈ e.toSubgraph.verts := by
      rw [EdgeComp.toSubgraph_eq, subgraphOfAdj_verts]; simp
    have hw : e.w ∈ e.toSubgraph.verts := by
      rw [EdgeComp.toSubgraph_eq, subgraphOfAdj_verts]; simp
    have hvw : e.toSubgraph.coe.Adj ⟨e.v, hv⟩ ⟨e.w, hw⟩ := by
      change e.toSubgraph.Adj e.v e.w
      rw [EdgeComp.toSubgraph_eq, subgraphOfAdj_adj]
    refine ⟨{ preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_
              nonempty := ⟨⟨e.v, hv⟩⟩ }⟩
    have ha' : a = e.v ∨ a = e.w := by
      simpa [HComp.toSubgraph, EdgeComp.toSubgraph_eq, subgraphOfAdj_verts] using ha
    have hb' : b = e.v ∨ b = e.w := by
      simpa [HComp.toSubgraph, EdgeComp.toSubgraph_eq, subgraphOfAdj_verts] using hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact Reachable.refl _
    · exact hvw.reachable
    · exact hvw.symm.reachable
    · exact Reachable.refl _
  | triangle v w u hnd hvw hvu hwu =>
    let T := (HComp.triangle v w u hnd hvw hvu hwu).toSubgraph
    have hv : v ∈ T.verts := by simp [T, HComp.toSubgraph, subgraphOfAdj_verts]
    have hw : w ∈ T.verts := by simp [T, HComp.toSubgraph, subgraphOfAdj_verts]
    have hu : u ∈ T.verts := by simp [T, HComp.toSubgraph, subgraphOfAdj_verts]
    have hvw' : T.coe.Adj ⟨v, hv⟩ ⟨w, hw⟩ := Or.inl (Or.inl (by simp [subgraphOfAdj_adj]))
    have hvu' : T.coe.Adj ⟨v, hv⟩ ⟨u, hu⟩ := Or.inl (Or.inr (by simp [subgraphOfAdj_adj]))
    have hreach : ∀ x (hx : x ∈ T.verts), T.coe.Reachable ⟨v, hv⟩ ⟨x, hx⟩ := by
      intro x hx
      rw [HComp.verts_toSubgraph] at hx
      simp only [HComp.verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact Reachable.refl _
      · exact hvw'.reachable
      · exact hvu'.reachable
    have : Nonempty T.verts := ⟨⟨v, hv⟩⟩
    exact ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => (hreach a ha).symm.trans (hreach b hb)⟩⟩
  | star c mSat extraSats hne hcn hmn hcm hextra =>
    let S := (HComp.star c mSat extraSats hne hcn hmn hcm hextra).toSubgraph
    have hc : c ∈ S.verts := Set.mem_insert _ _
    have hreach : ∀ x (hx : x ∈ S.verts), S.coe.Reachable ⟨c, hc⟩ ⟨x, hx⟩ := by
      intro x hx
      rcases hx with rfl | hx
      · exact Reachable.refl _
      · have hadj : S.coe.Adj ⟨c, hc⟩ ⟨x, Set.mem_insert_of_mem c hx⟩ := Or.inl ⟨rfl, hx⟩
        exact hadj.reachable
    have : Nonempty S.verts := ⟨⟨c, hc⟩⟩
    exact ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => (hreach a ha).symm.trans (hreach b hb)⟩⟩

/-- Every component of `H` has at least `2` vertices. -/
theorem HComp.two_le_ncard_verts [Finite V] {G : SimpleGraph V} (K : HComp G) :
    2 ≤ K.verts.ncard := by
  have hsub : K.matchedVerts ⊆ K.verts := by
    rw [← K.verts_matchingSubgraph, ← K.verts_toSubgraph]
    exact K.matchingSubgraph_le.1
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  by_cases h5 : K.isFivePath
  · have hm := K.ncard_matchedVerts_of_isFivePath h5; omega
  · have hm := K.ncard_matchedVerts_of_isBad h5; omega

/-- Result of Phase 1 (Steps 1.1–1.2) capturing all four statements of **Lemma 3 (`lemma03`,
`main.tex:400`)**, together with the induced non-adjacency inside stars (`opt(G[V(B)]) = 0`). -/
structure Phase1Result (G : SimpleGraph V) where
  /-- The connected components of `H` after Step 1.2. -/
  comps : List (HComp G)
  /-- Distinct components of `H` are pairwise vertex-disjoint. -/
  comps_disjoint : comps.Pairwise fun K₁ K₂ => Disjoint K₁.verts K₂.verts
  /-- Statement 1: `M` is a maximum matching of `G`. -/
  isMaximumMatching : (comps.map HComp.matchingSubgraph).foldr (· ⊔ ·) ⊥ |>.IsMaximumMatching
  /-- Statement 3: edges leaving a star satellite or a triangle go only to an internal
  non-middle vertex of a $5$-path component. -/
  adj_starSat_or_triangle :
    ∀ K₁ ∈ comps, ∀ K₂ ∈ comps, K₁ ≠ K₂ →
      ∀ v₁ ∈ K₁.verts, ∀ v₂ ∈ K₂.verts, G.Adj v₁ v₂ →
        (K₁.IsStarSatellite v₁ ∨ K₁.isTriangle) → K₂.IsInternalNonMiddle v₂
  /-- Statement 4: every neighbor of a vertex outside `V(H)` is an internal non-middle vertex
  of a $5$-path component of `H`. -/
  adj_outside :
    ∀ u, u ∉ (⋃ K ∈ comps, K.verts) → ∀ v, G.Adj u v →
      ∃ K ∈ comps, K.IsInternalNonMiddle v
  /-- Inside any star component of `H`, satellites form an independent set in `G` (needed for
  `opt(G[V(B)]) = 0` in Lemmas 5 and 17). -/
  star_sats_indep :
    ∀ K ∈ comps, ∀ x y, K.IsStarSatellite x → K.IsStarSatellite y → ¬G.Adj x y

/-- The subgraph `H` of a `Phase1Result`. -/
def Phase1Result.subgraph {G : SimpleGraph V} (res : Phase1Result G) : G.Subgraph :=
  (res.comps.map HComp.toSubgraph).foldr (· ⊔ ·) ⊥

/-- The maximum matching `M` of a `Phase1Result`. -/
def Phase1Result.matching {G : SimpleGraph V} (res : Phase1Result G) : G.Subgraph :=
  (res.comps.map HComp.matchingSubgraph).foldr (· ⊔ ·) ⊥

/-- The vertex set `V(H)` of a `Phase1Result`. -/
def Phase1Result.verts {G : SimpleGraph V} (res : Phase1Result G) : Set V :=
  ⋃ K ∈ res.comps, K.verts

/-- Membership characterization of `res.verts`. -/
theorem Phase1Result.mem_verts_iff {G : SimpleGraph V} (res : Phase1Result G) (x : V) :
    x ∈ res.verts ↔ ∃ K ∈ res.comps, x ∈ K.verts := by
  simp [Phase1Result.verts]

/-- `res.matching` is a maximum matching of `G`. -/
theorem Phase1Result.matching_isMaximumMatching {G : SimpleGraph V} (res : Phase1Result G) :
    res.matching.IsMaximumMatching := res.isMaximumMatching

/-- `res.subgraph.verts = res.verts`. -/
theorem Phase1Result.verts_subgraph {G : SimpleGraph V} (res : Phase1Result G) :
    res.subgraph.verts = res.verts := by
  ext x
  simp only [Phase1Result.subgraph, Phase1Result.verts, verts_foldr_sup, Set.mem_iUnion,
    List.mem_map, exists_prop]
  constructor
  · rintro ⟨S, ⟨K, hK, rfl⟩, hx⟩
    exact ⟨K, hK, K.verts_toSubgraph ▸ hx⟩
  · rintro ⟨K, hK, hx⟩
    exact ⟨K.toSubgraph, ⟨K, hK, rfl⟩, K.verts_toSubgraph.symm ▸ hx⟩

/-- `res.matching.verts = ⋃ K ∈ res.comps, K.matchedVerts`. -/
theorem Phase1Result.verts_matching {G : SimpleGraph V} (res : Phase1Result G) :
    res.matching.verts = ⋃ K ∈ res.comps, K.matchedVerts := by
  ext x
  simp only [Phase1Result.matching, verts_foldr_sup, Set.mem_iUnion, List.mem_map, exists_prop]
  constructor
  · rintro ⟨S, ⟨K, hK, rfl⟩, hx⟩
    exact ⟨K, hK, K.verts_matchingSubgraph ▸ hx⟩
  · rintro ⟨K, hK, hx⟩
    exact ⟨K.matchingSubgraph, ⟨K, hK, rfl⟩, K.verts_matchingSubgraph.symm ▸ hx⟩

/-- `res.matching ≤ res.subgraph`. -/
theorem Phase1Result.matching_le_subgraph {G : SimpleGraph V} (res : Phase1Result G) :
    res.matching ≤ res.subgraph :=
  foldr_sup_le_foldr_sup res.comps _ _ fun K _ => K.matchingSubgraph_le

/-- Distinct components in `res.comps` are vertex-disjoint. -/
theorem Phase1Result.disjoint_comps {G : SimpleGraph V} (res : Phase1Result G)
    {K₁ K₂ : HComp G} (h₁ : K₁ ∈ res.comps) (h₂ : K₂ ∈ res.comps) (hne : K₁ ≠ K₂) :
    Disjoint K₁.verts K₂.verts := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
  have hij : i ≠ j := by rintro rfl; exact hne rfl
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact List.pairwise_iff_getElem.mp res.comps_disjoint i j hi hj hlt
  · exact (List.pairwise_iff_getElem.mp res.comps_disjoint j i hj hi hgt).symm

/-- `res.comps` is duplicate-free. -/
theorem Phase1Result.nodup_comps [Finite V] {G : SimpleGraph V} (res : Phase1Result G) :
    res.comps.Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  refine res.comps_disjoint.imp fun {K₁ K₂} hdisj heq => ?_
  subst heq
  have hpos : K₁.verts.ncard ≠ 0 := by have := K₁.two_le_ncard_verts; omega
  obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero hpos
  exact Set.disjoint_left.mp hdisj hv hv

/-- Every vertex in `res.verts` belongs to a unique component in `res.comps`. -/
theorem Phase1Result.existsUnique_comp {G : SimpleGraph V} (res : Phase1Result G)
    {v : V} (hv : v ∈ res.verts) : ∃! K, K ∈ res.comps ∧ v ∈ K.verts := by
  obtain ⟨K, hK, hvK⟩ := (res.mem_verts_iff v).mp hv
  refine ⟨K, ⟨hK, hvK⟩, ?_⟩
  rintro K' ⟨hK', hvK'⟩
  by_contra hne
  exact Set.disjoint_left.mp (res.disjoint_comps hK' hK hne) hvK' hvK

/-- Two vertices of `res.subgraph` are adjacent in `res.subgraph` iff they are adjacent in the
same component `K ∈ res.comps`. -/
theorem Phase1Result.subgraph_adj_iff {G : SimpleGraph V} (res : Phase1Result G) (x y : V) :
    res.subgraph.Adj x y ↔ ∃ K ∈ res.comps, K.toSubgraph.Adj x y := by
  simp only [Phase1Result.subgraph, adj_foldr_sup, List.mem_map]
  constructor
  · rintro ⟨S, ⟨K, hK, rfl⟩, hxy⟩; exact ⟨K, hK, hxy⟩
  · rintro ⟨K, hK, hxy⟩; exact ⟨K.toSubgraph, ⟨K, hK, rfl⟩, hxy⟩

/-- Every bad component `B` of `H` contains no $4^+$-path in `G[V(B)]`, so `opt(G[V(B)]) = 0`. -/
theorem Phase1Result.bad_no_geFourPath [Finite V] {G : SimpleGraph V} (res : Phase1Result G)
    {B : HComp G} (hB : B ∈ res.comps) (hbad : B.isBad) :
    ∀ P : (G.induce B.verts).Subgraph, ¬IsGeKPath (G.induce B.verts) 4 P := by
  intro P hP
  obtain ⟨u, v, p, hp, hlen, rfl⟩ := isGeKPath_iff.mp hP
  cases B with
  | fivePath _ => exact hbad trivial
  | edge e =>
    have h4 : 4 ≤ p.toSubgraph.verts.ncard := by
      rw [ncard_verts_toSubgraph_of_isPath hp]; exact hlen
    have hle : p.toSubgraph.verts.ncard ≤ (HComp.edge e).verts.ncard := by
      have h := Set.ncard_le_ncard (Set.subset_univ p.toSubgraph.verts) Set.finite_univ
      simpa [Set.ncard_univ, Set.ncard_coe_finset] using h
    have hce2 : (HComp.edge e).verts.ncard = 2 := by
      rw [HComp.verts_edge, EdgeComp.verts_eq]
      exact Set.ncard_pair e.adj.ne
    omega
  | triangle a b c hnd hvw hvu hwu =>
    classical
    have h4 : 4 ≤ p.toSubgraph.verts.ncard := by
      rw [ncard_verts_toSubgraph_of_isPath hp]; exact hlen
    have hle : p.toSubgraph.verts.ncard ≤
        (HComp.triangle a b c hnd hvw hvu hwu).verts.ncard := by
      have h := Set.ncard_le_ncard (Set.subset_univ p.toSubgraph.verts) Set.finite_univ
      simpa [Set.ncard_univ] using h
    have hc3 : (HComp.triangle a b c hnd hvw hvu hwu).verts.ncard ≤ 3 := by
      rw [HComp.verts_triangle]
      have h1 : ({a, b, c} : Set V) = (([a, b, c] : List V).toFinset : Set V) := by
        ext x; simp
      rw [h1, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]
      simp
    omega
  | star c mSat extraSats hne hcn hmn hcm hextra =>
    let K := HComp.star c mSat extraSats hne hcn hmn hcm hextra
    have hvp : IsVertexPath (G.induce K.verts) p.support := IsVertexPath.of_walk_isPath hp
    have hvp' := isVertexPath_iff.mp hvp
    have hlen4 : 4 ≤ p.support.length := by rw [Walk.length_support]; exact hlen
    match hs : p.support with
    | [] | [_] | [_, _] | [_, _, _] => simp [hs] at hlen4
    | x₀ :: x₁ :: x₂ :: x₃ :: rest =>
      have hnd : (x₀ :: x₁ :: x₂ :: x₃ :: rest).Nodup := hs ▸ hvp'.1
      have hch : (x₀ :: x₁ :: x₂ :: x₃ :: rest).IsChain (G.induce K.verts).Adj := hs ▸ hvp'.2.1
      have hadj01 : G.Adj x₀.1 x₁.1 := (List.IsChain.rel hch : (G.induce K.verts).Adj x₀ x₁)
      have hadj12 : G.Adj x₁.1 x₂.1 :=
        (List.IsChain.rel (List.IsChain.tail hch) : (G.induce K.verts).Adj x₁ x₂)
      have hadj23 : G.Adj x₂.1 x₃.1 :=
        (List.IsChain.rel (List.IsChain.tail (List.IsChain.tail hch)) :
          (G.induce K.verts).Adj x₂ x₃)
      have hsat_of_ne : ∀ z : K.verts, z.1 ≠ c → K.IsStarSatellite z.1 := by
        intro z hzc
        rcases z.2 with hz | hz
        · exact absurd hz hzc
        · exact hz
      by_cases hx0 : x₀.1 = c
      · have hx1 : x₁.1 ≠ c := fun h => by
          have : x₀ = x₁ := Subtype.ext (hx0.trans h.symm)
          exact (List.nodup_cons.mp hnd).1 (this ▸ List.mem_cons_self)
        have hx2 : x₂.1 ≠ c := fun h => by
          have : x₀ = x₂ := Subtype.ext (hx0.trans h.symm)
          exact (List.nodup_cons.mp hnd).1 (this ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        exact res.star_sats_indep K hB x₁.1 x₂.1 (hsat_of_ne x₁ hx1) (hsat_of_ne x₂ hx2) hadj12
      · by_cases hx1 : x₁.1 = c
        · have hx2 : x₂.1 ≠ c := fun h => by
            have : x₁ = x₂ := Subtype.ext (hx1.trans h.symm)
            exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (this ▸ List.mem_cons_self)
          have hx3 : x₃.1 ≠ c := fun h => by
            have : x₁ = x₃ := Subtype.ext (hx1.trans h.symm)
            exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
              (this ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          exact res.star_sats_indep K hB x₂.1 x₃.1 (hsat_of_ne x₂ hx2) (hsat_of_ne x₃ hx3) hadj23
        · exact res.star_sats_indep K hB x₀.1 x₁.1 (hsat_of_ne x₀ hx0) (hsat_of_ne x₁ hx1) hadj01

/-- Corollary: `opt (G.induce B.verts) = 0` for every bad component `B` of `H`. -/
theorem Phase1Result.opt_bad_eq_zero [Finite V] {G : SimpleGraph V} (res : Phase1Result G)
    {B : HComp G} (hB : B ∈ res.comps) (hbad : B.isBad) :
    opt (G.induce B.verts) = 0 :=
  opt_eq_zero_of_no_geFourPath (res.bad_no_geFourPath hB hbad)

/-- **Step 1.2 & Lemma 3 (`lemma03`, `main.tex:400`)**: Executing Step 1.2 on any terminal Step 1.1
state `st` produces a `Phase1Result G` satisfying all four statements of Lemma 3. -/
noncomputable def step12 [Finite V] {G : SimpleGraph V} (st : Phase11State G)
    (hterm : IsEmpty (AugmentingTriple st)) : Phase1Result G := by
  classical
  have hL2 := lemma02 st hterm
  let Nv : EdgeComp G → Set V := fun e => {u | u ∉ st.verts ∧ G.Adj u e.v}
  let Nw : EdgeComp G → Set V := fun e => {u | u ∉ st.verts ∧ G.Adj u e.w}
  have hno_opp : ∀ e ∈ st.edges, ∀ u₁ ∈ Nv e, ∀ u₂ ∈ Nw e, u₁ = u₂ := by
    intro e he u₁ hu₁ u₂ hu₂
    by_contra hne
    exact not_augmenting_three_path st.matching_isMaximumMatching
      (st.notMem_matching_of_notMem_verts hu₁.1)
      (st.notMem_matching_of_notMem_verts hu₂.1)
      hne (st.adj_matching_edge he) hu₁.2 hu₂.2.symm
  have hdisj_N : ∀ e₁ ∈ st.edges, ∀ e₂ ∈ st.edges, e₁ ≠ e₂ →
      Disjoint (Nv e₁ ∪ Nw e₁) (Nv e₂ ∪ Nw e₂) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    rcases hu₁ with h1 | h1 <;> rcases hu₂ with h2 | h2
    · exact hterm.false ⟨u, h1.1, e₁, he₁, e₂, he₂, hne, e₁.v, e₁.w, Or.inl ⟨rfl, rfl⟩,
        e₂.v, e₂.w, Or.inl ⟨rfl, rfl⟩, h1.2, Or.inl h2.2⟩
    · exact hterm.false ⟨u, h1.1, e₁, he₁, e₂, he₂, hne, e₁.v, e₁.w, Or.inl ⟨rfl, rfl⟩,
        e₂.w, e₂.v, Or.inr ⟨rfl, rfl⟩, h1.2, Or.inl h2.2⟩
    · exact hterm.false ⟨u, h1.1, e₁, he₁, e₂, he₂, hne, e₁.w, e₁.v, Or.inr ⟨rfl, rfl⟩,
        e₂.v, e₂.w, Or.inl ⟨rfl, rfl⟩, h1.2, Or.inl h2.2⟩
    · exact hterm.false ⟨u, h1.1, e₁, he₁, e₂, he₂, hne, e₁.w, e₁.v, Or.inr ⟨rfl, rfl⟩,
        e₂.w, e₂.v, Or.inr ⟨rfl, rfl⟩, h1.2, Or.inl h2.2⟩
  let upgrade : {e : EdgeComp G // e ∈ st.edges} → HComp G := fun e =>
    if h1 : (Nv e.1).Nonempty then
      if h2 : (Nw e.1).Nonempty then
        let u := h1.choose
        have hu1 : u ∈ Nv e.1 := h1.choose_spec
        have hu2 : u ∈ Nw e.1 := by
          obtain ⟨u', hu'⟩ := h2
          rwa [hno_opp e.1 e.2 u hu1 u' hu']
        have hnd : [e.1.v, e.1.w, u].Nodup := by
          have huv : u ≠ e.1.v := fun h => hu1.1 ((st.mem_verts_iff u).mpr
            (Or.inr ⟨e.1, e.2, by simp [EdgeComp.verts_eq, h]⟩))
          have huw : u ≠ e.1.w := fun h => hu1.1 ((st.mem_verts_iff u).mpr
            (Or.inr ⟨e.1, e.2, by simp [EdgeComp.verts_eq, h]⟩))
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨⟨e.1.adj.ne, huv.symm⟩, huw.symm, not_false, List.nodup_nil⟩
        HComp.triangle e.1.v e.1.w u hnd e.1.adj hu1.2.symm hu2.2.symm
      else
        HComp.star e.1.v e.1.w (Nv e.1) h1
          (fun h => h.1 ((st.mem_verts_iff _).mpr
            (Or.inr ⟨e.1, e.2, by rw [EdgeComp.verts_eq]; exact Or.inl rfl⟩)))
          (fun h => h.1 ((st.mem_verts_iff _).mpr
            (Or.inr ⟨e.1, e.2, by rw [EdgeComp.verts_eq]; exact Or.inr rfl⟩)))
          e.1.adj (fun _ hu => hu.2.symm)
    else
      if h2 : (Nw e.1).Nonempty then
        HComp.star e.1.w e.1.v (Nw e.1) h2
          (fun h => h.1 ((st.mem_verts_iff _).mpr
            (Or.inr ⟨e.1, e.2, by rw [EdgeComp.verts_eq]; exact Or.inr rfl⟩)))
          (fun h => h.1 ((st.mem_verts_iff _).mpr
            (Or.inr ⟨e.1, e.2, by rw [EdgeComp.verts_eq]; exact Or.inl rfl⟩)))
          e.1.adj.symm (fun _ hu => hu.2.symm)
      else
        HComp.edge e.1
  have hup_verts : ∀ e : {e // e ∈ st.edges},
      (upgrade e).verts = e.1.verts ∪ (Nv e.1 ∪ Nw e.1) := by
    intro e
    simp only [upgrade]
    split_ifs with h1 h2 h2
    · ext x
      simp only [HComp.verts, EdgeComp.verts_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_union]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inl h1.choose_spec)
      · rintro ((rfl | rfl) | (hx1 | hx2))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · obtain ⟨u', hu'⟩ := h2
          have h1' : x = u' := hno_opp e.1 e.2 x hx1 u' hu'
          have h2' : h1.choose = u' := hno_opp e.1 e.2 h1.choose h1.choose_spec u' hu'
          exact Or.inr (Or.inr (h1'.trans h2'.symm))
        · exact Or.inr (Or.inr (hno_opp e.1 e.2 h1.choose h1.choose_spec x hx2).symm)
    · have hnw : Nw e.1 = ∅ := Set.not_nonempty_iff_eq_empty.mp h2
      ext x
      simp [HComp.verts, EdgeComp.verts_eq, hnw]
      tauto
    · have hnv : Nv e.1 = ∅ := Set.not_nonempty_iff_eq_empty.mp h1
      ext x
      simp [HComp.verts, EdgeComp.verts_eq, hnv]
      tauto
    · have hnv : Nv e.1 = ∅ := Set.not_nonempty_iff_eq_empty.mp h1
      have hnw : Nw e.1 = ∅ := Set.not_nonempty_iff_eq_empty.mp h2
      simp [HComp.verts, hnv, hnw]
  have hup_match : ∀ e : {e // e ∈ st.edges}, (upgrade e).matchingSubgraph = e.1.toSubgraph := by
    intro e
    simp only [upgrade]
    split_ifs
    · rw [EdgeComp.toSubgraph_eq]; rfl
    · rw [EdgeComp.toSubgraph_eq]; rfl
    · rw [EdgeComp.toSubgraph_eq]
      ext x y
      · simp [HComp.matchingSubgraph, subgraphOfAdj_verts, Set.pair_comm]
      · simp [HComp.matchingSubgraph, subgraphOfAdj_adj, Sym2.eq_swap]
    · rfl
  let comps : List (HComp G) := st.paths.map HComp.fivePath ++ st.edges.attach.map upgrade
  have hmatch_eq : (comps.map HComp.matchingSubgraph).foldr (· ⊔ ·) ⊥ = st.matching := by
    have hfold_app : ∀ (l₁ l₂ : List G.Subgraph),
        (l₁ ++ l₂).foldr (· ⊔ ·) ⊥ = l₁.foldr (· ⊔ ·) ⊥ ⊔ l₂.foldr (· ⊔ ·) ⊥ := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp
      | cons a t ih => simp [ih, sup_assoc]
    simp only [comps, List.map_append, List.map_map, hfold_app, st.matching_eq]
    congr 1
    have hmap : List.map (HComp.matchingSubgraph ∘ upgrade) st.edges.attach =
        st.edges.map EdgeComp.toSubgraph := by
      have heq : List.map (HComp.matchingSubgraph ∘ upgrade) st.edges.attach =
          List.map (fun e : {e // e ∈ st.edges} => e.1.toSubgraph) st.edges.attach := by
        apply List.map_congr_left
        intro e _
        exact hup_match e
      rw [heq]
      exact List.attach_map_val
    exact congrArg (List.foldr (· ⊔ ·) ⊥) hmap
  have hcomps_disj : comps.Pairwise fun K₁ K₂ => Disjoint K₁.verts K₂.verts := by
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact st.paths_disjoint
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (List.nodup_attach.mpr st.nodup_edges)
      intro a b _ _ hab
      have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      rw [hup_verts a, hup_verts b, Set.disjoint_union_left]
      refine ⟨Set.disjoint_union_right.mpr ⟨st.disjoint_edges a.2 b.2 hne, ?_⟩,
        Set.disjoint_union_right.mpr ⟨?_, hdisj_N a.1 a.2 b.1 b.2 hne⟩⟩
      · rw [Set.disjoint_left]
        intro x hxa hxb
        rcases hxb with h | h <;> exact h.1 ((st.mem_verts_iff x).mpr (Or.inr ⟨a.1, a.2, hxa⟩))
      · rw [Set.disjoint_left]
        intro x hxa hxb
        rcases hxa with h | h <;> exact h.1 ((st.mem_verts_iff x).mpr (Or.inr ⟨b.1, b.2, hxb⟩))
    · intro K₁ hK₁ K₂ hK₂
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hK₁
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hK₂
      rw [hup_verts e, Set.disjoint_union_right]
      refine ⟨st.paths_edges_disjoint p hp e.1 e.2, ?_⟩
      rw [Set.disjoint_left]
      intro x hxp hxe
      rcases hxe with h | h <;> exact h.1 ((st.mem_verts_iff x).mpr (Or.inl ⟨p, hp, hxp⟩))
  have hup_adj_other : ∀ e : {e // e ∈ st.edges}, ∀ v₁ ∈ (upgrade e).verts,
      ((upgrade e).IsStarSatellite v₁ ∨ (upgrade e).isTriangle) →
      ∀ v₂, v₂ ∉ (upgrade e).verts → G.Adj v₁ v₂ → st.IsInternalNonMiddle v₂ := by
    intro e v₁ hv₁ hkind v₂ hv₂ h12
    simp only [upgrade] at hv₁ hkind hv₂
    split_ifs at hv₁ hkind hv₂ with h1 h2 h2
    · let u := h1.choose
      have hu1 : u ∈ Nv e.1 := h1.choose_spec
      have hu2 : u ∈ Nw e.1 := by
        obtain ⟨u', hu'⟩ := h2
        rwa [hno_opp e.1 e.2 u hu1 u' hu']
      have hL2_v := hL2.2.2 e.2 (Or.inl ⟨rfl, rfl⟩) hu1.1 hu1.2
      have hL2_w := hL2.2.2 e.2 (Or.inr ⟨rfl, rfl⟩) hu2.1 hu2.2
      simp only [HComp.verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv₁ hv₂
      rcases hv₁ with rfl | rfl | rfl
      · rcases hL2_w.2 v₂ h12 with rfl | rfl | hinm
        · exact absurd (Or.inr (Or.inl rfl)) hv₂
        · exact absurd (Or.inr (Or.inr rfl)) hv₂
        · exact hinm
      · rcases hL2_v.2 v₂ h12 with rfl | rfl | hinm
        · exact absurd (Or.inl rfl) hv₂
        · exact absurd (Or.inr (Or.inr rfl)) hv₂
        · exact hinm
      · rcases hL2_v.1 v₂ h12 with rfl | rfl | hinm
        · exact absurd (Or.inl rfl) hv₂
        · exact absurd (Or.inr (Or.inl rfl)) hv₂
        · exact hinm
    · rcases hkind with hsat | htri
      · simp only [HComp.IsStarSatellite] at hsat
        simp only [HComp.verts, Set.mem_insert_iff, not_or] at hv₂
        rcases hsat with rfl | hv1_N
        · obtain ⟨u, hu⟩ := h1
          have hL2_v := hL2.2.2 e.2 (Or.inl ⟨rfl, rfl⟩) hu.1 hu.2
          rcases hL2_v.2 v₂ h12 with rfl | rfl | hinm
          · exact absurd rfl hv₂.1
          · exact absurd hu hv₂.2.2
          · exact hinm
        · have hL2_v := hL2.2.2 e.2 (Or.inl ⟨rfl, rfl⟩) hv1_N.1 hv1_N.2
          rcases hL2_v.1 v₂ h12 with rfl | rfl | hinm
          · exact absurd rfl hv₂.1
          · exact absurd rfl hv₂.2.1
          · exact hinm
      · exact htri.elim
    · rcases hkind with hsat | htri
      · simp only [HComp.IsStarSatellite] at hsat
        simp only [HComp.verts, Set.mem_insert_iff, not_or] at hv₂
        rcases hsat with rfl | hv1_N
        · obtain ⟨u, hu⟩ := h2
          have hL2_w := hL2.2.2 e.2 (Or.inr ⟨rfl, rfl⟩) hu.1 hu.2
          rcases hL2_w.2 v₂ h12 with rfl | rfl | hinm
          · exact absurd rfl hv₂.1
          · exact absurd hu hv₂.2.2
          · exact hinm
        · have hL2_w := hL2.2.2 e.2 (Or.inr ⟨rfl, rfl⟩) hv1_N.1 hv1_N.2
          rcases hL2_w.1 v₂ h12 with rfl | rfl | hinm
          · exact absurd rfl hv₂.1
          · exact absurd rfl hv₂.2.1
          · exact hinm
      · exact htri.elim
    · rcases hkind with h | h <;> exact h.elim
  have hstar_indep : ∀ K ∈ comps, ∀ x y,
      K.IsStarSatellite x → K.IsStarSatellite y → ¬G.Adj x y := by
    intro K hK x y hx hy hxy
    rcases List.mem_append.mp hK with hP | hE
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hP
      exact hx
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hE
      simp only [upgrade] at hx hy
      split_ifs at hx hy with h1 h2 h2
      · exact hx
      · rcases hx with rfl | hxN <;> rcases hy with rfl | hyN
        · exact G.loopless.irrefl _ hxy
        · exact h2 ⟨y, hyN.1, hxy.symm⟩
        · exact h2 ⟨x, hxN.1, hxy⟩
        · exact not_adj_of_notMem_matching st.matching_isMaximumMatching
            (st.notMem_matching_of_notMem_verts hxN.1)
            (st.notMem_matching_of_notMem_verts hyN.1) hxy
      · rcases hx with rfl | hxN <;> rcases hy with rfl | hyN
        · exact G.loopless.irrefl _ hxy
        · exact h1 ⟨y, hyN.1, hxy.symm⟩
        · exact h1 ⟨x, hxN.1, hxy⟩
        · exact not_adj_of_notMem_matching st.matching_isMaximumMatching
            (st.notMem_matching_of_notMem_verts hxN.1)
            (st.notMem_matching_of_notMem_verts hyN.1) hxy
      · exact hx
  have hdisj_mem : ∀ {K₁ K₂ : HComp G}, K₁ ∈ comps → K₂ ∈ comps → K₁ ≠ K₂ →
      Disjoint K₁.verts K₂.verts := by
    intro K₁ K₂ h₁ h₂ hne
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem h₁
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem h₂
    have hij : i ≠ j := by rintro rfl; exact hne (hi_eq.symm.trans hj_eq)
    rw [← hi_eq, ← hj_eq]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hcomps_disj i j hi hj hlt
    · exact (List.pairwise_iff_getElem.mp hcomps_disj j i hj hi hgt).symm
  refine
    { comps := comps
      comps_disjoint := hcomps_disj
      isMaximumMatching := hmatch_eq.symm ▸ st.matching_isMaximumMatching
      adj_starSat_or_triangle := ?_
      adj_outside := ?_
      star_sats_indep := hstar_indep }
  · intro K₁ hK₁ K₂ hK₂ hne v₁ hv₁ v₂ hv₂ h12 hkind
    have hv₂_not1 : v₂ ∉ K₁.verts := Set.disjoint_right.mp (hdisj_mem hK₁ hK₂ hne) hv₂
    rcases List.mem_append.mp hK₁ with hP | hE
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hP
      rcases hkind with h | h <;> exact h.elim
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hE
      obtain ⟨p, hp, hv2p⟩ :=
        (st.isInternalNonMiddle_iff v₂).mp (hup_adj_other e v₁ hv₁ hkind v₂ hv₂_not1 h12)
      have hp_mem : HComp.fivePath p ∈ comps :=
        List.mem_append_left _ (List.mem_map_of_mem hp)
      have hv2_in_p : v₂ ∈ (HComp.fivePath p).verts := by
        rcases hv2p with rfl | rfl <;> simp [HComp.verts, FivePathComp.verts_eq]
      have hK2_eq : K₂ = HComp.fivePath p := by
        by_contra hne'
        exact Set.disjoint_left.mp (hdisj_mem hK₂ hp_mem hne') hv₂ hv2_in_p
      rw [hK2_eq]
      exact hv2p
  · intro u hu v huv
    have hu_not_st : u ∉ st.verts := by
      intro hust
      rcases (st.mem_verts_iff u).mp hust with ⟨p, hp, hup⟩ | ⟨e, he, hue⟩
      · exact hu (Set.mem_iUnion₂.mpr ⟨HComp.fivePath p,
          List.mem_append_left _ (List.mem_map_of_mem hp), hup⟩)
      · exact hu (Set.mem_iUnion₂.mpr ⟨upgrade ⟨e, he⟩,
          List.mem_append_right _ (List.mem_map_of_mem (List.mem_attach _ ⟨e, he⟩)),
          (hup_verts ⟨e, he⟩).symm ▸ Or.inl hue⟩)
    rcases st.neighbor_outside_restriction hu_not_st huv with hinm | ⟨e, he, hve⟩
    · obtain ⟨p, hp, hvp⟩ := (st.isInternalNonMiddle_iff v).mp hinm
      exact ⟨HComp.fivePath p, List.mem_append_left _ (List.mem_map_of_mem hp), hvp⟩
    · exfalso
      have hve' : v = e.v ∨ v = e.w := by simpa [EdgeComp.verts_eq] using hve
      have hu_in_N : u ∈ Nv e ∪ Nw e := by
        rcases hve' with rfl | rfl
        · exact Or.inl ⟨hu_not_st, huv⟩
        · exact Or.inr ⟨hu_not_st, huv⟩
      exact hu (Set.mem_iUnion₂.mpr ⟨upgrade ⟨e, he⟩,
        List.mem_append_right _ (List.mem_map_of_mem (List.mem_attach _ ⟨e, he⟩)),
        (hup_verts ⟨e, he⟩).symm ▸ Or.inr hu_in_N⟩)

/-- **Lemma 3 (`lemma03`, `main.tex:400`)**: Every finite graph `G` admits a `Phase1Result G`
obtained by executing Steps 1.1 and 1.2 (with at most `|V(G)| / 5` Step 1.1 rounds). -/
theorem exists_phase1Result [Finite V] (G : SimpleGraph V) :
    Nonempty (Phase1Result G) := by
  obtain ⟨st, hterm, _⟩ := Phase11State.exists_terminal G
  exact ⟨step12 st hterm⟩

end Step12

end Papers.arxiv_2304_12779
