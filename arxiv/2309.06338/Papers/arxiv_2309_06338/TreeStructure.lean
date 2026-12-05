module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anita Arora, Rajiv Mishra, "Eccentric graph
   of trees and their Cartesian products", arXiv:2309.06338v2, https://arxiv.org/abs/2309.06338,
   DOI: https://doi.org/10.1016/j.disc.2024.114062. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06338.Defs

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Structure of the Eccentric Graph of a Tree (Section 2)

This module formalizes **Section 2** (*Structure of eccentric graph of a tree*) of Anita Arora
and Rajiv Mishra, *Eccentric graph of trees and
their Cartesian products* (`arXiv:2309.06338v2`):

1. **Stems at leaves** (`IsBranchVertex`, `IsStemAt`, `stemInterior`; Definition 2): nearest
   branch-vertex characterization, uniqueness on trees, and absence of stems on path graphs (`P_n`).
2. **Subtrees induced from diametrical paths** (`diamPathTreeVerts`, `diamPathInducedSubgraph`,
   `diamPathInducedTree`; Definition 3): proof that
   removing stems at peripheral leaves outside `{a, b}` yields an isometric induced subtree with
   unique diametrical path `p`, preserving distances and eccentricities.
3. **Union decomposition of `E(T)`** (`eccentricGraph_eq_iSup_diamPathInducedTree` and
   `eccentricGraph_eq_iSup_indexed_diamPathInducedTree`; Theorem 1),
   together with the 12-vertex tree witness (`exampleTree12`; Example 2).
4. **No monotone `2`-step eccentricity paths in `E(T)`**
   (`not_exists_adj_eccentricGraph_strictMono_natEccent` and
   `natEccent_le_or_ge_of_adj_eccentricGraph`; Proposition 1).

## Main declarations

- `Papers.arxiv_2309_06338.IsBranchVertex`,
  `Papers.arxiv_2309_06338.IsStemAt`,
  `Papers.arxiv_2309_06338.isStemAt_iff_nearest_isBranchVertex`,
  `Papers.arxiv_2309_06338.not_exists_isStemAt_pathGraph`,
  `Papers.arxiv_2309_06338.stemInterior`
- `Papers.arxiv_2309_06338.diamPathTreeVerts`,
  `Papers.arxiv_2309_06338.diamPathInducedSubgraph`,
  `Papers.arxiv_2309_06338.diamPathInducedTree`,
  `Papers.arxiv_2309_06338.isTree_diamPathInducedTree`,
  `Papers.arxiv_2309_06338.hasUniqueDiametricalPath_diamPathInducedTree`
- `Papers.arxiv_2309_06338.eccentricGraph_eq_iSup_diamPathInducedTree`,
  `Papers.arxiv_2309_06338.eccentricGraph_eq_iSup_indexed_diamPathInducedTree`,
  `Papers.arxiv_2309_06338.exampleTree12`,
  `Papers.arxiv_2309_06338.isTree_exampleTree12`
- `Papers.arxiv_2309_06338.not_exists_adj_eccentricGraph_strictMono_natEccent`,
  `Papers.arxiv_2309_06338.natEccent_le_or_ge_of_adj_eccentricGraph`

## Source correspondence

Corresponds to `Verson2.tex`, Section 2
(`\label{sec:Structure of $E(T)$}`, lines 318–870): Definition 2 (lines 324–326), note on `P_n`
(line 374), Definition 3 (`\label{def: induced tree from diam path}`, lines 375–380), Theorem 1
(`\label{thm:structureThrm}`, lines 645–648), Example 2 (`\label{exm:structureThm}`,
lines 659–663), and Proposition 1 (`\label{prop:Ecc_is_smallest_or_largest_in_tree}`,
lines 725–728, 868–869).

## Formalization Notes

None in Section 2 (note the minor index typo `\cup_{i=1}^k E(T_k)` for `\cup_{i=1}^k E(T_i)` in
Theorem 1, formalized with the intended index `i`).
-/

public section

namespace Papers.arxiv_2309_06338

open SimpleGraph

/-! ### 1. Stems in Trees (Section 2, Definition 2) -/

section Stems

variable {V : Type*}

/-- Any leaf `x` of `G` lying in the support of a simple path `q : G.Walk u v` must be an endpoint
`x = u ∨ x = v`. -/
private lemma isLeaf_mem_support_eq_endpoints {G : SimpleGraph V} {u v x : V} {q : G.Walk u v}
    (hq : q.IsPath) (hx_leaf : G.IsLeaf x) (hx_supp : x ∈ q.support) :
    x = u ∨ x = v := by
  by_contra hnor
  push Not at hnor
  obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun h0 ↦
    hnor.1 (by rw [← hi_eq, h0, Walk.getVert_zero])
  have hiL : i < q.length := lt_of_le_of_ne hi_le fun hL ↦
    hnor.2 (by rw [← hi_eq, hL, Walk.getVert_length])
  have h1 : G.Adj x (q.getVert (i - 1)) := by
    have h' := q.adj_getVert_succ (i := i - 1) (by omega)
    have hs : i - 1 + 1 = i := by omega
    rw [hs, hi_eq] at h'; exact h'.symm
  have h2 : G.Adj x (q.getVert (i + 1)) := by
    have h' := q.adj_getVert_succ (i := i) hiL; rwa [hi_eq] at h'
  have hne : q.getVert (i - 1) ≠ q.getVert (i + 1) := fun heq ↦ by
    have hinj := hq.getVert_injOn (by omega : i - 1 ≤ q.length)
      (by omega : i + 1 ≤ q.length) heq
    omega
  exact hne (hx_leaf.eq_of_adj h1 h2)

private lemma exists_first_step {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (hne : x ≠ y) :
    ∃ x' : V, G.Adj x x' ∧ x' ∈ p.support := by
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ x' _ h q => exact ⟨x', h, List.mem_cons_of_mem _ (Walk.start_mem_support q)⟩

private lemma nearest_dist_eq {T : SimpleGraph V} (hT : T.IsTree)
    {H : T.Subgraph} (hH : H.IsSubtree) (w : V) {x : V} (hx : x ∈ H.verts) :
    T.dist w x = T.dist w (hT.nearestSubtreeVertex hH w).1 +
      T.dist (hT.nearestSubtreeVertex hH w).1 x :=
  hT.nearestSubtreeVertex_spec hH w ⟨x, hx⟩

/-- Three pairwise distinct neighbors of `y` in `G` witness `2 < (G.neighborSet y).ncard`. -/
private lemma two_lt_ncard_neighborSet_of_three [Finite V] {G : SimpleGraph V} {y a b c : V}
    (ha : G.Adj y a) (hb : G.Adj y b) (hc : G.Adj y c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    2 < (G.neighborSet y).ncard := by
  have hsub : ({a, b, c} : Set V) ⊆ G.neighborSet y := by
    intro t ht; rcases ht with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, b, c} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]
  have hle : 3 ≤ (G.neighborSet y).ncard := hcard3 ▸ Set.ncard_le_ncard hsub
  omega

/-- A vertex `u` in `G` is a *branch vertex* (degree strictly greater than `2`) if
`2 < (G.neighborSet u).ncard`. -/
def IsBranchVertex (G : SimpleGraph V) (u : V) : Prop :=
  2 < (G.neighborSet u).ncard

theorem isBranchVertex_def (G : SimpleGraph V) (u : V) :
    IsBranchVertex G u = (2 < (G.neighborSet u).ncard) := by rfl

@[simp, grind =]
theorem isBranchVertex_iff {G : SimpleGraph V} {u : V} :
    IsBranchVertex G u ↔ 2 < (G.neighborSet u).ncard := by rfl

/-- On a locally finite vertex, `IsBranchVertex G u` holds iff `2 < G.degree u`. -/
theorem isBranchVertex_iff_two_lt_degree {G : SimpleGraph V} {u : V}
    [Fintype (G.neighborSet u)] :
    IsBranchVertex G u ↔ 2 < G.degree u := by
  rw [isBranchVertex_iff, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    card_neighborSet_eq_degree]

/-- No branch vertex of a finite graph is a leaf. -/
theorem not_isLeaf_of_isBranchVertex [Finite V] {G : SimpleGraph V} {u : V}
    (hu : IsBranchVertex G u) : ¬ G.IsLeaf u := by
  rintro ⟨w, _, huniq⟩
  have hsub : G.neighborSet u ⊆ {w} := fun x hx ↦ huniq x hx
  have hle : (G.neighborSet u).ncard ≤ ({w} : Set V).ncard := Set.ncard_le_ncard hsub
  rw [Set.ncard_singleton] at hle
  rw [isBranchVertex_iff] at hu
  omega

/-- Definition 2 (`Verson2.tex:324-326`): a walk `p` from a leaf `v` to `u` in `T` is the *stem*
at `v` if `p` is a simple path from the leaf `v` to a vertex `u` of degree `> 2` containing no
intermediate vertex of degree `> 2`. -/
def IsStemAt (T : SimpleGraph V) {v u : V} (p : T.Walk v u) : Prop :=
  T.IsLeaf v ∧ IsBranchVertex T u ∧ p.IsPath ∧ ∀ w ∈ p.support, w ≠ u → ¬ IsBranchVertex T w

theorem isStemAt_def (T : SimpleGraph V) {v u : V} (p : T.Walk v u) :
    IsStemAt T p =
      (T.IsLeaf v ∧ IsBranchVertex T u ∧ p.IsPath ∧
        ∀ w ∈ p.support, w ≠ u → ¬ IsBranchVertex T w) := by rfl

@[simp, grind =]
theorem isStemAt_iff {T : SimpleGraph V} {v u : V} {p : T.Walk v u} :
    IsStemAt T p ↔
      T.IsLeaf v ∧ IsBranchVertex T u ∧ p.IsPath ∧
        ∀ w ∈ p.support, w ≠ u → ¬ IsBranchVertex T w := by rfl

/-- Note (`Verson2.tex:374`): a path graph `pathGraph n` has no stems. -/
theorem not_exists_isStemAt_pathGraph (n : ℕ) :
    ¬ ∃ (v u : Fin n) (p : (pathGraph n).Walk v u), IsStemAt (pathGraph n) p := by
  rintro ⟨_, u, _, _, hbu, _, _⟩
  have hn : 0 < n := u.pos
  let a : Fin n := ⟨u.1 - 1, by omega⟩
  let b : Fin n := if h : u.1 + 1 < n then ⟨u.1 + 1, h⟩ else u
  have hsub : (pathGraph n).neighborSet u ⊆ ({a, b} : Set (Fin n)) := by
    intro w hwu
    rcases pathGraph_adj.mp hwu with h1 | h2
    · right
      have hlt : u.1 + 1 < n := h1 ▸ w.isLt
      simp only [b, hlt, ↓reduceDIte]
      ext; dsimp; omega
    · left; ext; dsimp [a]; omega
  have hle : ((pathGraph n).neighborSet u).ncard ≤ 2 :=
    (Set.ncard_le_ncard hsub).trans ((Set.ncard_insert_le a {b}).trans (by simp))
  rw [isBranchVertex_iff] at hbu
  omega

private lemma nearestSubtreeVertex_stem_eq_end [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {v u : V} {p : T.Walk v u} (hst : IsStemAt T p) {z : V} (hz : z ∉ p.support) :
    (hT.nearestSubtreeVertex (hT.isSubtree_pathSubgraph v u) z).1 = u := by
  obtain ⟨hv_leaf, hu_br, hp_path, hno_br⟩ := hst
  have hp_eq : p = hT.uniquePath v u := hT.uniquePath_eq_of_isPath hp_path
  let H := hT.pathSubgraph v u
  have hH : H.IsSubtree := hT.isSubtree_pathSubgraph v u
  have hmem_H : ∀ {x : V}, x ∈ H.verts ↔ x ∈ p.support := fun {x} ↦ by
    rw [hT.mem_verts_pathSubgraph_iff, ← hp_eq]
  set y := hT.nearestSubtreeVertex hH z
  have hy_supp : y.1 ∈ p.support := hmem_H.mp y.2
  have hzy_ne : y.1 ≠ z := fun heq ↦ hz (heq ▸ hy_supp)
  obtain ⟨y', hyy', hy'_supp⟩ := exists_first_step (hT.uniquePath y.1 z) hzy_ne
  have hy'_not_H : y' ∉ H.verts := by
    intro hy'H
    have hspec : T.dist z y' = T.dist z y.1 + T.dist y.1 y' := nearest_dist_eq hT hH z hy'H
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hy'_supp
    have hd1 : T.dist y.1 y' = 1 := dist_eq_one_iff_adj.mpr hyy'
    have hc1 : T.dist z y' = T.dist y' z := SimpleGraph.dist_comm
    have hc2 : T.dist z y.1 = T.dist y.1 z := SimpleGraph.dist_comm
    omega
  by_contra hyu
  have hv_ne_u : v ≠ u := fun hvu ↦ not_isLeaf_of_isBranchVertex hu_br (hvu ▸ hv_leaf)
  by_cases hyv : y.1 = v
  · obtain ⟨w, hvw, hw_supp⟩ := exists_first_step p hv_ne_u
    have hsnd_eq : w = y' := hv_leaf.eq_of_adj hvw (hyv ▸ hyy')
    exact hy'_not_H (hsnd_eq ▸ hmem_H.mpr hw_supp)
  · obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hy_supp
    have hi0 : i ≠ 0 := fun h0 ↦ hyv (by rw [← hi_eq, h0, Walk.getVert_zero])
    have hiL : i < p.length := lt_of_le_of_ne hi_le fun hL ↦
      hyu (by rw [← hi_eq, hL, Walk.getVert_length])
    let a := p.getVert (i - 1)
    let b := p.getVert (i + 1)
    have hadj_a : T.Adj y.1 a := by
      have h := p.adj_getVert_succ (i := i - 1) (by omega)
      have hs : i - 1 + 1 = i := by omega
      rw [hs, hi_eq] at h; exact h.symm
    have hadj_b : T.Adj y.1 b := by
      have h := p.adj_getVert_succ (i := i) hiL; rwa [hi_eq] at h
    have ha_H : a ∈ H.verts := hmem_H.mpr (Walk.getVert_mem_support p (i - 1))
    have hb_H : b ∈ H.verts := hmem_H.mpr (Walk.getVert_mem_support p (i + 1))
    have hab_ne : a ≠ b := fun hab ↦ by
      have hinj := hp_path.getVert_injOn (by omega : i - 1 ≤ p.length)
        (by omega : i + 1 ≤ p.length) hab
      omega
    exact hno_br y.1 hy_supp hyu (two_lt_ncard_neighborSet_of_three hadj_a hadj_b hyy'
      hab_ne (fun h ↦ hy'_not_H (h ▸ ha_H)) (fun h ↦ hy'_not_H (h ▸ hb_H)))

/-- On any finite tree `T`, `IsStemAt T p` holds iff `v` is a leaf, `u` is a branch vertex
minimizing `T.dist v` among all branch vertices of `T`, and `p = hT.uniquePath v u`. -/
theorem isStemAt_iff_nearest_isBranchVertex [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {v u : V} {p : T.Walk v u} :
    IsStemAt T p ↔
      T.IsLeaf v ∧ IsBranchVertex T u ∧ p = hT.uniquePath v u ∧
        ∀ w : V, IsBranchVertex T w → T.dist v u ≤ T.dist v w := by
  constructor
  · intro hst
    refine ⟨hst.1, hst.2.1, hT.uniquePath_eq_of_isPath hst.2.2.1, fun w hw ↦ ?_⟩
    by_cases hw_mem : w ∈ p.support
    · by_cases hwu : w = u
      · rw [hwu]
      · exact False.elim (hst.2.2.2 w hw_mem hwu hw)
    · have hy := nearestSubtreeVertex_stem_eq_end hT hst hw_mem
      have hspec := nearest_dist_eq hT (hT.isSubtree_pathSubgraph v u) w
        (hT.left_mem_verts_pathSubgraph v u)
      rw [hy] at hspec
      have h1 : T.dist w v = T.dist v w := SimpleGraph.dist_comm
      have h2 : T.dist u v = T.dist v u := SimpleGraph.dist_comm
      omega
  · rintro ⟨hv, hu, rfl, hmin⟩
    refine ⟨hv, hu, hT.uniquePath_isPath v u, fun w hw hwu hbw ↦ ?_⟩
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hw
    have hpos : 0 < T.dist w u := (hT.connected w u).pos_dist_of_ne hwu
    have hle := hmin w hbw
    omega

/-- The *stem interior* at a vertex `z` in `T`: the set of vertices along a stem at `z` excluding
the branch attachment vertex `u` (empty when `z` is not a leaf or `T` has no branch vertex). -/
def stemInterior (T : SimpleGraph V) (z : V) : Set V :=
  {x : V | ∃ (u : V) (p : T.Walk z u), IsStemAt T p ∧ x ∈ p.support ∧ x ≠ u}

theorem stemInterior_def (T : SimpleGraph V) (z : V) :
    stemInterior T z =
      {x : V | ∃ (u : V) (p : T.Walk z u), IsStemAt T p ∧ x ∈ p.support ∧ x ≠ u} := by rfl

@[simp, grind =]
theorem mem_stemInterior_iff {T : SimpleGraph V} {z x : V} :
    x ∈ stemInterior T z ↔
      ∃ (u : V) (p : T.Walk z u), IsStemAt T p ∧ x ∈ p.support ∧ x ≠ u := by rfl

private lemma isLeaf_in_stemInterior_eq {T : SimpleGraph V} {z x : V}
    (hx : x ∈ stemInterior T z) (hleaf : T.IsLeaf x) : x = z := by
  obtain ⟨u, p, hst, hx_supp, hxu⟩ := hx
  exact (isLeaf_mem_support_eq_endpoints hst.2.2.1 hleaf hx_supp).resolve_right hxu

private lemma uniquePath_disjoint_stemInterior [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {a b z : V} (ha : a ∉ stemInterior T z) (hb : b ∉ stemInterior T z)
    {x : V} (hx : x ∈ (hT.uniquePath a b).support) : x ∉ stemInterior T z := by
  rintro ⟨u, p, hst, hx_supp, hxu⟩
  have hp_eq : p = hT.uniquePath z u := hT.uniquePath_eq_of_isPath hst.2.2.1
  let H := hT.pathSubgraph z u
  have hH : H.IsSubtree := hT.isSubtree_pathSubgraph z u
  have hx_H : x ∈ H.verts := by rw [hT.mem_verts_pathSubgraph_iff, ← hp_eq]; exact hx_supp
  have hnear_eq_u : ∀ {w : V}, w ∉ stemInterior T z →
      (hT.nearestSubtreeVertex hH w).1 = u := fun {w} hw ↦ by
    by_cases hw_supp : w ∈ p.support
    · have hwu : w = u := by_contra fun hne ↦ hw ⟨u, p, hst, hw_supp, hne⟩
      subst hwu
      exact hT.nearestSubtreeVertex_of_mem hH (hT.right_mem_verts_pathSubgraph z w)
    · exact nearestSubtreeVertex_stem_eq_end hT hst hw_supp
  have hsa := nearest_dist_eq hT hH a hx_H
  have hsb := nearest_dist_eq hT hH b hx_H
  rw [hnear_eq_u ha] at hsa
  rw [hnear_eq_u hb] at hsb
  have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hx
  have htri := hT.connected.dist_triangle (u := a) (v := u) (w := b)
  have hcomm1 : T.dist x b = T.dist b x := SimpleGraph.dist_comm
  have hcomm2 : T.dist u b = T.dist b u := SimpleGraph.dist_comm
  have hpos : 0 < T.dist u x := (hT.connected u x).pos_dist_of_ne hxu.symm
  omega

end Stems

/-! ### 2. Subtrees Induced from Diametrical Paths & Union Structure (Theorem 1, Example 2) -/

section StructureTheorem

variable {V : Type*}

/-- A vertex `z` is a *diametrical endpoint* of `G` if `z` is the starting point of some
diametrical path in `G`. -/
def IsDiametricalEndpoint (G : SimpleGraph V) (z : V) : Prop :=
  ∃ (w : V) (q : G.Walk z w), IsDiametricalPath G q

theorem isDiametricalEndpoint_def (G : SimpleGraph V) (z : V) :
    IsDiametricalEndpoint G z = ∃ (w : V) (q : G.Walk z w), IsDiametricalPath G q := by rfl

@[simp, grind =]
theorem isDiametricalEndpoint_iff {G : SimpleGraph V} {z : V} :
    IsDiametricalEndpoint G z ↔ ∃ (w : V) (q : G.Walk z w), IsDiametricalPath G q := by rfl

private lemma isLeaf_of_isDiametricalEndpoint {T : SimpleGraph V} (hT : T.IsTree)
    {z : V} (hz : IsDiametricalEndpoint T z) : T.IsLeaf z := by
  obtain ⟨w, q, hq⟩ := hz
  have hed := hq.2.2.2.2
  have hecc : T.IsEccentricTo z w := by
    refine ⟨hq.2.1, ?_, ne_top_of_le_ne_top hed eccent_le_ediam⟩
    have h1 : (T.dist z w : ℕ∞) = T.edist z w := (hT.connected z w).coe_dist_eq_edist
    have h2 : (T.diam : ℕ∞) = T.ediam := natCast_diam_eq_ediam_iff.mpr hed
    have hle_ecc : T.edist z w ≤ T.eccent w := edist_comm (G := T) (u := z) (v := w) ▸
      T.edist_le_eccent
    exact le_antisymm hle_ecc (eccent_le_ediam.trans_eq (by rw [← h2, ← hq.2.2.2.1, h1]))
  exact hT.isLeaf_of_isEccentricTo hecc

/-- Definition 3 (`\label{def: induced tree from diam path}`, `Verson2.tex:375-380`): the vertex
set of the subtree of `T` induced from a diametrical path `p` from `a` to `b`, obtained by removing
stems at all leaves `z ∉ {a, b}` that are endpoints of some diametrical path other than `p`. -/
def diamPathTreeVerts (T : SimpleGraph V) {a b : V} (p : T.Walk a b) : Set V :=
  (⋃ z ∈ {z : V | T.IsLeaf z ∧ z ≠ a ∧ z ≠ b ∧
      ∃ (x y : V) (q : T.Walk x y), IsDiametricalPath T q ∧ q.toSubgraph ≠ p.toSubgraph ∧
        (z = x ∨ z = y)},
    stemInterior T z)ᶜ

theorem diamPathTreeVerts_def (T : SimpleGraph V) {a b : V} (p : T.Walk a b) :
    diamPathTreeVerts T p =
      (⋃ z ∈ {z : V | T.IsLeaf z ∧ z ≠ a ∧ z ≠ b ∧
          ∃ (x y : V) (q : T.Walk x y), IsDiametricalPath T q ∧ q.toSubgraph ≠ p.toSubgraph ∧
            (z = x ∨ z = y)},
        stemInterior T z)ᶜ := by rfl

private lemma mem_diamPathTreeVerts_iff_of_isTree {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} {p : T.Walk a b} (hp : IsDiametricalPath T p) {x : V} :
    x ∈ diamPathTreeVerts T p ↔
      ∀ z : V, IsDiametricalEndpoint T z → z ≠ a → z ≠ b → x ∉ stemInterior T z := by
  rw [diamPathTreeVerts_def, Set.mem_compl_iff, Set.mem_iUnion₂]
  push Not
  constructor
  · intro h z ⟨w, q, hq⟩ hza hzb hstem
    have hz_leaf := isLeaf_of_isDiametricalEndpoint hT ⟨w, q, hq⟩
    refine h z ⟨hz_leaf, hza, hzb, z, w, q, hq, fun hsub_eq ↦ ?_, Or.inl rfl⟩ hstem
    have ha_supp : a ∈ q.support := by
      have ha_mem : a ∈ p.toSubgraph.verts := Walk.start_mem_verts_toSubgraph p
      rwa [← hsub_eq, Walk.verts_toSubgraph] at ha_mem
    have hb_supp : b ∈ q.support := by
      have hb_mem : b ∈ p.toSubgraph.verts := Walk.end_mem_verts_toSubgraph p
      rwa [← hsub_eq, Walk.verts_toSubgraph] at hb_mem
    have ha_leaf := isLeaf_of_isDiametricalEndpoint hT ⟨b, p, hp⟩
    have hb_leaf := isLeaf_of_isDiametricalEndpoint hT ⟨a, p.reverse, hp.reverse⟩
    have haw : a = w :=
      (isLeaf_mem_support_eq_endpoints hq.1 ha_leaf ha_supp).resolve_left hza.symm
    have hbw : b = w :=
      (isLeaf_mem_support_eq_endpoints hq.1 hb_leaf hb_supp).resolve_left hzb.symm
    exact hp.2.1 (haw.trans hbw.symm)
  · rintro h z ⟨_, hza, hzb, x, y, q, hq, _, hzxy⟩
    rcases hzxy with rfl | rfl
    · exact h z ⟨y, q, hq⟩ hza hzb
    · exact h z ⟨x, q.reverse, hq.reverse⟩ hza hzb

/-- The induced subgraph of `T` corresponding to a diametrical path `p` (Definition 3). -/
def diamPathInducedSubgraph (T : SimpleGraph V) {a b : V} (p : T.Walk a b) : T.Subgraph :=
  (⊤ : T.Subgraph).induce (diamPathTreeVerts T p)

/-- The induced simple graph on `diamPathTreeVerts T p` (Definition 3). -/
def diamPathInducedTree (T : SimpleGraph V) {a b : V} (p : T.Walk a b) :
    SimpleGraph (diamPathTreeVerts T p) :=
  T.induce (diamPathTreeVerts T p)

theorem diamPathInducedTree_def (T : SimpleGraph V) {a b : V} (p : T.Walk a b) :
    diamPathInducedTree T p = T.induce (diamPathTreeVerts T p) := by rfl

/-- Every vertex of a diametrical path `p` in a finite tree `T` lies in `diamPathTreeVerts T p`. -/
theorem mem_diamPathTreeVerts_of_mem_support [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} {p : T.Walk a b} (hp : IsDiametricalPath T p) {x : V} (hx : x ∈ p.support) :
    x ∈ diamPathTreeVerts T p := by
  rw [mem_diamPathTreeVerts_iff_of_isTree hT hp]
  intro z _ hza hzb
  have ha_leaf := isLeaf_of_isDiametricalEndpoint hT ⟨b, p, hp⟩
  have hb_leaf := isLeaf_of_isDiametricalEndpoint hT ⟨a, p.reverse, hp.reverse⟩
  have ha_not : a ∉ stemInterior T z := fun hm ↦ hza (isLeaf_in_stemInterior_eq hm ha_leaf).symm
  have hb_not : b ∉ stemInterior T z := fun hm ↦ hzb (isLeaf_in_stemInterior_eq hm hb_leaf).symm
  have hp_eq : p = hT.uniquePath a b := hT.uniquePath_eq_of_isPath hp.1
  exact uniquePath_disjoint_stemInterior hT ha_not hb_not (hp_eq ▸ hx)

private def diamPathCoeIso {T : SimpleGraph V} {a b : V} (p : T.Walk a b) :
    (diamPathInducedSubgraph T p).coe ≃g diamPathInducedTree T p where
  toFun u := ⟨u.1, u.2⟩
  invFun u := ⟨u.1, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    change T.Adj u.1 v.1 ↔ (diamPathInducedSubgraph T p).coe.Adj u v
    rw [Subgraph.coe_adj]
    dsimp only [diamPathInducedSubgraph]
    rw [Subgraph.induce_adj, Subgraph.top_adj]
    exact ⟨fun h ↦ ⟨u.2, v.2, h⟩, fun h ↦ h.2.2⟩

/-- The induced subgraph `diamPathInducedSubgraph T p` of a diametrical path `p` in a finite tree
`T` is a subtree (`Subgraph.IsSubtree`). -/
theorem isSubtree_diamPathInducedSubgraph [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} {p : T.Walk a b} (hp : IsDiametricalPath T p) :
    (diamPathInducedSubgraph T p).IsSubtree := by
  rw [Subgraph.isSubtree_iff_connected_of_isAcyclic hT.isAcyclic, Subgraph.connected_iff',
    connected_iff_exists_forall_reachable]
  have ha_mem : a ∈ (diamPathInducedSubgraph T p).verts :=
    mem_diamPathTreeVerts_of_mem_support hT hp (Walk.start_mem_support p)
  refine ⟨⟨a, ha_mem⟩, fun v ↦ ?_⟩
  have hwalk_mem : ∀ w ∈ (hT.uniquePath a v.1).support, w ∈ diamPathTreeVerts T p := by
    intro w hw
    rw [mem_diamPathTreeVerts_iff_of_isTree hT hp]
    intro z hz hza hzb
    have hu_not := (mem_diamPathTreeVerts_iff_of_isTree hT hp).mp ha_mem z hz hza hzb
    have hv_not := (mem_diamPathTreeVerts_iff_of_isTree hT hp).mp v.2 z hz hza hzb
    exact uniquePath_disjoint_stemInterior hT hu_not hv_not hw
  have hreach_ind : (diamPathInducedTree T p).Reachable ⟨a, ha_mem⟩ ⟨v.1, v.2⟩ :=
    ⟨(hT.uniquePath a v.1).induce (diamPathTreeVerts T p) hwalk_mem⟩
  exact ⟨hreach_ind.some.map (diamPathCoeIso p).symm.toHom⟩

/-- The induced graph `diamPathInducedTree T p` of a diametrical path `p` in a finite tree `T` is a
tree (`IsTree`). -/
theorem isTree_diamPathInducedTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} {p : T.Walk a b} (hp : IsDiametricalPath T p) :
    (diamPathInducedTree T p).IsTree :=
  (diamPathCoeIso p).isTree_iff.mp (isSubtree_diamPathInducedSubgraph hT hp).isTree

/-- Distances in `diamPathInducedTree T p` agree with ambient distances in `T`. -/
theorem dist_diamPathInducedTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} {p : T.Walk a b} (hp : IsDiametricalPath T p) (x y : diamPathTreeVerts T p) :
    (diamPathInducedTree T p).dist x y = T.dist x.1 y.1 :=
  ((diamPathCoeIso p).symm.dist_eq x y).symm.trans
    ((isSubtree_diamPathInducedSubgraph hT hp).dist_coe hT ⟨x.1, x.2⟩ ⟨y.1, y.2⟩)

private abbrev diamPathEndpoints [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {a b : V}
    {p : T.Walk a b} (hp : IsDiametricalPath T p) :
    diamPathTreeVerts T p × diamPathTreeVerts T p :=
  (⟨a, mem_diamPathTreeVerts_of_mem_support hT hp (Walk.start_mem_support p)⟩,
   ⟨b, mem_diamPathTreeVerts_of_mem_support hT hp (Walk.end_mem_support p)⟩)

private lemma nontrivial_diamPathTreeVerts [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {a b : V}
    {p : T.Walk a b} (hp : IsDiametricalPath T p) :
    Nontrivial (diamPathTreeVerts T p) :=
  ⟨(diamPathEndpoints hT hp).1, (diamPathEndpoints hT hp).2,
    fun h ↦ hp.2.1 (congrArg Subtype.val h)⟩

/-- Natural eccentricities in `diamPathInducedTree T p` agree with ambient eccentricities in `T`. -/
theorem natEccent_diamPathInducedTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} {p : T.Walk a b} (hp : IsDiametricalPath T p) (x : diamPathTreeVerts T p) :
    (diamPathInducedTree T p).natEccent x = T.natEccent x.1 := by
  have htree := isTree_diamPathInducedTree hT hp
  let ep := diamPathEndpoints hT hp
  refine le_antisymm ?_ ?_
  · obtain ⟨y, hy⟩ := htree.connected.exists_dist_eq_natEccent x
    rw [← hy, SimpleGraph.dist_comm, dist_diamPathInducedTree hT hp]
    exact hT.connected.dist_le_natEccent x.1 y.1
  · rw [hT.natEccent_eq_max_dist_of_dist_eq_diam hp.2.2.2.1 x.1]
    exact max_le
      (dist_diamPathInducedTree hT hp x ep.1 ▸ htree.connected.dist_le_natEccent x ep.1)
      (dist_diamPathInducedTree hT hp x ep.2 ▸ htree.connected.dist_le_natEccent x ep.2)

/-- Diameter of `diamPathInducedTree T p` equals `T.diam`. -/
theorem diam_diamPathInducedTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} {p : T.Walk a b} (hp : IsDiametricalPath T p) :
    (diamPathInducedTree T p).diam = T.diam := by
  have hnt := nontrivial_diamPathTreeVerts hT hp
  let ep := diamPathEndpoints hT hp
  have hed := connected_iff_ediam_ne_top.mp (isTree_diamPathInducedTree hT hp).connected
  refine le_antisymm ?_ ?_
  · obtain ⟨x, y, hxy⟩ := (diamPathInducedTree T p).exists_dist_eq_diam
    rw [← hxy, dist_diamPathInducedTree hT hp]
    exact dist_le_diam hp.2.2.2.2
  · rw [← hp.2.2.2.1, ← dist_diamPathInducedTree hT hp ep.1 ep.2]
    exact dist_le_diam hed

/-- Every induced tree `diamPathInducedTree T p` has a unique diametrical path (namely `p`). -/
theorem hasUniqueDiametricalPath_diamPathInducedTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} {p : T.Walk a b} (hp : IsDiametricalPath T p) :
    HasUniqueDiametricalPath (diamPathInducedTree T p) := by
  have hnt := nontrivial_diamPathTreeVerts hT hp
  let ep := diamPathEndpoints hT hp
  rw [hasUniqueDiametricalPath_iff_unique_pair_of_isTree (isTree_diamPathInducedTree hT hp)]
  refine ⟨ep.1, ep.2, ?_, fun x y hxy ↦ ?_⟩
  · rw [dist_diamPathInducedTree hT hp, diam_diamPathInducedTree hT hp]
    exact hp.2.2.2.1
  · rw [dist_diamPathInducedTree hT hp, diam_diamPathInducedTree hT hp] at hxy
    have hpos : 0 < T.diam := by rw [← hp.2.2.2.1]; exact (hT.connected a b).pos_dist_of_ne hp.2.1
    have hxy_ne : x.1 ≠ y.1 := fun h ↦ by rw [h, SimpleGraph.dist_self] at hxy; omega
    let q := hT.uniquePath x.1 y.1
    have hq : IsDiametricalPath T q :=
      ⟨hT.uniquePath_isPath x.1 y.1, hxy_ne, hT.uniquePath_length_eq_dist x.1 y.1, hxy, hp.2.2.2.2⟩
    by_cases hbr : ∃ u : V, IsBranchVertex T u
    · obtain ⟨u₀, hu₀⟩ := hbr
      have hmem_end : ∀ {z : V}, IsDiametricalEndpoint T z → z ∈ diamPathTreeVerts T p →
          z = a ∨ z = b := fun {z} hz hzm ↦ by
        by_contra hnor; push Not at hnor
        have hz_leaf := isLeaf_of_isDiametricalEndpoint hT hz
        let S : Set V := {u : V | IsBranchVertex T u}
        obtain ⟨u, huS, hmin_u⟩ :=
          Set.exists_min_image S (T.dist z) (Set.toFinite S) ⟨u₀, hu₀⟩
        have hst : IsStemAt T (hT.uniquePath z u) :=
          (isStemAt_iff_nearest_isBranchVertex hT).mpr ⟨hz_leaf, huS, rfl, hmin_u⟩
        have hzu : z ≠ u := fun h ↦ not_isLeaf_of_isBranchVertex huS (h ▸ hz_leaf)
        have hz_stem : z ∈ stemInterior T z :=
          ⟨u, hT.uniquePath z u, hst, Walk.start_mem_support _, hzu⟩
        exact (mem_diamPathTreeVerts_iff_of_isTree hT hp).mp hzm z hz hnor.1 hnor.2 hz_stem
      have hx_eq : x = ep.1 ∨ x = ep.2 :=
        (hmem_end ⟨y.1, q, hq⟩ x.2).imp Subtype.ext Subtype.ext
      have hy_eq : y = ep.1 ∨ y = ep.2 :=
        (hmem_end ⟨x.1, q.reverse, hq.reverse⟩ y.2).imp Subtype.ext Subtype.ext
      rcases hx_eq with rfl | rfl <;> rcases hy_eq with rfl | rfl
      · exact (hxy_ne rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hxy_ne rfl).elim
    · push Not at hbr
      have hx_leaf := isLeaf_of_isDiametricalEndpoint hT ⟨y.1, q, hq⟩
      have hy_leaf := isLeaf_of_isDiametricalEndpoint hT ⟨x.1, q.reverse, hq.reverse⟩
      have hleaf_ab : ∀ {z : V}, T.IsLeaf z → z = a ∨ z = b := fun {z} hz ↦ by
        by_contra hnor; push Not at hnor
        let H := hT.pathSubgraph a b
        have hH : H.IsSubtree := hT.isSubtree_pathSubgraph a b
        by_cases hz_H : z ∈ H.verts
        · rw [hT.mem_verts_pathSubgraph_iff] at hz_H
          rcases isLeaf_mem_support_eq_endpoints (hT.uniquePath_isPath a b) hz hz_H with h | h
          · exact hnor.1 h
          · exact hnor.2 h
        · set y₀ := hT.nearestSubtreeVertex hH z
          have hzy₀ : y₀.1 ≠ z := fun heq ↦ hz_H (heq ▸ y₀.2)
          obtain ⟨y', hyy', hy'_supp⟩ := exists_first_step (hT.uniquePath y₀.1 z) hzy₀
          have hy'_not_H : y' ∉ H.verts := by
            intro hy'H
            have hspec : T.dist z y' = T.dist z y₀.1 + T.dist y₀.1 y' :=
              nearest_dist_eq hT hH z hy'H
            have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hy'_supp
            have hd1 : T.dist y₀.1 y' = 1 := dist_eq_one_iff_adj.mpr hyy'
            have hc1 : T.dist z y' = T.dist y' z := SimpleGraph.dist_comm
            have hc2 : T.dist z y₀.1 = T.dist y₀.1 z := SimpleGraph.dist_comm
            omega
          have ha_leaf := isLeaf_of_isDiametricalEndpoint hT ⟨b, p, hp⟩
          have hb_leaf := isLeaf_of_isDiametricalEndpoint hT ⟨a, p.reverse, hp.reverse⟩
          let r := hT.uniquePath a b
          have hr_path : r.IsPath := hT.uniquePath_isPath a b
          have hy₀_supp : y₀.1 ∈ r.support := hT.mem_verts_pathSubgraph_iff.mp y₀.2
          have hy₀_ne_a : y₀.1 ≠ a := fun h ↦ by
            obtain ⟨w, haw, hw_supp⟩ := exists_first_step r hp.2.1
            have hsnd_eq : w = y' := ha_leaf.eq_of_adj haw (h ▸ hyy')
            exact hy'_not_H (hsnd_eq ▸ hT.mem_verts_pathSubgraph_iff.mpr hw_supp)
          have hy₀_ne_b : y₀.1 ≠ b := fun h ↦ by
            obtain ⟨w, hbw, hw_supp⟩ := exists_first_step r.reverse hp.2.1.symm
            have hsnd_eq : w = y' := hb_leaf.eq_of_adj hbw (h ▸ hyy')
            have hw_r : w ∈ r.support := by
              rwa [Walk.support_reverse, List.mem_reverse] at hw_supp
            exact hy'_not_H (hsnd_eq ▸ hT.mem_verts_pathSubgraph_iff.mpr hw_r)
          obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hy₀_supp
          have hi0 : 0 < i := Nat.pos_of_ne_zero fun h0 ↦
            hy₀_ne_a (by rw [← hi_eq, h0, Walk.getVert_zero])
          have hiL : i < r.length := lt_of_le_of_ne hi_le fun hL ↦
            hy₀_ne_b (by rw [← hi_eq, hL, Walk.getVert_length])
          let v₁ := r.getVert (i - 1)
          let v₂ := r.getVert (i + 1)
          have hadj1 : T.Adj y₀.1 v₁ := by
            have h' := r.adj_getVert_succ (i := i - 1) (by omega)
            have hs : i - 1 + 1 = i := by omega
            rw [hs, hi_eq] at h'; exact h'.symm
          have hadj2 : T.Adj y₀.1 v₂ := by
            have h' := r.adj_getVert_succ (i := i) hiL; rwa [hi_eq] at h'
          have hv₁_H : v₁ ∈ H.verts :=
            hT.mem_verts_pathSubgraph_iff.mpr (Walk.getVert_mem_support r _)
          have hv₂_H : v₂ ∈ H.verts :=
            hT.mem_verts_pathSubgraph_iff.mpr (Walk.getVert_mem_support r _)
          have h12 : v₁ ≠ v₂ := fun heq ↦ by
            have hinj := hr_path.getVert_injOn (by omega : i - 1 ≤ r.length)
              (by omega : i + 1 ≤ r.length) heq
            omega
          exact hbr y₀.1 (two_lt_ncard_neighborSet_of_three hadj1 hadj2 hyy' h12
            (fun h ↦ hy'_not_H (h ▸ hv₁_H)) (fun h ↦ hy'_not_H (h ▸ hv₂_H)))
      have hx_eq : x = ep.1 ∨ x = ep.2 := (hleaf_ab hx_leaf).imp Subtype.ext Subtype.ext
      have hy_eq : y = ep.1 ∨ y = ep.2 := (hleaf_ab hy_leaf).imp Subtype.ext Subtype.ext
      rcases hx_eq with rfl | rfl <;> rcases hy_eq with rfl | rfl
      · exact (hxy_ne rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hxy_ne rfl).elim

/-- Pushforward of `(diamPathInducedTree T p).eccentricGraph` to a spanning `SimpleGraph V` (edges
between vertices of `diamPathTreeVerts T p` that are adjacent in the eccentric graph of that
induced tree). -/
def diamPathEccentricPiece (T : SimpleGraph V) {a b : V} (p : T.Walk a b) : SimpleGraph V :=
  (diamPathInducedTree T p).eccentricGraph.map (Function.Embedding.subtype _)

theorem diamPathEccentricPiece_adj [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} {p : T.Walk a b} (hp : IsDiametricalPath T p) {u v : V} :
    (diamPathEccentricPiece T p).Adj u v ↔
      u ∈ diamPathTreeVerts T p ∧ v ∈ diamPathTreeVerts T p ∧ T.eccentricGraph.Adj u v := by
  have htree := isTree_diamPathInducedTree hT hp
  have hnt_sub := nontrivial_diamPathTreeVerts hT hp
  have hnt : Nontrivial V := ⟨a, b, hp.2.1⟩
  rw [diamPathEccentricPiece, map_adj]
  constructor
  · rintro ⟨x, y, hadj, rfl, rfl⟩
    refine ⟨x.2, y.2, ?_⟩
    rw [htree.connected.eccentricGraph_adj_iff_dist_eq_min,
      dist_diamPathInducedTree hT hp, natEccent_diamPathInducedTree hT hp,
      natEccent_diamPathInducedTree hT hp] at hadj
    exact hT.connected.eccentricGraph_adj_iff_dist_eq_min.mpr hadj
  · rintro ⟨hu, hv, hadj⟩
    refine ⟨⟨u, hu⟩, ⟨v, hv⟩, ?_, rfl, rfl⟩
    rw [htree.connected.eccentricGraph_adj_iff_dist_eq_min,
      dist_diamPathInducedTree hT hp, natEccent_diamPathInducedTree hT hp,
      natEccent_diamPathInducedTree hT hp]
    exact hT.connected.eccentricGraph_adj_iff_dist_eq_min.mp hadj

private lemma exists_diametricalPath_containing_pair [Finite V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) {v w : V} (hvw : T.IsEccentricTo w v) :
    ∃ (a b : V) (p : T.Walk a b), IsDiametricalPath T p ∧
      v ∈ diamPathTreeVerts T p ∧ w ∈ diamPathTreeVerts T p := by
  have hed : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  have hw_ecc : T.natEccent w = T.diam := hT.natEccent_eq_diam_of_isEccentricTo hed hvw
  obtain ⟨a₀, ha₀w⟩ := hT.connected.exists_dist_eq_natEccent w
  rw [hw_ecc] at ha₀w
  let p₀ := hT.uniquePath a₀ w
  have hp₀ : IsDiametricalPath T p₀ := (isDiametricalPath_uniquePath_iff hT).mpr ha₀w
  have hw_mem₀ : w ∈ diamPathTreeVerts T p₀ :=
    mem_diamPathTreeVerts_of_mem_support hT hp₀ (Walk.end_mem_support p₀)
  by_cases hv_mem₀ : v ∈ diamPathTreeVerts T p₀
  · exact ⟨a₀, w, p₀, hp₀, hv_mem₀, hw_mem₀⟩
  · have hnot := (mem_diamPathTreeVerts_iff_of_isTree hT hp₀).not.mp hv_mem₀
    push Not at hnot
    obtain ⟨z, hz_end, _, hzw, hv_stem⟩ := hnot
    by_cases hwz : w = z
    · exact False.elim (hzw hwz.symm)
    · obtain ⟨u, st, hst, hv_supp, _⟩ := hv_stem
      have hst_eq : st = hT.uniquePath z u := hT.uniquePath_eq_of_isPath hst.2.2.1
      have hw_leaf : T.IsLeaf w := hT.isLeaf_of_isEccentricTo hvw
      have hw_not_st : w ∉ st.support := fun hmem ↦ by
        by_cases hwu : w = u
        · exact not_isLeaf_of_isBranchVertex hst.2.1 (hwu ▸ hw_leaf)
        · exact hwz (isLeaf_in_stemInterior_eq ⟨u, st, hst, hmem, hwu⟩ hw_leaf)
      let H := hT.pathSubgraph z u
      have hH : H.IsSubtree := hT.isSubtree_pathSubgraph z u
      have hnear_w : (hT.nearestSubtreeVertex hH w).1 = u :=
        nearestSubtreeVertex_stem_eq_end hT hst hw_not_st
      have hv_H : v ∈ H.verts := by rw [hT.mem_verts_pathSubgraph_iff, ← hst_eq]; exact hv_supp
      have hz_H : z ∈ H.verts := hT.left_mem_verts_pathSubgraph z u
      have hsw_v := nearest_dist_eq hT hH w hv_H
      have hsw_z := nearest_dist_eq hT hH w hz_H
      rw [hnear_w] at hsw_v hsw_z
      have hzv_u := hT.dist_add_dist_eq_of_mem_uniquePath_support (hst_eq ▸ hv_supp)
      obtain ⟨z', _, hqz⟩ := hz_end
      have hz_ecc : T.natEccent z = T.diam :=
        le_antisymm (ENat.toNat_le_toNat eccent_le_ediam hed)
          (hqz.2.2.2.1 ▸ hT.connected.dist_le_natEccent z z')
      have hzw_ge : ∀ y : V, T.dist z y ≤ T.dist z w := fun y ↦ by
        by_cases hy_supp : y ∈ st.support
        · have hy_u := hT.dist_add_dist_eq_of_mem_uniquePath_support (hst_eq ▸ hy_supp)
          have hwu_pos : 0 < T.dist w u := (hT.connected w u).pos_dist_of_ne
            (fun h ↦ hw_not_st (h ▸ Walk.end_mem_support st))
          have hc1 : T.dist w z = T.dist z w := SimpleGraph.dist_comm
          have hc2 : T.dist u z = T.dist z u := SimpleGraph.dist_comm
          omega
        · have hnear_y := nearestSubtreeVertex_stem_eq_end hT hst hy_supp
          have hsy_v := nearest_dist_eq hT hH y hv_H
          have hsy_z := nearest_dist_eq hT hH y hz_H
          rw [hnear_y] at hsy_v hsy_z
          have hy_le : T.dist y v ≤ T.dist w v := by
            rw [hvw.dist_eq_natEccent, SimpleGraph.dist_comm]
            exact hT.connected.dist_le_natEccent v y
          have hc1 : T.dist y z = T.dist z y := SimpleGraph.dist_comm
          have hc2 : T.dist w z = T.dist z w := SimpleGraph.dist_comm
          omega
      obtain ⟨y₀, hy₀⟩ := hT.connected.exists_dist_eq_natEccent z
      have hzw_diam : T.dist z w = T.diam :=
        le_antisymm (dist_le_diam hed)
          (calc T.diam = T.natEccent z := hz_ecc.symm
            _ = T.dist y₀ z := hy₀.symm
            _ = T.dist z y₀ := SimpleGraph.dist_comm
            _ ≤ T.dist z w := hzw_ge y₀)
      let pq := hT.uniquePath z w
      have hpq : IsDiametricalPath T pq := (isDiametricalPath_uniquePath_iff hT).mpr hzw_diam
      have hv_on_pq : v ∈ pq.support := by
        have hzw_v : T.dist z v + T.dist v w = T.dist z w := by
          have hc1 : T.dist w z = T.dist z w := SimpleGraph.dist_comm
          have hc2 : T.dist w v = T.dist v w := SimpleGraph.dist_comm
          have hc3 : T.dist u v = T.dist v u := SimpleGraph.dist_comm
          have hc4 : T.dist u z = T.dist z u := SimpleGraph.dist_comm
          omega
        let r := (hT.uniquePath z v).append (hT.uniquePath v w)
        have hr_path : r.IsPath := by
          rw [Walk.isPath_def, Walk.support_append]
          refine List.nodup_append.mpr ⟨(hT.uniquePath_isPath z v).support_nodup,
            (hT.uniquePath_isPath v w).support_nodup.tail, fun x hx₁ y hy₂ hxy ↦ ?_⟩
          subst hxy
          have hx₂ : x ∈ (hT.uniquePath v w).support := List.mem_of_mem_tail hy₂
          have hne_v : x ≠ v := by
            intro hEq
            have hnd := (hT.uniquePath_isPath v w).support_nodup
            cases hq' : hT.uniquePath v w with
            | nil =>
              have hlen0 := congrArg Walk.length hq'
              rw [hT.uniquePath_length_eq_dist] at hlen0
              exact hvw.ne.symm (hT.connected.dist_eq_zero_iff.mp hlen0)
            | cons _ _ =>
              rw [hq'] at hnd hy₂
              exact (List.nodup_cons.mp hnd).1 (hEq ▸ hy₂)
          have d1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hx₁
          have d2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hx₂
          have htri_x := hT.connected.dist_triangle (u := z) (v := x) (w := w)
          have hpos : 0 < T.dist x v := (hT.connected x v).pos_dist_of_ne hne_v
          have hc : T.dist v x = T.dist x v := SimpleGraph.dist_comm
          omega
        have hr_eq : r = pq := hT.uniquePath_eq_of_isPath hr_path
        rw [← hr_eq, Walk.mem_support_append_iff]
        exact Or.inl (Walk.end_mem_support _)
      exact ⟨z, w, pq, hpq,
        mem_diamPathTreeVerts_of_mem_support hT hpq hv_on_pq,
        mem_diamPathTreeVerts_of_mem_support hT hpq (Walk.end_mem_support pq)⟩

/-- **Theorem 1** (`\label{thm:structureThrm}`, `Verson2.tex:645-648`): for every nontrivial finite
tree `T`, the eccentric graph `T.eccentricGraph` equals the supremum (graph union) of the eccentric
graphs `diamPathEccentricPiece T p` of the subtrees induced by all diametrical paths `p` of `T`. -/
theorem eccentricGraph_eq_iSup_diamPathInducedTree [Finite V] [Nontrivial V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    T.eccentricGraph =
      ⨆ (a : V) (b : V) (p : {q : T.Walk a b // IsDiametricalPath T q}),
        diamPathEccentricPiece T p.1 := by
  ext u v
  simp only [iSup_adj]
  constructor
  · intro hadj
    rcases hadj with huv | hvu
    · obtain ⟨a, b, p, hp, hv, hu⟩ := exists_diametricalPath_containing_pair hT huv
      exact ⟨a, b, ⟨p, hp⟩, (diamPathEccentricPiece_adj hT hp).mpr ⟨hu, hv, Or.inl huv⟩⟩
    · obtain ⟨a, b, p, hp, hu, hv⟩ := exists_diametricalPath_containing_pair hT hvu
      exact ⟨a, b, ⟨p, hp⟩, (diamPathEccentricPiece_adj hT hp).mpr ⟨hu, hv, Or.inr hvu⟩⟩
  · rintro ⟨a, b, ⟨p, hp⟩, hpiece⟩
    exact ((diamPathEccentricPiece_adj hT hp).mp hpiece).2.2

/-- Indexed finite-family formulation of **Theorem 1** (`\label{thm:structureThrm}`,
`Verson2.tex:645-648`): if `(Q i)_{i : ι}` is a family of diametrical paths in `T` representing
every diametrical path subgraph of `T`, then `E(T) = ⨆ i, E(T_i)`. -/
theorem eccentricGraph_eq_iSup_indexed_diamPathInducedTree [Finite V] [Nontrivial V]
    {T : SimpleGraph V} (hT : T.IsTree) {ι : Type*} {v₀ vₙ : ι → V}
    (Q : ∀ i, T.Walk (v₀ i) (vₙ i)) (hQ : ∀ i, IsDiametricalPath T (Q i))
    (hcov : ∀ ⦃a b : V⦄ (p : T.Walk a b), IsDiametricalPath T p →
      ∃ i : ι, (Q i).toSubgraph = p.toSubgraph) :
    T.eccentricGraph = ⨆ i : ι, diamPathEccentricPiece T (Q i) := by
  rw [eccentricGraph_eq_iSup_diamPathInducedTree hT]
  ext u v
  simp only [iSup_adj]
  constructor
  · rintro ⟨a, b, ⟨p, hp⟩, hpiece⟩
    obtain ⟨i, hsub_eq⟩ := hcov p hp
    have hverts_eq : diamPathTreeVerts T (Q i) = diamPathTreeVerts T p := by
      have hsym : s(v₀ i, vₙ i) = s(a, b) := by
        have hend_mem : ∀ w ∈ ({v₀ i, vₙ i} : Set V), w ∈ ({a, b} : Set V) := by
          intro w hw
          have hw_in : w ∈ p.support := by
            have hm : w ∈ (Q i).toSubgraph.verts :=
              hw.elim (fun h ↦ h.symm ▸ Walk.start_mem_verts_toSubgraph (Q i))
                (fun h ↦ h.symm ▸ Walk.end_mem_verts_toSubgraph (Q i))
            rwa [hsub_eq, Walk.verts_toSubgraph] at hm
          have hw_leaf : T.IsLeaf w :=
            hw.elim (fun h ↦ h ▸ isLeaf_of_isDiametricalEndpoint hT ⟨vₙ i, Q i, hQ i⟩)
              (fun h ↦ h ▸ isLeaf_of_isDiametricalEndpoint hT
                ⟨v₀ i, (Q i).reverse, (hQ i).reverse⟩)
          exact isLeaf_mem_support_eq_endpoints hp.1 hw_leaf hw_in
        rcases hend_mem (v₀ i) (Or.inl rfl) with h1 | h1 <;>
          rcases hend_mem (vₙ i) (Or.inr rfl) with h2 | h2
        · exact ((hQ i).2.1 (h1.trans h2.symm)).elim
        · rw [h1, h2]
        · rw [h1, h2]; exact Sym2.eq_swap
        · exact ((hQ i).2.1 (h1.trans h2.symm)).elim
      ext x
      rw [mem_diamPathTreeVerts_iff_of_isTree hT (hQ i), mem_diamPathTreeVerts_iff_of_isTree hT hp]
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]
        exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦
          ⟨fun h hza hzb ↦ h hzb hza, fun h hzb hza ↦ h hza hzb⟩
    obtain ⟨hu, hv, hadj⟩ := (diamPathEccentricPiece_adj hT hp).mp hpiece
    exact ⟨i, (diamPathEccentricPiece_adj hT (hQ i)).mpr
      ⟨hverts_eq.symm ▸ hu, hverts_eq.symm ▸ hv, hadj⟩⟩
  · rintro ⟨i, hpiece⟩
    exact ⟨v₀ i, vₙ i, ⟨Q i, hQ i⟩, hpiece⟩

/-- Concrete 12-vertex tree `T` from Figure 2 / **Example 2** (`\label{exm:structureThm}`,
`Verson2.tex:327-372, 659-663`), with 0-indexed vertices `0..11` corresponding to labels `1..12`. -/
def exampleTree12 : SimpleGraph (Fin 12) :=
  SimpleGraph.fromEdgeSet
    {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6),
     s(2, 7), s(7, 8), s(7, 11), s(3, 9), s(9, 10)}

/-- **Example 2**: `exampleTree12` is a tree whose eccentric graph
decomposes as the union of the eccentric graphs of the subtrees induced from its diametrical
paths. -/
theorem isTree_exampleTree12 :
    exampleTree12.IsTree ∧
      exampleTree12.eccentricGraph =
        ⨆ (a : Fin 12) (b : Fin 12) (p : {q : exampleTree12.Walk a b // IsDiametricalPath
          exampleTree12 q}), diamPathEccentricPiece exampleTree12 p.1 := by
  have htree : exampleTree12.IsTree := by
    let parent : Fin 12 → Fin 12
      | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4
      | 6 => 5 | 7 => 2 | 8 => 7 | 9 => 3 | 10 => 9 | 11 => 7
    let depth : Fin 12 → ℕ
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 6 | 7 => 3 | 8 => 4 | 9 => 4 | 10 => 5 | 11 => 4
    have hadj_iff : ∀ u v : Fin 12, exampleTree12.Adj u v ↔
        (u ≠ 0 ∧ v = parent u) ∨ (v ≠ 0 ∧ u = parent v) := by
      simp only [exampleTree12, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_iff]
      decide
    have hlt_parent : ∀ v : Fin 12, v ≠ 0 → depth (parent v) < depth v := by decide
    have hreach0 : ∀ v : Fin 12, exampleTree12.Reachable 0 v := by
      have hstep : ∀ d : ℕ, ∀ v : Fin 12, depth v ≤ d → exampleTree12.Reachable 0 v := by
        intro d
        induction d with
        | zero =>
          intro v hv
          have hv0 : v = 0 := by
            revert v hv; decide
          subst hv0; exact Reachable.rfl
        | succ d ih =>
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; exact Reachable.rfl
          · have hlt := hlt_parent v hv0
            have hadj : exampleTree12.Adj v (parent v) :=
              (hadj_iff v (parent v)).mpr (Or.inl ⟨hv0, rfl⟩)
            exact (ih (parent v) (by omega)).trans hadj.symm.reachable
      exact fun v ↦ hstep (depth v) v le_rfl
    have hconn : exampleTree12.Connected := ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩
    have hacyc : exampleTree12.IsAcyclic := by
      refine isAcyclic_of_forall_adj_le_eq depth fun v u w hvu hvw hle1 hle2 ↦ ?_
      rcases (hadj_iff v u).mp hvu with ⟨hv0, rfl⟩ | ⟨hu0, rfl⟩
      · rcases (hadj_iff v w).mp hvw with ⟨_, rfl⟩ | ⟨hw0, rfl⟩
        · rfl
        · exact absurd (hlt_parent w hw0) (by omega)
      · exact absurd (hlt_parent u hu0) (by omega)
    exact ⟨hconn, hacyc⟩
  exact ⟨htree, eccentricGraph_eq_iSup_diamPathInducedTree htree⟩

/-! ### 3. Proposition 1: Monotone Eccentricity Chains in `E(T)` -/

/-- **Proposition 1** (`\label{prop:Ecc_is_smallest_or_largest_in_tree}`, `Verson2.tex:725-728`):
for any finite tree `T`, there do not exist `v₁, v₂, v₃` in `T` such that `v₁ ~_{E(T)} v₂`,
`v₂ ~_{E(T)} v₃`, and `e_T(v₁) < e_T(v₂) < e_T(v₃)`. -/
theorem not_exists_adj_eccentricGraph_strictMono_natEccent [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    ¬ ∃ v₁ v₂ v₃ : V, T.eccentricGraph.Adj v₁ v₂ ∧ T.eccentricGraph.Adj v₂ v₃ ∧
      T.natEccent v₁ < T.natEccent v₂ ∧ T.natEccent v₂ < T.natEccent v₃ := by
  rintro ⟨v₁, v₂, v₃, h12, h23, hlt12, hlt23⟩
  have : Nonempty V := ⟨v₁⟩
  have hed : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  have he12 : T.eccent v₁ < T.eccent v₂ := by
    rw [← hT.connected.coe_natEccent v₁, ← hT.connected.coe_natEccent v₂]
    exact Nat.cast_lt.mpr hlt12
  have he23 : T.eccent v₂ < T.eccent v₃ := by
    rw [← hT.connected.coe_natEccent v₂, ← hT.connected.coe_natEccent v₃]
    exact Nat.cast_lt.mpr hlt23
  exact hT.not_strictMono_eccentricGraph_two hed h12 h23 he12 he23

/-- Summary consequence of **Proposition 1** (`Verson2.tex:868-869`): in any finite tree `T`, the
eccentricity of every vertex `v` is either the smallest or the largest among the eccentricities of
its neighbors in `T.eccentricGraph`. -/
theorem natEccent_le_or_ge_of_adj_eccentricGraph [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (v : V) :
    (∀ w : V, T.eccentricGraph.Adj v w → T.natEccent v ≤ T.natEccent w) ∨
      (∀ w : V, T.eccentricGraph.Adj v w → T.natEccent w ≤ T.natEccent v) := by
  by_contra hnor
  push Not at hnor
  obtain ⟨⟨w₁, hw₁, hlt₁⟩, ⟨w₂, hw₂, hlt₂⟩⟩ := hnor
  exact not_exists_adj_eccentricGraph_strictMono_natEccent hT
    ⟨w₁, v, w₂, hw₁.symm, hw₂, hlt₁, hlt₂⟩

end StructureTheorem

end Papers.arxiv_2309_06338
