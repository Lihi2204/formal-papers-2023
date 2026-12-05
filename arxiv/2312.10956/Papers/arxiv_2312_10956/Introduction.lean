module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhanyamol Antony, Anita Das, Shirish
   Gosavi, Dalu Jacob, Shashanka Kulamarva, "Spanning caterpillar in biconvex bipartite graphs",
   arXiv:2312.10956, https://arxiv.org/abs/2312.10956v1, DOI:
   https://doi.org/10.1016/j.dam.2024.05.016. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.DominatingPath
public import PaperLib.Combinatorics.SimpleGraph.BiconvexBipartite.Basic
public import PaperLib.Combinatorics.SimpleGraph.BiconvexBipartite.Permutation
public import PaperLib.Combinatorics.SimpleGraph.BiconvexBipartite.StraightOrdering
public import PaperLib.Combinatorics.SimpleGraph.BiconvexBipartite.StraightPath
public import PaperLib.Combinatorics.SimpleGraph.AsteroidalTriple

/-!
# Preliminaries, Background Inclusions, and Shortest `S`-Path Counterexamples

Formalization under standard Lean axioms of the introductory definitions, characterizations,
inclusions, separating examples, and errata analysis for *Spanning caterpillar in biconvex
bipartite graphs* (`arXiv:2312.10956v1`):

- **Residual-path caterpillar characterization**
  (`isCaterpillar_iff_isTree_and_exists_dominating_isPath`): a finite graph is a caterpillar if
  and only if it is a tree admitting a simple path dominating every vertex.
- **Small trees and seven-vertex sharpness** (`lem_SmallTreesAreCaterpillars`,
  `not_exists_spanning_caterpillar_subdividedClaw`): every finite tree on at most `6` vertices is
  a caterpillar, whereas the `7`-vertex subdivided claw admits no spanning caterpillar subgraph.
- **Graph-class inclusions and consecutive neighborhood property**
  (`thm_bipartite_permutation_is_biconvex_bipartite`, `thm_chain_is_biconvex_bipartite`,
  `obs_BiconvexConsecutiveProperty_left`, `obs_BiconvexConsecutiveProperty_right`).
- **Straight orderings and shortest `S`-path counterexamples & repairs**
  (`thm_BiconvexSOrdering`, `thm_ShortestSPath_counterexample_pathGraph_four`,
  `distThreeEightVertexGraph`, `thm_ShortestSPath_existential_counterexample`,
  `thm_ShortestSPath_repair`, `thm_ShortestSPath_same_part_left`,
  `thm_ShortestSPath_same_part_right`): refutes both the fixed-ordering and existential
  statements of the shortest `S`-path claim at distance `3`, while verifying the repaired
  statements away from distance `3` and within each bipartition part.
- **AT-free spanning caterpillars, non-AT-free witness, and convex bipartite separation**
  (`thm_ATFree_exists_spanning_caterpillar`, `biconvexNonATFreeGraph`, `figureOneGraph`,
  `figureOneGraphIsoSubdividedClaw`).
-/

public section

namespace Papers.arxiv_2312_10956

/-! ### 1. Residual-Path Caterpillar Characterization and Small-Tree Sharpness -/

section Caterpillars

private def pathGraphWalk (n : ℕ) :
    ∀ (i : ℕ) (hi : i < n), (SimpleGraph.pathGraph n).Walk ⟨0, by omega⟩ ⟨i, hi⟩
  | 0, _ => .nil
  | i + 1, hi =>
    (pathGraphWalk n i (by omega)).concat
      (SimpleGraph.pathGraph_adj.mpr (by dsimp only; omega))

private lemma mem_support_pathGraphWalk (n i : ℕ) (hi : i < n) (j : Fin n) :
    j ∈ (pathGraphWalk n i hi).support ↔ j.1 ≤ i := by
  induction i with
  | zero =>
    simp only [pathGraphWalk, SimpleGraph.Walk.support_nil, List.mem_singleton, Fin.ext_iff,
      Nat.le_zero]
  | succ i ih =>
    simp only [pathGraphWalk, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton,
      ih (by omega), Fin.ext_iff]
    omega

private lemma nodup_support_pathGraphWalk (n i : ℕ) (hi : i < n) :
    (pathGraphWalk n i hi).support.Nodup := by
  induction i with
  | zero =>
    simp only [pathGraphWalk, SimpleGraph.Walk.support_nil, List.nodup_singleton]
  | succ i ih =>
    rw [pathGraphWalk, SimpleGraph.Walk.support_concat, List.nodup_append]
    refine ⟨ih (by omega), List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
    rw [List.mem_singleton] at hy
    subst hy hxy
    have hle := (mem_support_pathGraphWalk n i (by omega) ⟨i + 1, hi⟩).mp hx
    dsimp only at hle
    omega

private lemma not_all_leaf_of_adj_of_exists_compl {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {x y z : V} (hxy : G.Adj x y) (hx : G.IsLeaf x) (hy : G.IsLeaf y)
    (hz : z ∉ G.leafSet) : False := by
  obtain ⟨q⟩ := hconn.preconnected x z
  have hall : ∀ {a b : V} (r : G.Walk a b), a ∈ ({x, y} : Set V) → b ∈ ({x, y} : Set V) := by
    intro a b r
    induction r with
    | nil => exact id
    | @cons _ _ _ hab _ ih =>
      exact fun ha ↦ ih <| ha.elim (fun h ↦ Or.inr (hx.eq_of_adj (h ▸ hab) hxy))
        fun h ↦ Or.inl (hy.eq_of_adj (h ▸ hab) hxy.symm)
  rcases hall q (.inl rfl) with rfl | rfl
  · exact hz hx
  · exact hz hy

/-- Residual-path characterization of finite caterpillars: a finite simple graph `T` is a
caterpillar if and only if it is a tree admitting a simple path `p` whose support dominates every
vertex of `T`. -/
theorem isCaterpillar_iff_isTree_and_exists_dominating_isPath {V : Type*} [Finite V]
    (T : SimpleGraph V) :
    T.IsCaterpillar ↔
      T.IsTree ∧ ∃ (u v : V) (p : T.Walk u v), p.IsPath ∧
        ∀ x : V, x ∈ p.support ∨ ∃ y ∈ p.support, T.Adj x y := by
  classical
  refine ⟨fun hcat ↦ ⟨hcat.isTree, ?_⟩, fun ⟨hT, u, v, p, hp, hdom⟩ ↦ ?_⟩
  · obtain ⟨_, ⟨e⟩⟩ :=
      (SimpleGraph.isCaterpillar_iff_isTree_and_nonempty_iso_pathGraph_compl_leafSet T).mp hcat
    by_cases hm : T.leafSetᶜ.ncard = 0
    · have hc : T.leafSetᶜ = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hm
      have hleaf : ∀ w : V, T.IsLeaf w := fun w ↦ by
        by_contra hnl
        exact absurd (Set.mem_compl hnl) (hc ▸ Set.notMem_empty w)
      obtain ⟨u₀⟩ := hcat.isTree.connected.nonempty
      refine ⟨u₀, u₀, .nil, SimpleGraph.Walk.IsPath.nil, fun x ↦ ?_⟩
      by_cases hx : x = u₀
      · subst hx; exact .inl (by simp)
      · obtain ⟨q⟩ := hcat.isTree.connected.preconnected u₀ x
        obtain ⟨p₀, hp₀⟩ := q.toPath
        cases p₀ with
        | nil => exact absurd rfl hx
        | @cons _ w _ huw q1 =>
          cases q1 with
          | nil => exact .inr ⟨u₀, by simp, huw.symm⟩
          | @cons _ z _ hwz q2 =>
            exfalso
            have hz_eq : z = u₀ := (hleaf w).eq_of_adj hwz huw.symm
            have hmem : u₀ ∈ (SimpleGraph.Walk.cons hwz q2).support := by
              rw [SimpleGraph.Walk.support_cons, List.mem_cons]
              exact .inr (hz_eq ▸ q2.start_mem_support)
            have hnodup := hp₀.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
            exact hnodup.1 hmem
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm
      rw [hk] at e
      let f : SimpleGraph.pathGraph (k + 1) ↪g T :=
        (SimpleGraph.Embedding.induce T.leafSetᶜ).comp e.symm.toEmbedding
      let w := pathGraphWalk (k + 1) k (Nat.lt_succ_self k)
      have hw_nodup : w.support.Nodup := nodup_support_pathGraphWalk (k + 1) k (Nat.lt_succ_self k)
      let p : T.Walk (f ⟨0, by omega⟩) (f ⟨k, by omega⟩) := w.map f.toHom
      have hp_isPath : p.IsPath := SimpleGraph.Walk.IsPath.mk' <| by
        rw [SimpleGraph.Walk.support_map]
        exact hw_nodup.map f.injective
      refine ⟨f ⟨0, by omega⟩, f ⟨k, by omega⟩, p, hp_isPath, fun x ↦ ?_⟩
      have mem_of_notMem_leafSet : ∀ {z : V}, z ∉ T.leafSet → z ∈ p.support := fun {z} hz ↦ by
        let j : Fin (k + 1) := e ⟨z, hz⟩
        have hjw : j ∈ w.support :=
          (mem_support_pathGraphWalk (k + 1) k (Nat.lt_succ_self k) j).mpr
            (Nat.le_of_lt_succ j.isLt)
        have hfz : f j = z := congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)
        rw [← hfz]
        simp only [p, SimpleGraph.Walk.support_map, List.mem_map]
        exact ⟨j, hjw, rfl⟩
      by_cases hx : x ∈ T.leafSet
      · obtain ⟨y, hxy⟩ := hx.nonempty_neighborSet
        obtain ⟨z, hz⟩ := Set.nonempty_of_ncard_ne_zero hm
        have hy : y ∉ T.leafSet := fun hyL ↦
          not_all_leaf_of_adj_of_exists_compl hcat.isTree.connected hxy hx hyL hz
        exact .inr ⟨y, mem_of_notMem_leafSet hy, hxy⟩
      · exact .inl (mem_of_notMem_leafSet hx)
  · obtain ⟨T', hT'le, hT'cat⟩ := hp.exists_isCaterpillar_le hdom
    have hmin : Minimal SimpleGraph.Connected T :=
      SimpleGraph.isTree_iff_minimal_connected.mp hT
    have heq : T' = T := le_antisymm hT'le (hmin.le_of_le hT'cat.isTree.connected hT'le)
    exact heq ▸ hT'cat

/-- Every finite tree on at most `6` vertices is a caterpillar. -/
theorem lem_SmallTreesAreCaterpillars {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : Nat.card V ≤ 6) : T.IsCaterpillar :=
  hT.isCaterpillar_of_natCard_le_six hcard

private lemma not_exists_spanning_caterpillar_of_not_exists_le {V : Type*} {G : SimpleGraph V}
    (hno : ¬ ∃ T ≤ G, T.IsCaterpillar) :
    ¬ ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar := by
  rintro ⟨H, hspan, hcat⟩
  let T : SimpleGraph V :=
    { Adj := H.Adj
      symm := H.symm
      loopless := H.loopless }
  have hTG : T ≤ G := fun _ _ h ↦ h.adj_sub
  let e : T ≃g H.coe :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨x, hspan.verts_eq_univ ▸ Set.mem_univ x⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  exact hno ⟨T, hTG, e.isCaterpillar_iff.mpr hcat⟩

/-- Seven-vertex sharpness: the subdivided claw admits no spanning caterpillar subgraph. -/
theorem not_exists_spanning_caterpillar_subdividedClaw :
    ¬ ∃ H : SimpleGraph.subdividedClaw.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar :=
  not_exists_spanning_caterpillar_of_not_exists_le
    SimpleGraph.not_exists_isCaterpillar_le_subdividedClaw

end Caterpillars

/-! ### 2. Biconvex Bipartite Inclusions, Consecutive Property, and Straight Orderings -/

section InclusionsAndStraightOrdering

/-- Every bipartite permutation graph is biconvex bipartite. -/
theorem thm_bipartite_permutation_is_biconvex_bipartite {V : Type*} {G : SimpleGraph V}
    (hperm : G.IsPermutationGraph) (hbip : G.IsBipartite) : G.IsBiconvexBipartite :=
  hperm.isBiconvexBipartite_of_isBipartite hbip

/-- Every finite chain graph is biconvex bipartite. -/
theorem thm_chain_is_biconvex_bipartite {V : Type*} [Finite V] {G : SimpleGraph V}
    (hchain : G.IsChainGraph) : G.IsBiconvexBipartite :=
  hchain.isBiconvexBipartite

/-- Consecutive-neighbor property on the left part `A` of a biconvex ordering. -/
theorem obs_BiconvexConsecutiveProperty_left {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B) {x y w : A} {z : V}
    (hx : G.Adj x.1 z) (hy : G.Adj y.1 z) (hxw : x < w) (hwy : w < y) : G.Adj w.1 z :=
  hG.adj_of_lt_of_lt_left hxw hwy hx hy

/-- Consecutive-neighbor property on the right part `B` of a biconvex ordering. -/
theorem obs_BiconvexConsecutiveProperty_right {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B) {x y w : B} {z : V}
    (hx : G.Adj x.1 z) (hy : G.Adj y.1 z) (hxw : x < w) (hwy : w < y) : G.Adj w.1 z :=
  hG.symm.adj_of_lt_of_lt_left hxw hwy hx hy

/-- Every finite connected biconvex bipartite graph admits a biconvex `S`-ordering. -/
theorem thm_BiconvexSOrdering {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : G.IsBiconvexBipartite) :
    ∃ (A B : Set V) (_ : LinearOrder A) (_ : LinearOrder B), G.IsBiconvexSOrdering A B :=
  hconn.exists_isBiconvexSOrdering hG

end InclusionsAndStraightOrdering

/-! ### 3. Shortest `S`-Path Counterexamples and Sharp Repairs -/

section ShortestSPath

/-- Counterexample refuting the fixed-ordering shortest `S`-path statement on `pathGraph 4` with
`A = {0, 2}` (`0 < 2`) and `B = {1, 3}` ordered as `3 < 1`. -/
theorem thm_ShortestSPath_counterexample_pathGraph_four :
    let A : Set (Fin 4) := {0, 2}
    let B : Set (Fin 4) := {1, 3}
    let ordB : LinearOrder B := SimpleGraph.dualLinearOrder B
    (SimpleGraph.pathGraph 4).Connected ∧
      @SimpleGraph.IsBiconvexSOrdering (Fin 4) (SimpleGraph.pathGraph 4) A B
        inferInstance ordB ∧
      (SimpleGraph.pathGraph 4).dist 0 3 = 3 ∧
      ¬ ∃ p : (SimpleGraph.pathGraph 4).Walk 0 3,
        p.length = (SimpleGraph.pathGraph 4).dist 0 3 ∧
          @SimpleGraph.Walk.IsSPath (Fin 4) (SimpleGraph.pathGraph 4) A B
            inferInstance ordB 0 3 p :=
  ⟨SimpleGraph.connected_pathGraph_add_one 3,
    SimpleGraph.isBiconvexSOrdering_pathGraph_four_dualRight,
    SimpleGraph.dist_zero_three_pathGraph_four,
    SimpleGraph.not_exists_isSPath_shortest_pathGraph_four⟩

/-- An `8`-vertex connected biconvex bipartite graph with bipartition `{0, 1, 2, 3}` and
`{4, 5, 6, 7}` and edges `s(0,4), s(1,4), s(1,5), s(2,4), s(2,5), s(2,6), s(2,7), s(3,5)`,
admitting no biconvex `S`-ordering in which every pair of vertices has a shortest `S`-path. -/
@[expose] def distThreeEightVertexGraph : SimpleGraph (Fin 8) where
  Adj u v :=
    (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
    (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
    (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
    (u = 2 ∧ v = 6) ∨ (u = 6 ∧ v = 2) ∨
    (u = 2 ∧ v = 7) ∨ (u = 7 ∧ v = 2) ∨
    (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      (simp only [Fin.ext_iff] at h; omega)⟩

/-- Definitional unfolding of `distThreeEightVertexGraph.Adj`. -/
lemma distThreeEightVertexGraph_def (u v : Fin 8) :
    distThreeEightVertexGraph.Adj u v =
      ((u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
       (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
       (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1) ∨
       (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
       (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
       (u = 2 ∧ v = 6) ∨ (u = 6 ∧ v = 2) ∨
       (u = 2 ∧ v = 7) ∨ (u = 7 ∧ v = 2) ∨
       (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3)) := rfl

/-- Adjacency characterization in `distThreeEightVertexGraph`. -/
@[simp, grind =] lemma distThreeEightVertexGraph_adj (u v : Fin 8) :
    distThreeEightVertexGraph.Adj u v ↔
      (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
      (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1) ∨
      (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
      (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
      (u = 2 ∧ v = 6) ∨ (u = 6 ∧ v = 2) ∨
      (u = 2 ∧ v = 7) ∨ (u = 7 ∧ v = 2) ∨
      (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) := Iff.rfl

/-- Adjacency in `distThreeEightVertexGraph` is decidable. -/
instance instDecidableRelDistThreeEightVertexGraphAdj :
    DecidableRel distThreeEightVertexGraph.Adj := fun u v ↦
  inferInstanceAs <| Decidable
    ((u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
     (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
     (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1) ∨
     (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
     (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
     (u = 2 ∧ v = 6) ∨ (u = 6 ∧ v = 2) ∨
     (u = 2 ∧ v = 7) ∨ (u = 7 ∧ v = 2) ∨
     (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3))

/-- The graph `distThreeEightVertexGraph` is connected. -/
theorem connected_distThreeEightVertexGraph : distThreeEightVertexGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have r : ∀ a b : Fin 8, distThreeEightVertexGraph.Adj a b →
      distThreeEightVertexGraph.Reachable a b := fun _ _ h ↦ h.reachable
  have h2 : ∀ w : Fin 8, distThreeEightVertexGraph.Reachable 2 w
    | 0 => (r 2 4 (by decide)).trans (r 4 0 (by decide))
    | 1 => (r 2 4 (by decide)).trans (r 4 1 (by decide))
    | 2 => .refl 2
    | 3 => (r 2 5 (by decide)).trans (r 5 3 (by decide))
    | 4 => r 2 4 (by decide)
    | 5 => r 2 5 (by decide)
    | 6 => r 2 6 (by decide)
    | 7 => r 2 7 (by decide)
  exact (h2 u).symm.trans (h2 v)

private def distEightRankB : Fin 8 → Fin 8
  | 6 => 0
  | 4 => 1
  | 5 => 2
  | 7 => 3
  | 0 => 4
  | 1 => 5
  | 2 => 6
  | 3 => 7

private lemma distEightRankB_inj : Function.Injective distEightRankB := by
  decide

/-- The graph `distThreeEightVertexGraph` is biconvex bipartite. -/
theorem isBiconvexBipartite_distThreeEightVertexGraph :
    distThreeEightVertexGraph.IsBiconvexBipartite := by
  let A : Set (Fin 8) := {0, 1, 2, 3}
  let B : Set (Fin 8) := {4, 5, 6, 7}
  have memA (x : Fin 8) : x ∈ A ↔ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by simp [A]
  have memB (x : Fin 8) : x ∈ B ↔ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by simp [B]
  let ordB : LinearOrder B :=
    LinearOrder.lift' (fun b : B ↦ distEightRankB b.1) fun _ _ h ↦
      Subtype.ext (distEightRankB_inj h)
  have hbip : distThreeEightVertexGraph.IsBipartiteWith A B :=
    { disjoint := Set.disjoint_left.mpr fun x hxA hxB ↦ by
        rw [memA] at hxA; rw [memB] at hxB; revert x hxA hxB; decide
      mem_of_adj := fun u v hadj ↦ by
        simp only [memA, memB]; revert u v hadj; decide }
  have huniv : A ∪ B = Set.univ := by
    ext x; simp only [Set.mem_union, memA, memB, Set.mem_univ, iff_true]; revert x; decide
  refine ⟨A, B, inferInstance, ordB, ⟨hbip, huniv, ?_, ?_⟩⟩
  · intro b hb
    refine ⟨?_⟩
    rintro ⟨a₁, ha₁⟩ h1 ⟨a₃, ha₃⟩ h3 ⟨a₂, ha₂⟩ ⟨h12, h23⟩
    change distThreeEightVertexGraph.Adj a₁ b at h1
    change distThreeEightVertexGraph.Adj a₃ b at h3
    change a₁ ≤ a₂ at h12
    change a₂ ≤ a₃ at h23
    change distThreeEightVertexGraph.Adj a₂ b
    have hb' : b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := (memB b).mp hb
    have h1' : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 ∨ a₁ = 3 := (memA a₁).mp ha₁
    have h2' : a₂ = 0 ∨ a₂ = 1 ∨ a₂ = 2 ∨ a₂ = 3 := (memA a₂).mp ha₂
    have h3' : a₃ = 0 ∨ a₃ = 1 ∨ a₃ = 2 ∨ a₃ = 3 := (memA a₃).mp ha₃
    clear hb ha₁ ha₂ ha₃
    revert b a₁ a₂ a₃ hb' h1' h2' h3' h1 h3 h12 h23; decide
  · intro a ha
    refine @Set.OrdConnected.mk B ordB.toPreorder _ ?_
    rintro ⟨b₁, hb₁⟩ h1 ⟨b₃, hb₃⟩ h3 ⟨b₂, hb₂⟩ ⟨h12, h23⟩
    change distThreeEightVertexGraph.Adj a b₁ at h1
    change distThreeEightVertexGraph.Adj a b₃ at h3
    change distEightRankB b₁ ≤ distEightRankB b₂ at h12
    change distEightRankB b₂ ≤ distEightRankB b₃ at h23
    change distThreeEightVertexGraph.Adj a b₂
    have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := (memA a).mp ha
    have h1' : b₁ = 4 ∨ b₁ = 5 ∨ b₁ = 6 ∨ b₁ = 7 := (memB b₁).mp hb₁
    have h2' : b₂ = 4 ∨ b₂ = 5 ∨ b₂ = 6 ∨ b₂ = 7 := (memB b₂).mp hb₂
    have h3' : b₃ = 4 ∨ b₃ = 5 ∨ b₃ = 6 ∨ b₃ = 7 := (memB b₃).mp hb₃
    clear ha hb₁ hb₂ hb₃
    revert a b₁ b₂ b₃ ha' h1' h2' h3' h1 h3 h12 h23; decide

private lemma dist_zero_six_distThreeEightVertexGraph :
    distThreeEightVertexGraph.dist 0 6 = 3 := by
  let p06 : distThreeEightVertexGraph.Walk 0 6 :=
    .cons (v := 4) (by decide) (.cons (v := 2) (by decide) (.cons (by decide) .nil))
  have hle : distThreeEightVertexGraph.dist 0 6 ≤ 3 := by
    simpa [p06] using SimpleGraph.dist_le p06
  have hge : 3 ≤ distThreeEightVertexGraph.dist 0 6 := by
    obtain ⟨p, hp⟩ := (connected_distThreeEightVertexGraph 0 6).exists_walk_length_eq_dist
    rw [← hp]
    cases p with
    | @cons _ x _ h0x p1 =>
      have hx : x = 4 := by clear p1 hp; revert x h0x; decide
      subst hx
      cases p1 with
      | @cons _ y _ h4y p2 =>
        cases p2 with
        | nil => exact False.elim ((by decide : ¬ distThreeEightVertexGraph.Adj 4 6) h4y)
        | @cons _ _ _ _ _ => simp
  omega

private lemma dist_three_six_distThreeEightVertexGraph :
    distThreeEightVertexGraph.dist 3 6 = 3 := by
  let p36 : distThreeEightVertexGraph.Walk 3 6 :=
    .cons (v := 5) (by decide) (.cons (v := 2) (by decide) (.cons (by decide) .nil))
  have hle : distThreeEightVertexGraph.dist 3 6 ≤ 3 := by
    simpa [p36] using SimpleGraph.dist_le p36
  have hge : 3 ≤ distThreeEightVertexGraph.dist 3 6 := by
    obtain ⟨p, hp⟩ := (connected_distThreeEightVertexGraph 3 6).exists_walk_length_eq_dist
    rw [← hp]
    cases p with
    | @cons _ x _ h3x p1 =>
      have hx : x = 5 := by clear p1 hp; revert x h3x; decide
      subst hx
      cases p1 with
      | @cons _ y _ h5y p2 =>
        cases p2 with
        | nil => exact False.elim ((by decide : ¬ distThreeEightVertexGraph.Adj 5 6) h5y)
        | @cons _ _ _ _ _ => simp
  omega

private lemma edges_walk_zero_six {p : distThreeEightVertexGraph.Walk 0 6}
    (hlen : p.length = 3) : s((0 : Fin 8), 4) ∈ p.edges ∧ s((2 : Fin 8), 6) ∈ p.edges := by
  cases p with
  | @cons _ x _ h0x p1 =>
    have hx : x = 4 := by clear p1 hlen; revert x h0x; decide
    subst hx
    cases p1 with
    | @cons _ y _ h4y p2 =>
      cases p2 with
      | nil => simp at hlen
      | @cons _ z _ hyz p3 =>
        cases p3 with
        | nil =>
          have hy : y = 2 := by
            clear h4y hlen
            revert y hyz
            decide
          subst hy
          simp [SimpleGraph.Walk.edges_cons]
        | cons _ _ => simp at hlen

private lemma edges_walk_three_six {p : distThreeEightVertexGraph.Walk 3 6}
    (hlen : p.length = 3) : s((2 : Fin 8), 6) ∈ p.edges ∧ s((3 : Fin 8), 5) ∈ p.edges := by
  cases p with
  | @cons _ x _ h3x p1 =>
    have hx : x = 5 := by clear p1 hlen; revert x h3x; decide
    subst hx
    cases p1 with
    | @cons _ y _ h5y p2 =>
      cases p2 with
      | nil => simp at hlen
      | @cons _ z _ hyz p3 =>
        cases p3 with
        | nil =>
          have hy : y = 2 := by
            clear h5y hlen
            revert y hyz
            decide
          subst hy
          simp [SimpleGraph.Walk.edges_cons]
        | cons _ _ => simp at hlen

/-- Existential counterexample: under **every** biconvex `S`-ordering of
`distThreeEightVertexGraph`, there exists a pair of vertices with no shortest `S`-path. -/
theorem thm_ShortestSPath_existential_counterexample
    (A B : Set (Fin 8)) [ordA : LinearOrder A] [ordB : LinearOrder B]
    (hS : distThreeEightVertexGraph.IsBiconvexSOrdering A B) :
    ¬ ∀ u v : Fin 8,
      ∃ p : distThreeEightVertexGraph.Walk u v,
        p.length = distThreeEightVertexGraph.dist u v ∧ p.IsSPath A B := by
  let A₀ : Set (Fin 8) := {0, 1, 2, 3}
  let B₀ : Set (Fin 8) := {4, 5, 6, 7}
  have memA₀ (x : Fin 8) : x ∈ A₀ ↔ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by simp [A₀]
  have memB₀ (x : Fin 8) : x ∈ B₀ ↔ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by simp [B₀]
  have hbip₀ : distThreeEightVertexGraph.IsBipartiteWith A₀ B₀ :=
    { disjoint := Set.disjoint_left.mpr fun x hxA hxB ↦ by
        rw [memA₀] at hxA; rw [memB₀] at hxB; revert x hxA hxB; decide
      mem_of_adj := fun u v hadj ↦ by
        simp only [memA₀, memB₀]; revert u v hadj; decide }
  have huniv₀ : A₀ ∪ B₀ = Set.univ := by
    ext x; simp only [Set.mem_union, memA₀, memB₀, Set.mem_univ, iff_true]; revert x; decide
  suffices hmain : ∀ (ordA : LinearOrder A₀) (ordB : LinearOrder B₀),
      @SimpleGraph.IsBiconvexSOrdering (Fin 8) distThreeEightVertexGraph A₀ B₀ ordA ordB →
      (∀ u v : Fin 8,
        ∃ p : distThreeEightVertexGraph.Walk u v,
          p.length = distThreeEightVertexGraph.dist u v ∧
          @SimpleGraph.Walk.IsSPath (Fin 8) distThreeEightVertexGraph
            A₀ B₀ ordA ordB u v p) →
      False by
    intro hall
    rcases connected_distThreeEightVertexGraph.isBipartiteWith_eq_or_eq_swap
        hS.isBipartiteWith hS.union_eq_univ hbip₀ huniv₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hmain ordA ordB hS hall
    · exact hmain ordB ordA hS.symm fun u v ↦
        let ⟨p, hlen, hs⟩ := hall u v
        ⟨p, hlen, hs.symm⟩
  intro ordA₀ ordB₀ hS₀ hall₀
  let a₀ : A₀ := ⟨0, by simp [A₀]⟩
  let a₂ : A₀ := ⟨2, by simp [A₀]⟩
  let a₃ : A₀ := ⟨3, by simp [A₀]⟩
  let b₄ : B₀ := ⟨4, by simp [B₀]⟩
  let b₅ : B₀ := ⟨5, by simp [B₀]⟩
  let b₆ : B₀ := ⟨6, by simp [B₀]⟩
  suffices hord : ∀ (ordA : LinearOrder A₀) (ordB : LinearOrder B₀),
      @SimpleGraph.IsBiconvexSOrdering (Fin 8) distThreeEightVertexGraph A₀ B₀ ordA ordB →
      (∀ u v : Fin 8,
        ∃ p : distThreeEightVertexGraph.Walk u v,
          p.length = distThreeEightVertexGraph.dist u v ∧
          @SimpleGraph.Walk.IsSPath (Fin 8) distThreeEightVertexGraph
            A₀ B₀ ordA ordB u v p) →
      @LT.lt A₀ ordA.toLT a₀ a₃ → False by
    rcases @lt_trichotomy A₀ ordA₀ a₀ a₃ with hlt | heq | hgt
    · exact hord ordA₀ ordB₀ hS₀ hall₀ hlt
    · exact absurd (congrArg Subtype.val heq) (by decide)
    · exact hord (SimpleGraph.dualLinearOrder A₀) (SimpleGraph.dualLinearOrder B₀) hS₀.dual
        (fun u v ↦ let ⟨p, hlen, hs⟩ := hall₀ u v; ⟨p, hlen, hs.dual⟩) hgt
  intro ordA ordB hS' hall' h03
  have ha02 : @LT.lt A₀ ordA.toLT a₀ a₂ := by
    rcases @lt_trichotomy A₀ ordA a₀ a₂ with hlt | heq | hgt
    · exact hlt
    · exact absurd (congrArg Subtype.val heq) (by decide)
    · have hadj : distThreeEightVertexGraph.Adj (0 : Fin 8) 5 :=
        @SimpleGraph.IsBiconvexOrdering.adj_of_lt_of_lt_left (Fin 8) distThreeEightVertexGraph
          A₀ B₀ ordA ordB hS'.isBiconvexOrdering a₂ a₀ a₃ 5 hgt h03 (by decide) (by decide)
      exact absurd hadj (by decide)
  have ha23 : @LT.lt A₀ ordA.toLT a₂ a₃ := by
    rcases @lt_trichotomy A₀ ordA a₂ a₃ with hlt | heq | hgt
    · exact hlt
    · exact absurd (congrArg Subtype.val heq) (by decide)
    · have hadj : distThreeEightVertexGraph.Adj (3 : Fin 8) 4 :=
        @SimpleGraph.IsBiconvexOrdering.adj_of_lt_of_lt_left (Fin 8) distThreeEightVertexGraph
          A₀ B₀ ordA ordB hS'.isBiconvexOrdering a₀ a₃ a₂ 4 h03 hgt (by decide) (by decide)
      exact absurd hadj (by decide)
  obtain ⟨p06, hlen06, hs06⟩ := hall' 0 6
  rw [dist_zero_six_distThreeEightVertexGraph] at hlen06
  obtain ⟨he04, he26⟩ := edges_walk_zero_six hlen06
  have hb46 : @LT.lt B₀ ordB.toLT b₄ b₆ := by
    rcases @lt_trichotomy B₀ ordB b₄ b₆ with hlt | heq | hgt
    · exact hlt
    · exact absurd (congrArg Subtype.val heq) (by decide)
    · exact False.elim (hs06 ha02 hgt ⟨he04, he26⟩)
  obtain ⟨p36, hlen36, hs36⟩ := hall' 3 6
  rw [dist_three_six_distThreeEightVertexGraph] at hlen36
  obtain ⟨he26', he35⟩ := edges_walk_three_six hlen36
  have hb65 : @LT.lt B₀ ordB.toLT b₆ b₅ := by
    rcases @lt_trichotomy B₀ ordB b₆ b₅ with hlt | heq | hgt
    · exact hlt
    · exact absurd (congrArg Subtype.val heq) (by decide)
    · exact False.elim (hs36 ha23 hgt ⟨he26', he35⟩)
  have hadj16 : distThreeEightVertexGraph.Adj (1 : Fin 8) 6 :=
    @SimpleGraph.IsBiconvexOrdering.adj_of_lt_of_lt_right (Fin 8) distThreeEightVertexGraph
      A₀ B₀ ordA ordB hS'.isBiconvexOrdering 1 b₄ b₆ b₅ hb46 hb65 (by decide) (by decide)
  exact absurd hadj16 (by decide)

/-- Sharp repair of the shortest `S`-path theorem: whenever `G` has a biconvex `S`-ordering
`(A, B)` and `G.dist u v ≠ 3`, reachable vertices `u` and `v` are joined by a shortest simple
path that is an `S`-path. -/
theorem thm_ShortestSPath_repair {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexSOrdering A B) {u v : V}
    (hr : G.Reachable u v) (hne : G.dist u v ≠ 3) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = G.dist u v ∧ p.IsSPath A B :=
  SimpleGraph.Walk.IsSPath.exists_shortest_path_isSPath_of_dist_ne_three hG hr hne

/-- Unconditional shortest `S`-path existence for two reachable vertices in the left part `A`. -/
theorem thm_ShortestSPath_same_part_left {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexSOrdering A B) {u v : V}
    (hr : G.Reachable u v) (hu : u ∈ A) (hv : v ∈ A) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = G.dist u v ∧ p.IsSPath A B :=
  SimpleGraph.Walk.IsSPath.exists_shortest_path_isSPath_of_mem_left hG hr hu hv

/-- Unconditional shortest `S`-path existence for two reachable vertices in the right part `B`. -/
theorem thm_ShortestSPath_same_part_right {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexSOrdering A B) {u v : V}
    (hr : G.Reachable u v) (hu : u ∈ B) (hv : v ∈ B) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = G.dist u v ∧ p.IsSPath A B :=
  SimpleGraph.Walk.IsSPath.exists_shortest_path_isSPath_of_mem_right hG hr hu hv

end ShortestSPath

/-! ### 4. AT-Free Spanning Caterpillars and Non-AT-Free Biconvex Witness -/

section ATFreeAndWitness

/-- Every finite connected AT-free graph contains a spanning caterpillar subgraph. -/
theorem thm_ATFree_exists_spanning_caterpillar {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hAT : PaperLib.SimpleGraph.IsATFree G) :
    ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar := by
  obtain ⟨_, _, p, hp, hdom, _⟩ := hAT.exists_dominating_isPath_length_le_diam hconn
  refine hp.exists_isSpanning_isCaterpillar fun x ↦ ?_
  by_cases hx : x ∈ p.support
  · exact .inl hx
  · obtain ⟨y, hy, hadj⟩ := (SimpleGraph.isDominatingSet_iff G _).mp hdom x hx
    exact .inr ⟨y, hy, hadj⟩

/-- A `7`-vertex connected biconvex bipartite graph on `{0, 1, 2}` and `{3, 4, 5, 6}` with edges
`{(0,3),(0,4),(0,5),(1,3),(1,4),(1,6),(2,3)}`, admitting the asteroidal triple `(2, 5, 6)`. -/
@[expose] def biconvexNonATFreeGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨ (v = 0 ∧ (u = 3 ∨ u = 4 ∨ u = 5)) ∨
    (u = 1 ∧ (v = 3 ∨ v = 4 ∨ v = 6)) ∨ (v = 1 ∧ (u = 3 ∨ u = 4 ∨ u = 6)) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Definitional unfolding of `biconvexNonATFreeGraph.Adj`. -/
lemma biconvexNonATFreeGraph_def (u v : Fin 7) :
    biconvexNonATFreeGraph.Adj u v =
      ((u = 0 ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨ (v = 0 ∧ (u = 3 ∨ u = 4 ∨ u = 5)) ∨
       (u = 1 ∧ (v = 3 ∨ v = 4 ∨ v = 6)) ∨ (v = 1 ∧ (u = 3 ∨ u = 4 ∨ u = 6)) ∨
       (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)) := rfl

/-- Adjacency characterization in `biconvexNonATFreeGraph`. -/
@[simp, grind =] lemma biconvexNonATFreeGraph_adj (u v : Fin 7) :
    biconvexNonATFreeGraph.Adj u v ↔
      (u = 0 ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨ (v = 0 ∧ (u = 3 ∨ u = 4 ∨ u = 5)) ∨
      (u = 1 ∧ (v = 3 ∨ v = 4 ∨ v = 6)) ∨ (v = 1 ∧ (u = 3 ∨ u = 4 ∨ u = 6)) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := Iff.rfl

/-- Adjacency in `biconvexNonATFreeGraph` is decidable. -/
instance instDecidableRelBiconvexNonATFreeGraphAdj :
    DecidableRel biconvexNonATFreeGraph.Adj := fun u v ↦
  inferInstanceAs <| Decidable
    ((u = 0 ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨ (v = 0 ∧ (u = 3 ∨ u = 4 ∨ u = 5)) ∨
     (u = 1 ∧ (v = 3 ∨ v = 4 ∨ v = 6)) ∨ (v = 1 ∧ (u = 3 ∨ u = 4 ∨ u = 6)) ∨
     (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))

/-- The graph `biconvexNonATFreeGraph` is connected. -/
theorem connected_biconvexNonATFreeGraph : biconvexNonATFreeGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have r : ∀ a b : Fin 7, biconvexNonATFreeGraph.Adj a b →
      biconvexNonATFreeGraph.Reachable a b := fun _ _ h ↦ h.reachable
  have h3 : ∀ w : Fin 7, biconvexNonATFreeGraph.Reachable 3 w
    | 0 => r 3 0 (by decide)
    | 1 => r 3 1 (by decide)
    | 2 => r 3 2 (by decide)
    | 3 => .refl 3
    | 4 => (r 3 0 (by decide)).trans (r 0 4 (by decide))
    | 5 => (r 3 0 (by decide)).trans (r 0 5 (by decide))
    | 6 => (r 3 1 (by decide)).trans (r 1 6 (by decide))
  exact (h3 u).symm.trans (h3 v)

private def biconvexNonATFreeRankB : Fin 7 → Fin 7
  | 5 => 0
  | 3 => 1
  | 4 => 2
  | 6 => 3
  | 0 => 4
  | 1 => 5
  | 2 => 6

private lemma biconvexNonATFreeRankB_inj : Function.Injective biconvexNonATFreeRankB := by
  decide

/-- The graph `biconvexNonATFreeGraph` admits a biconvex `S`-ordering with parts `A = {0, 1, 2}`
(`0 < 1 < 2`) and `B = {3, 4, 5, 6}` ordered `5 < 3 < 4 < 6`. -/
theorem isBiconvexSOrdering_biconvexNonATFreeGraph :
    ∃ ordB : LinearOrder ({3, 4, 5, 6} : Set (Fin 7)),
      @SimpleGraph.IsBiconvexSOrdering (Fin 7) biconvexNonATFreeGraph
        ({0, 1, 2} : Set (Fin 7)) ({3, 4, 5, 6} : Set (Fin 7)) inferInstance ordB := by
  let A : Set (Fin 7) := {0, 1, 2}
  let B : Set (Fin 7) := {3, 4, 5, 6}
  have memA (x : Fin 7) : x ∈ A ↔ x = 0 ∨ x = 1 ∨ x = 2 := by simp [A]
  have memB (x : Fin 7) : x ∈ B ↔ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by simp [B]
  let ordB : LinearOrder B :=
    LinearOrder.lift' (fun b : B ↦ biconvexNonATFreeRankB b.1) fun _ _ h ↦
      Subtype.ext (biconvexNonATFreeRankB_inj h)
  have hbip : biconvexNonATFreeGraph.IsBipartiteWith A B :=
    { disjoint := Set.disjoint_left.mpr fun x hxA hxB ↦ by
        rw [memA] at hxA; rw [memB] at hxB; revert x hxA hxB; decide
      mem_of_adj := fun u v hadj ↦ by
        simp only [memA, memB]; revert u v hadj; decide }
  have huniv : A ∪ B = Set.univ := by
    ext x; simp only [Set.mem_union, memA, memB, Set.mem_univ, iff_true]; revert x; decide
  refine ⟨ordB, ⟨hbip, huniv, ?_, ?_⟩, ?_⟩
  · intro b hb
    refine ⟨?_⟩
    rintro ⟨a₁, ha₁⟩ h1 ⟨a₃, ha₃⟩ h3 ⟨a₂, ha₂⟩ ⟨h12, h23⟩
    change biconvexNonATFreeGraph.Adj a₁ b at h1
    change biconvexNonATFreeGraph.Adj a₃ b at h3
    change a₁ ≤ a₂ at h12
    change a₂ ≤ a₃ at h23
    change biconvexNonATFreeGraph.Adj a₂ b
    have hb' : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := (memB b).mp hb
    have h1' : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 := (memA a₁).mp ha₁
    have h2' : a₂ = 0 ∨ a₂ = 1 ∨ a₂ = 2 := (memA a₂).mp ha₂
    have h3' : a₃ = 0 ∨ a₃ = 1 ∨ a₃ = 2 := (memA a₃).mp ha₃
    clear hb ha₁ ha₂ ha₃
    rcases hb' with rfl | rfl | rfl | rfl <;>
      (revert a₁ a₂ a₃ h1' h2' h3' h1 h3 h12 h23; decide)
  · intro a ha
    refine @Set.OrdConnected.mk B ordB.toPreorder _ ?_
    rintro ⟨b₁, hb₁⟩ h1 ⟨b₃, hb₃⟩ h3 ⟨b₂, hb₂⟩ ⟨h12, h23⟩
    change biconvexNonATFreeGraph.Adj a b₁ at h1
    change biconvexNonATFreeGraph.Adj a b₃ at h3
    change biconvexNonATFreeRankB b₁ ≤ biconvexNonATFreeRankB b₂ at h12
    change biconvexNonATFreeRankB b₂ ≤ biconvexNonATFreeRankB b₃ at h23
    change biconvexNonATFreeGraph.Adj a b₂
    have ha' : a = 0 ∨ a = 1 ∨ a = 2 := (memA a).mp ha
    have h1' : b₁ = 3 ∨ b₁ = 4 ∨ b₁ = 5 ∨ b₁ = 6 := (memB b₁).mp hb₁
    have h2' : b₂ = 3 ∨ b₂ = 4 ∨ b₂ = 5 ∨ b₂ = 6 := (memB b₂).mp hb₂
    have h3' : b₃ = 3 ∨ b₃ = 4 ∨ b₃ = 5 ∨ b₃ = 6 := (memB b₃).mp hb₃
    clear ha hb₁ hb₂ hb₃
    revert a b₁ b₂ b₃ ha' h1' h2' h3' h1 h3 h12 h23; decide
  · rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ ha hb h12 h21
    dsimp only
    have ha' : a₁ < a₂ := ha
    have hb' : biconvexNonATFreeRankB b₁ < biconvexNonATFreeRankB b₂ := hb
    change biconvexNonATFreeGraph.Adj a₁ b₂ at h12
    change biconvexNonATFreeGraph.Adj a₂ b₁ at h21
    have ha1 : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 := (memA a₁).mp ha₁
    have ha2 : a₂ = 0 ∨ a₂ = 1 ∨ a₂ = 2 := (memA a₂).mp ha₂
    have hb1 : b₁ = 3 ∨ b₁ = 4 ∨ b₁ = 5 ∨ b₁ = 6 := (memB b₁).mp hb₁
    have hb2 : b₂ = 3 ∨ b₂ = 4 ∨ b₂ = 5 ∨ b₂ = 6 := (memB b₂).mp hb₂
    clear ha hb ha₁ ha₂ hb₁ hb₂
    revert a₁ a₂ b₁ b₂ ha1 ha2 hb1 hb2 ha' hb' h12 h21; decide

/-- The graph `biconvexNonATFreeGraph` is biconvex bipartite. -/
theorem isBiconvexBipartite_biconvexNonATFreeGraph :
    biconvexNonATFreeGraph.IsBiconvexBipartite :=
  let ⟨_, hS⟩ := isBiconvexSOrdering_biconvexNonATFreeGraph
  hS.isBiconvexBipartite

/-- The triple `(2, 5, 6)` is an asteroidal triple in `biconvexNonATFreeGraph`. -/
theorem isAsteroidalTriple_biconvexNonATFreeGraph :
    PaperLib.Combinatorics.IntervalGraph.IsAsteroidalTriple biconvexNonATFreeGraph 2 5 6 := by
  rw [PaperLib.SimpleGraph.isAsteroidalTriple_iff_hasNeighborAvoidingWalk]
  let p25 : biconvexNonATFreeGraph.Walk 2 5 :=
    .cons (v := 3) (by decide) (.cons (v := 0) (by decide) (.cons (by decide) .nil))
  let p56 : biconvexNonATFreeGraph.Walk 5 6 :=
    .cons (v := 0) (by decide) (.cons (v := 4) (by decide)
      (.cons (v := 1) (by decide) (.cons (by decide) .nil)))
  let p62 : biconvexNonATFreeGraph.Walk 6 2 :=
    .cons (v := 1) (by decide) (.cons (v := 3) (by decide) (.cons (by decide) .nil))
  refine ⟨⟨p25, fun z hz ↦ ?_⟩, ⟨p56, fun z hz ↦ ?_⟩, ⟨p62, fun z hz ↦ ?_⟩⟩ <;>
    · rw [SimpleGraph.mem_closedNeighborSet]
      revert z hz
      decide

/-- The biconvex bipartite graph `biconvexNonATFreeGraph` is not AT-free. -/
theorem not_isATFree_biconvexNonATFreeGraph :
    ¬ PaperLib.SimpleGraph.IsATFree biconvexNonATFreeGraph :=
  fun h ↦ h 2 5 6 isAsteroidalTriple_biconvexNonATFreeGraph

end ATFreeAndWitness

/-! ### 5. Connected Convex Bipartite Graph Without a Spanning Caterpillar -/

section FigureOne

/-- The `7`-vertex connected convex bipartite graph on `{0, 1, 2, 3}` (representing `a₁..a₄`)
and `{4, 5, 6}` (representing `b₁..b₃`) with edges `(0,4), (0,5), (0,6), (1,4), (2,5), (3,6)`.
-/
@[expose] def figureOneGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ (v = 4 ∨ v = 5 ∨ v = 6)) ∨ (v = 0 ∧ (u = 4 ∨ u = 5 ∨ u = 6)) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
    (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
    (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 3)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Definitional unfolding of `figureOneGraph.Adj`. -/
lemma figureOneGraph_def (u v : Fin 7) :
    figureOneGraph.Adj u v =
      ((u = 0 ∧ (v = 4 ∨ v = 5 ∨ v = 6)) ∨ (v = 0 ∧ (u = 4 ∨ u = 5 ∨ u = 6)) ∨
       (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
       (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
       (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 3)) := rfl

/-- Adjacency characterization in `figureOneGraph`. -/
@[simp, grind =] lemma figureOneGraph_adj (u v : Fin 7) :
    figureOneGraph.Adj u v ↔
      (u = 0 ∧ (v = 4 ∨ v = 5 ∨ v = 6)) ∨ (v = 0 ∧ (u = 4 ∨ u = 5 ∨ u = 6)) ∨
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
      (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
      (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 3) := Iff.rfl

/-- Adjacency in `figureOneGraph` is decidable. -/
instance instDecidableRelFigureOneGraphAdj : DecidableRel figureOneGraph.Adj :=
  fun u v ↦ inferInstanceAs <| Decidable
    ((u = 0 ∧ (v = 4 ∨ v = 5 ∨ v = 6)) ∨ (v = 0 ∧ (u = 4 ∨ u = 5 ∨ u = 6)) ∨
     (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
     (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
     (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 3))

/-- Graph isomorphism between `figureOneGraph` and `SimpleGraph.subdividedClaw`. -/
def figureOneGraphIsoSubdividedClaw : figureOneGraph ≃g SimpleGraph.subdividedClaw :=
  let swap : Fin 7 → Fin 7
    | 0 => 0
    | 1 => 4
    | 2 => 5
    | 3 => 6
    | 4 => 1
    | 5 => 2
    | 6 => 3
  { toEquiv :=
      { toFun := swap
        invFun := swap
        left_inv := by decide
        right_inv := by decide }
    map_rel_iff' := by
      intro u v
      change SimpleGraph.subdividedClaw.Adj (swap u) (swap v) ↔ figureOneGraph.Adj u v
      revert u v
      decide }

/-- The graph `figureOneGraph` is connected. -/
theorem connected_figureOneGraph : figureOneGraph.Connected :=
  (figureOneGraphIsoSubdividedClaw.isTree_iff.mpr SimpleGraph.isTree_subdividedClaw).connected

/-- The graph `figureOneGraph` is convex bipartite. -/
theorem isConvexBipartite_figureOneGraph : figureOneGraph.IsConvexBipartite :=
  figureOneGraphIsoSubdividedClaw.isConvexBipartite_iff.mpr
    SimpleGraph.isConvexBipartite_subdividedClaw

/-- The graph `figureOneGraph` is not biconvex bipartite. -/
theorem not_isBiconvexBipartite_figureOneGraph : ¬ figureOneGraph.IsBiconvexBipartite :=
  fun h ↦ SimpleGraph.not_isBiconvexBipartite_subdividedClaw
    (figureOneGraphIsoSubdividedClaw.isBiconvexBipartite_iff.mp h)

/-- The connected convex bipartite graph `figureOneGraph` admits no spanning caterpillar
subgraph. -/
theorem not_exists_spanning_caterpillar_figureOneGraph :
    ¬ ∃ H : figureOneGraph.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar := by
  rintro ⟨H, hspan, hcat⟩
  let e := figureOneGraphIsoSubdividedClaw
  let H' : SimpleGraph.subdividedClaw.Subgraph :=
    { verts := Set.univ
      Adj := fun x y ↦ H.Adj (e.symm x) (e.symm y)
      adj_sub := fun hadj ↦ e.symm.map_adj_iff.mp hadj.adj_sub
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun _ _ hadj ↦ hadj.symm⟩ }
  let eH : H.coe ≃g H'.coe :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨e x.1, Set.mem_univ _⟩
          invFun := fun y ↦ ⟨e.symm y.1, hspan.verts_eq_univ ▸ Set.mem_univ _⟩
          left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
      map_rel_iff' := fun {x y} ↦ by
        change H.Adj (e.symm (e x.1)) (e.symm (e y.1)) ↔ H.Adj x.1 y.1
        simp only [e.symm_apply_apply] }
  exact not_exists_spanning_caterpillar_subdividedClaw
    ⟨H', SimpleGraph.Subgraph.isSpanning_iff.mpr rfl, eH.isCaterpillar_iff.mp hcat⟩

end FigureOne

end Papers.arxiv_2312_10956

end
