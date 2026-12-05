module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandi Klavžar and Eva Zmazek,
   "Strong Edge Geodetic Problem on Complete Multipartite Graphs and some Extremal Graphs for the
   Problem", arXiv:2312.11199 (v1), https://arxiv.org/abs/2312.11199v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.GeodeticCover
public import PaperLib.Combinatorics.SpectralGraph.ConvexLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal

/-!
# Graphs with Large Strong Edge Geodetic Numbers

Formalization under standard Lean axioms of the first part of Section 3 (`\label{sec:largest}`,
lines 365–417) of Sandi Klavžar and Eva Zmazek, *Strong Edge Geodetic Problem on Complete
Multipartite Graphs and some Extremal Graphs for the Problem* (`arXiv:2312.11199v1`): dominant
neighbors, the closed-neighborhood characterization of canonical true twins
(`SimpleGraph.AreTrueTwins`), the geodesic endpoint obstruction and forced membership lemma, the
characterization $\mathrm{sg_e}(G) = |V(G)|$ in terms of dominant
neighbors, simplicial-vertex lower bounds together with isolated-vertex
boundary counterexamples, exact evaluations for complete graphs and
graphs with universal vertices, and concrete intended-domain witnesses.

## Main declarations (all in `namespace Papers.arxiv_2312_11199`)

* **Dominant neighbors, true twins, and Lemma 3.1**:
  `IsDominantNeighbor`, `isDominantNeighbor_def`, `isDominantNeighbor_iff`,
  `IsDominantNeighbor.adj`, `IsDominantNeighbor.closedNeighborSet_subset`,
  `IsDominantNeighbor.ne`, `isDominantNeighbor_of_isSimplicial`,
  `isDominantNeighbor_of_isUniversal`, `isDominantNeighbor_iff_of_iso`,
  `areTrueTwins_iff_closedNeighborSet_eq`, `isDominantNeighbor_left_of_areTrueTwins`,
  `isDominantNeighbor_right_of_areTrueTwins`, `areTrueTwins_iff_isDominantNeighbor_and`,
  `areTrueTwins_iff_of_iso`, `eq_endpoints_of_isDominantNeighbor_of_isGeodesic_of_mem_edges`,
  `mem_of_isDominantNeighbor_of_isStrongEdgeGeodeticSet`,
  `mem_and_mem_of_areTrueTwins_of_isStrongEdgeGeodeticSet`,
  `mem_of_isSimplicial_of_adj_of_isStrongEdgeGeodeticSet`.
* **Characterization of $\mathrm{sg_e}(G) = |V(G)|$**:
  `isStrongEdgeGeodeticSet_compl_singleton_of_forall_not_isDominantNeighbor`,
  `isStrongEdgeGeodeticSet_compl_singleton_iff`,
  `strongEdgeGeodeticNum_eq_card_iff_forall_exists_isDominantNeighbor`,
  `strongEdgeGeodeticNum_eq_card_of_two_isUniversal`.
* **Simplicial-vertex lower bounds and complete graphs**:
  `simplicialCount`, `simplicialCount_def`, `simplicialCount_eq_card_filter`,
  `simplicialCount_eq_of_iso`, `simplicialCount_top`, `simplicialCount_bot`,
  `ncard_isSimplicial_and_exists_adj_le_strongEdgeGeodeticNum`,
  `simplicialCount_le_strongEdgeGeodeticNum`,
  `simplicialCount_le_strongEdgeGeodeticNum_of_connected`,
  `strongEdgeGeodeticNum_completeGraph`.
* **Isolated-vertex boundary witnesses**:
  `isolatedEdgeGraph`, `isolatedEdgeGraph_def`, `isolatedEdgeGraph_adj`,
  `isolatedEdgeGraph_ne_bot`, `simplicialCount_isolatedEdgeGraph`,
  `strongEdgeGeodeticNum_isolatedEdgeGraph`,
  `not_simplicialCount_le_strongEdgeGeodeticNum_isolatedEdgeGraph`,
  `connected_completeGraph_fin_one`, `simplicialCount_completeGraph_fin_one`,
  `strongEdgeGeodeticNum_completeGraph_fin_one`,
  `not_simplicialCount_le_strongEdgeGeodeticNum_completeGraph_fin_one`.
* **Universal-vertex bounds ($\mathrm{sg_e}(G) \ge |V(G)| - 1$ and
  $\mathrm{sg_e}(G) = |V(G)| - 1$)**:
  `card_sub_one_le_strongEdgeGeodeticNum_of_exists_isUniversal`,
  `strongEdgeGeodeticNum_eq_card_sub_one_of_existsUnique_isUniversal`.
* **Concrete intended-domain witnesses**:
  `isDominantNeighbor_pathGraph_three_zero_one`,
  `not_isDominantNeighbor_pathGraph_three_one_zero`, `areTrueTwins_cycleGraph_three_zero_one`,
  `not_areTrueTwins_cycleGraph_four`, `isUniversal_starGraph_fin_four_iff`,
  `existsUnique_isUniversal_starGraph_fin_four`, `forall_exists_adj_starGraph_fin_four`,
  `strongEdgeGeodeticNum_starGraph_fin_four`, `simplicialCount_starGraph_fin_four`,
  `isUniversal_diamondGraph_one`, `isUniversal_diamondGraph_two`,
  `strongEdgeGeodeticNum_diamondGraph`, `simplicialCount_diamondGraph`.

## Source correspondence

`main.tex`, Section 3 first part (`\label{sec:largest}`,
lines 365–417):
* Dominant neighbors, true twins (`SimpleGraph.AreTrueTwins` in
  `PaperLib.Combinatorics.SpectralGraph.ConvexLaplacian`), and `\label{lem:useful}`
  (lines 371–382): `IsDominantNeighbor`, `areTrueTwins_iff_closedNeighborSet_eq`,
  `areTrueTwins_iff_isDominantNeighbor_and`,
  `eq_endpoints_of_isDominantNeighbor_of_isGeodesic_of_mem_edges`,
  `mem_of_isDominantNeighbor_of_isStrongEdgeGeodeticSet`,
  `mem_and_mem_of_areTrueTwins_of_isStrongEdgeGeodeticSet`, and
  `mem_of_isSimplicial_of_adj_of_isStrongEdgeGeodeticSet` (with `SimpleGraph.IsSimplicial` in
  `PaperLib.Combinatorics.SimpleGraph.Chordal.Defs` and `SimpleGraph.IsUniversal` in
  `Mathlib.Combinatorics.SimpleGraph.Basic` / `Mathlib.Combinatorics.SimpleGraph.UniversalVerts`).
* `\label{prop:sge=n}` (lines 384–395):
  `isStrongEdgeGeodeticSet_compl_singleton_of_forall_not_isDominantNeighbor`,
  `isStrongEdgeGeodeticSet_compl_singleton_iff`,
  `strongEdgeGeodeticNum_eq_card_iff_forall_exists_isDominantNeighbor`, and the two-universal-vertex
  consequence `strongEdgeGeodeticNum_eq_card_of_two_isUniversal` (line 395).
* `\label{cor:simplicial}` (lines 397–405): `simplicialCount`, `simplicialCount_def`,
  `simplicialCount_eq_card_filter`, `simplicialCount_eq_of_iso`, `simplicialCount_top`,
  `simplicialCount_bot`, `ncard_isSimplicial_and_exists_adj_le_strongEdgeGeodeticNum`,
  `simplicialCount_le_strongEdgeGeodeticNum`,
  `simplicialCount_le_strongEdgeGeodeticNum_of_connected`,
  `strongEdgeGeodeticNum_completeGraph` (line 404), and the isolated-vertex boundary counterexamples
  `isolatedEdgeGraph` ($K_2 \sqcup K_1$ on `Fin 3`) and `completeGraph (Fin 1)` ($K_1$).
* `\label{cor:n-1}` (lines 408–416):
  `card_sub_one_le_strongEdgeGeodeticNum_of_exists_isUniversal`,
  `strongEdgeGeodeticNum_eq_card_sub_one_of_existsUnique_isUniversal`, together with intended-domain
  evaluations on `pathGraph 3`, `cycleGraph 3`, `cycleGraph 4`, `starGraph (0 : Fin 4)`, and
  `diamondGraph`.

## Formalization Notes

* **Statement discrepancy in `\label{cor:simplicial}` (missing isolation-free hypothesis,
  lines 397–402)**: The text defines a vertex $u$ to be simplicial when its open neighborhood $N(u)$
  induces a clique and states $\mathrm{sg_e}(G) \ge s(G)$ for every graph $G$, deducing membership
  of each simplicial vertex $u$ in every strong edge geodetic set by applying `\label{lem:useful}`
  to an arbitrary neighbor $v$ of $u$. When $u$ is isolated, $N(u) = \emptyset$ vacuously induces a
  clique, so $u$ is counted in $s(G)$, yet $u$ has no neighbor to force its inclusion in a strong
  edge geodetic set. Consequently, $\mathrm{sg_e}(G) \ge s(G)$ fails both on $K_2 \sqcup K_1$
  (`isolatedEdgeGraph`, a $3$-vertex graph with nonempty edge set satisfying $s(G) = 3 > 2 =
  \mathrm{sg_e}(G)$; see `not_simplicialCount_le_strongEdgeGeodeticNum_isolatedEdgeGraph`) and on
  the connected $1$-vertex graph $K_1$ (`completeGraph (Fin 1)`, satisfying $s(K_1) = 1 > 0 =
  \mathrm{sg_e}(K_1)$; see `not_simplicialCount_le_strongEdgeGeodeticNum_completeGraph_fin_one`).
  Restricting the count to non-isolated simplicial vertices yields the unconditional lower bound
  `ncard_isSimplicial_and_exists_adj_le_strongEdgeGeodeticNum`, while adding the missing
  isolation-free hypothesis (`∀ u, ∃ v, G.Adj u v`, or `[Nontrivial V]` with `G.Connected`) yields
  `simplicialCount_le_strongEdgeGeodeticNum` and
  `simplicialCount_le_strongEdgeGeodeticNum_of_connected`.
-/

public section

namespace Papers.arxiv_2312_11199

open SimpleGraph

/-! ### 1. Dominant Neighbors, True Twins, and Lemma 3.1 -/

section DominantNeighborsAndLemmaUseful

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Vertex `v` is a **dominant neighbor** of `u` in `G` if `G.Adj u v` and
`G.closedNeighborSet u ⊆ G.closedNeighborSet v`. -/
def IsDominantNeighbor (G : SimpleGraph V) (u v : V) : Prop :=
  G.Adj u v ∧ G.closedNeighborSet u ⊆ G.closedNeighborSet v

/-- Definitional expansion of `Papers.arxiv_2312_11199.IsDominantNeighbor`. -/
theorem isDominantNeighbor_def (G : SimpleGraph V) (u v : V) :
    IsDominantNeighbor G u v =
      (G.Adj u v ∧ G.closedNeighborSet u ⊆ G.closedNeighborSet v) := by rfl

/-- Logical characterization of `Papers.arxiv_2312_11199.IsDominantNeighbor`. -/
@[simp, grind =] theorem isDominantNeighbor_iff {u v : V} :
    IsDominantNeighbor G u v ↔
      G.Adj u v ∧ G.closedNeighborSet u ⊆ G.closedNeighborSet v := by rfl

/-- If `v` is a dominant neighbor of `u` in `G`, then `u` and `v` are adjacent. -/
theorem IsDominantNeighbor.adj {u v : V} (h : IsDominantNeighbor G u v) : G.Adj u v := h.1

/-- If `v` is a dominant neighbor of `u` in `G`, then `N[u] ⊆ N[v]`. -/
theorem IsDominantNeighbor.closedNeighborSet_subset {u v : V} (h : IsDominantNeighbor G u v) :
    G.closedNeighborSet u ⊆ G.closedNeighborSet v := h.2

/-- Dominant neighbors are distinct (`u ≠ v`). -/
theorem IsDominantNeighbor.ne {u v : V} (h : IsDominantNeighbor G u v) : u ≠ v := h.adj.ne

/-- Every neighbor `v` of a simplicial vertex `u` is a dominant neighbor of `u`. -/
theorem isDominantNeighbor_of_isSimplicial {u v : V} (hu : G.IsSimplicial u)
    (huv : G.Adj u v) : IsDominantNeighbor G u v := by
  refine ⟨huv, fun w hw ↦ ?_⟩
  rw [mem_closedNeighborSet] at hw ⊢
  rcases hw with rfl | huw
  · exact Or.inr huv.symm
  · by_cases hwv : w = v
    · exact Or.inl hwv
    · exact Or.inr (isSimplicial_iff.mp hu huv huw (Ne.symm hwv))

/-- Every universal vertex `v` is a dominant neighbor of every vertex `u ≠ v`. -/
theorem isDominantNeighbor_of_isUniversal {u v : V} (hv : G.IsUniversal v) (hne : u ≠ v) :
    IsDominantNeighbor G u v := by
  refine ⟨(hv hne.symm).symm, fun w _ ↦ ?_⟩
  rw [mem_closedNeighborSet]
  by_cases hwv : w = v
  · exact Or.inl hwv
  · exact Or.inr (hv (Ne.symm hwv))

/-- Graph isomorphism invariance of `Papers.arxiv_2312_11199.IsDominantNeighbor`. -/
theorem isDominantNeighbor_iff_of_iso (e : G ≃g H) {u v : V} :
    IsDominantNeighbor H (e u) (e v) ↔ IsDominantNeighbor G u v := by
  rw [isDominantNeighbor_iff, isDominantNeighbor_iff, e.map_adj_iff,
    ← e.image_closedNeighborSet u, ← e.image_closedNeighborSet v,
    Set.image_subset_image_iff e.injective]

/-- Closed-neighborhood characterization of canonical `SimpleGraph.AreTrueTwins`: `u` and `v` are
true twins in `G` if and only if `u ≠ v` and `G.closedNeighborSet u = G.closedNeighborSet v`. -/
theorem areTrueTwins_iff_closedNeighborSet_eq {u v : V} :
    G.AreTrueTwins u v ↔ u ≠ v ∧ G.closedNeighborSet u = G.closedNeighborSet v := by
  constructor
  · intro h
    refine ⟨h.ne, Set.ext fun w ↦ ?_⟩
    rw [mem_closedNeighborSet, mem_closedNeighborSet]
    by_cases hwu : w = u
    · subst hwu; simp [h.adj.symm]
    · by_cases hwv : w = v
      · subst hwv; simp [h.adj]
      · simp [hwu, hwv, h.adj_iff hwu hwv]
  · rintro ⟨hne, heq⟩
    have hadj : G.Adj u v := by
      have hu : u ∈ G.closedNeighborSet v := heq ▸ G.self_mem_closedNeighborSet u
      rcases (G.mem_closedNeighborSet v u).mp hu with rfl | hvu
      · exact (hne rfl).elim
      · exact hvu.symm
    refine ⟨hadj, fun w hwu hwv ↦ ?_⟩
    have hw := Set.ext_iff.mp heq w
    rw [mem_closedNeighborSet, mem_closedNeighborSet] at hw
    simpa [hwu, hwv] using hw

/-- If `u` and `v` are true twins in `G`, then `v` is a dominant neighbor of `u`. -/
theorem isDominantNeighbor_left_of_areTrueTwins {u v : V} (h : G.AreTrueTwins u v) :
    IsDominantNeighbor G u v :=
  ⟨h.adj, (areTrueTwins_iff_closedNeighborSet_eq.mp h).2.subset⟩

/-- If `u` and `v` are true twins in `G`, then `u` is a dominant neighbor of `v`. -/
theorem isDominantNeighbor_right_of_areTrueTwins {u v : V} (h : G.AreTrueTwins u v) :
    IsDominantNeighbor G v u :=
  isDominantNeighbor_left_of_areTrueTwins h.symm

/-- Vertices `u` and `v` are true twins (`G.AreTrueTwins u v`) if and only if each is a dominant
neighbor of the other. -/
theorem areTrueTwins_iff_isDominantNeighbor_and {u v : V} :
    G.AreTrueTwins u v ↔ IsDominantNeighbor G u v ∧ IsDominantNeighbor G v u := by
  rw [areTrueTwins_iff_closedNeighborSet_eq]
  exact ⟨fun ⟨hne, heq⟩ ↦
      ⟨⟨(areTrueTwins_iff_closedNeighborSet_eq.mpr ⟨hne, heq⟩).adj, heq.subset⟩,
        ⟨(areTrueTwins_iff_closedNeighborSet_eq.mpr ⟨hne, heq⟩).adj.symm, heq.symm.subset⟩⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁.ne, Set.Subset.antisymm h₁.2 h₂.2⟩⟩

/-- Graph isomorphism invariance of `SimpleGraph.AreTrueTwins`. -/
theorem areTrueTwins_iff_of_iso (e : G ≃g H) {u v : V} :
    H.AreTrueTwins (e u) (e v) ↔ G.AreTrueTwins u v := by
  rw [areTrueTwins_iff_isDominantNeighbor_and, areTrueTwins_iff_isDominantNeighbor_and,
    isDominantNeighbor_iff_of_iso e, isDominantNeighbor_iff_of_iso e]

private lemma dist_le_one_of_mem_closedNeighborSet {x y : V} (h : y ∈ G.closedNeighborSet x) :
    G.dist x y ≤ 1 := by
  rcases (G.mem_closedNeighborSet x y).mp h with rfl | hadj
  · simp
  · exact Nat.le_of_eq (dist_eq_one_iff_adj.mpr hadj)

/-- **Geodesic endpoint obstruction (Lemma 3.1)**: if `v` is a dominant
neighbor of `u` in `G` and `p` is a geodesic `a`–`b` walk traversing `s(u, v)`, then `u = a` or
`u = b`. -/
theorem eq_endpoints_of_isDominantNeighbor_of_isGeodesic_of_mem_edges {u v a b : V}
    (hdom : IsDominantNeighbor G u v) {p : G.Walk a b} (hp : p.IsGeodesic)
    (he : s(u, v) ∈ p.edges) : u = a ∨ u = b := by
  obtain ⟨i, hi, hstep⟩ := (p.mk_mem_edges_iff_exists (u' := u) (v' := v)).mp he
  rcases Sym2.eq_iff.mp hstep with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · refine Or.inl ?_
    by_cases hi0 : i = 0
    · simpa [hi0] using hu.symm
    · exfalso
      have hadj_prev : G.Adj (p.getVert (i - 1)) u := by
        have hstep_prev := p.adj_getVert_succ (i := i - 1) (by omega)
        rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0), hu] at hstep_prev
      have hmem_v : p.getVert (i - 1) ∈ G.closedNeighborSet v :=
        hdom.closedNeighborSet_subset (G.neighborSet_subset_closedNeighborSet u hadj_prev.symm)
      have hdist_le : G.dist (p.getVert (i - 1)) (p.getVert (i + 1)) ≤ 1 := by
        rw [hv, dist_comm]; exact dist_le_one_of_mem_closedNeighborSet hmem_v
      have hdist_eq := hp.dist_getVert (i := i - 1) (j := i + 1) (by omega) (by omega)
      omega
  · refine Or.inr ?_
    by_cases hil : i + 1 = p.length
    · have hget : p.getVert p.length = b := p.getVert_length
      rwa [← hil, hu] at hget
    · exfalso
      have hadj_next : G.Adj u (p.getVert (i + 2)) := by
        have hstep_next := p.adj_getVert_succ (i := i + 1) (by omega)
        rwa [hu] at hstep_next
      have hmem_v : p.getVert (i + 2) ∈ G.closedNeighborSet v :=
        hdom.closedNeighborSet_subset (G.neighborSet_subset_closedNeighborSet u hadj_next)
      have hdist_le : G.dist (p.getVert i) (p.getVert (i + 2)) ≤ 1 := by
        rw [hv]; exact dist_le_one_of_mem_closedNeighborSet hmem_v
      have hdist_eq := hp.dist_getVert (i := i) (j := i + 2) (by omega) (by omega)
      omega

/-- **Lemma 3.1**: every vertex `u` admitting a dominant neighbor `v` in `G`
belongs to every strong edge geodetic set of `G`. -/
theorem mem_of_isDominantNeighbor_of_isStrongEdgeGeodeticSet {u v : V} {X : Set V}
    (hdom : IsDominantNeighbor G u v) (hX : G.IsStrongEdgeGeodeticSet X) : u ∈ X := by
  obtain ⟨P, hP⟩ := isStrongEdgeGeodeticSet_iff.mp hX
  obtain ⟨a, b, p, hp, he⟩ := hP.exists_mem_edges (G.mem_edgeSet.mpr hdom.adj)
  rcases eq_endpoints_of_isDominantNeighbor_of_isGeodesic_of_mem_edges
      hdom (hP.isGeodesic hp) he with rfl | rfl
  · exact hP.mem_left hp
  · exact hP.mem_right hp

/-- **Lemma 3.1 (`\label{lem:useful}`, true-twin consequence)**: both vertices of any true-twin pair
(`G.AreTrueTwins u v`) belong to every strong edge geodetic set of `G`. -/
theorem mem_and_mem_of_areTrueTwins_of_isStrongEdgeGeodeticSet {u v : V} {X : Set V}
    (htwin : G.AreTrueTwins u v) (hX : G.IsStrongEdgeGeodeticSet X) : u ∈ X ∧ v ∈ X :=
  ⟨mem_of_isDominantNeighbor_of_isStrongEdgeGeodeticSet
      (isDominantNeighbor_left_of_areTrueTwins htwin) hX,
    mem_of_isDominantNeighbor_of_isStrongEdgeGeodeticSet
      (isDominantNeighbor_right_of_areTrueTwins htwin) hX⟩

/-- Every simplicial vertex having at least one neighbor belongs to every strong edge geodetic set
of `G`. -/
theorem mem_of_isSimplicial_of_adj_of_isStrongEdgeGeodeticSet {u v : V} {X : Set V}
    (hu : G.IsSimplicial u) (huv : G.Adj u v) (hX : G.IsStrongEdgeGeodeticSet X) : u ∈ X :=
  mem_of_isDominantNeighbor_of_isStrongEdgeGeodeticSet
    (isDominantNeighbor_of_isSimplicial hu huv) hX

end DominantNeighborsAndLemmaUseful

/-! ### 2. Characterization of Graphs with $\mathrm{sg_e}(G) = |V(G)|$ -/

section MaxStrongEdgeGeodeticNum

private def sym2PairOrient {V : Type*} (x y : V) : Prop :=
  x ≠ y ∧ Quot.out s(x, y) = (x, y)

private lemma sym2PairOrient_asymm {V : Type*} {x y : V} (h : sym2PairOrient x y) :
    ¬ sym2PairOrient y x := by
  rintro ⟨_, hyx⟩
  have heq : (x, y) = (y, x) := by rw [← h.2, Sym2.eq_swap, hyx]
  exact h.1 (Prod.mk.inj heq).1

private lemma sym2PairOrient_or_swap {V : Type*} {x y : V} (hne : x ≠ y) :
    sym2PairOrient x y ∨ sym2PairOrient y x := by
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(x, y)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hne, Prod.ext h1 h2⟩
  · exact Or.inr ⟨hne.symm, Sym2.eq_swap (a := y) (b := x) ▸ Prod.ext h1 h2⟩

private lemma isGeodesic_two_step_of_not_adj {V : Type*} {G : SimpleGraph V} {x u y : V}
    (hne : x ≠ y) (hnadj : ¬ G.Adj x y) (hux : G.Adj u x) (huy : G.Adj u y) :
    (Walk.cons hux.symm (Walk.cons huy Walk.nil)).IsGeodesic := by
  let p : G.Walk x y := Walk.cons hux.symm (Walk.cons huy Walk.nil)
  have hreach : G.Reachable x y := ⟨p⟩
  have hle : G.dist x y ≤ 2 := G.dist_le p
  have hne0 : G.dist x y ≠ 0 := by rwa [ne_eq, hreach.dist_eq_zero_iff]
  have hne1 : G.dist x y ≠ 1 := fun h1 ↦ hnadj (dist_eq_one_iff_adj.mp h1)
  rw [Walk.isGeodesic_iff]
  change 2 = G.dist x y
  omega

/-- If vertex `u` has no dominant neighbor in `G`, then its complement `{u}ᶜ` is a strong edge
geodetic set of `G`: edges disjoint from `u` are covered by single-edge geodesics, and each edge
`s(u, v)` is covered by a two-step geodesic `w — u — v` for any `w ∈ N[u] \ N[v]`. -/
theorem isStrongEdgeGeodeticSet_compl_singleton_of_forall_not_isDominantNeighbor {V : Type*}
    (G : SimpleGraph V) {u : V} (hu : ∀ v : V, ¬ IsDominantNeighbor G u v) :
    G.IsStrongEdgeGeodeticSet ({u}ᶜ : Set V) := by
  classical
  let F : ∀ x y : V, sym2PairOrient x y → Option (G.Walk x y) := fun x y _ ↦
    if hx : x ≠ u ∧ y ≠ u then
      if hadj : G.Adj x y then some (Walk.cons hadj Walk.nil)
      else if hu_adj : G.Adj u x ∧ G.Adj u y then
        some (Walk.cons hu_adj.1.symm (Walk.cons hu_adj.2 Walk.nil))
      else none
    else none
  refine isStrongEdgeGeodeticSet_iff.mpr
    ⟨asymmWalkAssign sym2PairOrient (fun _ _ ↦ sym2PairOrient_asymm) F, ?_⟩
  rw [isStrongEdgeGeodeticAssign_asymmWalkAssign]
  refine ⟨fun x y hrel p hp ↦ ?_, fun e he ↦ ?_⟩
  · dsimp only [F] at hp
    split_ifs at hp with hx hadj hu_adj
    · cases Option.some.inj hp
      exact ⟨hx.1, hx.2, Walk.isGeodesic_iff.mpr (dist_eq_one_iff_adj.mpr hadj).symm⟩
    · cases Option.some.inj hp
      exact ⟨hx.1, hx.2, isGeodesic_two_step_of_not_adj hrel.1 hadj hu_adj.1 hu_adj.2⟩
  · have coverInc : ∀ v : V, G.Adj u v →
        ∃ (x y : V) (h : sym2PairOrient x y) (p : G.Walk x y),
          F x y h = some p ∧ s(u, v) ∈ p.edges := fun v huv ↦ by
      have hnsub : ¬ G.closedNeighborSet u ⊆ G.closedNeighborSet v := fun hsub ↦
        hu v (isDominantNeighbor_iff.mpr ⟨huv, hsub⟩)
      obtain ⟨w, hw_u, hw_v⟩ := Set.not_subset.mp hnsub
      rw [mem_closedNeighborSet] at hw_u hw_v
      push Not at hw_v
      have hwu : w ≠ u := fun h ↦ hw_v.2 (h ▸ huv.symm)
      have huw : G.Adj u w := hw_u.resolve_left hwu
      have hvu : v ≠ u := huv.ne.symm
      have hwv_nadj : ¬ G.Adj w v := fun hadj ↦ hw_v.2 hadj.symm
      rcases sym2PairOrient_or_swap hw_v.1 with hrel | hrel
      · refine ⟨w, v, hrel, Walk.cons huw.symm (Walk.cons huv Walk.nil), ?_, by simp⟩
        simp [F, hwu, hvu, hwv_nadj, huw, huv]
      · refine ⟨v, w, hrel, Walk.cons huv.symm (Walk.cons huw Walk.nil), ?_,
          by simp [Sym2.eq_swap]⟩
        simp [F, hvu, hwu, hw_v.2, huv, huw]
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := G.mem_edgeSet.mp he
      by_cases hau : a = u
      · subst hau; exact coverInc b hadj
      · by_cases hbu : b = u
        · subst hbu; rw [Sym2.eq_swap]; exact coverInc a hadj.symm
        · rcases sym2PairOrient_or_swap hadj.ne with hrel | hrel
          · exact ⟨a, b, hrel, Walk.cons hadj Walk.nil, by simp [F, hau, hbu, hadj], by simp⟩
          · exact ⟨b, a, hrel, Walk.cons hadj.symm Walk.nil,
              by simp [F, hbu, hau, hadj.symm], by simp [Sym2.eq_swap]⟩

/-- The complement `{u}ᶜ` of a single vertex `u` is a strong edge geodetic set of `G` if and only if
`u` admits no dominant neighbor in `G`. -/
theorem isStrongEdgeGeodeticSet_compl_singleton_iff {V : Type*} (G : SimpleGraph V) (u : V) :
    G.IsStrongEdgeGeodeticSet ({u}ᶜ : Set V) ↔ ∀ v : V, ¬ IsDominantNeighbor G u v :=
  ⟨fun hX _ hdom ↦ mem_of_isDominantNeighbor_of_isStrongEdgeGeodeticSet hdom hX rfl,
    isStrongEdgeGeodeticSet_compl_singleton_of_forall_not_isDominantNeighbor G⟩

/-- A finite simple graph `G` has strong edge geodetic number equal to `Fintype.card V` if and only
if every vertex of `G` admits a dominant neighbor. -/
theorem strongEdgeGeodeticNum_eq_card_iff_forall_exists_isDominantNeighbor {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.strongEdgeGeodeticNum = Fintype.card V ↔ ∀ u : V, ∃ v : V, IsDominantNeighbor G u v := by
  classical
  refine ⟨fun heq u ↦ ?_, fun hall ↦ ?_⟩
  · by_contra! hno
    have hset : G.IsStrongEdgeGeodeticSet ((Finset.univ.erase u : Finset V) : Set V) := by
      have hcoe : ((Finset.univ.erase u : Finset V) : Set V) = ({u}ᶜ : Set V) := by ext; simp
      rw [hcoe]
      exact isStrongEdgeGeodeticSet_compl_singleton_of_forall_not_isDominantNeighbor G hno
    have hle := strongEdgeGeodeticNum_le_card_of_isStrongEdgeGeodeticSet hset
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hle
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    omega
  · apply le_antisymm G.strongEdgeGeodeticNum_le_card
    rw [le_strongEdgeGeodeticNum_iff]
    intro U hU
    have huniv : U = Finset.univ := Finset.eq_univ_iff_forall.mpr fun u ↦ by
      obtain ⟨v, hdom⟩ := hall u
      exact Finset.mem_coe.mp (mem_of_isDominantNeighbor_of_isStrongEdgeGeodeticSet hdom hU)
    rw [huniv, Finset.card_univ]

/-- If a finite simple graph `G` contains at least two distinct universal vertices, then
`G.strongEdgeGeodeticNum = Fintype.card V`. -/
theorem strongEdgeGeodeticNum_eq_card_of_two_isUniversal {V : Type*} [Fintype V]
    (G : SimpleGraph V) {u v : V} (hne : u ≠ v) (hu : G.IsUniversal u) (hv : G.IsUniversal v) :
    G.strongEdgeGeodeticNum = Fintype.card V := by
  rw [strongEdgeGeodeticNum_eq_card_iff_forall_exists_isDominantNeighbor]
  intro x
  by_cases hxu : x = u
  · exact ⟨v, isDominantNeighbor_of_isUniversal hv (hxu ▸ hne)⟩
  · exact ⟨u, isDominantNeighbor_of_isUniversal hu hxu⟩

end MaxStrongEdgeGeodeticNum

/-! ### 3. Simplicial-Vertex Lower Bounds and Complete Graphs -/

section SimplicialBounds

/-- The number $s(G)$ of simplicial vertices of a simple graph `G` (via `Set.ncard`). -/
noncomputable def simplicialCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  {u : V | G.IsSimplicial u}.ncard

/-- Definitional expansion of `Papers.arxiv_2312_11199.simplicialCount`. -/
theorem simplicialCount_def {V : Type*} (G : SimpleGraph V) :
    simplicialCount G = {u : V | G.IsSimplicial u}.ncard := by rfl

/-- Filter-cardinality expression for `Papers.arxiv_2312_11199.simplicialCount`. -/
theorem simplicialCount_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidablePred G.IsSimplicial] :
    simplicialCount G = (Finset.univ.filter G.IsSimplicial).card := by
  rw [simplicialCount_def, ← Set.ncard_coe_finset]
  congr 1; ext u; simp

/-- Graph isomorphism invariance of `Papers.arxiv_2312_11199.simplicialCount`. -/
theorem simplicialCount_eq_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    simplicialCount G = simplicialCount H := by
  rw [simplicialCount_def, simplicialCount_def,
    ← Set.ncard_image_of_injective _ e.injective]
  congr 1; ext w; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨u, hu, hwu⟩ ↦ hwu ▸ (e.isSimplicial_iff u).mpr hu,
    fun hw ↦ ⟨e.symm w, (e.isSimplicial_iff (e.symm w)).mp (by simpa using hw),
      e.apply_symm_apply w⟩⟩

/-- Every vertex of the complete graph `⊤` is simplicial, so `simplicialCount (⊤ : SimpleGraph V)`
equals `Fintype.card V`. -/
@[simp]
theorem simplicialCount_top {V : Type*} [Fintype V] :
    simplicialCount (⊤ : SimpleGraph V) = Fintype.card V := by
  simp [simplicialCount_def, Set.ncard_univ]

/-- Every vertex of the edgeless graph `⊥` has empty open neighborhood and is therefore simplicial,
so `simplicialCount (⊥ : SimpleGraph V)` equals `Fintype.card V`. -/
@[simp]
theorem simplicialCount_bot {V : Type*} [Fintype V] :
    simplicialCount (⊥ : SimpleGraph V) = Fintype.card V := by
  simp [simplicialCount_def, Set.ncard_univ]

/-- Unconditional simplicial lower bound: in every finite simple graph `G`, the number of
non-isolated simplicial vertices is at most `G.strongEdgeGeodeticNum`. -/
theorem ncard_isSimplicial_and_exists_adj_le_strongEdgeGeodeticNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    {u : V | G.IsSimplicial u ∧ ∃ v : V, G.Adj u v}.ncard ≤ G.strongEdgeGeodeticNum := by
  rw [le_strongEdgeGeodeticNum_iff]
  intro U hU
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard
    (fun _ ⟨hu, _, huv⟩ ↦ mem_of_isSimplicial_of_adj_of_isStrongEdgeGeodeticSet hu huv hU)
    U.finite_toSet

/-- For every finite simple graph `G` without isolated vertices, the number of simplicial vertices
is at most the strong edge geodetic number (`simplicialCount G ≤ G.strongEdgeGeodeticNum`). -/
theorem simplicialCount_le_strongEdgeGeodeticNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : ∀ u : V, ∃ v : V, G.Adj u v) :
    simplicialCount G ≤ G.strongEdgeGeodeticNum := by
  have heq : {u : V | G.IsSimplicial u} = {u : V | G.IsSimplicial u ∧ ∃ v : V, G.Adj u v} := by
    ext u; exact ⟨fun hu ↦ ⟨hu, hG u⟩, fun h ↦ h.1⟩
  rw [simplicialCount_def, heq]
  exact ncard_isSimplicial_and_exists_adj_le_strongEdgeGeodeticNum G

/-- In every connected finite simple graph on a nontrivial vertex type,
`simplicialCount G ≤ G.strongEdgeGeodeticNum`. -/
theorem simplicialCount_le_strongEdgeGeodeticNum_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    simplicialCount G ≤ G.strongEdgeGeodeticNum := by
  refine simplicialCount_le_strongEdgeGeodeticNum G fun u ↦ ?_
  obtain ⟨w, hwu⟩ := exists_ne u
  obtain ⟨p⟩ := hconn.preconnected u w
  cases p with
  | nil => exact (hwu rfl).elim
  | @cons _ v _ hadj _ => exact ⟨v, hadj⟩

/-- For every `n ≥ 2`, the complete graph `completeGraph (Fin n)` has strong edge geodetic number
`n`. -/
theorem strongEdgeGeodeticNum_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    (completeGraph (Fin n)).strongEdgeGeodeticNum = n := by
  have hnt : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  apply le_antisymm
  · exact (completeGraph (Fin n)).strongEdgeGeodeticNum_le_card.trans_eq (Fintype.card_fin n)
  · have hle := simplicialCount_le_strongEdgeGeodeticNum_of_connected (connected_top (V := Fin n))
    simpa using hle

end SimplicialBounds

/-! ### 4. Isolated-Vertex Boundary Counterexamples -/

section SimplicialBoundary

/-- The `3`-vertex graph $K_2 \sqcup K_1$ on `Fin 3` having the single edge `{0, 1}` and isolated
vertex `2`. -/
def isolatedEdgeGraph : SimpleGraph (Fin 3) :=
  SimpleGraph.fromEdgeSet {s(0, 1)}

/-- Definitional expansion of `Papers.arxiv_2312_11199.isolatedEdgeGraph`. -/
theorem isolatedEdgeGraph_def :
    isolatedEdgeGraph = SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)} := by rfl

/-- Adjacency characterization of `Papers.arxiv_2312_11199.isolatedEdgeGraph`. -/
@[simp, grind =]
theorem isolatedEdgeGraph_adj {u v : Fin 3} :
    isolatedEdgeGraph.Adj u v ↔ u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0 := by
  rw [isolatedEdgeGraph_def, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- `isolatedEdgeGraph` has a nonempty edge set (`isolatedEdgeGraph ≠ ⊥`). -/
theorem isolatedEdgeGraph_ne_bot : isolatedEdgeGraph ≠ ⊥ := by
  intro h
  have hadj : isolatedEdgeGraph.Adj 0 1 := by simp
  rw [h] at hadj
  exact hadj

/-- Every vertex of `isolatedEdgeGraph` ($K_2 \sqcup K_1$) is simplicial, so
`simplicialCount isolatedEdgeGraph = 3`. -/
theorem simplicialCount_isolatedEdgeGraph : simplicialCount isolatedEdgeGraph = 3 := by
  have hall : {u : Fin 3 | isolatedEdgeGraph.IsSimplicial u} = Set.univ := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, isSimplicial_iff]
    intro x hx y hy hne
    fin_cases u <;> fin_cases x <;> fin_cases y <;> simp_all [mem_neighborSet]
  rw [simplicialCount_def, hall, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The strong edge geodetic number of `isolatedEdgeGraph` ($K_2 \sqcup K_1$) equals `2`. -/
theorem strongEdgeGeodeticNum_isolatedEdgeGraph :
    isolatedEdgeGraph.strongEdgeGeodeticNum = 2 := by
  apply le_antisymm
  · have hno : ∀ v : Fin 3, ¬ IsDominantNeighbor isolatedEdgeGraph 2 v := by
      intro v hdom
      have hadj := hdom.adj
      simp at hadj
    have hset : isolatedEdgeGraph.IsStrongEdgeGeodeticSet
        (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
      have hcoe : (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) = ({2}ᶜ : Set (Fin 3)) := by
        ext x; fin_cases x <;> decide
      rw [hcoe]
      exact isStrongEdgeGeodeticSet_compl_singleton_of_forall_not_isDominantNeighbor
        isolatedEdgeGraph hno
    exact (strongEdgeGeodeticNum_le_card_of_isStrongEdgeGeodeticSet hset).trans_eq (by decide)
  · exact two_le_strongEdgeGeodeticNum_of_ne_bot isolatedEdgeGraph_ne_bot

/-- Disconnected non-edgeless counterexample to the unrestricted simplicial lower bound: on
`isolatedEdgeGraph` ($K_2 \sqcup K_1$), `simplicialCount = 3 > 2 = strongEdgeGeodeticNum`. -/
theorem not_simplicialCount_le_strongEdgeGeodeticNum_isolatedEdgeGraph :
    ¬ simplicialCount isolatedEdgeGraph ≤ isolatedEdgeGraph.strongEdgeGeodeticNum := by
  rw [simplicialCount_isolatedEdgeGraph, strongEdgeGeodeticNum_isolatedEdgeGraph]
  omega

/-- The `1`-vertex complete graph `completeGraph (Fin 1)` is connected. -/
theorem connected_completeGraph_fin_one : (completeGraph (Fin 1)).Connected :=
  connected_top

/-- The `1`-vertex complete graph `completeGraph (Fin 1)` has `simplicialCount = 1`. -/
theorem simplicialCount_completeGraph_fin_one :
    simplicialCount (completeGraph (Fin 1)) = 1 := by
  simp

/-- The `1`-vertex complete graph `completeGraph (Fin 1)` is edgeless and has
`strongEdgeGeodeticNum = 0`. -/
theorem strongEdgeGeodeticNum_completeGraph_fin_one :
    (completeGraph (Fin 1)).strongEdgeGeodeticNum = 0 := by
  rw [strongEdgeGeodeticNum_eq_zero_iff]
  ext u v; fin_cases u; fin_cases v; simp

/-- Connected `1`-vertex counterexample to the unrestricted simplicial lower bound: on
`completeGraph (Fin 1)`, `simplicialCount = 1 > 0 = strongEdgeGeodeticNum`. -/
theorem not_simplicialCount_le_strongEdgeGeodeticNum_completeGraph_fin_one :
    ¬ simplicialCount (completeGraph (Fin 1)) ≤
      (completeGraph (Fin 1)).strongEdgeGeodeticNum := by
  rw [simplicialCount_completeGraph_fin_one, strongEdgeGeodeticNum_completeGraph_fin_one]
  omega

end SimplicialBoundary

/-! ### 5. Universal Vertices and Graphs with $\mathrm{sg_e}(G) = |V(G)| - 1$ -/

section UniversalBounds

/-- If a finite simple graph `G` possesses a universal vertex, then
`Fintype.card V - 1 ≤ G.strongEdgeGeodeticNum`. -/
theorem card_sub_one_le_strongEdgeGeodeticNum_of_exists_isUniversal {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h : ∃ w : V, G.IsUniversal w) :
    Fintype.card V - 1 ≤ G.strongEdgeGeodeticNum := by
  classical
  obtain ⟨w, hw⟩ := h
  rw [le_strongEdgeGeodeticNum_iff]
  intro U hU
  have hsub : Finset.univ.erase w ⊆ U := fun u hu ↦
    Finset.mem_coe.mp (mem_of_isDominantNeighbor_of_isStrongEdgeGeodeticSet
      (isDominantNeighbor_of_isUniversal hw (Finset.ne_of_mem_erase hu)) hU)
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ] at hcard

/-- If a finite simple graph `G` possesses a unique universal vertex, then
`G.strongEdgeGeodeticNum = Fintype.card V - 1`. -/
theorem strongEdgeGeodeticNum_eq_card_sub_one_of_existsUnique_isUniversal {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h : ∃! w : V, G.IsUniversal w) :
    G.strongEdgeGeodeticNum = Fintype.card V - 1 := by
  classical
  obtain ⟨w, hw, huniq⟩ := h
  apply le_antisymm
  · have hno : ∀ v : V, ¬ IsDominantNeighbor G w v := fun v hdom ↦ by
      have hv : G.IsUniversal v := fun x hvx ↦ by
        have hx_w : x ∈ G.closedNeighborSet w := by
          rw [mem_closedNeighborSet]
          by_cases hxw : x = w
          · exact Or.inl hxw
          · exact Or.inr (hw (Ne.symm hxw))
        exact (G.mem_closedNeighborSet v x).mp (hdom.closedNeighborSet_subset hx_w)
          |>.resolve_left hvx.symm
      exact hdom.ne (huniq v hv).symm
    have hset : G.IsStrongEdgeGeodeticSet ((Finset.univ.erase w : Finset V) : Set V) := by
      have hcoe : ((Finset.univ.erase w : Finset V) : Set V) = ({w}ᶜ : Set V) := by ext; simp
      rw [hcoe]
      exact isStrongEdgeGeodeticSet_compl_singleton_of_forall_not_isDominantNeighbor G hno
    exact (strongEdgeGeodeticNum_le_card_of_isStrongEdgeGeodeticSet hset).trans_eq
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ])
  · exact card_sub_one_le_strongEdgeGeodeticNum_of_exists_isUniversal G ⟨w, hw⟩

end UniversalBounds

/-! ### 6. Concrete Intended-Domain Witnesses -/

section ConcreteWitnesses

/-- Positive witness on `pathGraph 3`: vertex `1` is a dominant neighbor of vertex `0`. -/
theorem isDominantNeighbor_pathGraph_three_zero_one :
    IsDominantNeighbor (pathGraph 3) 0 1 := by
  rw [isDominantNeighbor_iff]
  refine ⟨by decide, fun w hw ↦ ?_⟩
  rw [mem_closedNeighborSet] at hw ⊢
  fin_cases w <;> simp_all [pathGraph_adj]

/-- Negative witness on `pathGraph 3`: vertex `0` is not a dominant neighbor of vertex `1`
(since vertex `2` belongs to `N[1] \ N[0]`). -/
theorem not_isDominantNeighbor_pathGraph_three_one_zero :
    ¬ IsDominantNeighbor (pathGraph 3) 1 0 := by
  rw [isDominantNeighbor_iff]
  rintro ⟨_, hsub⟩
  have h2 : (2 : Fin 3) ∈ (pathGraph 3).closedNeighborSet 1 :=
    (mem_closedNeighborSet (pathGraph 3) 1 2).mpr (Or.inr (by decide))
  have h0 := (mem_closedNeighborSet (pathGraph 3) 0 2).mp (hsub h2)
  revert h0; decide

/-- Positive witness on `cycleGraph 3`: vertices `0` and `1` of `C_3` are true twins
(`SimpleGraph.AreTrueTwins`). -/
theorem areTrueTwins_cycleGraph_three_zero_one :
    (cycleGraph 3).AreTrueTwins 0 1 := by
  rw [areTrueTwins_iff_closedNeighborSet_eq]
  refine ⟨by decide, ?_⟩
  ext w; rw [mem_closedNeighborSet, mem_closedNeighborSet]; fin_cases w <;> decide

/-- Negative witness on `cycleGraph 4`: no pair of vertices in `C_4` is a pair of true twins. -/
theorem not_areTrueTwins_cycleGraph_four (u v : Fin 4) :
    ¬ (cycleGraph 4).AreTrueTwins u v := by
  intro htwin
  have hadj := htwin.adj
  have heq := Set.ext_iff.mp (areTrueTwins_iff_closedNeighborSet_eq.mp htwin).2 (u + 2)
  rw [mem_closedNeighborSet, mem_closedNeighborSet] at heq
  fin_cases u <;> fin_cases v <;> revert hadj heq <;> decide

/-- In the `4`-vertex star graph `starGraph (0 : Fin 4)`, a vertex `w` is universal if and only if
`w = 0`. -/
theorem isUniversal_starGraph_fin_four_iff (w : Fin 4) :
    (starGraph (0 : Fin 4)).IsUniversal w ↔ w = 0 := by
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ isUniversal_starGraph_self⟩
  fin_cases w
  · rfl
  · exact absurd (hw (by decide : (1 : Fin 4) ≠ 2)) (by simp [starGraph_adj])
  · exact absurd (hw (by decide : (2 : Fin 4) ≠ 1)) (by simp [starGraph_adj])
  · exact absurd (hw (by decide : (3 : Fin 4) ≠ 1)) (by simp [starGraph_adj])

/-- Center vertex `0` is the unique universal vertex of `starGraph (0 : Fin 4)`. -/
theorem existsUnique_isUniversal_starGraph_fin_four :
    ∃! w : Fin 4, (starGraph (0 : Fin 4)).IsUniversal w :=
  ⟨0, isUniversal_starGraph_self, fun w hw ↦ (isUniversal_starGraph_fin_four_iff w).mp hw⟩

/-- `starGraph (0 : Fin 4)` has no isolated vertices. -/
theorem forall_exists_adj_starGraph_fin_four (u : Fin 4) :
    ∃ v : Fin 4, (starGraph (0 : Fin 4)).Adj u v := by
  fin_cases u
  · exact ⟨1, by simp [starGraph_adj]⟩
  · exact ⟨0, by simp [starGraph_adj]⟩
  · exact ⟨0, by simp [starGraph_adj]⟩
  · exact ⟨0, by simp [starGraph_adj]⟩

/-- Intended-domain witness for unique universal vertices: `starGraph (0 : Fin 4)` has
`strongEdgeGeodeticNum = 3`. -/
theorem strongEdgeGeodeticNum_starGraph_fin_four :
    (starGraph (0 : Fin 4)).strongEdgeGeodeticNum = 3 := by
  rw [strongEdgeGeodeticNum_eq_card_sub_one_of_existsUnique_isUniversal (starGraph (0 : Fin 4))
    existsUnique_isUniversal_starGraph_fin_four, Fintype.card_fin]

/-- Intended-domain tightness witness for non-complete isolation-free graphs: the three leaves of
`starGraph (0 : Fin 4)` are simplicial and the center is not, so `simplicialCount = 3`. -/
theorem simplicialCount_starGraph_fin_four :
    simplicialCount (starGraph (0 : Fin 4)) = 3 := by
  have hset : {u : Fin 4 | (starGraph (0 : Fin 4)).IsSimplicial u} =
      (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, isSimplicial_iff]
    fin_cases u
    · refine ⟨fun hcl ↦ ?_, fun h ↦ absurd h (by decide)⟩
      have hadj := hcl (x := 1) (by simp [mem_neighborSet, starGraph_adj])
        (y := 2) (by simp [mem_neighborSet, starGraph_adj]) (by decide)
      simp [starGraph_adj] at hadj
    · refine ⟨fun _ ↦ by decide, fun _ x hx y hy hne ↦ ?_⟩
      fin_cases x <;> fin_cases y <;> simp_all [mem_neighborSet, starGraph_adj]
    · refine ⟨fun _ ↦ by decide, fun _ x hx y hy hne ↦ ?_⟩
      fin_cases x <;> fin_cases y <;> simp_all [mem_neighborSet, starGraph_adj]
    · refine ⟨fun _ ↦ by decide, fun _ x hx y hy hne ↦ ?_⟩
      fin_cases x <;> fin_cases y <;> simp_all [mem_neighborSet, starGraph_adj]
  rw [simplicialCount_def, hset, Set.ncard_coe_finset]
  decide

/-- Vertex `1` is universal in `diamondGraph` ($K_4 - e$). -/
theorem isUniversal_diamondGraph_one : diamondGraph.IsUniversal 1 := by
  intro w hw; fin_cases w <;> simp_all

/-- Vertex `2` is universal in `diamondGraph` ($K_4 - e$). -/
theorem isUniversal_diamondGraph_two : diamondGraph.IsUniversal 2 := by
  intro w hw; fin_cases w <;> simp_all

/-- Intended-domain witness for graphs with two universal vertices: `diamondGraph` is non-complete
yet attains `diamondGraph.strongEdgeGeodeticNum = 4`. -/
theorem strongEdgeGeodeticNum_diamondGraph : diamondGraph.strongEdgeGeodeticNum = 4 :=
  (strongEdgeGeodeticNum_eq_card_of_two_isUniversal diamondGraph (by decide : (1 : Fin 4) ≠ 2)
    isUniversal_diamondGraph_one isUniversal_diamondGraph_two).trans (Fintype.card_fin 4)

/-- In `diamondGraph`, vertices `0` and `3` are simplicial while universal vertices `1` and `2` are
not, giving `simplicialCount diamondGraph = 2 < 4 = diamondGraph.strongEdgeGeodeticNum`. -/
theorem simplicialCount_diamondGraph : simplicialCount diamondGraph = 2 := by
  have hset : {u : Fin 4 | diamondGraph.IsSimplicial u} =
      (({0, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    fin_cases u
    · simp [isSimplicial_diamondGraph_zero]
    · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
      exact absurd (isSimplicial_iff.mp h (by decide : diamondGraph.Adj 1 0)
        (by decide : diamondGraph.Adj 1 3) (by decide)) not_adj_diamondGraph_zero_three
    · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
      exact absurd (isSimplicial_iff.mp h (by decide : diamondGraph.Adj 2 0)
        (by decide : diamondGraph.Adj 2 3) (by decide)) not_adj_diamondGraph_zero_three
    · simp [isSimplicial_diamondGraph_three]
  rw [simplicialCount_def, hset, Set.ncard_coe_finset]
  decide

end ConcreteWitnesses

end Papers.arxiv_2312_11199
