module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Limiting Sets in Digital
   Topology", arXiv:2302.01383 (v3), https://arxiv.org/abs/2302.01383v3. Original paper copyright
   (c) 2023 Laurence Boxer, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2302_01383.LimitingSets
public import Papers.arxiv_2302_01383.Preliminaries

import Mathlib.Tactic.FinCases

/-!
# Limiting Sets for Finite Trees, Axis-Parallel Rectangles, and Digital Cubes

This module formalizes Section 4 (*Trees*) and Section 5 (*Rectangles with axis-parallel sides*) of
Laurence Boxer, *"Limiting Sets in Digital Topology"*, `arXiv:2302.01383v3`, in Lean with standard
axioms on canonical `SimpleGraph` and integer-lattice `Combinatorics.Grid` carriers.

## Main declarations

- **Finite trees and leaf limiting sets**: `isLimitingSet_zero_zero_iff_isFreezingSet`,
  `treeLeaves`, `treeLeaves_def`, `mem_treeLeaves_iff`, `mem_treeLeaves_iff_existsUnique_adj`,
  `mem_treeLeaves_iff_degree_eq_one`, `Iso.image_treeLeaves`, `exists_leaf_geodesic_through_vert`,
  `exists_leaf_geodesic_through_pair`, `isFreezingSet_treeLeaves`,
  `isMinimalFreezingSet_treeLeaves_of_nontrivial`, `isMinimalFreezingSet_treeLeaves`,
  `treeLeaves_nonempty_and_isMinimalFreezingSet_iff`, `isLimitingSet_treeLeaves`,
  `treeLeaves_isLimitingSet_zero_and_one`, `isMinimalLimitingSet_treeLeaves_one_iff`,
  `pathGraph_three_treeLeaves_witness`, `pathGraph_two_treeLeaves_not_minimal_one_witness`.
- **Axis-parallel rectangles and boxes under $c_1$- and $c_n$-adjacencies**:
  `isLimitingSet_rectCorners_cuOne`, `isLimitingSet_rectCorners_cuOne_dim_two`,
  `rect2DCorners_isLimitingSet_cuOne`, `rect2D_isColdSet_of_digitalBoundary_cuAdj_two`,
  `connected_cuTop_induce_genIntRect`, `dist_cuTop_induce_genIntRect`,
  `adjOrEq_cuTop_induce_genIntRect_iff`.
- **$c_n$ hypercube counterexample and sharp repairs**:
  `rectCornersCounterexampleMap`, `cnCubeCounterexampleRect`, `cnCubeCounterexampleMap`,
  `cnCubeCounterexampleMap_isDigitalContinuous`, `cnCubeCounterexampleMap_isNMapOn_corners`,
  `cnCubeCounterexampleMap_not_isNMap`, `not_isLimitingSet_rectCorners_cuTop_of_sideLen`,
  `not_isLimitingSet_cnCubeCorners`, `isLimitingSet_digitalBoundary_cuTop`,
  `isLimitingSet_cubeCorners_cuTop_iff`.
- **Non-dominating boundary subsets and coldness thresholds**:
  `not_isColdSet_of_not_isDominatingSet_digitalBoundary`,
  `not_isColdSet_boxZero_of_not_isDominatingSet_digitalBoundary`,
  `isColdSet_rectCorners_cuTop_of_sideLen_le_three`, `isColdSet_cubeThree_corners_cuTop`,
  `isColdSet_four_by_one_corners_cuTop`, `not_isColdSet_rectCorners_of_ge_four`,
  `not_isFreezingSet_rectCorners_cuTop_of_sideLen_ge_two`,
  `not_isLimitingSet_zero_zero_rectCorners_cuTop_of_sideLen_ge_two`.

## Source correspondence

- **§3.1 Cross-module bridges** (`arXiv:2302.01383v3`, Remark 3.3 bullet 1 and Proposition 3.7
  ): `isLimitingSet_zero_zero_iff_isFreezingSet`,
  `rect2D_isColdSet_of_digitalBoundary_cuAdj_two`.
- **§4 Trees** (`arXiv:2302.01383v3`, lines 851–940):
  - Leaf set $A = \{a \in T \mid \#N(a) = 1\}$ (`treeLeaves`, `mem_treeLeaves_iff`,
    `mem_treeLeaves_iff_degree_eq_one`).
  - Theorem 4.1 (, lines 856–861):
    `isMinimalFreezingSet_treeLeaves_of_nontrivial`, `isMinimalFreezingSet_treeLeaves`,
    `treeLeaves_nonempty_and_isMinimalFreezingSet_iff`.
  - Theorem 4.2 (, lines 863–939): `isLimitingSet_treeLeaves`,
    `treeLeaves_isLimitingSet_zero_and_one`, `isMinimalLimitingSet_treeLeaves_one_iff`.
- **§5 Rectangles with axis-parallel sides** (`arXiv:2302.01383v3`, lines 941–1044):
  - §5.1 Theorem 5.1 (, lines 947–1007):
    `isLimitingSet_rectCorners_cuOne`, `isLimitingSet_rectCorners_cuOne_dim_two`,
    `rect2DCorners_isLimitingSet_cuOne`.
  - §5.2 Theorem 5.2 (, lines 1010–1024): counterexample for all $n \ge 2$ and
    $m > 0$ (`cnCubeCounterexampleMap`, `not_isLimitingSet_cnCubeCorners`) together with sharp
    repairs under $c_1$-adjacency (`isLimitingSet_rectCorners_cuOne`), for the full digital boundary
    $\mathrm{Bd}(X)$ under $c_n$-adjacency (`isLimitingSet_digitalBoundary_cuTop`), and via the
    exact side-length characterization $L \le m$ on $[0, L]_{\mathbb{Z}}^n$
    (`isLimitingSet_cubeCorners_cuTop_iff`).
  - §5.2 Proposition 5.3 (, lines 1026–1034):
    `not_isColdSet_of_not_isDominatingSet_digitalBoundary`,
    `not_isColdSet_boxZero_of_not_isDominatingSet_digitalBoundary`.
  - §5.2 Remark 5.4 (lines 1036–1043): counterexamples showing coldness holds at $b_i - a_i = 3$ on
    $[0, 3]_{\mathbb{Z}}^n$ (`isColdSet_cubeThree_corners_cuTop`) and on $[0, 4]_{\mathbb{Z}} \times
    [0, 1]_{\mathbb{Z}}$ (`isColdSet_four_by_one_corners_cuTop`), validation that $m = 0$ fails for
    nontrivial boxes of dimension $n \ge 2$
    (`not_isFreezingSet_rectCorners_cuTop_of_sideLen_ge_two`,
    `not_isLimitingSet_zero_zero_rectCorners_cuTop_of_sideLen_ge_two`), and sharp coldness failure
    when $n \ge 2$, all sides satisfy $b_j - a_j \ge 2$, and some side satisfies $b_i - a_i \ge 4$
    (`not_isColdSet_rectCorners_of_ge_four`).

## Formalization Notes

- **Theorem 5.2** (`arXiv:2302.01383v3`, , p. 8, lines 1010–1024): For
  $X = \prod_{i=1}^n [a_i, b_i]_{\mathbb{Z}}$ with corner set $A = \prod_{i=1}^n \{a_i, b_i\}$ and
  $m > 0$, the statement claims that $(X, c_n)$ is $(A, m, m)$-limited, citing the $c_1$ proof of
  Theorem 5.1. Under $c_n$-adjacency, distance in $X$ is $\ell_\infty$ rather than $\ell_1$, so
  coordinate displacements do not add; in fact Example 3.8 of the same paper already showed that
  $([0, 2]_{\mathbb{Z}}^2, c_2)$ is not $(A, 1, 1)$-limited. More generally, for every $n \ge 2$ and
  every $m \ge 1$, on $X = [0, m + 1]_{\mathbb{Z}}^n$ the $c_n$-continuous self-map sending
  $(1, 0, \dots, 0) \mapsto (1, m + 1, 0, \dots, 0)$ and clamping coordinate $1$ by
  $\min(x_1 + m, m + 1)$ elsewhere restricts to an $m$-map on $A$ while moving $(1, 0, \dots, 0)$ by
  $c_n$-distance $m + 1$ (`not_isLimitingSet_cnCubeCorners`). Three sharp positive versions hold:
  $(X, c_1)$ is $(A, m, m)$-limited (`isLimitingSet_rectCorners_cuOne`), $(X, c_n)$ is
  $(\mathrm{Bd}(X), m, m)$-limited (`isLimitingSet_digitalBoundary_cuTop`), and on
  $[0, L]_{\mathbb{Z}}^n$ ($n \ge 2, m \ge 1$) the corner set $A$ is $(m, m)$-limiting under $c_n$
  if and only if $L \le m$ (`isLimitingSet_cubeCorners_cuTop_iff`).
- **Remark 5.4** (`arXiv:2302.01383v3`, p. 9, lines 1036–1043): Remark 5.4 states that by
  Proposition 5.3, if $b_i - a_i > 2$ for some index $i$, then the corner set $A$ is not cold (and
  hence not a freezing set) for $(X, c_n)$. When $b_i - a_i = 3$ in every coordinate (for example
  $X = [0, 3]_{\mathbb{Z}}^n$), every point of $X$ lies within $\ell_\infty$-distance $1$ of a
  corner, so $A$ is $c_n$-dominating in $\mathrm{Bd}(X)$ and is in fact a $1$-cold set for
  $(X, c_n)$ (`isColdSet_cubeThree_corners_cuTop`; likewise $A$ is $1$-cold on
  $[0, 4]_{\mathbb{Z}} \times [0, 1]_{\mathbb{Z}}$, `isColdSet_four_by_one_corners_cuTop`). By
  Proposition 5.3, $A$ fails to be $1$-cold whenever $n \ge 2$, $b_j - a_j \ge 2$ for all $j$, and
  $b_i - a_i \ge 4$ for some $i$ (`not_isColdSet_rectCorners_of_ge_four`), while Remark 5.4's main
  conclusion that $m = 0$ cannot be included for $(X, c_n)$ holds whenever $n \ge 2$, $R$ is
  nondegenerate, and $b_i - a_i \ge 2$ for some $i$
  (`not_isLimitingSet_zero_zero_rectCorners_cuTop_of_sideLen_ge_two`).
-/

@[expose] public section

namespace Papers.arxiv_2302_01383

open Combinatorics.Grid SimpleGraph

/-! ### 1. Finite Trees: Leaf Freezing Sets and $(1, 1)$-Limiting Sets -/

section FiniteTrees

/-- On a connected graph `G`, `G` is `(A, 0, 0)`-limited if and only if `A` is a freezing set for
`G`. -/
theorem isLimitingSet_zero_zero_iff_isFreezingSet {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {A : Set V} : IsLimitingSet G A 0 0 ↔ IsFreezingSet G A := by
  rw [isLimitingSet_zero_zero_iff hG, isFreezingSet_iff]

/-- The leaf set $A = \{a \in V \mid \#N_G(a) = 1\}$ of vertices of degree $1$ in a simple graph
`G`. -/
def treeLeaves {V : Type*} (G : SimpleGraph V) : Set V :=
  {a : V | (G.neighborSet a).ncard = 1}

/-- Definitional unfolding of `treeLeaves`. -/
lemma treeLeaves_def {V : Type*} (G : SimpleGraph V) :
    treeLeaves G = {a : V | (G.neighborSet a).ncard = 1} := rfl

/-- Membership characterization for `treeLeaves`. -/
@[grind =]
lemma mem_treeLeaves_iff {V : Type*} {G : SimpleGraph V} {a : V} :
    a ∈ treeLeaves G ↔ (G.neighborSet a).ncard = 1 := Iff.rfl

/-- A vertex belongs to `treeLeaves G` if and only if it has a unique neighbor in `G`. -/
theorem mem_treeLeaves_iff_existsUnique_adj {V : Type*} {G : SimpleGraph V} {a : V} :
    a ∈ treeLeaves G ↔ ∃! b : V, G.Adj a b := by
  rw [mem_treeLeaves_iff, Set.ncard_eq_one]
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨b, ?_, fun y hy ↦ ?_⟩, fun ⟨b, hab, huniq⟩ ↦ ⟨b, ?_⟩⟩
  · have hmem : b ∈ G.neighborSet a := hb ▸ Set.mem_singleton b
    exact hmem
  · have hmem : y ∈ ({b} : Set V) := hb ▸ hy
    exact Set.mem_singleton_iff.mp hmem
  · ext y
    simp only [mem_neighborSet, Set.mem_singleton_iff]
    exact ⟨huniq y, fun hEq ↦ hEq ▸ hab⟩

/-- Whenever `G.neighborSet a` has a `Fintype` instance, membership in `treeLeaves G` is equivalent
to `G.degree a = 1`. -/
theorem mem_treeLeaves_iff_degree_eq_one {V : Type*} {G : SimpleGraph V} {a : V}
    [Fintype (G.neighborSet a)] :
    a ∈ treeLeaves G ↔ G.degree a = 1 := by
  rw [mem_treeLeaves_iff, Set.ncard_eq_toFinset_card (G.neighborSet a) (Set.toFinite _)]
  simp [Set.toFinset_card, G.card_neighborSet_eq_degree]

/-- Graph isomorphisms preserve `treeLeaves`. -/
theorem Iso.image_treeLeaves {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : e '' treeLeaves G = treeLeaves H := by
  ext w
  simp only [Set.mem_image, mem_treeLeaves_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have himg : e '' G.neighborSet a = H.neighborSet (e a) := by
      ext y
      refine ⟨?_, fun hy ↦ ⟨e.symm y, (e.map_adj_iff.mp (by simpa using hy)), e.apply_symm_apply y⟩⟩
      rintro ⟨u, hu, rfl⟩
      exact e.map_adj_iff.mpr hu
    rw [← himg, Set.ncard_image_of_injective _ e.injective]
    exact ha
  · intro hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    have himg : e.symm '' H.neighborSet w = G.neighborSet (e.symm w) := by
      ext u
      refine ⟨?_, fun hu ↦ ⟨e u, (e.symm.map_adj_iff.mp (by simpa using hu)), e.symm_apply_apply u⟩⟩
      rintro ⟨y, hy, rfl⟩
      exact e.symm.map_adj_iff.mpr hy
    rw [← himg, Set.ncard_image_of_injective _ e.symm.injective]
    exact hw

/-- On a vertex type with at most one vertex, `treeLeaves G` is empty. -/
lemma treeLeaves_eq_empty_of_subsingleton {V : Type*} [Subsingleton V] (G : SimpleGraph V) :
    treeLeaves G = ∅ := by
  ext a
  simp only [mem_treeLeaves_iff, Set.mem_empty_iff_false, iff_false]
  have hemp : G.neighborSet a = ∅ := by
    ext b
    simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
    exact fun hadj ↦ hadj.ne (Subsingleton.elim a b)
  rw [hemp, Set.ncard_empty]
  decide

/-- In a finite tree `G`, every non-root vertex `w ≠ o` has a leaf descendant `y ∈ treeLeaves G` in
its rooted sector `hG.sector o w`, so `G.dist o w + G.dist w y = G.dist o y`. -/
private lemma exists_leaf_in_sector {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {o w : V} (hwo : w ≠ o) :
    ∃ y ∈ treeLeaves G, G.dist o w + G.dist w y = G.dist o y := by
  let _ := Fintype.ofFinite V
  classical
  let S : Finset V := Finset.univ.filter fun z ↦ z ∈ hG.sector o w
  have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hG.self_mem_sector o w⟩
  obtain ⟨y, hyS, hmax⟩ := S.exists_max_image (fun z ↦ G.dist o z) ⟨w, hwS⟩
  have hy_sec : hG.IsAncestor o w y := (Finset.mem_filter.mp hyS).2
  have hd_wy : G.dist o w + G.dist w y = G.dist o y :=
    (hG.isAncestor_iff_dist_add_dist_eq (o := o) (u := w) (v := y)).mp hy_sec
  have hyo : y ≠ o := by
    intro hEq
    subst hEq
    have hpos : 0 < G.dist y w := hG.connected.pos_dist_of_ne hwo.symm
    have hself := G.dist_self (v := y)
    omega
  have hpar : hG.IsChild o (hG.treeParent o y) y := hG.isChild_treeParent hyo
  refine ⟨y, mem_treeLeaves_iff_existsUnique_adj.mpr ⟨hG.treeParent o y, hpar.adj.symm, ?_⟩, hd_wy⟩
  intro u huy
  rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp huy with hchild | hup
  · exfalso
    have hu_sec : hG.IsAncestor o w u := hG.isAncestor_trans hy_sec hchild.2
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_sec⟩
    have hle : G.dist o u ≤ G.dist o y := hmax u huS
    have hlen : G.vertexLength o u = G.vertexLength o y + 1 := hchild.vertexLength_eq
    rw [vertexLength_def, vertexLength_def] at hlen
    omega
  · exact hup.unique_parent hpar

/-- Every vertex `x` of a nontrivial finite tree lies on the unique simple path between two leaves
`y₀, y₁ ∈ treeLeaves G`. -/
theorem exists_leaf_geodesic_through_vert {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.IsTree) (x : V) :
    ∃ y₀ ∈ treeLeaves G, ∃ y₁ ∈ treeLeaves G, x ∈ (hG.uniquePath y₀ y₁).support := by
  obtain ⟨z, hzx⟩ := exists_ne x
  obtain ⟨y₁, hy₁, hd₁⟩ := exists_leaf_in_sector hG hzx
  have hy₁x : x ≠ y₁ := by
    intro hEq
    subst hEq
    have hpos : 0 < G.dist x z := hG.connected.pos_dist_of_ne hzx.symm
    have hself := G.dist_self (v := x)
    omega
  obtain ⟨y₀, hy₀, hd₀⟩ := exists_leaf_in_sector hG hy₁x
  refine ⟨y₀, hy₀, y₁, hy₁, ?_⟩
  have hanc : hG.IsAncestor y₀ x y₁ := by
    rw [hG.isAncestor_iff_dist_add_dist_eq]
    rw [SimpleGraph.dist_comm (u := y₁) (v := x), SimpleGraph.dist_comm (u := x) (v := y₀),
      SimpleGraph.dist_comm (u := y₁) (v := y₀)] at hd₀
    omega
  exact hanc

/-- Every pair of distinct vertices `u ≠ v` in a finite tree lies on the unique simple path between
two leaves `y₀, y₁ ∈ treeLeaves G` in the order `y₀, u, v, y₁`. -/
theorem exists_leaf_geodesic_through_pair {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {u v : V} (huv : u ≠ v) :
    ∃ y₀ ∈ treeLeaves G, ∃ y₁ ∈ treeLeaves G,
      G.dist y₀ u + G.dist u v + G.dist v y₁ = G.dist y₀ y₁ ∧
      u ∈ (hG.uniquePath y₀ y₁).support ∧ v ∈ (hG.uniquePath y₀ y₁).support := by
  obtain ⟨y₁, hy₁, hd₁⟩ := exists_leaf_in_sector hG huv.symm
  have huy₁ : u ≠ y₁ := by
    intro hEq
    subst hEq
    have hpos : 0 < G.dist u v := hG.connected.pos_dist_of_ne huv
    have hself := G.dist_self (v := u)
    omega
  obtain ⟨y₀, hy₀, hd₀⟩ := exists_leaf_in_sector hG huy₁
  have hsum : G.dist y₀ u + G.dist u v + G.dist v y₁ = G.dist y₀ y₁ := by
    rw [SimpleGraph.dist_comm (u := y₁) (v := u), SimpleGraph.dist_comm (u := u) (v := y₀),
      SimpleGraph.dist_comm (u := y₁) (v := y₀)] at hd₀
    omega
  have hu_mem : u ∈ (hG.uniquePath y₀ y₁).support := by
    rw [← hG.isAncestor_def, hG.isAncestor_iff_dist_add_dist_eq]
    omega
  have hv_mem : v ∈ (hG.uniquePath y₀ y₁).support := by
    rw [← hG.isAncestor_def, hG.isAncestor_iff_dist_add_dist_eq]
    have htri1 := hG.connected.dist_triangle (u := y₀) (v := u) (w := v)
    have htri2 := hG.connected.dist_triangle (u := y₀) (v := v) (w := y₁)
    omega
  exact ⟨y₀, hy₀, y₁, hy₁, hsum, hu_mem, hv_mem⟩

private lemma unique_shortest_walk_of_isTree {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {u v : V} (q : G.Walk u v) (hq : q.length ≤ (hG.uniquePath u v).length) :
    q = hG.uniquePath u v := by
  have hlen_p : (hG.uniquePath u v).length = G.dist u v := hG.uniquePath_length_eq_dist u v
  have hge : G.dist u v ≤ q.length := G.dist_le q
  have hq_len : q.length = G.dist u v := le_antisymm (hq.trans_eq hlen_p) hge
  exact hG.uniquePath_eq_of_isPath (q.isPath_of_length_eq_dist hq_len)

private lemma not_isFreezingSet_treeLeaves_sdiff_singleton {V : Type*}
    {G : SimpleGraph V} {a : V} (ha : a ∈ treeLeaves G) :
    ¬ IsFreezingSet G (treeLeaves G \ {a}) := by
  obtain ⟨b, hab, huniq⟩ := mem_treeLeaves_iff_existsUnique_adj.mp ha
  classical
  let g : V → V := fun v ↦ if v = a then b else v
  have hg_cont : G.IsDigitalContinuous G g := by
    rw [isDigitalContinuous_iff_adjOrEq]
    intro u v huv
    by_cases hua : u = a
    · subst hua
      have hvb : v = b := huniq v huv
      rw [hvb]
      simp only [g, ↓reduceIte, hab.ne.symm]
      exact G.adjOrEq_refl b
    · by_cases hva : v = a
      · subst hva
        have hub : u = b := huniq u huv.symm
        rw [hub]
        simp only [g, ↓reduceIte, hab.ne.symm]
        exact G.adjOrEq_refl b
      · simp only [g, hua, hva, ↓reduceIte]
        exact adjOrEq_iff.mpr (Or.inl huv)
  have hfix : ∀ z ∈ treeLeaves G \ {a}, g z = z := fun z hz ↦ by
    have hza : z ≠ a := hz.2
    simp [g, hza]
  intro hfreeze
  have hga : g a = a := congrFun (hfreeze g hg_cont hfix) a
  simp only [g, ↓reduceIte] at hga
  exact hab.ne.symm hga

/-- On a nontrivial finite tree `G`, the leaf set `treeLeaves G` is a minimal freezing set for `G`.
-/
theorem isMinimalFreezingSet_treeLeaves_of_nontrivial {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.IsTree) :
    IsMinimalFreezingSet G (treeLeaves G) := by
  rw [isMinimalFreezingSet_iff_erase]
  refine ⟨fun f hf hfix ↦ funext fun x ↦ ?_, fun a ha ↦
    not_isFreezingSet_treeLeaves_sdiff_singleton ha⟩
  obtain ⟨y₀, hy₀, y₁, hy₁, hx_mem⟩ := exists_leaf_geodesic_through_vert hG x
  exact fixed_on_unique_shortest_walk hf (hfix y₀ hy₀) (hfix y₁ hy₁)
    (unique_shortest_walk_of_isTree hG) x hx_mem

/-- On every finite tree `G` (including the single-vertex tree where `treeLeaves G = ∅`),
`treeLeaves G` is a freezing set for `G`. -/
theorem isFreezingSet_treeLeaves {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTree) :
    IsFreezingSet G (treeLeaves G) := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · rw [treeLeaves_eq_empty_of_subsingleton G]
    exact (isFreezingSet_empty_iff_subsingleton G).mpr hsub
  · exact (isMinimalFreezingSet_treeLeaves_of_nontrivial hG).1

/-- On every finite tree `G`, `treeLeaves G` is a minimal freezing set for `G`. -/
theorem isMinimalFreezingSet_treeLeaves {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) : IsMinimalFreezingSet G (treeLeaves G) := by
  rw [isMinimalFreezingSet_iff_erase]
  exact ⟨isFreezingSet_treeLeaves hG, fun _ ha ↦ not_isFreezingSet_treeLeaves_sdiff_singleton ha⟩

/-- On a finite tree `G`, `treeLeaves G` is a nonempty minimal freezing set if and only if
`1 < Nat.card V`. -/
theorem treeLeaves_nonempty_and_isMinimalFreezingSet_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsTree) :
    ((treeLeaves G).Nonempty ∧ IsMinimalFreezingSet G (treeLeaves G)) ↔ 1 < Nat.card V := by
  constructor
  · rintro ⟨⟨a, ha⟩, _⟩
    obtain ⟨b, hab, _⟩ := mem_treeLeaves_iff_existsUnique_adj.mp ha
    have _ : Nontrivial V := ⟨⟨a, b, hab.ne⟩⟩
    exact Finite.one_lt_card
  · intro hcard
    have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp hcard
    obtain ⟨x⟩ := hG.connected.nonempty
    obtain ⟨y₀, hy₀, _, _, _⟩ := exists_leaf_geodesic_through_vert hG x
    exact ⟨⟨y₀, hy₀⟩, isMinimalFreezingSet_treeLeaves_of_nontrivial hG⟩

/-- On any finite tree `G`, the leaf set `treeLeaves G` is an `(m, m)`-limiting set for every
`m : ℕ`. -/
theorem isLimitingSet_treeLeaves {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    (m : ℕ) : IsLimitingSet G (treeLeaves G) m m := by
  intro f hf hfA x
  by_cases hfx : x = f x
  · rw [← hfx, dist_self]
    exact Nat.zero_le m
  · obtain ⟨y₀, hy₀, hd⟩ := exists_leaf_in_sector hG hfx
    have htri : G.dist y₀ (f x) ≤ G.dist y₀ (f y₀) + G.dist (f y₀) (f x) :=
      hG.connected.dist_triangle
    have hfy₀ : G.dist y₀ (f y₀) ≤ m := hfA y₀ hy₀
    have hlip : G.dist (f y₀) (f x) ≤ G.dist y₀ x :=
      IsDigitalContinuous.dist_le hG.connected hf y₀ x
    rw [SimpleGraph.dist_comm (u := f x) (v := x), SimpleGraph.dist_comm (u := x) (v := y₀),
      SimpleGraph.dist_comm (u := f x) (v := y₀)] at hd
    omega

/-- On any finite tree `G`, `treeLeaves G` is both a `(0, 0)`-limiting set and a `(1, 1)`-limiting
set. -/
theorem treeLeaves_isLimitingSet_zero_and_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) :
    IsLimitingSet G (treeLeaves G) 0 0 ∧ IsLimitingSet G (treeLeaves G) 1 1 :=
  ⟨isLimitingSet_treeLeaves hG 0, isLimitingSet_treeLeaves hG 1⟩

/-- On a finite tree `G`, the leaf set `treeLeaves G` is a minimal `(1, 1)`-limiting set if and
only if `Nat.card V ≠ 2`. -/
theorem isMinimalLimitingSet_treeLeaves_one_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) :
    IsMinimalLimitingSet G (treeLeaves G) 1 1 ↔ Nat.card V ≠ 2 := by
  let _ := Fintype.ofFinite V
  constructor
  · intro hmin hcard2
    have hfc2 : Fintype.card V = 2 := by rwa [← Nat.card_eq_fintype_card]
    have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x₀⟩ := hG.connected.nonempty
    obtain ⟨y₀, hy₀, _, _, _⟩ := exists_leaf_geodesic_through_vert hG x₀
    have hempty_lim : IsLimitingSet G ∅ 1 1 := by
      intro f _ _ x
      have hp := hG.uniquePath_isPath x (f x)
      have hnodup : (hG.uniquePath x (f x)).support.Nodup := hp.support_nodup
      have hlen_le : (hG.uniquePath x (f x)).support.length ≤ Fintype.card V :=
        hnodup.length_le_card
      rw [Walk.length_support, hG.uniquePath_length_eq_dist] at hlen_le
      omega
    exact hmin.2 ∅ (Set.empty_ssubset.mpr ⟨y₀, hy₀⟩) hempty_lim
  · intro hne2
    refine ⟨isLimitingSet_treeLeaves hG 1, fun A' hss hlim' ↦ ?_⟩
    have hcard_pos : 1 ≤ Nat.card V := by
      have _ := hG.connected.nonempty
      exact Nat.card_pos
    by_cases hle1 : Nat.card V ≤ 1
    · have _ : Subsingleton V :=
        Fintype.card_le_one_iff_subsingleton.mp (by rwa [← Nat.card_eq_fintype_card])
      rw [treeLeaves_eq_empty_of_subsingleton G] at hss
      exact hss.2 (Set.empty_subset A')
    · have hgt2 : 2 < Fintype.card V := by
        rw [← Nat.card_eq_fintype_card]
        omega
      obtain ⟨a, ha_leaf, ha_notA'⟩ := Set.exists_of_ssubset hss
      obtain ⟨b, hab, huniq_a⟩ := mem_treeLeaves_iff_existsUnique_adj.mp ha_leaf
      classical
      have hex_z : ∃ z : V, z ≠ a ∧ z ≠ b := by
        by_contra! hall
        have hsub_ab : (Finset.univ : Finset V) ⊆ {a, b} := fun z _ ↦ by
          by_cases hza : z = a
          · simp [hza]
          · simp [hall z hza]
        have hle_ab : Fintype.card V ≤ ({a, b} : Finset V).card := Finset.card_le_card hsub_ab
        have hpair : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨z, hza, hzb⟩ := hex_z
      let p := hG.uniquePath a z
      have hp_path : p.IsPath := hG.uniquePath_isPath a z
      have hp_len_ge2 : 2 ≤ p.length := by
        have hp_pos : 1 ≤ p.length := by
          rw [hG.uniquePath_length_eq_dist]
          exact hG.connected.pos_dist_of_ne hza.symm
        by_contra hlt2
        have hp1 : p.length = 1 := by omega
        have hadj_az : G.Adj a z := by
          rw [← dist_eq_one_iff_adj, ← hG.uniquePath_length_eq_dist]
          exact hp1
        exact hzb (huniq_a z hadj_az)
      let c : V := p.getVert 2
      have hb_eq : p.getVert 1 = b := by
        have hadj01 : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
        rw [Walk.getVert_zero] at hadj01
        exact huniq_a (p.getVert 1) hadj01
      have hbc : G.Adj b c := by
        have hadj12 : G.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (by omega)
        rwa [hb_eq] at hadj12
      have hca : c ≠ a := by
        intro hEq
        have hinj := hp_path.getVert_injOn (by omega : 2 ≤ p.length) (Nat.zero_le _)
          (hEq.trans p.getVert_zero.symm)
        omega
      have hd_ac : G.dist a c = 2 := by
        have hle2 : G.dist a c ≤ 2 := by
          let w2 : G.Walk a c := Walk.cons hab (Walk.cons hbc Walk.nil)
          exact (G.dist_le w2).trans_eq (by simp [w2])
        have hne0 : G.dist a c ≠ 0 := fun h0 ↦ hca (hG.connected.dist_eq_zero_iff.mp h0).symm
        have hne1 : G.dist a c ≠ 1 := fun h1 ↦
          hbc.ne.symm (huniq_a c (dist_eq_one_iff_adj.mp h1))
        omega
      let f : V → V := fun v ↦ if v = a then c else v
      have hf_cont : G.IsDigitalContinuous G f := by
        rw [isDigitalContinuous_iff_adjOrEq]
        intro u v huv
        by_cases hua : u = a
        · subst hua
          have hvb : v = b := huniq_a v huv
          subst hvb
          simp only [f, ↓reduceIte, hab.ne.symm]
          exact adjOrEq_iff.mpr (Or.inl hbc.symm)
        · by_cases hva : v = a
          · subst hva
            have hub : u = b := huniq_a u huv.symm
            subst hub
            simp only [f, ↓reduceIte, hab.ne.symm]
            exact adjOrEq_iff.mpr (Or.inl hbc)
          · simp only [f, hua, hva, ↓reduceIte]
            exact adjOrEq_iff.mpr (Or.inl huv)
      have hfA' : IsNMapOn G 1 A' f := fun v hv ↦ by
        have hva : v ≠ a := fun hEq ↦ ha_notA' (hEq ▸ hv)
        simp [f, hva]
      have hfa_le : G.dist a (f a) ≤ 1 := hlim' f hf_cont hfA' a
      simp only [f, ↓reduceIte, hd_ac] at hfa_le
      omega

/-- Concrete non-vacuity witness on `pathGraph 3`: `pathGraph 3` is a finite tree on `3 ≠ 2`
vertices whose leaf set `{0, 2}` is both a minimal freezing set and a minimal `(1, 1)`-limiting set.
-/
theorem pathGraph_three_treeLeaves_witness :
    (pathGraph 3).IsTree ∧
    treeLeaves (pathGraph 3) = ({0, 2} : Set (Fin 3)) ∧
    IsMinimalFreezingSet (pathGraph 3) ({0, 2} : Set (Fin 3)) ∧
    IsMinimalLimitingSet (pathGraph 3) ({0, 2} : Set (Fin 3)) 1 1 := by
  have htree : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  have hleaves : treeLeaves (pathGraph 3) = ({0, 2} : Set (Fin 3)) := by
    ext x
    rw [mem_treeLeaves_iff_existsUnique_adj]
    fin_cases x
    · simp only [Fin.zero_eta, Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
        iff_true]
      exact ⟨1, by simp [pathGraph_adj], fun y hy ↦ by fin_cases y <;> simp_all [pathGraph_adj]⟩
    · simp only [Fin.mk_one, Fin.isValue, Set.mem_insert_iff, one_ne_zero, Set.mem_singleton_iff,
        (by decide : (1 : Fin 3) ≠ 2), or_self, iff_false]
      rintro ⟨y, _, huniq⟩
      have h0 : (0 : Fin 3) = y := huniq 0 (by simp [pathGraph_adj])
      have h2 : (2 : Fin 3) = y := huniq 2 (by simp [pathGraph_adj])
      exact absurd (h0.trans h2.symm) (by decide)
    · simp only [Fin.reduceFinMk, Set.mem_insert_iff, (by decide : (2 : Fin 3) ≠ 0),
        Set.mem_singleton_iff, or_true, iff_true]
      exact ⟨1, by simp [pathGraph_adj], fun y hy ↦ by fin_cases y <;> simp_all [pathGraph_adj]⟩
  refine ⟨htree, hleaves, hleaves ▸ isMinimalFreezingSet_treeLeaves_of_nontrivial htree, ?_⟩
  rw [← hleaves, isMinimalLimitingSet_treeLeaves_one_iff htree]
  simp

/-- Concrete boundary witness on `pathGraph 2`: `treeLeaves (pathGraph 2)` is a minimal freezing set
and a `(1, 1)`-limiting set, yet fails to be a minimal `(1, 1)`-limiting set because
`Nat.card (Fin 2) = 2`. -/
theorem pathGraph_two_treeLeaves_not_minimal_one_witness :
    (pathGraph 2).IsTree ∧
    IsMinimalFreezingSet (pathGraph 2) (treeLeaves (pathGraph 2)) ∧
    IsLimitingSet (pathGraph 2) (treeLeaves (pathGraph 2)) 1 1 ∧
    ¬ IsMinimalLimitingSet (pathGraph 2) (treeLeaves (pathGraph 2)) 1 1 := by
  have htree : (pathGraph 2).IsTree := isTree_pathGraph_add_one 1
  refine ⟨htree, isMinimalFreezingSet_treeLeaves_of_nontrivial htree,
    isLimitingSet_treeLeaves htree 1, ?_⟩
  rw [isMinimalLimitingSet_treeLeaves_one_iff htree]
  simp

end FiniteTrees

/-! ### 2. Axis-Parallel Rectangles under $c_1$-Adjacency and Box Metric under $c_n$-Adjacency -/

section RectanglesAndBoxMetric

/-- Every $n$-dimensional generalized integer rectangle `R : GenIntRect n` under $c_1$-adjacency is
`(A, m, m)`-limited for its corner set `A = {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper}` and
every `m : ℕ`. -/
theorem isLimitingSet_rectCorners_cuOne {n : ℕ} (R : GenIntRect n) (m : ℕ) :
    IsLimitingSet ((cuAdjGraph n 1).induce R.toSet)
      {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper} m m := by
  let G₁ := (cuAdjGraph n 1).induce R.toSet
  have hconn : G₁.Connected := connected_cuOne_induce_genIntRect R
  intro f hf hfA x
  let mask : Fin n → Bool := fun j ↦ decide ((f x).1 j < x.1 j)
  let c : R.toSet := ⟨R.corner mask, R.corner_mem_toSet mask⟩
  have hc_mem : c.1 ∈ rectCorners R.lower R.upper :=
    rectCorners_eq_range_corner R ▸ ⟨mask, rfl⟩
  have hfc : intL1Dist c.1 (f c).1 ≤ m := by
    simpa only [G₁, dist_cuOne_induce_genIntRect] using hfA c hc_mem
  have hlip : intL1Dist (f x).1 (f c).1 ≤ intL1Dist x.1 c.1 := by
    simpa only [G₁, dist_cuOne_induce_genIntRect] using IsDigitalContinuous.dist_le hconn hf x c
  have htri : intL1Dist (f x).1 c.1 ≤ intL1Dist (f x).1 (f c).1 + intL1Dist (f c).1 c.1 :=
    intL1Dist_triangle (f x).1 (f c).1 c.1
  have hcoord : ∀ j : Fin n,
      |x.1 j - c.1 j| + |(f x).1 j - x.1 j| = |(f x).1 j - c.1 j| := fun j ↦ by
    have hxj := x.2 j
    change |x.1 j - R.corner mask j| + |(f x).1 j - x.1 j| = |(f x).1 j - R.corner mask j|
    rw [GenIntRect.corner_apply]
    by_cases hlt : (f x).1 j < x.1 j <;>
      simp only [mask, hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        ← Int.natCast_natAbs] <;> omega
  have hsum : (intL1Dist x.1 c.1 : ℤ) + (intL1Dist (f x).1 x.1 : ℤ) =
      (intL1Dist (f x).1 c.1 : ℤ) := by
    rw [natCast_intL1Dist, natCast_intL1Dist, natCast_intL1Dist, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hcoord j
  rw [intL1Dist_comm (f c).1 c.1] at htri
  rw [intL1Dist_comm (f x).1 x.1] at hsum
  change G₁.dist x (f x) ≤ m
  rw [dist_cuOne_induce_genIntRect]
  omega

/-- Planar specialization: every generalized 2D integer rectangle `R : GenIntRect 2` under
$c_1$-adjacency is `(A, m, m)`-limited for its corner set `A` and every `m : ℕ`. -/
theorem isLimitingSet_rectCorners_cuOne_dim_two (R : GenIntRect 2) (m : ℕ) :
    IsLimitingSet ((cuAdjGraph 2 1).induce R.toSet)
      {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper} m m :=
  isLimitingSet_rectCorners_cuOne R m

/-- On the planar digital rectangle $X = [0, j]_{\mathbb{Z}} \times [0, k]_{\mathbb{Z}}$
(`rect2DSet j k`) under $c_1$-adjacency, the four-corner set
$A = \{(0, 0), (0, k), (j, 0), (j, k)\}$ is an `(m, m)`-limiting set for every `m : ℕ`. -/
theorem rect2DCorners_isLimitingSet_cuOne (j k m : ℕ) :
    IsLimitingSet ((cuAdjGraph 2 1).induce (rect2DSet j k))
      {x : rect2DSet j k | (x.1 0 = 0 ∨ x.1 0 = (j : ℤ)) ∧ (x.1 1 = 0 ∨ x.1 1 = (k : ℤ))} m m := by
  let R : GenIntRect 2 :=
    ⟨0, fun i ↦ if i = 0 then (j : ℤ) else (k : ℤ), fun i ↦ by split_ifs <;> positivity⟩
  have hset : R.toSet = rect2DSet j k := by
    ext x
    change (∀ i : Fin 2, R.lower i ≤ x i ∧ x i ≤ R.upper i) ↔
      (0 ≤ x 0 ∧ x 0 ≤ (j : ℤ) ∧ 0 ≤ x 1 ∧ x 1 ≤ (k : ℤ))
    simp only [R, Pi.zero_apply]
    constructor
    · intro h
      exact ⟨(h 0).1, by simpa using (h 0).2, (h 1).1, by simpa using (h 1).2⟩
    · rintro ⟨hx0a, hx0b, hx1a, hx1b⟩ i
      fin_cases i <;> simp_all
  have hlim := isLimitingSet_rectCorners_cuOne R m
  have hcorners : {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper} =
      {x : R.toSet | (x.1 0 = 0 ∨ x.1 0 = (j : ℤ)) ∧ (x.1 1 = 0 ∨ x.1 1 = (k : ℤ))} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_rectCorners_iff, R, Pi.zero_apply]
    constructor
    · intro h
      exact ⟨by simpa using h 0, by simpa using h 1⟩
    · rintro ⟨h0, h1⟩ i
      fin_cases i <;> simp_all
  rw [hcorners] at hlim
  exact hset ▸ hlim

/-- On $X = [0, m]_{\mathbb{Z}} \times [0, n]_{\mathbb{Z}}$ (`rect2DSet m n`) with `1 ≤ m` and
`1 ≤ n`, if no pair of $c_1$-adjacent vertices in `digitalBoundary (rect2DSet m n)` both lie
outside `A`, then `A` is a `1`-cold set for `(X, c_2)`. -/
theorem rect2D_isColdSet_of_digitalBoundary_cuAdj_two {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Set (rect2DSet m n))
    (hno_adj : ∀ x y : rect2DSet m n,
      x.1 ∈ digitalBoundary (rect2DSet m n) →
      y.1 ∈ digitalBoundary (rect2DSet m n) →
      (cuAdjGraph 2 1).Adj x.1 y.1 → x ∈ A ∨ y ∈ A) :
    IsColdSet ((cuAdjGraph 2 2).induce (rect2DSet m n)) A := by
  let R : GenIntRect 2 :=
    ⟨0, fun i ↦ if i = 0 then (m : ℤ) else (n : ℤ), fun i ↦ by split_ifs <;> positivity⟩
  have hset : R.toSet = rect2DSet m n := by
    ext x
    change (∀ i : Fin 2, R.lower i ≤ x i ∧ x i ≤ R.upper i) ↔
      (0 ≤ x 0 ∧ x 0 ≤ (m : ℤ) ∧ 0 ≤ x 1 ∧ x 1 ≤ (n : ℤ))
    simp only [R, Pi.zero_apply]
    refine ⟨fun h ↦ ⟨(h 0).1, by simpa using (h 0).2, (h 1).1, by simpa using (h 1).2⟩, ?_⟩
    rintro ⟨hx0a, hx0b, hx1a, hx1b⟩ i
    fin_cases i <;> simp_all
  have hmem_bd : ∀ z : rect2DSet m n,
      (z.1 0 = 0 ∨ z.1 0 = (m : ℤ) ∨ z.1 1 = 0 ∨ z.1 1 = (n : ℤ)) →
      z.1 ∈ digitalBoundary (rect2DSet m n) := fun z hz ↦ by
    rw [congrArg digitalBoundary hset.symm, mem_digitalBoundary_genIntRect_iff]
    refine ⟨hset.symm ▸ z.2, ?_⟩
    rcases hz with h0 | hm0 | h1 | hn1
    · exact ⟨0, Or.inl h0⟩
    · exact ⟨0, Or.inr hm0⟩
    · exact ⟨1, Or.inl h1⟩
    · exact ⟨1, Or.inr hn1⟩
  exact rectBoundary_isColdSet_cuAdj_two hm hn A fun x y hx hy hadj ↦
    hno_adj x y (hmem_bd x hx) (hmem_bd y hy) hadj

private def boxStepToward (u v : ℤ) : ℤ :=
  if u < v then u + 1 else if v < u then u - 1 else u

private lemma boxStepToward_bounds {lo hi u v : ℤ} (hu : lo ≤ u ∧ u ≤ hi)
    (hv : lo ≤ v ∧ v ≤ hi) : lo ≤ boxStepToward u v ∧ boxStepToward u v ≤ hi := by
  dsimp only [boxStepToward]; split_ifs <;> omega

private lemma boxStepToward_diff_le (u v : ℤ) : (u - boxStepToward u v).natAbs ≤ 1 := by
  dsimp only [boxStepToward]; split_ifs <;> omega

private lemma boxStepToward_natAbs (u v : ℤ) :
    (boxStepToward u v - v).natAbs = (u - v).natAbs - 1 := by
  dsimp only [boxStepToward]; split_ifs <;> omega

private lemma exists_walk_cuTop_induce_genIntRect {n : ℕ} (R : GenIntRect n) :
    ∀ (k : ℕ) (u v : R.toSet), intLInfDist u.1 v.1 ≤ k →
      ∃ w : ((cuAdjGraph n n).induce R.toSet).Walk u v, w.length ≤ k
  | 0, u, v, hk => by
      have hEq : u = v := Subtype.ext (intLInfDist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk))
      subst hEq
      exact ⟨Walk.nil, le_rfl⟩
  | k + 1, u, v, hk => by
      by_cases h0 : u = v
      · subst h0
        exact ⟨Walk.nil, Nat.zero_le _⟩
      · have hne_uv : u.1 ≠ v.1 := fun h ↦ h0 (Subtype.ext h)
        obtain ⟨i₀, hi₀_ne⟩ : ∃ i : Fin n, u.1 i ≠ v.1 i := by
          by_contra! hall
          exact hne_uv (funext hall)
        have hn_pos : 0 < n := i₀.pos
        let nextVec : Fin n → ℤ := fun i ↦ boxStepToward (u.1 i) (v.1 i)
        have hmem : nextVec ∈ R.toSet := fun i ↦ boxStepToward_bounds (u.2 i) (v.2 i)
        let u' : R.toSet := ⟨nextVec, hmem⟩
        have hstep_adj : ((cuAdjGraph n n).induce R.toSet).Adj u u' := by
          rw [induce_adj, cuAdjGraph_eq_intStarGraph_of_le hn_pos le_rfl, intStarGraph_adj_iff]
          refine le_antisymm (intLInfDist_le_iff.mpr fun i ↦ boxStepToward_diff_le _ _) ?_
          have hdiff1 : (u.1 i₀ - nextVec i₀).natAbs = 1 := by
            dsimp only [nextVec, boxStepToward]; split_ifs <;> omega
          exact hdiff1 ▸ natAbs_le_intLInfNorm (u.1 - u'.1) i₀
        have hrem : intLInfDist u'.1 v.1 ≤ k := by
          rw [intLInfDist_le_iff]
          intro i
          have hle_i := (natAbs_le_intLInfNorm (u.1 - v.1) i).trans hk
          rw [Pi.sub_apply] at hle_i
          have hdec := boxStepToward_natAbs (u.1 i) (v.1 i)
          dsimp only [u', nextVec]
          omega
        obtain ⟨w', hw'⟩ := exists_walk_cuTop_induce_genIntRect R k u' v hrem
        exact ⟨Walk.cons hstep_adj w', Nat.succ_le_succ hw'⟩

/-- Every generalized integer rectangle `R : GenIntRect n` is connected under induced
$c_n$-adjacency. -/
theorem connected_cuTop_induce_genIntRect {n : ℕ} (R : GenIntRect n) :
    ((cuAdjGraph n n).induce R.toSet).Connected where
  preconnected u v :=
    let ⟨w, _⟩ := exists_walk_cuTop_induce_genIntRect R (intLInfDist u.1 v.1) u v le_rfl
    ⟨w⟩
  nonempty := ⟨⟨R.lower, R.lower_mem_toSet⟩⟩

/-- Shortest-path distance on `((cuAdjGraph n n).induce R.toSet)` coincides with the $\ell_\infty$
metric `intLInfDist`. -/
theorem dist_cuTop_induce_genIntRect {n : ℕ} (R : GenIntRect n) (x y : R.toSet) :
    ((cuAdjGraph n n).induce R.toSet).dist x y = intLInfDist x.1 y.1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := exists_walk_cuTop_induce_genIntRect R (intLInfDist x.1 y.1) x y le_rfl
    exact (((cuAdjGraph n n).induce R.toSet).dist_le w).trans hw
  · obtain ⟨w, hw⟩ := (connected_cuTop_induce_genIntRect R).exists_walk_length_eq_dist x y
    rw [← hw]
    clear hw
    induction w with
    | nil => simp
    | @cons a b c hadj w' ih =>
        have hn_pos : 0 < n := by
          by_contra hn0
          have h0 : n = 0 := Nat.eq_zero_of_not_pos hn0
          subst h0
          exact hadj.ne (Subtype.ext (Subsingleton.elim a.1 b.1))
        have hadj_star : intLInfDist a.1 b.1 = 1 := by
          rwa [induce_adj, cuAdjGraph_eq_intStarGraph_of_le hn_pos le_rfl,
            intStarGraph_adj_iff] at hadj
        calc
          intLInfDist a.1 c.1 ≤ intLInfDist a.1 b.1 + intLInfDist b.1 c.1 :=
            intLInfDist_triangle a.1 b.1 c.1
          _ ≤ 1 + w'.length := by rw [hadj_star]; omega
          _ = (Walk.cons hadj w').length := by simp [Nat.add_comm]

/-- On `((cuAdjGraph n n).induce R.toSet)`, reflexive adjacency `AdjOrEq` is equivalent to
`intLInfDist x.1 y.1 ≤ 1`. -/
theorem adjOrEq_cuTop_induce_genIntRect_iff {n : ℕ} {R : GenIntRect n} {x y : R.toSet} :
    ((cuAdjGraph n n).induce R.toSet).AdjOrEq x y ↔ intLInfDist x.1 y.1 ≤ 1 := by
  constructor
  · intro h
    rcases adjOrEq_iff.mp h with hadj | rfl
    · have hn_pos : 0 < n := by
        by_contra hn0
        have h0 : n = 0 := Nat.eq_zero_of_not_pos hn0
        subst h0
        exact hadj.ne (Subtype.ext (Subsingleton.elim x.1 y.1))
      rw [induce_adj, cuAdjGraph_eq_intStarGraph_of_le hn_pos le_rfl,
        intStarGraph_adj_iff] at hadj
      exact hadj.le
    · simp
  · intro hle
    by_cases hEq : x = y
    · exact adjOrEq_iff.mpr (Or.inr hEq)
    · have hne_val : x.1 ≠ y.1 := fun h ↦ hEq (Subtype.ext h)
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, x.1 i ≠ y.1 i := by
        by_contra! hall
        exact hne_val (funext hall)
      have hpos : 0 < intLInfDist x.1 y.1 :=
        Nat.pos_of_ne_zero fun hz ↦ hne_val (intLInfDist_eq_zero_iff.mp hz)
      refine adjOrEq_iff.mpr (Or.inl ?_)
      rw [induce_adj, cuAdjGraph_eq_intStarGraph_of_le i₀.pos le_rfl, intStarGraph_adj_iff]
      omega

private lemma isDigitalContinuous_cuTop_induce_of_coord_lip {n : ℕ} {R : GenIntRect n}
    {f : R.toSet → R.toSet}
    (hlip : ∀ x y : R.toSet, intLInfDist x.1 y.1 ≤ 1 →
      ∀ i : Fin n, ((f x).1 i - (f y).1 i).natAbs ≤ 1) :
    ((cuAdjGraph n n).induce R.toSet).IsDigitalContinuous
      ((cuAdjGraph n n).induce R.toSet) f := by
  rw [isDigitalContinuous_iff_adjOrEq]
  intro x y hadj
  have hxy : intLInfDist x.1 y.1 ≤ 1 :=
    adjOrEq_cuTop_induce_genIntRect_iff.mp (adjOrEq_iff.mpr (Or.inl hadj))
  exact adjOrEq_cuTop_induce_genIntRect_iff.mpr (intLInfDist_le_iff.mpr (hlip x y hxy))

end RectanglesAndBoxMetric

/-! ### 3. Digital $n$-Cubes under $c_n$-Adjacency: Counterexample and Sharp Repairs -/

section CnCubesAndRepairs

/-- Self-map on a generalized integer rectangle `R : GenIntRect n` (`i₀ ≠ i₁`,
`2 ≤ R.upper i₀ - R.lower i₀`, `m + 1 ≤ R.upper i₁ - R.lower i₁`) sending the non-corner edge point
with coordinate `R.lower i₀ + 1` in axis `i₀` by `m + 1` along axis `i₁` while moving all other
points by at most `m`. -/
def rectCornersCounterexampleMap {n : ℕ} (R : GenIntRect n) (i₀ i₁ : Fin n) (m : ℕ)
    (hside₀ : 2 ≤ R.upper i₀ - R.lower i₀)
    (hside₁ : (m + 1 : ℤ) ≤ R.upper i₁ - R.lower i₁) (x : R.toSet) : R.toSet :=
  ⟨fun i ↦
    if x.1 = fun j ↦ if j = i₀ then R.lower i₀ + 1 else R.lower j then
      if i = i₁ then R.lower i₁ + (m + 1 : ℤ)
      else if i = i₀ then R.lower i₀ + 1 else R.lower i
    else
      if i = i₁ then min (x.1 i₁ + (m : ℤ)) (R.upper i₁) else x.1 i,
    fun i ↦ by
      by_cases hxp : x.1 = fun j ↦ if j = i₀ then R.lower i₀ + 1 else R.lower j
      · simp only [hxp, ↓reduceIte]
        by_cases hi1 : i = i₁
        · subst hi1; simp only [↓reduceIte]; omega
        · by_cases hi0 : i = i₀
          · subst hi0; simp only [hi1, ↓reduceIte]; omega
          · simp only [hi1, hi0, ↓reduceIte]; exact ⟨le_rfl, R.le i⟩
      · simp only [hxp, ↓reduceIte]
        by_cases hi1 : i = i₁
        · subst hi1; have hxi := x.2 i; simp only [↓reduceIte]; omega
        · simp only [hi1, ↓reduceIte]; exact x.2 i⟩

private lemma rectCornersCounterexampleMap_val_apply {n : ℕ} (R : GenIntRect n) (i₀ i₁ : Fin n)
    (m : ℕ) (hside₀ : 2 ≤ R.upper i₀ - R.lower i₀)
    (hside₁ : (m + 1 : ℤ) ≤ R.upper i₁ - R.lower i₁) (x : R.toSet) (i : Fin n) :
    (rectCornersCounterexampleMap R i₀ i₁ m hside₀ hside₁ x).1 i =
      if x.1 = fun j ↦ if j = i₀ then R.lower i₀ + 1 else R.lower j then
        if i = i₁ then R.lower i₁ + (m + 1 : ℤ)
        else if i = i₀ then R.lower i₀ + 1 else R.lower i
      else
        if i = i₁ then min (x.1 i₁ + (m : ℤ)) (R.upper i₁) else x.1 i := rfl

private lemma rectCornersCounterexample_props {n : ℕ} (R : GenIntRect n) (i₀ i₁ : Fin n) (m : ℕ)
    (hi₀₁ : i₀ ≠ i₁) (hside₀ : 2 ≤ R.upper i₀ - R.lower i₀)
    (hside₁ : (m + 1 : ℤ) ≤ R.upper i₁ - R.lower i₁) :
    let G_n := (cuAdjGraph n n).induce R.toSet
    let A : Set R.toSet := {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper}
    let f := rectCornersCounterexampleMap R i₀ i₁ m hside₀ hside₁
    G_n.IsDigitalContinuous G_n f ∧ IsNMapOn G_n m A f ∧
      ∃ x₀ : R.toSet, G_n.dist x₀ (f x₀) = m + 1 := by
  intro G_n A f
  let p₀ : Fin n → ℤ := fun j ↦ if j = i₀ then R.lower i₀ + 1 else R.lower j
  have hp₀_def : (fun j ↦ if j = i₀ then R.lower i₀ + 1 else R.lower j) = p₀ := rfl
  have hp₀_i₁ : p₀ i₁ = R.lower i₁ := by simp [p₀, hi₀₁.symm]
  have hcont : G_n.IsDigitalContinuous G_n f := by
    refine isDigitalContinuous_cuTop_induce_of_coord_lip fun x y hxy i ↦ ?_
    have hci : (x.1 i - y.1 i).natAbs ≤ 1 := intLInfDist_le_iff.mp hxy i
    have hci₁ : (x.1 i₁ - y.1 i₁).natAbs ≤ 1 := intLInfDist_le_iff.mp hxy i₁
    have hx_i₁ := x.2 i₁
    have hy_i₁ := y.2 i₁
    dsimp only [f]
    rw [rectCornersCounterexampleMap_val_apply, rectCornersCounterexampleMap_val_apply, hp₀_def]
    by_cases hxp : x.1 = p₀ <;> by_cases hyp : y.1 = p₀
    · simp [hxp, hyp]
    · simp only [hxp, hyp, ↓reduceIte]
      by_cases hi1 : i = i₁
      · subst hi1
        rw [hxp, hp₀_i₁] at hci₁
        simp only [↓reduceIte]
        omega
      · simp only [hi1, ↓reduceIte]
        have hp₀_i : (if i = i₀ then R.lower i₀ + 1 else R.lower i) = p₀ i := rfl
        rw [hp₀_i, ← hxp]
        exact hci
    · simp only [hxp, hyp, ↓reduceIte]
      by_cases hi1 : i = i₁
      · subst hi1
        rw [hyp, hp₀_i₁] at hci₁
        simp only [↓reduceIte]
        omega
      · simp only [hi1, ↓reduceIte]
        have hp₀_i : (if i = i₀ then R.lower i₀ + 1 else R.lower i) = p₀ i := rfl
        rw [hp₀_i, ← hyp]
        exact hci
    · simp only [hxp, hyp, ↓reduceIte]
      by_cases hi1 : i = i₁
      · subst hi1
        simp only [↓reduceIte]
        omega
      · simp only [hi1, ↓reduceIte]
        exact hci
  have hfA : IsNMapOn G_n m A f := by
    intro c hc
    have hcp : c.1 ≠ p₀ := by
      intro hEq
      have h0 : c.1 i₀ = R.lower i₀ + 1 := by simp [hEq, p₀]
      rcases hc i₀ with hlow | hupp <;> omega
    dsimp only [G_n]
    rw [dist_cuTop_induce_genIntRect, intLInfDist_le_iff]
    intro i
    have hci₁ := c.2 i₁
    dsimp only [f]
    rw [rectCornersCounterexampleMap_val_apply, hp₀_def]
    simp only [hcp, ↓reduceIte]
    by_cases hi1 : i = i₁
    · subst hi1
      simp only [↓reduceIte]
      omega
    · simp [hi1]
  let x₀ : R.toSet := ⟨p₀, fun i ↦ by
    dsimp only [p₀]
    by_cases hi : i = i₀
    · subst hi; simp only [↓reduceIte]; omega
    · simp only [hi, ↓reduceIte]; exact ⟨le_rfl, R.le i⟩⟩
  have hdist_x₀ : G_n.dist x₀ (f x₀) = m + 1 := by
    dsimp only [G_n]
    rw [dist_cuTop_induce_genIntRect]
    have hx₀_val : x₀.1 = p₀ := rfl
    refine le_antisymm ?_ ?_
    · rw [intLInfDist_le_iff]
      intro i
      dsimp only [f]
      rw [rectCornersCounterexampleMap_val_apply, hp₀_def, hx₀_val]
      simp only [↓reduceIte]
      by_cases hi1 : i = i₁
      · subst hi1
        simp only [↓reduceIte, hp₀_i₁]
        omega
      · simp only [hi1, ↓reduceIte]
        have hp₀_i : (if i = i₀ then R.lower i₀ + 1 else R.lower i) = p₀ i := rfl
        rw [hp₀_i]
        simp
    · have hle := natAbs_le_intLInfNorm (x₀.1 - (f x₀).1) i₁
      rw [← intLInfDist_def] at hle
      have hval : (x₀.1 i₁ - (f x₀).1 i₁).natAbs = m + 1 := by
        dsimp only [f]
        rw [rectCornersCounterexampleMap_val_apply, hp₀_def, hx₀_val]
        simp only [↓reduceIte, hp₀_i₁]
        omega
      simpa only [Pi.sub_apply, hval] using hle
  exact ⟨hcont, hfA, x₀, hdist_x₀⟩

/-- Whenever `R : GenIntRect n` has two distinct coordinate axes `i₀ ≠ i₁` of side lengths at least
`2` and `m + 1`, its corner set is not `(m, m)`-limiting under $c_n$-adjacency. -/
theorem not_isLimitingSet_rectCorners_cuTop_of_sideLen {n : ℕ} (R : GenIntRect n)
    {i₀ i₁ : Fin n} {m : ℕ} (hi₀₁ : i₀ ≠ i₁) (hside₀ : 2 ≤ R.upper i₀ - R.lower i₀)
    (hside₁ : (m + 1 : ℤ) ≤ R.upper i₁ - R.lower i₁) :
    ¬ IsLimitingSet ((cuAdjGraph n n).induce R.toSet)
      {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper} m m := by
  obtain ⟨hcont, hfA, x₀, hdist⟩ := rectCornersCounterexample_props R i₀ i₁ m hi₀₁ hside₀ hside₁
  intro hlim
  have hle := hlim _ hcont hfA x₀
  omega

/-- The generalized integer hypercube $X = [0, m + 1]_{\mathbb{Z}}^n$ used to witness the failure
of corner `(m, m)`-limitation under $c_n$-adjacency for `2 ≤ n` and `1 ≤ m`. -/
def cnCubeCounterexampleRect (n m : ℕ) : GenIntRect n where
  lower := 0
  upper := fun _ ↦ (m + 1 : ℤ)
  le := fun _ ↦ by simp; omega

/-- Explicit $c_n$-continuous self-map on `[0, m + 1]_ℤ^n` (`2 ≤ n`, `1 ≤ m`) sending
`(1, 0, ..., 0)` to `(1, m + 1, 0, ..., 0)` and clamping coordinate `1` by `min(x₁ + m, m + 1)`
elsewhere. -/
def cnCubeCounterexampleMap {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (x : (cnCubeCounterexampleRect n m).toSet) : (cnCubeCounterexampleRect n m).toSet :=
  rectCornersCounterexampleMap (cnCubeCounterexampleRect n m)
    ⟨0, by omega⟩ ⟨1, by omega⟩ m
    (by simp [cnCubeCounterexampleRect]; omega)
    (by simp [cnCubeCounterexampleRect]) x

/-- `cnCubeCounterexampleMap` is digitally continuous on `([0, m + 1]_ℤ^n, c_n)`. -/
theorem cnCubeCounterexampleMap_isDigitalContinuous {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    let R := cnCubeCounterexampleRect n m
    let G_n := (cuAdjGraph n n).induce R.toSet
    G_n.IsDigitalContinuous G_n (cnCubeCounterexampleMap hn hm) := by
  intro R G_n
  exact (rectCornersCounterexample_props R
    ⟨0, by omega⟩ ⟨1, by omega⟩ m (fun h ↦ by have := congrArg Fin.val h; simp at this)
    (by simp [R, cnCubeCounterexampleRect]; omega)
    (by simp [R, cnCubeCounterexampleRect])).1

/-- Restricted to the corner set of `[0, m + 1]_ℤ^n`, `cnCubeCounterexampleMap` is an `m`-map. -/
theorem cnCubeCounterexampleMap_isNMapOn_corners {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    let R := cnCubeCounterexampleRect n m
    let G_n := (cuAdjGraph n n).induce R.toSet
    IsNMapOn G_n m {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper}
      (cnCubeCounterexampleMap hn hm) := by
  intro R G_n
  exact (rectCornersCounterexample_props R
    ⟨0, by omega⟩ ⟨1, by omega⟩ m (fun h ↦ by have := congrArg Fin.val h; simp at this)
    (by simp [R, cnCubeCounterexampleRect]; omega)
    (by simp [R, cnCubeCounterexampleRect])).2.1

/-- Globally on `([0, m + 1]_ℤ^n, c_n)`, `cnCubeCounterexampleMap` is not an `m`-map. -/
theorem cnCubeCounterexampleMap_not_isNMap {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    let R := cnCubeCounterexampleRect n m
    let G_n := (cuAdjGraph n n).induce R.toSet
    ¬ IsNMap G_n m (cnCubeCounterexampleMap hn hm) := by
  intro R G_n hmap
  obtain ⟨_, _, x₀, hdist⟩ := rectCornersCounterexample_props R
    ⟨0, by omega⟩ ⟨1, by omega⟩ m (fun h ↦ by have := congrArg Fin.val h; simp at this)
    (by simp [R, cnCubeCounterexampleRect]; omega)
    (by simp [R, cnCubeCounterexampleRect])
  have hle : G_n.dist x₀ (cnCubeCounterexampleMap hn hm x₀) ≤ m := hmap x₀
  change G_n.dist x₀ (cnCubeCounterexampleMap hn hm x₀) = m + 1 at hdist
  omega

/-- For every dimension `2 ≤ n` and every `1 ≤ m`, the hypercube `[0, m + 1]_ℤ^n` under
$c_n$-adjacency is not `(A, m, m)`-limited for its corner set `A`. -/
theorem not_isLimitingSet_cnCubeCorners {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    let R := cnCubeCounterexampleRect n m
    ¬ IsLimitingSet ((cuAdjGraph n n).induce R.toSet)
      {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper} m m :=
  fun hlim ↦ cnCubeCounterexampleMap_not_isNMap hn hm
    (hlim _ (cnCubeCounterexampleMap_isDigitalContinuous hn hm)
      (cnCubeCounterexampleMap_isNMapOn_corners hn hm))

/-- Sharp boundary repair: on every generalized integer rectangle `R : GenIntRect n` under
$c_n$-adjacency, the full digital boundary `{x : R.toSet | x.1 ∈ digitalBoundary R.toSet}` is an
`(m, m)`-limiting set for every `m : ℕ`. -/
theorem isLimitingSet_digitalBoundary_cuTop {n : ℕ} (R : GenIntRect n) (m : ℕ) :
    IsLimitingSet ((cuAdjGraph n n).induce R.toSet)
      {x : R.toSet | x.1 ∈ digitalBoundary R.toSet} m m := by
  let G_n := (cuAdjGraph n n).induce R.toSet
  have hconn : G_n.Connected := connected_cuTop_induce_genIntRect R
  intro f hf hfB x
  change G_n.dist x (f x) ≤ m
  rw [dist_cuTop_induce_genIntRect, intLInfDist_le_iff]
  intro i
  have hxi := x.2 i
  have hfxi := (f x).2 i
  let target : ℤ := if x.1 i ≤ (f x).1 i then R.lower i else R.upper i
  let b₀ : Fin n → ℤ := fun j ↦ if j = i then target else x.1 j
  have hbR : b₀ ∈ R.toSet := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp only [b₀, ↓reduceIte, target]; split_ifs <;> simp [R.le j]
    · simp [b₀, hj, x.2 j]
  let b : R.toSet := ⟨b₀, hbR⟩
  have hb_bd : b.1 ∈ digitalBoundary R.toSet := by
    refine mem_digitalBoundary_genIntRect_iff.mpr ⟨hbR, i, ?_⟩
    simp only [b, b₀, ↓reduceIte, target]
    split_ifs <;> simp
  have hfb : (target - (f b).1 i).natAbs ≤ m := by
    have hd : intLInfDist b.1 (f b).1 ≤ m := by
      simpa only [G_n, dist_cuTop_induce_genIntRect] using hfB b hb_bd
    simpa [b, b₀] using intLInfDist_le_iff.mp hd i
  have hxb : intLInfDist x.1 b.1 ≤ (x.1 i - target).natAbs := by
    rw [intLInfDist_le_iff]
    intro j
    by_cases hj : j = i
    · subst hj; simp [b, b₀]
    · simp [b, b₀, hj]
  have hlip : ((f x).1 i - (f b).1 i).natAbs ≤ (x.1 i - target).natAbs := by
    have hd : intLInfDist (f x).1 (f b).1 ≤ intLInfDist x.1 b.1 := by
      simpa only [G_n, dist_cuTop_induce_genIntRect] using
        IsDigitalContinuous.dist_le hconn hf x b
    exact (intLInfDist_le_iff.mp hd i).trans hxb
  dsimp only [target] at hfb hlip
  split_ifs at hfb hlip <;> omega

/-- Exact side-length characterization on `[0, L]_ℤ^n` (`2 ≤ n`, `1 ≤ m`): under $c_n$-adjacency,
the corner set is an `(m, m)`-limiting set if and only if `L ≤ m`. -/
theorem isLimitingSet_cubeCorners_cuTop_iff {n L m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    let R : GenIntRect n := ⟨0, fun _ ↦ (L : ℤ), fun _ ↦ Nat.cast_nonneg L⟩
    IsLimitingSet ((cuAdjGraph n n).induce R.toSet)
      {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper} m m ↔ L ≤ m := by
  intro R
  constructor
  · intro hlim
    by_contra hgt
    have hmL : (m + 1 : ℤ) ≤ (L : ℤ) := by omega
    have h2L : (2 : ℤ) ≤ (L : ℤ) := by omega
    exact not_isLimitingSet_rectCorners_cuTop_of_sideLen R
      (i₀ := ⟨0, by omega⟩) (i₁ := ⟨1, by omega⟩)
      (fun h ↦ by have := congrArg Fin.val h; simp at this)
      (by simpa [R] using h2L) (by simpa [R] using hmL) hlim
  · intro hLm f _ _ x
    rw [dist_cuTop_induce_genIntRect, intLInfDist_le_iff]
    intro i
    obtain ⟨hx0, hxL⟩ := x.2 i
    obtain ⟨hfx0, hfxL⟩ := (f x).2 i
    dsimp only [R, Pi.zero_apply] at hx0 hxL hfx0 hfxL
    omega

end CnCubesAndRepairs

/-! ### 4. Non-Dominating Boundary Subsets and Coldness / Freezing Thresholds -/

section BoundaryDominationAndColdness

private def boundaryInwardPushCoord {n : ℕ} (R : GenIntRect n) (b : R.toSet) (i₀ : Fin n)
    (z : R.toSet) : ℤ :=
  if b.1 i₀ = R.lower i₀ then
    if intLInfDist z.1 b.1 = 0 then R.lower i₀ + 2
    else if intLInfDist z.1 b.1 = 1 then R.lower i₀ + 1
    else z.1 i₀
  else
    if intLInfDist z.1 b.1 = 0 then R.upper i₀ - 2
    else if intLInfDist z.1 b.1 = 1 then R.upper i₀ - 1
    else z.1 i₀

/-- On any generalized integer rectangle `R : GenIntRect n` with `∀ i, 1 < R.upper i - R.lower i`,
if `A ⊆ Bd(R)` is not a dominating set of `(Bd(R), c_n)`, then `A` is not a cold set (`1`-cold set)
for `(R, c_n)`. -/
theorem not_isColdSet_of_not_isDominatingSet_digitalBoundary {n : ℕ} (R : GenIntRect n)
    (hside : ∀ i : Fin n, 1 < R.upper i - R.lower i)
    {A : Set R.toSet} (hA : A ⊆ {x : R.toSet | x.1 ∈ digitalBoundary R.toSet})
    (hnot_dom : ¬ (((cuAdjGraph n n).induce R.toSet).induce
      {x : R.toSet | x.1 ∈ digitalBoundary R.toSet}).IsDominatingSet
      {b : {x : R.toSet | x.1 ∈ digitalBoundary R.toSet} | b.1 ∈ A}) :
    ¬ IsColdSet ((cuAdjGraph n n).induce R.toSet) A := by
  let G_n := (cuAdjGraph n n).induce R.toSet
  let Bd : Set R.toSet := {x : R.toSet | x.1 ∈ digitalBoundary R.toSet}
  rw [SimpleGraph.isDominatingSet_iff] at hnot_dom
  push Not at hnot_dom
  obtain ⟨b, hb_notA, hb_noadj⟩ := hnot_dom
  have hsep : ∀ a ∈ A, 2 ≤ intLInfDist a.1 b.1 := by
    intro a ha
    have ha_bd : a ∈ Bd := hA ha
    have hab_ne : b.1 ≠ a := fun hEq ↦ hb_notA (by change b.1 ∈ A; rwa [hEq])
    have hnadj : ¬ G_n.Adj b.1 a := hb_noadj ⟨a, ha_bd⟩ ha
    have hnadjOrEq : ¬ G_n.AdjOrEq b.1 a := fun hor ↦
      (adjOrEq_iff.mp hor).elim hnadj hab_ne
    have hgt1 : ¬ (intLInfDist b.1 a.1 ≤ 1) :=
      fun hle ↦ hnadjOrEq (adjOrEq_cuTop_induce_genIntRect_iff.mpr hle)
    rw [intLInfDist_comm]
    omega
  obtain ⟨_, i₀, hi₀⟩ := mem_digitalBoundary_genIntRect_iff.mp b.2
  have hside_i₀ : 2 ≤ R.upper i₀ - R.lower i₀ := by have := hside i₀; omega
  let f : R.toSet → R.toSet := fun z ↦
    ⟨fun j ↦ if j = i₀ then boundaryInwardPushCoord R b.1 i₀ z else z.1 j, fun j ↦ by
      by_cases hj : j = i₀
      · subst hj
        have hzj := z.2 j
        simp only [↓reduceIte, boundaryInwardPushCoord]
        split_ifs <;> omega
      · simp only [hj, ↓reduceIte]
        exact z.2 j⟩
  have hf_cont : G_n.IsDigitalContinuous G_n f := by
    refine isDigitalContinuous_cuTop_induce_of_coord_lip fun x y hxy j ↦ ?_
    by_cases hj : j = i₀
    · subst hj
      have hxb_tri : intLInfDist x.1 b.1.1 ≤ intLInfDist x.1 y.1 + intLInfDist y.1 b.1.1 :=
        intLInfDist_triangle x.1 y.1 b.1.1
      have hyb_tri : intLInfDist y.1 b.1.1 ≤ intLInfDist y.1 x.1 + intLInfDist x.1 b.1.1 :=
        intLInfDist_triangle y.1 x.1 b.1.1
      rw [intLInfDist_comm y.1 x.1] at hyb_tri
      have hxy_j : (x.1 j - y.1 j).natAbs ≤ 1 := intLInfDist_le_iff.mp hxy j
      have hxb_j : (x.1 j - b.1.1 j).natAbs ≤ intLInfDist x.1 b.1.1 :=
        natAbs_le_intLInfNorm (x.1 - b.1.1) j
      have hyb_j : (y.1 j - b.1.1 j).natAbs ≤ intLInfDist y.1 b.1.1 :=
        natAbs_le_intLInfNorm (y.1 - b.1.1) j
      have hxj := x.2 j
      have hyj := y.2 j
      dsimp only [f, boundaryInwardPushCoord]
      simp only [↓reduceIte]
      rcases hi₀ with hbl | hbu
      · simp only [hbl, ↓reduceIte]
        rw [hbl] at hxb_j hyb_j
        split_ifs <;> omega
      · simp only [hbu]
        rw [hbu] at hxb_j hyb_j
        split_ifs <;> omega
    · simp only [f, hj, ↓reduceIte]
      exact intLInfDist_le_iff.mp hxy j
  have hfix : ∀ a ∈ A, f a = a := by
    intro a ha
    have hd2 : 2 ≤ intLInfDist a.1 b.1.1 := hsep a ha
    refine Subtype.ext (funext fun j ↦ ?_)
    by_cases hj : j = i₀
    · subst hj
      dsimp only [f, boundaryInwardPushCoord]
      simp only [↓reduceIte]
      split_ifs <;> omega
    · simp [f, hj]
  intro hcold
  have hle1 : G_n.dist b.1 (f b.1) ≤ 1 := hcold f hf_cont hfix b.1
  dsimp only [G_n] at hle1
  rw [dist_cuTop_induce_genIntRect] at hle1
  have hci₀ : (b.1.1 i₀ - (f b.1).1 i₀).natAbs ≤ 1 := intLInfDist_le_iff.mp hle1 i₀
  dsimp only [f, boundaryInwardPushCoord] at hci₀
  simp only [↓reduceIte, intLInfDist_self] at hci₀
  rcases hi₀ with hbl | hbu
  · simp only [hbl, ↓reduceIte] at hci₀
    omega
  · simp only [hbu] at hci₀
    split_ifs at hci₀ <;> omega

/-- Origin-anchored box formulation: on $X = \prod_{i=0}^{n-1} [0, m_i]_{\mathbb{Z}}$ with
`∀ i, 1 < mVec i`, any boundary subset `A ⊆ Bd(X)` that is not $c_n$-dominating in `Bd(X)` fails to
be a cold set for `(X, c_n)`. -/
theorem not_isColdSet_boxZero_of_not_isDominatingSet_digitalBoundary {n : ℕ} (mVec : Fin n → ℕ)
    (hm : ∀ i : Fin n, 1 < mVec i) :
    let R : GenIntRect n := ⟨0, fun i ↦ (mVec i : ℤ), fun _ ↦ Nat.cast_nonneg _⟩
    let G_n := (cuAdjGraph n n).induce R.toSet
    let Bd : Set R.toSet := {x : R.toSet | x.1 ∈ digitalBoundary R.toSet}
    ∀ {A : Set R.toSet}, A ⊆ Bd →
      ¬ (G_n.induce Bd).IsDominatingSet {b : Bd | b.1 ∈ A} →
      ¬ IsColdSet G_n A := by
  intro R G_n Bd A hA hnot_dom
  refine not_isColdSet_of_not_isDominatingSet_digitalBoundary R (fun i ↦ ?_) hA hnot_dom
  have hi := hm i
  dsimp only [R, Pi.zero_apply]
  omega

/-- Whenever every coordinate side length of `R : GenIntRect n` satisfies
`R.upper i - R.lower i ≤ 3`, the corner set of `R` is a `1`-cold set (`IsColdSet`) under
$c_n$-adjacency. -/
theorem isColdSet_rectCorners_cuTop_of_sideLen_le_three {n : ℕ} (R : GenIntRect n)
    (hside : ∀ i : Fin n, R.upper i - R.lower i ≤ 3) :
    IsColdSet ((cuAdjGraph n n).induce R.toSet)
      {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper} := by
  let G_n := (cuAdjGraph n n).induce R.toSet
  intro g hg hfix x
  let mask : Fin n → Bool := fun i ↦ decide (R.lower i + 2 ≤ x.1 i)
  let c : R.toSet := ⟨R.corner mask, R.corner_mem_toSet mask⟩
  have hc_mem : c.1 ∈ rectCorners R.lower R.upper :=
    rectCorners_eq_range_corner R ▸ ⟨mask, rfl⟩
  have hgc : g c = c := hfix c hc_mem
  have hxc : G_n.AdjOrEq x c := by
    rw [adjOrEq_cuTop_induce_genIntRect_iff, intLInfDist_le_iff]
    intro i
    have hxi := x.2 i
    have hsi := hside i
    change (x.1 i - R.corner mask i).natAbs ≤ 1
    rw [GenIntRect.corner_apply]
    by_cases hge : R.lower i + 2 ≤ x.1 i <;>
      simp only [mask, hge, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hgxc : G_n.AdjOrEq (g x) c := by
    rw [← hgc]
    rcases adjOrEq_iff.mp hxc with hadj | hEq
    · exact hg.adjOrEq hadj
    · rw [hEq]; exact G_n.adjOrEq_refl (g c)
  have hgxc_dist : intLInfDist (g x).1 c.1 ≤ 1 :=
    adjOrEq_cuTop_induce_genIntRect_iff.mp hgxc
  change G_n.dist x (g x) ≤ 1
  rw [dist_cuTop_induce_genIntRect, intLInfDist_le_iff]
  intro i
  have hxi := x.2 i
  have hgxi := (g x).2 i
  have hsi := hside i
  have hci : ((g x).1 i - R.corner mask i).natAbs ≤ 1 := intLInfDist_le_iff.mp hgxc_dist i
  rw [GenIntRect.corner_apply] at hci
  by_cases hge : R.lower i + 2 ≤ x.1 i <;>
    simp only [mask, hge, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hci <;>
    omega

/-- Counterexample to the `b_i - a_i > 2` coldness threshold: on $X = [0, 3]_{\mathbb{Z}}^n$
(`1 ≤ n`), every coordinate satisfies `R.upper i - R.lower i = 3 > 2`, yet the corner set is a
`1`-cold set (`IsColdSet`) and hence `(0, 1)`-limiting under $c_n$-adjacency. -/
theorem isColdSet_cubeThree_corners_cuTop {n : ℕ} (hn : 1 ≤ n) :
    let R : GenIntRect n := ⟨0, fun _ ↦ 3, fun _ ↦ by simp⟩
    let G_n := (cuAdjGraph n n).induce R.toSet
    let A : Set R.toSet := {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper}
    (∃ i : Fin n, 2 < R.upper i - R.lower i) ∧ IsColdSet G_n A ∧ IsLimitingSet G_n A 0 1 := by
  intro R G_n A
  have hcold : IsColdSet G_n A :=
    isColdSet_rectCorners_cuTop_of_sideLen_le_three R fun _ ↦ by simp [R]
  exact ⟨⟨⟨0, hn⟩, by simp [R]⟩, hcold,
    (isLimitingSet_zero_iff_isSColdSet (connected_cuTop_induce_genIntRect R)).mpr hcold⟩

/-- Sharpness witness for the minor-axis condition `1 < R.upper j - R.lower j`: on
$X = [0, 4]_{\mathbb{Z}} \times [0, 1]_{\mathbb{Z}}$, `R.upper 0 - R.lower 0 = 4 > 3`, yet the
four-corner set is still `1`-cold under $c_2$-adjacency because coordinate `0` is frozen on each
horizontal edge while coordinate `1` has length `1`. -/
theorem isColdSet_four_by_one_corners_cuTop :
    let R : GenIntRect 2 :=
      ⟨0, fun i ↦ if i = 0 then 4 else 1, fun i ↦ by split_ifs <;> simp⟩
    let G_2 := (cuAdjGraph 2 2).induce R.toSet
    let A : Set R.toSet := {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper}
    3 < R.upper 0 - R.lower 0 ∧ IsColdSet G_2 A := by
  intro R G_2 A
  refine ⟨by simp [R], fun g hg hfix x ↦ ?_⟩
  let I : GenIntRect 1 := ⟨0, fun _ ↦ 4, fun _ ↦ by simp⟩
  let emb (y0 : ℤ) (hy0 : 0 ≤ y0 ∧ y0 ≤ 1) (t : I.toSet) : R.toSet :=
    ⟨fun i ↦ if i = 0 then t.1 0 else y0, fun i ↦ by
      fin_cases i
      · simpa [R, I] using t.2 0
      · simpa [R] using hy0⟩
  have hfreeze_row : ∀ (y0 : ℤ) (hy0 : 0 ≤ y0 ∧ y0 ≤ 1) (t : I.toSet),
      (g (emb y0 hy0 t)).1 0 = t.1 0 := by
    intro y0 hy0
    let h : I.toSet → I.toSet := fun t ↦
      ⟨fun _ ↦ (g (emb y0 hy0 t)).1 0, fun _ ↦ by simpa [I, R] using (g (emb y0 hy0 t)).2 0⟩
    have hh_cont : ((cuAdjGraph 1 1).induce I.toSet).IsDigitalContinuous
        ((cuAdjGraph 1 1).induce I.toSet) h := by
      rw [isDigitalContinuous_iff_adjOrEq]
      intro u v huv
      have huv_1 : (u.1 0 - v.1 0).natAbs = 1 := by
        change (cuAdjGraph 1 1).Adj u.1 v.1 at huv
        rw [cuAdjGraph_one_eq_intLatticeGraph, intLatticeGraph_adj, Fin.sum_univ_one,
          ← Int.natCast_natAbs] at huv
        omega
      have hemb_adj : G_2.AdjOrEq (emb y0 hy0 u) (emb y0 hy0 v) := by
        rw [adjOrEq_cuTop_induce_genIntRect_iff, intLInfDist_le_iff]
        intro i
        fin_cases i <;> simp [emb, huv_1]
      have hg_adj : G_2.AdjOrEq (g (emb y0 hy0 u)) (g (emb y0 hy0 v)) := by
        rcases adjOrEq_iff.mp hemb_adj with hadj | hEq
        · exact hg.adjOrEq hadj
        · rw [hEq]; exact G_2.adjOrEq_refl _
      have hc0 := intLInfDist_le_iff.mp (adjOrEq_cuTop_induce_genIntRect_iff.mp hg_adj) 0
      by_cases hEq : h u = h v
      · exact adjOrEq_iff.mpr (Or.inr hEq)
      · refine adjOrEq_iff.mpr (Or.inl ?_)
        change (cuAdjGraph 1 1).Adj (h u).1 (h v).1
        rw [cuAdjGraph_one_eq_intLatticeGraph, intLatticeGraph_adj, Fin.sum_univ_one,
          ← Int.natCast_natAbs]
        have hne0 : (h u).1 0 ≠ (h v).1 0 :=
          fun h0 ↦ hEq (Subtype.ext (funext fun j ↦ Fin.eq_zero j ▸ h0))
        dsimp only [h] at hne0 ⊢
        omega
    have hh_fix : ∀ c ∈ {z : I.toSet | z.1 ∈ rectCorners I.lower I.upper}, h c = c := by
      intro c hc
      have hemb_c : (emb y0 hy0 c).1 ∈ rectCorners R.lower R.upper := by
        intro i
        fin_cases i
        · simpa [emb, R, I] using hc 0
        · simp only [emb, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, R, Pi.zero_apply]
          omega
      have hgc := hfix (emb y0 hy0 c) hemb_c
      refine Subtype.ext (funext fun j ↦ ?_)
      rw [Fin.eq_zero j]
      change (g (emb y0 hy0 c)).1 0 = c.1 0
      rw [hgc]
      rfl
    have h_id := isFreezingSet_rectCorners_cuOne I h hh_cont hh_fix
    intro t
    exact congrFun (congrArg Subtype.val (congrFun h_id t)) 0
  change G_2.dist x (g x) ≤ 1
  rw [dist_cuTop_induce_genIntRect, intLInfDist_le_iff]
  intro i
  have hx0 := x.2 0
  have hx1 := x.2 1
  have hgx1 := (g x).2 1
  dsimp only [R, Pi.zero_apply] at hx0 hx1 hgx1
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at hx0 hx1 hgx1
  let tx : I.toSet := ⟨fun _ ↦ x.1 0, fun _ ↦ hx0⟩
  have hemb_x : emb (x.1 1) hx1 tx = x := by
    refine Subtype.ext (funext fun j ↦ ?_)
    fin_cases j <;> rfl
  have hg0 : (g x).1 0 = x.1 0 := by
    rw [← hemb_x]
    exact hfreeze_row (x.1 1) hx1 tx
  fin_cases i
  · simp [hg0]
  · change (x.1 1 - (g x).1 1).natAbs ≤ 1
    omega

private lemma exists_ne_fin_of_two_le {n : ℕ} (hn : 2 ≤ n) (i₀ : Fin n) :
    ∃ j₁ : Fin n, j₁ ≠ i₀ := by
  refine ⟨if i₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, fun hEq ↦ ?_⟩
  have hval := congrArg Fin.val hEq
  split_ifs at hval <;> simp_all

/-- Sharp coldness failure for corners under $c_n$-adjacency: whenever `2 ≤ n`, every coordinate has
side length `1 < R.upper j - R.lower j`, and some coordinate `i` has side length
`3 < R.upper i - R.lower i` (`4 ≤ b_i - a_i`), the corner set of `R` is not a `1`-cold set for
`(R, c_n)`. -/
theorem not_isColdSet_rectCorners_of_ge_four {n : ℕ} (hn : 2 ≤ n) (R : GenIntRect n)
    (hside : ∀ j : Fin n, 1 < R.upper j - R.lower j)
    (hlarge : ∃ i : Fin n, 3 < R.upper i - R.lower i) :
    ¬ IsColdSet ((cuAdjGraph n n).induce R.toSet)
      {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper} := by
  obtain ⟨i₀, hi₀⟩ := hlarge
  obtain ⟨j₁, hj₁_ne⟩ := exists_ne_fin_of_two_le hn i₀
  have hA_sub : {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper} ⊆
      {x : R.toSet | x.1 ∈ digitalBoundary R.toSet} := fun c hc ↦
    mem_digitalBoundary_genIntRect_iff.mpr ⟨c.2, i₀, hc i₀⟩
  refine not_isColdSet_of_not_isDominatingSet_digitalBoundary R hside hA_sub ?_
  intro hdom
  let b₀ : Fin n → ℤ := fun j ↦ if j = i₀ then R.lower i₀ + 2 else R.lower j
  have hbR : b₀ ∈ R.toSet := fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; simp only [b₀, ↓reduceIte]; omega
    · simp only [b₀, hj, ↓reduceIte]; exact ⟨le_rfl, R.le j⟩
  let b : R.toSet := ⟨b₀, hbR⟩
  have hb_bd : b.1 ∈ digitalBoundary R.toSet :=
    mem_digitalBoundary_genIntRect_iff.mpr ⟨hbR, j₁, Or.inl (by simp [b, b₀, hj₁_ne])⟩
  have hb_notA : b.1 ∉ rectCorners R.lower R.upper := by
    intro hc
    have h0 : b.1 i₀ = R.lower i₀ + 2 := by simp [b, b₀]
    rcases hc i₀ with hlow | hupp <;> omega
  obtain ⟨a, ha_corner, hadj⟩ := hdom ⟨b, hb_bd⟩ hb_notA
  have hle1 : intLInfDist b.1 a.1.1 ≤ 1 :=
    adjOrEq_cuTop_induce_genIntRect_iff.mp (adjOrEq_iff.mpr (Or.inl hadj))
  have hci₀ : (b.1 i₀ - a.1.1 i₀).natAbs ≤ 1 := intLInfDist_le_iff.mp hle1 i₀
  have hb_i₀ : b.1 i₀ = R.lower i₀ + 2 := by simp [b, b₀]
  rw [hb_i₀] at hci₀
  rcases ha_corner i₀ with hal | hau <;> omega

/-- For any nondegenerate box `R : GenIntRect n` of dimension `2 ≤ n` having at least one side of
length `1 < R.upper i - R.lower i`, the corner set of `R` is not a freezing set under
$c_n$-adjacency. -/
theorem not_isFreezingSet_rectCorners_cuTop_of_sideLen_ge_two {n : ℕ} (hn : 2 ≤ n)
    (R : GenIntRect n) (hR : R.IsNondegen)
    (hlarge : ∃ i : Fin n, 1 < R.upper i - R.lower i) :
    ¬ IsFreezingSet ((cuAdjGraph n n).induce R.toSet)
      {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper} := by
  obtain ⟨i₀, hi₀⟩ := hlarge
  obtain ⟨j₁, hj₁_ne⟩ := exists_ne_fin_of_two_le hn i₀
  have hj₁_lt : R.lower j₁ < R.upper j₁ := hR j₁
  let p₀ : Fin n → ℤ := fun k ↦ if k = i₀ then R.lower i₀ + 1 else R.lower k
  let q₀ : Fin n → ℤ :=
    fun k ↦ if k = i₀ then R.lower i₀ + 1 else if k = j₁ then R.lower j₁ + 1 else R.lower k
  have hpR : p₀ ∈ R.toSet := fun k ↦ by
    by_cases hk : k = i₀
    · subst hk; simp only [p₀, ↓reduceIte]; omega
    · simp only [p₀, hk, ↓reduceIte]; exact ⟨le_rfl, R.le k⟩
  have hqR : q₀ ∈ R.toSet := fun k ↦ by
    by_cases hk0 : k = i₀
    · subst hk0; simp only [q₀, ↓reduceIte]; omega
    · by_cases hk1 : k = j₁
      · subst hk1; simp only [q₀, hk0, ↓reduceIte]; omega
      · simp only [q₀, hk0, hk1, ↓reduceIte]; exact ⟨le_rfl, R.le k⟩
  let p : R.toSet := ⟨p₀, hpR⟩
  let q : R.toSet := ⟨q₀, hqR⟩
  let g : R.toSet → R.toSet := fun x ↦ if x = p then q else x
  let G_n := (cuAdjGraph n n).induce R.toSet
  have hg_cont : G_n.IsDigitalContinuous G_n g := by
    refine isDigitalContinuous_cuTop_induce_of_coord_lip fun x y hxy k ↦ ?_
    have hck : (x.1 k - y.1 k).natAbs ≤ 1 := intLInfDist_le_iff.mp hxy k
    have hcj₁ : (x.1 j₁ - y.1 j₁).natAbs ≤ 1 := intLInfDist_le_iff.mp hxy j₁
    have hxj₁ := x.2 j₁
    have hyj₁ := y.2 j₁
    dsimp only [g]
    by_cases hxp : x = p <;> by_cases hyp : y = p
    · simp [hxp, hyp]
    · subst hxp
      simp only [↓reduceIte, hyp]
      by_cases hk0 : k = i₀
      · subst hk0; simpa [q, p, q₀, p₀] using hck
      · by_cases hk1 : k = j₁
        · subst hk1
          have hpj₁ : p.1 k = R.lower k := by simp [p, p₀, hk0]
          rw [hpj₁] at hcj₁
          simp only [q, q₀, hk0, ↓reduceIte]
          omega
        · simpa [q, p, q₀, p₀, hk0, hk1] using hck
    · subst hyp
      simp only [hxp, ↓reduceIte]
      by_cases hk0 : k = i₀
      · subst hk0; simpa [q, p, q₀, p₀] using hck
      · by_cases hk1 : k = j₁
        · subst hk1
          have hpj₁ : p.1 k = R.lower k := by simp [p, p₀, hk0]
          rw [hpj₁] at hcj₁
          simp only [q, q₀, hk0, ↓reduceIte]
          omega
        · simpa [q, p, q₀, p₀, hk0, hk1] using hck
    · simp only [hxp, hyp, ↓reduceIte]
      exact hck
  have hfix : ∀ c ∈ {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper}, g c = c := by
    intro c hc
    have hcp : c ≠ p := by
      intro hEq
      have h0 : c.1 i₀ = R.lower i₀ + 1 := by simp [hEq, p, p₀]
      rcases hc i₀ with hlow | hupp <;> omega
    simp [g, hcp]
  intro hfreeze
  have hgp : g p = p := congrFun (hfreeze g hg_cont hfix) p
  simp only [g, ↓reduceIte] at hgp
  have hj₁_eq := congrFun (congrArg Subtype.val hgp) j₁
  simp only [q, p, q₀, p₀, hj₁_ne, ↓reduceIte] at hj₁_eq
  omega

/-- Equivalently, for any nondegenerate box `R : GenIntRect n` of dimension `2 ≤ n` with some side
satisfying `1 < R.upper i - R.lower i`, `(R, c_n)` is not `(A, 0, 0)`-limited for its corner set
`A`, confirming that `m = 0` cannot be included in a $c_n$ corner-limitation theorem. -/
theorem not_isLimitingSet_zero_zero_rectCorners_cuTop_of_sideLen_ge_two {n : ℕ} (hn : 2 ≤ n)
    (R : GenIntRect n) (hR : R.IsNondegen)
    (hlarge : ∃ i : Fin n, 1 < R.upper i - R.lower i) :
    ¬ IsLimitingSet ((cuAdjGraph n n).induce R.toSet)
      {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper} 0 0 := by
  rw [isLimitingSet_zero_zero_iff (connected_cuTop_induce_genIntRect R), ← isFreezingSet_def]
  exact not_isFreezingSet_rectCorners_cuTop_of_sideLen_ge_two hn R hR hlarge

end BoundaryDominationAndColdness

end Papers.arxiv_2302_01383
