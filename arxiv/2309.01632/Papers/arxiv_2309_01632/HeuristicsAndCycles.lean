module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Hoppe, Michael T. Schaub,
   "Representing Edge Flows on Graphs via Sparse Cell Complexes", arXiv:2309.01632,
   https://arxiv.org/abs/2309.01632. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
public import CslibFrontier.DataStructure.DisjointSet.UnionFind
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2309_01632.Problem

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spanning-Tree Cycle Bases, Candidate Search Heuristics, and Time Complexity

This module formalizes Section 4 (`sec:approach`, `main.tex:269-307`), Section 5.2
(`main.tex:337-348`), the cycle-basis claims of Appendix B.1 (`main.tex:617-625`), Appendix C
(`alg:max-heuristic`, `alg:sim-heuristic`, `alg:find-tree`, `alg:build-tree`, `alg:eval-tree`,
`main.tex:748-833`), and Appendix E (`sec:time-complexity-appendix`, `main.tex:980-989`) of
Josef Hoppe and Michael T. Schaub, *Representing Edge Flows on Graphs via Sparse Cell Complexes*
(`arXiv:2309.01632`).

## Main definitions

- `Papers.arxiv_2309_01632.treePath`, `treeDepth`, `treeLCA`, `fundamentalCycle`,
  `flowPotential`, `fundamentalCycleComplex`: spanning-tree paths, depth, lowest common ancestor,
  fundamental cycles, flow potentials, and induced cycle-basis cell complex.
- `Papers.arxiv_2309_01632.CellComplex2.addCell`: greedy addition of one 2-cell.
- `Papers.arxiv_2309_01632.edgeTotalAbsFlow`, `maxSpanningTree`, `simEdgeDist`,
  `simEdgeDistUnoriented`, `simSpanningTree`: maximum-flow and similarity spanning trees via
  `Cslib.Algorithms.Lean.Kruskal.kruskalGraph`.
- `Papers.arxiv_2309_01632.mstCandidateSearchOps`, `simCandidateSearchOps`: worst-case
  operation counts for the maximum and similarity spanning tree heuristics.

## Main results

- `card_sdiff_edgeFinset_spanningTree`, `fundamentalCycleComplex_card_cells`: every spanning tree
  induces `|E(G)| - |V(G)| + 1` fundamental cycles (`main.tex:284`).
- `fundamentalCycle_length_eq_lca`: exact cycle length `d(u) + d(v) - 2 d(lca(u, v)) + 1`
  (`main.tex:987`), together with `algorithm5_cycleLength_off_by_one_witness` showing Algorithm 5
  (`main.tex:830`) omits `+ 1`.
- `inner_fundamentalCycle_boundaryVec`: exact flow-potential telescoping
  `⟪f, ∂₂(fundamentalCycle(u, v))⟫ = P(u) - P(v) + F(u, v)` (`main.tex:829, 985-986`).
- `fundamentalCycleComplex_curlSubspace_eq_ker`, `fundamentalCycleComplex_loss_eq_zero`: every
  spanning-tree fundamental cycle basis spans `ker(B₁)` and achieves zero loss (`main.tex:617-621`).
- `cellComplexLoss_addCell_le`, `exists_greedyStep_minimizer`: greedy monotonicity (`main.tex:273`).
- `maxSpanningTree_maximizes_flow`, `simSpanningTree_isMST`: optimality of the Kruskal-built
  maximum-flow and similarity spanning trees (`alg:max-heuristic`, `alg:sim-heuristic`).
- `mstCandidateSearchOps_le`, `mstCandidateSearchOps_connected_graph_le`,
  `simCandidateSearchOps_le`: `O(m log m)` and `O(k m log m)` bounds using
  `Cslib.DataStructure.DisjointSet.UnionFind.charge_le` (`main.tex:339-342, 983-988`).
-/

public section

namespace Papers.arxiv_2309_01632

open scoped BigOperators InnerProductSpace

section SpanningTreeCycleBasis

variable {V : Type*}

private theorem stepDart_edge_eq_sym2 {G : SimpleGraph V} (c : OrientedSimpleCycle G)
    (i : Fin c.verts.length) :
    (c.stepDart i).edge = s(c.verts[i], c.verts[c.nextIdx i]) := by
  change s((c.stepDart i).fst, (c.stepDart i).snd) = _
  rw [c.stepDart_fst, c.stepDart_snd]

/-- For any spanning tree `T ≤ G` of a finite graph `G`, the number of non-tree edges equals
`|E(G)| - |V(G)| + 1` (`main.tex:284`). -/
theorem card_sdiff_edgeFinset_spanningTree [Fintype V] [DecidableEq V]
    {G T : SimpleGraph V} [Fintype G.edgeSet] [Fintype T.edgeSet]
    (hTG : T ≤ G) (hT : T.IsTree) :
    (G.edgeFinset \ T.edgeFinset).card + Fintype.card V = G.edgeFinset.card + 1 := by
  have hsub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hTG he
  have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
  have htree := hT.card_edgeFinset
  omega

/-- The unique simple path between two vertices `u` and `v` in a tree `T`. -/
noncomputable def treePath {T : SimpleGraph V} (hT : T.IsTree) (u v : V) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

/-- `treePath hT u v` is a simple path. -/
theorem treePath_isPath {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    (treePath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

/-- Any simple path in `T` between `u` and `v` equals `treePath hT u v`. -/
theorem eq_treePath_of_isPath {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    {p : T.Walk u v} (hp : p.IsPath) :
    p = treePath hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

/-- The unique tree path from a vertex to itself is `Walk.nil`. -/
theorem treePath_self {T : SimpleGraph V} (hT : T.IsTree) (u : V) :
    treePath hT u u = SimpleGraph.Walk.nil :=
  (eq_treePath_of_isPath hT SimpleGraph.Walk.IsPath.nil).symm

/-- Reversing `treePath hT u v` yields `treePath hT v u`. -/
theorem treePath_reverse {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    (treePath hT u v).reverse = treePath hT v u :=
  eq_treePath_of_isPath hT (treePath_isPath hT u v).reverse

/-- Depth `d(v)` of vertex `v` in a tree `T` rooted at `r` (`main.tex:805, 987`). -/
noncomputable def treeDepth {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : ℕ :=
  (treePath hT r v).length

/-- The root has depth `0`. -/
theorem treeDepth_self {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    treeDepth hT r r = 0 := by
  simp [treeDepth, treePath_self]

/-- Splitting a tree path at an intermediate vertex `w` recovers the two sub-paths. -/
theorem treePath_split_of_mem_support {T : SimpleGraph V} (hT : T.IsTree)
    {a b w : V} (hw : w ∈ (treePath hT a b).support) :
    treePath hT a b = (treePath hT a w).append (treePath hT w b) := by
  classical
  have hp := treePath_isPath hT a b
  have htake : (treePath hT a b).takeUntil w hw = treePath hT a w :=
    eq_treePath_of_isPath hT (hp.takeUntil hw)
  have hdrop : (treePath hT a b).dropUntil w hw = treePath hT w b :=
    eq_treePath_of_isPath hT (hp.dropUntil hw)
  rw [← htake, ← hdrop, SimpleGraph.Walk.take_spec]

/-- If `w` lies on the path from `r` to `u`, then `d(u) = d(w) + length(treePath w u)`. -/
theorem treeDepth_eq_add_of_mem_support {T : SimpleGraph V} (hT : T.IsTree)
    {r u w : V} (hw : w ∈ (treePath hT r u).support) :
    treeDepth hT r u = treeDepth hT r w + (treePath hT w u).length := by
  unfold treeDepth
  conv_lhs => rw [treePath_split_of_mem_support hT hw]
  exact SimpleGraph.Walk.length_append _ _

/-- The common ancestors of `u` and `v` in tree `T` rooted at `r`. -/
noncomputable def commonAncestors {T : SimpleGraph V} [DecidableEq V] (hT : T.IsTree)
    (r u v : V) : Finset V :=
  (treePath hT r u).support.toFinset ∩ (treePath hT r v).support.toFinset

/-- The root `r` is always a common ancestor of `u` and `v`. -/
theorem root_mem_commonAncestors {T : SimpleGraph V} [DecidableEq V] (hT : T.IsTree)
    (r u v : V) :
    r ∈ commonAncestors hT r u v := by
  simp [commonAncestors]

/-- The lowest common ancestor `lca(u, v)` in tree `T` rooted at `r`: a common ancestor of
maximum depth (`main.tex:826, 987`). -/
noncomputable def treeLCA {T : SimpleGraph V} [DecidableEq V] (hT : T.IsTree)
    (r u v : V) : V :=
  ((commonAncestors hT r u v).exists_max_image (treeDepth hT r)
    ⟨r, root_mem_commonAncestors hT r u v⟩).choose

/-- `treeLCA hT r u v` is a common ancestor of `u` and `v`. -/
theorem treeLCA_mem_commonAncestors {T : SimpleGraph V} [DecidableEq V] (hT : T.IsTree)
    (r u v : V) :
    treeLCA hT r u v ∈ commonAncestors hT r u v :=
  ((commonAncestors hT r u v).exists_max_image (treeDepth hT r)
    ⟨r, root_mem_commonAncestors hT r u v⟩).choose_spec.1

/-- `treeLCA hT r u v` has maximum depth among all common ancestors of `u` and `v`. -/
theorem treeDepth_le_treeDepth_lca {T : SimpleGraph V} [DecidableEq V] (hT : T.IsTree)
    (r u v : V) {w : V} (hw : w ∈ commonAncestors hT r u v) :
    treeDepth hT r w ≤ treeDepth hT r (treeLCA hT r u v) :=
  ((commonAncestors hT r u v).exists_max_image (treeDepth hT r)
    ⟨r, root_mem_commonAncestors hT r u v⟩).choose_spec.2 w hw

private theorem walk_support_eq_cons {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    p.support = a :: p.support.tail := by
  cases p <;> rfl

private theorem walk_mem_support_append_right {G : SimpleGraph V} {a b c x : V}
    (p : G.Walk a b) (q : G.Walk b c) (hx : x ∈ q.support) :
    x ∈ (p.append q).support := by
  rw [SimpleGraph.Walk.support_append]
  rw [walk_support_eq_cons q, List.mem_cons] at hx
  rcases hx with rfl | htail
  · exact List.mem_append_left _ p.end_mem_support
  · exact List.mem_append_right _ htail

/-- The unique tree path from `u` to `v` factors through `l = treeLCA hT r u v` as
`(treePath l u).reverse.append (treePath l v)`. -/
theorem treePath_eq_reverse_append_lca {T : SimpleGraph V} [DecidableEq V] (hT : T.IsTree)
    (r u v : V) :
    treePath hT u v =
      (treePath hT (treeLCA hT r u v) u).reverse.append (treePath hT (treeLCA hT r u v) v) := by
  set l := treeLCA hT r u v
  have hl_mem := treeLCA_mem_commonAncestors hT r u v
  have hlu : l ∈ (treePath hT r u).support := by
    simpa [commonAncestors] using (Finset.mem_inter.mp hl_mem).1
  have hlv : l ∈ (treePath hT r v).support := by
    simpa [commonAncestors] using (Finset.mem_inter.mp hl_mem).2
  have hpu : treePath hT r u = (treePath hT r l).append (treePath hT l u) :=
    treePath_split_of_mem_support hT hlu
  have hpv : treePath hT r v = (treePath hT r l).append (treePath hT l v) :=
    treePath_split_of_mem_support hT hlv
  have hdisj : ∀ x : V, x ∈ (treePath hT l u).support → x ∈ (treePath hT l v).support → x = l := by
    intro x hxu hxv
    have hxu' : x ∈ (treePath hT r u).support := by
      rw [hpu]
      exact walk_mem_support_append_right _ _ hxu
    have hxv' : x ∈ (treePath hT r v).support := by
      rw [hpv]
      exact walk_mem_support_append_right _ _ hxv
    have hca : x ∈ commonAncestors hT r u v := by
      simp [commonAncestors, hxu', hxv']
    have hmax : treeDepth hT r x ≤ treeDepth hT r l := treeDepth_le_treeDepth_lca hT r u v hca
    have hlu_split : treePath hT l u = (treePath hT l x).append (treePath hT x u) :=
      treePath_split_of_mem_support hT hxu
    have hru_split : treePath hT r u =
        ((treePath hT r l).append (treePath hT l x)).append (treePath hT x u) := by
      rw [hpu, hlu_split, SimpleGraph.Walk.append_assoc]
    have hwalk : ((treePath hT r l).append (treePath hT l x)).IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have hnd := (treePath_isPath hT r u).support_nodup
      rw [hru_split, SimpleGraph.Walk.support_append] at hnd
      exact List.Nodup.of_append_left hnd
    have hrx : treePath hT r x = (treePath hT r l).append (treePath hT l x) :=
      (eq_treePath_of_isPath hT hwalk).symm
    have hdx : treeDepth hT r x = treeDepth hT r l + (treePath hT l x).length := by
      unfold treeDepth
      rw [hrx, SimpleGraph.Walk.length_append]
    have hlen0 : (treePath hT l x).length = 0 := by omega
    exact (SimpleGraph.Walk.length_eq_zero_iff.mp hlen0).eq.symm
  symm
  refine eq_treePath_of_isPath hT ?_
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
  have h2 : (treePath hT l v).support.Nodup := (treePath_isPath hT l v).support_nodup
  refine ⟨(treePath_isPath hT l u).reverse.support_nodup, h2.tail, ?_⟩
  intro a ha b hb hab
  subst hab
  have ha' : a ∈ (treePath hT l u).support := by
    simpa [SimpleGraph.Walk.support_reverse] using ha
  have hb' : a ∈ (treePath hT l v).support := List.mem_of_mem_tail hb
  have hal : a = l := hdisj a ha' hb'
  subst hal
  have hhead : (treePath hT l v).support = l :: (treePath hT l v).support.tail :=
    walk_support_eq_cons (treePath hT l v)
  rw [hhead, List.nodup_cons] at h2
  exact h2.1 hb

/-- Tree distance equals `d(u) + d(v) - 2 d(lca(u, v))`. -/
theorem treePath_length_eq_lca {T : SimpleGraph V} [DecidableEq V] (hT : T.IsTree)
    (r u v : V) :
    (treePath hT u v).length =
      treeDepth hT r u + treeDepth hT r v - 2 * treeDepth hT r (treeLCA hT r u v) := by
  set l := treeLCA hT r u v
  have hl_mem := treeLCA_mem_commonAncestors hT r u v
  have hlu : l ∈ (treePath hT r u).support := by
    simpa [commonAncestors] using (Finset.mem_inter.mp hl_mem).1
  have hlv : l ∈ (treePath hT r v).support := by
    simpa [commonAncestors] using (Finset.mem_inter.mp hl_mem).2
  have hdu := treeDepth_eq_add_of_mem_support hT hlu
  have hdv := treeDepth_eq_add_of_mem_support hT hlv
  have hlen : (treePath hT u v).length = (treePath hT l u).length + (treePath hT l v).length := by
    conv_lhs => rw [treePath_eq_reverse_append_lca hT r u v]
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
  omega

/-- The fundamental cycle induced by a non-tree edge `(u, v) ∈ E(G) \ E(T)`: it traverses the
unique tree path from `v` to `u` in `T` and closes with the non-tree edge `u → v`
(`main.tex:288, 986-987`). -/
noncomputable def fundamentalCycle {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {u v : V} (huv : G.Adj u v) (hnotT : ¬ T.Adj u v) : OrientedSimpleCycle G where
  verts := (treePath hT v u).support
  length_ge_three := by
    rw [SimpleGraph.Walk.length_support]
    have hne : v ≠ u := (G.ne_of_adj huv).symm
    have hpos : 1 ≤ (treePath hT v u).length := by
      by_contra h0
      have hlen0 : (treePath hT v u).length = 0 := by omega
      exact hne (SimpleGraph.Walk.length_eq_zero_iff.mp hlen0).eq
    have hne1 : (treePath hT v u).length ≠ 1 := by
      intro h1
      have hadj : T.Adj v u := SimpleGraph.Walk.adj_of_length_eq_one h1
      exact hnotT hadj.symm
    omega
  nodup := (treePath_isPath hT v u).support_nodup
  adj_cycle i := by
    let p := treePath hT v u
    have hlen : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
    have hi : i.val < p.length + 1 := by simpa [p, hlen] using i.isLt
    by_cases hlast : i.val = p.length
    · have hmod : (i.val + 1) % p.support.length = 0 := by
        rw [hlast, hlen, Nat.mod_self]
      have h1 : p.support[i.val]'(by omega) = u := by
        have := SimpleGraph.Walk.getVert_eq_support_getElem p (show i.val ≤ p.length by omega)
        rw [← this, hlast, SimpleGraph.Walk.getVert_length]
      have h2 : p.support[(i.val + 1) % p.support.length]'(Nat.mod_lt _ (by omega)) = v := by
        simp only [hmod]
        have := SimpleGraph.Walk.getVert_eq_support_getElem p (Nat.zero_le p.length)
        rw [← this, SimpleGraph.Walk.getVert_zero]
      change G.Adj (p.support[i.val]'(by omega))
        (p.support[(i.val + 1) % p.support.length]'(Nat.mod_lt _ (by omega)))
      rw [h1, h2]
      exact huv
    · have hilt : i.val < p.length := by omega
      have hmod : (i.val + 1) % p.support.length = i.val + 1 :=
        Nat.mod_eq_of_lt (by omega)
      have h1 : p.support[i.val]'(by omega) = p.getVert i.val :=
        (SimpleGraph.Walk.getVert_eq_support_getElem p (le_of_lt hilt)).symm
      have h2 : p.support[(i.val + 1) % p.support.length]'(Nat.mod_lt _ (by omega)) =
          p.getVert (i.val + 1) := by
        simp only [hmod]
        exact (SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)).symm
      change G.Adj (p.support[i.val]'(by omega))
        (p.support[(i.val + 1) % p.support.length]'(Nat.mod_lt _ (by omega)))
      rw [h1, h2]
      exact hTG (p.adj_getVert_succ hilt)

/-- Exact length formula for the fundamental cycle induced by non-tree edge `(u, v)`
(Appendix E, `main.tex:987`): `l = d(u) + d(v) - 2 d(lca(u, v)) + 1`. -/
theorem fundamentalCycle_length_eq_lca [DecidableEq V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) (r : V) {u v : V} (huv : G.Adj u v) (hnotT : ¬ T.Adj u v) :
    (fundamentalCycle hTG hT huv hnotT).verts.length =
      treeDepth hT r u + treeDepth hT r v - 2 * treeDepth hT r (treeLCA hT r u v) + 1 := by
  change (treePath hT v u).support.length = _
  rw [SimpleGraph.Walk.length_support, ← treePath_reverse hT u v,
    SimpleGraph.Walk.length_reverse, treePath_length_eq_lca hT r u v]

/-- Directed edge flow along an adjacent vertex pair `(a, b)` relative to reference
orientation `O`. -/
noncomputable def directedFlow {G : SimpleGraph V} (O : EdgeOrientation G)
    (f : EuclideanSpace ℝ G.edgeSet) (a b : V) (hab : G.Adj a b) : ℝ := by
  classical
  exact if O.dart ⟨s(a, b), hab⟩ = ⟨(a, b), hab⟩ then f ⟨s(a, b), hab⟩ else -f ⟨s(a, b), hab⟩

/-- Reversing the direction of an edge negates its directed flow. -/
theorem directedFlow_symm {G : SimpleGraph V} (O : EdgeOrientation G)
    (f : EuclideanSpace ℝ G.edgeSet) {a b : V} (hab : G.Adj a b) :
    directedFlow O f b a hab.symm = -directedFlow O f a b hab := by
  classical
  have hedge : (⟨s(b, a), hab.symm⟩ : G.edgeSet) = ⟨s(a, b), hab⟩ :=
    Subtype.ext Sym2.eq_swap
  have h1 : (⟨(a, b), hab⟩ : G.Dart) = O.dart ⟨s(a, b), hab⟩ ∨
      (⟨(a, b), hab⟩ : G.Dart) = (O.dart ⟨s(a, b), hab⟩).symm :=
    O.eq_or_eq_symm ⟨(a, b), hab⟩ ⟨s(a, b), hab⟩ rfl
  unfold directedFlow
  rw [hedge]
  rcases h1 with hd | hd
  · have hne : (⟨(a, b), hab⟩ : G.Dart) ≠ ⟨(b, a), hab.symm⟩ := dart_ne_symm ⟨(a, b), hab⟩
    simp only [← hd, hne, ↓reduceIte]
  · have hsym : O.dart ⟨s(a, b), hab⟩ = ⟨(b, a), hab.symm⟩ := by
      have := congrArg SimpleGraph.Dart.symm hd
      simpa using this.symm
    have hne : (⟨(b, a), hab.symm⟩ : G.Dart) ≠ ⟨(a, b), hab⟩ :=
      dart_ne_symm ⟨(b, a), hab.symm⟩
    simp only [hsym, hne, ↓reduceIte, neg_neg]

/-- Signed flow summed along a graph walk `p` in `G`. -/
noncomputable def walkFlow {G : SimpleGraph V} (O : EdgeOrientation G)
    (f : EuclideanSpace ℝ G.edgeSet) : ∀ {a b : V}, G.Walk a b → ℝ
  | _, _, .nil => 0
  | _, _, .cons h p => directedFlow O f _ _ h + walkFlow O f p

/-- `walkFlow` is additive under walk concatenation. -/
theorem walkFlow_append {G : SimpleGraph V} (O : EdgeOrientation G)
    (f : EuclideanSpace ℝ G.edgeSet) {a b c : V} (p : G.Walk a b) (q : G.Walk b c) :
    walkFlow O f (p.append q) = walkFlow O f p + walkFlow O f q := by
  induction p with
  | nil => simp [walkFlow]
  | cons h p ih =>
    simp [walkFlow, ih, add_assoc]

/-- `walkFlow` negates under walk reversal. -/
theorem walkFlow_reverse {G : SimpleGraph V} (O : EdgeOrientation G)
    (f : EuclideanSpace ℝ G.edgeSet) {a b : V} (p : G.Walk a b) :
    walkFlow O f p.reverse = -walkFlow O f p := by
  induction p with
  | nil => simp [walkFlow]
  | cons h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkFlow_append, ih]
    simp only [walkFlow, add_zero, directedFlow_symm O f h]
    ring

private theorem walkFlow_eq_sum {G : SimpleGraph V} (O : EdgeOrientation G)
    (f : EuclideanSpace ℝ G.edgeSet) {a b : V} (p : G.Walk a b) :
    walkFlow O f p = ∑ i : Fin p.length,
      directedFlow O f (p.getVert i.val) (p.getVert (i.val + 1)) (p.adj_getVert_succ i.isLt) := by
  induction p with
  | nil =>
    rw [walkFlow]
    symm
    exact Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by simp)
  | cons h p ih =>
    rw [walkFlow, ih]
    let eC : Fin (p.length + 1) ≃ Fin (SimpleGraph.Walk.cons h p).length :=
      finCongr (SimpleGraph.Walk.length_cons h p).symm
    rw [← Equiv.sum_comp eC, Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ ↦ ?_)
    · have h0 : (eC 0).val = 0 := rfl
      simp only [h0, SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
    · have hs : (eC i.succ).val = i.val + 1 := rfl
      simp only [hs, SimpleGraph.Walk.getVert_cons_succ]

/-- The inner product `⟪f, ∂₂(c)⟫` equals the circulation of `f` around the darts of `c`. -/
theorem inner_boundaryVec_eq_sum_directedFlow {G : SimpleGraph V} [Fintype G.edgeSet]
    (O : EdgeOrientation G) (c : OrientedSimpleCycle G) (f : EuclideanSpace ℝ G.edgeSet) :
    ⟪f, c.boundaryVec O⟫_ℝ =
      ∑ i : Fin c.verts.length,
        directedFlow O f (c.stepDart i).fst (c.stepDart i).snd (c.stepDart i).adj := by
  classical
  rw [PiLp.inner_apply]
  have hterm : ∀ e : G.edgeSet, c.boundaryVec O e * f e =
      ∑ i : Fin c.verts.length,
        if c.stepEdge i = e then
          directedFlow O f (c.stepDart i).fst (c.stepDart i).snd (c.stepDart i).adj
        else 0 := by
    intro e
    by_cases hex : ∃ i : Fin c.verts.length, c.stepEdge i = e
    · obtain ⟨i, hi⟩ := hex
      rw [Finset.sum_eq_single i]
      · simp only [hi, ↓reduceIte]
        have hedge : (⟨s((c.stepDart i).fst, (c.stepDart i).snd), (c.stepDart i).adj⟩ :
            G.edgeSet) = e := hi
        have hdart_eta : (⟨((c.stepDart i).fst, (c.stepDart i).snd), (c.stepDart i).adj⟩ :
            G.Dart) = c.stepDart i := rfl
        rcases O.eq_or_eq_symm (c.stepDart i) e (congrArg Subtype.val hi) with hd | hd
        · rw [c.boundaryVec_apply_of_stepDart_eq O hd, one_mul]
          unfold directedFlow
          rw [hedge, hdart_eta]
          simp only [hd.symm, ↓reduceIte]
        · rw [c.boundaryVec_apply_of_stepDart_symm O hd, neg_one_mul]
          unfold directedFlow
          rw [hedge, hdart_eta]
          have hcond : O.dart e ≠ c.stepDart i := by
            rw [hd]
            exact dart_ne_symm (O.dart e)
          simp only [hcond, ↓reduceIte]
      · intro j _ hj
        have hne : c.stepEdge j ≠ e := fun heq ↦ hj (c.stepEdge_injective (heq.trans hi.symm))
        simp [hne]
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    · push Not at hex
      rw [c.boundaryVec_apply_of_not_mem O hex, zero_mul]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [hex i]
  calc ∑ e : G.edgeSet, ⟪f e, c.boundaryVec O e⟫_ℝ
      = ∑ e : G.edgeSet, c.boundaryVec O e * f e := by
        refine Finset.sum_congr rfl fun e _ ↦ by simp [mul_comm]
    _ = ∑ e : G.edgeSet, ∑ i : Fin c.verts.length,
          if c.stepEdge i = e then
            directedFlow O f (c.stepDart i).fst (c.stepDart i).snd (c.stepDart i).adj
          else 0 := Finset.sum_congr rfl fun e _ ↦ hterm e
    _ = ∑ i : Fin c.verts.length, ∑ e : G.edgeSet,
          if c.stepEdge i = e then
            directedFlow O f (c.stepDart i).fst (c.stepDart i).snd (c.stepDart i).adj
          else 0 := Finset.sum_comm
    _ = ∑ i : Fin c.verts.length,
          directedFlow O f (c.stepDart i).fst (c.stepDart i).snd (c.stepDart i).adj := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single (c.stepEdge i)]
        · simp
        · intro e _ hne
          simp [hne.symm]
        · intro h
          exact absurd (Finset.mem_univ _) h

/-- Flow potential `P(v)` at vertex `v` relative to root `r` in spanning tree `T`: the signed sum
of edge flows along the unique tree path from `r` to `v` (`alg:build-tree`, `main.tex:805, 985`). -/
noncomputable def flowPotential {G T : SimpleGraph V} (O : EdgeOrientation G)
    (hTG : T ≤ G) (hT : T.IsTree) (r : V) (f : EuclideanSpace ℝ G.edgeSet) (v : V) : ℝ :=
  walkFlow O f ((treePath hT r v).mapLe hTG)

/-- The flow potential at the root is `0` (`alg:build-tree`, `main.tex:810`). -/
theorem flowPotential_root {G T : SimpleGraph V} (O : EdgeOrientation G)
    (hTG : T ≤ G) (hT : T.IsTree) (r : V) (f : EuclideanSpace ℝ G.edgeSet) :
    flowPotential O hTG hT r f r = 0 := by
  simp [flowPotential, treePath_self, walkFlow]

/-- Exact flow-potential telescoping along any fundamental cycle (`alg:eval-tree`,
`main.tex:829, 985-986`):
`⟪f, ∂₂(fundamentalCycle(u, v))⟫ = P(u) - P(v) + F(u, v)`. -/
theorem inner_fundamentalCycle_boundaryVec {G T : SimpleGraph V}
    [Fintype G.edgeSet] (O : EdgeOrientation G) (hTG : T ≤ G) (hT : T.IsTree) (r : V)
    (f : EuclideanSpace ℝ G.edgeSet) {u v : V} (huv : G.Adj u v) (hnotT : ¬ T.Adj u v) :
    ⟪f, (fundamentalCycle hTG hT huv hnotT).boundaryVec O⟫_ℝ =
      flowPotential O hTG hT r f u - flowPotential O hTG hT r f v + directedFlow O f u v huv := by
  classical
  rw [inner_boundaryVec_eq_sum_directedFlow]
  let p := treePath hT v u
  have hlen : (fundamentalCycle hTG hT huv hnotT).verts.length = p.length + 1 := by
    change p.support.length = p.length + 1
    exact SimpleGraph.Walk.length_support p
  let eFin : Fin (p.length + 1) ≃ Fin (fundamentalCycle hTG hT huv hnotT).verts.length :=
    finCongr hlen.symm
  rw [← Equiv.sum_comp eFin, Fin.sum_univ_castSucc]
  have hlast :
      directedFlow O f
        ((fundamentalCycle hTG hT huv hnotT).stepDart (eFin (Fin.last p.length))).fst
        ((fundamentalCycle hTG hT huv hnotT).stepDart (eFin (Fin.last p.length))).snd
        ((fundamentalCycle hTG hT huv hnotT).stepDart (eFin (Fin.last p.length))).adj =
      directedFlow O f u v huv := by
    have hfst : ((fundamentalCycle hTG hT huv hnotT).stepDart (eFin (Fin.last p.length))).fst =
        u := by
      rw [OrientedSimpleCycle.stepDart_fst]
      change p.support[p.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = u
      have := SimpleGraph.Walk.getVert_eq_support_getElem p le_rfl
      rw [← this, SimpleGraph.Walk.getVert_length]
    have hsnd : ((fundamentalCycle hTG hT huv hnotT).stepDart (eFin (Fin.last p.length))).snd =
        v := by
      rw [OrientedSimpleCycle.stepDart_snd]
      change p.support[(p.length + 1) % p.support.length]'(Nat.mod_lt _ (by
        rw [SimpleGraph.Walk.length_support]; omega)) = v
      have hmod : (p.length + 1) % p.support.length = 0 := by
        rw [SimpleGraph.Walk.length_support, Nat.mod_self]
      simp only [hmod]
      have := SimpleGraph.Walk.getVert_eq_support_getElem p (Nat.zero_le p.length)
      rw [← this, SimpleGraph.Walk.getVert_zero]
    congr 1
  have htree_sum :
      (∑ i : Fin p.length,
        directedFlow O f
          ((fundamentalCycle hTG hT huv hnotT).stepDart (eFin i.castSucc)).fst
          ((fundamentalCycle hTG hT huv hnotT).stepDart (eFin i.castSucc)).snd
          ((fundamentalCycle hTG hT huv hnotT).stepDart (eFin i.castSucc)).adj) =
      walkFlow O f (p.mapLe hTG) := by
    rw [walkFlow_eq_sum]
    have hmlen : (p.mapLe hTG).length = p.length := SimpleGraph.Walk.length_map _ _
    let eM : Fin p.length ≃ Fin (p.mapLe hTG).length := finCongr hmlen.symm
    rw [← Equiv.sum_comp eM]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.val < p.length := i.isLt
    have hfst : ((fundamentalCycle hTG hT huv hnotT).stepDart (eFin i.castSucc)).fst =
        (p.mapLe hTG).getVert i.val := by
      rw [OrientedSimpleCycle.stepDart_fst]
      change p.support[i.val]'(by rw [SimpleGraph.Walk.length_support]; omega) = _
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem p (le_of_lt hi),
        SimpleGraph.Walk.getVert_map]
      rfl
    have hsnd : ((fundamentalCycle hTG hT huv hnotT).stepDart (eFin i.castSucc)).snd =
        (p.mapLe hTG).getVert (i.val + 1) := by
      rw [OrientedSimpleCycle.stepDart_snd]
      change p.support[(i.val + 1) % p.support.length]'(Nat.mod_lt _ (by
        rw [SimpleGraph.Walk.length_support]; omega)) = _
      have hmod : (i.val + 1) % p.support.length = i.val + 1 :=
        Nat.mod_eq_of_lt (by rw [SimpleGraph.Walk.length_support]; omega)
      simp only [hmod]
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
        SimpleGraph.Walk.getVert_map]
      rfl
    congr 1
  rw [hlast, htree_sum]
  set l := treeLCA hT r v u
  have hl_mem := treeLCA_mem_commonAncestors hT r v u
  have hlv : l ∈ (treePath hT r v).support := by
    simpa [commonAncestors] using (Finset.mem_inter.mp hl_mem).1
  have hlu : l ∈ (treePath hT r u).support := by
    simpa [commonAncestors] using (Finset.mem_inter.mp hl_mem).2
  have hrv : flowPotential O hTG hT r f v =
      walkFlow O f ((treePath hT r l).mapLe hTG) + walkFlow O f ((treePath hT l v).mapLe hTG) := by
    unfold flowPotential SimpleGraph.Walk.mapLe
    rw [treePath_split_of_mem_support hT hlv, SimpleGraph.Walk.map_append, walkFlow_append]
  have hru : flowPotential O hTG hT r f u =
      walkFlow O f ((treePath hT r l).mapLe hTG) + walkFlow O f ((treePath hT l u).mapLe hTG) := by
    unfold flowPotential SimpleGraph.Walk.mapLe
    rw [treePath_split_of_mem_support hT hlu, SimpleGraph.Walk.map_append, walkFlow_append]
  have hmapRev : ∀ {a b : V} (q : T.Walk a b),
      q.reverse.mapLe hTG = (q.mapLe hTG).reverse := by
    intro a b q
    induction q with
    | nil => rfl
    | cons h q' ih =>
      rw [SimpleGraph.Walk.reverse_cons]
      change (q'.reverse.append _).map (SimpleGraph.Hom.ofLE hTG) =
        (SimpleGraph.Walk.cons (hTG h) (q'.mapLe hTG)).reverse
      rw [SimpleGraph.Walk.map_append, SimpleGraph.Walk.reverse_cons]
      exact congrArg
        (fun w ↦ w.append (SimpleGraph.Walk.cons (hTG h).symm SimpleGraph.Walk.nil)) ih
  have hvu : walkFlow O f (p.mapLe hTG) =
      -walkFlow O f ((treePath hT l v).mapLe hTG) + walkFlow O f ((treePath hT l u).mapLe hTG) := by
    change walkFlow O f ((treePath hT v u).mapLe hTG) = _
    rw [treePath_eq_reverse_append_lca hT r v u]
    have happ : (((treePath hT l v).reverse.append (treePath hT l u)).mapLe hTG) =
        ((treePath hT l v).reverse.mapLe hTG).append ((treePath hT l u).mapLe hTG) :=
      SimpleGraph.Walk.map_append _ _ _
    rw [happ, hmapRev, walkFlow_append, walkFlow_reverse]
  linarith

private theorem fundamentalCycle_stepEdge_mem_T_or_eq {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) {u v : V} (huv : G.Adj u v) (hnotT : ¬ T.Adj u v)
    (i : Fin (fundamentalCycle hTG hT huv hnotT).verts.length) :
    ((fundamentalCycle hTG hT huv hnotT).stepEdge i).1 ∈ T.edgeSet ∨
      ((fundamentalCycle hTG hT huv hnotT).stepEdge i).1 = s(u, v) := by
  let p := treePath hT v u
  have hlen : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  have hi : i.val < p.length + 1 := by simpa [fundamentalCycle, p, hlen] using i.isLt
  have hedge : ((fundamentalCycle hTG hT huv hnotT).stepEdge i).1 =
      s(p.support[i.val]'(by omega),
        p.support[(i.val + 1) % p.support.length]'(Nat.mod_lt _ (by omega))) := by
    change ((fundamentalCycle hTG hT huv hnotT).stepDart i).edge = _
    rw [stepDart_edge_eq_sym2]
    rfl
  rw [hedge]
  by_cases hlast : i.val = p.length
  · right
    have hmod : (i.val + 1) % p.support.length = 0 := by rw [hlast, hlen, Nat.mod_self]
    have h1 : p.support[i.val]'(by omega) = u := by
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem p (by omega), hlast,
        SimpleGraph.Walk.getVert_length]
    have h2 : p.support[(i.val + 1) % p.support.length]'(Nat.mod_lt _ (by omega)) = v := by
      simp only [hmod]
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem p (Nat.zero_le _),
        SimpleGraph.Walk.getVert_zero]
    rw [h1, h2]
  · left
    have hilt : i.val < p.length := by omega
    have hmod : (i.val + 1) % p.support.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : p.support[i.val]'(by omega) = p.getVert i.val :=
      (SimpleGraph.Walk.getVert_eq_support_getElem p (le_of_lt hilt)).symm
    have h2 : p.support[(i.val + 1) % p.support.length]'(Nat.mod_lt _ (by omega)) =
        p.getVert (i.val + 1) := by
      simp only [hmod]
      exact (SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)).symm
    rw [h1, h2]
    exact p.adj_getVert_succ hilt

private theorem mem_edgeSetOf_fundamentalCycle_self {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) {u v : V} (huv : G.Adj u v) (hnotT : ¬ T.Adj u v) :
    s(u, v) ∈ (fundamentalCycle hTG hT huv hnotT).edgeSetOf := by
  let p := treePath hT v u
  have hlen : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  rw [OrientedSimpleCycle.mem_edgeSetOf_iff]
  refine ⟨⟨p.length, by change p.length < p.support.length; omega⟩, ?_⟩
  rw [stepDart_edge_eq_sym2]
  have hmod : (p.length + 1) % p.support.length = 0 := by rw [hlen, Nat.mod_self]
  have h1 : p.support[p.length]'(by omega) = u := by
    rw [← SimpleGraph.Walk.getVert_eq_support_getElem p le_rfl, SimpleGraph.Walk.getVert_length]
  have h2 : p.support[(p.length + 1) % p.support.length]'(Nat.mod_lt _ (by omega)) = v := by
    simp only [hmod]
    rw [← SimpleGraph.Walk.getVert_eq_support_getElem p (Nat.zero_le _),
      SimpleGraph.Walk.getVert_zero]
  change s(p.support[p.length]'(by omega),
    p.support[(p.length + 1) % p.support.length]'(Nat.mod_lt _ (by omega))) = s(u, v)
  rw [h1, h2]

/-- The fundamental cycle associated to a non-tree edge `e ∈ G.edgeFinset \ T.edgeFinset`,
oriented along the reference dart `O.dart e`. -/
noncomputable def fundamentalCycleOfEdge {G T : SimpleGraph V} (O : EdgeOrientation G)
    (hTG : T ≤ G) (hT : T.IsTree) (e : G.edgeSet) (he : e.1 ∉ T.edgeSet) :
    OrientedSimpleCycle G :=
  fundamentalCycle hTG hT (O.dart e).adj (by
    intro hadj
    apply he
    rw [← O.dart_edge e]
    exact hadj)

/-- On its own defining non-tree edge `e`, `fundamentalCycleOfEdge` has boundary coefficient `1`. -/
theorem fundamentalCycleOfEdge_boundaryVec_self {G T : SimpleGraph V}
    (O : EdgeOrientation G) (hTG : T ≤ G) (hT : T.IsTree) (e : G.edgeSet)
    (he : e.1 ∉ T.edgeSet) :
    (fundamentalCycleOfEdge O hTG hT e he).boundaryVec O e = 1 := by
  unfold fundamentalCycleOfEdge
  let d := O.dart e
  let p := treePath hT d.snd d.fst
  have hlen : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  refine OrientedSimpleCycle.boundaryVec_apply_of_stepDart_eq O _
    (i := ⟨p.length, by change p.length < p.support.length; omega⟩) ?_
  have hmod : (p.length + 1) % p.support.length = 0 := by rw [hlen, Nat.mod_self]
  have h1 : p.support[p.length]'(by omega) = d.fst := by
    rw [← SimpleGraph.Walk.getVert_eq_support_getElem p le_rfl, SimpleGraph.Walk.getVert_length]
  have h2 : p.support[(p.length + 1) % p.support.length]'(Nat.mod_lt _ (by omega)) = d.snd := by
    simp only [hmod]
    rw [← SimpleGraph.Walk.getVert_eq_support_getElem p (Nat.zero_le _),
      SimpleGraph.Walk.getVert_zero]
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · rw [OrientedSimpleCycle.stepDart_fst]
    exact h1
  · rw [OrientedSimpleCycle.stepDart_snd]
    exact h2

/-- On any other non-tree edge `e' ≠ e`, `fundamentalCycleOfEdge` has boundary coefficient `0`. -/
theorem fundamentalCycleOfEdge_boundaryVec_other {G T : SimpleGraph V}
    (O : EdgeOrientation G) (hTG : T ≤ G) (hT : T.IsTree) {e e' : G.edgeSet}
    (he : e.1 ∉ T.edgeSet) (he' : e'.1 ∉ T.edgeSet) (hne : e' ≠ e) :
    (fundamentalCycleOfEdge O hTG hT e he).boundaryVec O e' = 0 := by
  unfold fundamentalCycleOfEdge
  refine OrientedSimpleCycle.boundaryVec_apply_of_not_mem O _ fun i hi ↦ ?_
  rcases fundamentalCycle_stepEdge_mem_T_or_eq hTG hT (O.dart e).adj _ i with hmem | heq
  · rw [hi] at hmem
    exact he' hmem
  · rw [hi] at heq
    have : e'.1 = e.1 := heq.trans (O.dart_edge e)
    exact hne (Subtype.ext this)

/-- The list of all non-tree edges of `G` with respect to spanning tree `T`. -/
noncomputable def nonTreeEdgeList {G T : SimpleGraph V} [Fintype G.edgeSet] :
    List {e : G.edgeSet // e.1 ∉ T.edgeSet} := by
  classical
  exact (Finset.univ : Finset {e : G.edgeSet // e.1 ∉ T.edgeSet}).toList

private theorem nonTreeEdgeList_nodup {G T : SimpleGraph V} [Fintype G.edgeSet] :
    (nonTreeEdgeList (G := G) (T := T)).Nodup := by
  classical
  unfold nonTreeEdgeList
  exact Finset.nodup_toList _

private theorem mem_nonTreeEdgeList {G T : SimpleGraph V} [Fintype G.edgeSet]
    (e : G.edgeSet) (he : e.1 ∉ T.edgeSet) :
    (⟨e, he⟩ : {x : G.edgeSet // x.1 ∉ T.edgeSet}) ∈ nonTreeEdgeList (G := G) (T := T) := by
  classical
  unfold nonTreeEdgeList
  exact Finset.mem_toList.mpr (Finset.mem_univ _)

/-- The full fundamental cycle basis cell complex induced by spanning tree `T ≤ G`
(`main.tex:284, 617-621`). -/
noncomputable def fundamentalCycleComplex {G T : SimpleGraph V} [Fintype G.edgeSet]
    (O : EdgeOrientation G) (hTG : T ≤ G) (hT : T.IsTree) : CellComplex2 G O where
  cells := (nonTreeEdgeList (G := G) (T := T)).map fun e ↦
    fundamentalCycleOfEdge O hTG hT e.1 e.2
  distinct_cells := by
    rw [List.map_map]
    refine List.Nodup.map ?_ (nonTreeEdgeList_nodup (G := G) (T := T))
    intro x₁ x₂ hEq
    rcases x₁ with ⟨e₁, he₁⟩
    rcases x₂ with ⟨e₂, he₂⟩
    dsimp only [Function.comp_apply] at hEq
    have hmem : e₁.1 ∈ (fundamentalCycleOfEdge O hTG hT e₂ he₂).edgeSetOf := by
      rw [← hEq, ← O.dart_edge e₁]
      exact mem_edgeSetOf_fundamentalCycle_self hTG hT (O.dart e₁).adj _
    unfold fundamentalCycleOfEdge at hmem
    rw [OrientedSimpleCycle.mem_edgeSetOf_iff] at hmem
    obtain ⟨i, hi⟩ := hmem
    rcases fundamentalCycle_stepEdge_mem_T_or_eq hTG hT (O.dart e₂).adj _ i with hTmem | hEeq
    · exact absurd (hi ▸ hTmem) he₁
    · have : e₁.1 = e₂.1 := hi.symm.trans (hEeq.trans (O.dart_edge e₂))
      exact Subtype.ext (Subtype.ext this)

/-- The fundamental cycle basis complex has exactly `|E(G)| - |V(G)| + 1` 2-cells
(`main.tex:284`). -/
theorem fundamentalCycleComplex_card_cells [Fintype V] {G T : SimpleGraph V}
    [Fintype G.edgeSet] (O : EdgeOrientation G)
    (hTG : T ≤ G) (hT : T.IsTree) :
    (fundamentalCycleComplex O hTG hT).cells.length + Fintype.card V =
      G.edgeFinset.card + 1 := by
  classical
  have hlen : (fundamentalCycleComplex O hTG hT).cells.length =
      (G.edgeFinset \ T.edgeFinset).card := by
    change ((nonTreeEdgeList (G := G) (T := T)).map _).length = _
    rw [List.length_map]
    unfold nonTreeEdgeList
    rw [Finset.length_toList]
    refine Finset.card_bij (fun (e : {x : G.edgeSet // x.1 ∉ T.edgeSet}) _ ↦ e.1.1) ?_ ?_ ?_
    · intro e _
      rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
      exact ⟨e.1.2, e.2⟩
    · intro e₁ _ e₂ _ h
      exact Subtype.ext (Subtype.ext h)
    · intro s hs
      rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset] at hs
      exact ⟨⟨⟨s, hs.1⟩, hs.2⟩, Finset.mem_univ _, rfl⟩
  rw [hlen]
  exact card_sdiff_edgeFinset_spanningTree hTG hT

/-- Any divergence-free flow `g ∈ ker(B₁)` supported solely on an acyclic subgraph `F ≤ G`
must be identically zero. -/
private lemma eq_zero_of_mem_ker_of_support_acyclic [Finite V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (O : EdgeOrientation G)
    {g : EuclideanSpace ℝ G.edgeSet} (hker : boundaryLin1 O g = 0) :
    ∀ F : SimpleGraph V,
      F ≤ G → F.IsAcyclic → (∀ e : G.edgeSet, e.1 ∉ F.edgeSet → g e = 0) → g = 0 := by
  classical
  have := Fintype.ofFinite V
  intro F hFG hAcyc hsupp
  have hcard_ind : ∀ k : ℕ, ∀ (F : SimpleGraph V),
      F.edgeFinset.card = k → F ≤ G → F.IsAcyclic →
        (∀ e : G.edgeSet, e.1 ∉ F.edgeSet → g e = 0) → g = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro F hcard hFG hAcyc hsupp
      by_cases hempty : F.edgeFinset = ∅
      · ext e
        apply hsupp e
        intro he
        have : e.1 ∈ F.edgeFinset := SimpleGraph.mem_edgeFinset.mpr he
        rw [hempty] at this
        exact Finset.notMem_empty _ this
      · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have hsE : s ∈ F.edgeSet := SimpleGraph.mem_edgeFinset.mp hs
        induction s using Sym2.ind with
        | _ a b =>
          have habF : F.Adj a b := hsE
          let C := F.connectedComponentMk a
          have hCtree : C.toSimpleGraph.IsTree := hAcyc.isTree_connectedComponent C
          have hNontriv : Nontrivial C.supp := by
            refine ⟨⟨a, rfl⟩, ⟨b, ?_⟩, ?_⟩
            · exact (SimpleGraph.ConnectedComponent.eq.mpr habF.reachable).symm
            · intro h
              exact F.ne_of_adj habF (congrArg Subtype.val h)
          obtain ⟨⟨v, hvC⟩, hvdeg⟩ := hCtree.exists_vert_degree_one_of_nontrivial
          have hdegF : F.degree v = 1 := by
            rw [← hvdeg]
            change (F.neighborFinset v).card = (C.toSimpleGraph.neighborFinset ⟨v, hvC⟩).card
            refine Finset.card_bij (fun w hw ↦ ⟨w, ?_⟩) ?_ ?_ ?_
            · have hadj : F.Adj v w := (SimpleGraph.mem_neighborFinset F v w).mp hw
              exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans hvC
            · intro w hw
              rw [SimpleGraph.mem_neighborFinset] at hw ⊢
              exact hw
            · intro w₁ _ w₂ _ h
              exact congrArg Subtype.val h
            · intro ⟨w, hwC⟩ hw
              rw [SimpleGraph.mem_neighborFinset] at hw
              exact ⟨w, (SimpleGraph.mem_neighborFinset F v w).mpr hw, rfl⟩
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdegF
          have hvwF : F.Adj v w :=
            (SimpleGraph.mem_neighborFinset F v w).mp (by rw [hw]; simp)
          let e₀ : G.edgeSet := ⟨s(v, w), hFG hvwF⟩
          have hge0 : g e₀ = 0 := by
            have h0 : boundaryLin1 O g v = 0 := congrArg (fun x ↦ x v) hker
            rw [boundaryLin1_apply] at h0
            have hsingle : (∑ e : G.edgeSet, boundaryMatrix1 O v e * g e) =
                boundaryMatrix1 O v e₀ * g e₀ := by
              refine Finset.sum_eq_single e₀ ?_ ?_
              · intro e _ hne
                by_cases heF : e.1 ∈ F.edgeSet
                · have hvnot : v ∉ e.1 := by
                    intro hvin
                    rcases e with ⟨es, hes⟩
                    induction es using Sym2.ind with
                    | _ x y =>
                      have hxyF : F.Adj x y := heF
                      rcases Sym2.mem_iff.mp hvin with rfl | rfl
                      · have hyw : y = w := by
                          have hym : y ∈ F.neighborFinset v :=
                            (SimpleGraph.mem_neighborFinset F v y).mpr hxyF
                          rw [hw, Finset.mem_singleton] at hym
                          exact hym
                        exact hne (Subtype.ext (by change s(v, y) = s(v, w); rw [hyw]))
                      · have hxw : x = w := by
                          have hxm : x ∈ F.neighborFinset v :=
                            (SimpleGraph.mem_neighborFinset F v x).mpr hxyF.symm
                          rw [hw, Finset.mem_singleton] at hxm
                          exact hxm
                        exact hne (Subtype.ext (by
                          change s(x, v) = s(v, w); rw [hxw, Sym2.eq_swap]))
                  rw [boundaryMatrix1_apply_of_not_mem O hvnot, zero_mul]
                · rw [hsupp e heF, mul_zero]
              · intro h
                exact absurd (Finset.mem_univ e₀) h
            rw [hsingle] at h0
            have hmat_ne : boundaryMatrix1 O v e₀ ≠ 0 := by
              have hvmem : v ∈ (O.dart e₀).edge := by
                rw [O.dart_edge e₀]; exact Sym2.mem_mk_left v w
              rcases Sym2.mem_iff.mp hvmem with h1 | h2
              · rw [h1, boundaryMatrix1_apply_fst]
                norm_num
              · rw [h2, boundaryMatrix1_apply_snd]
                norm_num
            exact (mul_eq_zero.mp h0).resolve_left hmat_ne
          let F' := F.deleteEdges {e₀.1}
          have hF'le : F' ≤ F := SimpleGraph.deleteEdges_le _
          have hlt : F'.edgeFinset.card < k := by
            rw [← hcard]
            refine Finset.card_lt_card ?_
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx ↦ SimpleGraph.mem_edgeFinset.mpr
              (SimpleGraph.edgeSet_mono hF'le (SimpleGraph.mem_edgeFinset.mp hx)), ?_⟩
            intro hEq
            have hm1 : e₀.1 ∈ F.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hvwF
            rw [← hEq, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at hm1
            exact hm1.2 rfl
          refine ih F'.edgeFinset.card hlt F'
            (by congr 1; ext x; simp [SimpleGraph.mem_edgeFinset])
            (le_trans hF'le hFG) (hAcyc.anti hF'le) ?_
          intro e he
          by_cases he0 : e = e₀
          · rw [he0]; exact hge0
          · apply hsupp e
            intro heF
            apply he
            rw [SimpleGraph.edgeSet_deleteEdges]
            exact ⟨heF, fun h ↦ he0 (Subtype.ext h)⟩
  exact hcard_ind F.edgeFinset.card F rfl hFG hAcyc hsupp

/-- Every spanning-tree fundamental cycle basis spans the entire cycle space `ker(B₁)`
(`main.tex:284, 617-621`). -/
theorem fundamentalCycleComplex_curlSubspace_eq_ker [Finite V]
    {G T : SimpleGraph V} [Fintype G.edgeSet]
    (O : EdgeOrientation G) (hTG : T ≤ G) (hT : T.IsTree) :
    (fundamentalCycleComplex O hTG hT).curlSubspace = LinearMap.ker (boundaryLin1 O) := by
  classical
  apply le_antisymm
  · intro f hf
    obtain ⟨ξ, rfl⟩ := ((fundamentalCycleComplex O hTG hT).mem_curlSubspace_iff f).mp hf
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun
      (fundamentalCycleComplex O hTG hT).boundaryLin1_comp_boundaryLin2 ξ)
  · intro f hf
    let C := fundamentalCycleComplex O hTG hT
    let L := nonTreeEdgeList (G := G) (T := T)
    have hlen : C.cells.length = L.length := List.length_map _
    let ξ : EuclideanSpace ℝ (Fin C.cells.length) :=
      WithLp.toLp 2 fun j : Fin C.cells.length ↦ f (L[j.val]'(by omega)).1
    have hdiff_ker : boundaryLin1 O (f - C.boundaryLin2 ξ) = 0 := by
      rw [map_sub, LinearMap.mem_ker.mp hf, zero_sub, neg_eq_zero]
      exact LinearMap.congr_fun C.boundaryLin1_comp_boundaryLin2 ξ
    have hdiff_supp : ∀ e : G.edgeSet, e.1 ∉ T.edgeSet → (f - C.boundaryLin2 ξ) e = 0 := by
      intro e he
      have hmemL : (⟨e, he⟩ : {x : G.edgeSet // x.1 ∉ T.edgeSet}) ∈ L :=
        mem_nonTreeEdgeList e he
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmemL
      have hidxC : idx < C.cells.length := by omega
      have hsub : (f - C.boundaryLin2 ξ) e = f e - C.boundaryLin2 ξ e := rfl
      rw [hsub, C.boundaryLin2_apply]
      have hsum : (∑ j : Fin C.cells.length, (C.cells[j]).boundaryVec O e * ξ j) = f e := by
        rw [Finset.sum_eq_single ⟨idx, hidxC⟩]
        · have hcell : C.cells[idx]'hidxC = fundamentalCycleOfEdge O hTG hT e he := by
            have hget : C.cells[idx]'hidxC =
                fundamentalCycleOfEdge O hTG hT (L[idx]'hidx_lt).1 (L[idx]'hidx_lt).2 :=
              List.getElem_map (f := fun x : {e : G.edgeSet // e.1 ∉ T.edgeSet} ↦
                fundamentalCycleOfEdge O hTG hT x.1 x.2)
            rw [hget]
            have h2 : L[idx]'hidx_lt = ⟨e, he⟩ := hidx_eq
            rw [h2]
          have hξ : ξ ⟨idx, hidxC⟩ = f e := by
            change f (L[idx]'hidx_lt).1 = f e
            rw [hidx_eq]
          rw [Fin.getElem_fin, hcell, fundamentalCycleOfEdge_boundaryVec_self, one_mul, hξ]
        · intro j _ hjne
          have hne_elt : (L[j.val]'(by omega)).1 ≠ e := by
            intro hEq
            have hsubEq : L[j.val]'(by omega) = L[idx]'hidx_lt := by
              apply Subtype.ext
              rw [hEq, hidx_eq]
            have hnodup : L.Nodup := nonTreeEdgeList_nodup (G := G) (T := T)
            have hfinEq : (⟨j.val, by omega⟩ : Fin L.length) = ⟨idx, hidx_lt⟩ :=
              (List.nodup_iff_injective_getElem.mp hnodup) hsubEq
            exact hjne (Fin.ext (show j.val = idx from congrArg Fin.val hfinEq))
          have hcell : C.cells[j.val] =
              fundamentalCycleOfEdge O hTG hT (L[j.val]'(by omega)).1 (L[j.val]'(by omega)).2 :=
            List.getElem_map (f := fun x : {e : G.edgeSet // e.1 ∉ T.edgeSet} ↦
              fundamentalCycleOfEdge O hTG hT x.1 x.2)
          rw [Fin.getElem_fin, hcell,
            fundamentalCycleOfEdge_boundaryVec_other O hTG hT (L[j.val]'(by omega)).2 he
              hne_elt.symm, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hsum, sub_self]
    have hzero : f - C.boundaryLin2 ξ = 0 :=
      eq_zero_of_mem_ker_of_support_acyclic O hdiff_ker T hTG hT.isAcyclic hdiff_supp
    exact (C.mem_curlSubspace_iff f).mpr ⟨ξ, (sub_eq_zero.mp hzero).symm⟩

/-- Every spanning-tree fundamental cycle basis annihilates the harmonic projection of every
edge flow (`main.tex:618-620`). -/
theorem fundamentalCycleComplex_harmProj_eq_zero [Fintype V]
    {G T : SimpleGraph V} [Fintype G.edgeSet]
    (O : EdgeOrientation G) (hTG : T ≤ G) (hT : T.IsTree)
    (f : EuclideanSpace ℝ G.edgeSet) :
    (fundamentalCycleComplex O hTG hT).harmProj f = 0 := by
  let C := fundamentalCycleComplex O hTG hT
  have hh_mem : C.harmProj f ∈ C.harmSubspace := C.harmProj_mem_harmSubspace f
  have hh_ker : C.harmProj f ∈ LinearMap.ker (boundaryLin1 O) :=
    LinearMap.mem_ker.mpr ((C.mem_harmSubspace_iff _).mp hh_mem).1
  have hh_curl : C.harmProj f ∈ C.curlSubspace := by
    rw [fundamentalCycleComplex_curlSubspace_eq_ker O hTG hT]
    exact hh_ker
  have hh_orth : C.harmProj f ∈ C.curlSubspaceᗮ := by
    rw [C.harmSubspace_eq_orthogonal, Submodule.mem_orthogonal] at hh_mem
    rw [Submodule.mem_orthogonal]
    intro g hg
    exact hh_mem g (Submodule.mem_sup_right hg)
  have hinner : ⟪C.harmProj f, C.harmProj f⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hh_curl hh_orth
  exact inner_self_eq_zero.mp hinner

/-- Every spanning-tree fundamental cycle basis achieves zero loss on every dataset of flows
(`main.tex:618-620`). -/
theorem fundamentalCycleComplex_loss_eq_zero [Fintype V]
    {G T : SimpleGraph V} [Fintype G.edgeSet]
    (O : EdgeOrientation G) (hTG : T ≤ G) (hT : T.IsTree)
    (flows : List (EuclideanSpace ℝ G.edgeSet)) :
    cellComplexLoss (fundamentalCycleComplex O hTG hT) flows = 0 := by
  have hsq : cellComplexLossSq (fundamentalCycleComplex O hTG hT) flows = 0 := by
    induction flows with
    | nil => simp
    | cons f fs ih =>
      rw [cellComplexLossSq_cons, fundamentalCycleComplex_harmProj_eq_zero, norm_zero,
        zero_pow (by norm_num), zero_add, ih]
  exact sq_eq_zero_iff.mp (by rw [cellComplexLoss_sq, hsq])

/-- Concrete witness on `K₃` showing that the literal Algorithm 5 expression
`d[u] + d[v] - 2 * d[lca(u, v)]` (`main.tex:830`) equals `2`, off by `1` from the true
fundamental cycle length `3` given by Appendix E (`main.tex:987`). -/
theorem algorithm5_cycleLength_off_by_one_witness :
    let T : SimpleGraph (Fin 3) :=
      SimpleGraph.fromEdgeSet {s((0 : Fin 3), (1 : Fin 3)), s((0 : Fin 3), (2 : Fin 3))}
    ∃ (hTG : T ≤ (⊤ : SimpleGraph (Fin 3))) (hT : T.IsTree)
      (h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2) (hnotT : ¬ T.Adj 1 2),
      treeDepth hT 0 1 + treeDepth hT 0 2 - 2 * treeDepth hT 0 (treeLCA hT 0 1 2) = 2 ∧
      (fundamentalCycle hTG hT h12 hnotT).verts.length = 3 := by
  intro T
  have hTadj : ∀ a b : Fin 3, T.Adj a b ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
      (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [T]
  have hTG : T ≤ (⊤ : SimpleGraph (Fin 3)) := le_top
  have hconn : T.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    have h01 : T.Adj 0 1 := (hTadj 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
    have h02 : T.Adj 0 2 := (hTadj 0 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hto0 : ∀ x : Fin 3, T.Reachable 0 x := by
      intro x
      fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.reachable
      · exact h02.reachable
    exact (hto0 a).symm.trans (hto0 b)
  have hcardE : Nat.card T.edgeSet = 2 := by
    have hEq : T.edgeSet = {s((0 : Fin 3), (1 : Fin 3)), s((0 : Fin 3), (2 : Fin 3))} := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        fin_cases a <;> fin_cases b <;> simp [T]
    rw [hEq]
    have hne : (s((0 : Fin 3), (1 : Fin 3)) : Sym2 (Fin 3)) ≠ s((0 : Fin 3), (2 : Fin 3)) := by
      decide
    rw [Nat.card_coe_set_eq, Set.ncard_pair hne]
  have hT : T.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    rw [hcardE, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  have hnotT : ¬ T.Adj 1 2 := by rw [hTadj]; decide
  have h01 : T.Adj 0 1 := (hTadj 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have h02 : T.Adj 0 2 := (hTadj 0 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hp01 : treePath hT 0 1 = SimpleGraph.Walk.cons h01 SimpleGraph.Walk.nil :=
    (eq_treePath_of_isPath hT (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
      (by simp))).symm
  have hp02 : treePath hT 0 2 = SimpleGraph.Walk.cons h02 SimpleGraph.Walk.nil :=
    (eq_treePath_of_isPath hT (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
      (by simp))).symm
  have hd1 : treeDepth hT 0 1 = 1 := by simp [treeDepth, hp01]
  have hd2 : treeDepth hT 0 2 = 1 := by simp [treeDepth, hp02]
  have hlca : treeLCA hT 0 1 2 = 0 := by
    have hmem := treeLCA_mem_commonAncestors hT 0 1 2
    simp only [commonAncestors, hp01, hp02, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, Finset.mem_inter, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨h1 | h1, h2 | h2⟩
    · exact h1
    · exact h1
    · exact h2
    · rw [h1] at h2
      exact absurd h2 (by decide)
  refine ⟨hTG, hT, h12, hnotT, ?_, ?_⟩
  · rw [hd1, hd2, hlca, treeDepth_self]
  · rw [fundamentalCycle_length_eq_lca hTG hT 0 h12 hnotT, hd1, hd2, hlca, treeDepth_self]

end SpanningTreeCycleBasis

section GreedyAndSpanningTreeHeuristics

/-- Adding a new simple cycle `c` (whose edge set is not already present) to a 2-cell complex
(`main.tex:270-276`). -/
def CellComplex2.addCell {V : Type*} {G : SimpleGraph V} {O : EdgeOrientation G}
    (C : CellComplex2 G O) (c : OrientedSimpleCycle G)
    (hc : c.edgeSetOf ∉ C.cells.map OrientedSimpleCycle.edgeSetOf) : CellComplex2 G O where
  cells := c :: C.cells
  distinct_cells := List.nodup_cons.mpr ⟨hc, C.distinct_cells⟩

/-- Adding a 2-cell monotonically enlarges `curlSubspace`. -/
theorem CellComplex2.curlSubspace_le_addCell {V : Type*} {G : SimpleGraph V}
    {O : EdgeOrientation G}
    (C : CellComplex2 G O) (c : OrientedSimpleCycle G)
    (hc : c.edgeSetOf ∉ C.cells.map OrientedSimpleCycle.edgeSetOf) :
    C.curlSubspace ≤ (C.addCell c hc).curlSubspace := by
  intro f hf
  obtain ⟨ξ, rfl⟩ := (C.mem_curlSubspace_iff f).mp hf
  let ξ' : EuclideanSpace ℝ (Fin (C.addCell c hc).cells.length) :=
    WithLp.toLp 2 fun j : Fin (C.addCell c hc).cells.length ↦
      if h0 : j.val = 0 then 0 else ξ ⟨j.val - 1, by
        have hj : j.val < C.cells.length + 1 := j.isLt
        omega⟩
  refine ((C.addCell c hc).mem_curlSubspace_iff _).mpr ⟨ξ', ?_⟩
  ext e
  rw [(C.addCell c hc).boundaryLin2_apply, C.boundaryLin2_apply]
  change (∑ j : Fin (C.cells.length + 1),
      ((c :: C.cells)[j]).boundaryVec O e * ξ' j) = _
  rw [Fin.sum_univ_succ]
  have h0 : ξ' (0 : Fin (C.cells.length + 1)) = 0 := by simp [ξ']
  rw [h0, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hval : ξ' j.succ = ξ j := by
    simp [ξ']
  rw [hval]
  rfl

/-- Each greedy cell-addition step monotonically decreases the Frobenius harmonic loss
(`main.tex:273`). -/
theorem cellComplexLoss_addCell_le {V : Type*} {G : SimpleGraph V} {O : EdgeOrientation G}
    [Fintype V] [Fintype G.edgeSet] (C : CellComplex2 G O) (c : OrientedSimpleCycle G)
    (hc : c.edgeSetOf ∉ C.cells.map OrientedSimpleCycle.edgeSetOf)
    (flows : List (EuclideanSpace ℝ G.edgeSet)) :
    cellComplexLoss (C.addCell c hc) flows ≤ cellComplexLoss C flows :=
  cellComplexLoss_le_of_subset (C.curlSubspace_le_addCell c hc) flows

/-- Given any nonempty finite list of candidate new 2-cells, there exists a greedy minimizer
attaining the minimum loss over the candidates and improving on `C` (`main.tex:273`). -/
theorem exists_greedyStep_minimizer {V : Type*} {G : SimpleGraph V} {O : EdgeOrientation G}
    [Fintype V] [Fintype G.edgeSet] (C : CellComplex2 G O)
    (flows : List (EuclideanSpace ℝ G.edgeSet))
    (cand : List {c : OrientedSimpleCycle G //
      c.edgeSetOf ∉ C.cells.map OrientedSimpleCycle.edgeSetOf})
    (hne : cand ≠ []) :
    ∃ x ∈ cand,
      cellComplexLoss (C.addCell x.1 x.2) flows ≤ cellComplexLoss C flows ∧
      ∀ y ∈ cand,
        cellComplexLoss (C.addCell x.1 x.2) flows ≤ cellComplexLoss (C.addCell y.1 y.2) flows := by
  classical
  have hfin : cand.toFinset.Nonempty := by
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨x, by simp⟩
  obtain ⟨x, hx, hmin⟩ :=
    cand.toFinset.exists_min_image (fun y ↦ cellComplexLoss (C.addCell y.1 y.2) flows) hfin
  refine ⟨x, List.mem_toFinset.mp hx, cellComplexLoss_addCell_le C x.1 x.2 flows, ?_⟩
  intro y hy
  exact hmin y (List.mem_toFinset.mpr hy)

/-- Total absolute edge flow `‖F_{_,e}‖₁ = ∑ᵢ |fᵢ(e)|` used by the maximum spanning tree
heuristic (`alg:max-heuristic`, `main.tex:297, 751`). -/
noncomputable def edgeTotalAbsFlow {V : Type*} {G : SimpleGraph V}
    (flows : List (EuclideanSpace ℝ G.edgeSet)) (e : Sym2 V) : ℝ := by
  classical
  exact if h : e ∈ G.edgeSet then (flows.map fun f ↦ |f ⟨e, h⟩|).sum else 0

/-- Total absolute edge flow is invariant under reorienting edges of `G`. -/
theorem edgeTotalAbsFlow_reorient {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    (O₁ O₂ : EdgeOrientation G) (flows : List (EuclideanSpace ℝ G.edgeSet)) (e : Sym2 V) :
    edgeTotalAbsFlow (flows.map (reorientFlow O₁ O₂)) e = edgeTotalAbsFlow flows e := by
  classical
  unfold edgeTotalAbsFlow
  split_ifs with h
  · rw [List.map_map]
    congr 1
    refine List.map_congr_left fun f _ ↦ ?_
    change |reorientFlow O₁ O₂ f ⟨e, h⟩| = |f ⟨e, h⟩|
    rw [reorientFlow_apply, abs_mul]
    rcases orientationSign_eq_one_or_neg_one O₁ O₂ ⟨e, h⟩ with hs | hs <;> simp [hs]
  · rfl

/-- Maximum spanning tree constructed by Kruskal's algorithm on negated total absolute edge flows
(`alg:max-heuristic`, `alg:find-tree`, `main.tex:297, 751-753, 788-802`). -/
noncomputable def maxSpanningTree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (flows : List (EuclideanSpace ℝ G.edgeSet)) : SimpleGraph (Fin n) := by
  classical
  exact Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
    (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G (fun e ↦ -edgeTotalAbsFlow flows e))

/-- For any connected graph `G`, `maxSpanningTree G flows` is a spanning tree of `G`. -/
theorem maxSpanningTree_isSpanningTree {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (flows : List (EuclideanSpace ℝ G.edgeSet)) :
    maxSpanningTree G flows ≤ G ∧ (maxSpanningTree G flows).IsTree := by
  classical
  have hmst := Cslib.Algorithms.Lean.Kruskal.kruskalGraph_isMST hconn
    (fun e ↦ -edgeTotalAbsFlow flows e)
  exact ⟨hmst.1.1, hmst.1.2⟩

/-- Optimality of the maximum spanning tree heuristic (`main.tex:297, 751-753`):
`maxSpanningTree G flows` maximizes the sum of total absolute flows among all spanning trees
of a connected graph `G`. -/
theorem maxSpanningTree_maximizes_flow {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (flows : List (EuclideanSpace ℝ G.edgeSet))
    [Fintype (maxSpanningTree G flows).edgeSet]
    (T : SimpleGraph (Fin n)) [Fintype T.edgeSet] (hTG : T ≤ G) (hT : T.IsTree) :
    (∑ e ∈ T.edgeFinset, edgeTotalAbsFlow flows e) ≤
      ∑ e ∈ (maxSpanningTree G flows).edgeFinset, edgeTotalAbsFlow flows e := by
  classical
  have hle := Cslib.Algorithms.Lean.Kruskal.sum_edgeFinset_kruskalGraph_le_of_isTree
    hconn (fun e ↦ -edgeTotalAbsFlow flows e) T hTG hT
  simp only [Finset.sum_neg_distrib, neg_le_neg_iff] at hle
  have hEq : (maxSpanningTree G flows).edgeFinset =
      (Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
        (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G
          (fun e ↦ -edgeTotalAbsFlow flows e))).edgeFinset := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
    rfl
  rw [hEq]
  exact hle

/-- Row vector `F_{e,_} ∈ ℝ^s` of sample flow values on edge `e` (`main.tex:302`). -/
noncomputable def edgeFlowVec {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (flows : Fin s → EuclideanSpace ℝ G.edgeSet) (e : G.edgeSet) :
    EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 fun i ↦ flows i e

/-- Euclidean distance `‖F_{e,_} - c‖₂` from an edge's flow vector to a cluster center `c`
(`alg:sim-heuristic`, `main.tex:302, 772`). -/
noncomputable def simEdgeDist {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (flows : Fin s → EuclideanSpace ℝ G.edgeSet) (c : EuclideanSpace ℝ (Fin s))
    (e : Sym2 V) : ℝ := by
  classical
  exact if h : e ∈ G.edgeSet then ‖edgeFlowVec flows ⟨e, h⟩ - c‖ else 0

/-- Orientation-invariant Euclidean distance `min(‖F_{e,_} - c‖₂, ‖-F_{e,_} - c‖₂)` accounting
for inserting both `F_{e,_}` and `-F_{e,_}` (`main.tex:303, fig:apx-heur-ex-kmeans`). -/
noncomputable def simEdgeDistUnoriented {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (flows : Fin s → EuclideanSpace ℝ G.edgeSet) (c : EuclideanSpace ℝ (Fin s))
    (e : Sym2 V) : ℝ :=
  min (simEdgeDist flows c e) (simEdgeDist flows (-c) e)

/-- `simEdgeDistUnoriented` is invariant under arbitrary edge reorientation. -/
theorem simEdgeDistUnoriented_reorient {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    {s : ℕ} (O₁ O₂ : EdgeOrientation G) (flows : Fin s → EuclideanSpace ℝ G.edgeSet)
    (c : EuclideanSpace ℝ (Fin s)) (e : Sym2 V) :
    simEdgeDistUnoriented (fun i ↦ reorientFlow O₁ O₂ (flows i)) c e =
      simEdgeDistUnoriented flows c e := by
  classical
  unfold simEdgeDistUnoriented simEdgeDist
  split_ifs with h
  · rcases orientationSign_eq_one_or_neg_one O₁ O₂ ⟨e, h⟩ with hs | hs
    · have hv : edgeFlowVec (fun i ↦ reorientFlow O₁ O₂ (flows i)) ⟨e, h⟩ =
          edgeFlowVec flows ⟨e, h⟩ := by
        ext i; simp [edgeFlowVec, reorientFlow_apply, hs]
      rw [hv]
    · have hv : edgeFlowVec (fun i ↦ reorientFlow O₁ O₂ (flows i)) ⟨e, h⟩ =
          -edgeFlowVec flows ⟨e, h⟩ := by
        ext i; simp [edgeFlowVec, reorientFlow_apply, hs]
      rw [hv]
      have h1 : ‖-edgeFlowVec flows ⟨e, h⟩ - c‖ = ‖edgeFlowVec flows ⟨e, h⟩ - (-c)‖ := by
        rw [← norm_neg]
        congr 1
        abel
      have h2 : ‖-edgeFlowVec flows ⟨e, h⟩ - (-c)‖ = ‖edgeFlowVec flows ⟨e, h⟩ - c‖ := by
        rw [← norm_neg]
        congr 1
        abel
      rw [h1, h2, min_comm]
  · rfl

/-- Similarity spanning tree for cluster center `c`, built by Kruskal's algorithm on ascending
Euclidean edge-to-center distance (`alg:sim-heuristic`, `main.tex:305, 771-775`). -/
noncomputable def simSpanningTree {n s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (flows : Fin s → EuclideanSpace ℝ G.edgeSet) (c : EuclideanSpace ℝ (Fin s)) :
    SimpleGraph (Fin n) := by
  classical
  exact Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
    (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G (simEdgeDist flows c))

/-- For any connected graph `G`, `simSpanningTree G flows c` is a minimum spanning tree with
respect to `simEdgeDist flows c` (`alg:sim-heuristic`, `main.tex:305, 694, 772-774`). -/
theorem simSpanningTree_isMST {n s : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (flows : Fin s → EuclideanSpace ℝ G.edgeSet)
    (c : EuclideanSpace ℝ (Fin s)) :
    G.IsMST (simEdgeDist flows c) (simSpanningTree G flows c) := by
  classical
  exact Cslib.Algorithms.Lean.Kruskal.kruskalGraph_isMST hconn (simEdgeDist flows c)

end GreedyAndSpanningTreeHeuristics

section TimeComplexityAnalysis

/-- Worst-case step charge of a sequence of `UnionFind` operations on `n` vertices is bounded
by `ops.length * (2 * Nat.log 2 n + 3)`, directly from
`Cslib.DataStructure.DisjointSet.UnionFind.charge_le`. -/
theorem unionFind_sequence_charge_le (n : ℕ)
    (ops : List (Cslib.DataStructure.DisjointSet.Partition n ×
      Cslib.DataStructure.DisjointSet.Op n)) :
    (ops.map fun p ↦ Cslib.DataStructure.DisjointSet.UnionFind.charge n p.1 p.2).sum ≤
      ops.length * (2 * Nat.log 2 n + 3) := by
  induction ops with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx := Cslib.DataStructure.DisjointSet.UnionFind.charge_le n x.1 x.2
    calc Cslib.DataStructure.DisjointSet.UnionFind.charge n x.1 x.2 +
          (xs.map fun p ↦ Cslib.DataStructure.DisjointSet.UnionFind.charge n p.1 p.2).sum
        ≤ (2 * Nat.log 2 n + 3) + xs.length * (2 * Nat.log 2 n + 3) := Nat.add_le_add hx ih
      _ = (xs.length + 1) * (2 * Nat.log 2 n + 3) := by ring

/-- Operation count model for one iteration of the maximum spanning tree candidate search
(`alg:max-heuristic`, `alg:find-tree`, `alg:build-tree`, `alg:eval-tree`,
`main.tex:339, 983-988`) on a graph with `n` nodes and `m` edges:
- edge sorting: `m * (Nat.log 2 m + 1)`,
- Kruskal Union-Find (`≤ 2m` find/union calls bounded by `2 * Nat.log 2 n + 3`):
  `2 * m * (2 * Nat.log 2 n + 3)`,
- BFS tree construction (`spanning_tree`): `n + m`,
- offline LCA Union-Find + heap pushes (`evaluate_tree`):
  `2 * m * (2 * Nat.log 2 n + 3) + m * (Nat.log 2 m + 1)`. -/
@[expose] def mstCandidateSearchOps (n m : ℕ) : ℕ :=
  m * (Nat.log 2 m + 1) +
    2 * m * (2 * Nat.log 2 n + 3) +
    (n + m) +
    (2 * m * (2 * Nat.log 2 n + 3) + m * (Nat.log 2 m + 1))

/-- Operation count model for one iteration of the similarity spanning tree heuristic with `k`
clusters and `iters` `k`-means iterations (`main.tex:341-342`). -/
@[expose] def simCandidateSearchOps (n m k iters : ℕ) : ℕ :=
  k * mstCandidateSearchOps n m + iters * n * k

/-- `O(m log m)` upper bound on one maximum spanning tree candidate search iteration for any
`n ≤ m + 1` and `m ≥ 2` (Section 5.2 and Appendix E, `main.tex:339, 983-988`). -/
theorem mstCandidateSearchOps_le {n m : ℕ} (hm : 2 ≤ m) (hnm : n ≤ m + 1) :
    mstCandidateSearchOps n m ≤ 35 * m * Nat.log 2 m := by
  have hlogm_pos : 1 ≤ Nat.log 2 m :=
    le_trans (show 1 ≤ Nat.log 2 2 by decide) (Nat.log_mono_right hm)
  have hlogn_le : Nat.log 2 n ≤ Nat.log 2 m + 1 := by
    have hn2m : n ≤ 2 * m := by omega
    calc Nat.log 2 n
        ≤ Nat.log 2 (2 * m) := Nat.log_mono_right hn2m
      _ = Nat.log 2 m + 1 := by
          rw [mul_comm, Nat.log_mul_base (by omega) (by omega)]
  have huf : 2 * Nat.log 2 n + 3 ≤ 7 * Nat.log 2 m := by omega
  have hsort : m * (Nat.log 2 m + 1) ≤ 2 * (m * Nat.log 2 m) := by
    have : Nat.log 2 m + 1 ≤ 2 * Nat.log 2 m := by omega
    calc m * (Nat.log 2 m + 1)
        ≤ m * (2 * Nat.log 2 m) := Nat.mul_le_mul_left m this
      _ = 2 * (m * Nat.log 2 m) := by ring
  have huf_mul : 2 * m * (2 * Nat.log 2 n + 3) ≤ 14 * (m * Nat.log 2 m) := by
    calc 2 * m * (2 * Nat.log 2 n + 3)
        ≤ 2 * m * (7 * Nat.log 2 m) := Nat.mul_le_mul_left (2 * m) huf
      _ = 14 * (m * Nat.log 2 m) := by ring
  have hbfs : n + m ≤ 3 * (m * Nat.log 2 m) := by
    have h1 : n + m ≤ 3 * m := by omega
    have h2 : 3 * m ≤ 3 * m * Nat.log 2 m := Nat.le_mul_of_pos_right _ (by omega)
    calc n + m ≤ 3 * m := h1
      _ ≤ 3 * m * Nat.log 2 m := h2
      _ = 3 * (m * Nat.log 2 m) := by ring
  unfold mstCandidateSearchOps
  calc m * (Nat.log 2 m + 1) + 2 * m * (2 * Nat.log 2 n + 3) + (n + m) +
        (2 * m * (2 * Nat.log 2 n + 3) + m * (Nat.log 2 m + 1))
      ≤ 2 * (m * Nat.log 2 m) + 14 * (m * Nat.log 2 m) + 3 * (m * Nat.log 2 m) +
        (14 * (m * Nat.log 2 m) + 2 * (m * Nat.log 2 m)) := by omega
    _ = 35 * m * Nat.log 2 m := by ring

/-- Connected-graph specialization of the `O(m log m)` candidate search bound (`main.tex:339`):
any finite connected simple graph `G` with at least `2` edges satisfies `|V| ≤ |E| + 1` and hence
`mstCandidateSearchOps |V| |E| ≤ 35 * |E| * log₂ |E|`. -/
theorem mstCandidateSearchOps_connected_graph_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hconn : G.Connected)
    (hm : 2 ≤ G.edgeFinset.card) :
    mstCandidateSearchOps (Fintype.card V) G.edgeFinset.card ≤
      35 * G.edgeFinset.card * Nat.log 2 G.edgeFinset.card := by
  have hnm : Fintype.card V ≤ G.edgeFinset.card + 1 := by
    have h := hconn.card_vert_le_card_edgeSet_add_one
    simpa [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset] using h
  exact mstCandidateSearchOps_le hm hnm

/-- `O(k m log m) + O(iters * n * k)` complexity bound for the `k`-tree similarity spanning
tree heuristic (`main.tex:341-342`). -/
theorem simCandidateSearchOps_le {n m : ℕ} (k iters : ℕ) (hm : 2 ≤ m) (hnm : n ≤ m + 1) :
    simCandidateSearchOps n m k iters ≤ 35 * k * m * Nat.log 2 m + iters * n * k := by
  unfold simCandidateSearchOps
  have h1 := Nat.mul_le_mul_left k (mstCandidateSearchOps_le hm hnm)
  calc k * mstCandidateSearchOps n m + iters * n * k
      ≤ k * (35 * m * Nat.log 2 m) + iters * n * k := Nat.add_le_add_right h1 _
    _ = 35 * k * m * Nat.log 2 m + iters * n * k := by ring

end TimeComplexityAnalysis

end Papers.arxiv_2309_01632
