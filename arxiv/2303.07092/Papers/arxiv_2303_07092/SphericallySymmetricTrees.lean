/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Murmann, Marcel Schmidt, "Harris'
   criterion and Hardy inequalites on graphs", arXiv:2303.07092,
   https://arxiv.org/abs/2303.07092v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07092.BoundaryHardy
public import Papers.arxiv_2303_07092.TreeBoundaries
public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Spherically Symmetric Trees, Boundary Distances, and Sobolev Criteria

Formalization of Subsection 6.3 (`lines 1095–1173`, preceding the polynomial and exponential
examples) of *Harris' criterion and Hardy inequalities on graphs* (`arXiv:2303.07092`):
spherically symmetric rooted trees with branching sequence $k$, canonical $p$-intrinsic edge
weights and radial sequences, shortest infinite rays and Cauchy boundary distance formulas,
coincidence $H^{1,p}(X, m) = H_0^{1,p}(X, m)$ when $\alpha \notin \ell^1$, and in the summable
regime $\alpha \in \ell^1$ the exact truncated boundary distance $\delta_{d_w}$, superlevel
finiteness, adjacent-ratio characterization, root cutoff comparison, and closed-form $p$-gradient
and formal $p$-Laplacian formulas under monotone branching and antitone weights.

## Main declarations

* **Spherically symmetric trees**: `IsSphericallySymmetricTree`, `deg_eq_degPlus_add_degMinus`,
  `deg_root_of_isSphericallySymmetricTree`, `degMinus_eq_one_of_isSphericallySymmetricTree`,
  `deg_of_isSphericallySymmetricTree`, `card_sphere_of_isSphericallySymmetricTree`,
  `exists_dist_eq_of_isSphericallySymmetricTree`,
  `isWeaklySphericallySymmetric_of_isSphericallySymmetricTree`, `sphericallySymmetricTreeGraph`,
  `isSphericallySymmetricTree_sphericallySymmetricTreeGraph`.
* **Radial edge-weight sequences and boundary distances**: `treeAlpha`, `treeEdgeSeq`,
  `treeEdgeSeq_succ`, `summable_treeEdgeSeq_iff_summable_treeAlpha`,
  `canonicalEdgeWeight_eq_treeEdgeSeq`, `canonicalPathMetricSpace`,
  `rayLengthENN_of_isDownrayFrom`, `tsum_treeEdgeSeq_le_rayLengthENN`,
  `infEDist_cauchyBoundary_eq_tsum_treeEdgeSeq`,
  `cauchyBoundary_nonempty_iff_summable_treeAlpha`, `infDist_cauchyBoundary_eq_tsum_treeEdgeSeq`.
* **Completeness regime ($\alpha \notin \ell^1$)**:
  `inH01p_iff_inH1p_of_not_summable_treeAlpha`, `h01p_eq_top_of_not_summable_treeAlpha`.
* **Summable regime ($\alpha \in \ell^1$)**:
  `treeAlpha_eq_of_antitone_monotone`, `treeEdgeSeq_eq_treeAlpha_of_antitone_monotone`,
  `delta_eq_tsum_treeEdgeSeq`, `delta_eq_tsum_treeAlpha_of_pos`,
  `delta_eq_tsum_treeAlpha_of_antitone_monotone`, `isSphericallySymmetric_delta`,
  `finite_superlevel_delta_of_summable_treeAlpha`, `adj_ratio_delta_bdd_iff_treeEdgeSeq`,
  `adj_ratio_delta_bdd_iff_treeAlpha`, `delta_cutoff_tail_and_pGrad_root_zero`,
  `pGrad_delta_root_pos`, `pGrad_rpow_delta_of_antitone_monotone`,
  `pLaplacian_delta_of_antitone_monotone`, `hardy_and_inH01p_iff_of_isSphericallySymmetricTree`.

## Source correspondence

* Subsection 6.3 (`lines 1095–1173`): spherically symmetric tree setup (`lines 1095–1105`),
  shortest infinite rays and $\partial_{d_w} X \neq \emptyset \iff \alpha \in \ell^1$
  (`lines 1106–1110`), Proposition 6.3 (`\label{prop:h=h_0 trees}`, `lines 1112–1117`),
  truncated boundary distance $\delta_{d_w}$, finite superlevel sets, and edge-ratio bound
  equivalence (`lines 1124–1136`; choosing cutoff $D \ge \sum_{j=0}^\infty \text{treeEdgeSeq}(j)$
  extends the tail formula to the root $o$ with $|\nabla \delta_{d_w}|(o) > 0$, whereas
  $D_1 = \sum_{j=1}^\infty \alpha(j)$ agrees for $n \ge 1$ while giving
  $\delta_{d_w}(o) = \delta_{d_w}(1) = D_1$ and $|\nabla \delta_{d_w}|(o) = 0$), and closed-form
  gradient and $p$-Laplacian formulas (`lines 1138–1154`).

## Formalization Notes

* Subsection 6.3 (`line 1124`) truncates $\delta_{d_w}$ at $D_1 = \sum_{j=1}^\infty \alpha(j)$,
  which agrees with $\sum_{j=n}^\infty \alpha(j)$ for $n \ge 1$ but yields
  $\delta_{d_w}(o) = \delta_{d_w}(1) = D_1$ and $|\nabla \delta_{d_w}|(o) = 0$
  (`delta_cutoff_tail_and_pGrad_root_zero`), whereas Corollary 2.8 requires
  $\inf_{x \in X} |\nabla \delta_{d_w}|(x) > 0$. Truncating at
  $D \ge \sum_{j=0}^\infty \mathrm{treeEdgeSeq}(j)$ preserves the formulas for $n \ge 1$ while
  ensuring $|\nabla \delta_{d_w}|(o) > 0$ (`pGrad_delta_root_pos`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology UniformSpace
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2303_07092

/-! ### Spherically symmetric rooted trees and canonical carrier instantiation -/

section SphericallySymmetricTree

variable {X : Type*}

/-- A weighted graph `G` is a spherically symmetric tree with root `o` and positive branching
numbers `k : ℕ → ℕ` if `G` is a tree with unit edge weights `b(x, y) ∈ {0, 1}`, `k n > 0` for
every `n`, and `deg_+(x) = k(d(o, x))` for every vertex `x`. -/
def IsSphericallySymmetricTree (G : WeightedGraph X) (o : X) (k : ℕ → ℕ) : Prop :=
  G.IsTree ∧ (∀ x y, G.b x y = 0 ∨ G.b x y = 1) ∧ (∀ n, 0 < k n) ∧
    ∀ x, degPlus G o x = k (G.toSimpleGraph.dist o x)

/-- Unfolding equivalence for `IsSphericallySymmetricTree`. -/
lemma isSphericallySymmetricTree_def (G : WeightedGraph X) (o : X) (k : ℕ → ℕ) :
    IsSphericallySymmetricTree G o k ↔
      G.IsTree ∧ (∀ x y, G.b x y = 0 ∨ G.b x y = 1) ∧ (∀ n, 0 < k n) ∧
        ∀ x, degPlus G o x = k (G.toSimpleGraph.dist o x) := Iff.rfl

/-- Projection to `G.IsTree` from `IsSphericallySymmetricTree`. -/
lemma IsSphericallySymmetricTree.isTree {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) : G.IsTree := hG.1

/-- Projection to `b(x, y) ∈ {0, 1}` from `IsSphericallySymmetricTree`. -/
lemma IsSphericallySymmetricTree.b_zero_one {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) : ∀ x y, G.b x y = 0 ∨ G.b x y = 1 := hG.2.1

/-- Projection to positivity of `k` from `IsSphericallySymmetricTree`. -/
lemma IsSphericallySymmetricTree.k_pos {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) : ∀ n, 0 < k n := hG.2.2.1

/-- Projection to `degPlus G o x = k (d(o, x))` from `IsSphericallySymmetricTree`. -/
lemma IsSphericallySymmetricTree.degPlus_eq {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) (x : X) :
    degPlus G o x = k (G.toSimpleGraph.dist o x) := hG.2.2.2 x

/-- Every spherically symmetric tree is locally finite. -/
lemma IsSphericallySymmetricTree.isLocallyFinite {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) : G.IsLocallyFinite :=
  isLocallyFinite_of_b_zero_one G hG.b_zero_one

/-- On any weighted tree `(G, o)`, the weighted degree splits into outgoing and incoming degrees:
`G.deg x = degPlus G o x + degMinus G o x`. -/
theorem deg_eq_degPlus_add_degMinus (G : WeightedGraph X) (htree : G.IsTree) (o x : X) :
    G.deg x = degPlus G o x + degMinus G o x := by
  rw [G.deg_def, degPlus_def, degMinus_eq_tsum,
    ← (summable_degPlus_term G o x).tsum_add (summable_degMinus_term G o x)]
  refine tsum_congr fun y ↦ ?_
  by_cases hadj : G.Adj x y
  · rcases (htree.adj_iff_isChild_or_isChild (o := o)).mp
      (G.toSimpleGraph_adj.mpr hadj) with hxy | hyx
    · have hd := (htree.isChild_iff_adj_and_dist_eq.mp hxy).2
      split_ifs <;> first | omega | simp
    · have hd := (htree.isChild_iff_adj_and_dist_eq.mp hyx).2
      split_ifs <;> first | omega | simp
  · simp [G.b_eq_zero_of_not_adj hadj]

/-- At the root `o` of a spherically symmetric tree, `G.deg o = k 0`. -/
theorem deg_root_of_isSphericallySymmetricTree {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) : G.deg o = k 0 := by
  rw [deg_eq_degPlus_add_degMinus G hG.isTree o o, hG.degPlus_eq o, SimpleGraph.dist_self,
    degMinus_root, add_zero]

/-- Every non-root vertex `x ≠ o` of a spherically symmetric tree has incoming degree `1`. -/
theorem degMinus_eq_one_of_isSphericallySymmetricTree {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {x : X} (hx : x ≠ o) :
    degMinus G o x = 1 :=
  degMinus_eq_one_of_isTree G hG.isTree hG.b_zero_one o x hx

/-- For every non-root vertex `x ≠ o` at distance `n = d(o, x) ≥ 1`, `G.deg x = k n + 1`. -/
theorem deg_of_isSphericallySymmetricTree {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {x : X} (hx : x ≠ o) :
    G.deg x = k (G.toSimpleGraph.dist o x) + 1 := by
  rw [deg_eq_degPlus_add_degMinus G hG.isTree o x, hG.degPlus_eq x,
    degMinus_eq_one_of_isSphericallySymmetricTree hG hx]

/-- Degree formula on sphere `S_n` for `1 ≤ n`: if `d(o, x) = n` and `1 ≤ n`, then
`degMinus G o x = 1` and `G.deg x = k n + 1`. -/
theorem deg_of_dist_pos_of_isSphericallySymmetricTree {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {x : X} {n : ℕ}
    (hx : G.toSimpleGraph.dist o x = n) (hn : 1 ≤ n) :
    degMinus G o x = 1 ∧ G.deg x = k n + 1 := by
  have hne : x ≠ o := fun h ↦ by rw [h, SimpleGraph.dist_self] at hx; omega
  exact ⟨degMinus_eq_one_of_isSphericallySymmetricTree hG hne,
    hx ▸ deg_of_isSphericallySymmetricTree hG hne⟩

private lemma card_childrenFinset_eq_of_b_zero_one {G : WeightedGraph X} (htree : G.IsTree)
    (hb : ∀ x y, G.b x y = 0 ∨ G.b x y = 1) (o x : X) :
    let _ : G.toSimpleGraph.LocallyFinite := fun v ↦ (isLocallyFinite_of_b_zero_one G hb v).fintype
    ((htree.childrenFinset o x).card : ℝ) = degPlus G o x := by
  classical
  let htree' : G.toSimpleGraph.IsTree := htree
  let _ : G.toSimpleGraph.LocallyFinite := fun v ↦ (isLocallyFinite_of_b_zero_one G hb v).fintype
  change ((htree'.childrenFinset o x).card : ℝ) = degPlus G o x
  rw [degPlus_def]
  have hterm : (fun y ↦ if G.toSimpleGraph.dist o y = G.toSimpleGraph.dist o x + 1
        then G.b x y else 0) =
      fun y ↦ if y ∈ htree'.childrenFinset o x then (1 : ℝ) else 0 := by
    ext y
    by_cases hadj : G.Adj x y
    · have hb1 : G.b x y = 1 := by
        have hp := (G.adj_def x y).mp hadj
        rcases hb x y with h0 | h1 <;> [linarith; exact h1]
      have hmem : y ∈ htree'.childrenFinset o x ↔
          G.toSimpleGraph.dist o y = G.toSimpleGraph.dist o x + 1 := by
        rw [htree'.mem_childrenFinset_iff, htree'.isChild_iff_adj_and_dist_eq]
        exact and_iff_right (G.toSimpleGraph_adj.mpr hadj)
      split_ifs with h1 h2 <;> simp_all
    · have hnot : y ∉ htree'.childrenFinset o x := fun hm ↦
        hadj (G.toSimpleGraph_adj.mp
          (htree'.isChild_iff_adj_and_dist_eq.mp (htree'.mem_childrenFinset_iff.mp hm)).1)
      simp [G.b_eq_zero_of_not_adj hadj, hnot]
  rw [hterm, tsum_eq_sum fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hy h),
    Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_one]

/-- Every vertex `x` in a spherically symmetric tree has exactly `k (d(o, x))` children. -/
theorem card_childrenFinset_of_isSphericallySymmetricTree {G : WeightedGraph X} {o : X}
    {k : ℕ → ℕ} (hG : IsSphericallySymmetricTree G o k) (x : X) :
    let _ : G.toSimpleGraph.LocallyFinite := fun v ↦ (hG.isLocallyFinite v).fintype
    (hG.isTree.childrenFinset o x).card = k (G.toSimpleGraph.dist o x) := by
  let _ : G.toSimpleGraph.LocallyFinite := fun v ↦ (hG.isLocallyFinite v).fintype
  exact Nat.cast_injective (R := ℝ)
    ((card_childrenFinset_eq_of_b_zero_one hG.isTree hG.b_zero_one o x).trans (hG.degPlus_eq x))

/-- Every combinatorial sphere `S_n = {x | d(o, x) = n}` of a spherically symmetric tree has
cardinality `∏ i ∈ Finset.range n, k i`. -/
theorem card_sphere_of_isSphericallySymmetricTree {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) (n : ℕ) :
    (finite_sphere_of_isLocallyFinite G hG.isTree.connected hG.isLocallyFinite o n).toFinset.card =
      ∏ i ∈ Finset.range n, k i := by
  classical
  let htree : G.toSimpleGraph.IsTree := hG.isTree
  let _ : G.toSimpleGraph.LocallyFinite := fun v ↦ (hG.isLocallyFinite v).fintype
  have hset :
      (finite_sphere_of_isLocallyFinite G hG.isTree.connected hG.isLocallyFinite o n).toFinset =
        htree.levelFinset o n := by
    ext v; simp [Set.Finite.mem_toFinset, htree.mem_levelFinset_iff]
  rw [hset]; clear hset
  induction n with
  | zero => rw [htree.levelFinset_zero, Finset.card_singleton, Finset.prod_range_zero]
  | succ n ih =>
    rw [htree.card_levelFinset_succ, Finset.prod_range_succ, ← ih]
    have hcongr : ∑ w ∈ htree.levelFinset o n, (htree.childrenFinset o w).card =
        ∑ _w ∈ htree.levelFinset o n, k n :=
      Finset.sum_congr rfl fun w hw ↦ (card_childrenFinset_of_isSphericallySymmetricTree hG w).trans
        (congrArg k (htree.mem_levelFinset_iff.mp hw))
    rw [hcongr, Finset.sum_const, smul_eq_mul]

/-- Every sphere `S_n = {x | d(o, x) = n}` in a spherically symmetric tree is nonempty. -/
theorem exists_dist_eq_of_isSphericallySymmetricTree {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) (n : ℕ) :
    ∃ x : X, G.toSimpleGraph.dist o x = n := by
  have hpos : 0 < ∏ i ∈ Finset.range n, k i := Finset.prod_pos fun i _ ↦ hG.k_pos i
  rw [← card_sphere_of_isSphericallySymmetricTree hG n, Finset.card_pos] at hpos
  obtain ⟨x, hx⟩ := hpos
  exact ⟨x, (finite_sphere_of_isLocallyFinite G hG.isTree.connected
    hG.isLocallyFinite o n).mem_toFinset.mp hx⟩

/-- From every vertex `x` in a spherically symmetric tree there starts a child-stepped geodesic
downward ray `γ` with `hG.isTree.IsDownrayFrom o x γ`. -/
theorem exists_isDownrayFrom_of_isSphericallySymmetricTree {G : WeightedGraph X} {o : X}
    {k : ℕ → ℕ} (hG : IsSphericallySymmetricTree G o k) (x : X) :
    ∃ γ : ℕ → X, hG.isTree.IsDownrayFrom o x γ := by
  let _ : G.toSimpleGraph.LocallyFinite := fun v ↦ (hG.isLocallyFinite v).fintype
  have hchild : ∀ u : X, ∃ v : X, hG.isTree.IsChild o u v := fun u ↦ by
    have hpos : 0 < (hG.isTree.childrenFinset o u).card :=
      (card_childrenFinset_of_isSphericallySymmetricTree hG u).symm ▸ hG.k_pos _
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, hG.isTree.mem_childrenFinset_iff.mp hv⟩
  let γ : ℕ → X := fun n ↦ Nat.rec x (fun _ u ↦ (hchild u).choose) n
  exact ⟨γ, rfl, fun n ↦ (hchild (γ n)).choose_spec⟩

/-- Every spherically symmetric tree equipped with a spherically symmetric measure `m` is weakly
spherically symmetric around `o`. -/
theorem isWeaklySphericallySymmetric_of_isSphericallySymmetricTree {G : WeightedGraph X} {o : X}
    {k : ℕ → ℕ} (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ}
    (hm_symm : IsSphericallySymmetric G o m) : IsWeaklySphericallySymmetric G m o := by
  refine ⟨fun x y hdist ↦ ?_, fun x y hdist ↦ ?_⟩
  · dsimp only; rw [hG.degPlus_eq x, hG.degPlus_eq y, hdist, hm_symm x y hdist]
  · dsimp only
    cases hx : G.toSimpleGraph.dist o x with
    | zero =>
      have hy : G.toSimpleGraph.dist o y = 0 := hdist.symm.trans hx
      rw [(hG.isTree.connected.dist_eq_zero_iff.mp hx).symm,
        (hG.isTree.connected.dist_eq_zero_iff.mp hy).symm]
    | succ n =>
      have hy : G.toSimpleGraph.dist o y = n + 1 := hdist.symm.trans hx
      rw [(deg_of_dist_pos_of_isSphericallySymmetricTree hG hx (Nat.succ_pos n)).1,
        (deg_of_dist_pos_of_isSphericallySymmetricTree hG hy (Nat.succ_pos n)).1,
        hm_symm x y hdist]

/-- Canonical unit-weight `WeightedGraph` on `SimpleGraph.SphericallySymmetricVertex k`
realizing `SimpleGraph.sphericallySymmetricTree k`. -/
def sphericallySymmetricTreeGraph (k : ℕ → ℕ) :
    WeightedGraph (SimpleGraph.SphericallySymmetricVertex k) where
  b x y := @ite ℝ ((SimpleGraph.sphericallySymmetricTree k).Adj x y)
    (Classical.propDecidable _) 1 0
  b_nonneg _ _ := by split_ifs <;> norm_num
  b_symm x y := by
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  b_diag x := by
    split_ifs with h
    · exact absurd h ((SimpleGraph.sphericallySymmetricTree k).loopless.irrefl x)
    · rfl
  summable_b x := by
    classical
    refine summable_of_ne_finset_zero
      (s := (SimpleGraph.sphericallySymmetricTree k).neighborFinset x) fun y hy ↦
        ite_eq_right_iff.mpr fun h ↦ absurd ((SimpleGraph.mem_neighborFinset _ _ _).mpr h) hy

/-- Edge weight formula for `sphericallySymmetricTreeGraph`. -/
lemma sphericallySymmetricTreeGraph_b (k : ℕ → ℕ)
    (x y : SimpleGraph.SphericallySymmetricVertex k) :
    (sphericallySymmetricTreeGraph k).b x y =
      @ite ℝ ((SimpleGraph.sphericallySymmetricTree k).Adj x y)
        (Classical.propDecidable _) 1 0 := rfl

/-- The underlying simple graph of `sphericallySymmetricTreeGraph k` is
`SimpleGraph.sphericallySymmetricTree k`. -/
@[simp]
theorem toSimpleGraph_sphericallySymmetricTreeGraph (k : ℕ → ℕ) :
    (sphericallySymmetricTreeGraph k).toSimpleGraph = SimpleGraph.sphericallySymmetricTree k := by
  ext x y
  rw [WeightedGraph.toSimpleGraph_adj, WeightedGraph.adj_def, sphericallySymmetricTreeGraph_b]
  split_ifs with h
  · simp only [zero_lt_one, true_iff]; exact h
  · simp only [lt_irrefl, false_iff]; exact h

/-- For every `k : ℕ → ℕ` with `∀ n, 0 < k n`, `sphericallySymmetricTreeGraph k` is an infinite
spherically symmetric tree with root `.root k` and branching sequence `k`. -/
theorem isSphericallySymmetricTree_sphericallySymmetricTreeGraph {k : ℕ → ℕ}
    (hk : ∀ n, 0 < k n) :
    IsSphericallySymmetricTree (sphericallySymmetricTreeGraph k) (.root k) k := by
  have htree : (sphericallySymmetricTreeGraph k).IsTree := by
    change (sphericallySymmetricTreeGraph k).toSimpleGraph.IsTree
    rw [toSimpleGraph_sphericallySymmetricTreeGraph]
    exact SimpleGraph.isTree_sphericallySymmetricTree k
  have hb : ∀ x y, (sphericallySymmetricTreeGraph k).b x y = 0 ∨
      (sphericallySymmetricTreeGraph k).b x y = 1 := fun x y ↦ by
    rw [sphericallySymmetricTreeGraph_b]; split_ifs <;> simp
  refine ⟨htree, hb, hk, fun x ↦ ?_⟩
  classical
  let htree' : (sphericallySymmetricTreeGraph k).toSimpleGraph.IsTree := htree
  let _ : (sphericallySymmetricTreeGraph k).toSimpleGraph.LocallyFinite :=
    fun v ↦ (isLocallyFinite_of_b_zero_one _ hb v).fintype
  have hce := card_childrenFinset_eq_of_b_zero_one htree hb (.root k) x
  rw [← hce]
  have heq : htree'.childrenFinset (.root k) x =
      (SimpleGraph.isTree_sphericallySymmetricTree k).childrenFinset (.root k) x := by
    ext y
    simp only [SimpleGraph.IsTree.mem_childrenFinset_iff,
      SimpleGraph.IsTree.isChild_iff_adj_and_dist_eq,
      toSimpleGraph_sphericallySymmetricTreeGraph]
  rw [heq, SimpleGraph.card_childrenFinset_sphericallySymmetricTree,
    toSimpleGraph_sphericallySymmetricTreeGraph, SimpleGraph.dist_root_sphericallySymmetricTree]

end SphericallySymmetricTree

/-! ### Edge-weight sequences `treeAlpha` and `treeEdgeSeq` -/

section EdgeWeightSequences

variable {X : Type*}

/-- Asymptotic edge-weight sequence
`α(n) = (m(n)^{1/p} / (k(n) + 1)^{1/p}) ∧ (m(n+1)^{1/p} / (k(n+1) + 1)^{1/p})` on a spherically
symmetric tree. -/
def treeAlpha (k : ℕ → ℕ) (m_rad : ℕ → ℝ) (p : ℝ) (n : ℕ) : ℝ :=
  min (m_rad n ^ (1 / p) / (k n + 1 : ℝ) ^ (1 / p))
    (m_rad (n + 1) ^ (1 / p) / (k (n + 1) + 1 : ℝ) ^ (1 / p))

/-- Unfolding equation for `treeAlpha`. -/
lemma treeAlpha_def (k : ℕ → ℕ) (m_rad : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    treeAlpha k m_rad p n =
      min (m_rad n ^ (1 / p) / (k n + 1 : ℝ) ^ (1 / p))
        (m_rad (n + 1) ^ (1 / p) / (k (n + 1) + 1 : ℝ) ^ (1 / p)) := rfl

/-- Exact canonical edge weight between sphere `S_n` and sphere `S_{n + 1}` on a spherically
symmetric tree, accounting for `deg(o) = k(0)` at `n = 0` and coinciding with `treeAlpha` for all
`n ≥ 1`. -/
def treeEdgeSeq (k : ℕ → ℕ) (m_rad : ℕ → ℝ) (p : ℝ) : ℕ → ℝ
  | 0 => min (m_rad 0 ^ (1 / p) / (k 0 : ℝ) ^ (1 / p))
      (m_rad 1 ^ (1 / p) / (k 1 + 1 : ℝ) ^ (1 / p))
  | n + 1 => treeAlpha k m_rad p (n + 1)

/-- Value of `treeEdgeSeq` at `0`. -/
@[simp]
lemma treeEdgeSeq_zero (k : ℕ → ℕ) (m_rad : ℕ → ℝ) (p : ℝ) :
    treeEdgeSeq k m_rad p 0 =
      min (m_rad 0 ^ (1 / p) / (k 0 : ℝ) ^ (1 / p))
        (m_rad 1 ^ (1 / p) / (k 1 + 1 : ℝ) ^ (1 / p)) := rfl

/-- For every `n : ℕ`, `treeEdgeSeq k m_rad p (n + 1) = treeAlpha k m_rad p (n + 1)`. -/
@[simp]
theorem treeEdgeSeq_succ (k : ℕ → ℕ) (m_rad : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    treeEdgeSeq k m_rad p (n + 1) = treeAlpha k m_rad p (n + 1) := rfl

/-- For `1 ≤ n`, `treeEdgeSeq k m_rad p n = treeAlpha k m_rad p n`. -/
theorem treeEdgeSeq_eq_treeAlpha_of_pos (k : ℕ → ℕ) (m_rad : ℕ → ℝ) (p : ℝ) {n : ℕ}
    (hn : 1 ≤ n) : treeEdgeSeq k m_rad p n = treeAlpha k m_rad p n := by
  cases n with
  | zero => omega
  | succ n => rfl

/-- Nonnegativity of `treeAlpha` when `0 ≤ m_rad`. -/
lemma treeAlpha_nonneg (k : ℕ → ℕ) {m_rad : ℕ → ℝ} (hm : ∀ n, 0 ≤ m_rad n) (p : ℝ) (n : ℕ) :
    0 ≤ treeAlpha k m_rad p n :=
  le_min (div_nonneg (Real.rpow_nonneg (hm n) _) (by positivity))
    (div_nonneg (Real.rpow_nonneg (hm (n + 1)) _) (by positivity))

/-- Strict positivity of `treeAlpha` when `0 < m_rad`. -/
lemma treeAlpha_pos (k : ℕ → ℕ) {m_rad : ℕ → ℝ} (hm : ∀ n, 0 < m_rad n) (p : ℝ) (n : ℕ) :
    0 < treeAlpha k m_rad p n :=
  lt_min (div_pos (Real.rpow_pos_of_pos (hm n) _) (by positivity))
    (div_pos (Real.rpow_pos_of_pos (hm (n + 1)) _) (by positivity))

/-- Nonnegativity of `treeEdgeSeq` when `0 ≤ m_rad`. -/
lemma treeEdgeSeq_nonneg (k : ℕ → ℕ) {m_rad : ℕ → ℝ} (hm : ∀ n, 0 ≤ m_rad n) (p : ℝ) (n : ℕ) :
    0 ≤ treeEdgeSeq k m_rad p n := by
  cases n with
  | zero =>
    exact le_min (div_nonneg (Real.rpow_nonneg (hm 0) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (div_nonneg (Real.rpow_nonneg (hm 1) _) (by positivity))
  | succ n => exact treeAlpha_nonneg k hm p (n + 1)

/-- Strict positivity of `treeEdgeSeq` when `0 < k` and `0 < m_rad`. -/
lemma treeEdgeSeq_pos {k : ℕ → ℕ} (hk : ∀ n, 0 < k n) {m_rad : ℕ → ℝ} (hm : ∀ n, 0 < m_rad n)
    (p : ℝ) (n : ℕ) : 0 < treeEdgeSeq k m_rad p n := by
  cases n with
  | zero =>
    have hk0 : (0 : ℝ) < k 0 := Nat.cast_pos.mpr (hk 0)
    exact lt_min (div_pos (Real.rpow_pos_of_pos (hm 0) _) (Real.rpow_pos_of_pos hk0 _))
      (div_pos (Real.rpow_pos_of_pos (hm 1) _) (by positivity))
  | succ n => exact treeAlpha_pos k hm p (n + 1)

/-- Summability of `treeEdgeSeq` is equivalent to summability of `treeAlpha`. -/
theorem summable_treeEdgeSeq_iff_summable_treeAlpha (k : ℕ → ℕ) (m_rad : ℕ → ℝ) (p : ℝ) :
    Summable (treeEdgeSeq k m_rad p) ↔ Summable (treeAlpha k m_rad p) := by
  rw [← summable_nat_add_iff (f := treeEdgeSeq k m_rad p) 1,
    ← summable_nat_add_iff (f := treeAlpha k m_rad p) 1]
  simp only [treeEdgeSeq_succ]

/-- Positivity of `sphericalRep G o m` on a spherically symmetric tree when `m > 0`. -/
lemma sphericalRep_pos_of_isSphericallySymmetricTree {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) (n : ℕ) :
    0 < sphericalRep G o m n := by
  obtain ⟨x, hx⟩ := exists_dist_eq_of_isSphericallySymmetricTree hG n
  rw [sphericalRep_eq_of_isSphericallySymmetric G hm_symm hx]
  exact hm x

/-- Between any `x ∈ S_n` and `y ∈ S_{n + 1}` on a spherically symmetric tree with spherically
symmetric measure `m`, `canonicalEdgeWeight G m p x y = treeEdgeSeq k (sphericalRep G o m) p n`.
-/
theorem canonicalEdgeWeight_eq_treeEdgeSeq {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ}
    (hm_symm : IsSphericallySymmetric G o m) (p : ℝ) {x y : X} {n : ℕ}
    (hx : G.toSimpleGraph.dist o x = n) (hy : G.toSimpleGraph.dist o y = n + 1) :
    canonicalEdgeWeight G m p x y = treeEdgeSeq k (sphericalRep G o m) p n := by
  have hmx : m x = sphericalRep G o m n :=
    (sphericalRep_eq_of_isSphericallySymmetric G hm_symm hx).symm
  have hmy : m y = sphericalRep G o m (n + 1) :=
    (sphericalRep_eq_of_isSphericallySymmetric G hm_symm hy).symm
  have hdegy : G.deg y = (k (n + 1) : ℝ) + 1 :=
    (deg_of_dist_pos_of_isSphericallySymmetricTree hG hy (Nat.succ_pos n)).2
  change min (m x ^ (1 / p) / G.deg x ^ (1 / p)) (m y ^ (1 / p) / G.deg y ^ (1 / p)) = _
  cases n with
  | zero =>
    have hxo : x = o := (hG.isTree.connected.dist_eq_zero_iff.mp hx).symm
    rw [hmx, hmy, hxo, deg_root_of_isSphericallySymmetricTree hG, hdegy, treeEdgeSeq_zero]
  | succ n =>
    have hdegx : G.deg x = (k (n + 1) : ℝ) + 1 :=
      (deg_of_dist_pos_of_isSphericallySymmetricTree hG hx (Nat.succ_pos n)).2
    rw [hmx, hmy, hdegx, hdegy, treeEdgeSeq_succ, treeAlpha_def]

end EdgeWeightSequences

/-! ### Downward rays, shortest infinite paths, and Cauchy boundary distances -/

section BoundaryDistance

variable {X : Type*}

/-- Canonical path `MetricSpace X` induced by `canonicalEdgeWeight G m p` on a connected locally
finite graph with positive measure `m`. -/
@[instance_reducible]
def canonicalPathMetricSpace (G : WeightedGraph X) (hconn : G.IsConnected)
    (hlf : G.IsLocallyFinite) {m : X → ℝ} (hm : ∀ x, 0 < m x) (p : ℝ) : MetricSpace X :=
  pathMetricSpace G hconn hlf (canonicalEdgeWeight G m p)
    (canonicalEdgeWeight_nonneg G hm p) (canonicalEdgeWeight_symm G m p)
    (fun _ _ ↦ canonicalEdgeWeight_pos_of_adj G hm p)

/-- The canonical path metric is $p$-intrinsic for `(G, m)` whenever `0 < p`. -/
lemma isPIntrinsic_canonicalPathMetricSpace (G : WeightedGraph X) (hconn : G.IsConnected)
    (hlf : G.IsLocallyFinite) {m : X → ℝ} (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 0 < p) :
    @IsPIntrinsic X G m p (canonicalPathMetricSpace G hconn hlf hm p).toPseudoMetricSpace :=
  isPIntrinsic_canonicalEdgeWeight G hconn hm hp

/-- The Cauchy boundary of `canonicalPathMetricSpace` is closed in `Completion X`. -/
lemma isClosed_cauchyBoundary_canonicalPathMetricSpace (G : WeightedGraph X)
    (hconn : G.IsConnected) (hlf : G.IsLocallyFinite) {m : X → ℝ} (hm : ∀ x, 0 < m x) (p : ℝ) :
    let _ : MetricSpace X := canonicalPathMetricSpace G hconn hlf hm p
    IsClosed (cauchyBoundary X) := by
  let _ : MetricSpace X := canonicalPathMetricSpace G hconn hlf hm p
  have _ : DiscreteTopology X := discreteTopology_of_pathMetricSpace G hconn hlf
    (canonicalEdgeWeight G m p) (canonicalEdgeWeight_nonneg G hm p)
    (canonicalEdgeWeight_symm G m p) (fun _ _ ↦ canonicalEdgeWeight_pos_of_adj G hm p)
  exact isClosed_cauchyBoundary_of_discreteTopology X

/-- Every child-stepped downward ray `γ` from `x` (`d(o, x) = n`) is an infinite injective ray of
weighted length `∑' j, ENNReal.ofReal (treeEdgeSeq k (sphericalRep G o m) p (n + j))`. -/
theorem rayLengthENN_of_isDownrayFrom {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ}
    (hm_symm : IsSphericallySymmetric G o m) (p : ℝ) {x : X} {n : ℕ}
    (hx : G.toSimpleGraph.dist o x = n) {γ : ℕ → X} (hγ : hG.isTree.IsDownrayFrom o x γ) :
    IsInfiniteRay G γ ∧
      rayLengthENN (canonicalEdgeWeight G m p) γ =
        ∑' j : ℕ, ENNReal.ofReal (treeEdgeSeq k (sphericalRep G o m) p (n + j)) := by
  refine ⟨⟨hγ.injective, fun j ↦ G.toSimpleGraph_adj.mp
      (hG.isTree.isChild_iff_adj_and_dist_eq.mp (hγ.2 j)).1⟩, ?_⟩
  rw [rayLengthENN_def]
  refine tsum_congr fun j ↦ congrArg ENNReal.ofReal ?_
  have hd0 : G.toSimpleGraph.dist o (γ j) = n + j := by rw [hγ.dist_root j, hx]
  have hd1 : G.toSimpleGraph.dist o (γ (j + 1)) = (n + j) + 1 := by
    rw [hγ.dist_root (j + 1), hx, Nat.add_assoc]
  exact canonicalEdgeWeight_eq_treeEdgeSeq hG hm_symm p hd0 hd1

private lemma exists_step_crossing {d : ℕ → ℕ}
    (hstep : ∀ j, d (j + 1) = d j + 1 ∨ d j = d (j + 1) + 1) {L J : ℕ}
    (h0 : d 0 ≤ L) (hJ : L + 1 ≤ d J) :
    ∃ j < J, d j = L ∧ d (j + 1) = L + 1 := by
  induction J with
  | zero => omega
  | succ J ih =>
    by_cases hle : L + 1 ≤ d J
    · obtain ⟨j, hj, h1, h2⟩ := ih hle
      exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
    · have hdJ : d J = L ∧ d (J + 1) = L + 1 := by
        rcases hstep J with h | h <;> omega
      exact ⟨J, Nat.lt_succ_self J, hdJ.1, hdJ.2⟩

/-- Every infinite path `γ` starting at `x` (`d(o, x) = n`) has weighted length at least
`∑' j, ENNReal.ofReal (treeEdgeSeq k (sphericalRep G o m) p (n + j))`. -/
theorem tsum_treeEdgeSeq_le_rayLengthENN {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) (p : ℝ) {x : X} {n : ℕ}
    (hx : G.toSimpleGraph.dist o x = n) {γ : ℕ → X} (hγ : IsInfinitePath G γ) (hγ0 : γ 0 = x) :
    (∑' j : ℕ, ENNReal.ofReal (treeEdgeSeq k (sphericalRep G o m) p (n + j))) ≤
      rayLengthENN (canonicalEdgeWeight G m p) γ := by
  classical
  let w := canonicalEdgeWeight G m p
  let m_rad := sphericalRep G o m
  by_cases htop : rayLengthENN w γ = ⊤
  · exact htop ▸ le_top
  have hm_pos : ∀ l, 0 < m_rad l := sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm
  have hsum_w : Summable fun j ↦ w (γ j) (γ (j + 1)) :=
    (rayLengthENN_lt_top_iff_summable (canonicalEdgeWeight_nonneg G hm p) γ).mp
      (lt_top_iff_ne_top.mpr htop)
  let d : ℕ → ℕ := fun j ↦ G.toSimpleGraph.dist o (γ j)
  have hstep : ∀ j, d (j + 1) = d j + 1 ∨ d j = d (j + 1) + 1 := fun j ↦ by
    rcases (hG.isTree.adj_iff_isChild_or_isChild (o := o)).mp
        (G.toSimpleGraph_adj.mpr (hγ j)) with h1 | h2
    · exact Or.inl (hG.isTree.isChild_iff_adj_and_dist_eq.mp h1).2
    · exact Or.inr (hG.isTree.isChild_iff_adj_and_dist_eq.mp h2).2
  have hunbdd : ∀ M : ℕ, ∃ J : ℕ, M < d J := fun M ↦ by
    by_contra hbdd; push Not at hbdd
    let S : Finset ℕ := Finset.range (M + 1)
    obtain ⟨l₀, hl₀S, hl₀min⟩ := S.exists_min_image (treeEdgeSeq k m_rad p) ⟨0, by simp [S]⟩
    have hc_pos : 0 < treeEdgeSeq k m_rad p l₀ := treeEdgeSeq_pos hG.k_pos hm_pos p l₀
    have hle_w : ∀ j : ℕ, treeEdgeSeq k m_rad p l₀ ≤ w (γ j) (γ (j + 1)) := fun j ↦ by
      rcases hstep j with h | h
      · dsimp only [w]; rw [canonicalEdgeWeight_eq_treeEdgeSeq hG hm_symm p rfl h]
        exact hl₀min (d j) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd j)))
      · dsimp only [w]; rw [canonicalEdgeWeight_symm,
          canonicalEdgeWeight_eq_treeEdgeSeq hG hm_symm p rfl h]
        exact hl₀min (d (j + 1)) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd (j + 1))))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum_w.tendsto_atTop_zero
      (treeEdgeSeq k m_rad p l₀) hc_pos
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (canonicalEdgeWeight_nonneg G hm p _ _)] at hlt
    linarith [hle_w N]
  have hex : ∀ r : ℕ, ∃ j : ℕ, d j = n + r ∧ d (j + 1) = n + r + 1 := fun r ↦ by
    obtain ⟨J, hJ⟩ := hunbdd (n + r)
    obtain ⟨j, _, h1, h2⟩ := exists_step_crossing hstep (L := n + r) (by simp [d, hγ0, hx]) hJ
    exact ⟨j, h1, h2⟩
  let φ : ℕ → ℕ := fun r ↦ (hex r).choose
  have hφ_inj : Function.Injective φ := fun r₁ r₂ hr ↦ by
    have h1 : d (φ r₁) = n + r₁ := (hex r₁).choose_spec.1
    have h2 : d (φ r₂) = n + r₂ := (hex r₂).choose_spec.1
    rw [hr] at h1; omega
  have hφ_eq : ∀ r : ℕ, ENNReal.ofReal (treeEdgeSeq k m_rad p (n + r)) =
      ENNReal.ofReal (w (γ (φ r)) (γ (φ r + 1))) := fun r ↦ congrArg ENNReal.ofReal
    (canonicalEdgeWeight_eq_treeEdgeSeq hG hm_symm p
      (hex r).choose_spec.1 (hex r).choose_spec.2).symm
  rw [ENNReal.tsum_eq_iSup_nat, rayLengthENN_def]
  refine iSup_le fun N ↦ ?_
  calc ∑ r ∈ Finset.range N, ENNReal.ofReal (treeEdgeSeq k m_rad p (n + r))
      = ∑ r ∈ Finset.range N, ENNReal.ofReal (w (γ (φ r)) (γ (φ r + 1))) :=
        Finset.sum_congr rfl fun r _ ↦ hφ_eq r
    _ = ∑ j ∈ (Finset.range N).image φ, ENNReal.ofReal (w (γ j) (γ (j + 1))) :=
        (Finset.sum_image (f := fun j ↦ ENNReal.ofReal (w (γ j) (γ (j + 1))))
          fun _ _ _ _ h ↦ hφ_inj h).symm
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (w (γ j) (γ (j + 1))) := sum_le_tsum _

/-- Exact extended distance from any `x ∈ S_n` to the Cauchy boundary of a spherically symmetric
tree under `canonicalPathMetricSpace`. -/
theorem infEDist_cauchyBoundary_eq_tsum_treeEdgeSeq {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) (p : ℝ) {x : X} {n : ℕ}
    (hx : G.toSimpleGraph.dist o x = n) :
    let _ : MetricSpace X :=
      canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
    Metric.infEDist (x : Completion X) (cauchyBoundary X) =
      ∑' j : ℕ, ENNReal.ofReal (treeEdgeSeq k (sphericalRep G o m) p (n + j)) := by
  let _ : MetricSpace X := canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
  change Metric.infEDist (x : Completion X) (cauchyBoundary X) = _
  have hed := infEDist_cauchyBoundary_eq_iInf_rayLength G hG.isTree hG.b_zero_one
    (canonicalEdgeWeight G m p) (canonicalEdgeWeight_nonneg G hm p)
    (canonicalEdgeWeight_symm G m p) (fun _ _ ↦ canonicalEdgeWeight_pos_of_adj G hm p) x
  dsimp only at hed; rw [hed]
  apply le_antisymm
  · obtain ⟨γ, hγ⟩ := exists_isDownrayFrom_of_isSphericallySymmetricTree hG x
    obtain ⟨hray, hlen⟩ := rayLengthENN_of_isDownrayFrom hG hm_symm p hx hγ
    exact (iInf_le (fun η : {η : ℕ → X // IsInfinitePath G η ∧ η 0 = x} ↦
      rayLengthENN (canonicalEdgeWeight G m p) η.1) ⟨γ, hray.isInfinitePath, hγ.1⟩).trans_eq hlen
  · exact le_iInf fun γ ↦ tsum_treeEdgeSeq_le_rayLengthENN hG hm hm_symm p hx γ.2.1 γ.2.2

/-- The Cauchy boundary of a spherically symmetric tree under `canonicalPathMetricSpace` is
nonempty if and only if `treeAlpha k (sphericalRep G o m) p` is summable. -/
theorem cauchyBoundary_nonempty_iff_summable_treeAlpha {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) (p : ℝ) :
    let _ : MetricSpace X :=
      canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
    (cauchyBoundary X).Nonempty ↔ Summable (treeAlpha k (sphericalRep G o m) p) := by
  let _ : MetricSpace X := canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
  change (cauchyBoundary X).Nonempty ↔ _
  have hroot := infEDist_cauchyBoundary_eq_tsum_treeEdgeSeq hG hm hm_symm p
    (SimpleGraph.dist_self (G := G.toSimpleGraph) (v := o))
  dsimp only at hroot; simp only [zero_add] at hroot
  have hm_nn : ∀ l, 0 ≤ sphericalRep G o m l := fun l ↦
    (sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm l).le
  have hlt_iff : (∑' j : ℕ, ENNReal.ofReal (treeEdgeSeq k (sphericalRep G o m) p j)) < ⊤ ↔
      Summable (treeEdgeSeq k (sphericalRep G o m) p) := by
    have hcoe : (fun j ↦ ENNReal.ofReal (treeEdgeSeq k (sphericalRep G o m) p j)) =
        fun j ↦ ((Real.toNNReal (treeEdgeSeq k (sphericalRep G o m) p j) : ℝ≥0) : ℝ≥0∞) := rfl
    rw [hcoe, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
    simp_rw [Real.coe_toNNReal _ (treeEdgeSeq_nonneg k hm_nn p _)]
  rw [← summable_treeEdgeSeq_iff_summable_treeAlpha, ← hlt_iff, ← hroot]
  refine ⟨fun hne ↦ lt_top_iff_ne_top.mpr (Metric.infEDist_ne_top hne), fun hlt ↦ ?_⟩
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty.mp hempty, Metric.infEDist_empty] at hlt
  exact lt_irrefl ⊤ hlt

/-- Equivalent empty-boundary form: `cauchyBoundary X = ∅` if and only if
`¬ Summable (treeAlpha k (sphericalRep G o m) p)`. -/
theorem cauchyBoundary_eq_empty_iff_not_summable_treeAlpha {G : WeightedGraph X} {o : X}
    {k : ℕ → ℕ} (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) (p : ℝ) :
    let _ : MetricSpace X :=
      canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
    cauchyBoundary X = ∅ ↔ ¬ Summable (treeAlpha k (sphericalRep G o m) p) := by
  let _ : MetricSpace X := canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
  change cauchyBoundary X = ∅ ↔ _
  rw [← Set.not_nonempty_iff_eq_empty]
  exact not_congr (cauchyBoundary_nonempty_iff_summable_treeAlpha hG hm hm_symm p)

/-- Real-valued boundary distance formula on a spherically symmetric tree when `treeAlpha` is
summable: for `d(o, x) = n`,
`Metric.infDist (x : Completion X) (cauchyBoundary X) = ∑' j, treeEdgeSeq ... (n + j)`. -/
theorem infDist_cauchyBoundary_eq_tsum_treeEdgeSeq {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) (p : ℝ)
    (hsum : Summable (treeAlpha k (sphericalRep G o m) p)) {x : X} {n : ℕ}
    (hx : G.toSimpleGraph.dist o x = n) :
    let _ : MetricSpace X :=
      canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
    Metric.infDist (x : Completion X) (cauchyBoundary X) =
      ∑' j : ℕ, treeEdgeSeq k (sphericalRep G o m) p (n + j) := by
  let _ : MetricSpace X := canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
  change Metric.infDist (x : Completion X) (cauchyBoundary X) = _
  have hm_nn : ∀ l, 0 ≤ sphericalRep G o m l := fun l ↦
    (sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm l).le
  have hsum_edge : Summable fun j : ℕ ↦ treeEdgeSeq k (sphericalRep G o m) p (n + j) := by
    have h1 := (summable_treeEdgeSeq_iff_summable_treeAlpha k (sphericalRep G o m) p).mpr hsum
    simpa [Nat.add_comm n] using (summable_nat_add_iff n).mpr h1
  have hed := infEDist_cauchyBoundary_eq_tsum_treeEdgeSeq hG hm hm_symm p hx
  dsimp only at hed
  rw [Metric.infDist, hed,
    ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ treeEdgeSeq_nonneg k hm_nn p (n + j)) hsum_edge,
    ENNReal.toReal_ofReal (tsum_nonneg fun j ↦ treeEdgeSeq_nonneg k hm_nn p (n + j))]

end BoundaryDistance

/-! ### Sobolev coincidence when `treeAlpha` is not summable -/

section NotSummableRegime

variable {X : Type*}

/-- If `1 < p` and `treeAlpha k (sphericalRep G o m) p` is not summable on a spherically
symmetric tree, then `H_0^{1,p}(X, m) = H^{1,p}(X, m)`. -/
theorem inH01p_iff_inH1p_of_not_summable_treeAlpha {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p : ℝ} (hp : 1 < p)
    (hnsum : ¬ Summable (treeAlpha k (sphericalRep G o m) p)) (f : X → ℝ) :
    InH01p G m p f ↔ InH1p G m p f := by
  let _ : MetricSpace X := canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
  have hempty : cauchyBoundary X = ∅ :=
    (cauchyBoundary_eq_empty_iff_not_summable_treeAlpha hG hm hm_symm p).mpr hnsum
  have hballs : ∀ (x : X) (r : ℝ), (Metric.ball x r).Finite :=
    (cauchyBoundary_empty_iff_forall_ball_finite G hG.isTree.connected hG.isLocallyFinite
      (canonicalEdgeWeight G m p) (canonicalEdgeWeight_nonneg G hm p)
      (canonicalEdgeWeight_symm G m p)
      (fun _ _ ↦ canonicalEdgeWeight_pos_of_adj G hm p)).mp hempty
  exact inH01p_iff_inH1p_of_finite_balls G hm hp
    (isPIntrinsic_canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm
      (zero_lt_one.trans hp)) hballs f

/-- Submodule equality `H01p G m p = ⊤` on a spherically symmetric tree when `1 < p` and
`treeAlpha k (sphericalRep G o m) p` is not summable. -/
theorem h01p_eq_top_of_not_summable_treeAlpha {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) (m : X → ℝ) (p : ℝ)
    [hm : Fact (∀ x, 0 < m x)] [Fact (1 ≤ p)] (hm_symm : IsSphericallySymmetric G o m)
    (hp : 1 < p) (hnsum : ¬ Summable (treeAlpha k (sphericalRep G o m) p)) :
    H01p G m p = ⊤ :=
  eq_top_iff.mpr fun f _ ↦ ((inH01p_iff_mem_H01p G m p f).mp
    ((inH01p_iff_inH1p_of_not_summable_treeAlpha hG hm.out hm_symm hp hnsum f).mpr
      ⟨f.2, f.3⟩)).2

end NotSummableRegime

/-! ### Summable regime: truncated boundary distance, ratios, root cutoff, gradient, Laplacian -/

section SummableRegime

variable {X : Type*}

/-- When `m_rad` is antitone (`0 ≤ m_rad`) and `k` is monotone (`0 < p`),
`treeAlpha k m_rad p n = (m_rad (n + 1) / (k (n + 1) + 1)) ^ (1 / p)` for all `n : ℕ`. -/
theorem treeAlpha_eq_of_antitone_monotone {k : ℕ → ℕ} {m_rad : ℕ → ℝ} (hm_nn : ∀ n, 0 ≤ m_rad n)
    {p : ℝ} (hp : 0 < p) (hm_anti : Antitone m_rad) (hk_mono : Monotone k) (n : ℕ) :
    treeAlpha k m_rad p n = (m_rad (n + 1) / (k (n + 1) + 1 : ℝ)) ^ (1 / p) := by
  have hp_inv : 0 ≤ 1 / p := one_div_nonneg.mpr hp.le
  have hk_le : (k n + 1 : ℝ) ≤ (k (n + 1) + 1 : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (hk_mono (Nat.le_succ n)) 1
  have hden_le : (k n + 1 : ℝ) ^ (1 / p) ≤ (k (n + 1) + 1 : ℝ) ^ (1 / p) :=
    Real.rpow_le_rpow (by positivity) hk_le hp_inv
  have hnum_le : m_rad (n + 1) ^ (1 / p) ≤ m_rad n ^ (1 / p) :=
    Real.rpow_le_rpow (hm_nn (n + 1)) (hm_anti (Nat.le_succ n)) hp_inv
  have hmin : treeAlpha k m_rad p n =
      m_rad (n + 1) ^ (1 / p) / (k (n + 1) + 1 : ℝ) ^ (1 / p) := by
    rw [treeAlpha_def, min_eq_right_iff]
    exact div_le_div₀ (Real.rpow_nonneg (hm_nn n) _) hnum_le (by positivity) hden_le
  rw [hmin, ← Real.div_rpow (hm_nn (n + 1)) (by positivity)]

/-- When `m_rad` is antitone (`0 ≤ m_rad`) and `k` is monotone with `∀ n, 0 < k n` and `0 < p`,
`treeEdgeSeq k m_rad p n = treeAlpha k m_rad p n` for every `n : ℕ` (including `n = 0`). -/
theorem treeEdgeSeq_eq_treeAlpha_of_antitone_monotone {k : ℕ → ℕ} (hk_pos : ∀ n, 0 < k n)
    {m_rad : ℕ → ℝ} (hm_nn : ∀ n, 0 ≤ m_rad n) {p : ℝ} (hp : 0 < p)
    (hm_anti : Antitone m_rad) (hk_mono : Monotone k) (n : ℕ) :
    treeEdgeSeq k m_rad p n = treeAlpha k m_rad p n := by
  cases n with
  | zero =>
    have hp_inv : 0 ≤ 1 / p := one_div_nonneg.mpr hp.le
    have hk0_pos : (0 : ℝ) < k 0 := Nat.cast_pos.mpr (hk_pos 0)
    have hk_le : (k 0 : ℝ) ≤ (k 1 + 1 : ℝ) := by
      exact_mod_cast Nat.le_succ_of_le (hk_mono (Nat.zero_le 1))
    have hden_le : (k 0 : ℝ) ^ (1 / p) ≤ (k 1 + 1 : ℝ) ^ (1 / p) :=
      Real.rpow_le_rpow hk0_pos.le hk_le hp_inv
    have hnum_le : m_rad 1 ^ (1 / p) ≤ m_rad 0 ^ (1 / p) :=
      Real.rpow_le_rpow (hm_nn 1) (hm_anti (Nat.zero_le 1)) hp_inv
    have h0 : treeEdgeSeq k m_rad p 0 = m_rad 1 ^ (1 / p) / (k 1 + 1 : ℝ) ^ (1 / p) := by
      rw [treeEdgeSeq_zero, min_eq_right_iff]
      exact div_le_div₀ (Real.rpow_nonneg (hm_nn 0) _) hnum_le
        (Real.rpow_pos_of_pos hk0_pos _) hden_le
    rw [h0, treeAlpha_eq_of_antitone_monotone hm_nn hp hm_anti hk_mono 0,
      Real.div_rpow (hm_nn 1) (by positivity)]
  | succ n => rfl

private lemma tsum_nat_shift_le {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (hsum : Summable a) (n : ℕ) :
    (∑' j : ℕ, a (n + j)) ≤ ∑' j : ℕ, a j := by
  have hsplit := hsum.sum_add_tsum_nat_add n
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range n, a i := Finset.sum_nonneg fun i _ ↦ ha i
  have heq : (∑' i : ℕ, a (i + n)) = ∑' j : ℕ, a (n + j) :=
    tsum_congr fun j ↦ congrArg a (Nat.add_comm j n)
  linarith

private lemma tsum_nat_shift_succ {a : ℕ → ℝ} (hsum : Summable a) (n : ℕ) :
    (∑' j : ℕ, a (n + j)) = a n + ∑' j : ℕ, a (n + 1 + j) := by
  have hs : Summable fun j : ℕ ↦ a (n + j) := by
    simpa [Nat.add_comm n] using (summable_nat_add_iff n).mpr hsum
  rw [hs.tsum_eq_zero_add, Nat.add_zero]
  exact congrArg (a n + ·) (tsum_congr fun j ↦ congrArg a (by omega))

/-- On any spherically symmetric tree, `delta X D` is spherically symmetric for every cutoff
`D : ℝ`. -/
theorem isSphericallySymmetric_delta {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) (p D : ℝ) :
    let _ : MetricSpace X :=
      canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
    IsSphericallySymmetric G o (delta X D) := by
  let _ : MetricSpace X := canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
  change IsSphericallySymmetric G o (delta X D)
  intro x y hdist
  have hx := infEDist_cauchyBoundary_eq_tsum_treeEdgeSeq hG hm hm_symm p
    (x := x) (n := G.toSimpleGraph.dist o x) rfl
  have hy := infEDist_cauchyBoundary_eq_tsum_treeEdgeSeq hG hm hm_symm p
    (x := y) (n := G.toSimpleGraph.dist o x) hdist.symm
  dsimp only at hx hy; simp only [delta_def, hx, hy]

/-- For cutoff `D ≥ ∑' j, treeEdgeSeq k (sphericalRep G o m) p j` in the summable regime,
`delta X D x = ∑' j, treeEdgeSeq k (sphericalRep G o m) p (n + j)` for all `x` with `d(o, x) = n`.
-/
theorem delta_eq_tsum_treeEdgeSeq {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) (p : ℝ)
    (hsum : Summable (treeAlpha k (sphericalRep G o m) p)) {D : ℝ}
    (hD : (∑' j : ℕ, treeEdgeSeq k (sphericalRep G o m) p j) ≤ D) {x : X} {n : ℕ}
    (hx : G.toSimpleGraph.dist o x = n) :
    let _ : MetricSpace X :=
      canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
    delta X D x = ∑' j : ℕ, treeEdgeSeq k (sphericalRep G o m) p (n + j) := by
  let _ : MetricSpace X := canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
  change delta X D x = _
  have hm_nn : ∀ l, 0 ≤ sphericalRep G o m l := fun l ↦
    (sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm l).le
  have hsum_edge := (summable_treeEdgeSeq_iff_summable_treeAlpha k (sphericalRep G o m) p).mpr hsum
  have hD_nn : 0 ≤ D := (tsum_nonneg fun j ↦ treeEdgeSeq_nonneg k hm_nn p j).trans hD
  have hne : (cauchyBoundary X).Nonempty :=
    (cauchyBoundary_nonempty_iff_summable_treeAlpha hG hm hm_symm p).mpr hsum
  have hinf := infDist_cauchyBoundary_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum hx
  dsimp only at hinf
  rw [delta_eq_min_infDist X hD_nn hne x, hinf, min_eq_left_iff]
  exact (tsum_nat_shift_le (treeEdgeSeq_nonneg k hm_nn p) hsum_edge n).trans hD

/-- For `1 ≤ n` and cutoff `D ≥ ∑' j, treeEdgeSeq k (sphericalRep G o m) p j`,
`delta X D x = ∑' j, treeAlpha k (sphericalRep G o m) p (n + j)` for `d(o, x) = n`. -/
theorem delta_eq_tsum_treeAlpha_of_pos {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) (p : ℝ)
    (hsum : Summable (treeAlpha k (sphericalRep G o m) p)) {D : ℝ}
    (hD : (∑' j : ℕ, treeEdgeSeq k (sphericalRep G o m) p j) ≤ D) {x : X} {n : ℕ}
    (hx : G.toSimpleGraph.dist o x = n) (hn : 1 ≤ n) :
    let _ : MetricSpace X :=
      canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
    delta X D x = ∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + j) := by
  let _ : MetricSpace X := canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
  change delta X D x = _
  have hd := delta_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum hD hx
  dsimp only at hd; rw [hd]
  exact tsum_congr fun j ↦ treeEdgeSeq_eq_treeAlpha_of_pos k _ p (by omega)

/-- When `sphericalRep G o m` is antitone and `k` is monotone (`0 < p`), for cutoff
`D ≥ ∑' j, treeAlpha k (sphericalRep G o m) p j`, `delta X D x = ∑' j, treeAlpha ... (n + j)`
for ALL `n : ℕ` (including `n = 0`). -/
theorem delta_eq_tsum_treeAlpha_of_antitone_monotone {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p : ℝ} (hp : 0 < p)
    (hm_anti : Antitone (sphericalRep G o m)) (hk_mono : Monotone k)
    (hsum : Summable (treeAlpha k (sphericalRep G o m) p)) {D : ℝ}
    (hD : (∑' j : ℕ, treeAlpha k (sphericalRep G o m) p j) ≤ D) {x : X} {n : ℕ}
    (hx : G.toSimpleGraph.dist o x = n) :
    let _ : MetricSpace X :=
      canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
    delta X D x = ∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + j) := by
  let _ : MetricSpace X := canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
  change delta X D x = _
  have hm_nn : ∀ l, 0 ≤ sphericalRep G o m l := fun l ↦
    (sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm l).le
  have heq : treeEdgeSeq k (sphericalRep G o m) p = treeAlpha k (sphericalRep G o m) p :=
    funext (treeEdgeSeq_eq_treeAlpha_of_antitone_monotone hG.k_pos hm_nn hp hm_anti hk_mono)
  have hd := delta_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum (heq ▸ hD) hx
  dsimp only at hd; rwa [heq] at hd

/-- In the summable regime, every superlevel set `{z : X | ε ≤ delta X D z}` (`ε > 0`) is finite.
-/
theorem finite_superlevel_delta_of_summable_treeAlpha {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) (p D : ℝ)
    (hsum : Summable (treeAlpha k (sphericalRep G o m) p)) {ε : ℝ} (hε : 0 < ε) :
    let _ : MetricSpace X :=
      canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
    {z : X | ε ≤ delta X D z}.Finite := by
  let _ : MetricSpace X := canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
  change {z : X | ε ≤ delta X D z}.Finite
  by_cases hD : D ≤ 0
  · refine Set.Finite.subset Set.finite_empty fun z hz ↦ ?_
    have h0 : delta X D z = 0 := by simp [delta_def, ENNReal.ofReal_of_nonpos hD]
    linarith [Set.mem_ofPred.mp hz]
  have hD_nn : 0 ≤ D := (not_le.mp hD).le
  have hne : (cauchyBoundary X).Nonempty :=
    (cauchyBoundary_nonempty_iff_summable_treeAlpha hG hm hm_symm p).mpr hsum
  let a := treeEdgeSeq k (sphericalRep G o m) p
  have hsum_edge : Summable a :=
    (summable_treeEdgeSeq_iff_summable_treeAlpha k (sphericalRep G o m) p).mpr hsum
  have htend_tail : Tendsto (fun n : ℕ ↦ ∑' j : ℕ, a (n + j)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ (∑' j : ℕ, a j) - ∑ i ∈ Finset.range n, a i) atTop (𝓝 0) := by
      simpa [sub_self] using
        (tendsto_const_nhds (x := ∑' j : ℕ, a j)).sub hsum_edge.hasSum.tendsto_sum_nat
    refine hsub.congr fun n ↦ ?_
    have hsplit := hsum_edge.sum_add_tsum_nat_add n
    have heq : (∑' i : ℕ, a (i + n)) = ∑' j : ℕ, a (n + j) :=
      tsum_congr fun j ↦ congrArg a (Nat.add_comm j n)
    linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_tail ε hε
  have hfin_ball : (⋃ n ∈ Finset.range N, {z : X | G.toSimpleGraph.dist o z = n}).Finite :=
    (Finset.range N).finite_toSet.biUnion fun n _ ↦
      finite_sphere_of_isLocallyFinite G hG.isTree.connected hG.isLocallyFinite o n
  refine hfin_ball.subset fun z hz ↦ ?_
  simp only [Set.mem_ofPred_eq] at hz
  rw [delta_eq_min_infDist X hD_nn hne z] at hz
  have hinf := infDist_cauchyBoundary_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum (x := z) rfl
  dsimp only at hinf
  have hle_tail : ε ≤ ∑' j : ℕ, a (G.toSimpleGraph.dist o z + j) :=
    hz.trans ((min_le_left _ _).trans_eq hinf)
  have hlt_N : G.toSimpleGraph.dist o z < N := by
    by_contra hge
    have hlt := hN (G.toSimpleGraph.dist o z) (not_lt.mp hge)
    have hm_nn : ∀ l, 0 ≤ sphericalRep G o m l := fun l ↦
      (sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm l).le
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg fun j ↦ treeEdgeSeq_nonneg k hm_nn p _)] at hlt
    linarith
  exact Set.mem_biUnion (Finset.mem_range.mpr hlt_N) rfl

/-- Exact edge-ratio characterization for `delta X D` (`D ≥ ∑' j, treeEdgeSeq ... j`) in terms of
`treeEdgeSeq`: `sup_{y ~ z} δ(y) / δ(z) < ∞` iff
`sup_n treeEdgeSeq(n) / ∑'_{j} treeEdgeSeq(n + 1 + j) < ∞`. -/
theorem adj_ratio_delta_bdd_iff_treeEdgeSeq {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) (p : ℝ)
    (hsum : Summable (treeAlpha k (sphericalRep G o m) p)) {D : ℝ}
    (hD : (∑' j : ℕ, treeEdgeSeq k (sphericalRep G o m) p j) ≤ D) :
    let _ : MetricSpace X :=
      canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
    (∃ K' : ℝ, ∀ y z, G.Adj y z → delta X D y / delta X D z ≤ K') ↔
      ∃ C : ℝ, ∀ n : ℕ,
        treeEdgeSeq k (sphericalRep G o m) p n /
          (∑' j : ℕ, treeEdgeSeq k (sphericalRep G o m) p (n + 1 + j)) ≤ C := by
  let _ : MetricSpace X := canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
  change (∃ K' : ℝ, ∀ y z, G.Adj y z → delta X D y / delta X D z ≤ K') ↔ _
  let a := treeEdgeSeq k (sphericalRep G o m) p
  let s : ℕ → ℝ := fun n ↦ ∑' j : ℕ, a (n + j)
  have hm_pos : ∀ l, 0 < sphericalRep G o m l :=
    sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm
  have ha_pos : ∀ l, 0 < a l := treeEdgeSeq_pos hG.k_pos hm_pos p
  have hsum_a := (summable_treeEdgeSeq_iff_summable_treeAlpha k (sphericalRep G o m) p).mpr hsum
  have hs_succ : ∀ n, s n = a n + s (n + 1) := fun n ↦ tsum_nat_shift_succ hsum_a n
  have hs_pos : ∀ n, 0 < s n := fun n ↦ by
    rw [hs_succ n]; exact add_pos_of_pos_of_nonneg (ha_pos n) (tsum_nonneg fun j ↦ (ha_pos _).le)
  have hs_rat : ∀ n, s n / s (n + 1) = 1 + a n / s (n + 1) := fun n ↦ by
    rw [hs_succ n, add_div, div_self (hs_pos (n + 1)).ne', add_comm]
  constructor
  · rintro ⟨K', hK'⟩
    refine ⟨K' - 1, fun n ↦ ?_⟩
    obtain ⟨y, hy⟩ := exists_dist_eq_of_isSphericallySymmetricTree hG n
    obtain ⟨γ, hγ⟩ := exists_isDownrayFrom_of_isSphericallySymmetricTree hG y
    let z := γ 1
    have hchild : hG.isTree.IsChild o y z := hγ.1 ▸ hγ.2 0
    have hadj : G.Adj y z :=
      G.toSimpleGraph_adj.mp (hG.isTree.isChild_iff_adj_and_dist_eq.mp hchild).1
    have hz : G.toSimpleGraph.dist o z = n + 1 := by
      rw [(hG.isTree.isChild_iff_adj_and_dist_eq.mp hchild).2, hy]
    have hdy := delta_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum hD hy
    have hdz := delta_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum hD hz
    dsimp only at hdy hdz
    have hbound := hK' y z hadj
    rw [hdy, hdz] at hbound; change s n / s (n + 1) ≤ K' at hbound; rw [hs_rat n] at hbound
    linarith
  · rintro ⟨C, hC⟩
    refine ⟨max 1 (1 + C), fun y z hadj ↦ ?_⟩
    rcases (hG.isTree.adj_iff_isChild_or_isChild (o := o)).mp
        (G.toSimpleGraph_adj.mpr hadj) with hyz | hzy
    · let n := G.toSimpleGraph.dist o y
      have hz : G.toSimpleGraph.dist o z = n + 1 :=
        (hG.isTree.isChild_iff_adj_and_dist_eq.mp hyz).2
      have hdy := delta_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum hD (x := y) (n := n) rfl
      have hdz := delta_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum hD hz
      dsimp only at hdy hdz; rw [hdy, hdz]
      change s n / s (n + 1) ≤ max 1 (1 + C); rw [hs_rat n]
      exact (by linarith [hC n] : 1 + a n / s (n + 1) ≤ 1 + C).trans (le_max_right _ _)
    · let n := G.toSimpleGraph.dist o z
      have hy : G.toSimpleGraph.dist o y = n + 1 :=
        (hG.isTree.isChild_iff_adj_and_dist_eq.mp hzy).2
      have hdy := delta_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum hD hy
      have hdz := delta_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum hD (x := z) (n := n) rfl
      dsimp only at hdy hdz; rw [hdy, hdz]
      change s (n + 1) / s n ≤ max 1 (1 + C)
      exact ((div_le_one (hs_pos n)).mpr (by rw [hs_succ n]; linarith [ha_pos n])).trans
        (le_max_left _ _)

/-- Equivalent edge-ratio characterization in terms of `treeAlpha` for `n ≥ 1`. -/
theorem adj_ratio_delta_bdd_iff_treeAlpha {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) (p : ℝ)
    (hsum : Summable (treeAlpha k (sphericalRep G o m) p)) {D : ℝ}
    (hD : (∑' j : ℕ, treeEdgeSeq k (sphericalRep G o m) p j) ≤ D) :
    let _ : MetricSpace X :=
      canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
    (∃ K' : ℝ, ∀ y z, G.Adj y z → delta X D y / delta X D z ≤ K') ↔
      ∃ C : ℝ, ∀ n ≥ 1,
        treeAlpha k (sphericalRep G o m) p n /
          (∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + 1 + j)) ≤ C := by
  let _ : MetricSpace X := canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
  change (∃ K' : ℝ, ∀ y z, G.Adj y z → delta X D y / delta X D z ≤ K') ↔ _
  have hiff_edge := adj_ratio_delta_bdd_iff_treeEdgeSeq hG hm hm_symm p hsum hD
  dsimp only at hiff_edge; rw [hiff_edge]
  have htail_eq : ∀ n : ℕ,
      (∑' j : ℕ, treeEdgeSeq k (sphericalRep G o m) p (n + 1 + j)) =
        ∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + 1 + j) := fun n ↦
    tsum_congr fun j ↦ treeEdgeSeq_eq_treeAlpha_of_pos k _ p (by omega)
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n hn ↦ ?_⟩
    rw [← treeEdgeSeq_eq_treeAlpha_of_pos k _ p hn, ← htail_eq n]; exact hC n
  · rintro ⟨C, hC⟩
    let r₀ := treeEdgeSeq k (sphericalRep G o m) p 0 /
      (∑' j : ℕ, treeEdgeSeq k (sphericalRep G o m) p (0 + 1 + j))
    refine ⟨max C r₀, fun n ↦ ?_⟩
    cases n with
    | zero => exact le_max_right C r₀
    | succ n =>
      rw [treeEdgeSeq_succ, htail_eq (n + 1)]
      exact (hC (n + 1) (Nat.succ_pos n)).trans (le_max_left C r₀)

/-- Root cutoff comparison: if one instead truncates at
`D₁ = ∑' j, treeAlpha k (sphericalRep G o m) p (j + 1)`, then `delta X D₁` still equals
`∑' j, treeAlpha ... (n + j)` for all `x` with `d(o, x) = n ≥ 1`, whereas
`delta X D₁ o = delta X D₁ y = D₁` for every `y ∈ S_1`, so `pGrad G m p (delta X D₁) o = 0`. -/
theorem delta_cutoff_tail_and_pGrad_root_zero {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p : ℝ} (hp : 0 < p)
    (hsum : Summable (treeAlpha k (sphericalRep G o m) p)) :
    let _ : MetricSpace X :=
      canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
    let D₁ : ℝ := ∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (j + 1)
    (∀ {x : X} {n : ℕ}, G.toSimpleGraph.dist o x = n → 1 ≤ n →
        delta X D₁ x = ∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + j)) ∧
      delta X D₁ o = D₁ ∧
      (∀ y : X, G.toSimpleGraph.dist o y = 1 → delta X D₁ y = D₁) ∧
      pGrad G m p (delta X D₁) o = 0 := by
  let _ : MetricSpace X :=
    canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
  let m_rad := sphericalRep G o m
  let D₁ : ℝ := ∑' j : ℕ, treeAlpha k m_rad p (j + 1)
  change (∀ {x : X} {n : ℕ}, G.toSimpleGraph.dist o x = n → 1 ≤ n →
        delta X D₁ x = ∑' j : ℕ, treeAlpha k m_rad p (n + j)) ∧
      delta X D₁ o = D₁ ∧
      (∀ y : X, G.toSimpleGraph.dist o y = 1 → delta X D₁ y = D₁) ∧
      pGrad G m p (delta X D₁) o = 0
  have hm_pos : ∀ l, 0 < m_rad l := sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm
  have hsum_edge := (summable_treeEdgeSeq_iff_summable_treeAlpha k m_rad p).mpr hsum
  have hD₁_eq : D₁ = ∑' j : ℕ, treeEdgeSeq k m_rad p (1 + j) :=
    tsum_congr fun j ↦ by rw [Nat.add_comm 1 j]; rfl
  have hD₁_nn : 0 ≤ D₁ := tsum_nonneg fun j ↦ (treeAlpha_pos k hm_pos p (j + 1)).le
  have hne : (cauchyBoundary X).Nonempty :=
    (cauchyBoundary_nonempty_iff_summable_treeAlpha hG hm hm_symm p).mpr hsum
  have hge1 : ∀ {x : X} {n : ℕ}, G.toSimpleGraph.dist o x = n → 1 ≤ n →
      delta X D₁ x = ∑' j : ℕ, treeAlpha k m_rad p (n + j) := by
    intro x n hx hn
    have hinf := infDist_cauchyBoundary_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum hx
    dsimp only at hinf
    have heq_n : (∑' j : ℕ, treeEdgeSeq k m_rad p (n + j)) =
        ∑' j : ℕ, treeAlpha k m_rad p (n + j) :=
      tsum_congr fun j ↦ treeEdgeSeq_eq_treeAlpha_of_pos k m_rad p (by omega)
    have hle_D₁ : (∑' j : ℕ, treeAlpha k m_rad p (n + j)) ≤ D₁ := by
      have hs1 : Summable fun j : ℕ ↦ treeAlpha k m_rad p (j + 1) :=
        (summable_nat_add_iff 1).mpr hsum
      have hshift := tsum_nat_shift_le (fun j ↦ (treeAlpha_pos k hm_pos p (j + 1)).le) hs1 (n - 1)
      refine le_trans (le_of_eq ?_) hshift
      exact tsum_congr fun j ↦ congrArg (treeAlpha k m_rad p) (by omega)
    rw [delta_eq_min_infDist X hD₁_nn hne x, hinf, heq_n, min_eq_left hle_D₁]
  have hroot : delta X D₁ o = D₁ := by
    have hinf := infDist_cauchyBoundary_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum
      (SimpleGraph.dist_self : G.toSimpleGraph.dist o o = 0)
    dsimp only at hinf; simp only [zero_add] at hinf
    have hsplit := hsum_edge.tsum_eq_zero_add
    have htail1 : (∑' j : ℕ, treeEdgeSeq k m_rad p (j + 1)) = D₁ :=
      tsum_congr fun j ↦ rfl
    rw [delta_eq_min_infDist X hD₁_nn hne o, hinf, hsplit, htail1, min_eq_right_iff]
    linarith [treeEdgeSeq_pos hG.k_pos hm_pos p 0]
  have hS1 : ∀ y : X, G.toSimpleGraph.dist o y = 1 → delta X D₁ y = D₁ := fun y hy ↦ by
    rw [hge1 hy le_rfl]
    exact tsum_congr fun j ↦ congrArg (treeAlpha k m_rad p) (Nat.add_comm 1 j)
  refine ⟨hge1, hroot, hS1, ?_⟩
  have hterm0 : (fun y ↦ ENNReal.ofReal (G.b o y * |delta X D₁ o - delta X D₁ y| ^ p)) =
      fun _ ↦ 0 := by
    ext y
    by_cases hadj : G.Adj o y
    · have hy1 : G.toSimpleGraph.dist o y = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (G.toSimpleGraph_adj.mpr hadj)
      rw [hroot, hS1 y hy1, sub_self, abs_zero, Real.zero_rpow hp.ne', mul_zero,
        ENNReal.ofReal_zero]
    · simp [G.b_eq_zero_of_not_adj hadj]
  rw [pGrad_def, pGradENN_def, hterm0, tsum_zero, mul_zero,
    ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp), ENNReal.toReal_zero]

private lemma pGrad_rpow_of_isSphericallySymmetric_aux {G : WeightedGraph X} (htree : G.IsTree)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 0 < p) (o : X) {f : X → ℝ}
    (hf_dom : InFormalDomain G (p + 1) f) (hf_symm : IsSphericallySymmetric G o f) (x : X) :
    let f' := sphericalRep G o f
    let n := G.toSimpleGraph.dist o x
    pGrad G m p f x ^ p =
      (degPlus G o x / m x) * |f' n - f' (n + 1)| ^ p +
        (degMinus G o x / m x) * |f' n - f' (n - 1)| ^ p := by
  intro f' n
  let cp : ℝ := |f' n - f' (n + 1)| ^ p
  let cm : ℝ := |f' n - f' (n - 1)| ^ p
  let tp : X → ℝ := fun y ↦ (if G.toSimpleGraph.dist o y = n + 1 then G.b x y else 0) * cp
  let tm : X → ℝ := fun y ↦ (if G.toSimpleGraph.dist o y + 1 = n then G.b x y else 0) * cm
  have hfx : f x = f' n := (sphericalRep_eq_of_isSphericallySymmetric G hf_symm rfl).symm
  have hterm : ∀ y, G.b x y * |f x - f y| ^ p = tp y + tm y := fun y ↦ by
    by_cases hadj : G.Adj x y
    · rcases (htree.adj_iff_isChild_or_isChild (o := o)).mp
        (G.toSimpleGraph_adj.mpr hadj) with hxy | hyx
      · have hd : G.toSimpleGraph.dist o y = n + 1 := (htree.isChild_iff_adj_and_dist_eq.mp hxy).2
        have hfy : f y = f' (n + 1) :=
          (sphericalRep_eq_of_isSphericallySymmetric G hf_symm hd).symm
        have hne : ¬ (n + 1 + 1 = n) := by omega
        simp [tp, tm, hd, hne, cp, hfx, hfy]
      · have hd : G.toSimpleGraph.dist o x = G.toSimpleGraph.dist o y + 1 :=
          (htree.isChild_iff_adj_and_dist_eq.mp hyx).2
        have hsub : G.toSimpleGraph.dist o y = n - 1 := by omega
        have hfy : f y = f' (n - 1) :=
          (sphericalRep_eq_of_isSphericallySymmetric G hf_symm hsub).symm
        have h1 : G.toSimpleGraph.dist o y + 1 = n := hd.symm
        have hne : G.toSimpleGraph.dist o y ≠ n + 1 := by omega
        simp [tp, tm, h1, hne, cm, hfx, hfy]
    · simp [tp, tm, G.b_eq_zero_of_not_adj hadj]
  rw [pGrad_rpow_eq_tsum G hm hp hf_dom x, tsum_congr hterm,
    ((summable_degPlus_term G o x).mul_right cp).tsum_add
      ((summable_degMinus_term G o x).mul_right cm), tsum_mul_right, tsum_mul_right,
    ← degPlus_def, ← degMinus_eq_tsum]
  simp only [cp, cm, div_eq_inv_mul]; ring

private lemma sphericalRep_delta_eq_tsum_treeEdgeSeq {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) (p : ℝ)
    (hsum : Summable (treeAlpha k (sphericalRep G o m) p)) {D : ℝ}
    (hD : (∑' j : ℕ, treeEdgeSeq k (sphericalRep G o m) p j) ≤ D) (n : ℕ) :
    let _ : MetricSpace X :=
      canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
    sphericalRep G o (delta X D) n =
      ∑' j : ℕ, treeEdgeSeq k (sphericalRep G o m) p (n + j) := by
  let _ : MetricSpace X :=
    canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
  change sphericalRep G o (delta X D) n = _
  have hsymm := isSphericallySymmetric_delta hG hm hm_symm p D
  dsimp only at hsymm
  obtain ⟨x, hx⟩ := exists_dist_eq_of_isSphericallySymmetricTree hG n
  rw [sphericalRep_eq_of_isSphericallySymmetric G hsymm hx]
  exact delta_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum hD hx

/-- Exact root $p$-gradient formula and strict positivity `0 < pGrad G m p (delta X D) o` when
`0 < p` and `D ≥ ∑' j, treeEdgeSeq k (sphericalRep G o m) p j`. -/
theorem pGrad_delta_root_pos {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p : ℝ} (hp : 0 < p)
    (hsum : Summable (treeAlpha k (sphericalRep G o m) p)) {D : ℝ}
    (hD : (∑' j : ℕ, treeEdgeSeq k (sphericalRep G o m) p j) ≤ D) :
    let _ : MetricSpace X :=
      canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
    pGrad G m p (delta X D) o ^ p =
        (k 0 : ℝ) * treeEdgeSeq k (sphericalRep G o m) p 0 ^ p / m o ∧
      0 < pGrad G m p (delta X D) o := by
  let _ : MetricSpace X :=
    canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
  change pGrad G m p (delta X D) o ^ p = _ ∧ 0 < pGrad G m p (delta X D) o
  have hm_pos : ∀ l, 0 < sphericalRep G o m l :=
    sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm
  have hsum_edge := (summable_treeEdgeSeq_iff_summable_treeAlpha k (sphericalRep G o m) p).mpr hsum
  have hD_pos : 0 < D := lt_of_lt_of_le (by
    rw [hsum_edge.tsum_eq_zero_add]
    exact add_pos_of_pos_of_nonneg (treeEdgeSeq_pos hG.k_pos hm_pos p 0)
      (tsum_nonneg fun j ↦ (treeEdgeSeq_pos hG.k_pos hm_pos p _).le)) hD
  have hdom : InFormalDomain G (p + 1) (delta X D) :=
    inFormalDomain_of_bdd G (by linarith) fun z ↦
      (abs_of_nonneg (delta_nonneg X D z)).symm ▸ delta_le X hD_pos.le z
  have hgrad := pGrad_rpow_of_isSphericallySymmetric_aux hG.isTree hm hp o hdom
    (isSphericallySymmetric_delta hG hm hm_symm p D) o
  dsimp only at hgrad
  rw [SimpleGraph.dist_self, degMinus_root, zero_div, zero_mul, add_zero, hG.degPlus_eq o,
    SimpleGraph.dist_self] at hgrad
  have hf0 := sphericalRep_delta_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum hD 0
  have hf1 := sphericalRep_delta_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum hD 1
  dsimp only at hf0 hf1
  have hdiff : sphericalRep G o (delta X D) 0 - sphericalRep G o (delta X D) 1 =
      treeEdgeSeq k (sphericalRep G o m) p 0 := by
    rw [hf0, hf1, tsum_nat_shift_succ hsum_edge 0]; simp only [zero_add]; ring
  rw [hdiff, abs_of_pos (treeEdgeSeq_pos hG.k_pos hm_pos p 0), div_mul_eq_mul_div] at hgrad
  have hrpow_pos : 0 < pGrad G m p (delta X D) o ^ p := by
    rw [hgrad]
    exact div_pos (mul_pos (Nat.cast_pos.mpr (hG.k_pos 0))
      (Real.rpow_pos_of_pos (treeEdgeSeq_pos hG.k_pos hm_pos p 0) p)) (hm o)
  refine ⟨hgrad, ?_⟩
  by_contra hle
  have h0 : pGrad G m p (delta X D) o = 0 :=
    le_antisymm (not_lt.mp hle) (pGrad_nonneg G m p _ o)
  rw [h0, Real.zero_rpow hp.ne'] at hrpow_pos
  exact lt_irrefl 0 hrpow_pos

/-- Closed-form $p$-gradient of `delta X D` when `sphericalRep G o m` is antitone and `k` is
monotone (`0 < p`, `D ≥ ∑' j, treeAlpha k (sphericalRep G o m) p j`), both at the root `o` and at
every vertex `x` with `d(o, x) = n ≥ 1`. -/
theorem pGrad_rpow_delta_of_antitone_monotone {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p : ℝ} (hp : 0 < p)
    (hm_anti : Antitone (sphericalRep G o m)) (hk_mono : Monotone k)
    (hsum : Summable (treeAlpha k (sphericalRep G o m) p)) {D : ℝ}
    (hD : (∑' j : ℕ, treeAlpha k (sphericalRep G o m) p j) ≤ D) :
    let _ : MetricSpace X :=
      canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
    let m_rad := sphericalRep G o m
    pGrad G m p (delta X D) o ^ p = (k 0 : ℝ) * m_rad 1 / (m_rad 0 * (k 1 + 1 : ℝ)) ∧
      ∀ {x : X} {n : ℕ}, G.toSimpleGraph.dist o x = n → 1 ≤ n →
        pGrad G m p (delta X D) x ^ p =
          (k n : ℝ) * m_rad (n + 1) / (m_rad n * (k (n + 1) + 1 : ℝ)) + 1 / (k n + 1 : ℝ) := by
  let _ : MetricSpace X :=
    canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
  set m_rad := sphericalRep G o m
  change pGrad G m p (delta X D) o ^ p = _ ∧ _
  have hm_pos : ∀ l, 0 < m_rad l := sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm
  have hm_nn : ∀ l, 0 ≤ m_rad l := fun l ↦ (hm_pos l).le
  have heq : treeEdgeSeq k m_rad p = treeAlpha k m_rad p :=
    funext (treeEdgeSeq_eq_treeAlpha_of_antitone_monotone hG.k_pos hm_nn hp hm_anti hk_mono)
  have hD_edge : (∑' j : ℕ, treeEdgeSeq k m_rad p j) ≤ D := heq ▸ hD
  have hsum_edge := (summable_treeEdgeSeq_iff_summable_treeAlpha k m_rad p).mpr hsum
  have hα_pow : ∀ l : ℕ, treeEdgeSeq k m_rad p l ^ p = m_rad (l + 1) / (k (l + 1) + 1 : ℝ) := by
    intro l
    rw [heq, treeAlpha_eq_of_antitone_monotone hm_nn hp hm_anti hk_mono l,
      ← Real.rpow_mul (div_nonneg (hm_nn (l + 1)) (by positivity)),
      one_div_mul_cancel hp.ne', Real.rpow_one]
  refine ⟨?_, ?_⟩
  · have hr := pGrad_delta_root_pos hG hm hm_symm hp hsum hD_edge
    dsimp only at hr; obtain ⟨hroot, -⟩ := hr
    have hmo : m o = m_rad 0 :=
      (sphericalRep_eq_of_isSphericallySymmetric G hm_symm SimpleGraph.dist_self).symm
    rw [hroot, hα_pow 0, hmo]
    field_simp [(hm_pos 0).ne']
  · intro x n hx hn
    have hD_pos : 0 < D := lt_of_lt_of_le (by
      rw [hsum_edge.tsum_eq_zero_add]
      exact add_pos_of_pos_of_nonneg (treeEdgeSeq_pos hG.k_pos hm_pos p 0)
        (tsum_nonneg fun j ↦ (treeEdgeSeq_pos hG.k_pos hm_pos p _).le)) hD_edge
    have hdom : InFormalDomain G (p + 1) (delta X D) :=
      inFormalDomain_of_bdd G (by linarith) fun z ↦
        (abs_of_nonneg (delta_nonneg X D z)).symm ▸ delta_le X hD_pos.le z
    have hgrad := pGrad_rpow_of_isSphericallySymmetric_aux hG.isTree hm hp o hdom
      (isSphericallySymmetric_delta hG hm hm_symm p D) x
    dsimp only at hgrad
    have hmx : m x = m_rad n := (sphericalRep_eq_of_isSphericallySymmetric G hm_symm hx).symm
    have hdm : degMinus G o x = 1 :=
      (deg_of_dist_pos_of_isSphericallySymmetricTree hG hx hn).1
    have hfn := sphericalRep_delta_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum hD_edge n
    have hfn1 := sphericalRep_delta_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum hD_edge (n + 1)
    have hfn_1 := sphericalRep_delta_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum hD_edge (n - 1)
    dsimp only at hfn hfn1 hfn_1
    have hdiff1 : sphericalRep G o (delta X D) n - sphericalRep G o (delta X D) (n + 1) =
        treeEdgeSeq k m_rad p n := by
      rw [hfn, hfn1, tsum_nat_shift_succ hsum_edge n]; ring
    have hdiff2 : sphericalRep G o (delta X D) n - sphericalRep G o (delta X D) (n - 1) =
        -treeEdgeSeq k m_rad p (n - 1) := by
      have hs := tsum_nat_shift_succ hsum_edge (n - 1)
      have hn_eq : n - 1 + 1 = n := by omega
      rw [hn_eq] at hs; rw [hfn, hfn_1, hs]; ring
    have hn_eq : n - 1 + 1 = n := by omega
    rw [hG.degPlus_eq x, hx, hdm, hmx, hdiff1, hdiff2, abs_neg,
      abs_of_pos (treeEdgeSeq_pos hG.k_pos hm_pos p n),
      abs_of_pos (treeEdgeSeq_pos hG.k_pos hm_pos p (n - 1)),
      hα_pow n, hα_pow (n - 1), hn_eq] at hgrad
    rw [hgrad]; field_simp [(hm_pos n).ne']

/-- Closed-form formal $p$-Laplacian of `delta X D` when `sphericalRep G o m` is antitone and `k`
is monotone (`1 ≤ p`, `0 < p`, `D ≥ ∑' j, treeAlpha k (sphericalRep G o m) p j`), both at the
root `o` and at every vertex `x` with `d(o, x) = n ≥ 1`. -/
theorem pLaplacian_delta_of_antitone_monotone {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p : ℝ} (hp : 1 ≤ p)
    (hm_anti : Antitone (sphericalRep G o m)) (hk_mono : Monotone k)
    (hsum : Summable (treeAlpha k (sphericalRep G o m) p)) {D : ℝ}
    (hD : (∑' j : ℕ, treeAlpha k (sphericalRep G o m) p j) ≤ D) :
    let _ : MetricSpace X :=
      canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
    let m_rad := sphericalRep G o m
    pLaplacian G m p (delta X D) o =
        (k 0 : ℝ) * m_rad 1 ^ ((p - 1) / p) / (m_rad 0 * (k 1 + 1 : ℝ) ^ ((p - 1) / p)) ∧
      ∀ {x : X} {n : ℕ}, G.toSimpleGraph.dist o x = n → 1 ≤ n →
        pLaplacian G m p (delta X D) x =
          (k n : ℝ) * m_rad (n + 1) ^ ((p - 1) / p) /
              (m_rad n * (k (n + 1) + 1 : ℝ) ^ ((p - 1) / p)) -
            1 / ((k n + 1 : ℝ) ^ ((p - 1) / p) * m_rad n ^ (1 / p)) := by
  let _ : MetricSpace X :=
    canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
  set m_rad := sphericalRep G o m
  change pLaplacian G m p (delta X D) o = _ ∧ _
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hm_pos : ∀ l, 0 < m_rad l := sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm
  have hm_nn : ∀ l, 0 ≤ m_rad l := fun l ↦ (hm_pos l).le
  have heq : treeEdgeSeq k m_rad p = treeAlpha k m_rad p :=
    funext (treeEdgeSeq_eq_treeAlpha_of_antitone_monotone hG.k_pos hm_nn hp0 hm_anti hk_mono)
  have hD_edge : (∑' j : ℕ, treeEdgeSeq k m_rad p j) ≤ D := heq ▸ hD
  have hsum_edge := (summable_treeEdgeSeq_iff_summable_treeAlpha k m_rad p).mpr hsum
  have hD_pos : 0 < D := lt_of_lt_of_le (by
    rw [hsum_edge.tsum_eq_zero_add]
    exact add_pos_of_pos_of_nonneg (treeEdgeSeq_pos hG.k_pos hm_pos p 0)
      (tsum_nonneg fun j ↦ (treeEdgeSeq_pos hG.k_pos hm_pos p _).le)) hD_edge
  have hdom : InFormalDomain G p (delta X D) :=
    inFormalDomain_of_bdd G hp fun z ↦
      (abs_of_nonneg (delta_nonneg X D z)).symm ▸ delta_le X hD_pos.le z
  have hsymm := isSphericallySymmetric_delta hG hm hm_symm p D
  dsimp only at hsymm
  have hpow_sub : ∀ {a : ℝ}, 0 < a → a * |a| ^ (p - 2) = a ^ (p - 1) := fun {a} ha ↦ by
    rw [abs_of_pos ha]
    conv_lhs => lhs; rw [← Real.rpow_one a]
    rw [← Real.rpow_add ha]; ring_nf
  have hα_p1 : ∀ l : ℕ, treeEdgeSeq k m_rad p l ^ (p - 1) =
      m_rad (l + 1) ^ ((p - 1) / p) / (k (l + 1) + 1 : ℝ) ^ ((p - 1) / p) := fun l ↦ by
    rw [heq, treeAlpha_eq_of_antitone_monotone hm_nn hp0 hm_anti hk_mono l,
      ← Real.rpow_mul (div_nonneg (hm_nn (l + 1)) (by positivity)),
      show 1 / p * (p - 1) = (p - 1) / p by ring,
      Real.div_rpow (hm_nn (l + 1)) (by positivity)]
  refine ⟨?_, ?_⟩
  · have hlap := pLaplacian_of_isSphericallySymmetric_root G hG.isTree.connected hm hp o hdom hsymm
    have hf0 := sphericalRep_delta_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum hD_edge 0
    have hf1 := sphericalRep_delta_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum hD_edge 1
    dsimp only at hf0 hf1
    have hdiff : sphericalRep G o (delta X D) 0 - sphericalRep G o (delta X D) 1 =
        treeEdgeSeq k m_rad p 0 := by
      rw [hf0, hf1, tsum_nat_shift_succ hsum_edge 0]; simp only [zero_add]; ring
    have hmo : m o = m_rad 0 :=
      (sphericalRep_eq_of_isSphericallySymmetric G hm_symm SimpleGraph.dist_self).symm
    rw [hlap, hG.degPlus_eq o, SimpleGraph.dist_self, hmo, hdiff, mul_assoc,
      hpow_sub (treeEdgeSeq_pos hG.k_pos hm_pos p 0), hα_p1 0]
    field_simp [(hm_pos 0).ne']
  · intro x n hx hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hlap := pLaplacian_of_isSphericallySymmetric_succ G hG.isTree.connected hm hp o
      hdom hsymm hx
    have hfn := sphericalRep_delta_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum hD_edge (d + 1)
    have hfn1 := sphericalRep_delta_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum hD_edge (d + 2)
    have hfn_1 := sphericalRep_delta_eq_tsum_treeEdgeSeq hG hm hm_symm p hsum hD_edge d
    dsimp only at hfn hfn1 hfn_1
    have hdiff1 : sphericalRep G o (delta X D) (d + 1) - sphericalRep G o (delta X D) (d + 2) =
        treeEdgeSeq k m_rad p (d + 1) := by
      rw [hfn, hfn1, tsum_nat_shift_succ hsum_edge (d + 1)]; ring
    have hdiff2 : sphericalRep G o (delta X D) (d + 1) - sphericalRep G o (delta X D) d =
        -treeEdgeSeq k m_rad p d := by
      rw [hfn, hfn_1, tsum_nat_shift_succ hsum_edge d]; ring
    have hmx : m x = m_rad (d + 1) :=
      (sphericalRep_eq_of_isSphericallySymmetric G hm_symm hx).symm
    have hdm : degMinus G o x = 1 :=
      (deg_of_dist_pos_of_isSphericallySymmetricTree hG hx (Nat.succ_pos d)).1
    have hm_split : m_rad (d + 1) =
        m_rad (d + 1) ^ ((p - 1) / p) * m_rad (d + 1) ^ (1 / p) := by
      rw [← Real.rpow_add (hm_pos (d + 1)),
        show (p - 1) / p + 1 / p = 1 by field_simp [hp0.ne']; ring, Real.rpow_one]
    rw [hlap, hG.degPlus_eq x, hx, hdm, hmx, hdiff1, hdiff2, abs_neg]
    have ht1 : (k (d + 1) : ℝ) / m_rad (d + 1) * treeEdgeSeq k m_rad p (d + 1) *
          |treeEdgeSeq k m_rad p (d + 1)| ^ (p - 2) =
        (k (d + 1) : ℝ) * m_rad (d + 2) ^ ((p - 1) / p) /
          (m_rad (d + 1) * (k (d + 2) + 1 : ℝ) ^ ((p - 1) / p)) := by
      rw [mul_assoc, hpow_sub (treeEdgeSeq_pos hG.k_pos hm_pos p (d + 1)), hα_p1 (d + 1)]
      field_simp [(hm_pos (d + 1)).ne']
    have ht2 : 1 / m_rad (d + 1) * (-treeEdgeSeq k m_rad p d) *
          |treeEdgeSeq k m_rad p d| ^ (p - 2) =
        -(1 / ((k (d + 1) + 1 : ℝ) ^ ((p - 1) / p) * m_rad (d + 1) ^ (1 / p))) := by
      have hp_d := hpow_sub (treeEdgeSeq_pos hG.k_pos hm_pos p d)
      rw [show 1 / m_rad (d + 1) * (-treeEdgeSeq k m_rad p d) *
            |treeEdgeSeq k m_rad p d| ^ (p - 2) =
          -(1 / m_rad (d + 1) * (treeEdgeSeq k m_rad p d *
            |treeEdgeSeq k m_rad p d| ^ (p - 2))) by ring,
        hp_d, hα_p1 d]
      congr 1
      have hpos1 : (m_rad (d + 1) ^ ((p - 1) / p)) ≠ 0 :=
        (Real.rpow_pos_of_pos (hm_pos (d + 1)) _).ne'
      have hpos2 : (m_rad (d + 1) ^ (1 / p)) ≠ 0 :=
        (Real.rpow_pos_of_pos (hm_pos (d + 1)) _).ne'
      conv_lhs => lhs; rhs; rw [hm_split]
      field_simp [hpos1, hpos2]
    rw [ht1, ht2, sub_eq_add_neg]; rfl

/-- Ready-to-apply boundary Hardy inequality and `H_0^{1,p}(X, m)` characterization on a
spherically symmetric tree with antitone `m` and monotone `k` when `treeAlpha` is summable,
the tail ratio is bounded, the radial $p$-gradient is bounded away from zero, and the radial
$p$-Laplacian is nonnegative for all `n ≥ N`. -/
theorem hardy_and_inH01p_iff_of_isSphericallySymmetricTree {G : WeightedGraph X} {o : X}
    {k : ℕ → ℕ} (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p : ℝ} (hp : 1 < p)
    (hm_anti : Antitone (sphericalRep G o m)) (hk_mono : Monotone k)
    (hsum : Summable (treeAlpha k (sphericalRep G o m) p))
    (hratio : ∃ C : ℝ, ∀ n ≥ 1,
      treeAlpha k (sphericalRep G o m) p n /
        (∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + 1 + j)) ≤ C)
    (hgrad : ∃ c₁ > 0, ∀ n ≥ 1,
      c₁ ≤ (k n : ℝ) * sphericalRep G o m (n + 1) /
        (sphericalRep G o m n * (k (n + 1) + 1 : ℝ)) + 1 / (k n + 1 : ℝ))
    (hlap : ∃ N ≥ 1, ∀ n ≥ N,
      0 ≤ (k n : ℝ) * sphericalRep G o m (n + 1) ^ ((p - 1) / p) /
          (sphericalRep G o m n * (k (n + 1) + 1 : ℝ) ^ ((p - 1) / p)) -
        1 / ((k n + 1 : ℝ) ^ ((p - 1) / p) * sphericalRep G o m n ^ (1 / p))) :
    let δ_rad : X → ℝ := fun x ↦
      ∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (G.toSimpleGraph.dist o x + j)
    (∃ C' > 0, ∀ f, InH01p G m p f →
        Summable (fun x ↦ |f x / δ_rad x| ^ p * m x) ∧
          C' * ∑' x, |f x / δ_rad x| ^ p * m x ≤ pEnergy G p f + ellPNorm m p f ^ p) ∧
      ∀ f, InH01p G m p f ↔ InH1p G m p f ∧ MemEllP m p (fun x ↦ f x / δ_rad x) := by
  classical
  let _ : MetricSpace X :=
    canonicalPathMetricSpace G hG.isTree.connected hG.isLocallyFinite hm p
  set m_rad := sphericalRep G o m
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hm_pos : ∀ l, 0 < m_rad l := sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm
  have hm_nn : ∀ l, 0 ≤ m_rad l := fun l ↦ (hm_pos l).le
  have heq : treeEdgeSeq k m_rad p = treeAlpha k m_rad p :=
    funext (treeEdgeSeq_eq_treeAlpha_of_antitone_monotone hG.k_pos hm_nn hp0 hm_anti hk_mono)
  let D : ℝ := ∑' j : ℕ, treeAlpha k m_rad p j
  have hD_edge : (∑' j : ℕ, treeEdgeSeq k m_rad p j) ≤ D := by rw [heq]
  have hD_pos : 0 < D := by
    change 0 < ∑' j : ℕ, treeAlpha k m_rad p j
    rw [hsum.tsum_eq_zero_add]
    exact add_pos_of_pos_of_nonneg (treeAlpha_pos k hm_pos p 0)
      (tsum_nonneg fun j ↦ (treeAlpha_pos k hm_pos p _).le)
  have hδ_eq : delta X D = fun x ↦
      ∑' j : ℕ, treeAlpha k m_rad p (G.toSimpleGraph.dist o x + j) :=
    funext fun x ↦ delta_eq_tsum_treeAlpha_of_antitone_monotone hG hm hm_symm hp0
      hm_anti hk_mono hsum le_rfl rfl
  have hclosed := isClosed_cauchyBoundary_canonicalPathMetricSpace G hG.isTree.connected
    hG.isLocallyFinite hm p
  have hσ := isPIntrinsic_canonicalPathMetricSpace G hG.isTree.connected
    hG.isLocallyFinite hm hp0
  have hrat' : ∃ K' : ℝ, ∀ x y, G.Adj x y → delta X D x / delta X D y ≤ K' :=
    (adj_ratio_delta_bdd_iff_treeAlpha hG hm hm_symm p hsum hD_edge).mpr hratio
  obtain ⟨N, hN1, hNlap⟩ := hlap
  let K : Set X := ⋃ n ∈ Finset.range N, {x : X | G.toSimpleGraph.dist o x = n}
  have hK_fin : K.Finite := (Finset.range N).finite_toSet.biUnion fun n _ ↦
    finite_sphere_of_isLocallyFinite G hG.isTree.connected hG.isLocallyFinite o n
  have hsup : ∃ (K : Set X) (lam : ℝ), K.Finite ∧
      ∀ x ∉ K, lam * delta X D x ^ (p - 1) ≤ pLaplacian G m p (delta X D) x := by
    refine ⟨K, 0, hK_fin, fun x hx ↦ ?_⟩
    have hge : N ≤ G.toSimpleGraph.dist o x := by
      by_contra hlt
      exact hx (Set.mem_biUnion (Finset.mem_range.mpr (not_le.mp hlt)) rfl)
    rw [zero_mul,
      (pLaplacian_delta_of_antitone_monotone hG hm hm_symm hp.le hm_anti hk_mono hsum le_rfl).2
        rfl (hN1.trans hge)]
    exact hNlap _ hge
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := hgrad
  have hc0 : ∃ c₀ > 0, ∀ x, c₀ ≤ pGrad G m p (delta X D) x := by
    have hr := pGrad_delta_root_pos hG hm hm_symm hp0 hsum hD_edge
    dsimp only at hr; obtain ⟨-, hg_root_pos⟩ := hr
    let c₀ := min (pGrad G m p (delta X D) o) (c₁ ^ (1 / p))
    refine ⟨c₀, lt_min hg_root_pos (Real.rpow_pos_of_pos hc₁_pos _), fun x ↦ ?_⟩
    cases hdist : G.toSimpleGraph.dist o x with
    | zero =>
      rw [(hG.isTree.connected.dist_eq_zero_iff.mp hdist).symm]; exact min_le_left _ _
    | succ d =>
      have hg_pow := (pGrad_rpow_delta_of_antitone_monotone hG hm hm_symm hp0 hm_anti hk_mono
        hsum le_rfl).2 hdist (Nat.succ_pos d)
      have hle_pow : c₁ ≤ pGrad G m p (delta X D) x ^ p := hg_pow ▸ hc₁ (d + 1) (Nat.succ_pos d)
      have hle_rpow := Real.rpow_le_rpow hc₁_pos.le hle_pow (one_div_nonneg.mpr hp0.le)
      rw [← Real.rpow_mul (pGrad_nonneg G m p (delta X D) x), mul_one_div_cancel hp0.ne',
        Real.rpow_one] at hle_rpow
      exact (min_le_right _ _).trans hle_rpow
  have hdeg : ∀ ε > 0, ∀ S ⊆ {x | ε ≤ delta X D x}, Bornology.IsBounded S →
      ∃ C : ℝ, ∀ x ∈ S, G.deg x ≤ C * m x := fun ε hε S hS _ ↦ by
    have hS_fin : S.Finite :=
      (finite_superlevel_delta_of_summable_treeAlpha hG hm hm_symm p D hsum hε).subset hS
    rcases Set.eq_empty_or_nonempty S with rfl | hSne
    · exact ⟨0, fun _ hx ↦ False.elim hx⟩
    · obtain ⟨x₀, _, hx₀⟩ := hS_fin.toFinset.exists_max_image (fun x ↦ G.deg x / m x)
        ((Set.Finite.toFinset_nonempty hS_fin).mpr hSne)
      exact ⟨G.deg x₀ / m x₀,
        fun x hx ↦ (div_le_iff₀ (hm x)).mp (hx₀ x (hS_fin.mem_toFinset.mpr hx))⟩
  have hhardy := hardy_div_delta_le_pEnergy_H01p G hm hp hD_pos hclosed hsup hrat' hc0
  have hiff := inH01p_iff_memEllP_div_delta G hm hp hD_pos hσ hclosed hdeg hsup hrat' hc0
  rw [hδ_eq] at hhardy hiff; exact ⟨hhardy, hiff⟩

end SummableRegime

end Papers.arxiv_2303_07092
