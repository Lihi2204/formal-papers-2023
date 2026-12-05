module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Cúth, Tomáš Raunig, "Canonical
   embedding of Lipschitz-free $p$-spaces", arXiv:2311.02920, https://arxiv.org/abs/2311.02920,
   DOI: https://doi.org/10.1007/s43037-024-00339-9. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02920.AddTooManyPoints

import Mathlib.Data.Set.Card
import Papers.arxiv_2311_02920.TreeApplications

/-!
# Reduction to Weighted Trees and Their Leaf Subspaces (Subsection 3.2)

Formalization of Subsection 3.2 (`weighted trees`, `d_{w,p}`, `d_{T,p}`, `lem:modifySubspace`,
`lem:splitTheTree`, `prop:leafesInSubspace`, `TT(n)`, and `thm:reductionExamples`) of
Marek Cúth and Tomáš Raunig, "Canonical embedding of Lipschitz-free $p$-spaces",
`arXiv:2311.02920v1` (`pNorm_arxiv.tex`), working over standard
Lean axioms.

## Main declarations

* `WeightedTree`, `WeightedRootedTrees`, `weightedTreeDist`, `isPMetric_weightedTreeDist`:
  weighted trees `T = (V, E, w)` (`0 < w e` on edges) and their associated `p`-metrics `d_{w,p}`.
* `sym2Weight`, `treeMetric`, `isPMetric_treeMetric`, `le_treeMetric_of_isPMetric`: the tree
  `q`-metric `d_{T,q}` induced by a distance `d` and `T ∈ TT(M)`.
* `treeFunctional_treeMetric_eq`, `norm_deltaSum_le_treeMetric`, `amenConst_le_treeMetric`:
  metric-to-tree-metric lifting (`lem:modifySubspace`).
* `splitTheTree_rpow`, `splitTheTree`: decomposition of `treeFunctional` under gluing two trees at
  a common non-root vertex `x₀` (`lem:splitTheTree`).
* `exists_proper_subspace_amenConst_le_of_treeLeaves_ne`: reduction to configurations where
  `treeLeaves T.2 o = N \ {o}` (`prop:leafesInSubspace`).
* `absAmenBounded_eq_sup_weightedTrees`, `absAmenBounded_eq_sup_weightedTrees_ratio`,
  `absAmen_eq_sup_weightedTrees_le`: characterization of `absAmenBounded` and `absAmen` via
  weighted trees and their leaf subspaces (`thm:reductionExamples`).

## Source correspondence

* Weighted trees and `d_{w,p}` / `d_{T,p}` (L536–546, L629–631): `WeightedTree`,
  `WeightedRootedTrees`, `weightedTreeDist`, `isPMetric_weightedTreeDist`, `sym2Weight`,
  `treeMetric`, `isPMetric_treeMetric`, `le_treeMetric_of_isPMetric`.
* `lem:modifySubspace` (L550–569): `treeFunctional_treeMetric_eq`, `norm_deltaSum_le_treeMetric`,
  `amenConst_le_treeMetric`.
* `lem:splitTheTree` (L573–600): `splitTheTree_rpow`, `splitTheTree`.
* `prop:leafesInSubspace` (L602–625): `exists_proper_subspace_amenConst_le_of_treeLeaves_ne`.
* `thm:reductionExamples` (L633–655): `absAmenBounded_eq_sup_weightedTrees`,
  `absAmenBounded_eq_sup_weightedTrees_ratio`, `absAmen_eq_sup_weightedTrees_le` (see
  `TreeReductionExact.lean` for the exact-leaf `|leaf(T)| = n` identity `absAmen p q n`). Note:
  the proof of `thm:reductionExamples` at L646 sets `|N| = n + 1`, whereas `absAmenBounded` (L339)
  takes the supremum over `|N \ {0}| ≤ n`; accordingly, `absAmenBounded_eq_sup_weightedTrees`
  takes the supremum over `(treeLeaves T.isTree 0).ncard ≤ n`.
-/

public section

universe u v

namespace Papers.arxiv_2311_02920

open PaperLib
open Filter Finset Function Set

/-! ### 1. Weighted Trees, `d_{w,p}`, and `d_{T,p}` -/

section WeightedTrees

/-- A weighted tree `T = (V, E, w)` consists of a simple graph `graph` that is a tree (`isTree`)
together with a weight function `weight : Sym2 V → ℝ` strictly positive on every edge. -/
structure WeightedTree (V : Type u) where
  /-- Underlying simple graph of the weighted tree. -/
  graph : SimpleGraph V
  /-- Proof that `graph` is a tree. -/
  isTree : graph.IsTree
  /-- Edge weight function on unordered vertex pairs. -/
  weight : Sym2 V → ℝ
  /-- Edge weights are strictly positive on `graph.edgeSet`. -/
  weight_pos : ∀ e ∈ graph.edgeSet, 0 < weight e

/-- The type `TT(n)` of weighted rooted trees on `Fin (n + 1)` with root `0`. -/
abbrev WeightedRootedTrees (n : ℕ) : Type := WeightedTree (Fin (n + 1))

private lemma list_sum_le_sum_of_sublist {α : Type*} (f : α → ℝ) {l₁ l₂ : List α}
    (hsub : List.Sublist l₁ l₂) (hnn : ∀ x ∈ l₂, 0 ≤ f x) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction hsub with
  | slnil => simp
  | @cons _ _ a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [hnn a List.mem_cons_self, ih fun x hx ↦ hnn x (List.mem_cons_of_mem a hx)]
  | @cons_cons _ _ a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [ih fun x hx ↦ hnn x (List.mem_cons_of_mem a hx)]

private lemma list_sum_map_pos_of_ne_nil {α : Type*} (f : α → ℝ) {l : List α} (hne : l ≠ [])
    (hpos : ∀ x ∈ l, 0 < f x) : 0 < (l.map f).sum := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp only [List.map_cons, List.sum_cons]
    have ht : 0 ≤ (t.map f).sum := List.sum_nonneg fun r hr ↦ by
      rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩; exact (hpos x (List.mem_cons_of_mem a hx)).le
    linarith [hpos a List.mem_cons_self]

/-- The weighted tree `p`-distance `d_{w,p}(x, y) = (∑_{e ∈ path(x, y)} w(e)^p)^(1/p)`. -/
noncomputable def weightedTreeDist (p : ℝ) {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    (w : Sym2 V → ℝ) (x y : V) : ℝ :=
  ((hT.uniquePath x y).edges.map (fun e ↦ w e ^ p)).sum ^ (1 / p)

theorem weightedTreeDist_def (p : ℝ) {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    (w : Sym2 V → ℝ) (x y : V) :
    weightedTreeDist p hT w x y =
      ((hT.uniquePath x y).edges.map (fun e ↦ w e ^ p)).sum ^ (1 / p) := by rfl

@[simp]
theorem weightedTreeDist_self {p : ℝ} (hp : p ≠ 0) {V : Type u} {T : SimpleGraph V}
    (hT : T.IsTree) (w : Sym2 V → ℝ) (x : V) :
    weightedTreeDist p hT w x x = 0 := by
  rw [weightedTreeDist_def, hT.uniquePath_self, SimpleGraph.Walk.edges_nil, List.map_nil,
    List.sum_nil, Real.zero_rpow (one_div_ne_zero hp)]

theorem weightedTreeDist_symm (p : ℝ) {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    (w : Sym2 V → ℝ) (x y : V) :
    weightedTreeDist p hT w x y = weightedTreeDist p hT w y x := by
  rw [weightedTreeDist_def, weightedTreeDist_def, ← hT.uniquePath_reverse x y,
    SimpleGraph.Walk.edges_reverse, List.map_reverse, List.sum_reverse]

theorem weightedTreeDist_adj {p : ℝ} (hp : p ≠ 0) {V : Type u} {T : SimpleGraph V}
    (hT : T.IsTree) {w : Sym2 V → ℝ} {u v : V} (hadj : T.Adj u v) (hw : 0 ≤ w s(u, v)) :
    weightedTreeDist p hT w u v = w s(u, v) := by
  have hpath : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).IsPath := by simp [hadj.ne]
  rw [weightedTreeDist_def, ← hT.uniquePath_eq_of_isPath hpath]
  simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [← Real.rpow_mul hw, mul_one_div_cancel hp, Real.rpow_one]

theorem weightedTreeDist_nonneg (p : ℝ) {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ T.edgeSet, 0 ≤ w e) (x y : V) :
    0 ≤ weightedTreeDist p hT w x y := by
  rw [weightedTreeDist_def]
  refine Real.rpow_nonneg (List.sum_nonneg fun r hr ↦ ?_) (1 / p)
  rcases List.mem_map.mp hr with ⟨e, he, rfl⟩
  exact Real.rpow_nonneg (hw e ((hT.uniquePath x y).edges_subset_edgeSet he)) p

private lemma weightedTreeDist_rpow {p : ℝ} (hp : p ≠ 0) {V : Type u} {T : SimpleGraph V}
    (hT : T.IsTree) {w : Sym2 V → ℝ} (hw : ∀ e ∈ T.edgeSet, 0 ≤ w e) (x y : V) :
    weightedTreeDist p hT w x y ^ p =
      ((hT.uniquePath x y).edges.map (fun e ↦ w e ^ p)).sum := by
  rw [weightedTreeDist_def]
  have hnn : 0 ≤ ((hT.uniquePath x y).edges.map (fun e ↦ w e ^ p)).sum :=
    List.sum_nonneg fun r hr ↦ by
      rcases List.mem_map.mp hr with ⟨e, he, rfl⟩
      exact Real.rpow_nonneg (hw e ((hT.uniquePath x y).edges_subset_edgeSet he)) p
  rw [← Real.rpow_mul hnn, one_div_mul_cancel hp, Real.rpow_one]

/-- For `0 < p ≤ 1` and strictly positive edge weights on `T.edgeSet`, `weightedTreeDist p hT w`
is a `p`-metric (`d_{w,p}`). -/
theorem isPMetric_weightedTreeDist {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {V : Type u}
    {T : SimpleGraph V} (hT : T.IsTree) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ T.edgeSet, 0 < w e) :
    Metric.IsPMetric p (weightedTreeDist p hT w) := by
  classical
  have hw0 : ∀ e ∈ T.edgeSet, 0 ≤ w e := fun e he ↦ (hw e he).le
  refine Metric.isPMetric_iff.mpr
    ⟨hp0, hp1, weightedTreeDist_nonneg p hT hw0, fun x y ↦ ⟨fun hxy ↦ by_contra fun hne ↦ ?_,
      by rintro rfl; exact weightedTreeDist_self hp0.ne' hT w x⟩,
      weightedTreeDist_symm p hT w, fun x y z ↦ ?_⟩
  · have hpos : 0 < ((hT.uniquePath x y).edges.map (fun e ↦ w e ^ p)).sum :=
      list_sum_map_pos_of_ne_nil (fun e ↦ w e ^ p)
        (SimpleGraph.Walk.edges_eq_nil.not.mpr (SimpleGraph.Walk.not_nil_of_ne hne)) fun e he ↦
          Real.rpow_pos_of_pos (hw e ((hT.uniquePath x y).edges_subset_edgeSet he)) p
    exact (Real.rpow_pos_of_pos hpos (1 / p)).ne' (by rwa [← weightedTreeDist_def])
  · rw [weightedTreeDist_rpow hp0.ne' hT hw0, weightedTreeDist_rpow hp0.ne' hT hw0,
      weightedTreeDist_rpow hp0.ne' hT hw0]
    let q : T.Walk x z := (hT.uniquePath x y).append (hT.uniquePath y z)
    have hsub : List.Sublist (hT.uniquePath x z).edges q.edges := by
      rw [← hT.uniquePath_eq_of_isPath q.bypass_isPath]; exact q.edges_bypass_sublist_edges
    simpa only [q, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append] using
      list_sum_le_sum_of_sublist (fun e ↦ w e ^ p) hsub fun e he ↦
        Real.rpow_nonneg (hw0 e (q.edges_subset_edgeSet he)) p

/-- Every `WeightedTree V` induces a `p`-metric `weightedTreeDist p T.isTree T.weight` for
`0 < p ≤ 1`. -/
theorem WeightedTree.isPMetric {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {V : Type u}
    (T : WeightedTree V) : Metric.IsPMetric p (weightedTreeDist p T.isTree T.weight) :=
  isPMetric_weightedTreeDist hp0 hp1 T.isTree T.weight_pos

/-- Symmetric edge weight induced on `Sym2 V` by a symmetric function `d : V → V → ℝ`. -/
def sym2Weight {V : Type u} (d : V → V → ℝ) (hd : ∀ x y, d x y = d y x) : Sym2 V → ℝ :=
  Sym2.lift ⟨d, hd⟩

theorem sym2Weight_def {V : Type u} (d : V → V → ℝ) (hd : ∀ x y, d x y = d y x) :
    sym2Weight d hd = Sym2.lift ⟨d, hd⟩ := by rfl

@[simp]
theorem sym2Weight_mk {V : Type u} (d : V → V → ℝ) (hd : ∀ x y, d x y = d y x) (x y : V) :
    sym2Weight d hd s(x, y) = d x y := by rw [sym2Weight_def, Sym2.lift_mk]

/-- The tree metric `d_{T, p}` on `V` obtained by giving every edge `{x, y}` of `T` the weight
`d x y`. -/
noncomputable def treeMetric (p : ℝ) {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    (d : V → V → ℝ) (hd : ∀ x y, d x y = d y x) : V → V → ℝ :=
  weightedTreeDist p hT (sym2Weight d hd)

theorem treeMetric_def (p : ℝ) {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    (d : V → V → ℝ) (hd : ∀ x y, d x y = d y x) :
    treeMetric p hT d hd = weightedTreeDist p hT (sym2Weight d hd) := by rfl

@[simp]
theorem treeMetric_self {p : ℝ} (hp : p ≠ 0) {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    (d : V → V → ℝ) (hd : ∀ x y, d x y = d y x) (x : V) : treeMetric p hT d hd x x = 0 :=
  weightedTreeDist_self hp hT (sym2Weight d hd) x

theorem treeMetric_symm (p : ℝ) {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    (d : V → V → ℝ) (hd : ∀ x y, d x y = d y x) (x y : V) :
    treeMetric p hT d hd x y = treeMetric p hT d hd y x :=
  weightedTreeDist_symm p hT (sym2Weight d hd) x y

theorem treeMetric_adj_eq {p : ℝ} (hp : p ≠ 0) {V : Type u} {T : SimpleGraph V}
    (hT : T.IsTree) {d : V → V → ℝ} (hd : ∀ x y, d x y = d y x) {u v : V}
    (hadj : T.Adj u v) (hnn : 0 ≤ d u v) : treeMetric p hT d hd u v = d u v := by
  rw [treeMetric_def, weightedTreeDist_adj hp hT hadj (by simpa using hnn), sym2Weight_mk]

theorem isPMetric_treeMetric_of_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {V : Type u}
    {T : SimpleGraph V} (hT : T.IsTree) {d : V → V → ℝ} (hd : ∀ x y, d x y = d y x)
    (hdpos : ∀ x y, x ≠ y → 0 < d x y) : Metric.IsPMetric p (treeMetric p hT d hd) :=
  isPMetric_weightedTreeDist hp0 hp1 hT fun e he ↦ by
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he; rw [sym2Weight_mk]; exact hdpos u v he.ne

theorem isPMetric_treeMetric {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {V : Type u}
    {T : SimpleGraph V} (hT : T.IsTree) {d : V → V → ℝ} (hdq : Metric.IsPMetric q d) :
    Metric.IsPMetric p (treeMetric p hT d hdq.symm) :=
  isPMetric_treeMetric_of_pos hp0 hp1 hT hdq.symm fun _ _ hxy ↦ hdq.pos_of_ne hxy

private lemma rpow_le_walk_sum_of_isPMetric {q : ℝ} {V : Type u} {T : SimpleGraph V}
    {d : V → V → ℝ} (hdq : Metric.IsPMetric q d) :
    ∀ {x y : V} (p : T.Walk x y),
      d x y ^ q ≤ (p.edges.map (fun e ↦ sym2Weight d hdq.symm e ^ q)).sum := by
  intro x y p; induction p with
  | nil => simp [hdq.self, Real.zero_rpow hdq.pos.ne']
  | @cons u v w _ _ ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, sym2Weight_mk]
    exact (hdq.rpow_triangle u v w).trans (add_le_add_right ih _)

/-- If `(V, d)` is a `q`-metric space and `T` is a tree on `V`, then `d x y ≤ d_{T, q}(x, y)`
for all `x, y : V`. -/
theorem le_treeMetric_of_isPMetric {q : ℝ} {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    {d : V → V → ℝ} (hdq : Metric.IsPMetric q d) (x y : V) :
    d x y ≤ treeMetric q hT d hdq.symm x y := by
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hdq.nonneg x y) q)
    (rpow_le_walk_sum_of_isPMetric hdq (hT.uniquePath x y)) (one_div_pos.mpr hdq.pos).le
  rwa [← Real.rpow_mul (hdq.nonneg x y), mul_one_div_cancel hdq.pos.ne', Real.rpow_one] at hpow

theorem treeMetric_weightedTreeDist_eq {p : ℝ} (hp : p ≠ 0) {V : Type u} (T : WeightedTree V) :
    treeMetric p T.isTree (weightedTreeDist p T.isTree T.weight)
        (weightedTreeDist_symm p T.isTree T.weight) = weightedTreeDist p T.isTree T.weight := by
  ext x y; rw [treeMetric_def, weightedTreeDist_def, weightedTreeDist_def]
  refine congrArg (· ^ (1 / p)) (congrArg List.sum (List.map_congr_left fun e he ↦ ?_))
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hadj := T.graph.mem_edgeSet.mp ((T.isTree.uniquePath x y).edges_subset_edgeSet he)
    rw [sym2Weight_mk, weightedTreeDist_adj hp T.isTree hadj
      (T.weight_pos s(u, v) (T.graph.mem_edgeSet.mpr hadj)).le]

end WeightedTrees

/-! ### 2. Modifying the Subspace Metric (`lem:modifySubspace`) -/

section ModifySubspace

/-- Replacing `d` by `d_{T, q}` preserves the tree functional `T_{d_T}(a) = T_d(a)`
(`lem:modifySubspace`). -/
theorem treeFunctional_treeMetric_eq {p q : ℝ} {M : Type u} {d : M → M → ℝ}
    (hdq : Metric.IsPMetric q d) (o : M) (T : RootedTree M o) (a : M → ℝ) :
    treeFunctional p (treeMetric q T.2 d hdq.symm) o T.2 a = treeFunctional p d o T.2 a := by
  rw [treeFunctional_def, treeFunctional_def, treeFunctionalRpow_def, treeFunctionalRpow_def]
  congr 1; refine finsum_mem_congr rfl fun x hx ↦ ?_
  have hxo : x ≠ o := Set.mem_compl_singleton_iff.mp hx
  rw [treeMetric_adj_eq hdq.pos.ne' T.2 hdq.symm (adj_treePred T.2 hxo) (hdq.nonneg _ _)]

/-- Replacing `d` by `d_{T, q}` does not decrease `‖∑_{x ∈ N \ {0}} a_x δ(x)‖_{F_p(N)}`
(`lem:modifySubspace`). -/
theorem norm_deltaSum_le_treeMetric {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) {M : Type u} [Finite M]
    {d : M → M → ℝ} (hdq : Metric.IsPMetric q d) {N : Set M} {o : M} (ho : o ∈ N)
    (T : RootedTree M o) (a : M → ℝ) :
    ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ ≤
      ‖deltaSum p (subDist (treeMetric q T.2 d hdq.symm) N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ := by
  classical
  let dT := treeMetric q T.2 d hdq.symm
  have hd_p : Metric.IsPMetric p d := hdq.mono hp0 hpq
  have hdT_p : Metric.IsPMetric p dT :=
    (isPMetric_treeMetric hdq.pos hdq.le_one T.2 hdq).mono hp0 hpq
  let _ : Finite N := Set.toFinite N; let _ : Fintype N := Fintype.ofFinite N
  let _ : DecidableEq N := Classical.decEq N
  by_cases hNt : Nontrivial N
  · obtain ⟨S, hSa⟩ :=
      exists_rootedTree_treeFunctional_eq_norm (hdT_p.restrict N) (fun u ↦ a u.1)
    refine (norm_le_treeFunctional (hd_p.restrict N) S.2 _).trans ?_
    rw [← hSa, treeFunctional_def, treeFunctional_def]
    refine Real.rpow_le_rpow (treeFunctionalRpow_nonneg _ _ _ _ _) ?_ (one_div_pos.mpr hp0).le
    rw [treeFunctionalRpow_eq_sum_erase, treeFunctionalRpow_eq_sum_erase]
    refine Finset.sum_le_sum fun u _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
    rw [abs_mul, abs_mul, abs_of_nonneg (hd_p.nonneg _ _), abs_of_nonneg (hdT_p.nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (le_treeMetric_of_isPMetric T.2 hdq _ _) (abs_nonneg _)
  · rw [not_nontrivial_iff_subsingleton] at hNt
    have h1 : deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1) = 0 :=
      (deltaSum_congr_of_ne (b := 0) fun u hu ↦ absurd (Subsingleton.elim u ⟨o, ho⟩) hu).trans
        deltaSum_zero
    have h2 : deltaSum p (subDist dT N) ⟨o, ho⟩ (fun u ↦ a u.1) = 0 :=
      (deltaSum_congr_of_ne (b := 0) fun u hu ↦ absurd (Subsingleton.elim u ⟨o, ho⟩) hu).trans
        deltaSum_zero
    rw [h1, h2, (NormedSpace.LipschitzFreeP.isPBanachSpace (o := ⟨o, ho⟩)
      (hd_p.restrict N)).norm_zero, (NormedSpace.LipschitzFreeP.isPBanachSpace (o := ⟨o, ho⟩)
      (hdT_p.restrict N)).norm_zero]

private lemma eq_zero_of_norm_deltaSum_eq_zero {p : ℝ} {M : Type u} [Finite M] {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {o : M} {a : M → ℝ} (h0 : ‖deltaSum p d o a‖ = 0) :
    ∀ x ≠ o, a x = 0 := by
  classical
  let _ : Fintype {x : M // x ≠ o} := Fintype.ofFinite _
  have hzero := ((NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) hd).norm_eq_zero _).mp h0
  rw [deltaSum_eq_sum_subtype] at hzero
  have hsum_b : ∑ u : {x : M // x ≠ o},
      a u.1 • NormedSpace.LipschitzFreeP.basisOfNe hd u = 0 := by
    convert hzero using 1
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [NormedSpace.LipschitzFreeP.basisOfNe_apply hd u]
  exact fun x hx ↦ Fintype.linearIndependent_iff.mp
    (NormedSpace.LipschitzFreeP.basisOfNe hd).linearIndependent _ hsum_b ⟨x, hx⟩

/-- Amenability lower bound under tree-metric replacement (`lem:modifySubspace`, "In particular").
-/
theorem amenConst_le_treeMetric {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) {M : Type u} [Finite M]
    {d : M → M → ℝ} (hdq : Metric.IsPMetric q d) {N : Set M} {o : M} (ho : o ∈ N)
    {a : M → ℝ} (ha : ∀ x ∉ N, a x = 0) (T : RootedTree M o)
    (hTa : treeFunctional p d o T.2 a = 1)
    (hamen : amenConst p d N = ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖) :
    amenConst p d N ≤
      ‖deltaSum p (subDist (treeMetric q T.2 d hdq.symm) N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ /
        treeFunctional p (treeMetric q T.2 d hdq.symm) o T.2 a ∧
      ‖deltaSum p (subDist (treeMetric q T.2 d hdq.symm) N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ /
        treeFunctional p (treeMetric q T.2 d hdq.symm) o T.2 a ≤
          amenConst p (treeMetric q T.2 d hdq.symm) N := by
  classical
  let dT := treeMetric q T.2 d hdq.symm
  have hdT_p : Metric.IsPMetric p dT :=
    (isPMetric_treeMetric hdq.pos hdq.le_one T.2 hdq).mono hp0 hpq
  have hTeq : treeFunctional p dT o T.2 a = 1 :=
    (treeFunctional_treeMetric_eq hdq o T a).trans hTa
  refine ⟨by rw [hTeq, div_one, hamen]; exact norm_deltaSum_le_treeMetric hp0 hpq hdq ho T a, ?_⟩
  rcases eq_or_lt_of_le
      ((NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) hdT_p).norm_nonneg
        (deltaSum p dT o a)) with h0 | hpos
  · have hN0 : deltaSum p (subDist dT N) ⟨o, ho⟩ (fun u ↦ a u.1) = 0 :=
      (deltaSum_congr_of_ne (b := 0) fun u hu ↦
        eq_zero_of_norm_deltaSum_eq_zero hdT_p h0.symm u.1 fun h ↦ hu (Subtype.ext h)).trans
        deltaSum_zero
    rw [hN0, (NormedSpace.LipschitzFreeP.isPBanachSpace (o := ⟨o, ho⟩)
      (hdT_p.restrict N)).norm_zero, zero_div]
    exact amenConst_nonneg p dT N
  · have hdiv_le : ‖deltaSum p (subDist dT N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ /
        treeFunctional p dT o T.2 a ≤
        ‖deltaSum p (subDist dT N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ / ‖deltaSum p dT o a‖ :=
      div_le_div_of_nonneg_left
        ((NormedSpace.LipschitzFreeP.isPBanachSpace (o := ⟨o, ho⟩)
          (hdT_p.restrict N)).norm_nonneg _) hpos (norm_le_treeFunctional hdT_p T.2 a)
    exact hdiv_le.trans (le_amenConst_of_deltaSum hdT_p ho
      (exists_isPAmenableWith_of_finite hdT_p N) ha (Set.toFinite _) hpos)

end ModifySubspace

/-! ### 3. Splitting the Tree at an Internal Vertex (`lem:splitTheTree`) -/

section SplitTheTree

/-- Coefficient vector on the root component `M₂` obtained by concentrating the sum over `M₁` at
the gluing vertex `x₀`. -/
noncomputable def splitGlueCoeff {M : Type u} (M₁ : Set M) (x₀ : M) (a : M → ℝ) (v : M) : ℝ := by
  classical exact if v = x₀ then ∑ᶠ z ∈ M₁, a z else a v

theorem splitGlueCoeff_def {M : Type u} (M₁ : Set M) (x₀ : M) (a : M → ℝ) (v : M) :
    splitGlueCoeff M₁ x₀ a v =
      (by classical exact if v = x₀ then ∑ᶠ z ∈ M₁, a z else a v) := by rfl

@[simp]
theorem splitGlueCoeff_self {M : Type u} (M₁ : Set M) (x₀ : M) (a : M → ℝ) :
    splitGlueCoeff M₁ x₀ a x₀ = ∑ᶠ z ∈ M₁, a z := by classical simp [splitGlueCoeff_def]

@[simp]
theorem splitGlueCoeff_of_ne {M : Type u} (M₁ : Set M) {x₀ v : M} (hv : v ≠ x₀) (a : M → ℝ) :
    splitGlueCoeff M₁ x₀ a v = a v := by classical simp [splitGlueCoeff_def, hv]

private lemma isPath_append_of_support_inter_eq_mid {V : Type u} {G : SimpleGraph V}
    {u m v : V} {p : G.Walk u m} {q : G.Walk m v} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ w ∈ p.support, w ∈ q.support → w = m) : (p.append q).IsPath := by
  refine SimpleGraph.Walk.IsPath.mk' ?_
  rw [SimpleGraph.Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun w hwp w' hwq heq ↦ ?_⟩
  subst heq
  have hcons : m :: q.support.tail = q.support := by cases q <;> simp
  have hnd := hq.support_nodup; rw [← hcons, List.nodup_cons] at hnd
  exact hnd.1 ((hinter w hwp (List.mem_of_mem_tail hwq)) ▸ hwq)

/-- Splitting the `p`-th power tree functional `T(a)^p = T₁(a₁)^p + T₂(a₂)^p` across two trees
`T₁`, `T₂` glued at a single vertex `x₀` (`lem:splitTheTree`). -/
theorem splitTheTree_rpow {p : ℝ} {M : Type u} [Finite M] (d : M → M → ℝ) {M₁ M₂ : Set M}
    (hU : M₁ ∪ M₂ = Set.univ) {x₀ o : M} (hI : M₁ ∩ M₂ = {x₀}) (ho₂ : o ∈ M₂)
    {T : SimpleGraph M} (hT : T.IsTree) {T₁ : SimpleGraph M₁} (hT₁ : T₁.IsTree)
    {T₂ : SimpleGraph M₂} (hT₂ : T₂.IsTree)
    (hE : ∀ u v : M, T.Adj u v ↔
      (∃ hu hv, T₁.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨ (∃ hu hv, T₂.Adj ⟨u, hu⟩ ⟨v, hv⟩))
    (a : M → ℝ) :
    treeFunctionalRpow p d o hT a =
      treeFunctionalRpow p (subDist d M₁) ⟨x₀, (hI.symm.subset (Set.mem_singleton x₀)).1⟩ hT₁
          (fun u ↦ a u.1) +
        treeFunctionalRpow p (subDist d M₂) ⟨o, ho₂⟩ hT₂
          (fun v ↦ splitGlueCoeff M₁ x₀ a v.1) := by
  classical
  have hx₀₁ : x₀ ∈ M₁ := (hI.symm.subset (Set.mem_singleton x₀)).1
  have hx₀₂ : x₀ ∈ M₂ := (hI.symm.subset (Set.mem_singleton x₀)).2
  let hom₁ : T₁ →g T := ⟨Subtype.val, fun h ↦ (hE _ _).mpr (Or.inl ⟨_, _, h⟩)⟩
  let hom₂ : T₂ →g T := ⟨Subtype.val, fun h ↦ (hE _ _).mpr (Or.inr ⟨_, _, h⟩)⟩
  have hpath₁ : ∀ u v : M₁, hT.uniquePath u.1 v.1 = (hT₁.uniquePath u v).map hom₁ := fun u v ↦
    (hT.uniquePath_eq_of_isPath
      ((hT₁.uniquePath_isPath u v).map (f := hom₁) Subtype.val_injective)).symm
  have hpath₂ : ∀ u v : M₂, hT.uniquePath u.1 v.1 = (hT₂.uniquePath u v).map hom₂ := fun u v ↦
    (hT.uniquePath_eq_of_isPath
      ((hT₂.uniquePath_isPath u v).map (f := hom₂) Subtype.val_injective)).symm
  have hsupp₁ : ∀ (u v : M₁) (w : M), w ∈ (hT.uniquePath u.1 v.1).support → w ∈ M₁ := by
    intro u v w hw; rw [hpath₁, SimpleGraph.Walk.support_map, List.mem_map] at hw
    rcases hw with ⟨y, _, rfl⟩; exact y.2
  have hsupp₂ : ∀ (u v : M₂) (w : M), w ∈ (hT.uniquePath u.1 v.1).support → w ∈ M₂ := by
    intro u v w hw; rw [hpath₂, SimpleGraph.Walk.support_map, List.mem_map] at hw
    rcases hw with ⟨y, _, rfl⟩; exact y.2
  have hpath_o₁ : ∀ u : M₁,
      hT.uniquePath o u.1 = (hT.uniquePath o x₀).append (hT.uniquePath x₀ u.1) := fun u ↦
    (hT.uniquePath_eq_of_isPath (isPath_append_of_support_inter_eq_mid (hT.uniquePath_isPath o x₀)
      (hT.uniquePath_isPath x₀ u.1) fun w hw1 hw2 ↦ Set.mem_singleton_iff.mp
        (hI ▸ ⟨hsupp₁ ⟨x₀, hx₀₁⟩ u w hw2, hsupp₂ ⟨o, ho₂⟩ ⟨x₀, hx₀₂⟩ w hw1⟩))).symm
  have hterm₁ : ∀ u : M₁, u ≠ ⟨x₀, hx₀₁⟩ →
      |subtreeCoeff hT o u.1 a * d (treePred hT o u.1) u.1| ^ p =
        |subtreeCoeff hT₁ ⟨x₀, hx₀₁⟩ u (fun z ↦ a z.1) *
          subDist d M₁ (treePred hT₁ ⟨x₀, hx₀₁⟩ u) u| ^ p := by
    intro u hu
    have hu_not_M₂ : u.1 ∉ M₂ := fun h ↦
      hu (Subtype.ext (Set.mem_singleton_iff.mp (hI ▸ ⟨u.2, h⟩)))
    have huo : u.1 ≠ o := fun h ↦ hu_not_M₂ (h ▸ ho₂)
    have hpred₁ : treePred hT o u.1 = (treePred hT₁ ⟨x₀, hx₀₁⟩ u).1 := by
      refine (treePred_eq_iff hT huo).mpr ⟨hom₁.map_rel (adj_treePred hT₁ hu), ?_⟩
      rw [hT.isAncestor_def, hpath_o₁ u, SimpleGraph.Walk.mem_support_append_iff]
      refine Or.inr ?_; rw [hpath₁ ⟨x₀, hx₀₁⟩ u, SimpleGraph.Walk.support_map, List.mem_map]
      exact ⟨_, by rw [treePred_def, ← hT₁.isAncestor_def]; exact hT₁.treeParent_isAncestor hu, rfl⟩
    have hsub₁ : subtreeVertices hT o u.1 =
        (Subtype.val : M₁ → M) '' subtreeVertices hT₁ ⟨x₀, hx₀₁⟩ u := by
      ext y; simp only [mem_subtreeVertices_iff, Set.mem_image]; constructor
      · intro hy
        have hyM₁ : y ∈ M₁ := by_contra fun hyM₁ ↦ hu_not_M₂ (hsupp₂ ⟨o, ho₂⟩
          ⟨y, (Set.mem_union _ _ _).mp (hU.ge (Set.mem_univ y)) |>.resolve_left hyM₁⟩ u.1 hy)
        refine ⟨⟨y, hyM₁⟩, ?_, rfl⟩
        rw [hT.isAncestor_def, hpath_o₁ ⟨y, hyM₁⟩, SimpleGraph.Walk.mem_support_append_iff] at hy
        rcases hy with hbad | hgood
        · exact absurd (hsupp₂ ⟨o, ho₂⟩ ⟨x₀, hx₀₂⟩ u.1 hbad) hu_not_M₂
        · rw [hpath₁ ⟨x₀, hx₀₁⟩ ⟨y, hyM₁⟩, SimpleGraph.Walk.support_map, List.mem_map] at hgood
          rcases hgood with ⟨w, hw, hwu⟩; exact Subtype.ext hwu ▸ hw
      · rintro ⟨v, hv, rfl⟩
        rw [hT.isAncestor_def, hpath_o₁ v, SimpleGraph.Walk.mem_support_append_iff]
        refine Or.inr ?_; rw [hpath₁ ⟨x₀, hx₀₁⟩ v, SimpleGraph.Walk.support_map, List.mem_map]
        exact ⟨u, (hT₁.isAncestor_def _ _ _).mp hv, rfl⟩
    rw [hpred₁, subtreeCoeff_def, hsub₁, finsum_mem_image Subtype.val_injective.injOn,
      ← subtreeCoeff_def]
  have hterm₂ : ∀ v : M₂, v ≠ ⟨o, ho₂⟩ →
      |subtreeCoeff hT o v.1 a * d (treePred hT o v.1) v.1| ^ p =
        |subtreeCoeff hT₂ ⟨o, ho₂⟩ v (fun z ↦ splitGlueCoeff M₁ x₀ a z.1) *
          subDist d M₂ (treePred hT₂ ⟨o, ho₂⟩ v) v| ^ p := by
    intro v hv
    have hpred₂ : treePred hT o v.1 = (treePred hT₂ ⟨o, ho₂⟩ v).1 := by
      refine (treePred_eq_iff hT (fun h ↦ hv (Subtype.ext h))).mpr
        ⟨hom₂.map_rel (adj_treePred hT₂ hv), ?_⟩
      rw [hT.isAncestor_def, hpath₂ ⟨o, ho₂⟩ v, SimpleGraph.Walk.support_map, List.mem_map]
      exact ⟨_, by rw [treePred_def, ← hT₂.isAncestor_def]; exact hT₂.treeParent_isAncestor hv, rfl⟩
    have hsub₂_M₂ : ∀ w : M₂,
        w.1 ∈ subtreeVertices hT o v.1 ↔ w ∈ subtreeVertices hT₂ ⟨o, ho₂⟩ v := fun w ↦ by
      simp only [mem_subtreeVertices_iff, hT.isAncestor_def, hT₂.isAncestor_def,
        hpath₂ ⟨o, ho₂⟩ w, SimpleGraph.Walk.support_map]
      simp [hom₂]
    have hsub₂_M₁ : ∀ y ∈ M₁,
        y ∈ subtreeVertices hT o v.1 ↔ x₀ ∈ subtreeVertices hT o v.1 := fun y hy₁ ↦ by
      simp only [mem_subtreeVertices_iff, hT.isAncestor_def, hpath_o₁ ⟨y, hy₁⟩,
        SimpleGraph.Walk.mem_support_append_iff]
      refine ⟨fun h ↦ h.elim id fun h2 ↦ ?_, Or.inl⟩
      have hv_eq : v.1 = x₀ := Set.mem_singleton_iff.mp
        (hI ▸ ⟨hsupp₁ ⟨x₀, hx₀₁⟩ ⟨y, hy₁⟩ v.1 h2, v.2⟩)
      rw [hv_eq]; exact (hT.uniquePath o x₀).end_mem_support
    have hcoeff₂ : subtreeCoeff hT o v.1 a =
        subtreeCoeff hT₂ ⟨o, ho₂⟩ v (fun z ↦ splitGlueCoeff M₁ x₀ a z.1) := by
      rw [subtreeCoeff_def, subtreeCoeff_def]
      by_cases hx₀_mem : x₀ ∈ subtreeVertices hT o v.1
      · have hsplit_L : subtreeVertices hT o v.1 =
            M₁ ∪ (Subtype.val '' (subtreeVertices hT₂ ⟨o, ho₂⟩ v \ {⟨x₀, hx₀₂⟩})) := by
          ext y; simp only [Set.mem_union, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
          constructor
          · intro hy; by_cases hy₁ : y ∈ M₁
            · exact Or.inl hy₁
            · have hy₂ : y ∈ M₂ :=
                (Set.mem_union _ _ _).mp (hU.ge (Set.mem_univ y)) |>.resolve_left hy₁
              exact Or.inr ⟨⟨y, hy₂⟩, ⟨(hsub₂_M₂ ⟨y, hy₂⟩).mp hy,
                fun h ↦ hy₁ (by rw [show y = x₀ from congrArg Subtype.val h]; exact hx₀₁)⟩, rfl⟩
          · rintro (hy₁ | ⟨w, ⟨hw, _⟩, rfl⟩)
            · exact (hsub₂_M₁ y hy₁).mpr hx₀_mem
            · exact (hsub₂_M₂ w).mpr hw
        have hdisj_L :
            Disjoint M₁ (Subtype.val '' (subtreeVertices hT₂ ⟨o, ho₂⟩ v \ {⟨x₀, hx₀₂⟩})) :=
          Set.disjoint_left.mpr fun y hy₁ ⟨w, ⟨_, hwx₀⟩, hwy⟩ ↦
            hwx₀ (Subtype.ext (Set.mem_singleton_iff.mp (hI ▸ ⟨hwy ▸ hy₁, w.2⟩)))
        have hsplit_R : subtreeVertices hT₂ ⟨o, ho₂⟩ v =
            insert ⟨x₀, hx₀₂⟩ (subtreeVertices hT₂ ⟨o, ho₂⟩ v \ {⟨x₀, hx₀₂⟩}) := by
          ext w; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨fun hw ↦ by_cases Or.inl (fun h ↦ Or.inr ⟨hw, h⟩),
            by rintro (rfl | ⟨hw, _⟩); exacts [(hsub₂_M₂ ⟨x₀, hx₀₂⟩).mp hx₀_mem, hw]⟩
        rw [hsplit_L, finsum_mem_union hdisj_L (Set.toFinite _) (Set.toFinite _),
          finsum_mem_image Subtype.val_injective.injOn]
        conv_rhs => rw [hsplit_R, finsum_mem_insert _ (by simp) (Set.toFinite _)]
        rw [splitGlueCoeff_self]; congr 1
        exact finsum_mem_congr rfl fun w hw ↦
          (splitGlueCoeff_of_ne M₁ (fun h ↦ hw.2 (Subtype.ext h)) _).symm
      · have hsplit_L :
            subtreeVertices hT o v.1 = Subtype.val '' subtreeVertices hT₂ ⟨o, ho₂⟩ v := by
          ext y; simp only [Set.mem_image]; constructor
          · intro hy
            have hy₁ : y ∉ M₁ := fun h ↦ hx₀_mem ((hsub₂_M₁ y h).mp hy)
            have hy₂ : y ∈ M₂ :=
              (Set.mem_union _ _ _).mp (hU.ge (Set.mem_univ y)) |>.resolve_left hy₁
            exact ⟨⟨y, hy₂⟩, (hsub₂_M₂ ⟨y, hy₂⟩).mp hy, rfl⟩
          · rintro ⟨w, hw, rfl⟩; exact (hsub₂_M₂ w).mpr hw
        rw [hsplit_L, finsum_mem_image Subtype.val_injective.injOn]
        refine finsum_mem_congr rfl fun w hw ↦ ?_
        have hwx₀ : w.1 ≠ x₀ := fun h ↦ hx₀_mem ((hsub₂_M₂ ⟨x₀, hx₀₂⟩).mpr
          (by rwa [show (⟨x₀, hx₀₂⟩ : M₂) = w from Subtype.ext h.symm]))
        rw [splitGlueCoeff_of_ne M₁ hwx₀]
    rw [hpred₂, hcoeff₂]
  have hpart : ({o}ᶜ : Set M) =
      ((Subtype.val : M₁ → M) '' ({⟨x₀, hx₀₁⟩}ᶜ : Set M₁)) ∪
        ((Subtype.val : M₂ → M) '' ({⟨o, ho₂⟩}ᶜ : Set M₂)) := by
    ext y; simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_image,
      Subtype.ext_iff]
    refine ⟨fun hyo ↦ ?_, ?_⟩
    · by_cases hy₂ : y ∈ M₂
      · exact Or.inr ⟨⟨y, hy₂⟩, hyo, rfl⟩
      · exact Or.inl ⟨⟨y, (Set.mem_union _ _ _).mp (hU.ge (Set.mem_univ y)) |>.resolve_right hy₂⟩,
          fun (h : y = x₀) ↦ hy₂ (h ▸ hx₀₂), rfl⟩
    · rintro (⟨u, hux₀, rfl⟩ | ⟨v, hvo, rfl⟩)
      exacts [fun h ↦ hux₀ (Set.mem_singleton_iff.mp (hI ▸ ⟨u.2, h ▸ ho₂⟩)), hvo]
  have hdisj : Disjoint
      ((Subtype.val : M₁ → M) '' ({⟨x₀, hx₀₁⟩}ᶜ : Set M₁))
      ((Subtype.val : M₂ → M) '' ({⟨o, ho₂⟩}ᶜ : Set M₂)) :=
    Set.disjoint_left.mpr fun _ ⟨u, hux₀, hu_eq⟩ ⟨v, _, hvu⟩ ↦
      hux₀ (Subtype.ext (Set.mem_singleton_iff.mp
        (hI ▸ ⟨u.2, (hu_eq.trans hvu.symm) ▸ v.2⟩)))
  rw [treeFunctionalRpow_def, hpart, finsum_mem_union hdisj (Set.toFinite _) (Set.toFinite _),
    finsum_mem_image Subtype.val_injective.injOn, finsum_mem_image Subtype.val_injective.injOn,
    treeFunctionalRpow_def, treeFunctionalRpow_def]
  congr 1; exacts [finsum_mem_congr rfl hterm₁, finsum_mem_congr rfl hterm₂]

/-- Splitting the `p`-th power of `treeFunctional` across two glued trees (`lem:splitTheTree`). -/
theorem splitTheTree {p : ℝ} (hp : 0 < p) {M : Type u} [Finite M] (d : M → M → ℝ)
    {M₁ M₂ : Set M} (hU : M₁ ∪ M₂ = Set.univ) {x₀ o : M} (hI : M₁ ∩ M₂ = {x₀}) (ho₂ : o ∈ M₂)
    {T : SimpleGraph M} (hT : T.IsTree) {T₁ : SimpleGraph M₁} (hT₁ : T₁.IsTree)
    {T₂ : SimpleGraph M₂} (hT₂ : T₂.IsTree)
    (hE : ∀ u v : M, T.Adj u v ↔
      (∃ hu hv, T₁.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨ (∃ hu hv, T₂.Adj ⟨u, hu⟩ ⟨v, hv⟩))
    (a : M → ℝ) :
    treeFunctional p d o hT a ^ p =
      treeFunctional p (subDist d M₁) ⟨x₀, (hI.symm.subset (Set.mem_singleton x₀)).1⟩ hT₁
          (fun u ↦ a u.1) ^ p +
        treeFunctional p (subDist d M₂) ⟨o, ho₂⟩ hT₂
          (fun v ↦ splitGlueCoeff M₁ x₀ a v.1) ^ p := by
  rw [treeFunctional_rpow hp, treeFunctional_rpow hp, treeFunctional_rpow hp]
  exact splitTheTree_rpow d hU hI ho₂ hT hT₁ hT₂ hE a

end SplitTheTree

/-! ### 4. Restricting Leaves to the Subspace (`prop:leafesInSubspace`) -/

section LeavesInSubspace

private lemma norm_sub_le_treeFunctional_of_lt_two {p : ℝ} {M : Type u} [Finite M]
    {d : M → M → ℝ} (hd : Metric.IsPMetric p d) {o z : M} (hz : z ≠ o) {a : M → ℝ}
    (haz : a z = 0) (T : RootedTree M o) (hlt : (treeDesc T.2 o z).ncard < 2) :
    ‖deltaSum p (subDist d ({z}ᶜ : Set M)) ⟨o, hz.symm⟩ (fun u ↦ a u.1)‖ ≤
      treeFunctional p d o T.2 a := by
  refine removeNullVertex_le hd hz haz T ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
  · simp [vertexCost_def, (Set.ncard_eq_zero (Set.toFinite _)).mp h0, Real.zero_rpow hd.pos.ne']
  · obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp h1
    rw [hy, finsum_mem_singleton, vertexCost_def, hy, finsum_mem_singleton, finsum_mem_singleton,
      abs_mul, abs_mul, abs_of_nonneg (hd.nonneg _ _), abs_of_nonneg (hd.nonneg _ _),
      Real.mul_rpow (abs_nonneg _) (hd.nonneg _ _), Real.mul_rpow (abs_nonneg _) (hd.nonneg _ _),
      ← mul_add, add_comm (d z y ^ p)]
    exact mul_le_mul_of_nonneg_left (hd.rpow_triangle (treePred T.2 o z) z y)
      (Real.rpow_nonneg (abs_nonneg _) p)

private lemma induce_subtreeVertices_isTree {M : Type u} {T : SimpleGraph M} (hT : T.IsTree)
    (o x₀ : M) : (T.induce (subtreeVertices hT o x₀)).IsTree := by
  classical
  let M₁ := subtreeVertices hT o x₀
  have hmem : ∀ (u : M₁) (w : M), w ∈ (hT.uniquePath x₀ u.1).support → w ∈ M₁ := fun u w hw ↦ by
    have happ := hT.uniquePath_append_of_mem_support ((mem_subtreeVertices_iff hT).mp u.2)
    let r := (hT.uniquePath o x₀).append ((hT.uniquePath x₀ u.1).takeUntil w hw)
    have hr_sub : List.Sublist r.support (hT.uniquePath o u.1).support := by
      rw [← happ, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_append]
      exact (List.Sublist.refl _).append
        ((SimpleGraph.Walk.support_takeUntil_prefix_support _ hw).sublist.tail)
    rw [mem_subtreeVertices_iff, hT.isAncestor_def,
      ← hT.uniquePath_eq_of_isPath (SimpleGraph.Walk.IsPath.mk'
        (hr_sub.nodup (hT.uniquePath_isPath o u.1).support_nodup))]
    exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr
      (Or.inl (hT.uniquePath o x₀).end_mem_support)
  have _ : Nonempty M₁ := ⟨⟨x₀, self_mem_subtreeVertices hT o x₀⟩⟩
  refine ⟨⟨fun u v ↦ ?_⟩, hT.isAcyclic.induce M₁⟩
  have hto : ∀ z : M₁, (T.induce M₁).Reachable ⟨x₀, self_mem_subtreeVertices hT o x₀⟩ z := fun z ↦
    ⟨((hT.uniquePath x₀ z.1).induce M₁ (hmem z)).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
  exact (hto u).symm.trans (hto v)

private lemma induce_compl_subtreeVertices_insert_isTree {M : Type u} {T : SimpleGraph M}
    (hT : T.IsTree) {o x₀ : M} (hx₀ : x₀ ≠ o) :
    (T.induce ((subtreeVertices hT o x₀)ᶜ ∪ {x₀})).IsTree := by
  classical
  let M₁ := subtreeVertices hT o x₀; let M₂ := M₁ᶜ ∪ {x₀}
  have ho₂ : o ∈ M₂ := Or.inl (root_notMem_subtreeVertices_of_ne hT hx₀)
  have hmem : ∀ (u : M₂) (w : M), w ∈ (hT.uniquePath o u.1).support → w ∈ M₂ := fun u w hw ↦ by
    by_cases hw₁ : w ∈ M₁
    · have hw_anc : hT.IsAncestor o x₀ w := (mem_subtreeVertices_iff hT).mp hw₁
      have hu_eq : u.1 = x₀ :=
        u.2.elim (fun h ↦ absurd ((mem_subtreeVertices_iff hT).mpr
          (hT.isAncestor_trans hw_anc hw)) h) id
      exact Or.inr (hT.isAncestor_antisymm (hu_eq ▸ hw) hw_anc)
    · exact Or.inl hw₁
  have _ : Nonempty M₂ := ⟨⟨o, ho₂⟩⟩
  refine ⟨⟨fun u v ↦ ?_⟩, hT.isAcyclic.induce M₂⟩
  have hto : ∀ z : M₂, (T.induce M₂).Reachable ⟨o, ho₂⟩ z := fun z ↦
    ⟨((hT.uniquePath o z.1).induce M₂ (hmem z)).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
  exact (hto u).symm.trans (hto v)

private lemma adj_iff_induce_subtree_split {M : Type u} {T : SimpleGraph M} (hT : T.IsTree)
    {o x₀ : M} (u v : M) :
    T.Adj u v ↔
      (∃ hu hv, (T.induce (subtreeVertices hT o x₀)).Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
        (∃ hu hv, (T.induce ((subtreeVertices hT o x₀)ᶜ ∪ {x₀})).Adj ⟨u, hu⟩ ⟨v, hv⟩) := by
  let M₁ := subtreeVertices hT o x₀; let M₂ := M₁ᶜ ∪ {x₀}
  refine ⟨fun hadj ↦ ?_, by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact h⟩
  have step : ∀ {a b : M}, T.Adj a b → hT.IsChild o a b →
      (∃ ha hb, (T.induce M₁).Adj ⟨a, ha⟩ ⟨b, hb⟩) ∨
        (∃ ha hb, (T.induce M₂).Adj ⟨a, ha⟩ ⟨b, hb⟩) := fun {a b} hab hc ↦ by
    by_cases ha₁ : a ∈ M₁
    · exact Or.inl ⟨ha₁, (mem_subtreeVertices_iff hT).mpr
        (hT.isAncestor_trans ((mem_subtreeVertices_iff hT).mp ha₁) hc.isAncestor), hab⟩
    · by_cases hb₁ : b ∈ M₁
      · have hba := (mem_subtreeVertices_iff hT).mp hb₁
        rw [hT.isAncestor_iff_eq_or_isAncestor_treeParent hc.ne_root,
          hT.isAncestor_treeParent_of_isChild hc] at hba
        exact Or.inr ⟨Or.inl ha₁, Or.inr (hba.resolve_right
          fun h ↦ ha₁ ((mem_subtreeVertices_iff hT).mpr h)).symm, hab⟩
      · exact Or.inr ⟨Or.inl ha₁, Or.inl hb₁, hab⟩
  rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hadj with hc | hc
  · exact step hadj hc
  · rcases step hadj.symm hc with ⟨hb, ha, h⟩ | ⟨hb, ha, h⟩
    exacts [Or.inl ⟨ha, hb, h.symm⟩, Or.inr ⟨ha, hb, h.symm⟩]

private def glueTrees {N : Type u} (N₁ N₂ : Set N) (S₁ : SimpleGraph N₁)
    (S₂ : SimpleGraph N₂) : SimpleGraph N where
  Adj u v := (∃ hu hv, S₁.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨ (∃ hu hv, S₂.Adj ⟨u, hu⟩ ⟨v, hv⟩)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hu, hv, h1⟩ ↦ Or.inl ⟨hv, hu, h1.symm⟩)
    (fun ⟨hu, hv, h2⟩ ↦ Or.inr ⟨hv, hu, h2.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, _, h1⟩ ↦ S₁.ne_of_adj h1 rfl)
    (fun ⟨_, _, h2⟩ ↦ S₂.ne_of_adj h2 rfl)⟩

private lemma glueTrees_adj_iff {N : Type u} (N₁ N₂ : Set N) (S₁ : SimpleGraph N₁)
    (S₂ : SimpleGraph N₂) (u v : N) :
    (glueTrees N₁ N₂ S₁ S₂).Adj u v ↔
      (∃ hu hv, S₁.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨ (∃ hu hv, S₂.Adj ⟨u, hu⟩ ⟨v, hv⟩) := Iff.rfl

private lemma glueTrees_isTree {N : Type u} [Finite N] {N₁ N₂ : Set N} (hU : N₁ ∪ N₂ = Set.univ)
    {x₀ : N} (hI : N₁ ∩ N₂ = {x₀}) {S₁ : SimpleGraph N₁} (hS₁ : S₁.IsTree)
    {S₂ : SimpleGraph N₂} (hS₂ : S₂.IsTree) : (glueTrees N₁ N₂ S₁ S₂).IsTree := by
  let S := glueTrees N₁ N₂ S₁ S₂
  have hx₀₁ : x₀ ∈ N₁ := (hI.symm.subset (Set.mem_singleton x₀)).1
  have hx₀₂ : x₀ ∈ N₂ := (hI.symm.subset (Set.mem_singleton x₀)).2
  have _ : Nonempty N := ⟨x₀⟩
  have hconn : S.Connected := ⟨fun u v ↦ by
    have hto : ∀ w : N, S.Reachable w x₀ := fun w ↦
      ((Set.mem_union _ _ _).mp (hU.ge (Set.mem_univ w))).elim
        (fun hw₁ ↦ (hS₁.connected ⟨w, hw₁⟩ ⟨x₀, hx₀₁⟩).map ⟨Subtype.val, fun h ↦ Or.inl ⟨_, _, h⟩⟩)
        (fun hw₂ ↦ (hS₂.connected ⟨w, hw₂⟩ ⟨x₀, hx₀₂⟩).map ⟨Subtype.val, fun h ↦ Or.inr ⟨_, _, h⟩⟩)
    exact (hto u).trans (hto v).symm⟩
  have hedge : S.edgeSet =
      (Sym2.map Subtype.val '' S₁.edgeSet) ∪ (Sym2.map Subtype.val '' S₂.edgeSet) := by
    ext e; induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_image, Sym2.exists]; constructor
      · rintro (⟨hu, hv, h1⟩ | ⟨hu, hv, h2⟩)
        exacts [Or.inl ⟨⟨u, hu⟩, ⟨v, hv⟩, h1, rfl⟩, Or.inr ⟨⟨u, hu⟩, ⟨v, hv⟩, h2, rfl⟩]
      · rintro (⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩) <;>
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inl ⟨a.2, b.2, hab⟩, Or.inl ⟨b.2, a.2, hab.symm⟩,
          Or.inr ⟨a.2, b.2, hab⟩, Or.inr ⟨b.2, a.2, hab.symm⟩]
  have hdisj :
      Disjoint (Sym2.map Subtype.val '' S₁.edgeSet) (Sym2.map Subtype.val '' S₂.edgeSet) := by
    refine Set.disjoint_left.mpr fun e ⟨e₁, he₁, h1⟩ ⟨e₂, he₂, h2⟩ ↦ ?_
    induction e₁ using Sym2.inductionOn with | _ u₁ v₁ =>
    induction e₂ using Sym2.inductionOn with | _ u₂ v₂ =>
      rw [SimpleGraph.mem_edgeSet] at he₁ he₂
      have hsym : s(u₁.1, v₁.1) = s(u₂.1, v₂.1) := by
        simpa [Sym2.map_mk] using h1.trans h2.symm
      rcases Sym2.eq_iff.mp hsym with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hux : u₁.1 = x₀ := Set.mem_singleton_iff.mp (hI ▸ ⟨u₁.2, hu ▸ u₂.2⟩)
        have hvx : v₁.1 = x₀ := Set.mem_singleton_iff.mp (hI ▸ ⟨v₁.2, hv ▸ v₂.2⟩)
        exact he₁.ne (Subtype.ext (hux.trans hvx.symm))
      · have hux : u₁.1 = x₀ := Set.mem_singleton_iff.mp (hI ▸ ⟨u₁.2, hu ▸ v₂.2⟩)
        have hvx : v₁.1 = x₀ := Set.mem_singleton_iff.mp (hI ▸ ⟨v₁.2, hv ▸ u₂.2⟩)
        exact he₁.ne (Subtype.ext (hux.trans hvx.symm))
  have hcard1 := hS₁.ncard_edgeSet_add_one; rw [Nat.card_coe_set_eq] at hcard1
  have hcard2 := hS₂.ncard_edgeSet_add_one; rw [Nat.card_coe_set_eq] at hcard2
  have hcardU := Set.ncard_union_add_ncard_inter N₁ N₂ (Set.toFinite N₁) (Set.toFinite N₂)
  rw [hU, hI, Set.ncard_univ, Set.ncard_singleton] at hcardU
  have hcardE : Nat.card S.edgeSet + 1 = Nat.card N := by
    rw [Nat.card_coe_set_eq, hedge, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]; omega
  exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcardE⟩

private lemma exists_leaf_in_subtree_of_notMem_treeLeaves {M : Type u} [Finite M]
    {T : SimpleGraph M} (hT : T.IsTree) {o x₀ : M} (hx₀ : x₀ ∉ treeLeaves hT o) :
    ∃ l ∈ subtreeVertices hT o x₀, l ≠ x₀ ∧ l ∈ treeLeaves hT o := by
  classical
  let M₁ := subtreeVertices hT o x₀; have hM₁_fin := Set.toFinite M₁
  obtain ⟨l, hl_fin, hlmax⟩ := hM₁_fin.toFinset.exists_max_image (treeRank T o)
    ⟨x₀, hM₁_fin.mem_toFinset.mpr (self_mem_subtreeVertices hT o x₀)⟩
  have hl_leaf : l ∈ treeLeaves hT o := (mem_treeLeaves_iff hT).mpr <|
    Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      rw [mem_treeDesc_iff] at hy
      have hyM₁ := (mem_subtreeVertices_iff hT).mpr
        (hT.isAncestor_trans ((mem_subtreeVertices_iff hT).mp (hM₁_fin.mem_toFinset.mp hl_fin))
          hy.isAncestor)
      have hlt : treeRank T o l < treeRank T o y := by
        rw [treeRank_def, treeRank_def, ← SimpleGraph.vertexLength_def,
          ← SimpleGraph.vertexLength_def, hy.vertexLength_eq]; omega
      exact absurd (hlmax y (hM₁_fin.mem_toFinset.mpr hyM₁)) (not_le_of_gt hlt)
  exact ⟨l, hM₁_fin.mem_toFinset.mp hl_fin, fun h ↦ hx₀ (h ▸ hl_leaf), hl_leaf⟩

private lemma rpow_norm_sub_le_amenConst_mul_treeFunctional {p : ℝ} {M : Type u} [Finite M]
    {d : M → M → ℝ} (hd : Metric.IsPMetric p d) {N : Set M} {o : M} (ho : o ∈ N)
    {a : M → ℝ} (ha : ∀ x ∉ N, a x = 0) {T : SimpleGraph M} (hT : T.IsTree) :
    ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ ^ p ≤
      amenConst p d N ^ p * treeFunctional p d o hT a ^ p := by
  have hN := NormedSpace.LipschitzFreeP.isPBanachSpace (o := ⟨o, ho⟩) (hd.restrict N)
  have hle := (norm_deltaSum_le_amenConst_mul hd ho (exists_isPAmenableWith_of_finite hd N) ha
    (Set.toFinite _)).trans (mul_le_mul_of_nonneg_left (norm_le_treeFunctional hd hT a)
      (amenConst_nonneg p d N))
  have hpow := Real.rpow_le_rpow (hN.norm_nonneg _) hle hd.pos.le
  rwa [Real.mul_rpow (amenConst_nonneg p d N) (treeFunctional_nonneg p d o hT a)] at hpow

private lemma amenConst_le_max_of_rpow_split {p A A₁ A₂ t₁ t₂ t s₁ s₂ : ℝ}
    (hp : 0 < p) (hA0 : 0 ≤ A) (hA₁0 : 0 ≤ A₁) (hA₂0 : 0 ≤ A₂) (ht_pos : 0 < t)
    (ht₁0 : 0 ≤ t₁) (ht₂0 : 0 ≤ t₂) (ht_eq : t ^ p = t₁ ^ p + t₂ ^ p)
    (h_sum : (A * t) ^ p ≤ s₁ ^ p + s₂ ^ p) (hs₁ : s₁ ^ p ≤ A₁ ^ p * t₁ ^ p)
    (hs₂ : s₂ ^ p ≤ A₂ ^ p * t₂ ^ p) : A ≤ A₁ ∨ A ≤ A₂ := by
  have hA_pow : A ^ p * (t₁ ^ p + t₂ ^ p) ≤ max (A₁ ^ p) (A₂ ^ p) * (t₁ ^ p + t₂ ^ p) := by
    calc A ^ p * (t₁ ^ p + t₂ ^ p) = (A * t) ^ p := by rw [← ht_eq, Real.mul_rpow hA0 ht_pos.le]
      _ ≤ s₁ ^ p + s₂ ^ p := h_sum
      _ ≤ A₁ ^ p * t₁ ^ p + A₂ ^ p * t₂ ^ p := add_le_add hs₁ hs₂
      _ ≤ max (A₁ ^ p) (A₂ ^ p) * t₁ ^ p + max (A₁ ^ p) (A₂ ^ p) * t₂ ^ p :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht₁0 p))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht₂0 p))
      _ = max (A₁ ^ p) (A₂ ^ p) * (t₁ ^ p + t₂ ^ p) := by ring
  rcases le_max_iff.mp ((mul_le_mul_iff_left₀ (ht_eq ▸ Real.rpow_pos_of_pos ht_pos p)).mp hA_pow)
    with h1 | h2
  · left; have hw := Real.rpow_le_rpow (Real.rpow_nonneg hA0 p) h1 (one_div_pos.mpr hp).le
    rwa [← Real.rpow_mul hA0, ← Real.rpow_mul hA₁0, mul_one_div_cancel hp.ne',
      Real.rpow_one, Real.rpow_one] at hw
  · right; have hw := Real.rpow_le_rpow (Real.rpow_nonneg hA0 p) h2 (one_div_pos.mpr hp).le
    rwa [← Real.rpow_mul hA0, ← Real.rpow_mul hA₂0, mul_one_div_cancel hp.ne',
      Real.rpow_one, Real.rpow_one] at hw

private lemma ncard_preimage_lt_of_notMem {M : Type u} [Finite M] (K N : Set M)
    {x : M} (hxN : x ∈ N) (hxK : x ∉ K) : (Subtype.val ⁻¹' N : Set ↥K).ncard < N.ncard := by
  have himg : (Subtype.val : ↥K → M) '' (Subtype.val ⁻¹' N) = K ∩ N := by
    ext y; simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists]
    exact ⟨fun ⟨_, hyK, hyN, rfl⟩ ↦ ⟨hyK, hyN⟩, fun ⟨hyK, hyN⟩ ↦ ⟨y, hyK, hyN, rfl⟩⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
  exact Set.ncard_lt_ncard ⟨Set.inter_subset_right, fun h ↦ hxK (h hxN).1⟩ (Set.toFinite N)

private def preimageSwapEquiv {M : Type u} (N K : Set M) :
    ↥(Subtype.val ⁻¹' K : Set ↥N) ≃ ↥(Subtype.val ⁻¹' N : Set ↥K) where
  toFun u := ⟨⟨u.1.1, u.2⟩, u.1.2⟩
  invFun v := ⟨⟨v.1.1, v.2⟩, v.1.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- Leaf-reduction proposition (`prop:leafesInSubspace`): if an optimal pair `(a, T)` for
`amenConst p d N` does not satisfy `leaf(T) = N \ {o}` (and removing any point of `M \ N` strictly
decreases `amenConst`), then there exists a proper subspace `M' ⊂neq M` and `N' ⊂ M'` with
`|N'| < |N|` and `amenConst p d N ≤ amenConst p (subDist d M') N'`. -/
theorem exists_proper_subspace_amenConst_le_of_treeLeaves_ne
    {p : ℝ} {M : Type u} [Finite M] {d : M → M → ℝ} (hd : Metric.IsPMetric p d)
    {N : Set M} [Nontrivial N] {o : M} (ho : o ∈ N)
    (hdrop : ∀ z ∈ (Nᶜ : Set M),
      @amenConst p ↥({z}ᶜ : Set M) (subDist d ({z}ᶜ : Set M)) (Subtype.val ⁻¹' N) <
        amenConst p d N)
    {a : M → ℝ} (ha : ∀ x ∉ N, a x = 0) (T : RootedTree M o)
    (hamen : amenConst p d N =
      ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ / treeFunctional p d o T.2 a)
    (hleaf : treeLeaves T.2 o ≠ N \ {o}) :
    ∃ (M' : Set M) (N' : Set M') (o' : M'),
      o' ∈ N' ∧ N'.Nontrivial ∧ M' ≠ Set.univ ∧ N'.ncard < N.ncard ∧
      amenConst p d N ≤ @amenConst p ↥M' (subDist d M') N' := by
  classical
  have h1_le_A : 1 ≤ amenConst p d N :=
    one_le_amenConst (Set.nontrivial_coe_sort.mp inferInstance)
      (exists_isPAmenableWith_of_finite hd N)
  have hTa_pos : 0 < treeFunctional p d o T.2 a := by
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) (treeFunctional_nonneg p d o T.2 a), div_zero] at hamen
    linarith
  have hdeg : ∀ z ∈ (Nᶜ : Set M), 2 ≤ (treeDesc T.2 o z).ncard := fun z hz ↦ by_contra fun hlt ↦ by
    have hzo : z ≠ o := fun h ↦ hz (h ▸ ho)
    have hle_T := norm_sub_le_treeFunctional_of_lt_two hd hzo (ha z hz) T (not_le.mp hlt)
    let Mz : Set M := ({z}ᶜ : Set M); let Nz : Set Mz := Subtype.val ⁻¹' N
    let oz : Mz := ⟨o, hzo.symm⟩; have hoz : oz ∈ Nz := ho
    let e : ↥Nz ≃ ↥N := ⟨fun u ↦ ⟨u.1.1, u.2⟩,
      fun v ↦ ⟨⟨v.1, fun h ↦ hz (h ▸ v.2)⟩, v.2⟩, fun _ ↦ Subtype.ext (Subtype.ext rfl),
      fun _ ↦ Subtype.ext rfl⟩
    have hN_iso : ‖deltaSum p (subDist (subDist d Mz) Nz) ⟨oz, hoz⟩ (fun u ↦ a u.1.1)‖ =
        ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ := by
      let _ : Finite Nz := Set.toFinite Nz
      have h := norm_deltaSum_eq_of_isometry ((hd.restrict Mz).restrict Nz) (hd.restrict N) e
        (fun _ _ ↦ rfl) ⟨oz, hoz⟩ (a := fun u ↦ a u.1.1) (Set.toFinite _)
      rw [show e ⟨oz, hoz⟩ = ⟨o, ho⟩ from Subtype.ext rfl] at h; rw [← h]
      exact congrArg norm (deltaSum_congr_of_ne fun _ _ ↦ rfl)
    have hMz_pos : 0 < ‖deltaSum p (subDist d Mz) oz (fun u ↦ a u.1)‖ := by
      have hN_pos : 0 < ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ := by
        rw [(div_eq_iff hTa_pos.ne').mp hamen.symm]; exact mul_pos (by linarith) hTa_pos
      refine lt_of_le_of_ne ((NormedSpace.LipschitzFreeP.isPBanachSpace (o := oz)
        (hd.restrict Mz)).norm_nonneg _) (Ne.symm fun h0 ↦ ?_)
      have ha_zero := eq_zero_of_norm_deltaSum_eq_zero (hd.restrict Mz) h0
      have hN0 : deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1) = 0 :=
        (deltaSum_congr_of_ne (p := p) (d := subDist d N) (o := ⟨o, ho⟩)
          (a := fun u : N ↦ a u.1) (b := 0)
          fun u hu ↦ ha_zero ⟨u.1, fun h ↦ hz (h ▸ u.2)⟩
            fun h ↦ hu (Subtype.ext (congrArg (Subtype.val : Mz → M) h))).trans deltaSum_zero
      rw [hN0, (NormedSpace.LipschitzFreeP.isPBanachSpace (o := ⟨o, ho⟩)
        (hd.restrict N)).norm_zero] at hN_pos
      exact lt_irrefl 0 hN_pos
    have hle_Mz : amenConst p d N ≤ amenConst p (subDist d Mz) Nz := by
      calc amenConst p d N = ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ /
            treeFunctional p d o T.2 a := hamen
        _ ≤ ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ /
            ‖deltaSum p (subDist d Mz) oz (fun u ↦ a u.1)‖ := div_le_div_of_nonneg_left
            ((NormedSpace.LipschitzFreeP.isPBanachSpace (o := ⟨o, ho⟩)
              (hd.restrict N)).norm_nonneg _) hMz_pos hle_T
        _ = ‖deltaSum p (subDist (subDist d Mz) Nz) ⟨oz, hoz⟩ (fun u ↦ a u.1.1)‖ /
            ‖deltaSum p (subDist d Mz) oz (fun u ↦ a u.1)‖ := by rw [hN_iso]
        _ ≤ amenConst p (subDist d Mz) Nz := le_amenConst_of_deltaSum (hd.restrict Mz) hoz
            (exists_isPAmenableWith_of_finite (hd.restrict Mz) Nz)
            (fun u hu ↦ ha u.1 hu) (Set.toFinite _) hMz_pos
    exact absurd (hdrop z hz) (not_lt_of_ge hle_Mz)
  have hleaf_sub : treeLeaves T.2 o ⊆ N \ {o} := fun x hx ↦
    ⟨by_contra fun hxN ↦ by
      have h2 := hdeg x hxN; rw [(mem_treeLeaves_iff T.2).mp hx, Set.ncard_empty] at h2; omega,
     fun hxo ↦ by
      obtain ⟨y, hy⟩ := exists_ne (⟨o, ho⟩ : N)
      have _ : Nontrivial M := ⟨⟨y.1, o, fun h ↦ hy (Subtype.ext h)⟩⟩
      exact root_notMem_treeLeaves T.2 o (hxo ▸ hx)⟩
  obtain ⟨x₀, ⟨hx₀N, hx₀o⟩, hx₀_nleaf⟩ : ∃ x₀ ∈ N \ {o}, x₀ ∉ treeLeaves T.2 o := by
    by_contra hno; push Not at hno; exact hleaf (Set.Subset.antisymm hleaf_sub hno)
  let M₁ : Set M := subtreeVertices T.2 o x₀; let M₂ : Set M := M₁ᶜ ∪ {x₀}
  have hU_M : M₁ ∪ M₂ = Set.univ := by
    ext y; simp only [M₂, Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
  have hI_M : M₁ ∩ M₂ = {x₀} := by
    ext y; simp only [M₂, Set.mem_inter_iff, Set.mem_union,
      Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim (fun h ↦ absurd h1 h) id,
      fun h ↦ ⟨h ▸ self_mem_subtreeVertices T.2 o x₀, Or.inr h⟩⟩
  have hx₀₁ : x₀ ∈ M₁ := self_mem_subtreeVertices T.2 o x₀; have hx₀₂ : x₀ ∈ M₂ := Or.inr rfl
  have ho_not_M₁ : o ∉ M₁ := root_notMem_subtreeVertices_of_ne T.2 hx₀o
  have ho₂ : o ∈ M₂ := Or.inl ho_not_M₁
  let T₁ := T.1.induce M₁; let T₂ := T.1.induce M₂
  have hT₁ := induce_subtreeVertices_isTree T.2 o x₀
  have hT₂ := induce_compl_subtreeVertices_insert_isTree T.2 hx₀o
  have hsplit_T := splitTheTree hd.pos d hU_M hI_M ho₂ T.2 hT₁ hT₂
    (adj_iff_induce_subtree_split T.2) a
  let K₁ : Set ↥N := Subtype.val ⁻¹' M₁; let K₂ : Set ↥N := Subtype.val ⁻¹' M₂
  let x₀N : ↥N := ⟨x₀, hx₀N⟩; let oN : ↥N := ⟨o, ho⟩
  have hU_K : K₁ ∪ K₂ = Set.univ := by
    ext u; simp only [K₁, K₂, Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
    exact (Set.mem_union _ _ _).mp (hU_M.ge (Set.mem_univ u.1))
  have hI_K : K₁ ∩ K₂ = {x₀N} := by
    ext u; simp only [K₁, K₂, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Subtype.ext_iff]
    simpa only [Set.mem_inter_iff, Set.mem_singleton_iff] using Set.ext_iff.mp hI_M u.1
  let _ : Finite ↥N := Set.toFinite N; let _ : Finite ↥K₁ := Set.toFinite K₁
  let _ : Finite ↥K₂ := Set.toFinite K₂; let _ : Finite ↥M₁ := Set.toFinite M₁
  let _ : Finite ↥M₂ := Set.toFinite M₂
  obtain ⟨l, hlM₁, hlx₀, hl_leaf⟩ := exists_leaf_in_subtree_of_notMem_treeLeaves T.2 hx₀_nleaf
  have hlN : l ∈ N := (hleaf_sub hl_leaf).1
  have hl_not_M₂ : l ∉ M₂ := fun hlM₂ ↦ hlx₀ (Set.mem_singleton_iff.mp (hI_M ▸ ⟨hlM₁, hlM₂⟩))
  let N₁ : Set ↥M₁ := Subtype.val ⁻¹' N; let N₂ : Set ↥M₂ := Subtype.val ⁻¹' N
  have hN₁_nt : N₁.Nontrivial :=
    ⟨⟨x₀, hx₀₁⟩, hx₀N, ⟨l, hlM₁⟩, hlN, fun h ↦ hlx₀ (congrArg Subtype.val h).symm⟩
  have hN₂_nt : N₂.Nontrivial :=
    ⟨⟨o, ho₂⟩, ho, ⟨x₀, hx₀₂⟩, hx₀N, fun h ↦ hx₀o (congrArg Subtype.val h).symm⟩
  have hK₁_nt : Nontrivial ↥K₁ :=
    ⟨⟨⟨x₀N, hx₀₁⟩, ⟨⟨l, hlN⟩, hlM₁⟩, fun h ↦ hlx₀ (congrArg (fun z : K₁ ↦ z.1.1) h).symm⟩⟩
  have hK₂_nt : Nontrivial ↥K₂ :=
    ⟨⟨⟨oN, ho₂⟩, ⟨⟨x₀, hx₀N⟩, hx₀₂⟩, fun h ↦ hx₀o (congrArg (fun z : K₂ ↦ z.1.1) h).symm⟩⟩
  let aN : ↥N → ℝ := fun u ↦ a u.1; let aK₁ : ↥K₁ → ℝ := fun u ↦ aN u.1
  let aK₂ : ↥K₂ → ℝ := fun v ↦ splitGlueCoeff K₁ x₀N aN v.1
  obtain ⟨S₁, hS₁_eq⟩ := exists_rootedTree_treeFunctional_eq_norm
    ((hd.restrict N).restrict K₁) (o := ⟨x₀N, hx₀₁⟩) aK₁
  obtain ⟨S₂, hS₂_eq⟩ := exists_rootedTree_treeFunctional_eq_norm
    ((hd.restrict N).restrict K₂) (o := ⟨oN, ho₂⟩) aK₂
  let S : SimpleGraph ↥N := glueTrees K₁ K₂ S₁.1 S₂.1
  have hS : S.IsTree := glueTrees_isTree hU_K hI_K S₁.2 S₂.2
  have hsplit_S := splitTheTree hd.pos (subDist d N) hU_K hI_K (show oN ∈ K₂ from ho₂) hS
    S₁.2 S₂.2 (glueTrees_adj_iff K₁ K₂ S₁.1 S₂.1) aN
  have hK₁_norm : ‖deltaSum p (subDist (subDist d N) K₁) ⟨x₀N, hx₀₁⟩ aK₁‖ =
      ‖deltaSum p (subDist (subDist d M₁) N₁) ⟨⟨x₀, hx₀₁⟩, hx₀N⟩ (fun u ↦ a u.1.1)‖ := by
    have h := norm_deltaSum_eq_of_isometry ((hd.restrict N).restrict K₁)
      ((hd.restrict M₁).restrict N₁) (preimageSwapEquiv N M₁) (fun _ _ ↦ rfl) ⟨x₀N, hx₀₁⟩
      (a := aK₁) (Set.toFinite _)
    rw [show preimageSwapEquiv N M₁ ⟨x₀N, hx₀₁⟩ = ⟨⟨x₀, hx₀₁⟩, hx₀N⟩ from
      Subtype.ext (Subtype.ext rfl)] at h
    rw [← h]; exact congrArg norm (deltaSum_congr_of_ne fun _ _ ↦ rfl)
  have hK₂_glue : ∑ᶠ z ∈ K₁, aN z = ∑ᶠ z ∈ M₁, a z := by
    have himg : (Subtype.val : ↥N → M) '' K₁ = M₁ ∩ N := by
      ext y; simp only [K₁, Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists]
      exact ⟨fun ⟨z, hzN, hzM, hzy⟩ ↦ ⟨hzy ▸ hzM, hzy ▸ hzN⟩, fun ⟨hzM, hzN⟩ ↦ ⟨y, hzN, hzM, rfl⟩⟩
    rw [← finsum_mem_image Subtype.val_injective.injOn, himg]
    have hsub : M₁ = (M₁ ∩ N) ∪ (M₁ \ N) := by
      ext y; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hdisj_MN : Disjoint (M₁ ∩ N) (M₁ \ N) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hzero_diff : ∑ᶠ z ∈ M₁ \ N, a z = 0 := by
      rw [finsum_mem_def]
      exact finsum_eq_zero_of_forall_eq_zero fun z ↦
        Set.indicator_apply_eq_zero.mpr fun hz ↦ ha z hz.2
    conv_rhs => rw [hsub, finsum_mem_union hdisj_MN (Set.toFinite _) (Set.toFinite _),
      hzero_diff, add_zero]
  have hK₂_norm : ‖deltaSum p (subDist (subDist d N) K₂) ⟨oN, ho₂⟩ aK₂‖ =
      ‖deltaSum p (subDist (subDist d M₂) N₂) ⟨⟨o, ho₂⟩, ho⟩
        (fun v ↦ splitGlueCoeff M₁ x₀ a v.1.1)‖ := by
    have h := norm_deltaSum_eq_of_isometry ((hd.restrict N).restrict K₂)
      ((hd.restrict M₂).restrict N₂) (preimageSwapEquiv N M₂) (fun _ _ ↦ rfl) ⟨oN, ho₂⟩
      (a := aK₂) (Set.toFinite _)
    rw [show preimageSwapEquiv N M₂ ⟨oN, ho₂⟩ = ⟨⟨o, ho₂⟩, ho⟩ from
      Subtype.ext (Subtype.ext rfl)] at h
    rw [← h]; refine congrArg norm (deltaSum_congr_of_ne fun v _ ↦ ?_)
    dsimp only [aK₂]; by_cases hv : v.1.1 = x₀
    · rw [show ((preimageSwapEquiv N M₂).symm v).1 = x₀N from Subtype.ext hv,
        splitGlueCoeff_self, hv, splitGlueCoeff_self, hK₂_glue]
    · rw [splitGlueCoeff_of_ne K₁ (fun h ↦ hv (congrArg Subtype.val h)),
        splitGlueCoeff_of_ne M₁ hv]; rfl
  have hs₁_le := rpow_norm_sub_le_amenConst_mul_treeFunctional (hd.restrict M₁)
    (show (⟨x₀, hx₀₁⟩ : M₁) ∈ N₁ from hx₀N) (fun u hu ↦ ha u.1 hu) hT₁
  have hs₂_le := rpow_norm_sub_le_amenConst_mul_treeFunctional (hd.restrict M₂)
    (show (⟨o, ho₂⟩ : M₂) ∈ N₂ from ho) (a := fun v ↦ splitGlueCoeff M₁ x₀ a v.1) (fun v hv ↦ by
      rw [splitGlueCoeff_of_ne M₁ (fun (h : v.1 = x₀) ↦ hv (show v.1 ∈ N from h ▸ hx₀N))]
      exact ha v.1 hv) hT₂
  have hnorm_S :
      (amenConst p d N * treeFunctional p d o T.2 a) ^ p ≤
        ‖deltaSum p (subDist (subDist d M₁) N₁) ⟨⟨x₀, hx₀₁⟩, hx₀N⟩ (fun u ↦ a u.1.1)‖ ^ p +
          ‖deltaSum p (subDist (subDist d M₂) N₂) ⟨⟨o, ho₂⟩, ho⟩
            (fun v ↦ splitGlueCoeff M₁ x₀ a v.1.1)‖ ^ p := by
    rw [← (div_eq_iff hTa_pos.ne').mp hamen.symm]
    have h1 := norm_rpow_le_treeFunctionalRpow (o := oN) (hd.restrict N) hS aN
    rwa [← treeFunctional_rpow hd.pos, hsplit_S, hS₁_eq, hS₂_eq, hK₁_norm, hK₂_norm] at h1
  rcases amenConst_le_max_of_rpow_split hd.pos (amenConst_nonneg p d N)
      (amenConst_nonneg p (subDist d M₁) N₁) (amenConst_nonneg p (subDist d M₂) N₂)
      hTa_pos (treeFunctional_nonneg _ _ _ _ _) (treeFunctional_nonneg _ _ _ _ _)
      hsplit_T hnorm_S hs₁_le hs₂_le with hA₁ | hA₂
  · exact ⟨M₁, N₁, ⟨x₀, hx₀₁⟩, hx₀N, hN₁_nt, fun h ↦ ho_not_M₁ (h ▸ Set.mem_univ o),
      ncard_preimage_lt_of_notMem M₁ N ho ho_not_M₁, hA₁⟩
  · exact ⟨M₂, N₂, ⟨o, ho₂⟩, ho, hN₂_nt, fun h ↦ hl_not_M₂ (h ▸ Set.mem_univ l),
      ncard_preimage_lt_of_notMem M₂ N hlN hl_not_M₂, hA₂⟩

end LeavesInSubspace

/-! ### 5. Reduction to Weighted Trees (`thm:reductionExamples`) -/

section WeightedTreeReduction

private lemma bddAbove_absAmenBounded {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (n k : ℕ) :
    BddAbove {r : ℝ | ∃ (M : Type) (_ : Finite M) (d : M → M → ℝ) (N : Set M) (o : M),
      Metric.IsPMetric q d ∧ o ∈ N ∧ Nat.card ↥(N \ {o}) ≤ n ∧
      Nat.card ↥({o}ᶜ : Set M) ≤ k ∧ r = amenConst p d N} := by
  refine ⟨(k + 1 : ℝ) ^ (1 / q), ?_⟩
  rintro r ⟨M, _, d, N, o, hdq, ho, _, hM, rfl⟩
  refine (amenConst_le_rpow_of_finite hp0 hpq hdq ho).2.trans
    (Real.rpow_le_rpow (by positivity) ?_ (one_div_pos.mpr hdq.pos).le)
  have hle_k : (Nᶜ : Set M).ncard ≤ k := by
    refine (Set.ncard_le_ncard (show (Nᶜ : Set M) ⊆ ({o}ᶜ : Set M) from fun _ hx h ↦ hx (h ▸ ho))
      (Set.toFinite _)).trans ?_
    rw [← Nat.card_coe_set_eq]; exact hM
  exact_mod_cast (by omega : (Nᶜ : Set M).ncard + 1 ≤ k + 1)

private lemma absAmenBounded_le_of_le {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : absAmenBounded p q n k₁ ≤ absAmenBounded p q n k₂ := by
  rw [absAmenBounded_def]
  refine Real.sSup_le ?_ (absAmenBounded_nonneg p q n k₂)
  rintro r ⟨M, _, d, N, o, hdq, ho, hNn, hMk, rfl⟩
  rw [absAmenBounded_def]
  exact le_csSup (bddAbove_absAmenBounded hp0 hpq n k₂)
    ⟨M, inferInstance, d, N, o, hdq, ho, hNn, hMk.trans hk, rfl⟩

private lemma one_le_absAmenBounded {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {n k : ℕ} (hn1 : 1 ≤ n) (hk1 : 1 ≤ k) : 1 ≤ absAmenBounded p q n k := by
  have hdq : Metric.IsPMetric q (discreteDist : Fin 2 → Fin 2 → ℝ) :=
    isPMetric_discreteDist (hp0.trans_le hpq) hq1
  have h1 : 1 ≤ amenConst p (discreteDist : Fin 2 → Fin 2 → ℝ) Set.univ :=
    one_le_amenConst ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by decide⟩
      (exists_isPAmenableWith_of_finite (hdq.mono hp0 hpq) Set.univ)
  have hN : Nat.card ↥((Set.univ : Set (Fin 2)) \ {0}) ≤ n := by
    have hs : (Set.univ : Set (Fin 2)) \ {0} = {1} := by ext x; fin_cases x <;> simp
    rw [hs, Nat.card_coe_set_eq, Set.ncard_singleton]; omega
  have hM : Nat.card ↥({0}ᶜ : Set (Fin 2)) ≤ k := by
    have hs : ({0}ᶜ : Set (Fin 2)) = {1} := by ext x; fin_cases x <;> simp
    rw [hs, Nat.card_coe_set_eq, Set.ncard_singleton]; omega
  rw [absAmenBounded_def]
  exact h1.trans (le_csSup (bddAbove_absAmenBounded hp0 hpq n k)
    ⟨Fin 2, inferInstance, discreteDist, Set.univ, 0, hdq, Set.mem_univ 0, hN, hM, rfl⟩)

private lemma fin_compl_zero_ncard (k : ℕ) :
    ({(0 : Fin (k + 1))}ᶜ : Set (Fin (k + 1))).ncard = k := by
  have h := Set.ncard_add_ncard_compl ({(0 : Fin (k + 1))} : Set (Fin (k + 1)))
  rw [Set.ncard_singleton, Nat.card_fin] at h; omega

private lemma natCard_sdiff_preimage {M : Type u} (K N : Set M) {o : M} (hoK : o ∈ K) :
    Nat.card ↥((Subtype.val ⁻¹' N : Set ↥K) \ {⟨o, hoK⟩}) = Nat.card ↥((N ∩ K) \ {o}) := by
  have himg : (Subtype.val : ↥K → M) '' ((Subtype.val ⁻¹' N : Set ↥K) \ {⟨o, hoK⟩}) =
      (N ∩ K) \ {o} := by
    ext x; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_preimage, Set.mem_inter_iff,
      Set.mem_singleton_iff, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨hxK, hxN, hxo⟩ ↦ ⟨⟨hxN, hxK⟩, fun h ↦ hxo (Subtype.ext h)⟩,
      fun ⟨⟨hxN, hxK⟩, hxo⟩ ↦ ⟨hxK, hxN, fun h ↦ hxo (congrArg Subtype.val h)⟩⟩
  rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
    ← Nat.card_coe_set_eq]

private lemma natCard_compl_lt_of_ne_univ {M : Type*} [Finite M] {K : Set M}
    {o : M} {oK : ↥K} (hKne : K ≠ Set.univ) {k : ℕ} (hk : Nat.card ↥({o}ᶜ : Set M) = k) :
    Nat.card ↥({oK}ᶜ : Set ↥K) ≤ k - 1 := by
  let _ : Finite ↥K := Set.toFinite K
  have hlt := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hKne) (Set.toFinite _)
  rw [Set.ncard_univ] at hlt
  have h1 := Set.ncard_add_ncard_compl ({oK} : Set ↥K)
  have h2 := Set.ncard_add_ncard_compl ({o} : Set M)
  rw [Set.ncard_singleton, Nat.card_coe_set_eq] at h1
  rw [Set.ncard_singleton, ← Nat.card_coe_set_eq, hk] at h2
  rw [Nat.card_coe_set_eq]; omega

private lemma norm_deltaSum_restrict_eq_of_eq {p : ℝ} {M : Type u}
    {d : M → M → ℝ} {N₁ N₂ : Set M} (hN : N₁ = N₂) {o : M} (ho₁ : o ∈ N₁) (ho₂ : o ∈ N₂)
    (a : M → ℝ) :
    ‖deltaSum p (subDist d N₁) ⟨o, ho₁⟩ (fun u ↦ a u.1)‖ =
      ‖deltaSum p (subDist d N₂) ⟨o, ho₂⟩ (fun u ↦ a u.1)‖ := by
  subst hN; exact congrArg norm (deltaSum_congr_of_ne fun _ _ ↦ rfl)

private noncomputable def starWeightedTree (k : ℕ) : WeightedRootedTrees k where
  graph := (starRootedTree (Fin (k + 1)) 0).1
  isTree := (starRootedTree (Fin (k + 1)) 0).2
  weight _ := 1
  weight_pos _ _ := zero_lt_one

private lemma treeLeaves_starWeightedTree {k : ℕ} (hk : 1 ≤ k) :
    treeLeaves (starWeightedTree k).isTree 0 = ({0}ᶜ : Set (Fin (k + 1))) := by
  have _ : Nontrivial (Fin (k + 1)) := ⟨⟨0, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  ext x; simp only [mem_treeLeaves_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨fun hx h ↦ root_notMem_treeLeaves (starWeightedTree k).isTree 0
      ((mem_treeLeaves_iff _).mpr (h ▸ hx)),
    fun hx ↦ Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ hx ?_⟩
  have hc := (mem_treeDesc_iff (starWeightedTree k).isTree).mp hy
  have hadj : (starRootedTree (Fin (k + 1)) 0).1.Adj x y := hc.adj
  rw [starRootedTree_adj] at hadj
  exact (hadj.2.resolve_left hc.ne_root.symm).symm

private lemma one_le_amenConst_weightedTree {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (T : WeightedRootedTrees k) :
    1 ≤ amenConst p (weightedTreeDist q T.isTree T.weight)
      (insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0)) := by
  have _ : Nontrivial (Fin (k + 1)) := ⟨⟨0, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  obtain ⟨l, hl, hlo⟩ := exists_mem_treeLeaves_ne T.isTree 0
  exact one_le_amenConst ⟨0, Set.mem_insert _ _, l, Set.mem_insert_of_mem _ hl, hlo.symm⟩
    (exists_isPAmenableWith_of_finite ((T.isPMetric (hp0.trans_le hpq) hq1).mono hp0 hpq) _)

private lemma amenConst_weightedTree_le_absAmenBounded {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    (hq1 : q ≤ 1) {n k : ℕ} (T : WeightedRootedTrees k)
    (hTn : (treeLeaves T.isTree (0 : Fin (k + 1))).ncard ≤ n) :
    amenConst p (weightedTreeDist q T.isTree T.weight)
      (insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0)) ≤ absAmenBounded p q n k := by
  have hNs : (insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0) \ {0}).ncard ≤ n :=
    (Set.ncard_le_ncard
      (show insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0) \ {0} ⊆ treeLeaves T.isTree 0 from
        fun _ hx ↦ hx.1.resolve_left hx.2) (Set.toFinite _)).trans hTn
  rw [absAmenBounded_def]
  exact le_csSup (bddAbove_absAmenBounded hp0 hpq n k)
    ⟨Fin (k + 1), inferInstance, weightedTreeDist q T.isTree T.weight,
      insert 0 (treeLeaves T.isTree 0), 0, T.isPMetric (hp0.trans_le hpq) hq1,
      Set.mem_insert _ _, by rwa [Nat.card_coe_set_eq],
      by rw [Nat.card_coe_set_eq, fin_compl_zero_ncard], rfl⟩

private lemma ratio_le_amenConst_of_treeFunctional_pos {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    (hq1 : q ≤ 1) {k : ℕ} (T : WeightedRootedTrees k) {a : Fin (k + 1) → ℝ}
    (ha : ∀ x ∉ treeLeaves T.isTree 0, a x = 0)
    (hTa : 0 < treeFunctional p (weightedTreeDist q T.isTree T.weight) 0 T.isTree a) :
    ‖deltaSum p (subDist (weightedTreeDist q T.isTree T.weight) (insert 0 (treeLeaves T.isTree 0)))
        ⟨0, Set.mem_insert _ _⟩ (fun u ↦ a u.1)‖ /
      treeFunctional p (weightedTreeDist q T.isTree T.weight) 0 T.isTree a ≤
        amenConst p (weightedTreeDist q T.isTree T.weight)
          (insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0)) := by
  have hdp := (T.isPMetric (hp0.trans_le hpq) hq1).mono hp0 hpq
  refine (div_le_iff₀ hTa).mpr ?_
  exact (norm_deltaSum_le_amenConst_mul hdp (Set.mem_insert _ _)
      (exists_isPAmenableWith_of_finite hdp _)
      (fun x hx ↦ ha x fun h ↦ hx (Set.mem_insert_of_mem _ h)) (Set.toFinite _)).trans
    (mul_le_mul_of_nonneg_left (norm_le_treeFunctional hdp T.isTree a) (amenConst_nonneg p _ _))

private lemma weightedTree_transport {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {M : Type} [Finite M] {d : M → M → ℝ} (hdq : Metric.IsPMetric q d) {o : M} {k : ℕ}
    (e : M ≃ Fin (k + 1)) (heo : e o = 0) (T : RootedTree M o) (a : M → ℝ)
    (ha : ∀ x ∉ treeLeaves T.2 o, a x = 0) :
    ∃ (T' : WeightedRootedTrees k) (b : Fin (k + 1) → ℝ),
      (treeLeaves T'.isTree 0).ncard = (treeLeaves T.2 o).ncard ∧
      (∀ x ∉ treeLeaves T'.isTree 0, b x = 0) ∧
      treeFunctional p (weightedTreeDist q T'.isTree T'.weight) 0 T'.isTree b =
        treeFunctional p (treeMetric q T.2 d hdq.symm) o T.2 a ∧
      ‖deltaSum p (subDist (weightedTreeDist q T'.isTree T'.weight)
          (insert 0 (treeLeaves T'.isTree 0))) ⟨0, Set.mem_insert _ _⟩ (fun u ↦ b u.1)‖ =
        ‖deltaSum p (subDist (treeMetric q T.2 d hdq.symm)
          (insert o (treeLeaves T.2 o))) ⟨o, Set.mem_insert _ _⟩ (fun u ↦ a u.1)‖ := by
  let G' : SimpleGraph (Fin (k + 1)) := T.1.comap e.symm
  let iso : T.1 ≃g G' := ⟨e, fun {u v} ↦ by simp [G']⟩
  have hG' : G'.IsTree := ⟨⟨fun u v ↦ by
    simpa [iso] using (T.2.connected (e.symm u) (e.symm v)).map iso.toHom⟩,
    fun _ _ hc ↦ T.2.isAcyclic _ (hc.map (f := iso.symm.toHom) e.symm.injective)⟩
  let T' : WeightedRootedTrees k :=
    { graph := G', isTree := hG',
      weight := sym2Weight (fun x y ↦ d (e.symm x) (e.symm y)) (fun x y ↦ hdq.symm _ _),
      weight_pos := fun s hs ↦ by
        induction s using Sym2.inductionOn with
        | _ x y =>
          rw [SimpleGraph.mem_edgeSet] at hs; simp only [sym2Weight_mk]
          exact hdq.pos_of_ne (T.1.ne_of_adj hs) }
  have hpath : ∀ u v : M, hG'.uniquePath (e u) (e v) = (T.2.uniquePath u v).map iso.toHom :=
    fun u v ↦ (hG'.uniquePath_eq_of_isPath
      ((T.2.uniquePath_isPath u v).map (f := iso.toHom) e.injective)).symm
  have hdist : ∀ u v : M,
      weightedTreeDist q T'.isTree T'.weight (e u) (e v) = treeMetric q T.2 d hdq.symm u v := by
    intro u v
    rw [weightedTreeDist_def, treeMetric_def, weightedTreeDist_def, hpath u v,
      SimpleGraph.Walk.edges_map, List.map_map]
    congr 1; refine congrArg List.sum (List.map_congr_left fun s _ ↦ ?_)
    induction s using Sym2.inductionOn with | _ x y => simp [T', iso, sym2Weight_mk]
  have hanc : ∀ u v : M, hG'.IsAncestor 0 (e u) (e v) ↔ T.2.IsAncestor o u v := fun u v ↦ by
    rw [hG'.isAncestor_def, T.2.isAncestor_def, ← heo, hpath o v,
      SimpleGraph.Walk.support_map, List.mem_map]
    exact ⟨fun ⟨w, hw, hwe⟩ ↦ e.injective hwe ▸ hw, fun hu ↦ ⟨u, hu, rfl⟩⟩
  have hchild : ∀ u v : M, hG'.IsChild 0 (e u) (e v) ↔ T.2.IsChild o u v := fun u v ↦ by
    rw [hG'.isChild_def, T.2.isChild_def, hanc u v]; simp [G']
  have hleaves : treeLeaves T'.isTree 0 = e '' treeLeaves T.2 o := by
    ext y; obtain ⟨v, rfl⟩ := e.surjective y
    simp only [mem_treeLeaves_iff, e.image_eq_preimage_symm, Set.mem_preimage, e.symm_apply_apply]
    refine ⟨fun he0 ↦ Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_,
      fun he0 ↦ Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
    · have : e w ∈ treeDesc T'.isTree 0 (e v) :=
        (mem_treeDesc_iff T'.isTree).mpr ((hchild v w).mpr ((mem_treeDesc_iff T.2).mp hw))
      rw [he0] at this; exact this
    · obtain ⟨u, rfl⟩ := e.surjective w
      have : u ∈ treeDesc T.2 o v :=
        (mem_treeDesc_iff T.2).mpr ((hchild v u).mp ((mem_treeDesc_iff T'.isTree).mp hw))
      rw [he0] at this; exact this
  let b : Fin (k + 1) → ℝ := fun y ↦ a (e.symm y)
  have hfunc : treeFunctional p (weightedTreeDist q T'.isTree T'.weight) 0 T'.isTree b =
      treeFunctional p (treeMetric q T.2 d hdq.symm) o T.2 a := by
    rw [treeFunctional_def, treeFunctional_def, treeFunctionalRpow_def, treeFunctionalRpow_def]
    have hcompl : ({(0 : Fin (k + 1))}ᶜ : Set (Fin (k + 1))) = e '' ({o}ᶜ : Set M) := by
      ext y; obtain ⟨v, rfl⟩ := e.surjective y
      simp [Set.mem_compl_iff, Set.mem_singleton_iff, ← heo]
    rw [hcompl, finsum_mem_image e.injective.injOn]; congr 1
    refine finsum_mem_congr rfl fun u hu ↦ ?_
    have hsub : subtreeVertices T'.isTree 0 (e u) = e '' subtreeVertices T.2 o u := by
      ext y; obtain ⟨v, rfl⟩ := e.surjective y
      simp only [mem_subtreeVertices_iff, hanc, Set.mem_image]
      exact ⟨fun h ↦ ⟨v, h, rfl⟩, fun ⟨w, hw, hwe⟩ ↦ e.injective hwe ▸ hw⟩
    have hpred : treePred T'.isTree 0 (e u) = e (treePred T.2 o u) :=
      (treePred_eq_iff T'.isTree fun h ↦
        Set.mem_compl_singleton_iff.mp hu (e.injective (h.trans heo.symm))).mpr
        ((hchild _ _).mpr (isChild_treePred T.2 (Set.mem_compl_singleton_iff.mp hu)))
    have hcoeff : subtreeCoeff T'.isTree 0 (e u) b = subtreeCoeff T.2 o u a := by
      rw [subtreeCoeff_def, hsub, finsum_mem_image e.injective.injOn, subtreeCoeff_def]
      exact finsum_mem_congr rfl fun z _ ↦ by simp [b]
    rw [hcoeff, hpred, hdist]
  have he_ins : e '' insert o (treeLeaves T.2 o) = insert 0 (treeLeaves T'.isTree 0) := by
    rw [Set.image_insert_eq, heo, hleaves]
  let eN : ↥(insert o (treeLeaves T.2 o)) ≃ ↥(insert 0 (treeLeaves T'.isTree 0)) :=
    ⟨fun u ↦ ⟨e u.1, he_ins ▸ Set.mem_image_of_mem e u.2⟩,
     fun v ↦ ⟨e.symm v.1, by
       have hv : v.1 ∈ e '' insert o (treeLeaves T.2 o) := he_ins.symm ▸ v.2
       rcases hv with ⟨x, hx, hxv⟩; exact (e.symm_apply_eq.mpr hxv.symm) ▸ hx⟩,
     fun _ ↦ Subtype.ext (e.symm_apply_apply _), fun _ ↦ Subtype.ext (e.apply_symm_apply _)⟩
  have hdelta : ‖deltaSum p (subDist (weightedTreeDist q T'.isTree T'.weight)
      (insert 0 (treeLeaves T'.isTree 0))) ⟨0, Set.mem_insert _ _⟩ (fun u ↦ b u.1)‖ =
      ‖deltaSum p (subDist (treeMetric q T.2 d hdq.symm)
        (insert o (treeLeaves T.2 o))) ⟨o, Set.mem_insert _ _⟩ (fun u ↦ a u.1)‖ := by
    have h := norm_deltaSum_eq_of_isometry
      (((isPMetric_treeMetric (hp0.trans_le hpq) hq1 T.2 hdq).mono hp0 hpq).restrict _)
      (((T'.isPMetric (hp0.trans_le hpq) hq1).mono hp0 hpq).restrict _) eN
      (fun u v ↦ hdist u.1 v.1) ⟨o, Set.mem_insert _ _⟩ (a := fun u ↦ a u.1) (Set.toFinite _)
    rw [show eN ⟨o, Set.mem_insert _ _⟩ = ⟨0, Set.mem_insert _ _⟩ from Subtype.ext heo] at h
    rw [← h]; exact congrArg norm (deltaSum_congr_of_ne fun _ _ ↦ rfl)
  refine ⟨T', b, ?_, fun x hx ↦ ha (e.symm x) ?_, hfunc, hdelta⟩
  · rw [hleaves, Set.ncard_image_of_injective _ e.injective]
  · intro h; exact hx (hleaves ▸ ⟨e.symm x, h, e.apply_symm_apply x⟩)

private lemma absAmenBounded_eq_sup_weightedTrees_aux {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    (hq1 : q ≤ 1) {n k : ℕ} (hn1 : 1 ≤ n) (hk2 : 2 ≤ k) :
    absAmenBounded p q n k =
      sSup (insert (absAmenBounded p q n (k - 1)) {r : ℝ | ∃ T : WeightedRootedTrees k,
        (treeLeaves T.isTree (0 : Fin (k + 1))).ncard ≤ n ∧
          r = amenConst p (weightedTreeDist q T.isTree T.weight)
            (insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0))}) ∧
    absAmenBounded p q n k =
      sSup (insert (absAmenBounded p q n (k - 1)) {r : ℝ | ∃ (T : WeightedRootedTrees k)
        (a : Fin (k + 1) → ℝ), (treeLeaves T.isTree (0 : Fin (k + 1))).ncard ≤ n ∧
          (∀ x ∉ treeLeaves T.isTree 0, a x = 0) ∧
          0 < treeFunctional p (weightedTreeDist q T.isTree T.weight) 0 T.isTree a ∧
          r = ‖deltaSum p (subDist (weightedTreeDist q T.isTree T.weight)
            (insert 0 (treeLeaves T.isTree 0))) ⟨0, Set.mem_insert _ _⟩ (fun u ↦ a u.1)‖ /
              treeFunctional p (weightedTreeDist q T.isTree T.weight) 0 T.isTree a}) := by
  let S_tree : Set ℝ := insert (absAmenBounded p q n (k - 1))
    {r : ℝ | ∃ T : WeightedRootedTrees k,
      (treeLeaves T.isTree (0 : Fin (k + 1))).ncard ≤ n ∧
      r = amenConst p (weightedTreeDist q T.isTree T.weight)
        (insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0))}
  let S_ratio : Set ℝ := insert (absAmenBounded p q n (k - 1))
    {r : ℝ | ∃ (T : WeightedRootedTrees k) (a : Fin (k + 1) → ℝ),
      (treeLeaves T.isTree (0 : Fin (k + 1))).ncard ≤ n ∧
      (∀ x ∉ treeLeaves T.isTree 0, a x = 0) ∧
      0 < treeFunctional p (weightedTreeDist q T.isTree T.weight) 0 T.isTree a ∧
      r = ‖deltaSum p (subDist (weightedTreeDist q T.isTree T.weight)
        (insert 0 (treeLeaves T.isTree 0))) ⟨0, Set.mem_insert _ _⟩ (fun u ↦ a u.1)‖ /
          treeFunctional p (weightedTreeDist q T.isTree T.weight) 0 T.isTree a}
  have _ : Nontrivial (Fin (k + 1)) := ⟨⟨0, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hS_tree_ub : ∀ r ∈ S_tree, r ≤ absAmenBounded p q n k := by
    rintro r (rfl | ⟨T, hTn, rfl⟩)
    · exact absAmenBounded_le_of_le hp0 hpq (Nat.sub_le k 1)
    · exact amenConst_weightedTree_le_absAmenBounded hp0 hpq hq1 T hTn
  have hS_ratio_le_tree : ∀ r ∈ S_ratio, r ≤ sSup S_tree := by
    rintro r (rfl | ⟨T, a, hTn, ha, hTa, rfl⟩)
    · exact le_csSup ⟨absAmenBounded p q n k, hS_tree_ub⟩ (Set.mem_insert _ _)
    · exact (ratio_le_amenConst_of_treeFunctional_pos hp0 hpq hq1 T ha hTa).trans
        (le_csSup ⟨absAmenBounded p q n k, hS_tree_ub⟩ (Set.mem_insert_of_mem _ ⟨T, hTn, rfl⟩))
  have hS_ratio_ub : BddAbove S_ratio :=
    ⟨absAmenBounded p q n k, fun r hr ↦ (hS_ratio_le_tree r hr).trans
      (Real.sSup_le hS_tree_ub (absAmenBounded_nonneg p q n k))⟩
  have hmem_km1 : absAmenBounded p q n (k - 1) ∈ S_ratio := Set.mem_insert _ _
  have h_le_ratio : absAmenBounded p q n k ≤ sSup S_ratio := by
    rw [absAmenBounded_def]
    refine Real.sSup_le ?_
      ((absAmenBounded_nonneg p q n (k - 1)).trans (le_csSup hS_ratio_ub hmem_km1))
    rintro r ⟨M, _, d, N, o, hdq, ho, hNn, hMk, rfl⟩
    by_cases hk_small : Nat.card ↥({o}ᶜ : Set M) ≤ k - 1
    · refine le_trans ?_ (le_csSup hS_ratio_ub hmem_km1)
      rw [absAmenBounded_def]
      exact le_csSup (bddAbove_absAmenBounded hp0 hpq n (k - 1))
        ⟨M, inferInstance, d, N, o, hdq, ho, hNn, hk_small, rfl⟩
    · have hk_eq : Nat.card ↥({o}ᶜ : Set M) = k := by omega
      by_cases hNt : N.Nontrivial
      · have _ : Nontrivial N := Set.nontrivial_coe_sort.mpr hNt
        by_cases hdrop : ∀ z ∈ (Nᶜ : Set M),
            @amenConst p ↥({z}ᶜ : Set M) (subDist d ({z}ᶜ : Set M)) (Subtype.val ⁻¹' N) <
              amenConst p d N
        · obtain ⟨a, T, ha, hao, hTa, _, hamen⟩ := exists_deltaSum_eq_amenConst hp0 hpq hdq ho
          by_cases hleaf : treeLeaves T.2 o = N \ {o}
          · have hle := amenConst_le_treeMetric hp0 hpq hdq ho ha T hTa hamen
            let _ : Fintype M := Fintype.ofFinite M
            have hcardM : Fintype.card M = k + 1 := by
              rw [← Nat.card_eq_fintype_card]
              have h := Set.ncard_add_ncard_compl ({o} : Set M)
              rw [Set.ncard_singleton, ← Nat.card_coe_set_eq, hk_eq] at h; omega
            let f := Fintype.equivFinOfCardEq hcardM
            let e : M ≃ Fin (k + 1) := f.trans (Equiv.swap (f o) 0)
            have heo : e o = 0 := by simp [e]
            have ha_leaf : ∀ x ∉ treeLeaves T.2 o, a x = 0 := fun x hx ↦ by
              rw [hleaf] at hx
              by_cases hxo : x = o <;> [exact hxo ▸ hao; exact ha x fun hxN ↦ hx ⟨hxN, hxo⟩]
            obtain ⟨T', b, hT'_nc, hb_leaf, hfunc, hdelta⟩ :=
              weightedTree_transport hp0 hpq hq1 hdq e heo T a ha_leaf
            have hN_eq : N = insert o (treeLeaves T.2 o) := by
              rw [hleaf, Set.insert_sdiff_singleton, Set.insert_eq_of_mem ho]
            have hN_iso := norm_deltaSum_restrict_eq_of_eq (p := p)
              (d := treeMetric q T.2 d hdq.symm) hN_eq ho (Set.mem_insert _ _) a
            have hT'n : (treeLeaves T'.isTree 0).ncard ≤ n := by
              rw [hT'_nc, hleaf, ← Nat.card_coe_set_eq]; exact hNn
            have hT'f_pos :
                0 < treeFunctional p (weightedTreeDist q T'.isTree T'.weight) 0 T'.isTree b := by
              rw [hfunc, treeFunctional_treeMetric_eq hdq o T a, hTa]; exact zero_lt_one
            refine (hle.1.trans_eq ?_).trans (le_csSup hS_ratio_ub
              (Set.mem_insert_of_mem _ ⟨T', b, hT'n, hb_leaf, hT'f_pos, rfl⟩))
            rw [hN_iso, hdelta, hfunc]
          · obtain ⟨M', N', o', ho', _, hM'_ne, hN'_lt, hA_le⟩ :=
              exists_proper_subspace_amenConst_le_of_treeLeaves_ne (hdq.mono hp0 hpq) ho hdrop ha T
                (by rw [hTa, div_one]; exact hamen) hleaf
            let _ : Finite M' := Set.toFinite M'
            have hN'_card : Nat.card ↥(N' \ {o'}) ≤ n := by
              rw [Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem ho']
              have hN_c : (N \ {o}).ncard ≤ n := by rwa [← Nat.card_coe_set_eq]
              rw [Set.ncard_sdiff_singleton_of_mem ho] at hN_c; omega
            refine le_trans (hA_le.trans ?_) (le_csSup hS_ratio_ub hmem_km1)
            rw [absAmenBounded_def]
            exact le_csSup (bddAbove_absAmenBounded hp0 hpq n (k - 1))
              ⟨↥M', inferInstance, subDist d M', N', o', hdq.restrict M', ho',
                hN'_card, natCard_compl_lt_of_ne_univ hM'_ne hk_eq, rfl⟩
        · push Not at hdrop; obtain ⟨z, hz, hle_z⟩ := hdrop
          have hzo : z ≠ o := fun h ↦ hz (h ▸ ho)
          let Mz : Set M := ({z}ᶜ : Set M); let Nz : Set Mz := Subtype.val ⁻¹' N
          let oz : Mz := ⟨o, hzo.symm⟩; let _ : Finite Mz := Set.toFinite Mz
          have hNz_c : Nat.card ↥(Nz \ {oz}) ≤ n := by
            rw [natCard_sdiff_preimage Mz N hzo.symm]
            have hinter : N ∩ Mz = N := Set.inter_eq_left.mpr fun x hx hxz ↦ hz (hxz ▸ hx)
            simpa only [hinter] using hNn
          refine le_trans (hle_z.trans ?_) (le_csSup hS_ratio_ub hmem_km1)
          rw [absAmenBounded_def]
          exact le_csSup (bddAbove_absAmenBounded hp0 hpq n (k - 1))
            ⟨↥Mz, inferInstance, subDist d Mz, Nz, oz, hdq.restrict Mz, ho, hNz_c,
              natCard_compl_lt_of_ne_univ (oK := oz)
                (fun h ↦ (Set.eq_univ_iff_forall.mp h z) rfl) hk_eq, rfl⟩
      · rw [Set.not_nontrivial_iff] at hNt
        have hN_nc : N.ncard ≤ 1 :=
          (Set.ncard_le_one (Set.toFinite N)).mpr fun x hx y hy ↦ (hNt hx ho).trans (hNt hy ho).symm
        have h1 : amenConst p d N ≤ 1 := amenConst_le_of_isPAmenableWith
          (isPAmenableWith_of_ncard_le_two (hdq.mono hp0 hpq) (Set.toFinite N) (by omega))
        exact (h1.trans (one_le_absAmenBounded hp0 hpq hq1 hn1 (by omega : 1 ≤ k - 1))).trans
          (le_csSup hS_ratio_ub hmem_km1)
  have hS_ratio_le : sSup S_ratio ≤ sSup S_tree :=
    Real.sSup_le hS_ratio_le_tree ((absAmenBounded_nonneg p q n (k - 1)).trans
      (le_csSup ⟨absAmenBounded p q n k, hS_tree_ub⟩ (Set.mem_insert _ _)))
  have hS_tree_le : sSup S_tree ≤ absAmenBounded p q n k :=
    Real.sSup_le hS_tree_ub (absAmenBounded_nonneg p q n k)
  exact ⟨le_antisymm (h_le_ratio.trans hS_ratio_le) hS_tree_le,
    le_antisymm h_le_ratio (hS_ratio_le.trans hS_tree_le)⟩

/-- Characterization of `absAmenBounded p q n k` via weighted rooted trees in `TT(k)` with at
most `n` leaves (`thm:reductionExamples`). -/
theorem absAmenBounded_eq_sup_weightedTrees {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {n k : ℕ} (hn2 : 2 ≤ n) (hnk : n < k) :
    absAmenBounded p q n k =
      sSup (insert (absAmenBounded p q n (k - 1)) {r : ℝ | ∃ T : WeightedRootedTrees k,
        (treeLeaves T.isTree (0 : Fin (k + 1))).ncard ≤ n ∧
          r = amenConst p (weightedTreeDist q T.isTree T.weight)
            (insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0))}) :=
  (absAmenBounded_eq_sup_weightedTrees_aux hp0 hpq hq1 (by omega) (by omega)).1

/-- Ratio supremum characterization of `absAmenBounded p q n k` over `TT(k)`
(`thm:reductionExamples`). -/
theorem absAmenBounded_eq_sup_weightedTrees_ratio {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    (hq1 : q ≤ 1) {n k : ℕ} (hn2 : 2 ≤ n) (hnk : n < k) :
    absAmenBounded p q n k =
      sSup (insert (absAmenBounded p q n (k - 1)) {r : ℝ | ∃ (T : WeightedRootedTrees k)
        (a : Fin (k + 1) → ℝ), (treeLeaves T.isTree (0 : Fin (k + 1))).ncard ≤ n ∧
          (∀ x ∉ treeLeaves T.isTree 0, a x = 0) ∧
          0 < treeFunctional p (weightedTreeDist q T.isTree T.weight) 0 T.isTree a ∧
          r = ‖deltaSum p (subDist (weightedTreeDist q T.isTree T.weight)
            (insert 0 (treeLeaves T.isTree 0))) ⟨0, Set.mem_insert _ _⟩ (fun u ↦ a u.1)‖ /
              treeFunctional p (weightedTreeDist q T.isTree T.weight) 0 T.isTree a}) :=
  (absAmenBounded_eq_sup_weightedTrees_aux hp0 hpq hq1 (by omega) (by omega)).2

/-- Characterization of `absAmen p q n` via weighted trees `TT(k)` (`2 ≤ k ≤ 2n - 1`) with at
most `n` leaves (`thm:reductionExamples`). -/
theorem absAmen_eq_sup_weightedTrees_le {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (hn2 : 2 ≤ n) :
    absAmen p q n =
      sSup {r : ℝ | ∃ k : ℕ, 2 ≤ k ∧ k ≤ 2 * n - 1 ∧ ∃ T : WeightedRootedTrees k,
        (treeLeaves T.isTree (0 : Fin (k + 1))).ncard ≤ n ∧
          r = amenConst p (weightedTreeDist q T.isTree T.weight)
            (insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0))} := by
  let S : Set ℝ := {r : ℝ | ∃ k : ℕ, 2 ≤ k ∧ k ≤ 2 * n - 1 ∧ ∃ T : WeightedRootedTrees k,
    (treeLeaves T.isTree (0 : Fin (k + 1))).ncard ≤ n ∧
      r = amenConst p (weightedTreeDist q T.isTree T.weight)
        (insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0))}
  have hS_ub : ∀ r ∈ S, r ≤ absAmen p q n := by
    rintro r ⟨k, _, hk_ub, T, hTn, rfl⟩
    exact ((amenConst_weightedTree_le_absAmenBounded hp0 hpq hq1 T hTn).trans
      (absAmenBounded_le_of_le hp0 hpq hk_ub)).trans_eq
        (absAmen_eq_absAmenBounded_two_mul_sub_one hp0 hpq hq1 hn2).symm
  have hS_nn : 0 ≤ sSup S :=
    Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ amenConst_nonneg _ _ _
  have h_le : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * n - 1 → absAmenBounded p q n k ≤ sSup S := by
    intro k; induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _ hk_ub
      rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | _
      · subst h0; rw [absAmenBounded_def]; refine Real.sSup_le ?_ hS_nn
        rintro r ⟨M, _, d, N, o, hdq, ho, _, hMk, rfl⟩
        have hN2 : N.ncard ≤ 2 := by
          have h1 := Set.ncard_sdiff_singleton_add_one ho (Set.toFinite N)
          have h2 : (N \ {o}).ncard ≤ 0 + 1 := by
            calc (N \ {o}).ncard ≤ ({o}ᶜ : Set M).ncard :=
                  Set.ncard_le_ncard (fun _ hx ↦ hx.2) (Set.toFinite _)
              _ = Nat.card ↥({o}ᶜ : Set M) := (Nat.card_coe_set_eq _).symm
              _ ≤ 0 + 1 := hMk
          omega
        exact (amenConst_le_of_isPAmenableWith
          (isPAmenableWith_of_ncard_le_two (hdq.mono hp0 hpq) (Set.toFinite N) hN2)).trans
          ((one_le_amenConst_weightedTree hp0 hpq hq1 (by omega) (starWeightedTree 2)).trans
            (le_csSup ⟨absAmen p q n, hS_ub⟩ ⟨2, le_rfl, by omega, starWeightedTree 2,
              by rw [treeLeaves_starWeightedTree (by omega), fin_compl_zero_ncard]; exact hn2,
              rfl⟩))
      · rw [(absAmenBounded_eq_sup_weightedTrees_aux hp0 hpq hq1 (by omega) (by omega)).1]
        refine Real.sSup_le ?_ hS_nn
        rintro r (rfl | ⟨T, hTn, rfl⟩)
        · exact ih (by omega) (by omega)
        · exact le_csSup ⟨absAmen p q n, hS_ub⟩ ⟨k + 1, by omega, hk_ub, T, hTn, rfl⟩
  exact le_antisymm ((absAmen_eq_absAmenBounded_two_mul_sub_one hp0 hpq hq1 hn2).symm ▸
    h_le (2 * n - 1) (by omega) le_rfl) (Real.sSup_le hS_ub (absAmen_nonneg p q n))

end WeightedTreeReduction

end Papers.arxiv_2311_02920
