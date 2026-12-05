module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charilaos Efthymiou, Kostas Zampetakis,
   "Broadcasting with Random Matrices", arXiv:2302.11657 (v1), https://arxiv.org/abs/2302.11657v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.DilutedSpinGlass.Defs

/-!
# Broadcasting with Random Matrices: Tree Gibbs Measures and Cut Factorizations

Formalization of finite-tree path and lowest-common-ancestor combinatorics, exact tree Gibbs
partition functions, single-edge Markov conditional marginals, and general edge-cut weight
factorizations used throughout Efthymiou and Zampetakis,
*"Broadcasting with Random Matrices"* (`arXiv:2302.11657v1`).

## Main declarations

- `Papers.arxiv_2302_11657.treePathEdges`,
  `Papers.arxiv_2302_11657.treeLowestCommonAncestor`: unique path edge sets and lowest common
  ancestors in finite trees, together with LCA union, disjointness, and path-product identities.
- `Papers.arxiv_2302_11657.spinGlassIndWeight_deleteEdges_decomp`: edge-cut factorization of
  tree Boltzmann weights across any tree edge.
- `Papers.arxiv_2302_11657.sum_spinGlassIndWeight_root`,
  `Papers.arxiv_2302_11657.spinGlassIndPartition_tree`: closed-form tree partition function
  $Z_T(J, \beta) = 2 \prod_{e \in E(T)} (e^{\beta J_e} + 1)$.
- `Papers.arxiv_2302_11657.spinGlassGibbsMeasure_real_cond_adj`: exact single-edge conditional
  Gibbs marginal $\mu(\sigma_v = \xi \mid \sigma_u = s) = P_{u,v}(s, \xi)$.
- `Papers.arxiv_2302_11657.sum_spinGlassIndWeight_edgeCut`: general edge-cut factorization of
  pinned/restricted Boltzmann sums across any tree edge.

## Source correspondence

In Efthymiou & Zampetakis (`arXiv:2302.11657v1`):
- Section 2 (`\eqref{def:SpinGlass}`) and Section 3 (`sec:TreeRecurInf`): tree Gibbs
  factorization, partition function, single-edge transition kernels, and LCA path identities.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_11657

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal

/-! ### 1. Finite tree paths, lowest common ancestors, and cut factorizations -/

section TreeAPI

private noncomputable def treeWalk {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (u v : V) :
    T.Walk u v :=
  Classical.choose (hT.existsUnique_path u v)

private lemma treeWalk_isPath {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (u v : V) :
    (treeWalk T hT u v).IsPath :=
  (Classical.choose_spec (hT.existsUnique_path u v)).1

private lemma treeWalk_eq_of_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    {p : T.Walk u v} (hp : p.IsPath) : treeWalk T hT u v = p :=
  ((Classical.choose_spec (hT.existsUnique_path u v)).2 p hp).symm

/-- Edge finset of the unique path between `u` and `w` in `T` (or `∅` if disconnected). -/
noncomputable def treePathEdges {V : Type*} (T : SimpleGraph V) (u w : V) :
    Finset (Sym2 V) :=
  let _ := Classical.decEq V
  @dite (Finset (Sym2 V)) (∃ p : T.Walk u w, p.IsPath) (Classical.propDecidable _)
    (fun h ↦ h.choose.edges.toFinset) (fun _ ↦ ∅)

/-- Definitional unfolding of `treePathEdges`. -/
theorem treePathEdges_def {V : Type*} (T : SimpleGraph V) (u w : V) :
    treePathEdges T u w =
      let _ := Classical.decEq V
      @dite (Finset (Sym2 V)) (∃ p : T.Walk u w, p.IsPath) (Classical.propDecidable _)
        (fun h ↦ h.choose.edges.toFinset) (fun _ ↦ ∅) := rfl

private lemma mem_treePathEdges_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u w : V} {e : Sym2 V} : e ∈ treePathEdges T u w ↔ e ∈ (treeWalk T hT u w).edges := by
  let _ := Classical.decEq V
  have hex : ∃ p : T.Walk u w, p.IsPath := ⟨treeWalk T hT u w, treeWalk_isPath T hT u w⟩
  rw [treePathEdges_def, dite_eq_left hex, List.mem_toFinset,
    treeWalk_eq_of_isPath hT hex.choose_spec]

/-- Characterization of `treePathEdges` via any simple path `p` from `u` to `w`. -/
theorem treePathEdges_eq_edges_toFinset {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) {u w : V} {p : T.Walk u w} (hp : p.IsPath) :
    treePathEdges T u w = p.edges.toFinset := by
  ext e
  simp only [mem_treePathEdges_iff hT, List.mem_toFinset, treeWalk_eq_of_isPath hT hp]

/-- The path edge finset from a vertex to itself is empty. -/
@[simp, grind =]
theorem treePathEdges_self {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (u : V) :
    treePathEdges T u u = ∅ := by
  ext e
  rw [mem_treePathEdges_iff hT, treeWalk_eq_of_isPath hT SimpleGraph.Walk.IsPath.nil]
  simp

/-- Symmetry of `treePathEdges` on a tree. -/
theorem treePathEdges_symm {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (u w : V) : treePathEdges T u w = treePathEdges T w u := by
  ext e
  rw [mem_treePathEdges_iff hT, mem_treePathEdges_iff hT,
    treeWalk_eq_of_isPath hT (treeWalk_isPath T hT u w).reverse,
    SimpleGraph.Walk.edges_reverse, List.mem_reverse]

/-- On an adjacent pair `T.Adj u w` in a tree, `treePathEdges T u w = {s(u, w)}`. -/
@[simp, grind =]
theorem treePathEdges_adj {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    {u w : V} (hadj : T.Adj u w) : treePathEdges T u w = {s(u, w)} := by
  ext e
  rw [mem_treePathEdges_iff hT, treeWalk_eq_of_isPath hT (SimpleGraph.Path.singleton hadj).2]
  simp

/-- Every edge in `treePathEdges T u w` belongs to `T.edgeFinset`. -/
theorem treePathEdges_subset_edgeFinset {V : Type*} (T : SimpleGraph V)
    [Fintype T.edgeSet] (u w : V) : treePathEdges T u w ⊆ T.edgeFinset := by
  let _ := Classical.decEq V
  intro e he
  rw [treePathEdges_def] at he
  split_ifs at he with h
  · rw [List.mem_toFinset] at he
    exact T.mem_edgeFinset.mpr (h.choose.edges_subset_edgeSet he)
  · simp at he

/-- Lowest common ancestor of `u` and `v` in `T` rooted at `r` (the vertex on both paths from `r`
to `u` and from `r` to `v` farthest from `r`, defaulting to `r` if disconnected). -/
noncomputable def treeLowestCommonAncestor {V : Type*} (T : SimpleGraph V)
    (r u v : V) : V :=
  let _ := Classical.decEq V
  @dite V ((∃ p : T.Walk r u, p.IsPath) ∧ (∃ q : T.Walk r v, q.IsPath))
    (Classical.propDecidable _)
    (fun h ↦
      let common := h.1.choose.support.filter (fun x ↦ decide (x ∈ h.2.choose.support))
      common.getLast (List.ne_nil_of_mem (List.mem_filter.mpr
        ⟨h.1.choose.start_mem_support, decide_eq_true h.2.choose.start_mem_support⟩)))
    (fun _ ↦ r)

/-- Definitional unfolding of `treeLowestCommonAncestor`. -/
theorem treeLowestCommonAncestor_def {V : Type*} (T : SimpleGraph V) (r u v : V) :
    treeLowestCommonAncestor T r u v =
      let _ := Classical.decEq V
      @dite V ((∃ p : T.Walk r u, p.IsPath) ∧ (∃ q : T.Walk r v, q.IsPath))
        (Classical.propDecidable _)
        (fun h ↦
          let common := h.1.choose.support.filter (fun x ↦ decide (x ∈ h.2.choose.support))
          common.getLast (List.ne_nil_of_mem (List.mem_filter.mpr
            ⟨h.1.choose.start_mem_support, decide_eq_true h.2.choose.start_mem_support⟩)))
        (fun _ ↦ r) := rfl

private lemma treeLowestCommonAncestor_eq_getLast {V : Type*} (T : SimpleGraph V)
    (hT : T.IsTree) (r u v : V) :
    let _ := Classical.decEq V
    let pu := treeWalk T hT r u
    let pv := treeWalk T hT r v
    let common := pu.support.filter (fun x ↦ decide (x ∈ pv.support))
    treeLowestCommonAncestor T r u v = common.getLast (List.ne_nil_of_mem (List.mem_filter.mpr
      ⟨pu.start_mem_support, decide_eq_true pv.start_mem_support⟩)) := by
  let _ := Classical.decEq V
  have hu : ∃ p : T.Walk r u, p.IsPath := ⟨treeWalk T hT r u, treeWalk_isPath T hT r u⟩
  have hv : ∃ q : T.Walk r v, q.IsPath := ⟨treeWalk T hT r v, treeWalk_isPath T hT r v⟩
  rw [treeLowestCommonAncestor_def, dite_eq_left ⟨hu, hv⟩]
  simp_rw [treeWalk_eq_of_isPath hT hu.choose_spec, treeWalk_eq_of_isPath hT hv.choose_spec]

private lemma list_filter_getLast_eq {α : Type*} {l₁ t : List α} {P : α → Bool} (hl₁ : l₁ ≠ [])
    (h1 : ∀ x ∈ l₁, P x = true) (h2 : ∀ x ∈ t, P x = false)
    (hne : (l₁ ++ t).filter P ≠ []) :
    ((l₁ ++ t).filter P).getLast hne = l₁.getLast hl₁ := by
  have hfilt : (l₁ ++ t).filter P = l₁ := by
    rw [List.filter_append, List.filter_eq_self.mpr h1,
      List.filter_eq_nil_iff.mpr (fun x hx ↦ by simp [h2 x hx]), List.append_nil]
  simp_rw [hfilt]

private lemma walk_support_tail_of_ne_start {V : Type*} {G : SimpleGraph V} {a b x : V}
    (p : G.Walk a b) (hx : x ∈ p.support) (hxa : x ≠ a) : x ∈ p.support.tail := by
  cases p with
  | nil =>
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact (hxa hx).elim
  | cons _ q =>
    simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_cons] at hx ⊢
    exact hx.resolve_left hxa

private lemma walk_support_eq_cons {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    p.support = a :: p.support.tail := by
  cases p <;> simp

private lemma list_getLast_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (heq : l₁ = l₂) : l₁.getLast h₁ = l₂.getLast h₂ := by
  subst heq; rfl

private lemma lca_decomposition {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (r u v : V) :
    let z := treeLowestCommonAncestor T r u v
    ∃ (p₁ : T.Walk r z) (p₂ : T.Walk z u) (p₃ : T.Walk z v),
      p₁.IsPath ∧ p₂.IsPath ∧ p₃.IsPath ∧
      p₁.append p₂ = treeWalk T hT r u ∧
      p₁.append p₃ = treeWalk T hT r v ∧
      (p₂.reverse.append p₃).IsPath ∧
      List.Disjoint p₁.edges p₂.edges ∧
      List.Disjoint p₁.edges p₃.edges ∧
      List.Disjoint p₂.edges p₃.edges := by
  let _ := Classical.decEq V
  set pu := treeWalk T hT r u
  set pv := treeWalk T hT r v
  have hpu : pu.IsPath := treeWalk_isPath T hT r u
  have hpv : pv.IsPath := treeWalk_isPath T hT r v
  let common := pu.support.filter (fun x ↦ decide (x ∈ pv.support))
  have hne : common ≠ [] := List.ne_nil_of_mem (List.mem_filter.mpr
    ⟨pu.start_mem_support, decide_eq_true pv.start_mem_support⟩)
  have hz_eq : treeLowestCommonAncestor T r u v = common.getLast hne :=
    treeLowestCommonAncestor_eq_getLast T hT r u v
  set z := treeLowestCommonAncestor T r u v
  have hz_mem : z ∈ common := hz_eq ▸ List.getLast_mem hne
  have hzu : z ∈ pu.support := (List.mem_filter.mp hz_mem).1
  have hzv : z ∈ pv.support := of_decide_eq_true (List.mem_filter.mp hz_mem).2
  let p₁ := pu.takeUntil z hzu
  let p₂ := pu.dropUntil z hzu
  let q₁ := pv.takeUntil z hzv
  let p₃ := pv.dropUntil z hzv
  have hp₁ : p₁.IsPath := hpu.takeUntil hzu
  have hp₂ : p₂.IsPath := hpu.dropUntil hzu
  have hq₁ : q₁.IsPath := hpv.takeUntil hzv
  have hp₃ : p₃.IsPath := hpv.dropUntil hzv
  have hspec_u : p₁.append p₂ = pu := pu.take_spec hzu
  have hspec_v : q₁.append p₃ = pv := pv.take_spec hzv
  have hpq : q₁ = p₁ := (treeWalk_eq_of_isPath hT hq₁).symm.trans (treeWalk_eq_of_isPath hT hp₁)
  have hspec_v' : p₁.append p₃ = pv := hpq ▸ hspec_v
  have hdisj_supp : ∀ w, w ∈ p₂.support → w ∈ p₃.support → w = z := by
    intro w hwu hwv
    by_contra hwz
    have hpu_supp : pu.support = p₁.support ++ p₂.support.tail := by
      rw [← hspec_u, SimpleGraph.Walk.support_append]
    have hwu_tail : w ∈ p₂.support.tail := walk_support_tail_of_ne_start p₂ hwu hwz
    have hw_pv : w ∈ pv.support := by
      rw [← hspec_v']; exact SimpleGraph.Walk.support_subset_support_append_right _ _ hwv
    let c₁ := p₁.support.filter (fun x ↦ decide (x ∈ pv.support))
    let c₂ := p₂.support.tail.filter (fun x ↦ decide (x ∈ pv.support))
    have hc_eq : common = c₁ ++ c₂ := by
      dsimp only [common, c₁, c₂]; rw [hpu_supp, List.filter_append]
    have hc₂_ne : c₂ ≠ [] :=
      List.ne_nil_of_mem (List.mem_filter.mpr ⟨hwu_tail, decide_eq_true hw_pv⟩)
    have hc_ne : c₁ ++ c₂ ≠ [] := hc_eq ▸ hne
    have hz_c₂ : z ∈ c₂ := by
      have hgl : common.getLast hne = c₂.getLast hc₂_ne := by
        simp_rw [hc_eq]; exact List.getLast_append_of_ne_nil hc_ne hc₂_ne
      rw [hz_eq, hgl]; exact List.getLast_mem hc₂_ne
    have hz_tail : z ∈ p₂.support.tail := (List.mem_filter.mp hz_c₂).1
    have hnd : (p₁.support ++ p₂.support.tail).Nodup := hpu_supp ▸ hpu.support_nodup
    exact (List.nodup_append.mp hnd).2.2 z p₁.end_mem_support z hz_tail rfl
  have hp₂₃ : (p₂.reverse.append p₃).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_reverse]
    refine List.nodup_append.mpr ⟨by simpa using hp₂.reverse.support_nodup, ?_, ?_⟩
    · exact hp₃.support_nodup.sublist (List.tail_sublist _)
    · intro a ha b hb hab
      subst hab
      have ha₂ : a ∈ p₂.support := List.mem_reverse.mp ha
      have ha₃ : a ∈ p₃.support := List.mem_of_mem_tail hb
      have haz : a = z := hdisj_supp a ha₂ ha₃
      subst haz
      have hp₃_nd : (z :: p₃.support.tail).Nodup :=
        walk_support_eq_cons p₃ ▸ hp₃.support_nodup
      exact (List.nodup_cons.mp hp₃_nd).1 hb
  have hdisj12 : List.Disjoint p₁.edges p₂.edges := by
    have he_pu : (p₁.append p₂).edges = p₁.edges ++ p₂.edges := SimpleGraph.Walk.edges_append _ _
    have hnd : (p₁.edges ++ p₂.edges).Nodup := he_pu ▸ (hspec_u ▸ hpu.edges_nodup)
    exact fun _ ha hb ↦ (List.nodup_append.mp hnd).2.2 _ ha _ hb rfl
  have hdisj13 : List.Disjoint p₁.edges p₃.edges := by
    have he_pv : (p₁.append p₃).edges = p₁.edges ++ p₃.edges := SimpleGraph.Walk.edges_append _ _
    have hnd : (p₁.edges ++ p₃.edges).Nodup := he_pv ▸ (hspec_v' ▸ hpv.edges_nodup)
    exact fun _ ha hb ↦ (List.nodup_append.mp hnd).2.2 _ ha _ hb rfl
  have hdisj23 : List.Disjoint p₂.edges p₃.edges := by
    have he_p : (p₂.reverse.append p₃).edges = p₂.edges.reverse ++ p₃.edges := by
      rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse]
    have hnd : (p₂.edges.reverse ++ p₃.edges).Nodup := he_p ▸ hp₂₃.edges_nodup
    exact fun e he₂ he₃ ↦ (List.nodup_append.mp hnd).2.2 e (List.mem_reverse.mpr he₂) e he₃ rfl
  exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hspec_u, hspec_v', hp₂₃, hdisj12, hdisj13, hdisj23⟩

/-- The lowest common ancestor of `u` with itself is `u`. -/
@[simp, grind =]
theorem treeLowestCommonAncestor_self {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (r u : V) : treeLowestCommonAncestor T r u u = u := by
  let _ := Classical.decEq V
  set pu := treeWalk T hT r u
  rw [treeLowestCommonAncestor_eq_getLast T hT r u u]
  have hfilt : pu.support.filter (fun x ↦ decide (x ∈ pu.support)) = pu.support :=
    List.filter_eq_self.mpr fun x hx ↦ decide_eq_true hx
  exact (list_getLast_eq_of_eq _ (SimpleGraph.Walk.support_ne_nil pu) hfilt).trans
    (SimpleGraph.Walk.getLast_support pu)

/-- The lowest common ancestor of `r` and `u` rooted at `r` is `r`. -/
@[simp, grind =]
theorem treeLowestCommonAncestor_root_left {V : Type*} (T : SimpleGraph V)
    (hT : T.IsTree) (r u : V) : treeLowestCommonAncestor T r r u = r := by
  let _ := Classical.decEq V
  rw [treeLowestCommonAncestor_eq_getLast T hT r r u,
    treeWalk_eq_of_isPath hT SimpleGraph.Walk.IsPath.nil]
  simp

/-- Symmetry of `treeLowestCommonAncestor` on a tree. -/
theorem treeLowestCommonAncestor_comm {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (r u v : V) : treeLowestCommonAncestor T r u v = treeLowestCommonAncestor T r v u := by
  let _ := Classical.decEq V
  obtain ⟨p₁, p₂, p₃, _, _, _, hsu, hsv, _, _, _, _⟩ := lca_decomposition T hT r u v
  set pu := treeWalk T hT r u
  set pv := treeWalk T hT r v
  have hpu_supp : pu.support = p₁.support ++ p₂.support.tail := by
    rw [← hsu, SimpleGraph.Walk.support_append]
  have hpv_supp : pv.support = p₁.support ++ p₃.support.tail := by
    rw [← hsv, SimpleGraph.Walk.support_append]
  have hdisj_supp : ∀ w, w ∈ p₃.support → w ∈ p₂.support →
      w = treeLowestCommonAncestor T r u v := by
    intro w hw₃ hw₂
    by_contra hwz
    have hwu_tail : w ∈ p₂.support.tail := walk_support_tail_of_ne_start p₂ hw₂ hwz
    have hw_pv : w ∈ pv.support := by
      rw [← hsv]; exact SimpleGraph.Walk.support_subset_support_append_right _ _ hw₃
    let common := pu.support.filter (fun x ↦ decide (x ∈ pv.support))
    have hne : common ≠ [] := List.ne_nil_of_mem (List.mem_filter.mpr
      ⟨pu.start_mem_support, decide_eq_true pv.start_mem_support⟩)
    have hz_eq : treeLowestCommonAncestor T r u v = common.getLast hne :=
      treeLowestCommonAncestor_eq_getLast T hT r u v
    let c₁ := p₁.support.filter (fun x ↦ decide (x ∈ pv.support))
    let c₂ := p₂.support.tail.filter (fun x ↦ decide (x ∈ pv.support))
    have hc_eq : common = c₁ ++ c₂ := by
      dsimp only [common, c₁, c₂]; rw [hpu_supp, List.filter_append]
    have hc₂_ne : c₂ ≠ [] :=
      List.ne_nil_of_mem (List.mem_filter.mpr ⟨hwu_tail, decide_eq_true hw_pv⟩)
    have hc_ne : c₁ ++ c₂ ≠ [] := hc_eq ▸ hne
    have hz_c₂ : treeLowestCommonAncestor T r u v ∈ c₂ := by
      have hgl : common.getLast hne = c₂.getLast hc₂_ne := by
        simp_rw [hc_eq]; exact List.getLast_append_of_ne_nil hc_ne hc₂_ne
      rw [hz_eq, hgl]; exact List.getLast_mem hc₂_ne
    have hz_tail : treeLowestCommonAncestor T r u v ∈ p₂.support.tail :=
      (List.mem_filter.mp hz_c₂).1
    have hnd : (p₁.support ++ p₂.support.tail).Nodup :=
      hpu_supp ▸ (treeWalk_isPath T hT r u).support_nodup
    exact (List.nodup_append.mp hnd).2.2 _ p₁.end_mem_support _ hz_tail rfl
  have hp₁_ne : p₁.support ≠ [] := SimpleGraph.Walk.support_ne_nil p₁
  have hp₁_sub : ∀ x ∈ p₁.support, decide (x ∈ pu.support) = true := fun x hx ↦
    decide_eq_true (hpu_supp ▸ List.mem_append_left _ hx)
  have hp₃_disj : ∀ x ∈ p₃.support.tail, decide (x ∈ pu.support) = false := by
    intro x hx
    rw [decide_eq_false_iff_not, hpu_supp, List.mem_append]
    rintro (hx₁ | hx₂)
    · have hnd : (p₁.support ++ p₃.support.tail).Nodup :=
        hpv_supp ▸ (treeWalk_isPath T hT r v).support_nodup
      exact (List.nodup_append.mp hnd).2.2 x hx₁ x hx rfl
    · have hxz : x = treeLowestCommonAncestor T r u v :=
        hdisj_supp x (List.mem_of_mem_tail hx) (List.mem_of_mem_tail hx₂)
      subst hxz
      have hnd : (p₁.support ++ p₃.support.tail).Nodup :=
        hpv_supp ▸ (treeWalk_isPath T hT r v).support_nodup
      exact (List.nodup_append.mp hnd).2.2 _ p₁.end_mem_support _ hx rfl
  rw [treeLowestCommonAncestor_eq_getLast T hT r v u]
  have hfilt_eq :
      (treeWalk T hT r v).support.filter (fun x ↦ decide (x ∈ (treeWalk T hT r u).support)) =
        (p₁.support ++ p₃.support.tail).filter (fun x ↦ decide (x ∈ pu.support)) := by
    rw [hpv_supp]
  have hne₂ : (p₁.support ++ p₃.support.tail).filter (fun x ↦ decide (x ∈ pu.support)) ≠ [] :=
    List.ne_nil_of_mem (List.mem_filter.mpr
      ⟨List.mem_append_left _ p₁.start_mem_support, hp₁_sub _ p₁.start_mem_support⟩)
  exact ((list_getLast_eq_of_eq _ hne₂ hfilt_eq).trans
    ((list_filter_getLast_eq hp₁_ne hp₁_sub hp₃_disj hne₂).trans
      (SimpleGraph.Walk.getLast_support p₁))).symm

/-- The lowest common ancestor of `u` and `r` rooted at `r` is `r`. -/
@[simp, grind =]
theorem treeLowestCommonAncestor_root_right {V : Type*} (T : SimpleGraph V)
    (hT : T.IsTree) (r u : V) : treeLowestCommonAncestor T r u r = r := by
  rw [treeLowestCommonAncestor_comm T hT r u r, treeLowestCommonAncestor_root_left T hT r u]

/-- Path-edge decomposition between `u` and `v` through their lowest common ancestor `u ∧_r v`. -/
theorem treePathEdges_eq_union_lca {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    (hT : T.IsTree) (r u v : V) :
    treePathEdges T u v =
      treePathEdges T (treeLowestCommonAncestor T r u v) u ∪
        treePathEdges T (treeLowestCommonAncestor T r u v) v := by
  obtain ⟨_, p₂, p₃, _, hp₂, hp₃, _, _, hp₂₃, _, _, _⟩ := lca_decomposition T hT r u v
  rw [treePathEdges_eq_edges_toFinset T hT hp₂₃, treePathEdges_eq_edges_toFinset T hT hp₂,
    treePathEdges_eq_edges_toFinset T hT hp₃, SimpleGraph.Walk.edges_append,
    SimpleGraph.Walk.edges_reverse, List.toFinset_append, List.toFinset_reverse]

/-- Disjointness of the two LCA path branches `path(u ∧_r v, u)` and `path(u ∧_r v, v)`. -/
theorem disjoint_treePathEdges_lca {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (r u v : V) :
    Disjoint (treePathEdges T (treeLowestCommonAncestor T r u v) u)
      (treePathEdges T (treeLowestCommonAncestor T r u v) v) := by
  let _ := Classical.decEq V
  obtain ⟨_, p₂, p₃, _, hp₂, hp₃, _, _, _, _, _, hdisj23⟩ := lca_decomposition T hT r u v
  rw [treePathEdges_eq_edges_toFinset T hT hp₂, treePathEdges_eq_edges_toFinset T hT hp₃]
  exact List.disjoint_toFinset_iff_disjoint.mpr hdisj23

/-- Root-to-vertex path edge decomposition through `u ∧_r v`. -/
theorem treePathEdges_root_eq_union_lca {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (r u v : V) :
    treePathEdges T r u =
      treePathEdges T r (treeLowestCommonAncestor T r u v) ∪
        treePathEdges T (treeLowestCommonAncestor T r u v) u := by
  obtain ⟨p₁, p₂, _, hp₁, hp₂, _, hsu, _, _, _, _, _⟩ := lca_decomposition T hT r u v
  rw [treePathEdges_eq_edges_toFinset T hT (hsu ▸ treeWalk_isPath T hT r u),
    treePathEdges_eq_edges_toFinset T hT hp₁, treePathEdges_eq_edges_toFinset T hT hp₂,
    SimpleGraph.Walk.edges_append, List.toFinset_append]

/-- Disjointness of `path(r, u ∧_r v)` and `path(u ∧_r v, u)`. -/
theorem disjoint_treePathEdges_root_lca {V : Type*} (T : SimpleGraph V)
    (hT : T.IsTree) (r u v : V) :
    Disjoint (treePathEdges T r (treeLowestCommonAncestor T r u v))
      (treePathEdges T (treeLowestCommonAncestor T r u v) u) := by
  let _ := Classical.decEq V
  obtain ⟨p₁, p₂, _, hp₁, hp₂, _, _, _, _, hdisj12, _, _⟩ := lca_decomposition T hT r u v
  rw [treePathEdges_eq_edges_toFinset T hT hp₁, treePathEdges_eq_edges_toFinset T hT hp₂]
  exact List.disjoint_toFinset_iff_disjoint.mpr hdisj12

/-- Product identity collapsing `path(u, v) · path(r, u) · path(r, v)` via the LCA `u ∧_r v`. -/
theorem prod_treePathEdges_mul_root_mul_root {V : Type*} (T : SimpleGraph V)
    (hT : T.IsTree) (r u v : V) (f : Sym2 V → ℝ) :
    (∏ e ∈ treePathEdges T u v, f e) *
        ((∏ e ∈ treePathEdges T r u, f e) * (∏ e ∈ treePathEdges T r v, f e)) =
      (∏ e ∈ treePathEdges T u v, f e ^ 2) *
        (∏ e ∈ treePathEdges T r (treeLowestCommonAncestor T r u v), f e ^ 2) := by
  classical
  let z := treeLowestCommonAncestor T r u v
  have hru : treePathEdges T r u = treePathEdges T r z ∪ treePathEdges T z u :=
    treePathEdges_root_eq_union_lca T hT r u v
  have hrv : treePathEdges T r v = treePathEdges T r z ∪ treePathEdges T z v := by
    dsimp only [z]
    rw [treeLowestCommonAncestor_comm T hT r u v]
    exact treePathEdges_root_eq_union_lca T hT r v u
  have huv : treePathEdges T u v = treePathEdges T z u ∪ treePathEdges T z v :=
    treePathEdges_eq_union_lca T hT r u v
  have d_r_u : Disjoint (treePathEdges T r z) (treePathEdges T z u) :=
    disjoint_treePathEdges_root_lca T hT r u v
  have d_r_v : Disjoint (treePathEdges T r z) (treePathEdges T z v) := by
    dsimp only [z]
    rw [treeLowestCommonAncestor_comm T hT r u v]
    exact disjoint_treePathEdges_root_lca T hT r v u
  have d_u_v : Disjoint (treePathEdges T z u) (treePathEdges T z v) :=
    disjoint_treePathEdges_lca T hT r u v
  rw [huv, hru, hrv, Finset.prod_union d_u_v, Finset.prod_union d_r_u, Finset.prod_union d_r_v,
    Finset.prod_union d_u_v]
  simp_rw [Finset.prod_pow]
  ring

private lemma walk_reachable_deleteEdges {V : Type*} (T : SimpleGraph V) {u v : V}
    {y x : V} (p : T.Walk y x) (hp : p.IsPath) :
    let T' := T.deleteEdges {s(u, v)}
    T'.Reachable y x ∨ T'.Reachable u x ∨ T'.Reachable v x := by
  intro T'
  induction p with
  | nil => exact Or.inl SimpleGraph.Reachable.rfl
  | @cons a b c hab q ih =>
    by_cases he : s(a, b) = s(u, v)
    · have hnd : s(a, b) ∉ q.edges := (List.nodup_cons.mp hp.edges_nodup).1
      have hsub : ∀ e ∈ q.edges, e ∈ T'.edgeSet := fun e heq ↦ by
        rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨q.edges_subset_edgeSet heq, fun heuv ↦ hnd (he.symm ▸ heuv ▸ heq)⟩
      have hreach_bc : T'.Reachable b c := ⟨q.transfer T' hsub⟩
      rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr (Or.inr hreach_bc)
      · exact Or.inr (Or.inl hreach_bc)
    · have hadj' : T'.Adj a b := T.deleteEdges_adj.mpr ⟨hab, he⟩
      rcases ih hp.of_cons with hbc | huc | hvc
      · exact Or.inl (hadj'.reachable.trans hbc)
      · exact Or.inr (Or.inl huc)
      · exact Or.inr (Or.inr hvc)

private lemma connectedComponent_deleteEdges_mem_or {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    {u v : V} (x : V) :
    let T' := T.deleteEdges {s(u, v)}
    T'.connectedComponentMk x = T'.connectedComponentMk u ∨
      T'.connectedComponentMk x = T'.connectedComponentMk v := by
  intro T'
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path u x
  rcases walk_reachable_deleteEdges T p hp with hux | hux | hvx
  · exact Or.inl (SimpleGraph.ConnectedComponent.eq.mpr hux).symm
  · exact Or.inl (SimpleGraph.ConnectedComponent.eq.mpr hux).symm
  · exact Or.inr (SimpleGraph.ConnectedComponent.eq.mpr hvx).symm

private lemma connectedComponent_deleteEdges_ne {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) :
    let T' := T.deleteEdges {s(u, v)}
    T'.connectedComponentMk u ≠ T'.connectedComponentMk v := by
  intro T' heq
  have hbr : T.IsBridge s(u, v) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
  exact (SimpleGraph.isBridge_iff.mp hbr) (SimpleGraph.ConnectedComponent.eq.mp heq)

private noncomputable instance instFintypeConnectedComponent {V : Type*} [Fintype V]
    {G : SimpleGraph V} (c : G.ConnectedComponent) : Fintype c := by
  classical exact Subtype.fintype (· ∈ c)

private lemma spinGlassIndEnergy_comp_eq {V : Type*} [Fintype V] (T : SimpleGraph V)
    (J : Sym2 V → ℝ) {u v : V} (c : (T.deleteEdges {s(u, v)}).ConnectedComponent)
    (σ : V → Bool) :
    spinGlassIndEnergy c.toSimpleGraph (J ∘ Sym2.map Subtype.val) (fun x ↦ σ x.1) =
      (1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
        @ite ℝ ((T.deleteEdges {s(u, v)}).connectedComponentMk a = c ∧
           (T.deleteEdges {s(u, v)}).connectedComponentMk b = c ∧
           s(a, b) ≠ s(u, v) ∧ T.Adj a b ∧ σ a = σ b) (Classical.propDecidable _)
          (J s(a, b)) 0 := by
  classical
  let T' := T.deleteEdges {s(u, v)}
  have hsub_sum : ∀ f : V → ℝ, (∑ b : c, f b.1) =
      ∑ b : V, if T'.connectedComponentMk b = c then f b else 0 := fun f ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun b _ ↦ b.1)
      (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩)
      (fun b₁ _ b₂ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl
  let g : V → V → ℝ := fun a b ↦
    if T.Adj a b ∧ s(a, b) ≠ s(u, v) ∧ σ a = σ b then J s(a, b) else 0
  have hrewrite : (∑ a : c, ∑ b : c,
      @ite ℝ (c.toSimpleGraph.Adj a b ∧ σ a.1 = σ b.1) (Classical.propDecidable _)
        ((J ∘ Sym2.map Subtype.val) s(a, b)) 0) =
      ∑ a : c, ∑ b : c, g a.1 b.1 := by
    refine Fintype.sum_congr _ _ fun a ↦ Fintype.sum_congr _ _ fun b ↦ ?_
    have hadj_iff : c.toSimpleGraph.Adj a b ↔ T.Adj a.1 b.1 ∧ s(a.1, b.1) ≠ s(u, v) := by
      rw [SimpleGraph.ConnectedComponent.toSimpleGraph_adj, SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff]
    have hJ : (J ∘ Sym2.map Subtype.val) s(a, b) = J s(a.1, b.1) := rfl
    by_cases h1 : c.toSimpleGraph.Adj a b <;> by_cases h2 : σ a.1 = σ b.1
    · have h1' := hadj_iff.mp h1
      simp only [g, h1, h2, hJ, and_self, ↓reduceIte]
      exact (ite_eq_left_iff.mpr fun hneg ↦ (hneg ⟨h1'.1, h1'.2, trivial⟩).elim).symm
    · simp only [g, h1, h2, and_false, ↓reduceIte]
    · have h1' : ¬ (T.Adj a.1 b.1 ∧ s(a.1, b.1) ≠ s(u, v)) := fun h ↦ h1 (hadj_iff.mpr h)
      simp only [g, h1, h2, false_and, ↓reduceIte]
      split_ifs with hcond
      · exact (h1' ⟨hcond.1, hcond.2.1⟩).elim
      · rfl
    · simp only [g, h1, h2, and_false, ↓reduceIte]
  rw [spinGlassIndEnergy_def]
  congr 1
  rw [hrewrite, hsub_sum fun a ↦ ∑ b : c, g a b.1]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hsub_sum (g a)]
  by_cases ha : T'.connectedComponentMk a = c
  · simp only [ha, ↓reduceIte]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : T'.connectedComponentMk b = c
    · have ha' : (T.deleteEdges {s(u, v)}).connectedComponentMk a = c := ha
      have hb' : (T.deleteEdges {s(u, v)}).connectedComponentMk b = c := hb
      simp only [g, ha', hb', true_and]
      split_ifs with hcond₁ hcond₂ hcond₂
      · rfl
      · exact (hcond₂ ⟨hcond₁.2.1, hcond₁.1, hcond₁.2.2⟩).elim
      · exact (hcond₁ ⟨hcond₂.2.1, hcond₂.1, hcond₂.2.2⟩).elim
      · rfl
    · have hb' : (T.deleteEdges {s(u, v)}).connectedComponentMk b ≠ c := hb
      simp only [hb, hb', and_false, false_and, ↓reduceIte]
  · have ha' : (T.deleteEdges {s(u, v)}).connectedComponentMk a ≠ c := ha
    simp only [ha, ha', ↓reduceIte, false_and]
    exact (Finset.sum_eq_zero fun _ _ ↦ rfl).symm

private lemma spinGlassIndEnergy_deleteEdges_decomp {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) {u v : V} (hadj : T.Adj u v)
    (σ : V → Bool) :
    let cu := (T.deleteEdges {s(u, v)}).connectedComponentMk u
    let cv := (T.deleteEdges {s(u, v)}).connectedComponentMk v
    let _ := Classical.decPred (· ∈ cu)
    let _ := Classical.decPred (· ∈ cv)
    spinGlassIndEnergy T J σ =
      spinGlassIndEnergy cu.toSimpleGraph (J ∘ Sym2.map Subtype.val) (fun x ↦ σ x.1) +
        spinGlassIndEnergy cv.toSimpleGraph (J ∘ Sym2.map Subtype.val) (fun x ↦ σ x.1) +
        (if σ u = σ v then J s(u, v) else 0) := by
  classical
  intro cu cv _ _
  let T' := T.deleteEdges {s(u, v)}
  let Ju : Sym2 cu → ℝ := J ∘ Sym2.map Subtype.val
  let Jv : Sym2 cv → ℝ := J ∘ Sym2.map Subtype.val
  have hne : cu ≠ cv := connectedComponent_deleteEdges_ne T hT hadj
  have hor : ∀ x : V, T'.connectedComponentMk x = cu ∨ T'.connectedComponentMk x = cv :=
    connectedComponent_deleteEdges_mem_or T hT
  have huv_ne : u ≠ v := hadj.ne
  let f : V → V → ℝ := fun a b ↦
    if T.Adj a b ∧ σ a = σ b then J s(a, b) else 0
  have hf_symm : ∀ a b, f a b = f b a := fun a b ↦ by
    simp only [f, T.adj_comm a b, eq_comm, Sym2.eq_swap]
  have hT_energy : spinGlassIndEnergy T J σ = (1 / 2 : ℝ) * ∑ a : V, ∑ b : V, f a b := by
    simp only [spinGlassIndEnergy_def, f]; congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> rfl
  have hcu_energy : spinGlassIndEnergy cu.toSimpleGraph (J ∘ Sym2.map Subtype.val) (fun x ↦ σ x.1) =
      (1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
        if T'.connectedComponentMk a = cu ∧ T'.connectedComponentMk b = cu ∧
          s(a, b) ≠ s(u, v) then f a b else 0 := by
    rw [spinGlassIndEnergy_comp_eq]; congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [T']
    by_cases h1 : (T.deleteEdges {s(u, v)}).connectedComponentMk a = cu <;>
      by_cases h2 : (T.deleteEdges {s(u, v)}).connectedComponentMk b = cu <;>
      by_cases h3 : s(a, b) = s(u, v) <;>
      by_cases h4 : T.Adj a b <;>
      by_cases h5 : σ a = σ b <;>
      simp [f, h1, h2, h3, h4, h5]
  have hcv_energy : spinGlassIndEnergy cv.toSimpleGraph (J ∘ Sym2.map Subtype.val) (fun x ↦ σ x.1) =
      (1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
        if T'.connectedComponentMk a = cv ∧ T'.connectedComponentMk b = cv ∧
          s(a, b) ≠ s(u, v) then f a b else 0 := by
    rw [spinGlassIndEnergy_comp_eq]; congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [T']
    by_cases h1 : (T.deleteEdges {s(u, v)}).connectedComponentMk a = cv <;>
      by_cases h2 : (T.deleteEdges {s(u, v)}).connectedComponentMk b = cv <;>
      by_cases h3 : s(a, b) = s(u, v) <;>
      by_cases h4 : T.Adj a b <;>
      by_cases h5 : σ a = σ b <;>
      simp [f, h1, h2, h3, h4, h5]
  have hcut_energy : (if σ u = σ v then J s(u, v) else 0) =
      (1 / 2 : ℝ) * ∑ a : V, ∑ b : V, if s(a, b) = s(u, v) then f a b else 0 := by
    have hsplit : (∑ a : V, ∑ b : V, if s(a, b) = s(u, v) then f a b else 0) =
        f u v + f v u := by
      rw [← Fintype.sum_prod_type (fun p : V × V ↦ if s(p.1, p.2) = s(u, v) then f p.1 p.2 else 0)]
      have hsub : Finset.univ.filter (fun p : V × V ↦ s(p.1, p.2) = s(u, v)) =
          {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      rw [← Finset.sum_filter, hsub, Finset.sum_pair (by simp [huv_ne])]
    rw [hsplit, hf_symm v u]
    simp only [f, hadj, true_and]
    split_ifs <;> ring
  rw [hT_energy, hcu_energy, hcv_energy, hcut_energy, ← mul_add, ← mul_add,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases he : s(a, b) = s(u, v)
  · simp [he]
  · by_cases hab : T.Adj a b
    · have hadj' : T'.Adj a b := T.deleteEdges_adj.mpr ⟨hab, he⟩
      have hcomp : T'.connectedComponentMk a = T'.connectedComponentMk b :=
        SimpleGraph.ConnectedComponent.sound hadj'.reachable
      rcases hor a with ha | ha
      · simp [he, ha, ← hcomp, hne]
      · simp [he, ha, ← hcomp, hne.symm]
    · have hf0 : f a b = 0 := by simp [f, hab]
      simp [hf0]

/-- Tree edge-cut weight factorization across an edge `T.Adj u v`. -/
theorem spinGlassIndWeight_deleteEdges_decomp {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) {u v : V} (hadj : T.Adj u v) (σ : V → Bool) :
    let cu := (T.deleteEdges {s(u, v)}).connectedComponentMk u
    let cv := (T.deleteEdges {s(u, v)}).connectedComponentMk v
    let _ := Classical.decPred (· ∈ cu)
    let _ := Classical.decPred (· ∈ cv)
    spinGlassIndWeight T J β σ =
      spinGlassIndWeight cu.toSimpleGraph (J ∘ Sym2.map Subtype.val) β (fun x ↦ σ x.1) *
        Real.exp (β * (if σ u = σ v then J s(u, v) else 0)) *
        spinGlassIndWeight cv.toSimpleGraph (J ∘ Sym2.map Subtype.val) β (fun x ↦ σ x.1) := by
  intro cu cv _ _
  simp only [spinGlassIndWeight_def,
    spinGlassIndEnergy_deleteEdges_decomp T hT J hadj σ, mul_add, Real.exp_add]
  ring

private noncomputable def treeCutConfigEquiv {V : Type*} (T : SimpleGraph V)
    (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    (V → Bool) ≃
      ((T.deleteEdges {s(u, v)}).connectedComponentMk u → Bool) ×
      ((T.deleteEdges {s(u, v)}).connectedComponentMk v → Bool) := by
  classical
  let T' := T.deleteEdges {s(u, v)}
  let cu : T'.ConnectedComponent := T'.connectedComponentMk u
  let cv : T'.ConnectedComponent := T'.connectedComponentMk v
  have hne : cu ≠ cv := connectedComponent_deleteEdges_ne T hT hadj
  have hor : ∀ x : V, x ∈ cu ∨ x ∈ cv :=
    fun x ↦ connectedComponent_deleteEdges_mem_or T hT x
  exact
    { toFun := fun σ ↦ (fun x ↦ σ x.1, fun x ↦ σ x.1)
      invFun := fun p x ↦ if hx : x ∈ cu then p.1 ⟨x, hx⟩
        else p.2 ⟨x, (hor x).resolve_left hx⟩
      left_inv := fun σ ↦ funext fun x ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun p ↦ Prod.ext
        (funext fun ⟨x, hx⟩ ↦ by dsimp only; rw [dite_eq_left hx])
        (funext fun ⟨x, hx⟩ ↦ by
          dsimp only
          have hx' : x ∉ cu := fun h ↦ hne (h.symm.trans hx)
          rw [dite_eq_right hx']) }

private lemma sum_spinGlassIndWeight_treeCut_pair {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) {u v : V} (hadj : T.Adj u v)
    (Pu : ((T.deleteEdges {s(u, v)}).connectedComponentMk u → Bool) → Prop)
    (Pv : ((T.deleteEdges {s(u, v)}).connectedComponentMk v → Bool) → Prop)
    (s ξ : Bool) :
    let cu := (T.deleteEdges {s(u, v)}).connectedComponentMk u
    let cv := (T.deleteEdges {s(u, v)}).connectedComponentMk v
    let _ := Classical.decPred (· ∈ cu)
    let _ := Classical.decPred (· ∈ cv)
    (∑ σ : V → Bool, @ite ℝ (Pu (fun x ↦ σ x.1) ∧ Pv (fun x ↦ σ x.1) ∧
        σ u = s ∧ σ v = ξ) (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
      (∑ σ₁ : cu → Bool, @ite ℝ (Pu σ₁ ∧ σ₁ ⟨u, (rfl : u ∈ cu)⟩ = s) (Classical.propDecidable _)
        (spinGlassIndWeight cu.toSimpleGraph (J ∘ Sym2.map Subtype.val) β σ₁) 0) *
      Real.exp (β * (if s = ξ then J s(u, v) else 0)) *
      (∑ σ₂ : cv → Bool, @ite ℝ (Pv σ₂ ∧ σ₂ ⟨v, (rfl : v ∈ cv)⟩ = ξ) (Classical.propDecidable _)
        (spinGlassIndWeight cv.toSimpleGraph (J ∘ Sym2.map Subtype.val) β σ₂) 0) := by
  classical
  intro cu cv _ _
  rw [Fintype.sum_equiv (treeCutConfigEquiv T hT hadj) _
    (fun p : (cu → Bool) × (cv → Bool) ↦
      if Pu p.1 ∧ Pv p.2 ∧ p.1 ⟨u, (rfl : u ∈ cu)⟩ = s ∧ p.2 ⟨v, (rfl : v ∈ cv)⟩ = ξ then
        spinGlassIndWeight cu.toSimpleGraph (J ∘ Sym2.map Subtype.val) β p.1 *
          Real.exp (β *
            (if p.1 ⟨u, (rfl : u ∈ cu)⟩ = p.2 ⟨v, (rfl : v ∈ cv)⟩ then J s(u, v) else 0)) *
          spinGlassIndWeight cv.toSimpleGraph (J ∘ Sym2.map Subtype.val) β p.2
      else 0) fun σ ↦ by
      simp only [treeCutConfigEquiv, Equiv.coe_fn_mk,
        spinGlassIndWeight_deleteEdges_decomp T hT J β hadj σ]
      rfl]
  rw [Fintype.sum_prod_type (f := fun p : (cu → Bool) × (cv → Bool) ↦
    if Pu p.1 ∧ Pv p.2 ∧ p.1 ⟨u, (rfl : u ∈ cu)⟩ = s ∧ p.2 ⟨v, (rfl : v ∈ cv)⟩ = ξ then
      spinGlassIndWeight cu.toSimpleGraph (J ∘ Sym2.map Subtype.val) β p.1 *
        Real.exp (β *
          (if p.1 ⟨u, (rfl : u ∈ cu)⟩ = p.2 ⟨v, (rfl : v ∈ cv)⟩ then J s(u, v) else 0)) *
        spinGlassIndWeight cv.toSimpleGraph (J ∘ Sym2.map Subtype.val) β p.2
    else 0)]
  rw [Finset.sum_mul (a := Real.exp (β * (if s = ξ then J s(u, v) else 0)))]
  rw [Finset.sum_mul (a := ∑ σ₂ : cv → Bool,
    @ite ℝ (Pv σ₂ ∧ σ₂ ⟨v, (rfl : v ∈ cv)⟩ = ξ) (Classical.propDecidable _)
      (spinGlassIndWeight cv.toSimpleGraph (J ∘ Sym2.map Subtype.val) β σ₂) 0)]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
  by_cases h1 : Pu σ₁ <;> by_cases h2 : Pv σ₂ <;>
    by_cases h3 : σ₁ ⟨u, rfl⟩ = s <;> by_cases h4 : σ₂ ⟨v, rfl⟩ = ξ <;>
    simp [h1, h2, h3, h4, mul_assoc]

private lemma sum_spinGlassIndWeight_root_aux {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) [Fintype T.edgeSet] (J : Sym2 V → ℝ) (β : ℝ)
    (r : V) (s : Bool) :
    (∑ σ : V → Bool, if σ r = s then spinGlassIndWeight T J β σ else 0) =
      ∏ e ∈ T.edgeFinset, (Real.exp (β * J e) + 1) := by
  classical
  induction hcard : Fintype.card V using Nat.strong_induction_on generalizing V T J r s with
  | ind n ih =>
    rcases le_or_gt (Fintype.card V) 1 with hle1 | hgt1
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
      have hempty : T.edgeFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        rcases e with ⟨a, b⟩
        exact (T.mem_edgeFinset.mp he).ne (Subsingleton.elim a b)
      rw [hempty, Finset.prod_empty]
      let equiv : (V → Bool) ≃ Bool :=
        { toFun := fun σ ↦ σ r
          invFun := fun b _ ↦ b
          left_inv := fun σ ↦ funext fun x ↦ by rw [Subsingleton.elim x r]
          right_inv := fun b ↦ rfl }
      rw [Fintype.sum_equiv equiv _ (fun b ↦ if b = s then (1 : ℝ) else 0) fun σ ↦ by
        dsimp only [equiv, Equiv.coe_fn_mk]
        split_ifs with hbs
        · have he0 : spinGlassIndEnergy T J σ = 0 := by
            rw [spinGlassIndEnergy_eq_sum_edgeFinset, hempty, Finset.sum_empty]
          simp [spinGlassIndWeight_def, he0]
        · rfl]
      cases s <;> simp
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hgt1
      obtain ⟨v, hv_ne⟩ := exists_ne r
      obtain ⟨p, _⟩ := hT.existsUnique_path r v
      have hp_not_nil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hv_ne.symm
      let u := p.snd
      have hadj : T.Adj r u := p.adj_snd hp_not_nil
      let cr := (T.deleteEdges {s(r, u)}).connectedComponentMk r
      let cu := (T.deleteEdges {s(r, u)}).connectedComponentMk u
      have hne : cr ≠ cu := connectedComponent_deleteEdges_ne T hT hadj
      have hor : ∀ x : V,
          (T.deleteEdges {s(r, u)}).connectedComponentMk x = cr ∨
            (T.deleteEdges {s(r, u)}).connectedComponentMk x = cu :=
        connectedComponent_deleteEdges_mem_or T hT
      have hT_cr : cr.toSimpleGraph.IsTree :=
        (hT.isAcyclic.anti (SimpleGraph.deleteEdges_le {s(r, u)})).isTree_connectedComponent cr
      have hT_cu : cu.toSimpleGraph.IsTree :=
        (hT.isAcyclic.anti (SimpleGraph.deleteEdges_le {s(r, u)})).isTree_connectedComponent cu
      have hu_not_mem : u ∉ Set.range (Subtype.val : cr → V) := by
        rintro ⟨⟨x, hx⟩, h⟩
        have hx' : (T.deleteEdges {s(r, u)}).connectedComponentMk x = cr := hx
        dsimp only at h
        rw [h] at hx'
        exact hne hx'.symm
      have hr_not_mem : r ∉ Set.range (Subtype.val : cu → V) := by
        rintro ⟨⟨x, hx⟩, h⟩
        have hx' : (T.deleteEdges {s(r, u)}).connectedComponentMk x = cu := hx
        dsimp only at h
        rw [h] at hx'
        exact hne hx'
      have hcard_cr : Fintype.card cr < n :=
        hcard ▸ Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective hu_not_mem
      have hcard_cu : Fintype.card cu < n :=
        hcard ▸ Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective hr_not_mem
      let Jr : Sym2 cr → ℝ := J ∘ Sym2.map Subtype.val
      let Ju : Sym2 cu → ℝ := J ∘ Sym2.map Subtype.val
      have ih_r := fun s' ↦ ih _ hcard_cr cr.toSimpleGraph hT_cr Jr ⟨r, rfl⟩ s' rfl
      have ih_u := fun s' ↦ ih _ hcard_cu cu.toSimpleGraph hT_cu Ju ⟨u, rfl⟩ s' rfl
      have hsum_split : (∑ σ : V → Bool, if σ r = s then spinGlassIndWeight T J β σ else 0) =
          (∑ σ : V → Bool, @ite ℝ (True ∧ True ∧ σ r = s ∧ σ u = true)
            (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) +
          (∑ σ : V → Bool, @ite ℝ (True ∧ True ∧ σ r = s ∧ σ u = false)
            (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        by_cases hσr : σ r = s
        · cases σ u <;> simp [hσr]
        · simp [hσr]
      have hsum_eq : (∑ σ : V → Bool, if σ r = s then spinGlassIndWeight T J β σ else 0) =
          (∏ e ∈ cr.toSimpleGraph.edgeFinset, (Real.exp (β * Jr e) + 1)) *
            ((Real.exp (β * J s(r, u)) + 1) *
              (∏ e ∈ cu.toSimpleGraph.edgeFinset, (Real.exp (β * Ju e) + 1))) := by
        rw [hsum_split,
          sum_spinGlassIndWeight_treeCut_pair T hT J β hadj (fun _ ↦ True) (fun _ ↦ True) s true,
          sum_spinGlassIndWeight_treeCut_pair T hT J β hadj (fun _ ↦ True) (fun _ ↦ True) s false]
        have hr_eq : (∑ σ₁ : cr → Bool, @ite ℝ (True ∧ σ₁ ⟨r, rfl⟩ = s)
            (Classical.propDecidable _) (spinGlassIndWeight cr.toSimpleGraph Jr β σ₁) 0) =
            ∏ e ∈ cr.toSimpleGraph.edgeFinset, (Real.exp (β * Jr e) + 1) := by
          refine (Finset.sum_congr rfl fun σ₁ _ ↦ ?_).trans (ih_r s)
          simp
        have hu_t : (∑ σ₂ : cu → Bool, @ite ℝ (True ∧ σ₂ ⟨u, rfl⟩ = true)
            (Classical.propDecidable _) (spinGlassIndWeight cu.toSimpleGraph Ju β σ₂) 0) =
            ∏ e ∈ cu.toSimpleGraph.edgeFinset, (Real.exp (β * Ju e) + 1) := by
          refine (Finset.sum_congr rfl fun σ₂ _ ↦ ?_).trans (ih_u true)
          simp
        have hu_f : (∑ σ₂ : cu → Bool, @ite ℝ (True ∧ σ₂ ⟨u, rfl⟩ = false)
            (Classical.propDecidable _) (spinGlassIndWeight cu.toSimpleGraph Ju β σ₂) 0) =
            ∏ e ∈ cu.toSimpleGraph.edgeFinset, (Real.exp (β * Ju e) + 1) := by
          refine (Finset.sum_congr rfl fun σ₂ _ ↦ ?_).trans (ih_u false)
          simp
        rw [hr_eq, hu_t, hu_f]
        cases s <;> simp <;> ring
      rw [hsum_eq]
      let f : Sym2 V → ℝ := fun e ↦ Real.exp (β * J e) + 1
      have hpart_edges : (∏ e ∈ T.edgeFinset, f e) =
          (∏ e ∈ cr.toSimpleGraph.edgeFinset, f (Sym2.map Subtype.val e)) *
            (f s(r, u) * ∏ e ∈ cu.toSimpleGraph.edgeFinset, f (Sym2.map Subtype.val e)) := by
        let sr : Finset (Sym2 V) := cr.toSimpleGraph.edgeFinset.image (Sym2.map Subtype.val)
        let su : Finset (Sym2 V) := cu.toSimpleGraph.edgeFinset.image (Sym2.map Subtype.val)
        have hinj_r : Function.Injective (Sym2.map (Subtype.val : cr → V)) :=
          Sym2.map.injective Subtype.val_injective
        have hinj_u : Function.Injective (Sym2.map (Subtype.val : cu → V)) :=
          Sym2.map.injective Subtype.val_injective
        have hmem_comp : ∀ (c : (T.deleteEdges {s(r, u)}).ConnectedComponent)
            [Fintype c.toSimpleGraph.edgeSet] (e : Sym2 V),
            e ∈ c.toSimpleGraph.edgeFinset.image (Sym2.map Subtype.val) ↔
              ∃ a b : V, ∃ ha : a ∈ c, ∃ hb : b ∈ c,
                c.toSimpleGraph.Adj ⟨a, ha⟩ ⟨b, hb⟩ ∧ s(a, b) = e := fun c _ e ↦ by
          rw [Finset.mem_image]
          refine ⟨fun ⟨x, hx, heq⟩ ↦ ?_, fun ⟨a, b, ha, hb, hadj_c, heq⟩ ↦
            ⟨s(⟨a, ha⟩, ⟨b, hb⟩), SimpleGraph.mem_edgeFinset.mpr hadj_c, heq⟩⟩
          rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
          exact ⟨a, b, ha, hb, SimpleGraph.mem_edgeFinset.mp hx, heq⟩
        have hdisj_ru : Disjoint sr su := by
          rw [Finset.disjoint_left]
          rintro e her heu
          rw [hmem_comp cr e] at her
          rw [hmem_comp cu e] at heu
          rcases her with ⟨a, b, ha, hb, _, rfl⟩
          rcases heu with ⟨c, d, hc, hd, _, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have ha' : (T.deleteEdges {s(r, u)}).connectedComponentMk c = cr := ha
            have hc' : (T.deleteEdges {s(r, u)}).connectedComponentMk c = cu := hc
            exact hne (ha'.symm.trans hc')
          · have ha' : (T.deleteEdges {s(r, u)}).connectedComponentMk d = cr := ha
            have hd' : (T.deleteEdges {s(r, u)}).connectedComponentMk d = cu := hd
            exact hne (ha'.symm.trans hd')
        have hnot_mem : s(r, u) ∉ sr ∪ su := by
          intro hmem
          rw [Finset.mem_union, hmem_comp cr, hmem_comp cu] at hmem
          rcases hmem with ⟨a, b, ha, hb, hab, heq⟩ | ⟨a, b, ha, hb, hab, heq⟩ <;>
            rw [SimpleGraph.ConnectedComponent.toSimpleGraph_adj, SimpleGraph.deleteEdges_adj]
              at hab <;>
            exact hab.2 heq
        have hunion : T.edgeFinset = insert s(r, u) (sr ∪ su) := by
          ext e
          rw [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_union,
            hmem_comp cr e, hmem_comp cu e]
          rcases e with ⟨a, b⟩
          simp only [SimpleGraph.ConnectedComponent.toSimpleGraph_adj, SimpleGraph.deleteEdges_adj]
          refine ⟨fun hab ↦ ?_, fun h ↦ ?_⟩
          · by_cases he : s(a, b) = s(r, u)
            · exact Or.inl he
            · right
              have hadj' : (T.deleteEdges {s(r, u)}).Adj a b := T.deleteEdges_adj.mpr ⟨hab, he⟩
              have hcomp : (T.deleteEdges {s(r, u)}).connectedComponentMk a =
                  (T.deleteEdges {s(r, u)}).connectedComponentMk b :=
                SimpleGraph.ConnectedComponent.sound hadj'.reachable
              rcases hor a with ha | ha
              · left; exact ⟨a, b, ha, hcomp.symm.trans ha, ⟨hab, he⟩, rfl⟩
              · right; exact ⟨a, b, ha, hcomp.symm.trans ha, ⟨hab, he⟩, rfl⟩
          · rcases h with he | ⟨c, d, _, _, hcd, heq⟩ | ⟨c, d, _, _, hcd, heq⟩
            · simpa [he] using hadj
            · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hcd.1
              · exact hcd.1.symm
            · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hcd.1
              · exact hcd.1.symm
        rw [hunion, Finset.prod_insert hnot_mem, Finset.prod_union hdisj_ru,
          Finset.prod_image (fun x _ y _ h ↦ hinj_r h),
          Finset.prod_image (fun x _ y _ h ↦ hinj_u h)]
        ring
      exact hpart_edges.symm

/-- Sum of indicator Boltzmann weights over all configurations fixing the root spin `σ r = s`. -/
theorem sum_spinGlassIndWeight_root {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    [Fintype T.edgeSet] (J : Sym2 V → ℝ) (β : ℝ) (r : V) (s : Bool) :
    let _ := Fintype.ofFinite (V → Bool)
    (∑ σ : V → Bool, if σ r = s then spinGlassIndWeight T J β σ else 0) =
      ∏ e ∈ T.edgeFinset, (Real.exp (β * J e) + 1) := by
  classical
  intro inst
  rw [show @Finset.univ (V → Bool) inst = @Finset.univ (V → Bool) Pi.instFintype from
    Finset.ext fun _ ↦ by simp only [Finset.mem_univ]]
  exact sum_spinGlassIndWeight_root_aux T hT J β r s

/-- Exact closed-form partition function `2 * ∏ e ∈ T.edgeFinset, (exp (β * J e) + 1)` on any
finite tree `T`. -/
theorem spinGlassIndPartition_tree {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    [Fintype T.edgeSet] (J : Sym2 V → ℝ) (β : ℝ) :
    spinGlassIndPartition T J β = 2 * ∏ e ∈ T.edgeFinset, (Real.exp (β * J e) + 1) := by
  classical
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  obtain ⟨r⟩ := hT.connected.nonempty
  have hpart : spinGlassIndPartition T J β =
      (∑ σ : V → Bool, if σ r = true then spinGlassIndWeight T J β σ else 0) +
        (∑ σ : V → Bool, if σ r = false then spinGlassIndWeight T J β σ else 0) := by
    change (∑ σ : V → Bool, spinGlassIndWeight T J β σ) = _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    cases σ r <;> simp
  rw [hpart, sum_spinGlassIndWeight_root T hT J β r true,
    sum_spinGlassIndWeight_root T hT J β r false, two_mul]

/-- Exact single-edge conditional marginal `(spinGlassGibbsMeasure T J β).real {σ | σ v = ξ}`
given `σ u = s` for an adjacent pair `T.Adj u v` in a finite tree `T`. -/
theorem spinGlassGibbsMeasure_real_cond_adj {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) {u v : V} (hadj : T.Adj u v) (s ξ : Bool) :
    ((spinGlassGibbsMeasure T J β)[|{σ : V → Bool | σ u = s}]).real {σ : V → Bool | σ v = ξ} =
      spinGlassMatrix β (J s(u, v)) s ξ := by
  classical
  let instV : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  let cu := (T.deleteEdges {s(u, v)}).connectedComponentMk u
  let cv := (T.deleteEdges {s(u, v)}).connectedComponentMk v
  have hT_cu : cu.toSimpleGraph.IsTree :=
    (hT.isAcyclic.anti (SimpleGraph.deleteEdges_le {s(u, v)})).isTree_connectedComponent cu
  have hT_cv : cv.toSimpleGraph.IsTree :=
    (hT.isAcyclic.anti (SimpleGraph.deleteEdges_le {s(u, v)})).isTree_connectedComponent cv
  let Ju : Sym2 cu → ℝ := J ∘ Sym2.map Subtype.val
  let Jv : Sym2 cv → ℝ := J ∘ Sym2.map Subtype.val
  have hmu : MeasurableSet {σ : V → Bool | σ u = s} :=
    @measurable_pi_apply V (fun _ ↦ Bool) _ u {s} (measurableSet_singleton s)
  have hcond_eq : ((spinGlassGibbsMeasure T J β)[|{σ : V → Bool | σ u = s}]).real
      {σ : V → Bool | σ v = ξ} =
      2 * (spinGlassGibbsMeasure T J β).real {σ : V → Bool | σ v = ξ ∧ σ u = s} := by
    rw [measureReal_def, cond_apply hmu, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, spinGlassGibbsMeasure_real_eval_eq_half]
    simp [Set.inter_def, and_comm]
  have hmeas_eq : (spinGlassGibbsMeasure T J β).real {σ : V → Bool | σ v = ξ ∧ σ u = s} =
      (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) Pi.instFintype) fun σ ↦
        @ite ℝ (True ∧ True ∧ σ u = s ∧ σ v = ξ)
          (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) /
        spinGlassIndPartition T J β := by
    change (@latticeGibbsMeasure (V → Bool) instV _
      (spinGlassIndWeight T J β)).real {σ : V → Bool | σ v = ξ ∧ σ u = s} = _
    rw [latticeGibbsMeasure_real_apply (fun η ↦ (spinGlassIndWeight_pos T J β η).le)]
    simp only [spinGlassIndPartition_def, Set.indicator_apply, Set.mem_ofPred_eq, true_and]
    rw [show @Finset.univ (V → Bool) instV = @Finset.univ (V → Bool) Pi.instFintype from
      Finset.ext fun _ ↦ by simp only [Finset.mem_univ]]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases h : σ v = ξ ∧ σ u = s
    · simp [h]
    · simp [h]
      tauto
  rw [hcond_eq, hmeas_eq]
  have hpair : ∀ s' ξ' : Bool,
      (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) Pi.instFintype) fun σ ↦
        @ite ℝ (True ∧ True ∧ σ u = s' ∧ σ v = ξ')
          (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
        (∏ e ∈ cu.toSimpleGraph.edgeFinset, (Real.exp (β * Ju e) + 1)) *
          Real.exp (β * (if s' = ξ' then J s(u, v) else 0)) *
          (∏ e ∈ cv.toSimpleGraph.edgeFinset, (Real.exp (β * Jv e) + 1)) := fun s' ξ' ↦ by
    rw [sum_spinGlassIndWeight_treeCut_pair T hT J β hadj (fun _ ↦ True) (fun _ ↦ True) s' ξ']
    have h1 : (∑ σ₁ : cu → Bool, @ite ℝ (True ∧ σ₁ ⟨u, rfl⟩ = s')
        (Classical.propDecidable _) (spinGlassIndWeight cu.toSimpleGraph Ju β σ₁) 0) =
        ∏ e ∈ cu.toSimpleGraph.edgeFinset, (Real.exp (β * Ju e) + 1) := by
      refine (Finset.sum_congr rfl fun σ₁ _ ↦ ?_).trans
        (sum_spinGlassIndWeight_root_aux cu.toSimpleGraph hT_cu Ju β ⟨u, rfl⟩ s')
      simp
    have h2 : (∑ σ₂ : cv → Bool, @ite ℝ (True ∧ σ₂ ⟨v, rfl⟩ = ξ')
        (Classical.propDecidable _) (spinGlassIndWeight cv.toSimpleGraph Jv β σ₂) 0) =
        ∏ e ∈ cv.toSimpleGraph.edgeFinset, (Real.exp (β * Jv e) + 1) := by
      refine (Finset.sum_congr rfl fun σ₂ _ ↦ ?_).trans
        (sum_spinGlassIndWeight_root_aux cv.toSimpleGraph hT_cv Jv β ⟨v, rfl⟩ ξ')
      simp
    rw [h1, h2]
  have hden : spinGlassIndPartition T J β =
      2 * ((∏ e ∈ cu.toSimpleGraph.edgeFinset, (Real.exp (β * Ju e) + 1)) *
        (Real.exp (β * J s(u, v)) + 1) *
        (∏ e ∈ cv.toSimpleGraph.edgeFinset, (Real.exp (β * Jv e) + 1))) := by
    have hsum_all : spinGlassIndPartition T J β =
        (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) Pi.instFintype) fun σ ↦
          @ite ℝ (True ∧ True ∧ σ u = true ∧ σ v = true)
            (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) +
        (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) Pi.instFintype) fun σ ↦
          @ite ℝ (True ∧ True ∧ σ u = true ∧ σ v = false)
            (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) +
        (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) Pi.instFintype) fun σ ↦
          @ite ℝ (True ∧ True ∧ σ u = false ∧ σ v = true)
            (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) +
        (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) Pi.instFintype) fun σ ↦
          @ite ℝ (True ∧ True ∧ σ u = false ∧ σ v = false)
            (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) := by
      change (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) instV)
        (spinGlassIndWeight T J β)) = _
      rw [show @Finset.univ (V → Bool) instV = @Finset.univ (V → Bool) Pi.instFintype from
        Finset.ext fun _ ↦ by simp only [Finset.mem_univ]]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      cases σ u <;> cases σ v <;> simp
    rw [hsum_all, hpair true true, hpair true false, hpair false true, hpair false false]
    simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, mul_zero, Real.exp_zero]
    ring
  rw [hpair s ξ, hden, spinGlassMatrix_apply]
  have hpos_cu : ∏ e ∈ cu.toSimpleGraph.edgeFinset, (Real.exp (β * Ju e) + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  have hpos_cv : ∏ e ∈ cv.toSimpleGraph.edgeFinset, (Real.exp (β * Jv e) + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  have hpos_den : Real.exp (β * J s(u, v)) + 1 ≠ 0 := by positivity
  split_ifs with hs
  · field_simp [hpos_cu, hpos_cv, hpos_den]
  · rw [mul_zero, Real.exp_zero]
    field_simp [hpos_cu, hpos_cv, hpos_den]

/-- General tree edge-cut factorization for product events across an edge `T.Adj u v`. -/
theorem sum_spinGlassIndWeight_edgeCut {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (J : Sym2 V → ℝ) (β : ℝ) {u v : V} (hadj : T.Adj u v)
    (Pu : ((T.deleteEdges {s(u, v)}).connectedComponentMk u → Bool) → Prop)
    (Pv : ((T.deleteEdges {s(u, v)}).connectedComponentMk v → Bool) → Prop)
    (ξ : Bool) :
    let cu := (T.deleteEdges {s(u, v)}).connectedComponentMk u
    let cv := (T.deleteEdges {s(u, v)}).connectedComponentMk v
    let _ := Classical.decEq V
    let _ := Classical.decPred (· ∈ cu)
    let _ := Classical.decPred (· ∈ cv)
    (∑ σ : V → Bool, @ite ℝ (Pu (fun x ↦ σ x.1) ∧ Pv (fun x ↦ σ x.1) ∧ σ v = ξ)
        (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
      (∑ σ₁ : cu → Bool, @ite ℝ (Pu σ₁) (Classical.propDecidable _)
        (spinGlassIndWeight cu.toSimpleGraph (J ∘ Sym2.map Subtype.val) β σ₁ *
          Real.exp (β * (if σ₁ ⟨u, rfl⟩ = ξ then J s(u, v) else 0))) 0) *
      (∑ σ₂ : cv → Bool, @ite ℝ (Pv σ₂ ∧ σ₂ ⟨v, rfl⟩ = ξ) (Classical.propDecidable _)
        (spinGlassIndWeight cv.toSimpleGraph (J ∘ Sym2.map Subtype.val) β σ₂) 0) := by
  classical
  intro cu cv _ _ _
  have hlhs : (∑ σ : V → Bool, @ite ℝ (Pu (fun x ↦ σ x.1) ∧ Pv (fun x ↦ σ x.1) ∧ σ v = ξ)
      (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
      ∑ s : Bool, ∑ σ : V → Bool,
        @ite ℝ (Pu (fun x ↦ σ x.1) ∧ Pv (fun x ↦ σ x.1) ∧ σ u = s ∧ σ v = ξ)
          (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    cases σ u <;> by_cases h1 : Pu (fun x ↦ σ x.1) <;>
      by_cases h2 : Pv (fun x ↦ σ x.1) <;> by_cases h3 : σ v = ξ <;> simp [h1, h2, h3]
  have hrhs : (∑ σ₁ : cu → Bool, @ite ℝ (Pu σ₁) (Classical.propDecidable _)
      (spinGlassIndWeight cu.toSimpleGraph (J ∘ Sym2.map Subtype.val) β σ₁ *
        Real.exp (β * (if σ₁ ⟨u, rfl⟩ = ξ then J s(u, v) else 0))) 0) =
      ∑ s : Bool, (∑ σ₁ : cu → Bool, @ite ℝ (Pu σ₁ ∧ σ₁ ⟨u, rfl⟩ = s)
        (Classical.propDecidable _)
        (spinGlassIndWeight cu.toSimpleGraph (J ∘ Sym2.map Subtype.val) β σ₁) 0) *
        Real.exp (β * (if s = ξ then J s(u, v) else 0)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    cases hσ : σ₁ ⟨u, rfl⟩ <;> by_cases h1 : Pu σ₁ <;> simp [h1]
  rw [hlhs, hrhs, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact sum_spinGlassIndWeight_treeCut_pair T hT J β hadj Pu Pv s ξ

end TreeAPI

end Papers.arxiv_2302_11657
