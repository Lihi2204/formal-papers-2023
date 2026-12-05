module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad B. Ebrahimi, Alireza Tofighi
   Mohammadi, Fatemeh Kermani, "Differentially Private All-Pairs Shortest Distances for Low
   Tree-Width Graphs", arXiv:2306.05916, https://arxiv.org/abs/2306.05916. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2306_05916.TreeDecomp

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Half-Balanced Separators from Tree Decompositions

This module formalizes Proposition 2 (`prop:tree-width-implies-separator`) from Section 4.1 of
Ebrahimi, Tofighi Mohammadi, and Kermani, *Differentially Private All-Pairs Shortest Distances for
Low Tree-Width Graphs* (`arXiv:2306.05916`):

* `IsHalfBalancedSeparator`: every connected component of `G - S` has at most `|V| / 2` vertices.
* `findSeparatorBagTimeM`: constructive `Cslib.Algorithms.Lean.TimeM ℕ` rooted-tree descent that
  computes subtree bag unions bottom-up and descends to a half-balanced separator bag.
* `findSeparatorBagTimeM_spec` and `findSeparatorBagTimeM_time_le_sq`: proves that the selected
  bag `S` has cardinality at most `p + 1`, is a half-balanced separator of `(H, A)`, and runs in
  `≤ 3 * |A|² + 1` steps on any reduced tree decomposition.
* `treewidth_implies_separator`: every finite graph of tree-width at most `p` admits a
  half-balanced separator of size at most `p + 1`.
-/

public section

namespace Papers.arxiv_2306_05916

open SimpleGraph Cslib.Algorithms.Lean
open scoped BigOperators

/-- Half-balanced vertex separator: every connected component of `G - S` has at most `|V| / 2`
vertices. -/
def IsHalfBalancedSeparator {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ C : (G.induce Sᶜ).ConnectedComponent, 2 * C.supp.ncard ≤ Nat.card V

lemma IsHalfBalancedSeparator.two_mul_ncard_le {V : Type*} {G : SimpleGraph V} {S : Set V}
    (h : IsHalfBalancedSeparator G S) (C : (G.induce Sᶜ).ConnectedComponent) :
    2 * C.supp.ncard ≤ Nat.card V :=
  h C

lemma isHalfBalancedSeparator_iff {V : Type*} {G : SimpleGraph V} {S : Set V} :
    IsHalfBalancedSeparator G S ↔
      ∀ C : (G.induce Sᶜ).ConnectedComponent, 2 * C.supp.ncard ≤ Nat.card V :=
  Iff.rfl

section RootedTreeHelpers

variable {V : Type*}

/-- Rooted tree descendant predicate in a `TreeDecompOn`: `t` lies on the unique path from the
root `r` to `s` in `D.tree`. -/
noncomputable def TreeDecompOn.isDescendant {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) (r t s : Fin D.numBags) : Prop :=
  t ∈ (D.isTree.existsUnique_path r s).choose.support

/-- Finset of all descendants of `t` in `D.tree` rooted at `r`. -/
noncomputable def TreeDecompOn.descendants {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) (r t : Fin D.numBags) : Finset (Fin D.numBags) := by
  classical
  exact Finset.univ.filter fun s => D.isDescendant r t s

/-- Depth of `t` from root `r` in `D.tree`. -/
noncomputable def TreeDecompOn.depthFrom {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) (r t : Fin D.numBags) : ℕ :=
  (D.isTree.existsUnique_path r t).choose.length

/-- Children of `t` in `D.tree` rooted at `r`. -/
noncomputable def TreeDecompOn.children {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) (r t : Fin D.numBags) : Finset (Fin D.numBags) := by
  classical
  exact Finset.univ.filter fun c => D.tree.Adj t c ∧ D.depthFrom r c = D.depthFrom r t + 1

/-- Union of all bags in the subtree rooted at `t` (with respect to root `r`). -/
noncomputable def TreeDecompOn.subtreeUnion [DecidableEq V] {H : SimpleGraph V} {A : Finset V}
    {p : ℕ} (D : TreeDecompOn H A p) (r t : Fin D.numBags) : Finset V := by
  classical
  exact Finset.univ.biUnion fun s => if D.isDescendant r t s then D.bag s else ∅

private lemma uniquePath_isPath {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (a b : I) :
    (hT.existsUnique_path a b).choose.IsPath :=
  (hT.existsUnique_path a b).choose_spec.1

private lemma uniquePath_eq {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) {a b : I}
    {q : T.Walk a b} (hq : q.IsPath) :
    q = (hT.existsUnique_path a b).choose :=
  (hT.existsUnique_path a b).choose_spec.2 q hq

private lemma depthFrom_lt_numBags {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) (r t : Fin D.numBags) : D.depthFrom r t < D.numBags := by
  have hlen := (uniquePath_isPath D.isTree r t).length_lt
  simpa [TreeDecompOn.depthFrom] using hlen

private lemma isDescendant_root {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) (r s : Fin D.numBags) : D.isDescendant r r s :=
  Walk.start_mem_support _

private lemma mem_descendants_iff {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) (r t s : Fin D.numBags) :
    s ∈ D.descendants r t ↔ D.isDescendant r t s := by
  classical
  unfold TreeDecompOn.descendants
  simp

private lemma subtreeUnion_subset [DecidableEq V] {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) (r t : Fin D.numBags) : D.subtreeUnion r t ⊆ A := by
  intro v hv
  unfold TreeDecompOn.subtreeUnion at hv
  rw [Finset.mem_biUnion] at hv
  obtain ⟨s, _, hs⟩ := hv
  split_ifs at hs
  · exact D.bag_subset s hs
  · simp at hs

private lemma subtreeUnion_root [DecidableEq V] {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) (r : Fin D.numBags) : D.subtreeUnion r r = A := by
  refine Finset.Subset.antisymm (subtreeUnion_subset D r r) fun v hv => ?_
  obtain ⟨s, hs⟩ := D.vertex_cov v hv
  unfold TreeDecompOn.subtreeUnion
  rw [Finset.mem_biUnion]
  exact ⟨s, Finset.mem_univ s, by simp [isDescendant_root D r s, hs]⟩

private lemma walk_takeUntil_eq_of_length_eq {I : Type*} [DecidableEq I] {T : SimpleGraph I}
    {a b : I} (q : T.Walk a b) {x y : I} (hx : x ∈ q.support) (hy : y ∈ q.support)
    (hlen : (q.takeUntil x hx).length = (q.takeUntil y hy).length) : x = y := by
  induction q with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx hy
    exact hx.trans hy.symm
  | @cons u v w hadj q' ih =>
    by_cases hxu : x = u
    · subst hxu
      have hx0 : ((Walk.cons hadj q').takeUntil x hx).length = 0 := by simp [Walk.takeUntil]
      by_cases hyu : y = x
      · exact hyu.symm
      · have hy' : y ∈ q'.support := by simpa [hyu] using hy
        have h1 : ((Walk.cons hadj q').takeUntil y hy).length =
            (q'.takeUntil y hy').length + 1 := by
          have hneq : x ≠ y := fun h => hyu h.symm
          simp [Walk.takeUntil, hneq]
        omega
    · by_cases hyu : y = u
      · subst hyu
        have hy0 : ((Walk.cons hadj q').takeUntil y hy).length = 0 := by simp [Walk.takeUntil]
        have hx' : x ∈ q'.support := by simpa [hxu] using hx
        have h1 : ((Walk.cons hadj q').takeUntil x hx).length =
            (q'.takeUntil x hx').length + 1 := by
          have hneq : y ≠ x := fun h => hxu h.symm
          simp [Walk.takeUntil, hneq]
        omega
      · have hx' : x ∈ q'.support := by simpa [hxu] using hx
        have hy' : y ∈ q'.support := by simpa [hyu] using hy
        have h1 : ((Walk.cons hadj q').takeUntil x hx).length =
            (q'.takeUntil x hx').length + 1 := by
          have hneq : u ≠ x := fun h => hxu h.symm
          simp [Walk.takeUntil, hneq]
        have h2 : ((Walk.cons hadj q').takeUntil y hy).length =
            (q'.takeUntil y hy').length + 1 := by
          have hneq : u ≠ y := fun h => hyu h.symm
          simp [Walk.takeUntil, hneq]
        exact ih hx' hy' (by omega)

private lemma child_adj_iff_depth {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) (r t c : Fin D.numBags) (hadj : D.tree.Adj t c) :
    D.depthFrom r c = D.depthFrom r t + 1 ↔
      t ∈ (D.isTree.existsUnique_path r c).choose.support := by
  let pt := (D.isTree.existsUnique_path r t).choose
  have hpt : pt.IsPath := uniquePath_isPath D.isTree r t
  let pc := (D.isTree.existsUnique_path r c).choose
  have hpc : pc.IsPath := uniquePath_isPath D.isTree r c
  constructor
  · intro hdep
    by_cases hmem : c ∈ pt.support
    · have hpc_eq : pc = pt.takeUntil c hmem :=
        (uniquePath_eq D.isTree (hpt.takeUntil hmem)).symm
      have hlen : pc.length ≤ pt.length := by
        rw [hpc_eq]; exact Walk.length_takeUntil_le_length pt hmem
      change pc.length = pt.length + 1 at hdep
      omega
    · have hconcat : (pt.concat hadj).IsPath := by
        have h1 : (pt.reverse.cons hadj.symm).IsPath :=
          Walk.IsPath.cons hpt.reverse (by simpa [Walk.support_reverse] using hmem)
        simpa [Walk.reverse_cons, Walk.concat_eq_append] using h1.reverse
      have hpc_eq : pc = pt.concat hadj := (uniquePath_eq D.isTree hconcat).symm
      change t ∈ pc.support
      rw [hpc_eq, Walk.support_concat]
      simp [Walk.end_mem_support]
  · intro htmem
    have hpt_eq : pt = pc.takeUntil t htmem :=
      (uniquePath_eq D.isTree (hpc.takeUntil htmem)).symm
    have hdrop_ne : (pc.dropUntil t htmem).length = 1 := by
      have h1 : (Walk.cons hadj Walk.nil : D.tree.Walk t c).IsPath :=
        Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])
      have h2 : (pc.dropUntil t htmem).IsPath := hpc.dropUntil htmem
      rw [(D.isTree.existsUnique_path t c).unique h2 h1]; rfl
    have hsum := congrArg Walk.length (Walk.take_spec pc htmem)
    rw [Walk.length_append, ← hpt_eq, hdrop_ne] at hsum
    exact hsum.symm

private lemma exists_child_of_isDescendant_ne {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) (r t s : Fin D.numBags)
    (hdesc : D.isDescendant r t s) (hne : s ≠ t) :
    ∃ c ∈ D.children r t, D.isDescendant r c s := by
  classical
  have hmem_s : t ∈ (D.isTree.existsUnique_path r s).choose.support := hdesc
  let ps := (D.isTree.existsUnique_path r s).choose
  have hps : ps.IsPath := uniquePath_isPath D.isTree r s
  have ht_ps : t ∈ ps.support := hmem_s
  cases hq : ps.dropUntil t ht_ps with
  | nil => exact (hne rfl).elim
  | @cons _ c _ hadj rtail =>
    have hcmem : c ∈ ps.support := by
      have hspec := Walk.take_spec ps ht_ps
      rw [← hspec, Walk.support_append, hq]
      exact List.mem_append_right _ (by simp)
    have ht_on_pc : t ∈ (D.isTree.existsUnique_path r c).choose.support := by
      have hpc_eq : (D.isTree.existsUnique_path r c).choose = ps.takeUntil c hcmem :=
        (uniquePath_eq D.isTree (hps.takeUntil hcmem)).symm
      rw [hpc_eq]
      have hnot_c : c ∉ (ps.takeUntil t ht_ps).support := by
        intro hc
        have hnodup := hps.support_nodup
        have hspec := Walk.take_spec ps ht_ps
        rw [← hspec, Walk.support_append, hq] at hnodup
        have hdisj := List.nodup_append.mp hnodup
        exact hdisj.2.2 c hc c (by simp) rfl
      have hcat_path : ((ps.takeUntil t ht_ps).concat hadj).IsPath := by
        have h1 : ((ps.takeUntil t ht_ps).reverse.cons hadj.symm).IsPath :=
          Walk.IsPath.cons (hps.takeUntil ht_ps).reverse
            (by simpa [Walk.support_reverse] using hnot_c)
        simpa [Walk.reverse_cons, Walk.concat_eq_append] using h1.reverse
      have hprefix : (ps.takeUntil t ht_ps).concat hadj = ps.takeUntil c hcmem :=
        (D.isTree.existsUnique_path r c).unique hcat_path (hps.takeUntil hcmem)
      rw [← hprefix, Walk.support_concat]
      simp [Walk.end_mem_support]
    refine ⟨c, ?_, hcmem⟩
    unfold TreeDecompOn.children
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ c, hadj, (child_adj_iff_depth D r t c hadj).mpr ht_on_pc⟩

private lemma isDescendant_trans {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) {r a b c : Fin D.numBags}
    (hab : D.isDescendant r a b) (hbc : D.isDescendant r b c) : D.isDescendant r a c := by
  let pc := (D.isTree.existsUnique_path r c).choose
  have hpc : pc.IsPath := uniquePath_isPath D.isTree r c
  have hpb_eq : (D.isTree.existsUnique_path r b).choose = pc.takeUntil b hbc :=
    (uniquePath_eq D.isTree (hpc.takeUntil hbc)).symm
  rw [TreeDecompOn.isDescendant, hpb_eq] at hab
  exact Walk.support_takeUntil_subset_support pc hbc hab

private lemma child_isDescendant_step {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) {r t c : Fin D.numBags} (hc : c ∈ D.children r t) :
    D.isDescendant r t c := by
  classical
  unfold TreeDecompOn.children at hc
  rw [Finset.mem_filter] at hc
  exact (child_adj_iff_depth D r t c hc.2.1).mp hc.2.2

private lemma isDescendant_adj_iff {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) (r u a b : Fin D.numBags)
    (hab : D.tree.Adj a b) (ha : a ≠ u) (hb : b ≠ u) :
    D.isDescendant r u a ↔ D.isDescendant r u b := by
  suffices h : ∀ x y : Fin D.numBags, D.tree.Adj x y → x ≠ u → y ≠ u →
      D.isDescendant r u x → D.isDescendant r u y from
    ⟨h a b hab ha hb, h b a hab.symm hb ha⟩
  intro x y hxy hx _ hux
  let px := (D.isTree.existsUnique_path r x).choose
  have hpx : px.IsPath := uniquePath_isPath D.isTree r x
  have hux' : u ∈ px.support := hux
  by_cases hymem : y ∈ px.support
  · have hpy_eq : (D.isTree.existsUnique_path r y).choose = px.takeUntil y hymem :=
      (uniquePath_eq D.isTree (hpx.takeUntil hymem)).symm
    change u ∈ (D.isTree.existsUnique_path r y).choose.support
    rw [hpy_eq]
    by_contra hunot
    have hdrop_eq : px.dropUntil y hymem = Walk.cons hxy.symm Walk.nil :=
      (D.isTree.existsUnique_path y x).unique (hpx.dropUntil hymem)
        (Walk.IsPath.cons Walk.IsPath.nil (by simp [hxy.ne.symm]))
    have hspec := Walk.take_spec px hymem
    rw [← hspec, Walk.support_append, List.mem_append] at hux'
    rcases hux' with h1 | h2
    · exact hunot h1
    · rw [hdrop_eq] at h2
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at h2
      exact hx h2.symm
  · have hconcat : (px.concat hxy).IsPath := by
      have h1 : (px.reverse.cons hxy.symm).IsPath :=
        Walk.IsPath.cons hpx.reverse (by simpa [Walk.support_reverse] using hymem)
      simpa [Walk.reverse_cons, Walk.concat_eq_append] using h1.reverse
    have hpy_eq : (D.isTree.existsUnique_path r y).choose = px.concat hxy :=
      (uniquePath_eq D.isTree hconcat).symm
    change u ∈ (D.isTree.existsUnique_path r y).choose.support
    rw [hpy_eq, Walk.support_concat]
    simp [hux']

private lemma isDescendant_child_adj_iff {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) (r t c : Fin D.numBags) (hc : c ∈ D.children r t)
    (a b : Fin D.numBags) (hab : D.tree.Adj a b) (ha : a ≠ t) (hb : b ≠ t) :
    D.isDescendant r c a ↔ D.isDescendant r c b := by
  classical
  have hc_adj : D.tree.Adj t c := (Finset.mem_filter.mp hc).2.1
  have hc_dep : D.depthFrom r c = D.depthFrom r t + 1 := (Finset.mem_filter.mp hc).2.2
  have hcb_desc : ∀ x : Fin D.numBags, D.tree.Adj c x → x ≠ t → D.isDescendant r c x := by
    intro x hcx hxt
    let pc := (D.isTree.existsUnique_path r c).choose
    have hpc : pc.IsPath := uniquePath_isPath D.isTree r c
    have hx_not : x ∉ pc.support := by
      intro hxmem
      have hpx_eq : (D.isTree.existsUnique_path r x).choose = pc.takeUntil x hxmem :=
        (uniquePath_eq D.isTree (hpc.takeUntil hxmem)).symm
      have hdrop_eq : pc.dropUntil x hxmem = Walk.cons hcx.symm Walk.nil :=
        (D.isTree.existsUnique_path x c).unique (hpc.dropUntil hxmem)
          (Walk.IsPath.cons Walk.IsPath.nil (by simp [hcx.ne.symm]))
      have hlen_x : D.depthFrom r x + 1 = D.depthFrom r c := by
        have hspec := congrArg Walk.length (Walk.take_spec pc hxmem)
        rw [Walk.length_append, ← hpx_eq, hdrop_eq] at hspec
        simpa [TreeDecompOn.depthFrom] using hspec
      have ht_mem : t ∈ pc.support := (child_adj_iff_depth D r t c hc_adj).mp hc_dep
      have hpt_eq : (D.isTree.existsUnique_path r t).choose = pc.takeUntil t ht_mem :=
        (uniquePath_eq D.isTree (hpc.takeUntil ht_mem)).symm
      have hlen_eq : (pc.takeUntil x hxmem).length = (pc.takeUntil t ht_mem).length := by
        have h1 : (pc.takeUntil x hxmem).length = D.depthFrom r x := by rw [← hpx_eq]; rfl
        have h2 : (pc.takeUntil t ht_mem).length = D.depthFrom r t := by rw [← hpt_eq]; rfl
        omega
      exact hxt (walk_takeUntil_eq_of_length_eq pc hxmem ht_mem hlen_eq)
    have hconcat : (pc.concat hcx).IsPath := by
      have h1 : (pc.reverse.cons hcx.symm).IsPath :=
        Walk.IsPath.cons hpc.reverse (by simpa [Walk.support_reverse] using hx_not)
      simpa [Walk.reverse_cons, Walk.concat_eq_append] using h1.reverse
    have hpx_eq : (D.isTree.existsUnique_path r x).choose = pc.concat hcx :=
      (uniquePath_eq D.isTree hconcat).symm
    change c ∈ (D.isTree.existsUnique_path r x).choose.support
    rw [hpx_eq, Walk.support_concat]
    simp [Walk.end_mem_support]
  by_cases hac : a = c
  · subst hac
    exact iff_of_true (Walk.end_mem_support _) (hcb_desc b hab hb)
  · by_cases hbc : b = c
    · subst hbc
      exact iff_of_true (hcb_desc a hab.symm ha) (Walk.end_mem_support _)
    · exact isDescendant_adj_iff D r c a b hab hac hbc

private lemma children_disjoint_of_ne {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) (r : Fin D.numBags) {t₁ t₂ : Fin D.numBags} (hne : t₁ ≠ t₂) :
    Disjoint (D.children r t₁) (D.children r t₂) := by
  classical
  rw [Finset.disjoint_left]
  intro c hc1 hc2
  unfold TreeDecompOn.children at hc1 hc2
  rw [Finset.mem_filter] at hc1 hc2
  have ht1 : t₁ ∈ (D.isTree.existsUnique_path r c).choose.support :=
    (child_adj_iff_depth D r t₁ c hc1.2.1).mp hc1.2.2
  have ht2 : t₂ ∈ (D.isTree.existsUnique_path r c).choose.support :=
    (child_adj_iff_depth D r t₂ c hc2.2.1).mp hc2.2.2
  let pc := (D.isTree.existsUnique_path r c).choose
  have hpc : pc.IsPath := uniquePath_isPath D.isTree r c
  have hpt1 := (uniquePath_eq D.isTree (hpc.takeUntil ht1)).symm
  have hpt2 := (uniquePath_eq D.isTree (hpc.takeUntil ht2)).symm
  have hlen_eq : (pc.takeUntil t₁ ht1).length = (pc.takeUntil t₂ ht2).length := by
    have h1 : (pc.takeUntil t₁ ht1).length = D.depthFrom r t₁ := by rw [← hpt1]; rfl
    have h2 : (pc.takeUntil t₂ ht2).length = D.depthFrom r t₂ := by rw [← hpt2]; rfl
    omega
  exact hne (walk_takeUntil_eq_of_length_eq pc ht1 ht2 hlen_eq)

private lemma sum_card_children_le {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) (r : Fin D.numBags) (S : Finset (Fin D.numBags)) :
    ∑ t ∈ S, (D.children r t).card ≤ D.numBags := by
  classical
  have hdisj : (S : Set (Fin D.numBags)).PairwiseDisjoint (D.children r) :=
    fun t₁ _ t₂ _ hne => children_disjoint_of_ne D r hne
  rw [← Finset.card_biUnion hdisj]
  exact (Finset.card_le_univ _).trans (by simp)

end RootedTreeHelpers

section SeparatorAlgorithm

variable {V : Type*}

private noncomputable def descentStep [DecidableEq V] {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) (r : Fin D.numBags) :
    ℕ → Fin D.numBags → TimeM ℕ (Fin D.numBags)
  | 0, t => pure t
  | fuel + 1, t =>
      let cs := D.children r t
      let stepCost := cs.card * A.card
      let heavy := cs.filter fun c => A.card < 2 * (D.subtreeUnion r c \ D.bag t).card
      match heavy.toList with
      | [] => do
          TimeM.tick stepCost
          pure t
      | c :: _ => do
          TimeM.tick stepCost
          descentStep D r fuel c

/-- Constructive `Cslib.Algorithms.Lean.TimeM ℕ` algorithm finding a half-balanced separator bag
of `(H, A)` from a tree decomposition `D` in `O(D.numBags * |A|)` (hence `O(|A|²)` for reduced
decompositions) operations. -/
noncomputable def findSeparatorBagTimeM [DecidableEq V] {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) : TimeM ℕ (Fin D.numBags) :=
  let r : Fin D.numBags := ⟨0, D.numBags_pos⟩
  do
    TimeM.tick (2 * D.numBags * A.card + 1)
    descentStep D r D.numBags r

private lemma descentStep_spec [DecidableEq V] {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) (r : Fin D.numBags) :
    ∀ (fuel : ℕ) (t : Fin D.numBags),
      D.depthFrom r t + fuel ≥ D.numBags →
      2 * (A \ D.subtreeUnion r t).card ≤ A.card →
      let res := descentStep D r fuel t
      2 * (A \ D.subtreeUnion r res.ret).card ≤ A.card ∧
      (∀ c ∈ D.children r res.ret, 2 * (D.subtreeUnion r c \ D.bag res.ret).card ≤ A.card) ∧
      res.time ≤ (∑ s ∈ D.descendants r t, (D.children r s).card) * A.card := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro t hfuel _
    have := depthFrom_lt_numBags D r t
    omega
  | succ fuel ih =>
    intro t hfuel hinv
    dsimp only [descentStep]
    let cs := D.children r t
    let heavy := cs.filter fun c => A.card < 2 * (D.subtreeUnion r c \ D.bag t).card
    cases hlist : heavy.toList with
    | nil =>
      refine ⟨hinv, ?_, ?_⟩
      · intro c hc
        by_contra hgt
        push Not at hgt
        have hmem : c ∈ heavy := Finset.mem_filter.mpr ⟨hc, hgt⟩
        have hmemL : c ∈ heavy.toList := Finset.mem_toList.mpr hmem
        rw [hlist] at hmemL
        simp at hmemL
      · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        apply Nat.mul_le_mul_right
        have ht_mem : t ∈ D.descendants r t :=
          (mem_descendants_iff D r t t).mpr (Walk.end_mem_support _)
        exact Finset.single_le_sum (f := fun s => (D.children r s).card)
          (fun _ _ => Nat.zero_le _) ht_mem
    | cons c _ =>
      have hc_mem : c ∈ heavy := Finset.mem_toList.mp (by rw [hlist]; simp)
      have hc_child : c ∈ D.children r t := (Finset.mem_filter.mp hc_mem).1
      have hc_heavy : A.card < 2 * (D.subtreeUnion r c \ D.bag t).card :=
        (Finset.mem_filter.mp hc_mem).2
      have hdep_c : D.depthFrom r c = D.depthFrom r t + 1 :=
        (Finset.mem_filter.mp hc_child).2.2
      have hinv_c : 2 * (A \ D.subtreeUnion r c).card ≤ A.card := by
        have h1 : (D.subtreeUnion r c \ D.bag t).card ≤ (D.subtreeUnion r c).card :=
          Finset.card_le_card Finset.sdiff_subset
        have h2 : (A \ D.subtreeUnion r c).card + (D.subtreeUnion r c).card = A.card :=
          Finset.card_sdiff_add_card_eq_card (subtreeUnion_subset D r c)
        omega
      have hIH := ih c (by omega) hinv_c
      refine ⟨hIH.1, hIH.2.1, ?_⟩
      simp only [TimeM.time_bind, TimeM.time_tick]
      have htc : D.isDescendant r t c := child_isDescendant_step D hc_child
      have hsub_desc : D.descendants r c ⊆ (D.descendants r t).erase t := by
        intro s hs
        rw [mem_descendants_iff] at hs
        have hne : s ≠ t := by
          intro hst
          subst hst
          have hpt := uniquePath_isPath D.isTree r s
          have h1 : (D.isTree.existsUnique_path r c).choose =
              (D.isTree.existsUnique_path r s).choose.takeUntil c hs :=
            (uniquePath_eq D.isTree (hpt.takeUntil hs)).symm
          have hle : D.depthFrom r c ≤ D.depthFrom r s := by
            change (D.isTree.existsUnique_path r c).choose.length ≤ _
            rw [h1]
            exact Walk.length_takeUntil_le_length _ _
          omega
        exact Finset.mem_erase.mpr ⟨hne, (mem_descendants_iff D r t s).mpr
          (isDescendant_trans D htc hs)⟩
      have hsum_le : (D.children r t).card +
          ∑ s ∈ D.descendants r c, (D.children r s).card ≤
          ∑ s ∈ D.descendants r t, (D.children r s).card := by
        have ht_mem : t ∈ D.descendants r t :=
          (mem_descendants_iff D r t t).mpr (Walk.end_mem_support _)
        calc (D.children r t).card + ∑ s ∈ D.descendants r c, (D.children r s).card
            ≤ (D.children r t).card + ∑ s ∈ (D.descendants r t).erase t, (D.children r s).card :=
              Nat.add_le_add_left (Finset.sum_le_sum_of_subset hsub_desc) _
          _ = ∑ s ∈ D.descendants r t, (D.children r s).card :=
              Finset.add_sum_erase (D.descendants r t) (fun s => (D.children r s).card) ht_mem
      calc (D.children r t).card * A.card + (descentStep D r fuel c).time
          ≤ (D.children r t).card * A.card +
              (∑ s ∈ D.descendants r c, (D.children r s).card) * A.card :=
            Nat.add_le_add_left hIH.2.2 _
        _ = ((D.children r t).card +
              ∑ s ∈ D.descendants r c, (D.children r s).card) * A.card := by ring
        _ ≤ (∑ s ∈ D.descendants r t, (D.children r s).card) * A.card :=
            Nat.mul_le_mul_right _ hsum_le

/-- **Proposition 2 (constructive `O(|V|²)` separator finder)**
(`prop:tree-width-implies-separator`): `findSeparatorBagTimeM D` returns a bag `t` of `D` such
that `D.bag t` has size at most `p + 1`, is a half-balanced separator of `H.induce (A : Set V)`,
and runs in at most `3 * D.numBags * A.card + 1` steps. -/
theorem findSeparatorBagTimeM_spec [DecidableEq V] {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) :
    let res := findSeparatorBagTimeM D
    (D.bag res.ret).card ≤ p + 1 ∧
    IsHalfBalancedSeparator (H.induce (A : Set V)) {x : A | x.1 ∈ D.bag res.ret} ∧
    res.time ≤ 3 * D.numBags * A.card + 1 := by
  let r : Fin D.numBags := ⟨0, D.numBags_pos⟩
  have hinv0 : 2 * (A \ D.subtreeUnion r r).card ≤ A.card := by
    rw [subtreeUnion_root]; simp
  have hspec := descentStep_spec D r D.numBags r (by omega) hinv0
  set t := (descentStep D r D.numBags r).ret
  have hret : (findSeparatorBagTimeM D).ret = t := by
    simp [findSeparatorBagTimeM, t, r]
  refine ⟨?_, ?_, ?_⟩
  · rw [hret]; exact D.bag_card_le t
  · rw [hret]
    intro C
    obtain ⟨⟨x₀, hx₀not⟩, hx₀C⟩ := C.nonempty_supp
    obtain ⟨s₀, hs₀⟩ := D.vertex_cov x₀.1 x₀.2
    have hs₀_ne : s₀ ≠ t := fun h => hx₀not (h ▸ hs₀)
    have hconst : ∀ (P : Fin D.numBags → Prop),
        (∀ a b : Fin D.numBags, D.tree.Adj a b → a ≠ t → b ≠ t → (P a ↔ P b)) →
        ∀ (x : {y : A // y.1 ∉ D.bag t}), x ∈ C.supp →
          ∀ s : Fin D.numBags, x.1.1 ∈ D.bag s → (P s ↔ P s₀) := by
      intro P hP
      have hfiber_walk : ∀ {v : V}, v ∉ D.bag t →
          ∀ {a b : {s : Fin D.numBags // v ∈ D.bag s}},
            (D.tree.induce {s : Fin D.numBags | v ∈ D.bag s}).Walk a b → (P a.1 ↔ P b.1) := by
        intro v hvt a b q
        induction q with
        | nil => exact Iff.rfl
        | @cons a₁ b₁ _ hab _ ih =>
          have ha : a₁.1 ≠ t := fun h => hvt (h ▸ a₁.2)
          have hb : b₁.1 ≠ t := fun h => hvt (h ▸ b₁.2)
          exact (hP a₁.1 b₁.1 hab ha hb).trans ih
      have hfiber : ∀ {v : V}, v ∈ A → v ∉ D.bag t →
          ∀ {s₁ s₂ : Fin D.numBags}, v ∈ D.bag s₁ → v ∈ D.bag s₂ → (P s₁ ↔ P s₂) := by
        intro v hvA hvt s₁ s₂ hs₁ hs₂
        obtain ⟨q⟩ := D.fiber_preconnected v hvA ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
        exact hfiber_walk hvt q
      have hgraph_walk : ∀ {x y : {z : A // z.1 ∉ D.bag t}},
          ((H.induce (A : Set V)).induce {z : A | z.1 ∉ D.bag t}).Walk x y →
          ∀ sx sy : Fin D.numBags, x.1.1 ∈ D.bag sx → y.1.1 ∈ D.bag sy → (P sx ↔ P sy) := by
        intro x y q
        induction q with
        | @nil u =>
          intro sx sy hsx hsy
          exact hfiber u.1.2 u.2 hsx hsy
        | @cons a _ _ hab _ ih =>
          intro sx sy hsx hsy
          obtain ⟨sb, hsb_a, hsb_b⟩ := D.edge_cov hab
          exact (hfiber a.1.2 a.2 hsx hsb_a).trans (ih sb sy hsb_b hsy)
      intro x hxC s hs
      have hreach : ((H.induce (A : Set V)).induce {z : A | z.1 ∉ D.bag t}).Reachable
          x ⟨x₀, hx₀not⟩ := by
        rw [ConnectedComponent.mem_supp_iff] at hx₀C hxC
        exact ConnectedComponent.eq.mp (hxC.trans hx₀C.symm)
      obtain ⟨q⟩ := hreach
      exact hgraph_walk q s s₀ hs hs₀
    have hcard_le_of_subset : ∀ (U : Finset V),
        (∀ x : {y : A // y.1 ∉ D.bag t}, x ∈ C.supp → x.1.1 ∈ U) →
        C.supp.ncard ≤ U.card := by
      intro U hU
      let g : {y : A // y.1 ∉ D.bag t} → V := fun x => x.1.1
      have hginj : Function.Injective g := fun _ _ h => Subtype.ext (Subtype.ext h)
      have h1 : C.supp.ncard = (g '' C.supp).ncard :=
        (Set.ncard_image_of_injective C.supp hginj).symm
      rw [h1]
      have hsub : g '' C.supp ⊆ (U : Set V) := by
        rintro v ⟨x, hx, rfl⟩; exact hU x hx
      calc (g '' C.supp).ncard
          ≤ (U : Set V).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet U)
        _ = U.card := Set.ncard_coe_finset U
    have hcard_A : Nat.card (A : Set V) = A.card := by simp
    rw [hcard_A]
    by_cases hdesc : D.isDescendant r t s₀
    · obtain ⟨c, hc_child, hc_desc⟩ := exists_child_of_isDescendant_ne D r t s₀ hdesc hs₀_ne
      have hC_sub : C.supp.ncard ≤ (D.subtreeUnion r c \ D.bag t).card := by
        refine hcard_le_of_subset (D.subtreeUnion r c \ D.bag t) fun x hx => ?_
        obtain ⟨s, hs⟩ := D.vertex_cov x.1.1 x.1.2
        have hsc : D.isDescendant r c s :=
          (hconst (fun s => D.isDescendant r c s)
            (isDescendant_child_adj_iff D r t c hc_child) x hx s hs).mpr hc_desc
        refine Finset.mem_sdiff.mpr ⟨?_, x.2⟩
        unfold TreeDecompOn.subtreeUnion
        rw [Finset.mem_biUnion]
        exact ⟨s, Finset.mem_univ s, by simp [hsc, hs]⟩
      have hbound : 2 * (D.subtreeUnion r c \ D.bag t).card ≤ A.card := hspec.2.1 c hc_child
      omega
    · have hC_sub : C.supp.ncard ≤ (A \ D.subtreeUnion r t).card := by
        refine hcard_le_of_subset (A \ D.subtreeUnion r t) fun x hx => ?_
        refine Finset.mem_sdiff.mpr ⟨x.1.2, fun hmem => ?_⟩
        unfold TreeDecompOn.subtreeUnion at hmem
        rw [Finset.mem_biUnion] at hmem
        obtain ⟨s, _, hs⟩ := hmem
        split_ifs at hs with hst
        · exact hdesc ((hconst (fun s => D.isDescendant r t s)
            (isDescendant_adj_iff D r t) x hx s hs).mp hst)
        · simp at hs
      have hbound : 2 * (A \ D.subtreeUnion r t).card ≤ A.card := hspec.1
      omega
  · have htime : (findSeparatorBagTimeM D).time =
        (2 * D.numBags * A.card + 1) + (descentStep D r D.numBags r).time := by
      simp [findSeparatorBagTimeM, r]
    rw [htime]
    have h1 := hspec.2.2
    have h2 := sum_card_children_le D r (D.descendants r r)
    have h3 : (∑ s ∈ D.descendants r r, (D.children r s).card) * A.card ≤ D.numBags * A.card :=
      Nat.mul_le_mul_right _ h2
    have hmul : 2 * D.numBags * A.card + D.numBags * A.card = 3 * D.numBags * A.card := by ring
    omega

/-- Quadratic time bound `≤ 3 * |A|² + 1` for `findSeparatorBagTimeM` on any reduced tree
decomposition of a nonempty vertex set `A`. -/
theorem findSeparatorBagTimeM_time_le_sq [DecidableEq V] {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) (hred : D.IsReduced) (hAne : A.Nonempty) :
    (findSeparatorBagTimeM D).time ≤ 3 * A.card ^ 2 + 1 := by
  have h1 := (findSeparatorBagTimeM_spec D).2.2
  have h2 := hred.numBags_le_card hAne
  have h3 : 3 * D.numBags * A.card ≤ 3 * (A.card * A.card) := by
    have := Nat.mul_le_mul_right A.card (Nat.mul_le_mul_left 3 h2)
    simpa [Nat.mul_assoc] using this
  have hsq : A.card ^ 2 = A.card * A.card := sq A.card
  omega

/-- **Proposition 2 (existence)** (`prop:tree-width-implies-separator`): Any finite graph `G` of
tree-width at most `p` admits a separator `S` of cardinality at most `p + 1` such that every
connected component of `G - S` has at most `|V| / 2` vertices. -/
theorem treewidth_implies_separator [Finite V] (G : SimpleGraph V) {p : ℕ}
    (hp : G.treewidth ≤ p) :
    ∃ S : Finset V, S.card ≤ p + 1 ∧ IsHalfBalancedSeparator G (S : Set V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨n, T, X, hTD⟩ := SimpleGraph.treewidth_le_iff.mp hp
  let D : TreeDecompOn G Finset.univ p := TreeDecompOn.ofIsTreeDecompositionOfWidthLe hTD
  have hspec := findSeparatorBagTimeM_spec D
  let S : Finset V := D.bag (findSeparatorBagTimeM D).ret
  refine ⟨S, hspec.1, fun C => ?_⟩
  let e : (G.induce (S : Set V)ᶜ) ≃g
      ((G.induce (Finset.univ : Finset V)).induce {x : (Finset.univ : Finset V) | x.1 ∈ S}ᶜ) :=
    { toFun := fun x => ⟨⟨x.1, Finset.mem_univ _⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  let C' := C.map e.toHom
  have hcard_eq : C.supp.ncard = C'.supp.ncard := by
    have h1 : C'.supp = e '' C.supp := by
      ext y
      simp only [ConnectedComponent.mem_supp_iff, Set.mem_image, C']
      constructor
      · intro hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        have hmap := congrArg (ConnectedComponent.map e.symm.toHom) hy
        rw [ConnectedComponent.map_mk, ConnectedComponent.map_comp] at hmap
        have hid : e.symm.toHom.comp e.toHom = Hom.id := by
          ext z; rfl
        rw [hid, ConnectedComponent.map_id] at hmap
        exact hmap
      · rintro ⟨x, hx, rfl⟩
        rw [← hx, ConnectedComponent.map_mk]
        rfl
    rw [h1, Set.ncard_image_of_injective _ e.injective]
  have hbound := hspec.2.1 C'
  have hcard_univ : Nat.card ((Finset.univ : Finset V) : Set V) = Nat.card V := by simp
  rw [hcard_eq, ← hcard_univ]
  exact hbound

end SeparatorAlgorithm

end Papers.arxiv_2306_05916
