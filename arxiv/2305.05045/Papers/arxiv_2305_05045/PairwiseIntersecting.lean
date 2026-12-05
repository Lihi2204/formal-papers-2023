module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H.A. Kierstead, E.R. Ren, "Improved upper
   bounds on longest-path and maximal-subdivision transversals", arXiv:2305.05045,
   https://arxiv.org/abs/2305.05045, DOI: https://doi.org/10.1016/j.disc.2023.113514. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_05045/README.md.
-/

public import Papers.arxiv_2305_05045.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_05045.CycleLemmas
import Papers.arxiv_2305_05045.Surgery

/-!
# Connectivity Bound for Non-Pairwise-Intersecting Maximum Subdivisions

This module formalizes the vertex-connectivity upper bound when the family of maximum
`M`-subdivisions in a finite graph `G` is not pairwise intersecting, together with the
counterexample showing that the assumption `E(M).Nonempty` cannot be omitted.

## Main declarations

* `Papers.arxiv_2305_05045.proposition_pairwiseIntersecting`: if `M` is a connected multigraph
  with nonempty edge set and `c` bridges, and `maxSubdivisionSet M G` is not pairwise
  intersecting on a finite graph `G`, then `G.vertexConnectivity` is at most
  `E(M).ncard ^ 2 - c * E(M).ncard + c.choose 2`.
* `Papers.arxiv_2305_05045.proposition_pairwiseIntersecting_counterexample_edgeless`: explicit
  witness on `M = Graph.noEdge ({()} : Set Unit) Empty` and `G = ⊤ : SimpleGraph (Fin 2)` showing
  that the connectivity bound fails when `E(M) = ∅`.

## Source correspondence

* `proposition_pairwiseIntersecting`: Section 3 (`prop:I`) of H. A. Kierstead and E. R. Ren,
  *Improved upper bounds on longest-path and maximal-subdivision transversals*, `arXiv:2305.05045`.
-/

public section

open SimpleGraph Graph Set

namespace Papers.arxiv_2305_05045

section WalkAndBridgeHelpers

private lemma isPath_append_of_support_inter_eq {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ z ∈ p.support, z ∈ q.support → z = v) :
    (p.append q).IsPath := by
  rw [SimpleGraph.Walk.isPath_append]
  refine ⟨hp, hq.tail, fun z hzp hzq ↦ ?_⟩
  have hzv := hinter z hzp (List.mem_of_mem_tail hzq)
  subst hzv
  exact hq.start_notMem_tail_support hzq

private lemma two_le_length_of_isPath_ne_toWalk {V : Type*} {G : SimpleGraph V} {u v : V}
    {hadj : G.Adj u v} {p : G.Walk u v} (huv : u ≠ v) (hne : p ≠ hadj.toWalk) :
    2 ≤ p.length := by
  by_contra hlt
  push Not at hlt
  cases p with
  | nil => exact huv rfl
  | @cons _ w _ h rest =>
    cases rest with
    | nil => exact hne rfl
    | cons _ _ => simp at hlt

private lemma walk_isCycle_of_copy {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') (h1 : u = v) (h2 : u' = v')
    (hc : (p.copy rfl h1.symm).IsCycle) :
    ((p.copy hu hv).copy rfl h2.symm).IsCycle := by
  subst hu hv
  exact hc

private lemma edgeWalk_support_congr {W F V : Type*} {M : Graph W F} {G : SimpleGraph V}
    {Q : G.Subgraph} (w : SubdivisionWitness M G Q) {e₁ e₂ : F} (h : e₁ = e₂)
    (h₁ : e₁ ∈ E(M)) (h₂ : e₂ ∈ E(M)) :
    (w.edgeWalk e₁ h₁).support = (w.edgeWalk e₂ h₂).support := by
  subst h
  rfl

private lemma orientedEdgeWalk {W F V : Type*} {M : Graph W F} {G : SimpleGraph V} {Q : G.Subgraph}
    (w : SubdivisionWitness M G Q) {e : F} (he : e ∈ E(M)) {x y : W}
    (hlink : M.IsLink e x y) (hxy : x ≠ y) :
    ∃ p : G.Walk (w.branch x) (w.branch y),
      p.IsPath ∧ p.length = (w.edgeWalk e he).length ∧
        ∀ z, z ∈ p.support ↔ z ∈ (w.edgeWalk e he).support := by
  have hne : (w.ep e).1 ≠ (w.ep e).2 := by
    intro heq
    rcases hlink.eq_and_eq_or_eq_and_eq (w.ep_isLink e he) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hxy ((h1.trans heq).trans h2.symm)
    · exact hxy ((h1.trans heq.symm).trans h2.symm)
  have hp : (w.edgeWalk e he).IsPath := (w.edgeWalk_isPath_or_isCycle e he).1 hne
  rcases hlink.eq_and_eq_or_eq_and_eq (w.ep_isLink e he) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨(w.edgeWalk e he).copy (congrArg w.branch h1.symm) (congrArg w.branch h2.symm),
      by simpa using hp, by simp, fun z ↦ by simp⟩
  · refine ⟨(w.edgeWalk e he).reverse.copy (congrArg w.branch h1.symm)
      (congrArg w.branch h2.symm), by simpa using hp.reverse, by simp,
      fun z ↦ by simp [SimpleGraph.Walk.support_reverse]⟩

private lemma walk_between_branches_in_deleteEdges {W F V : Type*} {M : Graph W F}
    {G : SimpleGraph V} {Q : G.Subgraph} (w : SubdivisionWitness M G Q) {e : F} {y : W} :
    ∀ {a b : W}, (M.deleteEdges {e}).Walk a b → (M.deleteEdges {e}).Reachable y a →
      ∃ p : G.Walk (w.branch a) (w.branch b),
        ∀ z ∈ p.support, z = w.branch a ∨
          ∃ (f : F) (hf : f ∈ E(M)), f ≠ e ∧ (M.deleteEdges {e}).Reachable y (w.ep f).1 ∧
            z ∈ (w.edgeWalk f hf).support
  | a, _, .nil, _ => ⟨.nil, fun z hz ↦ Or.inl (by simpa using hz)⟩
  | a, b, .cons f hfc m', ha => by
    have hfc_M : M.IsLink f a _ := ((Graph.deleteEdges_isLink M {e} f a _).mp hfc).1
    have hfe : f ≠ e := ((Graph.deleteEdges_isLink M {e} f a _).mp hfc).2
    have hf : f ∈ E(M) := hfc_M.edge_mem
    have hc : (M.deleteEdges {e}).Reachable y _ := ha.trans hfc.reachable
    obtain ⟨p₂, hp₂⟩ := walk_between_branches_in_deleteEdges w m' hc
    rcases hfc_M.eq_and_eq_or_eq_and_eq (w.ep_isLink f hf) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hfV2 : (M.deleteEdges {e}).Reachable y (w.ep f).1 := h1 ▸ ha
      let p₁ : G.Walk (w.branch a) (w.branch _) :=
        (w.edgeWalk f hf).copy (congrArg w.branch h1.symm) (congrArg w.branch h2.symm)
      refine ⟨p₁.append p₂, fun z hz ↦ ?_⟩
      rw [SimpleGraph.Walk.mem_support_append_iff] at hz
      rcases hz with hz₁ | hz₂
      · exact Or.inr ⟨f, hf, hfe, hfV2, by simpa [p₁] using hz₁⟩
      · rcases hp₂ z hz₂ with rfl | hrest
        · exact Or.inr ⟨f, hf, hfe, hfV2, by rw [h2]; exact SimpleGraph.Walk.end_mem_support _⟩
        · exact Or.inr hrest
    · have hfV2 : (M.deleteEdges {e}).Reachable y (w.ep f).1 := h2 ▸ hc
      let p₁ : G.Walk (w.branch a) (w.branch _) :=
        (w.edgeWalk f hf).reverse.copy (congrArg w.branch h1.symm) (congrArg w.branch h2.symm)
      refine ⟨p₁.append p₂, fun z hz ↦ ?_⟩
      rw [SimpleGraph.Walk.mem_support_append_iff] at hz
      rcases hz with hz₁ | hz₂
      · exact Or.inr ⟨f, hf, hfe, hfV2, by simpa [p₁, SimpleGraph.Walk.support_reverse] using hz₁⟩
      · rcases hp₂ z hz₂ with rfl | hrest
        · exact Or.inr ⟨f, hf, hfe, hfV2, by rw [h2]; exact SimpleGraph.Walk.start_mem_support _⟩
        · exact Or.inr hrest

private lemma not_verts_subset_separator {W F V : Type*} [Finite V] {M : Graph W F}
    {G : SimpleGraph V} (hE : E(M).Nonempty) {Q : G.Subgraph}
    (hQ : Q ∈ maxSubdivisionSet M G) {t : ℕ} (hconn : G.IsVertexConnected (t + 1))
    (hQ_le : Q.verts.ncard ≤ t) : False := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨w⟩ := hQ.1
  obtain ⟨e₀, he₀⟩ := hE
  have hne_edges : (w.edgeWalk e₀ he₀).edges ≠ [] := by
    intro hnil
    have h0 := (w.edgeWalk e₀ he₀).length_edges
    simp [hnil] at h0
    have hpos := w.edgeWalk_length_pos he₀
    omega
  obtain ⟨ed, hed⟩ := List.exists_mem_of_ne_nil _ hne_edges
  induction ed using Sym2.ind with
  | _ u v =>
    have huv_mem : s(u, v) ∈ (w.edgeWalk e₀ he₀).toSubgraph.edgeSet := by
      rw [SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.mem_edgeSet]
      exact hed
    have huv_adj : G.Adj u v := (w.edgeWalk e₀ he₀).adj_of_mem_edges hed
    have huv_ne : u ≠ v := huv_adj.ne
    have huQ : u ∈ Q.verts :=
      w.edgeWalk_support_subset he₀ ((w.edgeWalk e₀ he₀).fst_mem_support_of_mem_edges hed)
    have hvQ : v ∈ Q.verts :=
      w.edgeWalk_support_subset he₀ ((w.edgeWalk e₀ he₀).snd_mem_support_of_mem_edges hed)
    let Q_V : Finset V := (Set.toFinite Q.verts).toFinset
    have hQ_V_card : Q_V.card = Q.verts.ncard := by
      rw [← Set.ncard_coe_finset]
      simp [Q_V]
    have huQV : u ∈ Q_V := by simpa [Q_V] using huQ
    have hvQV : v ∈ Q_V := by simpa [Q_V] using hvQ
    let D : Finset V := Q_V \ {u, v}
    have hsub_uv : {u, v} ⊆ Q_V := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hD_add : D.card + ({u, v} : Finset V).card = Q_V.card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hsub_uv]
    have huv_card : ({u, v} : Finset V).card = 2 := Finset.card_pair huv_ne
    have hD_card : D.card + 2 ≤ t := by omega
    have hcard_V : t + 1 < Nat.card V := hconn.add_one_le_natCard
    obtain ⟨P, hP_inj, hP_path, hP_disj⟩ :=
      (SimpleGraph.isVertexConnected_iff_forall_exists_paths hcard_V).mp hconn u v huv_ne
    let bad₁ : Finset (Fin (t + 1)) := Finset.univ.filter fun i ↦ P i = huv_adj.toWalk
    let bad₂ : Finset (Fin (t + 1)) :=
      Finset.univ.filter fun i ↦ ∃ d ∈ D, d ∈ (P i).support
    have hbad₁ : bad₁.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
      rw [Finset.mem_filter] at hi hj
      exact hP_inj (hi.2.trans hj.2.symm)
    let pickD (i : Fin (t + 1)) : V :=
      if h : ∃ d ∈ D, d ∈ (P i).support then h.choose else u
    have hbad₂ : bad₂.card ≤ D.card := by
      refine Finset.card_le_card_of_injOn pickD ?_ ?_
      · intro i hi
        rw [Finset.coe_filter] at hi
        simpa [pickD, hi.2] using hi.2.choose_spec.1
      · intro i hi j hj heq
        rw [Finset.coe_filter] at hi hj
        have hi' : pickD i ∈ D ∧ pickD i ∈ (P i).support := by
          simpa [pickD, hi.2] using hi.2.choose_spec
        have hj' : pickD j ∈ D ∧ pickD j ∈ (P j).support := by
          simpa [pickD, hj.2] using hj.2.choose_spec
        by_contra hij
        have hduv := SimpleGraph.Walk.internallyDisjoint_def.mp (hP_disj hij)
          (pickD i) hi'.2 (heq ▸ hj'.2)
        have hnot : pickD i ∉ ({u, v} : Finset V) := (Finset.mem_sdiff.mp hi'.1).2
        rcases hduv with h | h <;> simp [h] at hnot
    have hlt_univ : (bad₁ ∪ bad₂).card < (Finset.univ : Finset (Fin (t + 1))).card := by
      calc
        (bad₁ ∪ bad₂).card ≤ bad₁.card + bad₂.card := Finset.card_union_le bad₁ bad₂
        _ ≤ 1 + D.card := Nat.add_le_add hbad₁ hbad₂
        _ < t + 1 := by omega
        _ = (Finset.univ : Finset (Fin (t + 1))).card := by simp
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    rw [Finset.mem_union, not_or] at hi₀
    have hi₀_ne : P i₀ ≠ huv_adj.toWalk := fun h ↦
      hi₀.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hlen2 : 2 ≤ (P i₀).length := two_le_length_of_isPath_ne_toWalk huv_ne hi₀_ne
    have havoid : ∀ z ∈ (P i₀).support, z ≠ u → z ≠ v → z ∉ Q.verts := by
      intro z hz hzu hzv hzQ
      exact hi₀.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z,
        Finset.mem_sdiff.mpr ⟨by simpa [Q_V] using hzQ, by simp [hzu, hzv]⟩, hz⟩)
    obtain ⟨Q', hQ', hlt⟩ := w.exists_replaceable_edge he₀ huv_mem (hP_path i₀) havoid hlen2
    have hle := hQ.2 Q' hQ'
    omega

end WalkAndBridgeHelpers

section BridgeElimination

private lemma bridgeSwitchWitness {W F V : Type*} {M : Graph W F} {G : SimpleGraph V}
    {Q R : G.Subgraph} (hM : M.Connected) (wQ : SubdivisionWitness M G Q)
    (wR : SubdivisionWitness M G R) (hdisj : Disjoint Q.verts R.verts)
    {e : F} (he : e ∈ E(M)) (he_bridge : M.IsBridge e) {x y : W} (hlink : M.IsLink e x y)
    (p_e : G.Walk (wQ.branch x) (wR.branch y)) (hp_path : p_e.IsPath)
    (hconds :
      (∀ w ∈ {w | (M.deleteEdges {e}).Reachable x w}, wQ.branch w ∈ p_e.support → w = x) ∧
      (∀ w ∈ {w | (M.deleteEdges {e}).Reachable y w}, wR.branch w ∈ p_e.support → w = y) ∧
      (∀ (f : F) (hf : f ∈ E(M)), f ≠ e →
        (M.deleteEdges {e}).Reachable x (wQ.ep f).1 →
        ∀ z ∈ p_e.support, z ∈ (wQ.edgeWalk f hf).support → z = wQ.branch x) ∧
      (∀ (f : F) (hf : f ∈ E(M)), f ≠ e →
        (M.deleteEdges {e}).Reachable y (wR.ep f).1 →
        ∀ z ∈ p_e.support, z ∈ (wR.edgeWalk f hf).support → z = wR.branch y)) :
    ∃ (Q' : G.Subgraph) (w' : SubdivisionWitness M G Q'),
      (w'.edgeWalk e he).length = p_e.length ∧
      (∀ (f : F) (hf : f ∈ E(M)), f ≠ e → (M.deleteEdges {e}).Reachable x (wQ.ep f).1 →
        (w'.edgeWalk f hf).length = (wQ.edgeWalk f hf).length) ∧
      (∀ (f : F) (hf : f ∈ E(M)), f ≠ e → ¬(M.deleteEdges {e}).Reachable x (wQ.ep f).1 →
        (w'.edgeWalk f hf).length = (wR.edgeWalk f hf).length) := by
  classical
  obtain ⟨hp_branch₁, hp_branch₂, hp_supp₁, hp_supp₂⟩ := hconds
  let V₁ : Set W := {w | (M.deleteEdges {e}).Reachable x w}
  let V₂ : Set W := {w | (M.deleteEdges {e}).Reachable y w}
  have hxV₁ : x ∈ V₁ := Graph.Reachable.refl (by simpa using hlink.left_mem)
  have hyV₂ : y ∈ V₂ := Graph.Reachable.refl (by simpa using hlink.right_mem)
  have hV_disj : Disjoint V₁ V₂ := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    exact he_bridge.not_reachable_deleteEdges hlink (hw1.trans hw2.symm)
  have hy_not_V₁ : y ∉ V₁ := Set.disjoint_right.mp hV_disj hyV₂
  have hxy : x ≠ y := fun h ↦ hy_not_V₁ (h ▸ hxV₁)
  have hV_cover : ∀ w ∈ V(M), w ∈ V₁ ∨ w ∈ V₂ := fun w hw ↦
    hlink.reachable_iff_reachable_deleteEdges_or.mp (hM.reachable hlink.left_mem hw)
  have hV_link : ∀ {f : F} {u v : W}, f ≠ e → M.IsLink f u v →
      (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂) := by
    intro f u v hfe hlf
    have huv_del : (M.deleteEdges {e}).Reachable u v :=
      Graph.IsLink.reachable ((Graph.deleteEdges_isLink M {e} f u v).mpr ⟨hlf, hfe⟩)
    rcases hV_cover u hlf.left_mem with hu1 | hu2
    · exact Or.inl ⟨hu1, hu1.trans huv_del⟩
    · exact Or.inr ⟨hu2, hu2.trans huv_del⟩
  have hV₁_eq_R : ∀ {f : F} (hf : f ∈ E(M)), f ≠ e →
      ((wQ.ep f).1 ∈ V₁ ↔ (wR.ep f).1 ∈ V₁) := by
    intro f hf hfe
    rcases hV_link hfe (wQ.ep_isLink f hf) with ⟨hQ1, hQ2⟩ | ⟨hQ1, hQ2⟩
    · have hR1 : (wR.ep f).1 ∈ V₁ := by
        rcases (wQ.ep_isLink f hf).eq_and_eq_or_eq_and_eq (wR.ep_isLink f hf) with
          ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1 ▸ hQ1
        · exact h2 ▸ hQ2
      exact ⟨fun _ ↦ hR1, fun _ ↦ hQ1⟩
    · have hQ1_not : (wQ.ep f).1 ∉ V₁ := Set.disjoint_right.mp hV_disj hQ1
      have hR1_not : (wR.ep f).1 ∉ V₁ := by
        rcases (wQ.ep_isLink f hf).eq_and_eq_or_eq_and_eq (wR.ep_isLink f hf) with
          ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1 ▸ hQ1_not
        · exact h2 ▸ Set.disjoint_right.mp hV_disj hQ2
      exact ⟨fun h ↦ (hQ1_not h).elim, fun h ↦ (hR1_not h).elim⟩
  have hV₁_snd : ∀ {f : F} {ep : W × W}, f ≠ e → M.IsLink f ep.1 ep.2 →
      (ep.1 ∈ V₁ ↔ ep.2 ∈ V₁) := fun hfe hlf ↦ by
    rcases hV_link hfe hlf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · exact ⟨fun h ↦ (Set.disjoint_right.mp hV_disj h1 h).elim,
        fun h ↦ (Set.disjoint_right.mp hV_disj h2 h).elim⟩
  let br : W → V := fun w ↦ if w ∈ V₁ then wQ.branch w else wR.branch w
  have hbr_V₁ : ∀ {w : W}, w ∈ V₁ → br w = wQ.branch w := fun hw ↦ by simp [br, hw]
  have hbr_not_V₁ : ∀ {w : W}, w ∉ V₁ → br w = wR.branch w := fun hw ↦ by simp [br, hw]
  let ep' : F → W × W := fun f ↦
    if f = e then (x, y) else if (wQ.ep f).1 ∈ V₁ then wQ.ep f else wR.ep f
  let edgeWalk' : ∀ (f : F), f ∈ E(M) → G.Walk (br (ep' f).1) (br (ep' f).2) :=
    fun f hf ↦
      if hfe : f = e then
        p_e.copy (by simp [ep', hfe, hbr_V₁ hxV₁]) (by simp [ep', hfe, hbr_not_V₁ hy_not_V₁])
      else if hV : (wQ.ep f).1 ∈ V₁ then
        (wQ.edgeWalk f hf).copy
          (by simp [ep', hfe, hV, hbr_V₁ hV])
          (by simp [ep', hfe, hV, hbr_V₁ ((hV₁_snd hfe (wQ.ep_isLink f hf)).mp hV)])
      else
        (wR.edgeWalk f hf).copy
          (by have hR1 : (wR.ep f).1 ∉ V₁ := by rwa [← hV₁_eq_R hf hfe]
              simp [ep', hfe, hV, hbr_not_V₁ hR1])
          (by have hR1 : (wR.ep f).1 ∉ V₁ := by rwa [← hV₁_eq_R hf hfe]
              have hR2 : (wR.ep f).2 ∉ V₁ := by
                rwa [← hV₁_snd hfe (wR.ep_isLink f hf)]
              simp [ep', hfe, hV, hbr_not_V₁ hR2])
  let Q' : G.Subgraph :=
    (⨆ w : V(M), G.singletonSubgraph (br w.1)) ⊔ ⨆ f : E(M), (edgeWalk' f.1 f.2).toSubgraph
  have hsupp_e : ∀ z, z ∈ (edgeWalk' e he).support ↔ z ∈ p_e.support := fun z ↦ by
    simp [edgeWalk']
  have hsupp_V₁ : ∀ {f : F} (hf : f ∈ E(M)) (hfe : f ≠ e) (hV : (wQ.ep f).1 ∈ V₁) (z : V),
      z ∈ (edgeWalk' f hf).support ↔ z ∈ (wQ.edgeWalk f hf).support := fun hf hfe hV z ↦ by
    simp [edgeWalk', hfe, hV]
  have hsupp_V₂ : ∀ {f : F} (hf : f ∈ E(M)) (hfe : f ≠ e) (hV : (wQ.ep f).1 ∉ V₁) (z : V),
      z ∈ (edgeWalk' f hf).support ↔ z ∈ (wR.edgeWalk f hf).support := fun hf hfe hV z ↦ by
    simp [edgeWalk', hfe, hV]
  have hint_e_other : ∀ {f₀ f₂ : F} (hf₀ : f₀ ∈ E(M)) (hf₂ : f₂ ∈ E(M)), f₀ = e → f₂ ≠ e →
      ∀ z ∈ (edgeWalk' f₀ hf₀).support, z ∈ (edgeWalk' f₂ hf₂).support →
        (z = br (ep' f₀).1 ∨ z = br (ep' f₀).2) ∧
        (z = br (ep' f₂).1 ∨ z = br (ep' f₂).2) := by
    intro f₀ f₂ hf₀ hf₂ hf₀e hf₂e z hz₁ hz₂
    subst hf₀e
    rw [hsupp_e] at hz₁
    by_cases hV : (wQ.ep f₂).1 ∈ V₁
    · rw [hsupp_V₁ hf₂ hf₂e hV] at hz₂
      have hzx := hp_supp₁ f₂ hf₂ hf₂e hV z hz₁ hz₂
      refine ⟨Or.inl (by simp [ep', hzx, hbr_V₁ hxV₁]), ?_⟩
      rcases wQ.edgeWalk_branch f₂ hf₂ x hlink.left_mem (hzx ▸ hz₂) with h1 | h2
      · left; simp only [ep', hf₂e, ↓reduceIte, hV]; rw [← h1, hzx, hbr_V₁ hxV₁]
      · right; simp only [ep', hf₂e, ↓reduceIte, hV]; rw [← h2, hzx, hbr_V₁ hxV₁]
    · rw [hsupp_V₂ hf₂ hf₂e hV] at hz₂
      have hR1 : (wR.ep f₂).1 ∈ V₂ :=
        (hV_cover _ (wR.ep_fst_mem hf₂)).resolve_left (by rwa [← hV₁_eq_R hf₂ hf₂e])
      have hzy := hp_supp₂ f₂ hf₂ hf₂e hR1 z hz₁ hz₂
      refine ⟨Or.inr (by simp [ep', hzy, hbr_not_V₁ hy_not_V₁]), ?_⟩
      rcases wR.edgeWalk_branch f₂ hf₂ y hlink.right_mem (hzy ▸ hz₂) with h1 | h2
      · left; simp only [ep', hf₂e, ↓reduceIte, hV]; rw [← h1, hzy, hbr_not_V₁ hy_not_V₁]
      · right; simp only [ep', hf₂e, ↓reduceIte, hV]; rw [← h2, hzy, hbr_not_V₁ hy_not_V₁]
  have hedge_e_other : ∀ {f₀ f₂ : F} (hf₀ : f₀ ∈ E(M)) (hf₂ : f₂ ∈ E(M)), f₀ = e → f₂ ≠ e →
      ∀ {u₁ u₂ : V}, u₁ ≠ u₂ →
        u₁ ∈ (edgeWalk' f₀ hf₀).support → u₂ ∈ (edgeWalk' f₀ hf₀).support →
        u₁ ∈ (edgeWalk' f₂ hf₂).support → u₂ ∈ (edgeWalk' f₂ hf₂).support → False := by
    intro f₀ f₂ hf₀ hf₂ hf₀e hf₂e u₁ u₂ hne_u hu₁₁ hu₂₁ hu₁₂ hu₂₂
    subst hf₀e
    rw [hsupp_e] at hu₁₁ hu₂₁
    by_cases hV : (wQ.ep f₂).1 ∈ V₁
    · rw [hsupp_V₁ hf₂ hf₂e hV] at hu₁₂ hu₂₂
      exact hne_u ((hp_supp₁ f₂ hf₂ hf₂e hV u₁ hu₁₁ hu₁₂).trans
        (hp_supp₁ f₂ hf₂ hf₂e hV u₂ hu₂₁ hu₂₂).symm)
    · rw [hsupp_V₂ hf₂ hf₂e hV] at hu₁₂ hu₂₂
      have hR1 : (wR.ep f₂).1 ∈ V₂ :=
        (hV_cover _ (wR.ep_fst_mem hf₂)).resolve_left (by rwa [← hV₁_eq_R hf₂ hf₂e])
      exact hne_u ((hp_supp₂ f₂ hf₂ hf₂e hR1 u₁ hu₁₁ hu₁₂).trans
        (hp_supp₂ f₂ hf₂ hf₂e hR1 u₂ hu₂₁ hu₂₂).symm)
  let hw' : SubdivisionWitness M G Q' :=
    { branch := br
      branch_inj := fun w₁ hw₁ w₂ hw₂ heq ↦ by
        by_cases h1 : w₁ ∈ V₁ <;> by_cases h2 : w₂ ∈ V₁
        · rw [hbr_V₁ h1, hbr_V₁ h2] at heq; exact wQ.branch_inj hw₁ hw₂ heq
        · rw [hbr_V₁ h1, hbr_not_V₁ h2] at heq
          exact (Set.disjoint_left.mp hdisj (wQ.branch_mem w₁ hw₁)
            (heq ▸ wR.branch_mem w₂ hw₂)).elim
        · rw [hbr_not_V₁ h1, hbr_V₁ h2] at heq
          exact (Set.disjoint_left.mp hdisj (heq ▸ wQ.branch_mem w₂ hw₂)
            (wR.branch_mem w₁ hw₁)).elim
        · rw [hbr_not_V₁ h1, hbr_not_V₁ h2] at heq; exact wR.branch_inj hw₁ hw₂ heq
      branch_mem := fun w hw ↦ by
        simp only [Q', Subgraph.verts_sup, Subgraph.verts_iSup, singletonSubgraph_verts,
          Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff]
        exact Or.inl ⟨⟨w, hw⟩, rfl⟩
      ep := ep'
      ep_isLink := fun f hf ↦ by
        by_cases hfe : f = e
        · subst hfe; simpa [ep'] using hlink
        · by_cases hV : (wQ.ep f).1 ∈ V₁
          · simpa [ep', hfe, hV] using wQ.ep_isLink f hf
          · simpa [ep', hfe, hV] using wR.ep_isLink f hf
      edgeWalk := edgeWalk'
      edgeWalk_isPath_or_isCycle := fun f hf ↦ by
        by_cases hfe : f = e
        · subst hfe
          refine ⟨fun _ ↦ by simpa [edgeWalk'] using hp_path, fun h ↦ ?_⟩
          simp only [ep', ↓reduceIte] at h
          exact (hxy h).elim
        · by_cases hV : (wQ.ep f).1 ∈ V₁
          · have hvalid := wQ.edgeWalk_isPath_or_isCycle f hf
            refine ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩
            · have hne' : (wQ.ep f).1 ≠ (wQ.ep f).2 := by simpa [ep', hfe, hV] using hne
              simpa [edgeWalk', hfe, hV] using hvalid.1 hne'
            · have heq' : (wQ.ep f).1 = (wQ.ep f).2 := by simpa [ep', hfe, hV] using heq
              have hb1 : wQ.branch (wQ.ep f).1 = br (ep' f).1 := by
                simp [ep', hfe, hV, hbr_V₁ hV]
              have hb2 : wQ.branch (wQ.ep f).2 = br (ep' f).2 := by
                simp [ep', hfe, hV, hbr_V₁ ((hV₁_snd hfe (wQ.ep_isLink f hf)).mp hV)]
              dsimp [edgeWalk']
              split_ifs
              exact walk_isCycle_of_copy (wQ.edgeWalk f hf) hb1 hb2
                (congrArg wQ.branch heq') (congrArg br heq) (hvalid.2 heq')
          · have hvalid := wR.edgeWalk_isPath_or_isCycle f hf
            refine ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩
            · have hne' : (wR.ep f).1 ≠ (wR.ep f).2 := by simpa [ep', hfe, hV] using hne
              simpa [edgeWalk', hfe, hV] using hvalid.1 hne'
            · have heq' : (wR.ep f).1 = (wR.ep f).2 := by simpa [ep', hfe, hV] using heq
              have hR1 : (wR.ep f).1 ∉ V₁ := by rwa [← hV₁_eq_R hf hfe]
              have hR2 : (wR.ep f).2 ∉ V₁ := by rwa [← hV₁_snd hfe (wR.ep_isLink f hf)]
              have hb1 : wR.branch (wR.ep f).1 = br (ep' f).1 := by
                simp [ep', hfe, hV, hbr_not_V₁ hR1]
              have hb2 : wR.branch (wR.ep f).2 = br (ep' f).2 := by
                simp [ep', hfe, hV, hbr_not_V₁ hR2]
              dsimp [edgeWalk']
              split_ifs
              exact walk_isCycle_of_copy (wR.edgeWalk f hf) hb1 hb2
                (congrArg wR.branch heq') (congrArg br heq) (hvalid.2 heq')
      edgeWalk_branch := fun f hf w hw hmem ↦ by
        by_cases hfe : f = e
        · subst hfe; rw [hsupp_e] at hmem
          rcases hV_cover w hw with hw1 | hw2
          · rw [hbr_V₁ hw1] at hmem; left; simpa [ep'] using hp_branch₁ w hw1 hmem
          · rw [hbr_not_V₁ (Set.disjoint_right.mp hV_disj hw2)] at hmem
            right; simpa [ep'] using hp_branch₂ w hw2 hmem
        · by_cases hV : (wQ.ep f).1 ∈ V₁
          · rw [hsupp_V₁ hf hfe hV] at hmem
            by_cases hw1 : w ∈ V₁
            · rw [hbr_V₁ hw1] at hmem
              simpa [ep', hfe, hV] using wQ.edgeWalk_branch f hf w hw hmem
            · rw [hbr_not_V₁ hw1] at hmem
              exact (Set.disjoint_left.mp hdisj
                (wQ.edgeWalk_support_subset hf hmem) (wR.branch_mem w hw)).elim
          · rw [hsupp_V₂ hf hfe hV] at hmem
            by_cases hw1 : w ∈ V₁
            · rw [hbr_V₁ hw1] at hmem
              exact (Set.disjoint_left.mp hdisj
                (wQ.branch_mem w hw) (wR.edgeWalk_support_subset hf hmem)).elim
            · rw [hbr_not_V₁ hw1] at hmem
              simpa [ep', hfe, hV] using wR.edgeWalk_branch f hf w hw hmem
      edgeWalk_internal_disjoint := fun f₁ hf₁ f₂ hf₂ hne z hz₁ hz₂ ↦ by
        by_cases hf₁e : f₁ = e
        · exact hint_e_other hf₁ hf₂ hf₁e (hf₁e ▸ hne.symm) z hz₁ hz₂
        · by_cases hf₂e : f₂ = e
          · exact (hint_e_other hf₂ hf₁ hf₂e (hf₂e ▸ hne) z hz₂ hz₁).symm
          · by_cases hV1 : (wQ.ep f₁).1 ∈ V₁ <;> by_cases hV2 : (wQ.ep f₂).1 ∈ V₁
            · rw [hsupp_V₁ hf₁ hf₁e hV1] at hz₁; rw [hsupp_V₁ hf₂ hf₂e hV2] at hz₂
              have hint := wQ.edgeWalk_internal_disjoint f₁ hf₁ f₂ hf₂ hne z hz₁ hz₂
              simpa [ep', hf₁e, hf₂e, hV1, hV2, hbr_V₁ hV1,
                hbr_V₁ ((hV₁_snd hf₁e (wQ.ep_isLink f₁ hf₁)).mp hV1), hbr_V₁ hV2,
                hbr_V₁ ((hV₁_snd hf₂e (wQ.ep_isLink f₂ hf₂)).mp hV2)] using hint
            · rw [hsupp_V₁ hf₁ hf₁e hV1] at hz₁; rw [hsupp_V₂ hf₂ hf₂e hV2] at hz₂
              exact (Set.disjoint_left.mp hdisj
                (wQ.edgeWalk_support_subset hf₁ hz₁)
                (wR.edgeWalk_support_subset hf₂ hz₂)).elim
            · rw [hsupp_V₂ hf₁ hf₁e hV1] at hz₁; rw [hsupp_V₁ hf₂ hf₂e hV2] at hz₂
              exact (Set.disjoint_left.mp hdisj
                (wQ.edgeWalk_support_subset hf₂ hz₂)
                (wR.edgeWalk_support_subset hf₁ hz₁)).elim
            · rw [hsupp_V₂ hf₁ hf₁e hV1] at hz₁; rw [hsupp_V₂ hf₂ hf₂e hV2] at hz₂
              have hint := wR.edgeWalk_internal_disjoint f₁ hf₁ f₂ hf₂ hne z hz₁ hz₂
              have hR11 : (wR.ep f₁).1 ∉ V₁ := by rwa [← hV₁_eq_R hf₁ hf₁e]
              have hR12 : (wR.ep f₁).2 ∉ V₁ := by rwa [← hV₁_snd hf₁e (wR.ep_isLink f₁ hf₁)]
              have hR21 : (wR.ep f₂).1 ∉ V₁ := by rwa [← hV₁_eq_R hf₂ hf₂e]
              have hR22 : (wR.ep f₂).2 ∉ V₁ := by rwa [← hV₁_snd hf₂e (wR.ep_isLink f₂ hf₂)]
              simpa [ep', hf₁e, hf₂e, hV1, hV2, hbr_not_V₁ hR11, hbr_not_V₁ hR12,
                hbr_not_V₁ hR21, hbr_not_V₁ hR22] using hint
      edgeWalk_edge_disjoint := fun f₁ hf₁ f₂ hf₂ hne ↦ by
        rw [Set.disjoint_left]
        intro ed hed₁ hed₂
        simp only [SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.mem_edgeSet] at hed₁ hed₂
        induction ed using Sym2.ind with
        | _ u₁ u₂ =>
          have hne_u : u₁ ≠ u₂ := ((edgeWalk' f₁ hf₁).adj_of_mem_edges hed₁).ne
          have hu₁₁ := (edgeWalk' f₁ hf₁).fst_mem_support_of_mem_edges hed₁
          have hu₂₁ := (edgeWalk' f₁ hf₁).snd_mem_support_of_mem_edges hed₁
          have hu₁₂ := (edgeWalk' f₂ hf₂).fst_mem_support_of_mem_edges hed₂
          have hu₂₂ := (edgeWalk' f₂ hf₂).snd_mem_support_of_mem_edges hed₂
          by_cases hf₁e : f₁ = e
          · exact hedge_e_other hf₁ hf₂ hf₁e (hf₁e ▸ hne.symm) hne_u hu₁₁ hu₂₁ hu₁₂ hu₂₂
          · by_cases hf₂e : f₂ = e
            · exact hedge_e_other hf₂ hf₁ hf₂e (hf₂e ▸ hne) hne_u hu₁₂ hu₂₂ hu₁₁ hu₂₁
            · by_cases hV1 : (wQ.ep f₁).1 ∈ V₁ <;> by_cases hV2 : (wQ.ep f₂).1 ∈ V₁
              · have he1 : s(u₁, u₂) ∈ (wQ.edgeWalk f₁ hf₁).edges := by
                  simpa [edgeWalk', hf₁e, hV1] using hed₁
                have he2 : s(u₁, u₂) ∈ (wQ.edgeWalk f₂ hf₂).edges := by
                  simpa [edgeWalk', hf₂e, hV2] using hed₂
                exact Set.disjoint_left.mp (wQ.edgeWalk_edge_disjoint f₁ hf₁ f₂ hf₂ hne)
                  (by simpa [SimpleGraph.Walk.edgeSet_toSubgraph] using he1)
                  (by simpa [SimpleGraph.Walk.edgeSet_toSubgraph] using he2)
              · rw [hsupp_V₁ hf₁ hf₁e hV1] at hu₁₁; rw [hsupp_V₂ hf₂ hf₂e hV2] at hu₁₂
                exact Set.disjoint_left.mp hdisj
                  (wQ.edgeWalk_support_subset hf₁ hu₁₁) (wR.edgeWalk_support_subset hf₂ hu₁₂)
              · rw [hsupp_V₂ hf₁ hf₁e hV1] at hu₁₁; rw [hsupp_V₁ hf₂ hf₂e hV2] at hu₁₂
                exact Set.disjoint_left.mp hdisj
                  (wQ.edgeWalk_support_subset hf₂ hu₁₂) (wR.edgeWalk_support_subset hf₁ hu₁₁)
              · have he1 : s(u₁, u₂) ∈ (wR.edgeWalk f₁ hf₁).edges := by
                  simpa [edgeWalk', hf₁e, hV1] using hed₁
                have he2 : s(u₁, u₂) ∈ (wR.edgeWalk f₂ hf₂).edges := by
                  simpa [edgeWalk', hf₂e, hV2] using hed₂
                exact Set.disjoint_left.mp (wR.edgeWalk_edge_disjoint f₁ hf₁ f₂ hf₂ hne)
                  (by simpa [SimpleGraph.Walk.edgeSet_toSubgraph] using he1)
                  (by simpa [SimpleGraph.Walk.edgeSet_toSubgraph] using he2)
      subgraph_eq := rfl }
  refine ⟨Q', hw', ?_, ?_, ?_⟩
  · simp [hw', edgeWalk']
  · intro f hf hfe hV
    have hV' : (wQ.ep f).1 ∈ V₁ := hV
    simp [hw', edgeWalk', hfe, hV']
  · intro f hf hfe hV
    have hV' : (wQ.ep f).1 ∉ V₁ := hV
    simp [hw', edgeWalk', hfe, hV']

private lemma bridgeSwitch_contradiction_of_pair {W F V : Type*} {M : Graph W F}
    {G : SimpleGraph V} {Q R : G.Subgraph} (hM : M.Connected) (hE : E(M).Finite)
    (hQ : Q ∈ maxSubdivisionSet M G) (hR : R ∈ maxSubdivisionSet M G)
    (wQ : SubdivisionWitness M G Q) (wR : SubdivisionWitness M G R)
    (hdisj : Disjoint Q.verts R.verts)
    {e : F} (he : e ∈ E(M)) (he_bridge : M.IsBridge e) {x y : W} (hlink : M.IsLink e x y)
    {p₁ : G.Walk (wQ.branch x) (wR.branch y)} (hp₁_path : p₁.IsPath)
    (hc₁ :
      (∀ w ∈ {w | (M.deleteEdges {e}).Reachable x w}, wQ.branch w ∈ p₁.support → w = x) ∧
      (∀ w ∈ {w | (M.deleteEdges {e}).Reachable y w}, wR.branch w ∈ p₁.support → w = y) ∧
      (∀ (f : F) (hf : f ∈ E(M)), f ≠ e →
        (M.deleteEdges {e}).Reachable x (wQ.ep f).1 →
        ∀ z ∈ p₁.support, z ∈ (wQ.edgeWalk f hf).support → z = wQ.branch x) ∧
      (∀ (f : F) (hf : f ∈ E(M)), f ≠ e →
        (M.deleteEdges {e}).Reachable y (wR.ep f).1 →
        ∀ z ∈ p₁.support, z ∈ (wR.edgeWalk f hf).support → z = wR.branch y))
    {p₂ : G.Walk (wR.branch x) (wQ.branch y)} (hp₂_path : p₂.IsPath)
    (hc₂ :
      (∀ w ∈ {w | (M.deleteEdges {e}).Reachable x w}, wR.branch w ∈ p₂.support → w = x) ∧
      (∀ w ∈ {w | (M.deleteEdges {e}).Reachable y w}, wQ.branch w ∈ p₂.support → w = y) ∧
      (∀ (f : F) (hf : f ∈ E(M)), f ≠ e →
        (M.deleteEdges {e}).Reachable x (wR.ep f).1 →
        ∀ z ∈ p₂.support, z ∈ (wR.edgeWalk f hf).support → z = wR.branch x) ∧
      (∀ (f : F) (hf : f ∈ E(M)), f ≠ e →
        (M.deleteEdges {e}).Reachable y (wQ.ep f).1 →
        ∀ z ∈ p₂.support, z ∈ (wQ.edgeWalk f hf).support → z = wQ.branch y))
    (hlen : (wQ.edgeWalk e he).length + (wR.edgeWalk e he).length < p₁.length + p₂.length) :
    False := by
  classical
  obtain ⟨Q₁', w₁', hw₁_e, hw₁_V₁, hw₁_V₂⟩ :=
    bridgeSwitchWitness hM wQ wR hdisj he he_bridge hlink p₁ hp₁_path hc₁
  obtain ⟨Q₂', w₂', hw₂_e, hw₂_V₁, hw₂_V₂⟩ :=
    bridgeSwitchWitness hM wR wQ hdisj.symm he he_bridge hlink p₂ hp₂_path hc₂
  have hQ₁_le : Q₁'.edgeSet.ncard ≤ Q.edgeSet.ncard := hQ.2 Q₁' ⟨w₁'⟩
  have hQ₂_le : Q₂'.edgeSet.ncard ≤ R.edgeSet.ncard := hR.2 Q₂' ⟨w₂'⟩
  have hV₁_eq_R : ∀ {f : F} (hf : f ∈ E(M)), f ≠ e →
      ((M.deleteEdges {e}).Reachable x (wQ.ep f).1 ↔
        (M.deleteEdges {e}).Reachable x (wR.ep f).1) := by
    intro f hf hfe
    have huv_del : (M.deleteEdges {e}).Reachable (wQ.ep f).1 (wQ.ep f).2 :=
      Graph.IsLink.reachable
        ((Graph.deleteEdges_isLink M {e} f _ _).mpr ⟨wQ.ep_isLink f hf, hfe⟩)
    rcases (wQ.ep_isLink f hf).eq_and_eq_or_eq_and_eq (wR.ep_isLink f hf) with
      ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [h1]
    · rw [← h2]
      exact ⟨fun hx ↦ hx.trans huv_del, fun hx ↦ hx.trans huv_del.symm⟩
  have hsum_lt : Q.edgeSet.ncard + R.edgeSet.ncard <
      Q₁'.edgeSet.ncard + Q₂'.edgeSet.ncard := by
    rw [wQ.edgeSet_ncard_eq hE, wR.edgeSet_ncard_eq hE,
      w₁'.edgeSet_ncard_eq hE, w₂'.edgeSet_ncard_eq hE,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum ?_ ?_
    · intro f _
      have hf : f.1 ∈ E(M) := hE.mem_toFinset.mp f.2
      by_cases hfe : f.1 = e
      · subst hfe
        rw [hw₁_e, hw₂_e]
        exact hlen.le
      · by_cases hV : (M.deleteEdges {e}).Reachable x (wQ.ep f.1).1
        · rw [hw₁_V₁ f.1 hf hfe hV, hw₂_V₁ f.1 hf hfe ((hV₁_eq_R hf hfe).mp hV)]
        · have hV' : ¬(M.deleteEdges {e}).Reachable x (wR.ep f.1).1 := by
            rwa [← hV₁_eq_R hf hfe]
          rw [hw₁_V₂ f.1 hf hfe hV, hw₂_V₂ f.1 hf hfe hV']
          omega
    · refine ⟨⟨e, hE.mem_toFinset.mpr he⟩, Finset.mem_attach _ _, ?_⟩
      rw [hw₁_e, hw₂_e]
      exact hlen
  omega

private lemma bridgeSwitch_support_conds {W F V : Type*} {M : Graph W F} {G : SimpleGraph V}
    {Q R : G.Subgraph} (wQ : SubdivisionWitness M G Q) (wR : SubdivisionWitness M G R)
    (hdisj : Disjoint Q.verts R.verts)
    {e : F} (he : e ∈ E(M)) (he_bridge : M.IsBridge e) {x y : W} (hlink : M.IsLink e x y)
    {p_e : G.Walk (wQ.branch x) (wR.branch y)}
    (hp_supp : ∀ z ∈ p_e.support,
      z ∈ (wQ.edgeWalk e he).support ∨
      (∃ (g : F) (hg : g ∈ E(M)), g ≠ e ∧ (M.deleteEdges {e}).Reachable y (wQ.ep g).1 ∧
        z ∈ (wQ.edgeWalk g hg).support) ∨
      z ∈ (wR.edgeWalk e he).support ∨
      (z ∉ Q.verts ∧ z ∉ R.verts)) :
    (∀ w ∈ {w | (M.deleteEdges {e}).Reachable x w}, wQ.branch w ∈ p_e.support → w = x) ∧
    (∀ w ∈ {w | (M.deleteEdges {e}).Reachable y w}, wR.branch w ∈ p_e.support → w = y) ∧
    (∀ (f : F) (hf : f ∈ E(M)), f ≠ e →
      (M.deleteEdges {e}).Reachable x (wQ.ep f).1 →
      ∀ z ∈ p_e.support, z ∈ (wQ.edgeWalk f hf).support → z = wQ.branch x) ∧
    (∀ (f : F) (hf : f ∈ E(M)), f ≠ e →
      (M.deleteEdges {e}).Reachable y (wR.ep f).1 →
      ∀ z ∈ p_e.support, z ∈ (wR.edgeWalk f hf).support → z = wR.branch y) := by
  have hxV₁ : (M.deleteEdges {e}).Reachable x x :=
    Graph.Reachable.refl (by simpa using hlink.left_mem)
  have hyV₂ : (M.deleteEdges {e}).Reachable y y :=
    Graph.Reachable.refl (by simpa using hlink.right_mem)
  have hV_disj : Disjoint {w | (M.deleteEdges {e}).Reachable x w}
      {w | (M.deleteEdges {e}).Reachable y w} := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    exact he_bridge.not_reachable_deleteEdges hlink (hw1.trans hw2.symm)
  have hQ_br_e : ∀ {w : W}, w ∈ V(M) → (M.deleteEdges {e}).Reachable x w →
      wQ.branch w ∈ (wQ.edgeWalk e he).support → w = x := by
    intro w hwM hw hwQ
    rcases wQ.edgeWalk_branch e he w hwM hwQ with h1 | h2 <;>
      rcases hlink.eq_and_eq_or_eq_and_eq (wQ.ep_isLink e he) with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact h1.trans hx.symm
    · rw [h1.trans hy.symm] at hw; exact (Set.disjoint_left.mp hV_disj hw hyV₂).elim
    · rw [h2.trans hy.symm] at hw; exact (Set.disjoint_left.mp hV_disj hw hyV₂).elim
    · exact h2.trans hx.symm
  have hR_br_e : ∀ {w : W}, w ∈ V(M) → (M.deleteEdges {e}).Reachable y w →
      wR.branch w ∈ (wR.edgeWalk e he).support → w = y := by
    intro w hwM hw hwR
    rcases wR.edgeWalk_branch e he w hwM hwR with h1 | h2 <;>
      rcases hlink.eq_and_eq_or_eq_and_eq (wR.ep_isLink e he) with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [h1.trans hx.symm] at hw; exact (Set.disjoint_right.mp hV_disj hw hxV₁).elim
    · exact h1.trans hy.symm
    · exact h2.trans hy.symm
    · rw [h2.trans hx.symm] at hw; exact (Set.disjoint_right.mp hV_disj hw hxV₁).elim
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw hmem
    have hwM : w ∈ V(M) := (hw.mono Graph.deleteEdges_le).right_mem
    rcases hp_supp (wQ.branch w) hmem with hzQ | ⟨g, hg, hge, hgV₂, hzg⟩ | hzR | hzOut
    · exact hQ_br_e hwM hw hzQ
    · exfalso
      have huv_del : (M.deleteEdges {e}).Reachable (wQ.ep g).1 (wQ.ep g).2 :=
        Graph.IsLink.reachable
          ((Graph.deleteEdges_isLink M {e} g _ _).mpr ⟨wQ.ep_isLink g hg, hge⟩)
      rcases wQ.edgeWalk_branch g hg w hwM hzg with hw1 | hw2
      · exact Set.disjoint_left.mp hV_disj hw (hw1 ▸ hgV₂)
      · exact Set.disjoint_left.mp hV_disj hw (hw2 ▸ hgV₂.trans huv_del)
    · exact (Set.disjoint_left.mp hdisj (wQ.branch_mem w hwM)
        (wR.edgeWalk_support_subset he hzR)).elim
    · exact (hzOut.1 (wQ.branch_mem w hwM)).elim
  · intro w hw hmem
    have hwM : w ∈ V(M) := (hw.mono Graph.deleteEdges_le).right_mem
    rcases hp_supp (wR.branch w) hmem with hzQ | ⟨g, hg, _, _, hzg⟩ | hzR | hzOut
    · exact (Set.disjoint_left.mp hdisj (wQ.edgeWalk_support_subset he hzQ)
        (wR.branch_mem w hwM)).elim
    · exact (Set.disjoint_left.mp hdisj (wQ.edgeWalk_support_subset hg hzg)
        (wR.branch_mem w hwM)).elim
    · exact hR_br_e hwM hw hzR
    · exact (hzOut.2 (wR.branch_mem w hwM)).elim
  · intro f hf hfe hfV₁ z hzp hzf
    have huv_del_f : (M.deleteEdges {e}).Reachable (wQ.ep f).1 (wQ.ep f).2 :=
      Graph.IsLink.reachable
        ((Graph.deleteEdges_isLink M {e} f _ _).mpr ⟨wQ.ep_isLink f hf, hfe⟩)
    rcases hp_supp z hzp with hzQ | ⟨g, hg, hge, hgV₂, hzg⟩ | hzR | hzOut
    · have hint := wQ.edgeWalk_internal_disjoint e he f hf hfe.symm z hzQ hzf
      have hV_y : ∀ {z₀ : V}, z₀ = wQ.branch y → z₀ ∈ (wQ.edgeWalk f hf).support → False := by
        intro z₀ hz₀ hzf₀
        rcases wQ.edgeWalk_branch f hf y hlink.right_mem (hz₀ ▸ hzf₀) with hy1 | hy2
        · exact Set.disjoint_left.mp hV_disj (hy1 ▸ hfV₁) hyV₂
        · exact Set.disjoint_left.mp hV_disj (hy2 ▸ hfV₁.trans huv_del_f) hyV₂
      rcases hint.1 with h1 | h2 <;>
        rcases hlink.eq_and_eq_or_eq_and_eq (wQ.ep_isLink e he) with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact h1.trans (congrArg wQ.branch hx.symm)
      · exact (hV_y (h1.trans (congrArg wQ.branch hy.symm)) hzf).elim
      · exact (hV_y (h2.trans (congrArg wQ.branch hy.symm)) hzf).elim
      · exact h2.trans (congrArg wQ.branch hx.symm)
    · exfalso
      have hgf : g ≠ f := fun h ↦ Set.disjoint_left.mp hV_disj hfV₁ (h ▸ hgV₂)
      have hint := wQ.edgeWalk_internal_disjoint g hg f hf hgf z hzg hzf
      have huv_del_g : (M.deleteEdges {e}).Reachable (wQ.ep g).1 (wQ.ep g).2 :=
        Graph.IsLink.reachable
          ((Graph.deleteEdges_isLink M {e} g _ _).mpr ⟨wQ.ep_isLink g hg, hge⟩)
      rcases hint.1 with h1 | h2
      · rcases wQ.edgeWalk_branch f hf (wQ.ep g).1 (wQ.ep_fst_mem hg) (h1 ▸ hzf) with heq | heq
        · exact Set.disjoint_left.mp hV_disj (heq ▸ hfV₁) hgV₂
        · exact Set.disjoint_left.mp hV_disj (heq ▸ hfV₁.trans huv_del_f) hgV₂
      · rcases wQ.edgeWalk_branch f hf (wQ.ep g).2 (wQ.ep_snd_mem hg) (h2 ▸ hzf) with heq | heq
        · exact Set.disjoint_left.mp hV_disj (heq ▸ hfV₁) (hgV₂.trans huv_del_g)
        · exact Set.disjoint_left.mp hV_disj (heq ▸ hfV₁.trans huv_del_f) (hgV₂.trans huv_del_g)
    · exact (Set.disjoint_left.mp hdisj
        (wQ.edgeWalk_support_subset hf hzf) (wR.edgeWalk_support_subset he hzR)).elim
    · exact (hzOut.1 (wQ.edgeWalk_support_subset hf hzf)).elim
  · intro f hf hfe hfV₂ z hzp hzf
    have huv_del_f : (M.deleteEdges {e}).Reachable (wR.ep f).1 (wR.ep f).2 :=
      Graph.IsLink.reachable
        ((Graph.deleteEdges_isLink M {e} f _ _).mpr ⟨wR.ep_isLink f hf, hfe⟩)
    rcases hp_supp z hzp with hzQ | ⟨g, hg, _, _, hzg⟩ | hzR | hzOut
    · exact (Set.disjoint_left.mp hdisj
        (wQ.edgeWalk_support_subset he hzQ) (wR.edgeWalk_support_subset hf hzf)).elim
    · exact (Set.disjoint_left.mp hdisj
        (wQ.edgeWalk_support_subset hg hzg) (wR.edgeWalk_support_subset hf hzf)).elim
    · have hint := wR.edgeWalk_internal_disjoint e he f hf hfe.symm z hzR hzf
      have hV_x : ∀ {z₀ : V}, z₀ = wR.branch x → z₀ ∈ (wR.edgeWalk f hf).support → False := by
        intro z₀ hz₀ hzf₀
        rcases wR.edgeWalk_branch f hf x hlink.left_mem (hz₀ ▸ hzf₀) with hx1 | hx2
        · exact Set.disjoint_right.mp hV_disj (hx1 ▸ hfV₂) hxV₁
        · exact Set.disjoint_right.mp hV_disj (hx2 ▸ hfV₂.trans huv_del_f) hxV₁
      rcases hint.1 with h1 | h2 <;>
        rcases hlink.eq_and_eq_or_eq_and_eq (wR.ep_isLink e he) with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact (hV_x (h1.trans (congrArg wR.branch hx.symm)) hzf).elim
      · exact h1.trans (congrArg wR.branch hy.symm)
      · exact h2.trans (congrArg wR.branch hy.symm)
      · exact (hV_x (h2.trans (congrArg wR.branch hx.symm)) hzf).elim
    · exact (hzOut.2 (wR.edgeWalk_support_subset hf hzf)).elim

private lemma bridgeSwitchPath_of_eq {W F V : Type*} [DecidableEq V] {M : Graph W F}
    {G : SimpleGraph V} {Q R : G.Subgraph} (wQ : SubdivisionWitness M G Q)
    (wR : SubdivisionWitness M G R) (hdisj : Disjoint Q.verts R.verts)
    {e : F} (he : e ∈ E(M)) (he_bridge : M.IsBridge e) {x y : W} (hlink : M.IsLink e x y)
    {Q_e_xy : G.Walk (wQ.branch x) (wQ.branch y)} (hQe_path : Q_e_xy.IsPath)
    (hQe_supp : ∀ z, z ∈ Q_e_xy.support ↔ z ∈ (wQ.edgeWalk e he).support)
    {R_e_xy : G.Walk (wR.branch x) (wR.branch y)} (hRe_path : R_e_xy.IsPath)
    (hRe_supp : ∀ z, z ∈ R_e_xy.support ↔ z ∈ (wR.edgeWalk e he).support)
    {u v : V} (huQ : u ∈ (wQ.edgeWalk e he).support) (hvR : v ∈ (wR.edgeWalk e he).support)
    (hu : u ∈ Q_e_xy.support) (hv : v ∈ R_e_xy.support)
    (P : G.Walk u v) (hP_path : P.IsPath)
    (hP_int : ∀ z ∈ P.support, z ≠ u → z ≠ v → z ∉ Q.verts ∧ z ∉ R.verts) :
    ∃ p_e : G.Walk (wQ.branch x) (wR.branch y),
      p_e.IsPath ∧
      p_e.length = (Q_e_xy.takeUntil u hu).length + P.length + (R_e_xy.dropUntil v hv).length ∧
      ((∀ w ∈ {w | (M.deleteEdges {e}).Reachable x w}, wQ.branch w ∈ p_e.support → w = x) ∧
       (∀ w ∈ {w | (M.deleteEdges {e}).Reachable y w}, wR.branch w ∈ p_e.support → w = y) ∧
       (∀ (f : F) (hf : f ∈ E(M)), f ≠ e →
         (M.deleteEdges {e}).Reachable x (wQ.ep f).1 →
         ∀ z ∈ p_e.support, z ∈ (wQ.edgeWalk f hf).support → z = wQ.branch x) ∧
       (∀ (f : F) (hf : f ∈ E(M)), f ≠ e →
         (M.deleteEdges {e}).Reachable y (wR.ep f).1 →
         ∀ z ∈ p_e.support, z ∈ (wR.edgeWalk f hf).support → z = wR.branch y)) := by
  let A₁ := Q_e_xy.takeUntil u hu
  let A₃ := R_e_xy.dropUntil v hv
  have hA₁_path : A₁.IsPath := (Q_e_xy.take_spec hu ▸ hQe_path).of_append_left
  have hA₃_path : A₃.IsPath := (R_e_xy.take_spec hv ▸ hRe_path).of_append_right
  have hA₁_sub : ∀ z ∈ A₁.support, z ∈ Q.verts := fun z hz ↦
    wQ.edgeWalk_support_subset he ((hQe_supp z).mp (Q_e_xy.support_takeUntil_subset_support hu hz))
  have hA₃_sub : ∀ z ∈ A₃.support, z ∈ R.verts := fun z hz ↦
    wR.edgeWalk_support_subset he ((hRe_supp z).mp (R_e_xy.support_dropUntil_subset_support hv hz))
  have hP_A₃ : (P.append A₃).IsPath := by
    refine isPath_append_of_support_inter_eq hP_path hA₃_path fun z hzP hzA ↦ ?_
    have hzR : z ∈ R.verts := hA₃_sub z hzA
    by_cases hzu : z = u
    · subst hzu; exact (Set.disjoint_left.mp hdisj (wQ.edgeWalk_support_subset he huQ) hzR).elim
    · by_cases hzv : z = v
      · exact hzv
      · exact ((hP_int z hzP hzu hzv).2 hzR).elim
  let p_e : G.Walk (wQ.branch x) (wR.branch y) := A₁.append (P.append A₃)
  have hp_path : p_e.IsPath := by
    refine isPath_append_of_support_inter_eq hA₁_path hP_A₃ fun z hzA₁ hzPA ↦ ?_
    have hzQ : z ∈ Q.verts := hA₁_sub z hzA₁
    rw [SimpleGraph.Walk.mem_support_append_iff] at hzPA
    rcases hzPA with hzP | hzA₃
    · by_cases hzu : z = u
      · exact hzu
      · by_cases hzv : z = v
        · subst hzv
          exact (Set.disjoint_left.mp hdisj hzQ (wR.edgeWalk_support_subset he hvR)).elim
        · exact ((hP_int z hzP hzu hzv).1 hzQ).elim
    · exact (Set.disjoint_left.mp hdisj hzQ (hA₃_sub z hzA₃)).elim
  have hp_supp : ∀ z ∈ p_e.support,
      z ∈ (wQ.edgeWalk e he).support ∨
      (∃ (g : F) (hg : g ∈ E(M)), g ≠ e ∧ (M.deleteEdges {e}).Reachable y (wQ.ep g).1 ∧
        z ∈ (wQ.edgeWalk g hg).support) ∨
      z ∈ (wR.edgeWalk e he).support ∨ (z ∉ Q.verts ∧ z ∉ R.verts) := by
    intro z hz
    dsimp [p_e] at hz
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with hzA₁ | hzP | hzA₃
    · exact Or.inl ((hQe_supp z).mp (Q_e_xy.support_takeUntil_subset_support hu hzA₁))
    · by_cases hzu : z = u
      · exact Or.inl (hzu ▸ huQ)
      · by_cases hzv : z = v
        · exact Or.inr (Or.inr (Or.inl (hzv ▸ hvR)))
        · exact Or.inr (Or.inr (Or.inr (hP_int z hzP hzu hzv)))
    · exact Or.inr (Or.inr (Or.inl ((hRe_supp z).mp
        (R_e_xy.support_dropUntil_subset_support hv hzA₃))))
  refine ⟨p_e, hp_path, ?_,
    bridgeSwitch_support_conds wQ wR hdisj he he_bridge hlink hp_supp⟩
  simp [p_e, A₁, A₃, SimpleGraph.Walk.length_append, add_assoc]

private lemma bridgeSwitchPath_of_ne {W F V : Type*} {M : Graph W F} {G : SimpleGraph V}
    {Q R : G.Subgraph} (wQ : SubdivisionWitness M G Q) (wR : SubdivisionWitness M G R)
    (hdisj : Disjoint Q.verts R.verts)
    {e f₀ : F} (he : e ∈ E(M)) (hf₀ : f₀ ∈ E(M)) (hfe : f₀ ≠ e) (he_bridge : M.IsBridge e)
    {x y : W} (hlink : M.IsLink e x y) (hxy : x ≠ y)
    (hfV₂ : (M.deleteEdges {e}).Reachable y (wQ.ep f₀).1)
    {v' u' : V} (hv' : v' ∈ (wQ.edgeWalk f₀ hf₀).support)
    (hu' : u' ∈ (wR.edgeWalk e he).support)
    (P' : G.Walk v' u') (hP'_path : P'.IsPath)
    (hP'_int : ∀ z ∈ P'.support, z ≠ v' → z ≠ u' → z ∉ Q.verts ∧ z ∉ R.verts) :
    ∃ p_e : G.Walk (wQ.branch x) (wR.branch y),
      p_e.IsPath ∧ (wQ.edgeWalk e he).length + P'.length ≤ p_e.length ∧
      ((∀ w ∈ {w | (M.deleteEdges {e}).Reachable x w}, wQ.branch w ∈ p_e.support → w = x) ∧
       (∀ w ∈ {w | (M.deleteEdges {e}).Reachable y w}, wR.branch w ∈ p_e.support → w = y) ∧
       (∀ (f : F) (hf : f ∈ E(M)), f ≠ e →
         (M.deleteEdges {e}).Reachable x (wQ.ep f).1 →
         ∀ z ∈ p_e.support, z ∈ (wQ.edgeWalk f hf).support → z = wQ.branch x) ∧
       (∀ (f : F) (hf : f ∈ E(M)), f ≠ e →
         (M.deleteEdges {e}).Reachable y (wR.ep f).1 →
         ∀ z ∈ p_e.support, z ∈ (wR.edgeWalk f hf).support → z = wR.branch y)) := by
  classical
  have hV_disj : Disjoint {w | (M.deleteEdges {e}).Reachable x w}
      {w | (M.deleteEdges {e}).Reachable y w} := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    exact he_bridge.not_reachable_deleteEdges hlink (hw1.trans hw2.symm)
  obtain ⟨Q_e_xy, hQe_path, hQe_len, hQe_supp⟩ := orientedEdgeWalk wQ he hlink hxy
  obtain ⟨R_e_xy, hRe_path, hRe_len, hRe_supp⟩ := orientedEdgeWalk wR he hlink hxy
  obtain ⟨_, ⟨m⟩⟩ := Graph.reachable_def.mp hfV₂
  obtain ⟨p_yz, hp_yz⟩ := walk_between_branches_in_deleteEdges wQ m
    (Graph.Reachable.refl (by simpa using hlink.right_mem))
  let q_walk : G.Walk (wQ.branch y) v' := p_yz.append ((wQ.edgeWalk f₀ hf₀).takeUntil v' hv')
  let Qdot : G.Walk (wQ.branch y) v' := q_walk.bypass
  have hQdot_path : Qdot.IsPath := q_walk.bypass_isPath
  have hQdot_supp : ∀ z ∈ Qdot.support,
      z = wQ.branch y ∨ ∃ (g : F) (hg : g ∈ E(M)), g ≠ e ∧
        (M.deleteEdges {e}).Reachable y (wQ.ep g).1 ∧ z ∈ (wQ.edgeWalk g hg).support := by
    intro z hz
    have hzq : z ∈ q_walk.support := q_walk.support_bypass_subset_support hz
    rw [SimpleGraph.Walk.mem_support_append_iff] at hzq
    rcases hzq with hz₁ | hz₂
    · exact hp_yz z hz₁
    · exact Or.inr ⟨f₀, hf₀, hfe, hfV₂,
        (wQ.edgeWalk f₀ hf₀).support_takeUntil_subset_support hv' hz₂⟩
  have hQdot_verts : ∀ z ∈ Qdot.support, z ∈ Q.verts := by
    intro z hz
    rcases hQdot_supp z hz with rfl | ⟨g, hg, _, _, hzg⟩
    · exact wQ.branch_mem y hlink.right_mem
    · exact wQ.edgeWalk_support_subset hg hzg
  have hQe_Qdot : (Q_e_xy.append Qdot).IsPath := by
    refine isPath_append_of_support_inter_eq hQe_path hQdot_path fun z hz₁ hz₂ ↦ ?_
    have hzQe : z ∈ (wQ.edgeWalk e he).support := (hQe_supp z).mp hz₁
    rcases hQdot_supp z hz₂ with rfl | ⟨g, hg, hge, hgV₂, hzg⟩
    · rfl
    · have hint := wQ.edgeWalk_internal_disjoint e he g hg hge.symm z hzQe hzg
      have huv_del : (M.deleteEdges {e}).Reachable (wQ.ep g).1 (wQ.ep g).2 :=
        Graph.IsLink.reachable
          ((Graph.deleteEdges_isLink M {e} g _ _).mpr ⟨wQ.ep_isLink g hg, hge⟩)
      have hnot_x : ∀ {z₀ : V}, z₀ = wQ.branch x → z₀ ∈ (wQ.edgeWalk g hg).support → False := by
        intro z₀ hz₀ hzg₀
        rcases wQ.edgeWalk_branch g hg x hlink.left_mem (hz₀ ▸ hzg₀) with hx1 | hx2
        · exact Set.disjoint_right.mp hV_disj (hx1 ▸ hgV₂)
            (Graph.Reachable.refl (by simpa using hlink.left_mem))
        · exact Set.disjoint_right.mp hV_disj (hx2 ▸ hgV₂.trans huv_del)
            (Graph.Reachable.refl (by simpa using hlink.left_mem))
      rcases hint.1 with h1 | h2 <;>
        rcases hlink.eq_and_eq_or_eq_and_eq (wQ.ep_isLink e he) with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact (hnot_x (h1.trans (congrArg wQ.branch hx.symm)) hzg).elim
      · exact h1.trans (congrArg wQ.branch hy.symm)
      · exact h2.trans (congrArg wQ.branch hy.symm)
      · exact (hnot_x (h2.trans (congrArg wQ.branch hx.symm)) hzg).elim
  have hu'_R : u' ∈ R_e_xy.support := (hRe_supp u').mpr hu'
  let A₄ : G.Walk u' (wR.branch y) := R_e_xy.dropUntil u' hu'_R
  have hA₄_path : A₄.IsPath := (R_e_xy.take_spec hu'_R ▸ hRe_path).of_append_right
  have hA₄_verts : ∀ z ∈ A₄.support, z ∈ R.verts := fun z hz ↦
    wR.edgeWalk_support_subset he
      ((hRe_supp z).mp (R_e_xy.support_dropUntil_subset_support hu'_R hz))
  have hP'_A₄ : (P'.append A₄).IsPath := by
    refine isPath_append_of_support_inter_eq hP'_path hA₄_path fun z hzP hzA ↦ ?_
    have hzR : z ∈ R.verts := hA₄_verts z hzA
    by_cases hzv : z = v'
    · subst hzv
      exact (Set.disjoint_left.mp hdisj (wQ.edgeWalk_support_subset hf₀ hv') hzR).elim
    · by_cases hzu : z = u'
      · exact hzu
      · exact ((hP'_int z hzP hzv hzu).2 hzR).elim
  let p_e : G.Walk (wQ.branch x) (wR.branch y) := (Q_e_xy.append Qdot).append (P'.append A₄)
  have hp_path : p_e.IsPath := by
    refine isPath_append_of_support_inter_eq hQe_Qdot hP'_A₄ fun z hz₁₂ hz₃₄ ↦ ?_
    have hzQ : z ∈ Q.verts := by
      rw [SimpleGraph.Walk.mem_support_append_iff] at hz₁₂
      rcases hz₁₂ with hzQ | hzQd
      · exact wQ.edgeWalk_support_subset he ((hQe_supp z).mp hzQ)
      · exact hQdot_verts z hzQd
    rw [SimpleGraph.Walk.mem_support_append_iff] at hz₃₄
    rcases hz₃₄ with hzP | hzA
    · by_cases hzv : z = v'
      · exact hzv
      · by_cases hzu : z = u'
        · subst hzu; exact (Set.disjoint_left.mp hdisj hzQ (wR.edgeWalk_support_subset he hu')).elim
        · exact ((hP'_int z hzP hzv hzu).1 hzQ).elim
    · exact (Set.disjoint_left.mp hdisj hzQ (hA₄_verts z hzA)).elim
  have hp_len : (wQ.edgeWalk e he).length + P'.length ≤ p_e.length := by
    dsimp [p_e]
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_append, hQe_len]
    omega
  have hp_supp : ∀ z ∈ p_e.support,
      z ∈ (wQ.edgeWalk e he).support ∨
      (∃ (g : F) (hg : g ∈ E(M)), g ≠ e ∧ (M.deleteEdges {e}).Reachable y (wQ.ep g).1 ∧
        z ∈ (wQ.edgeWalk g hg).support) ∨
      z ∈ (wR.edgeWalk e he).support ∨ (z ∉ Q.verts ∧ z ∉ R.verts) := by
    intro z hz
    dsimp [p_e] at hz
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with (hzQe | hzQd) | (hzP | hzA₄)
    · exact Or.inl ((hQe_supp z).mp hzQe)
    · rcases hQdot_supp z hzQd with rfl | hg
      · left
        rcases hlink.eq_and_eq_or_eq_and_eq (wQ.ep_isLink e he) with ⟨_, hy⟩ | ⟨_, hy⟩
        · rw [hy]; exact SimpleGraph.Walk.end_mem_support _
        · rw [hy]; exact SimpleGraph.Walk.start_mem_support _
      · exact Or.inr (Or.inl hg)
    · by_cases hzv : z = v'
      · exact Or.inr (Or.inl ⟨f₀, hf₀, hfe, hfV₂, hzv ▸ hv'⟩)
      · by_cases hzu : z = u'
        · exact Or.inr (Or.inr (Or.inl (hzu ▸ hu')))
        · exact Or.inr (Or.inr (Or.inr (hP'_int z hzP hzv hzu)))
    · exact Or.inr (Or.inr (Or.inl ((hRe_supp z).mp
        (R_e_xy.support_dropUntil_subset_support hu'_R hzA₄))))
  exact ⟨p_e, hp_path, hp_len,
    bridgeSwitch_support_conds wQ wR hdisj he he_bridge hlink hp_supp⟩

private lemma bridge_diag_contradiction {W F V : Type*} {M : Graph W F} {G : SimpleGraph V}
    {Q R : G.Subgraph} (hM : M.Connected) (hE : E(M).Finite)
    (hQ : Q ∈ maxSubdivisionSet M G) (hR : R ∈ maxSubdivisionSet M G)
    (wQ : SubdivisionWitness M G Q) (wR : SubdivisionWitness M G R)
    (hdisj : Disjoint Q.verts R.verts)
    {e : F} (he_bridge : M.IsBridge e)
    {u v : V} (huQ : u ∈ (wQ.edgeWalk e he_bridge.mem_edgeSet).support)
    (hvR : v ∈ (wR.edgeWalk e he_bridge.mem_edgeSet).support)
    (P : G.Walk u v) (hP_path : P.IsPath) (hP_len : 1 ≤ P.length)
    (hP_int : ∀ z ∈ P.support, z ≠ u → z ≠ v → z ∉ Q.verts ∧ z ∉ R.verts) : False := by
  classical
  have he : e ∈ E(M) := he_bridge.mem_edgeSet
  obtain ⟨x, y, hlink⟩ := exists_isLink_of_mem_edgeSet he
  have hxy : x ≠ y := fun h ↦ Graph.IsLoopAt.not_isBridge (h ▸ hlink) he_bridge
  obtain ⟨Q_e_xy, hQe_path, hQe_len, hQe_supp⟩ := orientedEdgeWalk wQ he hlink hxy
  obtain ⟨R_e_xy, hRe_path, hRe_len, hRe_supp⟩ := orientedEdgeWalk wR he hlink hxy
  have hu : u ∈ Q_e_xy.support := (hQe_supp u).mpr huQ
  have hv : v ∈ R_e_xy.support := (hRe_supp v).mpr hvR
  obtain ⟨p₁, hp₁_path, hp₁_len, hc₁⟩ :=
    bridgeSwitchPath_of_eq wQ wR hdisj he he_bridge hlink hQe_path hQe_supp hRe_path hRe_supp
      huQ hvR hu hv P hP_path hP_int
  have hPrev_int : ∀ z ∈ P.reverse.support, z ≠ v → z ≠ u → z ∉ R.verts ∧ z ∉ Q.verts := by
    intro z hz hzv hzu
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    exact (hP_int z hz hzu hzv).symm
  obtain ⟨p₂, hp₂_path, hp₂_len, hc₂⟩ :=
    bridgeSwitchPath_of_eq wR wQ hdisj.symm he he_bridge hlink hRe_path hRe_supp hQe_path hQe_supp
      hvR huQ hv hu P.reverse hP_path.reverse hPrev_int
  have hQ_sum : (Q_e_xy.takeUntil u hu).length + (Q_e_xy.dropUntil u hu).length =
      (wQ.edgeWalk e he).length := by
    rw [← SimpleGraph.Walk.length_append, Q_e_xy.take_spec hu, hQe_len]
  have hR_sum : (R_e_xy.takeUntil v hv).length + (R_e_xy.dropUntil v hv).length =
      (wR.edgeWalk e he).length := by
    rw [← SimpleGraph.Walk.length_append, R_e_xy.take_spec hv, hRe_len]
  have hlen : (wQ.edgeWalk e he).length + (wR.edgeWalk e he).length < p₁.length + p₂.length := by
    rw [hp₁_len, hp₂_len, SimpleGraph.Walk.length_reverse]
    omega
  exact bridgeSwitch_contradiction_of_pair hM hE hQ hR wQ wR hdisj he he_bridge hlink
    hp₁_path hc₁ hp₂_path hc₂ hlen

private lemma bridge_cross_contradiction {W F V : Type*} {M : Graph W F} {G : SimpleGraph V}
    {Q R : G.Subgraph} (hM : M.Connected) (hE : E(M).Finite)
    (hQ : Q ∈ maxSubdivisionSet M G) (hR : R ∈ maxSubdivisionSet M G)
    (wQ : SubdivisionWitness M G Q) (wR : SubdivisionWitness M G R)
    (hdisj : Disjoint Q.verts R.verts)
    {e f : F} (he_bridge : M.IsBridge e) (hf : f ∈ E(M)) (hfe : f ≠ e)
    {u v v' u' : V}
    (hu : u ∈ (wQ.edgeWalk e he_bridge.mem_edgeSet).support)
    (hv : v ∈ (wR.edgeWalk f hf).support)
    (hv' : v' ∈ (wQ.edgeWalk f hf).support)
    (hu' : u' ∈ (wR.edgeWalk e he_bridge.mem_edgeSet).support)
    (P : G.Walk u v) (hP_path : P.IsPath) (hP_len : 1 ≤ P.length)
    (hP_int : ∀ z ∈ P.support, z ≠ u → z ≠ v → z ∉ Q.verts ∧ z ∉ R.verts)
    (P' : G.Walk v' u') (hP'_path : P'.IsPath) (hP'_len : 1 ≤ P'.length)
    (hP'_int : ∀ z ∈ P'.support, z ≠ v' → z ≠ u' → z ∉ Q.verts ∧ z ∉ R.verts) : False := by
  have he : e ∈ E(M) := he_bridge.mem_edgeSet
  obtain ⟨x₀, y₀, hlink₀⟩ := exists_isLink_of_mem_edgeSet he
  have hxy₀ : x₀ ≠ y₀ := fun h ↦ Graph.IsLoopAt.not_isBridge (h ▸ hlink₀) he_bridge
  have hcover₀ : (M.deleteEdges {e}).Reachable x₀ (wQ.ep f).1 ∨
      (M.deleteEdges {e}).Reachable y₀ (wQ.ep f).1 :=
    hlink₀.reachable_iff_reachable_deleteEdges_or.mp
      (hM.reachable hlink₀.left_mem (wQ.ep_fst_mem hf))
  suffices h : ∀ {x y : W} (hlink : M.IsLink e x y), x ≠ y →
      (M.deleteEdges {e}).Reachable y (wQ.ep f).1 → False by
    rcases hcover₀ with hx0 | hy0
    · exact h hlink₀.symm hxy₀.symm hx0
    · exact h hlink₀ hxy₀ hy0
  intro x y hlink hxy hfV₂_Q
  have hfV₂_R : (M.deleteEdges {e}).Reachable y (wR.ep f).1 := by
    have huv_del : (M.deleteEdges {e}).Reachable (wQ.ep f).1 (wQ.ep f).2 :=
      Graph.IsLink.reachable
        ((Graph.deleteEdges_isLink M {e} f _ _).mpr ⟨wQ.ep_isLink f hf, hfe⟩)
    rcases (wQ.ep_isLink f hf).eq_and_eq_or_eq_and_eq (wR.ep_isLink f hf) with
      ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 ▸ hfV₂_Q
    · exact h2 ▸ hfV₂_Q.trans huv_del
  obtain ⟨p₁, hp₁_path, hp₁_len, hc₁⟩ :=
    bridgeSwitchPath_of_ne wQ wR hdisj he hf hfe he_bridge hlink hxy hfV₂_Q
      hv' hu' P' hP'_path hP'_int
  have hPrev_int : ∀ z ∈ P.reverse.support, z ≠ v → z ≠ u → z ∉ R.verts ∧ z ∉ Q.verts := by
    intro z hz hzv hzu
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    exact (hP_int z hz hzu hzv).symm
  obtain ⟨p₂, hp₂_path, hp₂_len, hc₂⟩ :=
    bridgeSwitchPath_of_ne wR wQ hdisj.symm he hf hfe he_bridge hlink hxy hfV₂_R
      hv hu P.reverse hP_path.reverse hPrev_int
  have hlen : (wQ.edgeWalk e he).length + (wR.edgeWalk e he).length < p₁.length + p₂.length := by
    rw [SimpleGraph.Walk.length_reverse] at hp₂_len
    omega
  exact bridgeSwitch_contradiction_of_pair hM hE hQ hR wQ wR hdisj he he_bridge hlink
    hp₁_path hc₁ hp₂_path hc₂ hlen

end BridgeElimination

section SameEdgePairExclusion

private lemma not_conpath_enlarge {W F V : Type*} {M : Graph W F} {G : SimpleGraph V}
    {Q R : G.Subgraph} (hQ : Q ∈ maxSubdivisionSet M G) (hdisj : Disjoint Q.verts R.verts)
    {q₁ q₂ r₁ r₂ : V} (T₁ : G.Walk q₁ r₁) (T₂ : G.Walk q₂ r₂)
    (hT₁_path : T₁.IsPath) (hT₂_path : T₂.IsPath)
    (hT_disj : T₁.support.Disjoint T₂.support)
    (hT₁_int : ∀ z ∈ T₁.support, z ≠ q₁ → z ≠ r₁ → z ∉ Q.verts ∧ z ∉ R.verts)
    (hT₂_int : ∀ z ∈ T₂.support, z ≠ q₂ → z ≠ r₂ → z ∉ Q.verts ∧ z ∉ R.verts)
    (hq₁Q : q₁ ∈ Q.verts) (hq₂Q : q₂ ∈ Q.verts) (hr₁R : r₁ ∈ R.verts) (hr₂R : r₂ ∈ R.verts)
    (I_Q : G.Walk q₁ q₂)
    (hreplace : ∀ P_new : G.Walk q₁ q₂, P_new.IsPath →
      (∀ z ∈ P_new.support, z ≠ q₁ → z ≠ q₂ → z ∉ Q.verts) →
      I_Q.length < P_new.length →
      ∃ Q' : G.Subgraph, IsSubdivision M G Q' ∧ Q.edgeSet.ncard < Q'.edgeSet.ncard)
    (I_R : G.Walk r₂ r₁) (hIR_path : I_R.IsPath) (hIR_sub : ∀ z ∈ I_R.support, z ∈ R.verts)
    (hlt : I_Q.length < T₂.length + I_R.length + T₁.length) : False := by
  let P_mid : G.Walk r₁ q₂ := I_R.reverse.append T₂.reverse
  have hP_mid_path : P_mid.IsPath := by
    refine isPath_append_of_support_inter_eq hIR_path.reverse hT₂_path.reverse fun z hzI hzT ↦ ?_
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hzI hzT
    have hzR : z ∈ R.verts := hIR_sub z hzI
    by_cases hzr₂ : z = r₂
    · exact hzr₂
    · by_cases hzq₂ : z = q₂
      · subst hzq₂; exact (Set.disjoint_left.mp hdisj hq₂Q hzR).elim
      · exact ((hT₂_int z hzT hzq₂ hzr₂).2 hzR).elim
  let P_new : G.Walk q₁ q₂ := T₁.append P_mid
  have hP_new_path : P_new.IsPath := by
    refine isPath_append_of_support_inter_eq hT₁_path hP_mid_path fun z hzT₁ hzM ↦ ?_
    dsimp [P_mid] at hzM
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hzM
    rcases hzM with hzI | hzT₂
    · have hzR : z ∈ R.verts := hIR_sub z hzI
      by_cases hzr₁ : z = r₁
      · exact hzr₁
      · by_cases hzq₁ : z = q₁
        · subst hzq₁; exact (Set.disjoint_left.mp hdisj hq₁Q hzR).elim
        · exact ((hT₁_int z hzT₁ hzq₁ hzr₁).2 hzR).elim
    · exact (List.disjoint_left.mp hT_disj hzT₁ hzT₂).elim
  have hP_new_avoid : ∀ z ∈ P_new.support, z ≠ q₁ → z ≠ q₂ → z ∉ Q.verts := by
    intro z hz hzq₁ hzq₂ hzQ
    dsimp [P_new, P_mid] at hz
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.support_reverse, List.mem_reverse,
      SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with hzT₁ | hzI | hzT₂
    · by_cases hzr₁ : z = r₁
      · subst hzr₁; exact Set.disjoint_left.mp hdisj hzQ hr₁R
      · exact (hT₁_int z hzT₁ hzq₁ hzr₁).1 hzQ
    · exact Set.disjoint_left.mp hdisj hzQ (hIR_sub z hzI)
    · by_cases hzr₂ : z = r₂
      · subst hzr₂; exact Set.disjoint_left.mp hdisj hzQ hr₂R
      · exact (hT₂_int z hzT₂ hzq₂ hzr₂).1 hzQ
  have hP_new_len : I_Q.length < P_new.length := by
    dsimp [P_new, P_mid]
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_reverse]
    omega
  obtain ⟨Q', hQ', hQ_lt⟩ := hreplace P_new hP_new_path hP_new_avoid hP_new_len
  have hle := hQ.2 Q' hQ'
  omega

private lemma pair_injective {W F V : Type*} [Finite V] {M : Graph W F} {G : SimpleGraph V}
    {Q R : G.Subgraph} (hQ : Q ∈ maxSubdivisionSet M G) (hR : R ∈ maxSubdivisionSet M G)
    (wQ : SubdivisionWitness M G Q) (wR : SubdivisionWitness M G R)
    (hdisj : Disjoint Q.verts R.verts)
    {t : ℕ} {a b : Fin t → V} {T : ∀ i : Fin t, G.Walk (a i) (b i)}
    (ha : ∀ i, a i ∈ Q.verts) (hb : ∀ i, b i ∈ R.verts)
    (hT_path : ∀ i, (T i).IsPath) (hT_len : ∀ i, 1 ≤ (T i).length)
    (hT_int : ∀ i, ∀ z ∈ (T i).support, z ≠ a i → z ≠ b i → z ∉ Q.verts ∧ z ∉ R.verts)
    (hT_disj : Pairwise fun i j ↦ (T i).support.Disjoint (T j).support)
    {eQ eR : Fin t → F}
    (heQ_mem : ∀ i, eQ i ∈ E(M)) (heR_mem : ∀ i, eR i ∈ E(M))
    (heQ_supp : ∀ i, a i ∈ (wQ.edgeWalk (eQ i) (heQ_mem i)).support)
    (heR_supp : ∀ i, b i ∈ (wR.edgeWalk (eR i) (heR_mem i)).support) :
    Function.Injective (fun i : Fin t ↦ (eQ i, eR i)) := by
  intro i j heq
  by_contra hij
  have heQ_eq : eQ i = eQ j := congrArg Prod.fst heq
  have heR_eq : eR i = eR j := congrArg Prod.snd heq
  have ha_ne : a i ≠ a j := by
    intro h
    have hmem : a i ∈ (T j).support := by rw [h]; exact (T j).start_mem_support
    exact List.disjoint_left.mp (hT_disj hij) (T i).start_mem_support hmem
  have hb_ne : b j ≠ b i := by
    intro h
    have hmem : b i ∈ (T j).support := by rw [← h]; exact (T j).end_mem_support
    exact List.disjoint_left.mp (hT_disj hij) (T i).end_mem_support hmem
  have haj_supp : a j ∈ (wQ.edgeWalk (eQ i) (heQ_mem i)).support := by
    rw [edgeWalk_support_congr wQ heQ_eq (heQ_mem i) (heQ_mem j)]
    exact heQ_supp j
  have hbi_supp : b i ∈ (wR.edgeWalk (eR i) (heR_mem i)).support := heR_supp i
  have hbj_supp : b j ∈ (wR.edgeWalk (eR i) (heR_mem i)).support := by
    rw [edgeWalk_support_congr wR heR_eq (heR_mem i) (heR_mem j)]
    exact heR_supp j
  obtain ⟨IQ, hIQ_path, _, hIQ_sub, hIQ_rep⟩ :=
    wQ.exists_replaceable_subpath (heQ_mem i) (heQ_supp i) haj_supp ha_ne
  obtain ⟨IR, hIR_path, _, hIR_sub, hIR_rep⟩ :=
    wR.exists_replaceable_subpath (heR_mem i) hbj_supp hbi_supp hb_ne
  have hIR_verts : ∀ z ∈ IR.support, z ∈ R.verts := fun z hz ↦
    wR.edgeWalk_support_subset (heR_mem i)
      ((wR.edgeWalk (eR i) (heR_mem i)).mem_verts_toSubgraph.mp
        (hIR_sub.1 (IR.mem_verts_toSubgraph.mpr hz)))
  have hIQ_verts : ∀ z ∈ IQ.support, z ∈ Q.verts := fun z hz ↦
    wQ.edgeWalk_support_subset (heQ_mem i)
      ((wQ.edgeWalk (eQ i) (heQ_mem i)).mem_verts_toSubgraph.mp
        (hIQ_sub.1 (IQ.mem_verts_toSubgraph.mpr hz)))
  rcases conpath_walk (p₁ := IQ) (p₂ := T j) (p₃ := IR) (p₄ := (T i).reverse)
      (hT_len j) (by simpa using hT_len i) with hlt₁ | hlt₂
  · rw [SimpleGraph.Walk.length_reverse] at hlt₁
    exact not_conpath_enlarge hQ hdisj (T i) (T j) (hT_path i) (hT_path j)
      (hT_disj hij) (hT_int i) (hT_int j) (ha i) (ha j) (hb i) (hb j)
      IQ hIQ_rep IR hIR_path hIR_verts hlt₁
  · have hT_rev_disj : (T j).reverse.support.Disjoint (T i).reverse.support := by
      simpa [SimpleGraph.Walk.support_reverse] using (hT_disj hij).symm
    have hTj_rev_int : ∀ z ∈ (T j).reverse.support, z ≠ b j → z ≠ a j →
        z ∉ R.verts ∧ z ∉ Q.verts := by
      intro z hz hzb hza
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
      exact (hT_int j z hz hza hzb).symm
    have hTi_rev_int : ∀ z ∈ (T i).reverse.support, z ≠ b i → z ≠ a i →
        z ∉ R.verts ∧ z ∉ Q.verts := by
      intro z hz hzb hza
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
      exact (hT_int i z hz hza hzb).symm
    exact not_conpath_enlarge hR hdisj.symm (T j).reverse (T i).reverse
      (hT_path j).reverse (hT_path i).reverse hT_rev_disj hTj_rev_int hTi_rev_int
      (hb j) (hb i) (ha j) (ha i) IR hIR_rep IQ hIQ_path hIQ_verts (by simpa using hlt₂)

end SameEdgePairExclusion

section CountingAndMain

private lemma card_sdiff_diag_le_choose {F : Type*} {Xfin : Finset F}
    {S : Finset (F × F)} (hS : S ⊆ Xfin ×ˢ Xfin)
    (hdiag : ∀ x ∈ Xfin, (x, x) ∉ S)
    (hsym : ∀ x ∈ Xfin, ∀ y ∈ Xfin, x ≠ y → (x, y) ∈ S → (y, x) ∉ S) :
    S.card ≤ Xfin.card.choose 2 := by
  classical
  let offDiag : Finset (F × F) := (Xfin ×ˢ Xfin).filter fun p ↦ p.1 ≠ p.2
  have hS_sub : S ⊆ offDiag := by
    intro ⟨x, y⟩ hxy
    have hmem := Finset.mem_product.mp (hS hxy)
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hmem, fun heq ↦ ?_⟩
    dsimp at heq; subst heq; exact hdiag x hmem.1 hxy
  have hS'_sub : S.image Prod.swap ⊆ offDiag := by
    intro ⟨x, y⟩ hxy
    obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp hxy
    have heq' : (b, a) = (x, y) := heq
    rw [Prod.mk.injEq] at heq'; rcases heq' with ⟨rfl, rfl⟩
    have hmem := Finset.mem_filter.mp (hS_sub hab)
    have hp := Finset.mem_product.mp hmem.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.2, hp.1⟩, hmem.2.symm⟩
  have hdisj : Disjoint S (S.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp hp'
    rcases p with ⟨x, y⟩
    have heq' : (b, a) = (x, y) := heq
    rw [Prod.mk.injEq] at heq'; obtain ⟨rfl, rfl⟩ := heq'
    have hmem := Finset.mem_product.mp (hS hp)
    exact hsym b hmem.1 a hmem.2 (Finset.mem_filter.mp (hS_sub hp)).2 hp hab
  let diagEmb : F ↪ F × F := ⟨fun x ↦ (x, x), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hpart : offDiag ∪ Xfin.map diagEmb = Xfin ×ˢ Xfin := by
    ext ⟨x, y⟩
    simp only [offDiag, diagEmb, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_map]
    constructor
    · rintro (⟨hxy, _⟩ | ⟨a, ha, ha_eq⟩)
      · exact hxy
      · have h1 : (a, a) = (x, y) := ha_eq
        rw [Prod.mk.injEq] at h1; exact ⟨h1.1 ▸ ha, h1.2 ▸ ha⟩
    · intro ⟨hx, hy⟩
      by_cases h : x = y
      · exact Or.inr ⟨x, hx, Prod.ext rfl h⟩
      · exact Or.inl ⟨⟨hx, hy⟩, h⟩
  have hdisj_diag : Disjoint offDiag (Xfin.map diagEmb) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ ho hd
    obtain ⟨a, _, heq⟩ := Finset.mem_map.mp hd
    have heq' : (a, a) = (x, y) := heq
    rw [Prod.mk.injEq] at heq'
    exact (Finset.mem_filter.mp ho).2 (heq'.1.symm.trans heq'.2)
  have hoff_card : offDiag.card + Xfin.card = Xfin.card * Xfin.card := by
    have h := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj_diag, Finset.card_map, Finset.card_product] at h
    exact h
  have h2S : 2 * S.card ≤ offDiag.card := by
    have hle := Finset.card_le_card (Finset.union_subset hS_sub hS'_sub)
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective S Prod.swap_injective] at hle
    omega
  have hoff_eq : offDiag.card = Xfin.card * (Xfin.card - 1) := by
    cases hX : Xfin.card with
    | zero => rw [hX] at hoff_card; omega
    | succ k =>
      rw [hX] at hoff_card
      have hk1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      have hmul : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      rw [hk1]; omega
  rw [Nat.choose_two_right]
  omega

/-- If `M` is a connected multigraph with nonempty edge set and `c` cut-edges (bridges), and the
family `maxSubdivisionSet M G` of maximum `M`-subdivisions in a finite graph `G` is not pairwise
intersecting, then the vertex connectivity of `G` is at most
`E(M).ncard ^ 2 - c * E(M).ncard + c.choose 2`. -/
theorem proposition_pairwiseIntersecting {W F V : Type*} [Finite V]
    {M : Graph W F} {G : SimpleGraph V}
    (hM : M.Connected) (hE : E(M).Nonempty)
    (hnot : ¬ IsPairwiseIntersecting (maxSubdivisionSet M G)) :
    G.vertexConnectivity ≤
      ((E(M).ncard ^ 2 - M.bridgeSet.ncard * E(M).ncard +
        M.bridgeSet.ncard.choose 2 : ℕ) : ℕ∞) := by
  classical
  change ¬ ∀ Q ∈ maxSubdivisionSet M G, ∀ R ∈ maxSubdivisionSet M G,
    (Q.verts ∩ R.verts).Nonempty at hnot
  push Not at hnot
  obtain ⟨Q, hQ, R, hR, hQR_empty⟩ := hnot
  have hdisj : Disjoint Q.verts R.verts := Set.disjoint_iff_inter_eq_empty.mpr hQR_empty
  obtain ⟨wQ⟩ := hQ.1
  obtain ⟨wR⟩ := hR.1
  have hEfin : E(M).Finite := wQ.finite_edgeSet
  let Q_V : Finset V := (Set.toFinite Q.verts).toFinset
  let R_V : Finset V := (Set.toFinite R.verts).toFinset
  obtain ⟨t, a, b, T, S, ha, hb, hT_path, hT_int, hT_disj, hS_sep, hS_card⟩ :=
    SimpleGraph.exists_paths_setSeparator_card_eq (G := G) Q_V R_V
  have haQ : ∀ i, a i ∈ Q.verts := fun i ↦ by simpa [Q_V] using ha i
  have hbR : ∀ i, b i ∈ R.verts := fun i ↦ by simpa [R_V] using hb i
  have hT_int' : ∀ i, ∀ z ∈ (T i).support, z ≠ a i → z ≠ b i → z ∉ Q.verts ∧ z ∉ R.verts := by
    intro i z hz hza hzb
    have h := hT_int i z hz hza hzb
    simpa [Q_V, R_V] using h
  have hT_len : ∀ i, 1 ≤ (T i).length := fun i ↦
    SimpleGraph.Walk.not_nil_iff_lt_length.mp
      (SimpleGraph.Walk.not_nil_of_ne fun heq ↦
        Set.disjoint_left.mp hdisj (haQ i) (heq ▸ hbR i))
  have hconn_le_t : G.vertexConnectivity ≤ (t : ℕ∞) := by
    by_contra hlt
    push Not at hlt
    have hv_ne : Nonempty V := ⟨wQ.branch hM.nonempty.some⟩
    have hle_conn : ((t + 1 : ℕ) : ℕ∞) ≤ G.vertexConnectivity := by
      simpa using Order.add_one_le_of_lt hlt
    have hconn : G.IsVertexConnected (t + 1) :=
      (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity (t + 1)).mpr hle_conn
    by_cases hQS : Q_V ⊆ S
    · have hQ_le : Q.verts.ncard ≤ t := by
        have h1 := Finset.card_le_card hQS
        have h2 : Q_V.card = Q.verts.ncard := by rw [← Set.ncard_coe_finset]; simp [Q_V]
        omega
      exact not_verts_subset_separator hE hQ hconn hQ_le
    · by_cases hRS : R_V ⊆ S
      · have hR_le : R.verts.ncard ≤ t := by
          have h1 := Finset.card_le_card hRS
          have h2 : R_V.card = R.verts.ncard := by rw [← Set.ncard_coe_finset]; simp [R_V]
          omega
        exact not_verts_subset_separator hE hR hconn hR_le
      · rw [Finset.not_subset] at hQS hRS
        obtain ⟨q, hqQ, hqS⟩ := hQS
        obtain ⟨r, hrR, hrS⟩ := hRS
        have hS_encard : (S : Set V).encard < ((t + 1 : ℕ) : ℕ∞) := by
          rw [Set.encard_coe_eq_coe_finsetCard, hS_card]
          exact_mod_cast Nat.lt_succ_self t
        obtain ⟨p, hp⟩ :=
          SimpleGraph.isVertexReachable_iff_exists_walk.mp (hconn.isVertexReachable q r)
            hS_encard hqS hrS
        obtain ⟨v, hv_supp, hvS⟩ := hS_sep q hqQ r hrR p
        exact hp v hv_supp hvS
  let eQ : Fin t → F := fun i ↦ (wQ.exists_edge_mem_support hM hE (haQ i)).choose
  have heQ_mem : ∀ i, eQ i ∈ E(M) := fun i ↦
    (wQ.exists_edge_mem_support hM hE (haQ i)).choose_spec.choose
  have heQ_supp : ∀ i, a i ∈ (wQ.edgeWalk (eQ i) (heQ_mem i)).support := fun i ↦
    (wQ.exists_edge_mem_support hM hE (haQ i)).choose_spec.choose_spec
  let eR : Fin t → F := fun i ↦ (wR.exists_edge_mem_support hM hE (hbR i)).choose
  have heR_mem : ∀ i, eR i ∈ E(M) := fun i ↦
    (wR.exists_edge_mem_support hM hE (hbR i)).choose_spec.choose
  have heR_supp : ∀ i, b i ∈ (wR.edgeWalk (eR i) (heR_mem i)).support := fun i ↦
    (wR.exists_edge_mem_support hM hE (hbR i)).choose_spec.choose_spec
  let pair : Fin t → F × F := fun i ↦ (eQ i, eR i)
  have hpair_inj : Function.Injective pair :=
    pair_injective hQ hR wQ wR hdisj haQ hbR hT_path hT_len hT_int' hT_disj
      heQ_mem heR_mem heQ_supp heR_supp
  let S₂ : Finset (F × F) := Finset.univ.image pair
  have ht_eq : t = S₂.card := by rw [Finset.card_image_of_injective Finset.univ hpair_inj]; simp
  let Efin : Finset F := hEfin.toFinset
  let Xfin : Finset F := Efin.filter fun e ↦ M.IsBridge e
  let Yfin : Finset F := Efin \ Xfin
  have hEfin_card : Efin.card = E(M).ncard := by rw [← Set.ncard_coe_finset]; simp [Efin]
  have hXfin_set : (Xfin : Set F) = M.bridgeSet := by
    ext e
    simp only [Xfin, Efin, Finset.mem_coe, Finset.mem_filter, hEfin.mem_toFinset,
      Graph.mem_bridgeSet]
    exact ⟨And.right, fun he ↦ ⟨Graph.bridgeSet_subset_edgeSet M (Graph.mem_bridgeSet.mpr he), he⟩⟩
  have hXfin_card : Xfin.card = M.bridgeSet.ncard := by rw [← Set.ncard_coe_finset, hXfin_set]
  have hXsub : Xfin ⊆ Efin := Finset.filter_subset _ _
  have hc_le_m : Xfin.card ≤ Efin.card := Finset.card_le_card hXsub
  have hYfin_card : Yfin.card = Efin.card - Xfin.card := by
    dsimp [Yfin]
    have h := Finset.card_sdiff_add_card_inter Efin Xfin
    rw [Finset.inter_eq_right.mpr hXsub] at h
    omega
  have hS₂_sub : S₂ ⊆ Efin ×ˢ Efin := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨hEfin.mem_toFinset.mpr (heQ_mem i),
      hEfin.mem_toFinset.mpr (heR_mem i)⟩
  have hdiag : ∀ e ∈ Xfin, (e, e) ∉ S₂ := by
    intro e heX hmem
    obtain ⟨i, -, heq⟩ := Finset.mem_image.mp hmem
    rw [Prod.mk.injEq] at heq
    have he_br : M.IsBridge e := (Finset.mem_filter.mp heX).2
    have huQ : a i ∈ (wQ.edgeWalk e he_br.mem_edgeSet).support := by
      rw [edgeWalk_support_congr wQ heq.1.symm he_br.mem_edgeSet (heQ_mem i)]; exact heQ_supp i
    have hvR : b i ∈ (wR.edgeWalk e he_br.mem_edgeSet).support := by
      rw [edgeWalk_support_congr wR heq.2.symm he_br.mem_edgeSet (heR_mem i)]; exact heR_supp i
    exact bridge_diag_contradiction hM hEfin hQ hR wQ wR hdisj he_br huQ hvR
      (T i) (hT_path i) (hT_len i) (hT_int' i)
  have hcross : ∀ e ∈ Xfin, ∀ f ∈ Efin, f ≠ e → (e, f) ∈ S₂ → (f, e) ∉ S₂ := by
    intro e heX f hfE hfe hmem1 hmem2
    obtain ⟨i, -, heq1⟩ := Finset.mem_image.mp hmem1
    obtain ⟨j, -, heq2⟩ := Finset.mem_image.mp hmem2
    rw [Prod.mk.injEq] at heq1 heq2
    have he_br : M.IsBridge e := (Finset.mem_filter.mp heX).2
    have hf : f ∈ E(M) := hEfin.mem_toFinset.mp hfE
    have hu : a i ∈ (wQ.edgeWalk e he_br.mem_edgeSet).support := by
      rw [edgeWalk_support_congr wQ heq1.1.symm he_br.mem_edgeSet (heQ_mem i)]; exact heQ_supp i
    have hv : b i ∈ (wR.edgeWalk f hf).support := by
      rw [edgeWalk_support_congr wR heq1.2.symm hf (heR_mem i)]; exact heR_supp i
    have hv' : a j ∈ (wQ.edgeWalk f hf).support := by
      rw [edgeWalk_support_congr wQ heq2.1.symm hf (heQ_mem j)]; exact heQ_supp j
    have hu' : b j ∈ (wR.edgeWalk e he_br.mem_edgeSet).support := by
      rw [edgeWalk_support_congr wR heq2.2.symm he_br.mem_edgeSet (heR_mem j)]; exact heR_supp j
    exact bridge_cross_contradiction hM hEfin hQ hR wQ wR hdisj he_br hf hfe
      hu hv hv' hu' (T i) (hT_path i) (hT_len i) (hT_int' i)
      (T j) (hT_path j) (hT_len j) (hT_int' j)
  let S_YY := S₂ ∩ (Yfin ×ˢ Yfin)
  let S_XY := S₂ ∩ (Xfin ×ˢ Yfin)
  let S_YX := S₂ ∩ (Yfin ×ˢ Xfin)
  let S_XX := S₂ ∩ (Xfin ×ˢ Xfin)
  have hS₂_part : S₂ ⊆ S_YY ∪ S_XY ∪ S_YX ∪ S_XX := by
    intro ⟨e, f⟩ hmem
    have hef := Finset.mem_product.mp (hS₂_sub hmem)
    by_cases he : e ∈ Xfin <;> by_cases hf : f ∈ Xfin <;>
      simp [S_YY, S_XY, S_YX, S_XX, Yfin, hmem, hef.1, hef.2, he, hf]
  have hS_YY : S_YY.card ≤ Yfin.card ^ 2 := by
    calc S_YY.card ≤ (Yfin ×ˢ Yfin).card := Finset.card_le_card Finset.inter_subset_right
      _ = Yfin.card ^ 2 := by rw [Finset.card_product, sq]
  have hS_XY_YX : S_XY.card + S_YX.card ≤ Xfin.card * Yfin.card := by
    let swapS_YX := S_YX.image Prod.swap
    have hsub2 : swapS_YX ⊆ Xfin ×ˢ Yfin := by
      intro ⟨e, f⟩ hef
      obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp hef
      have heq' : (b, a) = (e, f) := heq
      rw [Prod.mk.injEq] at heq'
      rcases heq' with ⟨rfl, rfl⟩
      have hmem := Finset.mem_product.mp (Finset.mem_inter.mp hab).2
      exact Finset.mem_product.mpr ⟨hmem.2, hmem.1⟩
    have hdisj_XY : Disjoint S_XY swapS_YX := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      rw [Finset.mem_inter, Finset.mem_product] at h1
      obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp h2
      rcases p with ⟨e, f⟩
      have heq' : (b, a) = (e, f) := heq
      rw [Prod.mk.injEq] at heq'
      obtain ⟨rfl, rfl⟩ := heq'
      exact hcross b h1.2.1 a (Finset.mem_sdiff.mp h1.2.2).1
        (fun h ↦ (Finset.mem_sdiff.mp h1.2.2).2 (h ▸ h1.2.1)) h1.1 (Finset.mem_inter.mp hab).1
    calc
      S_XY.card + S_YX.card = S_XY.card + swapS_YX.card := by
        rw [Finset.card_image_of_injective S_YX Prod.swap_injective]
      _ = (S_XY ∪ swapS_YX).card := (Finset.card_union_of_disjoint hdisj_XY).symm
      _ ≤ (Xfin ×ˢ Yfin).card := Finset.card_le_card
        (Finset.union_subset Finset.inter_subset_right hsub2)
      _ = Xfin.card * Yfin.card := Finset.card_product _ _
  have hS_XX : S_XX.card ≤ Xfin.card.choose 2 := by
    refine card_sdiff_diag_le_choose Finset.inter_subset_right
      (fun x hx hmem ↦ hdiag x hx (Finset.mem_inter.mp hmem).1) ?_
    intro x hx y hy hne h1 h2
    exact hcross x hx y (hXsub hy) hne.symm (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
  have ht_le :
      t ≤ E(M).ncard ^ 2 - M.bridgeSet.ncard * E(M).ncard + M.bridgeSet.ncard.choose 2 := by
    have h1 : S₂.card ≤ S_YY.card + S_XY.card + S_YX.card + S_XX.card := by
      have hle := Finset.card_le_card hS₂_part
      have h2 := Finset.card_union_le (S_YY ∪ S_XY ∪ S_YX) S_XX
      have h3 := Finset.card_union_le (S_YY ∪ S_XY) S_YX
      have h4 := Finset.card_union_le S_YY S_XY
      omega
    have h2 : Yfin.card ^ 2 + Xfin.card * Yfin.card = Efin.card ^ 2 - Xfin.card * Efin.card := by
      have hcm_mul : Xfin.card * Efin.card ≤ Efin.card ^ 2 := by
        calc Xfin.card * Efin.card ≤ Efin.card * Efin.card := Nat.mul_le_mul_right _ hc_le_m
          _ = Efin.card ^ 2 := by ring
      zify [hc_le_m, hYfin_card, hcm_mul]; ring
    rw [ht_eq, ← hEfin_card, ← hXfin_card]
    omega
  exact hconn_le_t.trans (Nat.cast_le.mpr ht_le)

/-- For the edgeless one-vertex multigraph `M = Graph.noEdge ({()} : Set Unit) Empty` (which is
connected with `E(M) = ∅`, `E(M).ncard = 0`, and `M.bridgeSet.ncard = 0`) and
`G = ⊤ : SimpleGraph (Fin 2)` (`K₂`), `maxSubdivisionSet M G` is not pairwise intersecting, while
`G.vertexConnectivity = 1` exceeds `0 ^ 2 - 0 * 0 + Nat.choose 0 2 = 0`. Thus the nonempty-edge
hypothesis `E(M).Nonempty` is sharp in `proposition_pairwiseIntersecting`. -/
theorem proposition_pairwiseIntersecting_counterexample_edgeless :
    let M : Graph Unit Empty := Graph.noEdge ({()} : Set Unit) Empty
    let G : SimpleGraph (Fin 2) := ⊤
    M.Connected ∧ E(M) = ∅ ∧
      ¬ IsPairwiseIntersecting (maxSubdivisionSet M G) ∧
      G.vertexConnectivity = 1 ∧
      ((E(M).ncard ^ 2 - M.bridgeSet.ncard * E(M).ncard +
          M.bridgeSet.ncard.choose 2 : ℕ) : ℕ∞) < G.vertexConnectivity := by
  intro M G
  have hM_conn : M.Connected :=
    Graph.connected_of_vertexSet_eq_singleton (Graph.vertexSet_noEdge ({()} : Set Unit) Empty)
  have hE_empty : E(M) = ∅ := Graph.edgeSet_noEdge ({()} : Set Unit) Empty
  have hbr_empty : M.bridgeSet = ∅ :=
    Set.eq_empty_of_subset (Graph.bridgeSet_subset_edgeSet M) hE_empty
  have hmax : ∀ v : Fin 2, G.singletonSubgraph v ∈ maxSubdivisionSet M G := by
    intro v
    have hw : SubdivisionWitness M G (G.singletonSubgraph v) :=
      { branch := fun _ ↦ v
        branch_inj := fun _ _ _ _ _ ↦ rfl
        branch_mem := fun _ _ ↦ rfl
        ep := fun e ↦ Empty.elim e
        ep_isLink := fun e _ ↦ Empty.elim e
        edgeWalk := fun e _ ↦ Empty.elim e
        edgeWalk_isPath_or_isCycle := fun e _ ↦ Empty.elim e
        edgeWalk_branch := fun e _ ↦ Empty.elim e
        edgeWalk_internal_disjoint := fun e _ ↦ Empty.elim e
        edgeWalk_edge_disjoint := fun e _ ↦ Empty.elim e
        subgraph_eq := by
          refine le_antisymm ?_ (sup_le (iSup_le fun _ ↦ le_rfl) (iSup_le fun e ↦ ?_))
          · exact le_trans (le_iSup (fun _ : V(M) ↦ G.singletonSubgraph v)
              ⟨(), Set.mem_singleton ()⟩) le_sup_left
          · exact False.elim (by simpa [hE_empty] using e.2) }
    refine ⟨⟨hw⟩, fun Q' hQ' ↦ ?_⟩
    obtain ⟨w'⟩ := hQ'
    have hQ'_empty : Q'.edgeSet = ∅ := by
      rw [w'.edgeSet_eq]
      refine Set.iUnion_eq_empty.mpr fun e ↦ ?_
      exact False.elim (by simpa [hE_empty] using e.2)
    simp [hQ'_empty]
  have hnot_inter : ¬ IsPairwiseIntersecting (maxSubdivisionSet M G) := by
    intro hinter
    obtain ⟨v, hv0, hv1⟩ := hinter (G.singletonSubgraph 0) (hmax 0) (G.singletonSubgraph 1) (hmax 1)
    simp only [SimpleGraph.singletonSubgraph_verts, Set.mem_singleton_iff] at hv0 hv1
    exact absurd (hv0.symm.trans hv1) (by decide)
  have hconn_eq : G.vertexConnectivity = 1 := by
    dsimp [G]
    rw [SimpleGraph.vertexConnectivity_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    rfl
  have hbound_lt :
      ((E(M).ncard ^ 2 - M.bridgeSet.ncard * E(M).ncard +
          M.bridgeSet.ncard.choose 2 : ℕ) : ℕ∞) < G.vertexConnectivity := by
    rw [hE_empty, hbr_empty, hconn_eq]
    simp
  exact ⟨hM_conn, hE_empty, hnot_inter, hconn_eq, hbound_lt⟩

end CountingAndMain

end Papers.arxiv_2305_05045
