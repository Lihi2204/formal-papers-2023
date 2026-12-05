module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Defrain, Jean-Florent Raymond,
   "Sparse graphs without long induced paths", arXiv:2304.09679,
   https://arxiv.org/abs/2304.09679, DOI: https://doi.org/10.1016/j.jctb.2023.12.003. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09679.BimonotonePaths

/-!
# Quadratic Bound on Induced Paths in $G_\ell$ (`eq:interval-subtree`, `lem:twosou`, `cl:elldeux`)

This module formalizes the second half of Section 6 of Defrain–Raymond
(`arXiv:2304.09679`), proving under standard Lean axioms that any $Q$-special source traps one
side of `Q` inside $V(G_\ell(s)) \setminus \pred(s)$ (`eq:interval-subtree`), that at most two
sources of any fixed rank are $Q$-special (`lem:twosou`), and that every induced path in $G_\ell$
($\ell \ge 1$) has order at most $12719 \cdot \ell^2$ (`cl:elldeux`).

## Main declarations

- `Papers.arxiv_2304_09679.subset_subgraphVerts_sdiff_pred_of_isQSpecial`:
  containment of a $Q$-special induced path starting on the top edge of $K^s$ inside
  $V(G_\ell(s)) \setminus \pred(s)$ (`eq:interval-subtree`).
- `Papers.arxiv_2304_09679.card_isQSpecial_of_rank_le_two`:
  at most two $Q$-special sources of any fixed rank $a$ (`lem:twosou`).
- `Papers.arxiv_2304_09679.isInducedPath_support_length_le`:
  quadratic bound $|Q| \le 12719 \cdot \ell^2$ on all induced paths of $G_\ell$ (`cl:elldeux`).

## Source correspondence

- `\label{eq:interval-subtree}`:
  `Papers.arxiv_2304_09679.subset_subgraphVerts_sdiff_pred_of_isQSpecial`.
- `\label{lem:twosou}`: `Papers.arxiv_2304_09679.card_isQSpecial_of_rank_le_two`.
- `\label{cl:elldeux}`: `Papers.arxiv_2304_09679.isInducedPath_support_length_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09679

/-! ### Private API Unpackers and Walk Indexing Helpers -/

private lemma IsSourceOfRank.one_le'' {l : ℕ} {s : BinNode (intervalHeight l)} {a : ℕ}
    (h : IsSourceOfRank l s a) : 1 ≤ a :=
  (isSourceOfRank_def l s a ▸ h).1

private lemma IsSourceOfRank.le_l'' {l : ℕ} {s : BinNode (intervalHeight l)} {a : ℕ}
    (h : IsSourceOfRank l s a) : a ≤ l :=
  (isSourceOfRank_def l s a ▸ h).2.1

private lemma IsSourceOfRank.mem'' {l : ℕ} {s : BinNode (intervalHeight l)} {a : ℕ}
    (h : IsSourceOfRank l s a) : (s.depth, s.depth + intervalHeight a - 1) ∈ nestedIntervals l :=
  (isSourceOfRank_def l s a ▸ h).2.2

private lemma isRibDirected_anc'' {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (h : isRibDirected l u v) : u.node.Anc v.node :=
  (isRibDirected_def l u v ▸ h).1

private lemma isRibDirected_ne'' {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (h : isRibDirected l u v) : u.node ≠ v.node :=
  (isRibDirected_def l u v ▸ h).2.1

private lemma isRibDirected_mem'' {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (h : isRibDirected l u v) : (u.depth, v.depth) ∈ nestedIntervals l :=
  (isRibDirected_def l u v ▸ h).2.2.1

private lemma isRibDirected_slots'' {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (h : isRibDirected l u v) :
    (u.slot = .clique 0 ∧ v.slot.isTPred = true) ∨
      (u.slot = .clique 1 ∧ v.slot.isBPred = true) :=
  (isRibDirected_def l u v ▸ h).2.2.2

private lemma isRibDirected_topEdge'' {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (h : isRibDirected l u v) : u.slot.isTopEdge = true := by
  rcases isRibDirected_slots'' h with ⟨h0, _⟩ | ⟨h1, _⟩
  · simp [h0]
  · simp [h1]

private lemma graph_adj_clique_of_ne'' {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (hnode : u.node = v.node) (hu : u.slot.isClique = true) (hv : v.slot.isClique = true)
    (hne : u ≠ v) : (graph l).Adj u v := by
  rw [graph_adj, blowUpGraph_adj]
  left; left
  refine ⟨hnode, ?_⟩
  obtain ⟨i, hi⟩ := (BagSlot.isClique_eq_true_iff u.slot).mp hu
  obtain ⟨j, hj⟩ := (BagSlot.isClique_eq_true_iff v.slot).mp hv
  rw [hi, hj, BagSlot.sameBagAdj_clique]
  have hij : i ≠ j := fun h ↦ hne (BlowUpVertex.ext hnode (by rw [hi, hj, h]))
  simp [hij]

private lemma graph_adj_of_rib_slots'' {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (hanc : u.node.Anc v.node) (hne : u.node ≠ v.node)
    (hmem : (u.depth, v.depth) ∈ nestedIntervals l)
    (hslot : (u.slot = .clique 0 ∧ v.slot.isTPred = true) ∨
      (u.slot = .clique 1 ∧ v.slot.isBPred = true)) :
    (graph l).Adj u v := by
  rw [graph_adj, isRibEdge_def, isRibDirected_def]
  exact Or.inr (Or.inl ⟨hanc, hne, hmem, hslot⟩)

private lemma walk_drop_take_support_sub'' {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) {a b : ℕ} (hab : a ≤ b)
    {w : V} (hw : w ∈ ((p.drop a).take (b - a)).support) :
    ∃ i : ℕ, a ≤ i ∧ i ≤ b ∧ w = p.getVert i := by
  obtain ⟨j, hj_eq, hj_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw
  rw [SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length] at hj_le
  have hj_sub : j ≤ b - a := hj_le.trans (min_le_left _ _)
  refine ⟨a + j, by omega, by omega, ?_⟩
  rw [← hj_eq, SimpleGraph.Walk.take_getVert, SimpleGraph.Walk.drop_getVert,
    Nat.min_eq_right hj_sub]

private lemma walk_drop_take_isSubwalk'' {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (a m : ℕ) :
    ((p.drop a).take m).IsSubwalk p :=
  ((p.drop a).isSubwalk_take m).trans (p.isSubwalk_drop a)

private lemma walk_getVert_take_reverse_mem_support'' {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) {k i : ℕ} (hik : i ≤ k) :
    p.getVert i ∈ (p.take k).reverse.support := by
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse,
    ← Nat.min_eq_right hik, ← SimpleGraph.Walk.take_getVert p k i]
  exact SimpleGraph.Walk.getVert_mem_support _ i

/-! ### 1. Containment of $Q$-Special Paths (`eq:interval-subtree`) -/

private lemma leaf_tpred_adj_in_subgraph_or_internal {l : ℕ} {s : BinNode (intervalHeight l)}
    (hs : IsSource l s) {v w : BlowUpVertex (intervalHeight l)}
    (hv_leaf : IsLeafOfSubtree l s v.node) (hvp : v.slot.isTPred = true ∨ v.slot.isBPred = true)
    (hadj : (graph l).Adj v w) :
    w ∈ subgraphVerts l s ∧ ¬ (w.node = s ∧ w.slot.isPred = true) := by
  have hsr : IsSourceOfRank l s (sourceRank l s) := isSourceOfRank_sourceRank hs
  have h3 := three_le_intervalHeight hsr.one_le''
  rw [isLeafOfSubtree_iff] at hv_leaf
  have hv_dep : v.depth = s.depth + intervalHeight (sourceRank l s) - 1 := by
    rw [BlowUpVertex.depth_def, hv_leaf.2]
  have hmem_s := hsr.mem''
  have hrib_src : ∀ z : BlowUpVertex (intervalHeight l), isRibDirected l z v → z.node = s := by
    intro z hrib
    have hm_z := isRibDirected_mem'' hrib
    rw [hv_dep] at hm_z
    have hz_dep : z.depth = s.depth :=
      (nestedIntervals_distinct_endpoints hm_z hmem_s).2.2 rfl
    exact BinNode.eq_of_anc_of_depth_eq (isRibDirected_anc'' hrib) hv_leaf.1
      (by rw [← BlowUpVertex.depth_def, hz_dep])
  rcases hvp with htp | hbp
  · obtain ⟨b, hvb⟩ := (BagSlot.isTPred_eq_true_iff v.slot).mp htp
    rcases graph_adj_of_slot_tpred hvb hadj with ⟨hwn, hwb⟩ | ⟨c, hbits, _⟩ | hrib
    · refine ⟨?_, fun ⟨hn, _⟩ ↦ ?_⟩
      · rw [mem_subgraphVerts_iff, mem_subtreeNodes_iff, hwn]
        exact ⟨hv_leaf.1, hv_leaf.2.le⟩
      · have := congrArg BinNode.depth (hwn.symm.trans hn)
        rw [hv_leaf.2] at this
        omega
    · have hw_anc : w.node.Anc v.node := by
        rw [BinNode.anc_def]; exact ⟨[c], by simp [hbits]⟩
      have hw_dep : w.depth + 1 = v.depth := by
        rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def, BinNode.depth_def, BinNode.depth_def,
          hbits, List.length_cons]
      have hsw_anc : s.Anc w.node := by
        rcases BinNode.anc_total_of_anc hv_leaf.1 hw_anc with h | h
        · exact h
        · exfalso
          have := BinNode.depth_le_of_anc h
          rw [← BlowUpVertex.depth_def] at this
          omega
      have hw_ne_s : w.node ≠ s := fun hn ↦ by
        have := congrArg BinNode.depth hn
        rw [← BlowUpVertex.depth_def] at this
        omega
      refine ⟨?_, fun ⟨hn, _⟩ ↦ hw_ne_s hn⟩
      rw [mem_subgraphVerts_iff, mem_subtreeNodes_iff]
      refine ⟨hsw_anc, ?_⟩
      rw [← BlowUpVertex.depth_def]
      omega
    · have hwn : w.node = s := hrib_src w hrib
      have hw_cl : w.slot.isClique = true :=
        BagSlot.isTopEdge_imp_isClique (isRibDirected_topEdge'' hrib)
      refine ⟨?_, fun ⟨_, hp⟩ ↦ ?_⟩
      · rw [mem_subgraphVerts_iff, mem_subtreeNodes_iff, hwn]
        exact ⟨BinNode.anc_refl _, by omega⟩
      · cases hws : w.slot <;> simp [hws] at hw_cl hp
  · obtain ⟨b, hvb⟩ := (BagSlot.isBPred_eq_true_iff v.slot).mp hbp
    rcases graph_adj_of_slot_bpred hvb hadj with ⟨hwn, hwt⟩ | ⟨hwn, htop⟩ | hrib
    · refine ⟨?_, fun ⟨hn, _⟩ ↦ ?_⟩
      · rw [mem_subgraphVerts_iff, mem_subtreeNodes_iff, hwn]
        exact ⟨hv_leaf.1, hv_leaf.2.le⟩
      · have := congrArg BinNode.depth (hwn.symm.trans hn)
        rw [hv_leaf.2] at this
        omega
    · refine ⟨?_, fun ⟨hn, _⟩ ↦ ?_⟩
      · rw [mem_subgraphVerts_iff, mem_subtreeNodes_iff, hwn]
        exact ⟨hv_leaf.1, hv_leaf.2.le⟩
      · have := congrArg BinNode.depth (hwn.symm.trans hn)
        rw [hv_leaf.2] at this
        omega
    · have hwn : w.node = s := hrib_src w hrib
      have hw_cl : w.slot.isClique = true :=
        BagSlot.isTopEdge_imp_isClique (isRibDirected_topEdge'' hrib)
      refine ⟨?_, fun ⟨_, hp⟩ ↦ ?_⟩
      · rw [mem_subgraphVerts_iff, mem_subtreeNodes_iff, hwn]
        exact ⟨BinNode.anc_refl _, by omega⟩
      · cases hws : w.slot <;> simp [hws] at hw_cl hp

private lemma pred_of_leaf_adj_to_topEdge {l : ℕ} {s : BinNode (intervalHeight l)}
    (hs : IsSource l s) {u w : BlowUpVertex (intervalHeight l)}
    (hu : u.node = s ∧ u.slot.isTopEdge = true)
    (hw_leaf : IsLeafOfSubtree l s w.node)
    (hw_slot : (u.slot = .clique 0 ∧ w.slot.isTPred = true) ∨
      (u.slot = .clique 1 ∧ w.slot.isBPred = true)) :
    (graph l).Adj u w := by
  have hsr : IsSourceOfRank l s (sourceRank l s) := isSourceOfRank_sourceRank hs
  have h3 := three_le_intervalHeight hsr.one_le''
  rw [isLeafOfSubtree_iff] at hw_leaf
  have hne : u.node ≠ w.node := fun h ↦ by
    have := congrArg BinNode.depth h
    rw [hu.1, hw_leaf.2] at this
    omega
  have hmem : (u.depth, w.depth) ∈ nestedIntervals l := by
    rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def, hu.1, hw_leaf.2]
    exact hsr.mem''
  exact graph_adj_of_rib_slots'' (hu.1 ▸ hw_leaf.1) hne hmem hw_slot

private lemma no_exit_after_first_internal {l : ℕ} {s : BinNode (intervalHeight l)}
    (hs : IsSource l s) {u v : BlowUpVertex (intervalHeight l)}
    (Q : (graph l).Walk u v) (hQ : Q.IsInducedPath)
    (hu : u.node = s ∧ u.slot.isTopEdge = true)
    {i : ℕ} (hi_le : i ≤ Q.length) (hi_int : IsInternalInSubtree l s (Q.getVert i).node) :
    ∀ m : ℕ, i ≤ m → m ≤ Q.length →
      Q.getVert m ∈ subgraphVerts l s ∧
        ¬ ((Q.getVert m).node = s ∧ (Q.getVert m).slot.isPred = true) := by
  classical
  have hsr : IsSourceOfRank l s (sourceRank l s) := isSourceOfRank_sourceRank hs
  have h3 := three_le_intervalHeight hsr.one_le''
  have hi_pos : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exfalso
      rw [SimpleGraph.Walk.getVert_zero] at hi_int
      exact (isInternalInSubtree_iff.mp hi_int).2.1 hu.1.symm
    · exact hpos
  have hu_adj_ge2 : ∀ k : ℕ, 2 ≤ k → k ≤ Q.length → ¬ (graph l).Adj u (Q.getVert k) := by
    intro k hk hkle hadj
    have hadj0 : (graph l).Adj (Q.getVert 0) (Q.getVert k) := by simpa using hadj
    have := (hQ.adj_getVert_iff (Nat.zero_le _) hkle).mp hadj0
    omega
  by_contra hnot
  push Not at hnot
  let Out : Finset ℕ := (Finset.Icc i Q.length).filter fun m ↦
    ¬ (Q.getVert m ∈ subgraphVerts l s ∧
        ¬ ((Q.getVert m).node = s ∧ (Q.getVert m).slot.isPred = true))
  have hOut_ne : Out.Nonempty := by
    rcases hnot with ⟨m, him, hm_le, hm_out⟩
    exact ⟨m, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨him, hm_le⟩, fun ⟨h1, h2⟩ ↦ h2 (hm_out h1)⟩⟩
  let m : ℕ := Out.min' hOut_ne
  have hm_mem := Finset.mem_filter.mp (Out.min'_mem hOut_ne)
  have hm_bounds := Finset.mem_Icc.mp hm_mem.1
  have hm_out : ¬ (Q.getVert m ∈ subgraphVerts l s ∧
      ¬ ((Q.getVert m).node = s ∧ (Q.getVert m).slot.isPred = true)) := hm_mem.2
  have him : i < m := by
    rcases eq_or_lt_of_le hm_bounds.1 with heq | hlt
    · exfalso
      have hm_int : IsInternalInSubtree l s (Q.getVert m).node := by
        change IsInternalInSubtree l s (Q.getVert (Out.min' hOut_ne)).node
        rw [← heq]
        exact hi_int
      exact hm_out ((mem_subgraphVerts_sdiff_pred_iff hs).mpr (Or.inr hm_int))
    · exact hlt
  have hm1_in : Q.getVert (m - 1) ∈ subgraphVerts l s ∧
      ¬ ((Q.getVert (m - 1)).node = s ∧ (Q.getVert (m - 1)).slot.isPred = true) := by
    by_contra hnp
    have hm1_mem : m - 1 ∈ Out :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnp⟩
    have := Out.min'_le (m - 1) hm1_mem
    omega
  have hadj_m1 : (graph l).Adj (Q.getVert (m - 1)) (Q.getVert m) := by
    have h := Q.adj_getVert_succ (i := m - 1) (by omega)
    have heq : m - 1 + 1 = m := by omega
    rwa [heq] at h
  have hm1_sep : Q.getVert (m - 1) ∈ sepSet l s := by
    rcases (mem_subgraphVerts_sdiff_pred_iff hs).mp hm1_in with hsep | hint
    · exact hsep
    · exact False.elim (no_adj_internal_to_outside hs hint hm_out hadj_m1)
  have hm1_not_Ks :
      ¬ ((Q.getVert (m - 1)).node = s ∧ (Q.getVert (m - 1)).slot.isClique = true) := by
    rintro ⟨hnode, hcl⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt him) with hm1_gt_i | hm1_eq_i
    · have hm1_ge2 : 2 ≤ m - 1 := by omega
      have hne : u ≠ Q.getVert (m - 1) := fun heq ↦ by
        have hinj := hQ.isPath.getVert_injOn
          (show (0 : ℕ) ≤ Q.length by omega) (show m - 1 ≤ Q.length by omega)
          (Q.getVert_zero.trans heq)
        omega
      exact hu_adj_ge2 (m - 1) hm1_ge2 (by omega)
        (graph_adj_clique_of_ne'' (hu.1.trans hnode.symm)
          (BagSlot.isTopEdge_imp_isClique hu.2) hcl hne)
    · rw [← hm1_eq_i] at hnode
      exact (isInternalInSubtree_iff.mp hi_int).2.1 hnode.symm
  rw [mem_sepSet_iff] at hm1_sep
  have hm1_leaf : IsLeafOfSubtree l s (Q.getVert (m - 1)).node :=
    hm1_sep.resolve_left hm1_not_Ks
  have hm1_cl : (Q.getVert (m - 1)).slot.isClique = true := by
    rcases (Q.getVert (m - 1)).slot.isClique_or_isPred with hcl | hpr
    · exact hcl
    · exfalso
      rw [BagSlot.isPred_eq_true_iff] at hpr
      exact hm_out (leaf_tpred_adj_in_subgraph_or_internal hs hm1_leaf hpr hadj_m1)
  let t : BinNode (intervalHeight l) := (Q.getVert (m - 1)).node
  let Clq : Finset ℕ := (Finset.Icc i (m - 1)).filter fun r ↦
    (Q.getVert r).node = t ∧ (Q.getVert r).slot.isClique = true
  have hClq_ne : Clq.Nonempty :=
    ⟨m - 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl, hm1_cl⟩⟩
  let r : ℕ := Clq.min' hClq_ne
  have hr_mem := Finset.mem_filter.mp (Clq.min'_mem hClq_ne)
  have hr_bounds := Finset.mem_Icc.mp hr_mem.1
  have hr_node : (Q.getVert r).node = t := hr_mem.2.1
  have hr_cl : (Q.getVert r).slot.isClique = true := hr_mem.2.2
  have hir : i < r := by
    rcases eq_or_lt_of_le hr_bounds.1 with heq | hlt
    · exfalso
      have hi_leaf : IsLeafOfSubtree l s (Q.getVert i).node := by
        rw [heq, hr_node]
        exact hm1_leaf
      have h1 := (isLeafOfSubtree_iff.mp hi_leaf).2
      have h2 := (isInternalInSubtree_iff.mp hi_int).2.2
      omega
    · exact hlt
  have hr_min : ∀ q : ℕ, i ≤ q → q < r →
      ¬ ((Q.getVert q).node = t ∧ (Q.getVert q).slot.isClique = true) := by
    intro q hiq hqr hcl
    have hq_mem : q ∈ Clq := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hiq, by omega⟩, hcl⟩
    have := Clq.min'_le q hq_mem
    omega
  have hr1_in : Q.getVert (r - 1) ∈ subgraphVerts l s ∧
      ¬ ((Q.getVert (r - 1)).node = s ∧ (Q.getVert (r - 1)).slot.isPred = true) := by
    by_contra hnp
    have hmem : r - 1 ∈ Out :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnp⟩
    have := Out.min'_le (r - 1) hmem
    omega
  have hadj_r : (graph l).Adj (Q.getVert r) (Q.getVert (r - 1)) := by
    have h := Q.adj_getVert_succ (i := r - 1) (by omega)
    have heq : r - 1 + 1 = r := by omega
    rw [heq] at h
    exact h.symm
  have hr1_dep_le : (Q.getVert (r - 1)).depth ≤ t.depth := by
    have h1 := (mem_subtreeNodes_iff.mp (mem_subgraphVerts_iff.mp hr1_in.1)).2
    rw [← BlowUpVertex.depth_def, ← (isLeafOfSubtree_iff.mp hm1_leaf).2] at h1
    exact h1
  have hr1_bpred : (Q.getVert (r - 1)).node = t ∧ (Q.getVert (r - 1)).slot.isBPred = true := by
    obtain ⟨c, hc⟩ := (BagSlot.isClique_eq_true_iff _).mp hr_cl
    fin_cases c
    · rcases graph_adj_of_slot_isTopEdge (by simp [hc]) hadj_r with
          ⟨hn, hcl', _⟩ | ⟨hn, hbp⟩ | hlt_d
      · exact False.elim (hr_min (r - 1) (by omega) (by omega) ⟨hn.trans hr_node, hcl'⟩)
      · exact ⟨hn.trans hr_node, hbp⟩
      · exfalso; rw [BlowUpVertex.depth_def, hr_node] at hlt_d; omega
    · rcases graph_adj_of_slot_isTopEdge (by simp [hc]) hadj_r with
          ⟨hn, hcl', _⟩ | ⟨hn, hbp⟩ | hlt_d
      · exact False.elim (hr_min (r - 1) (by omega) (by omega) ⟨hn.trans hr_node, hcl'⟩)
      · exact ⟨hn.trans hr_node, hbp⟩
      · exfalso; rw [BlowUpVertex.depth_def, hr_node] at hlt_d; omega
    · rcases graph_adj_of_slot_clique_two hc hadj_r with ⟨hn, htop⟩ | ⟨hlt_d, _⟩
      · exact False.elim (hr_min (r - 1) (by omega) (by omega)
          ⟨hn.trans hr_node, BagSlot.isTopEdge_imp_isClique htop⟩)
      · exfalso; rw [BlowUpVertex.depth_def, hr_node] at hlt_d; omega
  have hr1_gt_i : i < r - 1 := by
    rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hir) with hlt | heq
    · exact hlt
    · exfalso
      have hi_leaf : IsLeafOfSubtree l s (Q.getVert i).node := by
        rw [heq, hr1_bpred.1]
        exact hm1_leaf
      have h1 := (isLeafOfSubtree_iff.mp hi_leaf).2
      have h2 := (isInternalInSubtree_iff.mp hi_int).2.2
      omega
  have hr1_leaf : IsLeafOfSubtree l s (Q.getVert (r - 1)).node := by
    rw [hr1_bpred.1]
    exact hm1_leaf
  rcases (BagSlot.isTopEdge_eq_true_iff u.slot).mp hu.2 with hu0 | hu1
  · obtain ⟨b, hrb⟩ := (BagSlot.isBPred_eq_true_iff _).mp hr1_bpred.2
    have hadj_r1 : (graph l).Adj (Q.getVert (r - 1)) (Q.getVert (r - 2)) := by
      have h := Q.adj_getVert_succ (i := r - 2) (by omega)
      have heq : r - 2 + 1 = r - 1 := by omega
      rw [heq] at h
      exact h.symm
    rcases graph_adj_of_slot_bpred hrb hadj_r1 with
        ⟨hn2, htp2⟩ | ⟨hn2, htop2⟩ | hrib2
    · have hr2_leaf : IsLeafOfSubtree l s (Q.getVert (r - 2)).node := by
        rw [hn2, hr1_bpred.1]; exact hm1_leaf
      have hr2_ge2 : 2 ≤ r - 2 := by
        by_contra hlt
        have hr2_eq1 : r - 2 = 1 := by omega
        have hi1 : i = 1 := by omega
        rw [hr2_eq1, ← hi1] at hr2_leaf
        have h1 := (isLeafOfSubtree_iff.mp hr2_leaf).2
        have h2 := (isInternalInSubtree_iff.mp hi_int).2.2
        omega
      exact hu_adj_ge2 (r - 2) hr2_ge2 (by omega)
        (pred_of_leaf_adj_to_topEdge hs hu hr2_leaf (Or.inl ⟨hu0, by simp [htp2]⟩))
    · exact hr_min (r - 2) (by omega) (by omega)
        ⟨hn2.trans hr1_bpred.1, BagSlot.isTopEdge_imp_isClique htop2⟩
    · have hrib_src : (Q.getVert (r - 2)).node = s := by
        have hm2 := isRibDirected_mem'' hrib2
        have hm1 : (s.depth, (Q.getVert (r - 1)).depth) ∈ nestedIntervals l := by
          rw [BlowUpVertex.depth_def, hr1_bpred.1, (isLeafOfSubtree_iff.mp hm1_leaf).2]
          exact hsr.mem''
        have hd_eq : (Q.getVert (r - 2)).depth = s.depth :=
          (nestedIntervals_distinct_endpoints hm2 hm1).2.2 rfl
        have hanc_r2 : (Q.getVert (r - 2)).node.Anc (Q.getVert (r - 1)).node :=
          isRibDirected_anc'' hrib2
        have hanc_s : s.Anc (Q.getVert (r - 1)).node := (isLeafOfSubtree_iff.mp hr1_leaf).1
        exact BinNode.eq_of_anc_of_depth_eq hanc_r2 hanc_s (by rw [← BlowUpVertex.depth_def, hd_eq])
      have hr2_ge2 : 2 ≤ r - 2 := by
        by_contra hlt
        have hi_eq : r - 2 = i := by omega
        rw [hi_eq] at hrib_src
        exact (isInternalInSubtree_iff.mp hi_int).2.1 hrib_src.symm
      have hne_u2 : u ≠ Q.getVert (r - 2) := fun heq ↦ by
        have hinj := hQ.isPath.getVert_injOn
          (show (0 : ℕ) ≤ Q.length by omega) (show r - 2 ≤ Q.length by omega)
          (Q.getVert_zero.trans heq)
        omega
      have hr2_cl : (Q.getVert (r - 2)).slot.isClique = true :=
        BagSlot.isTopEdge_imp_isClique (isRibDirected_topEdge'' hrib2)
      exact hu_adj_ge2 (r - 2) hr2_ge2 (by omega)
        (graph_adj_clique_of_ne'' (hu.1.trans hrib_src.symm)
          (BagSlot.isTopEdge_imp_isClique hu.2) hr2_cl hne_u2)
  · exact hu_adj_ge2 (r - 1) (by omega) (by omega)
      (pred_of_leaf_adj_to_topEdge hs hu hr1_leaf (Or.inr ⟨hu1, hr1_bpred.2⟩))

/-- Containment of a $Q$-special induced path starting at the top edge of $K^s$
(`eq:interval-subtree`): $V(Q) \subseteq V(G_\ell(s)) \setminus \pred(s)$. -/
theorem subset_subgraphVerts_sdiff_pred_of_isQSpecial {l : ℕ} {s : BinNode (intervalHeight l)}
    (hs : IsSource l s) {u v : BlowUpVertex (intervalHeight l)}
    (Q : (graph l).Walk u v) (hQ : Q.IsInducedPath)
    (hu : u.node = s ∧ u.slot.isTopEdge = true) (hsp : IsQSpecial l Q s) :
    ∀ w ∈ Q.support, w ∈ subgraphVerts l s ∧ ¬ (w.node = s ∧ w.slot.isPred = true) := by
  classical
  have hsr : IsSourceOfRank l s (sourceRank l s) := isSourceOfRank_sourceRank hs
  have h3 := three_le_intervalHeight hsr.one_le''
  let IntSet : Finset ℕ := (Finset.range (Q.length + 1)).filter fun m ↦
    IsInternalInSubtree l s (Q.getVert m).node
  have hInt_ne : IntSet.Nonempty := by
    obtain ⟨_, _, ⟨y, hy, hy_int⟩⟩ := (isQSpecial_iff.mp hsp)
    obtain ⟨m, rfl, hm_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hy
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hy_int⟩⟩
  let i : ℕ := IntSet.min' hInt_ne
  have hi_mem := Finset.mem_filter.mp (IntSet.min'_mem hInt_ne)
  have hi_le : i ≤ Q.length := by have := Finset.mem_range.mp hi_mem.1; omega
  have hi_int : IsInternalInSubtree l s (Q.getVert i).node := hi_mem.2
  have hi_pos : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with hi0 | hpos
    · exfalso
      rw [hi0, SimpleGraph.Walk.getVert_zero] at hi_int
      exact (isInternalInSubtree_iff.mp hi_int).2.1 hu.1.symm
    · exact hpos
  have hi_min : ∀ m : ℕ, m < i → ¬ IsInternalInSubtree l s (Q.getVert m).node := by
    intro m hmi hm_int
    have hmem : m ∈ IntSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm_int⟩
    have := IntSet.min'_le m hmem
    omega
  have hright : ∀ m : ℕ, i ≤ m → m ≤ Q.length →
      Q.getVert m ∈ subgraphVerts l s ∧
        ¬ ((Q.getVert m).node = s ∧ (Q.getVert m).slot.isPred = true) :=
    no_exit_after_first_internal hs Q hQ hu hi_le hi_int
  have hleft : ∀ m : ℕ, m < i →
      Q.getVert m ∈ subgraphVerts l s ∧
        ¬ ((Q.getVert m).node = s ∧ (Q.getVert m).slot.isPred = true) := by
    have hu_adj_ge2 : ∀ k : ℕ, 2 ≤ k → k ≤ Q.length → ¬ (graph l).Adj u (Q.getVert k) := by
      intro k hk hkle hadj
      have hadj0 : (graph l).Adj (Q.getVert 0) (Q.getVert k) := by simpa using hadj
      have := (hQ.adj_getVert_iff (Nat.zero_le _) hkle).mp hadj0
      omega
    by_contra hnot
    push Not at hnot
    let OutL : Finset ℕ := (Finset.range i).filter fun m ↦
      ¬ (Q.getVert m ∈ subgraphVerts l s ∧
          ¬ ((Q.getVert m).node = s ∧ (Q.getVert m).slot.isPred = true))
    have hOutL_ne : OutL.Nonempty := by
      rcases hnot with ⟨m, hmi, hm_out⟩
      exact ⟨m, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hmi, fun ⟨h1, h2⟩ ↦ h2 (hm_out h1)⟩⟩
    let p : ℕ := OutL.max' hOutL_ne
    have hp_mem := Finset.mem_filter.mp (OutL.max'_mem hOutL_ne)
    have hp_lt_i : p < i := Finset.mem_range.mp hp_mem.1
    have hp_out : ¬ (Q.getVert p ∈ subgraphVerts l s ∧
        ¬ ((Q.getVert p).node = s ∧ (Q.getVert p).slot.isPred = true)) := hp_mem.2
    have hu_in : u ∈ subgraphVerts l s ∧ ¬ (u.node = s ∧ u.slot.isPred = true) := by
      rw [mem_subgraphVerts_sdiff_pred_iff hs]
      left
      rw [mem_sepSet_iff]
      exact Or.inl ⟨hu.1, BagSlot.isTopEdge_imp_isClique hu.2⟩
    have hp_pos : 1 ≤ p := by
      rcases Nat.eq_zero_or_pos p with hp0 | hpos
      · rw [hp0, SimpleGraph.Walk.getVert_zero] at hp_out
        exact False.elim (hp_out hu_in)
      · exact hpos
    have hmid_sep : ∀ m : ℕ, p + 1 ≤ m → m ≤ i - 1 → Q.getVert m ∈ sepSet l s := by
      intro m hpm hmi
      have hm_in : Q.getVert m ∈ subgraphVerts l s ∧
          ¬ ((Q.getVert m).node = s ∧ (Q.getVert m).slot.isPred = true) := by
        by_contra hnp
        have hm_mem : m ∈ OutL := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnp⟩
        have := OutL.le_max' m hm_mem
        omega
      exact (mem_subgraphVerts_sdiff_pred_iff hs).mp hm_in |>.resolve_right (hi_min m (by omega))
    have hmid_not_Ks : ∀ m : ℕ, p + 1 ≤ m → m ≤ i - 1 →
        ¬ ((Q.getVert m).node = s ∧ (Q.getVert m).slot.isClique = true) := by
      intro m hpm hmi ⟨hn, hcl⟩
      have hne : u ≠ Q.getVert m := fun heq ↦ by
        have hinj := hQ.isPath.getVert_injOn
          (show (0 : ℕ) ≤ Q.length by omega) (show m ≤ Q.length by omega)
          (Q.getVert_zero.trans heq)
        omega
      exact hu_adj_ge2 m (by omega) (by omega)
        (graph_adj_clique_of_ne'' (hu.1.trans hn.symm)
          (BagSlot.isTopEdge_imp_isClique hu.2) hcl hne)
    have hmid_leaf : ∀ m : ℕ, p + 1 ≤ m → m ≤ i - 1 →
        IsLeafOfSubtree l s (Q.getVert m).node := fun m hpm hmi ↦
      (mem_sepSet_iff.mp (hmid_sep m hpm hmi)).resolve_left (hmid_not_Ks m hpm hmi)
    have hnot_p_plus : p + 1 ≠ i := by
      intro heq
      have hadj : (graph l).Adj (Q.getVert i) (Q.getVert p) := by
        have h := Q.adj_getVert_succ (i := p) (by omega)
        rw [heq] at h
        exact h.symm
      exact no_adj_internal_to_outside hs hi_int hp_out hadj
    have hp1_le_i1 : p + 1 ≤ i - 1 := by omega
    have hadj_p : (graph l).Adj (Q.getVert (p + 1)) (Q.getVert p) :=
      (Q.adj_getVert_succ (by omega)).symm
    have hp1_cl : (Q.getVert (p + 1)).slot.isClique = true := by
      rcases (Q.getVert (p + 1)).slot.isClique_or_isPred with hcl | hpr
      · exact hcl
      · exfalso
        rw [BagSlot.isPred_eq_true_iff] at hpr
        exact hp_out (leaf_tpred_adj_in_subgraph_or_internal hs
          (hmid_leaf (p + 1) le_rfl hp1_le_i1) hpr hadj_p)
    let ClqL : Finset ℕ := (Finset.Icc (p + 1) (i - 1)).filter fun r ↦
      (Q.getVert r).slot.isClique = true
    have hClqL_ne : ClqL.Nonempty :=
      ⟨p + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hp1_le_i1⟩, hp1_cl⟩⟩
    let r : ℕ := ClqL.max' hClqL_ne
    have hr_mem := Finset.mem_filter.mp (ClqL.max'_mem hClqL_ne)
    have hr_bounds := Finset.mem_Icc.mp hr_mem.1
    have hr_cl : (Q.getVert r).slot.isClique = true := hr_mem.2
    have hr_leaf : IsLeafOfSubtree l s (Q.getVert r).node :=
      hmid_leaf r hr_bounds.1 hr_bounds.2
    let t : BinNode (intervalHeight l) := (Q.getVert r).node
    have hr_lt_i1 : r < i - 1 := by
      rcases eq_or_lt_of_le hr_bounds.2 with heq | hlt
      · exfalso
        have hadj_i : (graph l).Adj (Q.getVert r) (Q.getVert i) := by
          have h := Q.adj_getVert_succ (i := r) (by omega)
          have heq' : r + 1 = i := by omega
          rwa [heq'] at h
        obtain ⟨c, hc⟩ := (BagSlot.isClique_eq_true_iff _).mp hr_cl
        have hi_dep_lt : (Q.getVert i).node.depth < (Q.getVert r).node.depth := by
          rw [(isLeafOfSubtree_iff.mp hr_leaf).2]
          exact (isInternalInSubtree_iff.mp hi_int).2.2
        fin_cases c
        · rcases graph_adj_of_slot_isTopEdge (by simp [hc]) hadj_i with
              ⟨hn, _, _⟩ | ⟨hn, _⟩ | hlt_d
          · rw [hn] at hi_dep_lt; omega
          · rw [hn] at hi_dep_lt; omega
          · rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def] at hlt_d; omega
        · rcases graph_adj_of_slot_isTopEdge (by simp [hc]) hadj_i with
              ⟨hn, _, _⟩ | ⟨hn, _⟩ | hlt_d
          · rw [hn] at hi_dep_lt; omega
          · rw [hn] at hi_dep_lt; omega
          · rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def] at hlt_d; omega
        · rcases graph_adj_of_slot_clique_two hc hadj_i with ⟨hn, _⟩ | ⟨hlt_d, _⟩
          · rw [hn] at hi_dep_lt; omega
          · rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def] at hlt_d; omega
      · exact hlt
    have hr_max : ∀ q : ℕ, r < q → q ≤ i - 1 → ¬ (Q.getVert q).slot.isClique = true := by
      intro q hrq hqi hcl
      have hq_mem : q ∈ ClqL :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hqi⟩, hcl⟩
      have := ClqL.le_max' q hq_mem
      omega
    have hadj_r : (graph l).Adj (Q.getVert r) (Q.getVert (r + 1)) :=
      Q.adj_getVert_succ (by omega)
    have hr1_dep_le : (Q.getVert (r + 1)).depth ≤ (Q.getVert r).depth := by
      have h1 := (isLeafOfSubtree_iff.mp (hmid_leaf (r + 1) (by omega) (by omega))).2
      have h2 := (isLeafOfSubtree_iff.mp hr_leaf).2
      rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def, h1, ← h2]
    have hr1_bpred : (Q.getVert (r + 1)).node = t ∧ (Q.getVert (r + 1)).slot.isBPred = true := by
      obtain ⟨c, hc⟩ := (BagSlot.isClique_eq_true_iff _).mp hr_cl
      fin_cases c
      · rcases graph_adj_of_slot_isTopEdge (by simp [hc]) hadj_r with
            ⟨hn, hcl', _⟩ | ⟨hn, hbp⟩ | hlt_d
        · exact False.elim (hr_max (r + 1) (Nat.lt_succ_self r) (by omega) hcl')
        · exact ⟨hn, hbp⟩
        · exfalso; omega
      · rcases graph_adj_of_slot_isTopEdge (by simp [hc]) hadj_r with
            ⟨hn, hcl', _⟩ | ⟨hn, hbp⟩ | hlt_d
        · exact False.elim (hr_max (r + 1) (Nat.lt_succ_self r) (by omega) hcl')
        · exact ⟨hn, hbp⟩
        · exfalso; omega
      · rcases graph_adj_of_slot_clique_two hc hadj_r with ⟨hn, htop⟩ | ⟨hlt_d, _⟩
        · exact False.elim (hr_max (r + 1) (Nat.lt_succ_self r) (by omega)
            (BagSlot.isTopEdge_imp_isClique htop))
        · exfalso; omega
    have hr1_leaf : IsLeafOfSubtree l s (Q.getVert (r + 1)).node := by
      rw [hr1_bpred.1]
      exact hr_leaf
    rcases (BagSlot.isTopEdge_eq_true_iff u.slot).mp hu.2 with hu0 | hu1
    · have hr1_lt_i1 : r + 1 < i - 1 := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr_lt_i1) with heq | hlt
        · exfalso
          have hadj_i : (graph l).Adj (Q.getVert (r + 1)) (Q.getVert i) := by
            have h := Q.adj_getVert_succ (i := r + 1) (by omega)
            have heq' : r + 1 + 1 = i := by omega
            rwa [heq'] at h
          obtain ⟨b, hrb⟩ := (BagSlot.isBPred_eq_true_iff _).mp hr1_bpred.2
          rcases graph_adj_of_slot_bpred hrb hadj_i with
              ⟨hn, _⟩ | ⟨hn, _⟩ | hrib
          · have hi_leaf : IsLeafOfSubtree l s (Q.getVert i).node := by
              rw [hn]
              exact hr1_leaf
            have h1 := (isLeafOfSubtree_iff.mp hi_leaf).2
            have h2 := (isInternalInSubtree_iff.mp hi_int).2.2
            omega
          · have hi_leaf : IsLeafOfSubtree l s (Q.getVert i).node := by
              rw [hn]
              exact hr1_leaf
            have h1 := (isLeafOfSubtree_iff.mp hi_leaf).2
            have h2 := (isInternalInSubtree_iff.mp hi_int).2.2
            omega
          · have h_src : (Q.getVert i).node = s := by
              have hmi := isRibDirected_mem'' hrib
              have hm1 : (s.depth, (Q.getVert (r + 1)).depth) ∈ nestedIntervals l := by
                rw [BlowUpVertex.depth_def, (isLeafOfSubtree_iff.mp hr1_leaf).2]
                exact hsr.mem''
              have hd_eq : (Q.getVert i).depth = s.depth :=
                (nestedIntervals_distinct_endpoints hmi hm1).2.2 rfl
              exact BinNode.eq_of_anc_of_depth_eq (isRibDirected_anc'' hrib)
                (isLeafOfSubtree_iff.mp hr1_leaf).1 (by rw [← BlowUpVertex.depth_def, hd_eq])
            exact (isInternalInSubtree_iff.mp hi_int).2.1 h_src.symm
        · exact hlt
      obtain ⟨b, hrb⟩ := (BagSlot.isBPred_eq_true_iff _).mp hr1_bpred.2
      have hadj_r2 : (graph l).Adj (Q.getVert (r + 1)) (Q.getVert (r + 2)) :=
        Q.adj_getVert_succ (by omega)
      rcases graph_adj_of_slot_bpred hrb hadj_r2 with
          ⟨hn2, htp2⟩ | ⟨hn2, htop2⟩ | hrib2
      · have hr2_leaf : IsLeafOfSubtree l s (Q.getVert (r + 2)).node := by
          rw [hn2]
          exact hr1_leaf
        exact hu_adj_ge2 (r + 2) (by omega) (by omega)
          (pred_of_leaf_adj_to_topEdge hs hu hr2_leaf (Or.inl ⟨hu0, by simp [htp2]⟩))
      · exact hr_max (r + 2) (by omega) (by omega) (BagSlot.isTopEdge_imp_isClique htop2)
      · have h_src : (Q.getVert (r + 2)).node = s := by
          have hm2 := isRibDirected_mem'' hrib2
          have hm1 : (s.depth, (Q.getVert (r + 1)).depth) ∈ nestedIntervals l := by
            rw [BlowUpVertex.depth_def, (isLeafOfSubtree_iff.mp hr1_leaf).2]
            exact hsr.mem''
          have hd_eq : (Q.getVert (r + 2)).depth = s.depth :=
            (nestedIntervals_distinct_endpoints hm2 hm1).2.2 rfl
          exact BinNode.eq_of_anc_of_depth_eq (isRibDirected_anc'' hrib2)
            (isLeafOfSubtree_iff.mp hr1_leaf).1 (by rw [← BlowUpVertex.depth_def, hd_eq])
        exact hmid_not_Ks (r + 2) (by omega) (by omega)
          ⟨h_src, BagSlot.isTopEdge_imp_isClique (isRibDirected_topEdge'' hrib2)⟩
    · exact hu_adj_ge2 (r + 1) (by omega) (by omega)
        (pred_of_leaf_adj_to_topEdge hs hu hr1_leaf (Or.inr ⟨hu1, hr1_bpred.2⟩))
  intro w hw
  obtain ⟨m, rfl, hm_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw
  rcases lt_or_ge m i with hmi | him
  · exact hleft m hmi
  · exact hright m him hm_le

/-! ### 2. At Most Two $Q$-Special Sources of Fixed Rank (`lem:twosou`) and Main Bound -/

/-- Decidability of `IsQSpecial`. -/
instance instDecidablePredIsQSpecial (l : ℕ) {u v : BlowUpVertex (intervalHeight l)}
    (Q : (graph l).Walk u v) : DecidablePred (IsQSpecial l Q) := fun s ↦
  decidable_of_iff
    (IsSource l s ∧
      Q.support.any (fun x ↦ decide (x.node = s ∧ x.slot.isTopEdge = true)) = true ∧
      Q.support.any (fun y ↦ decide (IsInternalInSubtree l s y.node)) = true)
    (by
      rw [isQSpecial_iff]
      simp [List.any_eq_true])

private lemma not_mem_subtreeNodes_of_same_rank {l : ℕ} {s₁ s₂ : BinNode (intervalHeight l)}
    {a : ℕ} (h1 : IsSourceOfRank l s₁ a) (h2 : IsSourceOfRank l s₂ a) (hne : s₁ ≠ s₂) :
    s₁ ∉ subtreeNodes l s₂ := by
  intro hmem
  rw [mem_subtreeNodes_iff, sourceRank_eq_of_isSourceOfRank h2] at hmem
  have hlt : s₂.depth < s₁.depth := BinNode.depth_lt_of_anc_ne hmem.1 hne.symm
  have h_eq_or_lt : s₁.depth = s₂.depth + intervalHeight a - 1 ∨
      s₁.depth < s₂.depth + intervalHeight a - 1 := eq_or_lt_of_le hmem.2
  rcases h_eq_or_lt with heq | hlt2
  · exact (nestedIntervals_distinct_endpoints h1.mem'' h2.mem'').1 heq
  · have h3 := three_le_intervalHeight h1.one_le''
    exact nestedIntervals_noncrossing h2.mem'' h1.mem'' ⟨hlt, hlt2, by omega⟩

private lemma isQSpecial_side_subgraph {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (Q : (graph l).Walk u v) (hQ : Q.IsInducedPath)
    {s : BinNode (intervalHeight l)} (hsp : IsQSpecial l Q s)
    {i : ℕ} (_hi_le : i ≤ Q.length)
    (hi : (Q.getVert i).node = s ∧ (Q.getVert i).slot.isTopEdge = true) :
    (∀ m ≤ i, Q.getVert m ∈ subgraphVerts l s) ∨
      (∀ m, i ≤ m → m ≤ Q.length → Q.getVert m ∈ subgraphVerts l s) := by
  obtain ⟨hs, _, ⟨y, hy_supp, hy_int⟩⟩ := isQSpecial_iff.mp hsp
  obtain ⟨my, rfl, hmy_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hy_supp
  rcases le_total my i with hmy_i | hi_my
  · left
    let QL := (Q.take i).reverse
    have hQL_ind : QL.IsInducedPath := (hQ.take i).reverse
    have hQL_sp : IsQSpecial l QL s := isQSpecial_iff.mpr
      ⟨hs, ⟨Q.getVert i, QL.start_mem_support, hi⟩,
        ⟨Q.getVert my, walk_getVert_take_reverse_mem_support'' Q hmy_i, hy_int⟩⟩
    have hsub := subset_subgraphVerts_sdiff_pred_of_isQSpecial hs QL hQL_ind hi hQL_sp
    intro m hm_i
    exact (hsub (Q.getVert m) (walk_getVert_take_reverse_mem_support'' Q hm_i)).1
  · right
    let QR := Q.drop i
    have hQR_ind : QR.IsInducedPath := hQ.drop i
    have hmy_supp : Q.getVert my ∈ QR.support := by
      rw [show my = i + (my - i) by omega, ← SimpleGraph.Walk.drop_getVert Q i (my - i)]
      exact SimpleGraph.Walk.getVert_mem_support _ (my - i)
    have hQR_sp : IsQSpecial l QR s := isQSpecial_iff.mpr
      ⟨hs, ⟨Q.getVert i, QR.start_mem_support, hi⟩, ⟨Q.getVert my, hmy_supp, hy_int⟩⟩
    have hsub := subset_subgraphVerts_sdiff_pred_of_isQSpecial hs QR hQR_ind hi hQR_sp
    intro m him hm_le
    have hm_supp : Q.getVert m ∈ QR.support := by
      rw [show m = i + (m - i) by omega, ← SimpleGraph.Walk.drop_getVert Q i (m - i)]
      exact SimpleGraph.Walk.getVert_mem_support _ (m - i)
    exact (hsub (Q.getVert m) hm_supp).1

/-- At most two sources of rank `a` in $B_\ell$ can be $Q$-special for an induced path `Q`
(`lem:twosou`). -/
theorem card_isQSpecial_of_rank_le_two {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (Q : (graph l).Walk u v) (hQ : Q.IsInducedPath) (a : ℕ) :
    ((Finset.univ : Finset (BinNode (intervalHeight l))).filter fun s ↦
      IsQSpecial l Q s ∧ sourceRank l s = a).card ≤ 2 := by
  classical
  let S : Finset (BinNode (intervalHeight l)) :=
    Finset.univ.filter fun s ↦ IsQSpecial l Q s ∧ sourceRank l s = a
  change S.card ≤ 2
  have hs_spec : ∀ s ∈ S,
      ∃ i ≤ Q.length, (Q.getVert i).node = s ∧ (Q.getVert i).slot.isTopEdge = true := by
    intro s hs
    obtain ⟨_, ⟨x, hx, hxn, hxt⟩, _⟩ := isQSpecial_iff.mp (Finset.mem_filter.mp hs).2.1
    obtain ⟨i, rfl, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    exact ⟨i, hi_le, hxn, hxt⟩
  have hside : ∀ s : BinNode (intervalHeight l),
      s ∈ S →
        ∃ b : Bool,
          (∃ i ≤ Q.length, (Q.getVert i).node = s ∧ (Q.getVert i).slot.isTopEdge = true ∧
            ((b = true ∧ ∀ m ≤ i, Q.getVert m ∈ subgraphVerts l s) ∨
             (b = false ∧ ∀ m, i ≤ m → m ≤ Q.length → Q.getVert m ∈ subgraphVerts l s))) := by
    intro s hs
    obtain ⟨i, hi_le, hsn, hst⟩ := hs_spec s hs
    rcases isQSpecial_side_subgraph Q hQ (Finset.mem_filter.mp hs).2.1 hi_le ⟨hsn, hst⟩ with
        hL | hR
    · exact ⟨true, i, hi_le, hsn, hst, Or.inl ⟨rfl, hL⟩⟩
    · exact ⟨false, i, hi_le, hsn, hst, Or.inr ⟨rfl, hR⟩⟩
  let tag : BinNode (intervalHeight l) → Bool := fun s ↦
    if hs : s ∈ S then (hside s hs).choose else false
  have hcard_le : S.card ≤ (Finset.univ : Finset Bool).card := by
    refine Finset.card_le_card_of_injOn tag (fun _ _ ↦ Finset.mem_univ _) ?_
    intro s₁ hs₁ s₂ hs₂ htag
    by_contra hne
    have h₁ := (hside s₁ hs₁).choose_spec
    have h₂ := (hside s₂ hs₂).choose_spec
    change tag s₁ = tag s₂ at htag
    dsimp only [tag] at htag
    rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_coe.mp hs₁)),
      dite_eq_left_of_eq_true (eq_true (Finset.mem_coe.mp hs₂))] at htag
    obtain ⟨i₁, hi₁_le, hi₁_n, _, hs₁_side⟩ := h₁
    obtain ⟨i₂, hi₂_le, hi₂_n, _, hs₂_side⟩ := h₂
    have hsr₁ : IsSourceOfRank l s₁ a := by
      have hmem := Finset.mem_filter.mp hs₁
      rw [← hmem.2.2]
      exact isSourceOfRank_sourceRank (isQSpecial_iff.mp hmem.2.1).1
    have hsr₂ : IsSourceOfRank l s₂ a := by
      have hmem := Finset.mem_filter.mp hs₂
      rw [← hmem.2.2]
      exact isSourceOfRank_sourceRank (isQSpecial_iff.mp hmem.2.1).1
    rcases hs₁_side with ⟨hb₁, hL₁⟩ | ⟨hb₁, hR₁⟩ <;>
      rcases hs₂_side with ⟨hb₂, hL₂⟩ | ⟨hb₂, hR₂⟩
    · rcases le_total i₁ i₂ with hi₁₂ | hi₂₁
      · have hmem := hL₂ i₁ hi₁₂
        rw [mem_subgraphVerts_iff, hi₁_n] at hmem
        exact not_mem_subtreeNodes_of_same_rank hsr₁ hsr₂ hne hmem
      · have hmem := hL₁ i₂ hi₂₁
        rw [mem_subgraphVerts_iff, hi₂_n] at hmem
        exact not_mem_subtreeNodes_of_same_rank hsr₂ hsr₁ (Ne.symm hne) hmem
    · rw [hb₁, hb₂] at htag; cases htag
    · rw [hb₁, hb₂] at htag; cases htag
    · rcases le_total i₁ i₂ with hi₁₂ | hi₂₁
      · have hmem := hR₁ i₂ hi₁₂ hi₂_le
        rw [mem_subgraphVerts_iff, hi₂_n] at hmem
        exact not_mem_subtreeNodes_of_same_rank hsr₂ hsr₁ (Ne.symm hne) hmem
      · have hmem := hR₂ i₁ hi₂₁ hi₁_le
        rw [mem_subgraphVerts_iff, hi₁_n] at hmem
        exact not_mem_subtreeNodes_of_same_rank hsr₁ hsr₂ hne hmem
  rw [Finset.card_univ, Fintype.card_bool] at hcard_le
  exact hcard_le

private lemma nat_interval_split_bound {A : Finset ℕ} {B : ℕ} (hB : 0 < B) :
    ∀ m : ℕ, (∀ a b : ℕ, a ≤ b → b < m → (∀ i, a ≤ i → i ≤ b → i ∉ A) → b - a + 1 ≤ B) →
      m ≤ (A ∩ Finset.range m).card * (B + 1) + B := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hgap
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · omega
    · by_cases hne : (A ∩ Finset.range m).Nonempty
      · let a : ℕ := (A ∩ Finset.range m).max' hne
        have ha_mem := Finset.mem_inter.mp (Finset.max'_mem (A ∩ Finset.range m) hne)
        have ha_lt : a < m := Finset.mem_range.mp ha_mem.2
        have ha_ih := ih a ha_lt (fun x y hxy hy hdisj ↦ hgap x y hxy (hy.trans ha_lt) hdisj)
        have hsub : A ∩ Finset.range a ⊂ A ∩ Finset.range m := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨a, Finset.mem_inter.mpr ⟨ha_mem.1, Finset.mem_range.mpr ha_lt⟩, fun h ↦ ?_⟩
            have := Finset.mem_range.mp (Finset.mem_inter.mp h).2
            omega
          · exact Finset.inter_subset_inter_left (Finset.range_mono ha_lt.le)
        have hcard_lt : (A ∩ Finset.range a).card + 1 ≤ (A ∩ Finset.range m).card :=
          Finset.card_lt_card hsub
        have htail : m - (a + 1) ≤ B := by
          by_cases hfull : a + 1 = m
          · omega
          · have hdisj : ∀ i, a + 1 ≤ i → i ≤ m - 1 → i ∉ A := fun i hai him hiA ↦ by
              have hi_mem : i ∈ A ∩ Finset.range m :=
                Finset.mem_inter.mpr ⟨hiA, Finset.mem_range.mpr (by omega)⟩
              have := (A ∩ Finset.range m).le_max' i hi_mem
              omega
            have hg := hgap (a + 1) (m - 1) (by omega) (by omega) hdisj
            omega
        calc
          m = a + 1 + (m - (a + 1)) := by omega
          _ ≤ (A ∩ Finset.range a).card * (B + 1) + B + 1 + B := by omega
          _ = ((A ∩ Finset.range a).card + 1) * (B + 1) + B := by
            rw [Nat.add_mul, Nat.one_mul]
            omega
          _ ≤ (A ∩ Finset.range m).card * (B + 1) + B :=
            Nat.add_le_add_right (Nat.mul_le_mul_right (B + 1) hcard_lt) B
      · have hdisj : ∀ i, 0 ≤ i → i ≤ m - 1 → i ∉ A := fun i _ him hiA ↦
          hne ⟨i, Finset.mem_inter.mpr ⟨hiA, Finset.mem_range.mpr (by omega)⟩⟩
        have hg := hgap 0 (m - 1) (Nat.zero_le _) (by omega) hdisj
        omega

/-- Quadratic upper bound on the order of every induced path in $G_\ell$ (`cl:elldeux`):
for every `l ≥ 1`, every induced path `Q` in `graph l` has `Q.support.length ≤ 12719 * l ^ 2`. -/
theorem isInducedPath_support_length_le {l : ℕ} (hl : 1 ≤ l)
    {u v : BlowUpVertex (intervalHeight l)} (Q : (graph l).Walk u v) (hQ : Q.IsInducedPath) :
    Q.support.length ≤ 12719 * l ^ 2 := by
  classical
  let S : Finset (BinNode (intervalHeight l)) := Finset.univ.filter fun s ↦ IsQSpecial l Q s
  have hS_card : S.card ≤ 2 * l := by
    have hsub : S ⊆ (Finset.Icc 1 l).biUnion fun a ↦
        (Finset.univ : Finset (BinNode (intervalHeight l))).filter fun s ↦
          IsQSpecial l Q s ∧ sourceRank l s = a := by
      intro s hs
      have hsp : IsQSpecial l Q s := (Finset.mem_filter.mp hs).2
      have hsr := isSourceOfRank_sourceRank (isQSpecial_iff.mp hsp).1
      rw [Finset.mem_biUnion]
      exact ⟨sourceRank l s, Finset.mem_Icc.mpr ⟨hsr.one_le'', hsr.le_l''⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp, rfl⟩⟩
    calc
      S.card ≤ ∑ a ∈ Finset.Icc 1 l, ((Finset.univ : Finset (BinNode (intervalHeight l))).filter
            fun s ↦ IsQSpecial l Q s ∧ sourceRank l s = a).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ Finset.Icc 1 l, 2 :=
          Finset.sum_le_sum fun a _ ↦ card_isQSpecial_of_rank_le_two Q hQ a
      _ = 2 * l := by simp [Nat.mul_comm]
  let A : Finset ℕ := (Finset.range (Q.length + 1)).filter fun i ↦ (Q.getVert i).node ∈ S
  have hA_card : A.card ≤ 14 * l := by
    have hinj : Set.InjOn Q.getVert (A : Set ℕ) := fun i hi j hj heq ↦ by
      have hi_lt : i ≤ Q.length := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega
      have hj_lt : j ≤ Q.length := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
      exact hQ.isPath.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) heq
    have himg : A.image Q.getVert ⊆
        S.biUnion fun s ↦
          Finset.univ.filter fun w : BlowUpVertex (intervalHeight l) ↦ w.node = s := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      rw [Finset.mem_biUnion]
      exact ⟨(Q.getVert i).node, (Finset.mem_filter.mp hi).2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    calc
      A.card = (A.image Q.getVert).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (S.biUnion fun s ↦ Finset.univ.filter
            fun w : BlowUpVertex (intervalHeight l) ↦ w.node = s).card :=
          Finset.card_le_card himg
      _ ≤ ∑ s ∈ S, (Finset.univ.filter
            fun w : BlowUpVertex (intervalHeight l) ↦ w.node = s).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ S, 7 := Finset.sum_le_sum fun s _ ↦ card_bag_le s
      _ = S.card * 7 := by simp
      _ ≤ 14 * l := by omega
  have hgap : ∀ a b : ℕ, a ≤ b → b < Q.length + 1 → (∀ i, a ≤ i → i ≤ b → i ∉ A) →
      b - a + 1 ≤ 847 * l := by
    intro a b hab hb hdisj
    let Q' := (Q.drop a).take (b - a)
    have hQ'_ind : Q'.IsInducedPath :=
      SimpleGraph.Walk.isInducedPath_of_isSubwalk (walk_drop_take_isSubwalk'' Q a (b - a)) hQ
    have hQ'_len : Q'.support.length = b - a + 1 := by
      rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.take_length,
        SimpleGraph.Walk.drop_length]
      omega
    have hQ'_no : ∀ s : BinNode (intervalHeight l), ¬ IsQSpecial l Q' s := by
      intro s hsp'
      have hsp : IsQSpecial l Q s := hsp'.mono_subwalk (walk_drop_take_isSubwalk'' Q a (b - a))
      obtain ⟨_, ⟨x, hx_supp, hxn, _⟩, _⟩ := isQSpecial_iff.mp hsp'
      obtain ⟨i, hai, hib, rfl⟩ := walk_drop_take_support_sub'' Q hab hx_supp
      apply hdisj i hai hib
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [hxn]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp⟩
    have hlen := length_le_of_no_isQSpecial hl Q' hQ'_ind hQ'_no
    omega
  have hbound := nat_interval_split_bound (A := A) (B := 847 * l) (by omega)
    (Q.length + 1) hgap
  have hA_inter : (A ∩ Finset.range (Q.length + 1)).card ≤ 14 * l :=
    (Finset.card_le_card Finset.inter_subset_left).trans hA_card
  rw [SimpleGraph.Walk.length_support]
  have h1 : (A ∩ Finset.range (Q.length + 1)).card * (847 * l + 1) ≤ (14 * l) * (847 * l + 1) :=
    Nat.mul_le_mul_right _ hA_inter
  have hll : l ≤ l ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right l hl
  have hmul : (14 * l) * (847 * l) = 11858 * l ^ 2 := by
    rw [sq, Nat.mul_assoc 14 l (847 * l), Nat.mul_left_comm l 847 l,
      ← Nat.mul_assoc 14 847 (l * l)]
  have hpow : (14 * l) * (847 * l + 1) + 847 * l = 11858 * l ^ 2 + 861 * l := by
    rw [Nat.mul_add, Nat.mul_one, hmul]
    omega
  have h861 : 861 * l ≤ 861 * l ^ 2 := Nat.mul_le_mul_left 861 hll
  omega

end Papers.arxiv_2304_09679
