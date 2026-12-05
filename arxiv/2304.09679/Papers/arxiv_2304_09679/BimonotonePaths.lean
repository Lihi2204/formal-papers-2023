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

public import Papers.arxiv_2304_09679.RibsAndTau

/-!
# Bimonotone Walks and Linear Induced-Path Bound (`lem:bluegreen`)

This module formalizes the first half of Section 6 of Defrain–Raymond
(`arXiv:2304.09679`), showing under standard Lean axioms that an induced path in $G_\ell$ with
no $Q$-special source is bimonotone (`claim:bimonotone`), has monotone $\tau$ on its two halves
(`claim:tau-increasing`, `claim:tau-increasing2`), and therefore has order at most $847 \cdot \ell$
(`lem:bluegreen`).

## Main declarations

- `Papers.arxiv_2304_09679.IsMonotoneWalk`,
  `Papers.arxiv_2304_09679.IsBimonotoneWalk`:
  monotone and bimonotone walks with respect to tree depth.
- `Papers.arxiv_2304_09679.bimonotone_of_no_isQSpecial`:
  every induced path without a $Q$-special source is bimonotone (`claim:bimonotone`).
- `Papers.arxiv_2304_09679.tau_nondecreasing_right`,
  `Papers.arxiv_2304_09679.tau_nonincreasing_left`:
  monotonicity of $\tau$ along the two monotone halves (`claim:tau-increasing`,
  `claim:tau-increasing2`).
- `Papers.arxiv_2304_09679.length_le_of_no_isQSpecial`:
  linear bound $|Q| \le 847 \cdot \ell$ when no source is $Q$-special (`lem:bluegreen`).

## Source correspondence

- `\label{sec:smallip}`: `Papers.arxiv_2304_09679.IsMonotoneWalk`,
  `Papers.arxiv_2304_09679.IsBimonotoneWalk`.
- `\label{claim:bimonotone}`: `Papers.arxiv_2304_09679.bimonotone_of_no_isQSpecial`.
- `\label{claim:tau-increasing}`: `Papers.arxiv_2304_09679.tau_nondecreasing_right`.
- `\label{claim:tau-increasing2}`: `Papers.arxiv_2304_09679.tau_nonincreasing_left`.
- `\label{lem:bluegreen}`: `Papers.arxiv_2304_09679.length_le_of_no_isQSpecial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09679

/-! ### Private API Unpackers and Walk Indexing Helpers -/

private lemma IsSourceOfRank.one_le' {l : ℕ} {s : BinNode (intervalHeight l)} {a : ℕ}
    (h : IsSourceOfRank l s a) : 1 ≤ a :=
  (isSourceOfRank_def l s a ▸ h).1

private lemma isRibDirected_anc' {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (h : isRibDirected l u v) : u.node.Anc v.node :=
  (isRibDirected_def l u v ▸ h).1

private lemma isRibDirected_mem' {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (h : isRibDirected l u v) : (u.depth, v.depth) ∈ nestedIntervals l :=
  (isRibDirected_def l u v ▸ h).2.2.1

private lemma isRibDirected_slots' {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (h : isRibDirected l u v) :
    (u.slot = .clique 0 ∧ v.slot.isTPred = true) ∨
      (u.slot = .clique 1 ∧ v.slot.isBPred = true) :=
  (isRibDirected_def l u v ▸ h).2.2.2

private lemma isRibDirected_topEdge' {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (h : isRibDirected l u v) : u.slot.isTopEdge = true := by
  rcases isRibDirected_slots' h with ⟨h0, _⟩ | ⟨h1, _⟩
  · simp [h0]
  · simp [h1]

private lemma graph_adj_clique_of_ne' {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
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

private lemma walk_drop_take_support_sub' {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) {a b : ℕ} (hab : a ≤ b)
    {w : V} (hw : w ∈ ((p.drop a).take (b - a)).support) :
    ∃ i : ℕ, a ≤ i ∧ i ≤ b ∧ w = p.getVert i := by
  obtain ⟨j, hj_eq, hj_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw
  rw [SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length] at hj_le
  have hj_sub : j ≤ b - a := hj_le.trans (min_le_left _ _)
  refine ⟨a + j, by omega, by omega, ?_⟩
  rw [← hj_eq, SimpleGraph.Walk.take_getVert, SimpleGraph.Walk.drop_getVert,
    Nat.min_eq_right hj_sub]

private lemma walk_drop_take_isSubwalk' {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (a m : ℕ) :
    ((p.drop a).take m).IsSubwalk p :=
  ((p.drop a).isSubwalk_take m).trans (p.isSubwalk_drop a)

/-! ### 1. Monotone and Bimonotone Walks (`sec:smallip`) -/

/-- A walk `Q` in $G_\ell$ is *monotone* if the tree depth $\depth(v_i)$ is non-decreasing
along `Q` (`sec:smallip`). -/
def IsMonotoneWalk (l : ℕ) {u v : BlowUpVertex (intervalHeight l)}
    (Q : (graph l).Walk u v) : Prop :=
  ∀ ⦃i j : ℕ⦄, i < j → j ≤ Q.length → (Q.getVert i).depth ≤ (Q.getVert j).depth

/-- Definitional expansion of `IsMonotoneWalk`. -/
theorem isMonotoneWalk_def (l : ℕ) {u v : BlowUpVertex (intervalHeight l)}
    (Q : (graph l).Walk u v) :
    IsMonotoneWalk l Q =
      (∀ ⦃i j : ℕ⦄, i < j → j ≤ Q.length → (Q.getVert i).depth ≤ (Q.getVert j).depth) := by
  dsimp [IsMonotoneWalk]

/-- Non-strict index characterization of `IsMonotoneWalk`. -/
theorem isMonotoneWalk_iff_le {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    {Q : (graph l).Walk u v} :
    IsMonotoneWalk l Q ↔
      ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Q.length → (Q.getVert i).depth ≤ (Q.getVert j).depth := by
  refine ⟨fun h i j hij hj ↦ ?_, fun h i j hij hj ↦ h hij.le hj⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact h hlt hj

/-- A walk `Q = v_0 ... v_N` in $G_\ell$ is *bimonotone* if there exists `k ≤ Q.length` such
that both `(Q.take k).reverse` (`v_k ... v_0`) and `Q.drop k` (`v_k ... v_N`) are monotone
(`sec:smallip`). -/
def IsBimonotoneWalk (l : ℕ) {u v : BlowUpVertex (intervalHeight l)}
    (Q : (graph l).Walk u v) : Prop :=
  ∃ k ≤ Q.length, IsMonotoneWalk l (Q.take k).reverse ∧ IsMonotoneWalk l (Q.drop k)

/-- Definitional expansion of `IsBimonotoneWalk`. -/
theorem isBimonotoneWalk_def (l : ℕ) {u v : BlowUpVertex (intervalHeight l)}
    (Q : (graph l).Walk u v) :
    IsBimonotoneWalk l Q =
      (∃ k ≤ Q.length, IsMonotoneWalk l (Q.take k).reverse ∧ IsMonotoneWalk l (Q.drop k)) := by
  dsimp [IsBimonotoneWalk]

/-- Coordinate characterization of `IsBimonotoneWalk` on `Q.getVert`. -/
theorem isBimonotoneWalk_iff {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    {Q : (graph l).Walk u v} :
    IsBimonotoneWalk l Q ↔
      ∃ k ≤ Q.length,
        (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ k → (Q.getVert j).depth ≤ (Q.getVert i).depth) ∧
        (∀ ⦃i j : ℕ⦄, k ≤ i → i ≤ j → j ≤ Q.length →
          (Q.getVert i).depth ≤ (Q.getVert j).depth) := by
  constructor
  · rintro ⟨k, hk, hL, hR⟩
    rw [isMonotoneWalk_iff_le] at hL hR
    refine ⟨k, hk, fun i j hij hjk ↦ ?_, fun i j hki hij hj ↦ ?_⟩
    · have hlen : (Q.take k).length = k := by
        rw [SimpleGraph.Walk.take_length]; omega
      have h1 := hL (i := k - j) (j := k - i) (by omega)
        (by rw [SimpleGraph.Walk.length_reverse, hlen]; omega)
      rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse, hlen,
        SimpleGraph.Walk.take_getVert, SimpleGraph.Walk.take_getVert,
        Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)] at h1
      have ha : k - (k - j) = j := by omega
      have hb : k - (k - i) = i := by omega
      rwa [ha, hb] at h1
    · have h1 := hR (i := i - k) (j := j - k) (by omega)
        (by rw [SimpleGraph.Walk.drop_length]; omega)
      rw [SimpleGraph.Walk.drop_getVert, SimpleGraph.Walk.drop_getVert] at h1
      have ha : k + (i - k) = i := by omega
      have hb : k + (j - k) = j := by omega
      rwa [ha, hb] at h1
  · rintro ⟨k, hk, hL, hR⟩
    refine ⟨k, hk, isMonotoneWalk_iff_le.mpr ?_, isMonotoneWalk_iff_le.mpr ?_⟩
    · intro i j hij hj
      have hlen : (Q.take k).length = k := by
        rw [SimpleGraph.Walk.take_length]; omega
      rw [SimpleGraph.Walk.length_reverse, hlen] at hj
      rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse, hlen,
        SimpleGraph.Walk.take_getVert, SimpleGraph.Walk.take_getVert,
        Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
      exact hL (by omega) (by omega)
    · intro i j hij hj
      rw [SimpleGraph.Walk.drop_length] at hj
      rw [SimpleGraph.Walk.drop_getVert, SimpleGraph.Walk.drop_getVert]
      exact hR (by omega) (by omega) (by omega)

/-! ### 2. Bimonotonicity Without $Q$-Special Sources (`claim:bimonotone`) -/

private lemma monotone_prefix_of_min_depth {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (Q : (graph l).Walk u v) (hQ : Q.IsInducedPath)
    (hno : ∀ s : BinNode (intervalHeight l), ¬ IsQSpecial l Q s)
    {m : ℕ} (hm : m ≤ Q.length) (hmin : ∀ y ∈ Q.support, (Q.getVert m).depth ≤ y.depth) :
    ∀ ⦃r : ℕ⦄, r < m → (Q.getVert (r + 1)).depth ≤ (Q.getVert r).depth := by
  by_contra hnot
  push Not at hnot
  let S : Finset ℕ := (Finset.range m).filter fun r ↦
    (Q.getVert r).depth < (Q.getVert (r + 1)).depth
  have hSne : S.Nonempty := by
    rcases hnot with ⟨r, hr, hlt⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hlt⟩⟩
  let i : ℕ := S.max' hSne
  have hi_mem := Finset.mem_filter.mp (S.max'_mem hSne)
  have hi_lt_m : i < m := Finset.mem_range.mp hi_mem.1
  have hi_dep : (Q.getVert i).depth < (Q.getVert (i + 1)).depth := hi_mem.2
  have hi_max : ∀ r : ℕ, i < r → r < m →
      (Q.getVert (r + 1)).depth ≤ (Q.getVert r).depth := by
    intro r hir hrm
    by_contra hlt
    have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrm, by omega⟩
    have := S.le_max' r hrS
    omega
  have hm_lt_i1 : (Q.getVert m).depth < (Q.getVert (i + 1)).depth := by
    have h1 := hmin (Q.getVert i) (Q.getVert_mem_support i)
    omega
  have hi1_lt_m : i + 1 < m := by
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi_lt_m) with hlt | heq
    · exact hlt
    · rw [Nat.succ_eq_add_one] at heq
      rw [heq] at hm_lt_i1
      omega
  let d : ℕ := (Q.getVert (i + 1)).depth
  let T : Finset ℕ := (Finset.Icc (i + 1) (m - 1)).filter fun r ↦
    (Q.getVert (r + 1)).depth < d
  have hTne : T.Nonempty := by
    refine ⟨m - 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
    have heq : m - 1 + 1 = m := by omega
    rwa [heq]
  let j : ℕ := T.min' hTne
  have hj_mem := Finset.mem_filter.mp (T.min'_mem hTne)
  have hj_bounds := Finset.mem_Icc.mp hj_mem.1
  have hij : i + 1 ≤ j := hj_bounds.1
  have hjm : j < m := by omega
  have hj_dep : (Q.getVert (j + 1)).depth < d := hj_mem.2
  have hj_min : ∀ r : ℕ, i + 1 ≤ r → r < j → d ≤ (Q.getVert (r + 1)).depth := by
    intro r hir hrj
    by_contra hlt
    have hrT : r ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hir, by omega⟩, by omega⟩
    have := T.min'_le r hrT
    omega
  have hconst_le : ∀ r : ℕ, i + 1 ≤ r → r ≤ j → (Q.getVert r).depth ≤ d := by
    have hstep : ∀ t : ℕ, i + 1 + t ≤ j → (Q.getVert (i + 1 + t)).depth ≤ d := by
      intro t
      induction t with
      | zero => intro _; simp [d]
      | succ t ih =>
        intro htj
        have h1 := ih (by omega)
        have h2 := hi_max (i + 1 + t) (by omega) (by omega)
        rw [← Nat.add_assoc]
        omega
    intro r hir hrj
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hir
    exact hstep t hrj
  have hconst_ge : ∀ r : ℕ, i + 1 ≤ r → r ≤ j → d ≤ (Q.getVert r).depth := by
    intro r hir hrj
    rcases eq_or_lt_of_le hir with rfl | hgt
    · exact le_rfl
    · have := hj_min (r - 1) (by omega) (by omega)
      have heq : r - 1 + 1 = r := by omega
      rwa [heq] at this
  have hconst : ∀ r : ℕ, i + 1 ≤ r → r ≤ j → (Q.getVert r).depth = d := fun r h1 h2 ↦
    le_antisymm (hconst_le r h1 h2) (hconst_ge r h1 h2)
  have hnode_eq : ∀ r : ℕ, i + 1 ≤ r → r ≤ j →
      (Q.getVert r).node = (Q.getVert (i + 1)).node := by
    have hstep : ∀ t : ℕ, i + 1 + t ≤ j →
        (Q.getVert (i + 1 + t)).node = (Q.getVert (i + 1)).node := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro htj
        have hprev := ih (by omega)
        have hadj : (graph l).Adj (Q.getVert (i + 1 + t)) (Q.getVert (i + 1 + t + 1)) :=
          Q.adj_getVert_succ (by omega)
        have hd1 := hconst (i + 1 + t) (by omega) (by omega)
        have hd2 := hconst (i + 1 + t + 1) (by omega) htj
        rw [← Nat.add_assoc]
        exact (node_eq_of_graph_adj_of_depth_eq hadj (hd1.trans hd2.symm)).symm.trans hprev
    intro r hir hrj
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hir
    exact hstep t hrj
  let s₀ : BinNode (intervalHeight l) := (Q.getVert (i + 1)).node
  have hs₀_j : (Q.getVert j).node = s₀ := hnode_eq j hij le_rfl
  have hs₀_dep : s₀.depth = d := by
    rw [← BlowUpVertex.depth_def (Q.getVert (i + 1))]
  have hadj_i : (graph l).Adj (Q.getVert i) (Q.getVert (i + 1)) :=
    Q.adj_getVert_succ (by omega)
  have hadj_j : (graph l).Adj (Q.getVert (j + 1)) (Q.getVert j) :=
    (Q.adj_getVert_succ (by omega)).symm
  have hlt_i : (Q.getVert i).depth < (Q.getVert (i + 1)).depth := hi_dep
  have hlt_j : (Q.getVert (j + 1)).depth < (Q.getVert j).depth := by
    rw [hconst j hij le_rfl]
    exact hj_dep
  have hne_ij1 : Q.getVert i ≠ Q.getVert (j + 1) := by
    intro heq
    have hinj := hQ.isPath.getVert_injOn
      (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; omega) heq
    omega
  have hnot_adj_ij1 : ¬ (graph l).Adj (Q.getVert i) (Q.getVert (j + 1)) := by
    intro hadj
    have := (hQ.adj_getVert_iff (by omega) (by omega)).mp hadj
    omega
  rcases graph_adj_of_depth_lt hadj_i hlt_i with
      ⟨_, ⟨ci, hbi, _⟩, _, hcli, _⟩ | hribi <;>
    rcases graph_adj_of_depth_lt hadj_j hlt_j with
      ⟨_, ⟨cj, hbj, _⟩, _, hclj, _⟩ | hribj
  · have hni : (Q.getVert i).node = (Q.getVert (j + 1)).node := by
      rw [hs₀_j] at hbj
      have htail : (Q.getVert i).node.bits = (Q.getVert (j + 1)).node.bits := by
        have h1 := congrArg List.tail hbi
        have h2 := congrArg List.tail hbj
        exact h1.symm.trans h2
      exact BinNode.ext htail
    exact hnot_adj_ij1 (graph_adj_clique_of_ne' hni hcli hclj hne_ij1)
  · have hs : IsSource l (Q.getVert (j + 1)).node := isSource_of_isRibDirected hribj
    have hsr : IsSourceOfRank l (Q.getVert (j + 1)).node
        (sourceRank l (Q.getVert (j + 1)).node) := isSourceOfRank_sourceRank hs
    have h3 := three_le_intervalHeight hsr.one_le'
    have hd_eq : d = (Q.getVert (j + 1)).depth +
        intervalHeight (sourceRank l (Q.getVert (j + 1)).node) - 1 := by
      have hm := isRibDirected_mem' hribj
      rw [hconst j hij le_rfl, BlowUpVertex.depth_def (Q.getVert (j + 1))] at hm
      rw [BlowUpVertex.depth_def (Q.getVert (j + 1))]
      exact hsr.target_eq hm
    have hi_dep_eq : (Q.getVert i).depth + 1 = d := by
      dsimp only [d]
      rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def, BinNode.depth_def, BinNode.depth_def,
        hbi, List.length_cons]
    have hanc_i : (Q.getVert i).node.Anc s₀ := by
      rw [BinNode.anc_def]
      exact ⟨[ci], by simp [hbi, s₀]⟩
    have hanc_rib : (Q.getVert (j + 1)).node.Anc s₀ := by
      rw [← hs₀_j]
      exact isRibDirected_anc' hribj
    have hanc_si : (Q.getVert (j + 1)).node.Anc (Q.getVert i).node := by
      rcases BinNode.anc_total_of_anc hanc_rib hanc_i with h | h
      · exact h
      · exfalso
        have := BinNode.depth_le_of_anc h
        rw [← BlowUpVertex.depth_def, ← BlowUpVertex.depth_def] at this
        omega
    have hne_si : (Q.getVert (j + 1)).node ≠ (Q.getVert i).node := fun heq ↦ by
      have := congrArg BinNode.depth heq
      rw [← BlowUpVertex.depth_def, ← BlowUpVertex.depth_def] at this
      omega
    have hint : IsInternalInSubtree l (Q.getVert (j + 1)).node (Q.getVert i).node := by
      rw [isInternalInSubtree_iff, sourceRank_eq_of_isSourceOfRank hsr]
      refine ⟨hanc_si, hne_si, ?_⟩
      rw [← BlowUpVertex.depth_def, ← BlowUpVertex.depth_def]
      omega
    exact hno (Q.getVert (j + 1)).node (isQSpecial_iff.mpr
      ⟨hs, ⟨Q.getVert (j + 1), Q.getVert_mem_support (j + 1), rfl,
          isRibDirected_topEdge' hribj⟩,
        ⟨Q.getVert i, Q.getVert_mem_support i, hint⟩⟩)
  · have hs : IsSource l (Q.getVert i).node := isSource_of_isRibDirected hribi
    have hsr : IsSourceOfRank l (Q.getVert i).node
        (sourceRank l (Q.getVert i).node) := isSourceOfRank_sourceRank hs
    have h3 := three_le_intervalHeight hsr.one_le'
    have hd_eq : d = (Q.getVert i).depth +
        intervalHeight (sourceRank l (Q.getVert i).node) - 1 := by
      have hm := isRibDirected_mem' hribi
      rw [BlowUpVertex.depth_def (Q.getVert i), BlowUpVertex.depth_def (Q.getVert (i + 1))] at hm
      have ht := hsr.target_eq hm
      rw [← BlowUpVertex.depth_def (Q.getVert (i + 1)),
        ← BlowUpVertex.depth_def (Q.getVert i)] at ht
      exact ht
    have hj_dep_eq : (Q.getVert (j + 1)).depth + 1 = d := by
      rw [BlowUpVertex.depth_def, ← hs₀_dep, ← hs₀_j, BinNode.depth_def, BinNode.depth_def,
        hbj, List.length_cons]
    have hanc_j : (Q.getVert (j + 1)).node.Anc s₀ := by
      rw [BinNode.anc_def, ← hs₀_j]
      exact ⟨[cj], by simp [hbj]⟩
    have hanc_rib : (Q.getVert i).node.Anc s₀ := isRibDirected_anc' hribi
    have hanc_sj : (Q.getVert i).node.Anc (Q.getVert (j + 1)).node := by
      rcases BinNode.anc_total_of_anc hanc_rib hanc_j with h | h
      · exact h
      · exfalso
        have := BinNode.depth_le_of_anc h
        rw [← BlowUpVertex.depth_def, ← BlowUpVertex.depth_def] at this
        omega
    have hne_sj : (Q.getVert i).node ≠ (Q.getVert (j + 1)).node := fun heq ↦ by
      have := congrArg BinNode.depth heq
      rw [← BlowUpVertex.depth_def, ← BlowUpVertex.depth_def] at this
      omega
    have hint : IsInternalInSubtree l (Q.getVert i).node (Q.getVert (j + 1)).node := by
      rw [isInternalInSubtree_iff, sourceRank_eq_of_isSourceOfRank hsr]
      refine ⟨hanc_sj, hne_sj, ?_⟩
      rw [← BlowUpVertex.depth_def, ← BlowUpVertex.depth_def]
      omega
    exact hno (Q.getVert i).node (isQSpecial_iff.mpr
      ⟨hs, ⟨Q.getVert i, Q.getVert_mem_support i, rfl, isRibDirected_topEdge' hribi⟩,
        ⟨Q.getVert (j + 1), Q.getVert_mem_support (j + 1), hint⟩⟩)
  · have hm_i := isRibDirected_mem' hribi
    have hm_j := isRibDirected_mem' hribj
    rw [hconst j hij le_rfl] at hm_j
    have hdep_eq : (Q.getVert i).depth = (Q.getVert (j + 1)).depth :=
      (nestedIntervals_distinct_endpoints hm_i hm_j).2.2 rfl
    have hanc_i : (Q.getVert i).node.Anc s₀ := isRibDirected_anc' hribi
    have hanc_j : (Q.getVert (j + 1)).node.Anc s₀ := by
      rw [← hs₀_j]
      exact isRibDirected_anc' hribj
    have hni : (Q.getVert i).node = (Q.getVert (j + 1)).node :=
      BinNode.eq_of_anc_of_depth_eq hanc_i hanc_j
        (by rw [← BlowUpVertex.depth_def, ← BlowUpVertex.depth_def, hdep_eq])
    exact hnot_adj_ij1 (graph_adj_clique_of_ne' hni
      (BagSlot.isTopEdge_imp_isClique (isRibDirected_topEdge' hribi))
      (BagSlot.isTopEdge_imp_isClique (isRibDirected_topEdge' hribj)) hne_ij1)

private lemma antitone_of_step_le {f : ℕ → ℕ} {m : ℕ}
    (hstep : ∀ ⦃r : ℕ⦄, r < m → f (r + 1) ≤ f r) :
    ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ m → f j ≤ f i := by
  have h : ∀ t i : ℕ, i + t ≤ m → f (i + t) ≤ f i := by
    intro t
    induction t with
    | zero => intro _ _; exact le_rfl
    | succ t ih =>
      intro i hit
      rw [← Nat.add_assoc]
      exact (hstep (by omega)).trans (ih i (by omega))
  intro i j hij hjm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact h t i hjm

/-- Every induced path in $G_\ell$ with no $Q$-special source is bimonotone (`claim:bimonotone`). -/
theorem bimonotone_of_no_isQSpecial {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (Q : (graph l).Walk u v) (hQ : Q.IsInducedPath)
    (hno : ∀ s : BinNode (intervalHeight l), ¬ IsQSpecial l Q s) :
    IsBimonotoneWalk l Q := by
  obtain ⟨t, ⟨⟨m_v, hm_supp, hmt⟩, ht_min⟩, _⟩ := exists_unique_min_depth_node_of_walk Q
  obtain ⟨k, hkm, hk_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hm_supp
  have hmin : ∀ y ∈ Q.support, (Q.getVert k).depth ≤ y.depth := by
    intro y hy
    rw [BlowUpVertex.depth_def, hkm, hmt]
    exact ht_min y hy
  have hL_step := monotone_prefix_of_min_depth Q hQ hno hk_le hmin
  have hL := antitone_of_step_le (f := fun r ↦ (Q.getVert r).depth) hL_step
  have hk_rev : Q.length - k ≤ Q.reverse.length := by
    rw [SimpleGraph.Walk.length_reverse]; omega
  have hmin_rev : ∀ y ∈ Q.reverse.support, (Q.reverse.getVert (Q.length - k)).depth ≤ y.depth := by
    intro y hy
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy
    rw [SimpleGraph.Walk.getVert_reverse]
    have heq : Q.length - (Q.length - k) = k := by omega
    rw [heq]
    exact hmin y hy
  have hno_rev : ∀ s : BinNode (intervalHeight l), ¬ IsQSpecial l Q.reverse s := fun s hsp ↦
    hno s ((isQSpecial_reverse_iff Q s).mp hsp)
  have hR_step := monotone_prefix_of_min_depth Q.reverse hQ.reverse hno_rev hk_rev hmin_rev
  have hR_anti := antitone_of_step_le (f := fun r ↦ (Q.reverse.getVert r).depth) hR_step
  rw [isBimonotoneWalk_iff]
  refine ⟨k, hk_le, hL, fun i j hki hij hj ↦ ?_⟩
  have h1 := hR_anti (i := Q.length - j) (j := Q.length - i) (by omega) (by omega)
  rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse] at h1
  have ha : Q.length - (Q.length - j) = j := by omega
  have hb : Q.length - (Q.length - i) = i := by omega
  rwa [ha, hb] at h1

/-! ### 3. Monotonicity of $\tau$ and Linear Bound (`claim:tau-increasing`, `lem:bluegreen`) -/

private lemma exists_source_eq_of_tau_lt_adj {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (hadj : (graph l).Adj u v) (hlt : tau l v < tau l u) (hdep : u.depth ≤ v.depth) :
    IsSource l u.node ∧ IsInternalInSubtree l u.node v.node ∧ u.slot.isClique = true := by
  have htau_u_le : tau l u ≤ l + 1 := tau_le_add_one
  have htau_v_le : tau l v ≤ l := by omega
  obtain ⟨s, hsr, hv_int⟩ := exists_source_tau_of_le htau_v_le
  have hs : IsSource l s := isSource_iff_exists_isSourceOfRank.mpr ⟨_, hsr⟩
  have hsr_rank : sourceRank l s = tau l v := sourceRank_eq_of_isSourceOfRank hsr
  have hu_not_int : ¬ IsInternalInSubtree l s u.node := fun hu_int ↦ by
    have := tau_le_of_isInternalInSubtree hsr hu_int
    omega
  obtain ⟨w, hw_mem, hw_sep⟩ :=
    exists_mem_sepSet_of_isInternalInSubtree hs hv_int hu_not_int hadj.symm.toWalk
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hw_mem
  have hv_not_sep : v ∉ sepSet l s := by
    rw [mem_sepSet_iff, isLeafOfSubtree_iff, hsr_rank]
    rw [isInternalInSubtree_iff, hsr_rank] at hv_int
    rintro (⟨hns, _⟩ | ⟨_, hd⟩)
    · exact hv_int.2.1 hns.symm
    · exact (Nat.ne_of_lt hv_int.2.2) hd
  have hu_sep : u ∈ sepSet l s := by
    rcases hw_mem with rfl | rfl
    · exact False.elim (hv_not_sep hw_sep)
    · exact hw_sep
  rw [mem_sepSet_iff] at hu_sep
  rcases hu_sep with ⟨rfl, hcl⟩ | hleaf
  · exact ⟨hs, hv_int, hcl⟩
  · exfalso
    rw [isLeafOfSubtree_iff, hsr_rank] at hleaf
    rw [isInternalInSubtree_iff, hsr_rank] at hv_int
    rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def, hleaf.2] at hdep
    omega

/-- Monotonicity of $\tau$ along the right half of a bimonotone induced path without $Q$-special
sources (`claim:tau-increasing`): if `Q.drop k'` is monotone, then $\tau$ is non-decreasing on
`Q.getVert i` for `k' + 1 ≤ i ≤ Q.length`. -/
theorem tau_nondecreasing_right {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (Q : (graph l).Walk u v)
    (hno : ∀ s : BinNode (intervalHeight l), ¬ IsQSpecial l Q s)
    {k' : ℕ} (hk' : k' ≤ Q.length) (hmono : IsMonotoneWalk l (Q.drop k')) :
    ∀ ⦃i j : ℕ⦄, k' + 1 ≤ i → i ≤ j → j ≤ Q.length →
      tau l (Q.getVert i) ≤ tau l (Q.getVert j) := by
  rw [isMonotoneWalk_iff_le] at hmono
  have hstep : ∀ ⦃i : ℕ⦄, k' + 1 ≤ i → i < Q.length →
      tau l (Q.getVert i) ≤ tau l (Q.getVert (i + 1)) := by
    intro i hik hi_lt
    by_contra hlt
    have htau_lt : tau l (Q.getVert (i + 1)) < tau l (Q.getVert i) := by omega
    have hdep_le : (Q.getVert i).depth ≤ (Q.getVert (i + 1)).depth := by
      have h1 := hmono (i := i - k') (j := i + 1 - k') (by omega)
        (by rw [SimpleGraph.Walk.drop_length]; omega)
      rw [SimpleGraph.Walk.drop_getVert, SimpleGraph.Walk.drop_getVert] at h1
      have ha : k' + (i - k') = i := by omega
      have hb : k' + (i + 1 - k') = i + 1 := by omega
      rwa [ha, hb] at h1
    obtain ⟨hs, hint, hcl⟩ :=
      exists_source_eq_of_tau_lt_adj (Q.adj_getVert_succ hi_lt) htau_lt hdep_le
    by_cases htop : (Q.getVert i).slot.isTopEdge = true
    · exact hno (Q.getVert i).node (isQSpecial_iff.mpr
        ⟨hs, ⟨Q.getVert i, Q.getVert_mem_support i, rfl, htop⟩,
          ⟨Q.getVert (i + 1), Q.getVert_mem_support (i + 1), hint⟩⟩)
    · have hcl2 : (Q.getVert i).slot = .clique 2 := by
        obtain ⟨c, hc⟩ := (BagSlot.isClique_eq_true_iff _).mp hcl
        fin_cases c
        · simp [hc] at htop
        · simp [hc] at htop
        · exact hc
      have hadj_prev : (graph l).Adj (Q.getVert i) (Q.getVert (i - 1)) := by
        have h := Q.adj_getVert_succ (i := i - 1) (by omega)
        have heq : i - 1 + 1 = i := by omega
        rw [heq] at h
        exact h.symm
      have hdep_prev : (Q.getVert (i - 1)).depth ≤ (Q.getVert i).depth := by
        have h1 := hmono (i := i - 1 - k') (j := i - k') (by omega)
          (by rw [SimpleGraph.Walk.drop_length]; omega)
        rw [SimpleGraph.Walk.drop_getVert, SimpleGraph.Walk.drop_getVert] at h1
        have ha : k' + (i - 1 - k') = i - 1 := by omega
        have hb : k' + (i - k') = i := by omega
        rwa [ha, hb] at h1
      rcases graph_adj_of_slot_clique_two hcl2 hadj_prev with ⟨hnode, hprev_top⟩ | ⟨hlt_d, _⟩
      · exact hno (Q.getVert i).node (isQSpecial_iff.mpr
          ⟨hs, ⟨Q.getVert (i - 1), Q.getVert_mem_support (i - 1), hnode, hprev_top⟩,
            ⟨Q.getVert (i + 1), Q.getVert_mem_support (i + 1), hint⟩⟩)
      · omega
  have h : ∀ t i : ℕ, k' + 1 ≤ i → i + t ≤ Q.length →
      tau l (Q.getVert i) ≤ tau l (Q.getVert (i + t)) := by
    intro t
    induction t with
    | zero => intro _ _ _; exact le_rfl
    | succ t ih =>
      intro i hik hit
      rw [← Nat.add_assoc]
      exact (ih i hik (by omega)).trans (hstep (by omega) (by omega))
  intro i j hik hij hj
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact h t i hik hj

/-- Monotonicity of $\tau$ along the left half of a bimonotone induced path without $Q$-special
sources (`claim:tau-increasing2`): if `(Q.take k).reverse` is monotone, then $\tau$ is
non-increasing on `Q.getVert i` for `0 ≤ i ≤ k - 1`. -/
theorem tau_nonincreasing_left {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (Q : (graph l).Walk u v)
    (hno : ∀ s : BinNode (intervalHeight l), ¬ IsQSpecial l Q s)
    {k : ℕ} (hk : k ≤ Q.length) (hmono : IsMonotoneWalk l (Q.take k).reverse) :
    ∀ ⦃i j : ℕ⦄, i ≤ j → j + 1 ≤ k → tau l (Q.getVert j) ≤ tau l (Q.getVert i) := by
  have hno_rev : ∀ s : BinNode (intervalHeight l), ¬ IsQSpecial l Q.reverse s := fun s hsp ↦
    hno s ((isQSpecial_reverse_iff Q s).mp hsp)
  have hmono_rev : IsMonotoneWalk l (Q.reverse.drop (Q.length - k)) := by
    rw [isMonotoneWalk_iff_le] at hmono ⊢
    intro a b hab hb
    rw [SimpleGraph.Walk.drop_length, SimpleGraph.Walk.length_reverse] at hb
    rw [SimpleGraph.Walk.drop_getVert, SimpleGraph.Walk.drop_getVert,
      SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse]
    have hlen : (Q.take k).length = k := by
      rw [SimpleGraph.Walk.take_length]; omega
    have h1 := hmono hab (by rw [SimpleGraph.Walk.length_reverse, hlen]; omega)
    rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse, hlen,
      SimpleGraph.Walk.take_getVert, SimpleGraph.Walk.take_getVert,
      Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)] at h1
    have ha : Q.length - (Q.length - k + a) = k - a := by omega
    have hb' : Q.length - (Q.length - k + b) = k - b := by omega
    rwa [ha, hb']
  have hright := tau_nondecreasing_right Q.reverse hno_rev
    (k' := Q.length - k) (by rw [SimpleGraph.Walk.length_reverse]; omega) hmono_rev
  intro i j hij hjk
  have h1 := hright (i := Q.length - j) (j := Q.length - i) (by omega) (by omega)
    (by rw [SimpleGraph.Walk.length_reverse]; omega)
  rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse] at h1
  have hj_eq : Q.length - (Q.length - j) = j := by omega
  have hi_eq : Q.length - (Q.length - i) = i := by omega
  rwa [hj_eq, hi_eq] at h1

private lemma card_filter_monotone_interval_le {f : ℕ → ℕ} {a b m : ℕ}
    (_hab : a ≤ b) (hmono : ∀ ⦃i j : ℕ⦄, a ≤ i → i ≤ j → j ≤ b → f i ≤ f j)
    (hfib : ∀ ⦃i₀ j₀ : ℕ⦄, a ≤ i₀ → i₀ ≤ j₀ → j₀ ≤ b →
      (∀ k, i₀ ≤ k → k ≤ j₀ → f k = m) → j₀ - i₀ + 1 ≤ tauConstantBound) :
    ((Finset.Icc a b).filter fun i ↦ f i = m).card ≤ tauConstantBound := by
  let F : Finset ℕ := (Finset.Icc a b).filter fun i ↦ f i = m
  change F.card ≤ tauConstantBound
  by_cases hne : F.Nonempty
  · let i₀ := F.min' hne
    let j₀ := F.max' hne
    have hi₀ := Finset.mem_filter.mp (F.min'_mem hne)
    have hj₀ := Finset.mem_filter.mp (F.max'_mem hne)
    have hai₀ : a ≤ i₀ := (Finset.mem_Icc.mp hi₀.1).1
    have hj₀b : j₀ ≤ b := (Finset.mem_Icc.mp hj₀.1).2
    have hi₀j₀ : i₀ ≤ j₀ := F.min'_le j₀ (F.max'_mem hne)
    have hfi₀ : f i₀ = m := hi₀.2
    have hfj₀ : f j₀ = m := hj₀.2
    have hconst : ∀ k, i₀ ≤ k → k ≤ j₀ → f k = m := fun k hik hkj ↦ by
      have h1 : f i₀ ≤ f k := hmono hai₀ hik (hkj.trans hj₀b)
      have h2 : f k ≤ f j₀ := hmono (hai₀.trans hik) hkj hj₀b
      omega
    have hsub : F ⊆ Finset.Icc i₀ j₀ := fun k hk ↦
      Finset.mem_Icc.mpr ⟨F.min'_le k hk, F.le_max' k hk⟩
    exact (Finset.card_le_card hsub).trans (by
      rw [Nat.card_Icc]
      have := hfib hai₀ hi₀j₀ hj₀b hconst
      omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma card_filter_antitone_interval_le {f : ℕ → ℕ} {a b m : ℕ}
    (_hab : a ≤ b) (hanti : ∀ ⦃i j : ℕ⦄, a ≤ i → i ≤ j → j ≤ b → f j ≤ f i)
    (hfib : ∀ ⦃i₀ j₀ : ℕ⦄, a ≤ i₀ → i₀ ≤ j₀ → j₀ ≤ b →
      (∀ k, i₀ ≤ k → k ≤ j₀ → f k = m) → j₀ - i₀ + 1 ≤ tauConstantBound) :
    ((Finset.Icc a b).filter fun i ↦ f i = m).card ≤ tauConstantBound := by
  let F : Finset ℕ := (Finset.Icc a b).filter fun i ↦ f i = m
  change F.card ≤ tauConstantBound
  by_cases hne : F.Nonempty
  · let i₀ := F.min' hne
    let j₀ := F.max' hne
    have hi₀ := Finset.mem_filter.mp (F.min'_mem hne)
    have hj₀ := Finset.mem_filter.mp (F.max'_mem hne)
    have hai₀ : a ≤ i₀ := (Finset.mem_Icc.mp hi₀.1).1
    have hj₀b : j₀ ≤ b := (Finset.mem_Icc.mp hj₀.1).2
    have hi₀j₀ : i₀ ≤ j₀ := F.min'_le j₀ (F.max'_mem hne)
    have hfi₀ : f i₀ = m := hi₀.2
    have hfj₀ : f j₀ = m := hj₀.2
    have hconst : ∀ k, i₀ ≤ k → k ≤ j₀ → f k = m := fun k hik hkj ↦ by
      have h1 : f k ≤ f i₀ := hanti hai₀ hik (hkj.trans hj₀b)
      have h2 : f j₀ ≤ f k := hanti (hai₀.trans hik) hkj hj₀b
      omega
    have hsub : F ⊆ Finset.Icc i₀ j₀ := fun k hk ↦
      Finset.mem_Icc.mpr ⟨F.min'_le k hk, F.le_max' k hk⟩
    exact (Finset.card_le_card hsub).trans (by
      rw [Nat.card_Icc]
      have := hfib hai₀ hi₀j₀ hj₀b hconst
      omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Linear length bound for induced paths without $Q$-special sources (`lem:bluegreen`):
if `1 ≤ l`, `Q` is an induced path of $G_\ell$, and no source of $B_\ell$ is $Q$-special,
then `Q.support.length ≤ 847 * l`. -/
theorem length_le_of_no_isQSpecial {l : ℕ} (hl : 1 ≤ l)
    {u v : BlowUpVertex (intervalHeight l)} (Q : (graph l).Walk u v) (hQ : Q.IsInducedPath)
    (hno : ∀ s : BinNode (intervalHeight l), ¬ IsQSpecial l Q s) :
    Q.support.length ≤ 847 * l := by
  classical
  obtain ⟨t, ⟨⟨m_v, hm_supp, hmt⟩, ht_min⟩, ht_uniq⟩ := exists_unique_min_depth_node_of_walk Q
  obtain ⟨m_idx, hm_eq, hm_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hm_supp
  let T : Finset ℕ := (Finset.range (Q.length + 1)).filter fun i ↦ (Q.getVert i).node = t
  have hTne : T.Nonempty :=
    ⟨m_idx, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), (congrArg BlowUpVertex.node hm_eq).trans hmt⟩⟩
  let k : ℕ := T.min' hTne
  let k' : ℕ := T.max' hTne
  have hk_mem := Finset.mem_filter.mp (T.min'_mem hTne)
  have hk'_mem := Finset.mem_filter.mp (T.max'_mem hTne)
  have hk_le : k ≤ Q.length := by have := Finset.mem_range.mp hk_mem.1; omega
  have hk'_le : k' ≤ Q.length := by have := Finset.mem_range.mp hk'_mem.1; omega
  have hk_le_k' : k ≤ k' := T.min'_le k' (T.max'_mem hTne)
  obtain ⟨m, hmQ, hm_L, hm_R⟩ := isBimonotoneWalk_iff.mp (bimonotone_of_no_isQSpecial Q hQ hno)
  have hm_node : (Q.getVert m).node = t := by
    refine ht_uniq (Q.getVert m).node
      ⟨⟨Q.getVert m, Q.getVert_mem_support m, rfl⟩, fun y hy ↦ ?_⟩
    obtain ⟨j, rfl, hj_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hy
    rw [← BlowUpVertex.depth_def]
    rcases le_total j m with hjm | hmj
    · exact hm_L hjm le_rfl
    · exact hm_R le_rfl hmj hj_le
  have hm_in_T : m ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm_node⟩
  have hk_le_m : k ≤ m := T.min'_le m hm_in_T
  have hm_le_k' : m ≤ k' := T.le_max' m hm_in_T
  have hmid_node : ∀ i : ℕ, k ≤ i → i ≤ k' → (Q.getVert i).node = t := by
    intro i hki hik'
    have hdep_le : (Q.getVert i).depth ≤ t.depth := by
      rcases le_total i m with him | hmi
      · have h1 := hm_L hki him
        rwa [BlowUpVertex.depth_def (Q.getVert k), hk_mem.2] at h1
      · have h1 := hm_R hmi hik' hk'_le
        rwa [BlowUpVertex.depth_def (Q.getVert k'), hk'_mem.2] at h1
    rw [BlowUpVertex.depth_def] at hdep_le
    refine ht_uniq (Q.getVert i).node
      ⟨⟨Q.getVert i, Q.getVert_mem_support i, rfl⟩, fun y hy ↦ ?_⟩
    exact hdep_le.trans (ht_min y hy)
  have hmono_L : IsMonotoneWalk l (Q.take k).reverse := by
    rw [isMonotoneWalk_iff_le]
    intro a b hab hb
    have hlen : (Q.take k).length = k := by
      rw [SimpleGraph.Walk.take_length]; omega
    rw [SimpleGraph.Walk.length_reverse, hlen] at hb
    rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse, hlen,
      SimpleGraph.Walk.take_getVert, SimpleGraph.Walk.take_getVert,
      Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
    exact hm_L (by omega) (by omega)
  have hmono_R : IsMonotoneWalk l (Q.drop k') := by
    rw [isMonotoneWalk_iff_le]
    intro a b hab hb
    rw [SimpleGraph.Walk.drop_length] at hb
    rw [SimpleGraph.Walk.drop_getVert, SimpleGraph.Walk.drop_getVert]
    exact hm_R (by omega) (by omega) (by omega)
  have htau_L := tau_nonincreasing_left Q hno hk_le hmono_L
  have htau_R := tau_nondecreasing_right Q hno hk'_le hmono_R
  have hfib_bound : ∀ ⦃i₀ j₀ m0 : ℕ⦄, i₀ ≤ j₀ → j₀ ≤ Q.length →
      (∀ r, i₀ ≤ r → r ≤ j₀ → tau l (Q.getVert r) = m0) → j₀ - i₀ + 1 ≤ tauConstantBound := by
    intro i₀ j₀ m0 hi₀j₀ hj₀ hconst
    let Q' := (Q.drop i₀).take (j₀ - i₀)
    have hQ'_ind : Q'.IsInducedPath :=
      SimpleGraph.Walk.isInducedPath_of_isSubwalk (walk_drop_take_isSubwalk' Q i₀ (j₀ - i₀)) hQ
    have hQ'_len : Q'.support.length = j₀ - i₀ + 1 := by
      rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.take_length,
        SimpleGraph.Walk.drop_length]
      omega
    have hQ'_const : ∀ w ∈ Q'.support, tau l w = tau l (Q.getVert i₀) := by
      intro w hw
      obtain ⟨r, hr1, hr2, rfl⟩ := walk_drop_take_support_sub' Q hi₀j₀ hw
      exact (hconst r hr1 hr2).trans (hconst i₀ le_rfl hi₀j₀).symm
    have hbound := tau_constant_bound hl Q' hQ'_ind hQ'_const
    omega
  have hcard_L : k ≤ (l + 1) * tauConstantBound := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · rw [hk0]; exact Nat.zero_le _
    · have hsub : Finset.Icc 0 (k - 1) ⊆
          (Finset.Icc 1 (l + 1)).biUnion fun m0 ↦
            (Finset.Icc 0 (k - 1)).filter fun i ↦ tau l (Q.getVert i) = m0 := by
        intro i hi
        rw [Finset.mem_biUnion]
        exact ⟨tau l (Q.getVert i), Finset.mem_Icc.mpr ⟨one_le_tau hl, tau_le_add_one⟩,
          Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
      calc
        k = (Finset.Icc 0 (k - 1)).card := by rw [Nat.card_Icc]; omega
        _ ≤ ∑ m0 ∈ Finset.Icc 1 (l + 1),
              ((Finset.Icc 0 (k - 1)).filter fun i ↦ tau l (Q.getVert i) = m0).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _m0 ∈ Finset.Icc 1 (l + 1), tauConstantBound :=
            Finset.sum_le_sum fun m0 _ ↦
              card_filter_antitone_interval_le (Nat.zero_le _)
                (fun i j _ hij hjb ↦ htau_L hij (by omega))
                (fun i₀ j₀ hi₀ hi₀j₀ hj₀ hconst ↦
                  hfib_bound hi₀j₀ (by omega) hconst)
        _ = (l + 1) * tauConstantBound := by simp
  have hcard_R : Q.length - k' ≤ (l + 1) * tauConstantBound := by
    by_cases hk'_eq : k' = Q.length
    · rw [hk'_eq, Nat.sub_self]; exact Nat.zero_le _
    · have hk'_lt : k' + 1 ≤ Q.length := by omega
      have hsub : Finset.Icc (k' + 1) Q.length ⊆
          (Finset.Icc 1 (l + 1)).biUnion fun m0 ↦
            (Finset.Icc (k' + 1) Q.length).filter fun i ↦ tau l (Q.getVert i) = m0 := by
        intro i hi
        rw [Finset.mem_biUnion]
        exact ⟨tau l (Q.getVert i), Finset.mem_Icc.mpr ⟨one_le_tau hl, tau_le_add_one⟩,
          Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
      calc
        Q.length - k' = (Finset.Icc (k' + 1) Q.length).card := by rw [Nat.card_Icc]; omega
        _ ≤ ∑ m0 ∈ Finset.Icc 1 (l + 1),
              ((Finset.Icc (k' + 1) Q.length).filter fun i ↦ tau l (Q.getVert i) = m0).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _m0 ∈ Finset.Icc 1 (l + 1), tauConstantBound :=
            Finset.sum_le_sum fun m0 _ ↦
              card_filter_monotone_interval_le hk'_lt
                (fun i j hai hij hjb ↦ htau_R hai hij hjb)
                (fun i₀ j₀ hi₀ hi₀j₀ hj₀ hconst ↦
                  hfib_bound hi₀j₀ hj₀ hconst)
        _ = (l + 1) * tauConstantBound := by simp
  have hcard_mid : k' - k + 1 ≤ 7 := by
    have hinj : Set.InjOn Q.getVert (Finset.Icc k k' : Set ℕ) := fun i hi j hj heq ↦ by
      simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
      exact hQ.isPath.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) heq
    have himg_sub : (Finset.Icc k k').image Q.getVert ⊆
        Finset.univ.filter fun w : BlowUpVertex (intervalHeight l) ↦ w.node = t := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hki, hik'⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmid_node i hki hik'⟩
    calc
      k' - k + 1 = (Finset.Icc k k').card := by rw [Nat.card_Icc]; omega
      _ = ((Finset.Icc k k').image Q.getVert).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.filter fun w : BlowUpVertex (intervalHeight l) ↦ w.node = t).card :=
          Finset.card_le_card himg_sub
      _ ≤ 7 := card_bag_le t
  rw [tauConstantBound_def] at hcard_L hcard_R
  rw [SimpleGraph.Walk.length_support]
  have h427 : 427 ≤ 427 * l := Nat.le_mul_of_pos_right 427 hl
  omega

end Papers.arxiv_2304_09679
