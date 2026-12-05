module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I-Cheng Liao, Hsueh-I Lu, "A Simple
   2-Approximation for Maximum-Leaf Spanning Tree", arXiv:2303.03125,
   https://arxiv.org/abs/2303.03125, DOI: https://doi.org/10.1142/S0129054123420029. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03125.Defs

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat

/-!
# Rank Invariants and Lemmas 1–4 (Section 3)

This module proves the structural invariants of the vertex rank function `r(v)`, the
immediate-next expansion property, and Lemmas 1–4 from Section 3 of I-Cheng Liao and Hsueh-I Lu,
*A Simple 2-Approximation for Maximum-Leaf Spanning Tree* (`arXiv:2303.03125`,
`main.tex:265-375`).

## Main definitions

- `Papers.arxiv_2303_03125.TreeAlgoTrace.maxRank`: maximum rank among vertices in `T^(k)`.

## Main results

- `Papers.arxiv_2303_03125.TreeAlgoTrace.lemma1_deg_eq_two`: Lemma 1 (`main.tex:305-310`).
- `Papers.arxiv_2303_03125.TreeAlgoTrace.lemma2_at_most_one_higher_neighbor`: Lemma 2
  (`main.tex:322-325`).
- `Papers.arxiv_2303_03125.TreeAlgoTrace.lemma3_rank_ge_of_mem_V2`: Lemma 3
  (`main.tex:352-356`).
- `Papers.arxiv_2303_03125.TreeAlgoTrace.lemma4_rank_gt_of_mem_U_of_mem_leaf`: Lemma 4
  (`main.tex:362-368`).
-/

public section

namespace Papers.arxiv_2303_03125

open SimpleGraph

namespace TreeAlgoTrace

variable {V : Type*} [Finite V] {G : SimpleGraph V} {a : V} (tr : TreeAlgoTrace G a)

/-! ### 1. Addition Step, Parent, and Expansion Structure -/

/-- Every vertex is expanded at most once during the algorithm. -/
theorem expanded_injective : Function.Injective tr.expanded := by
  intro i j hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hle : i.succ ≤ j.castSucc := hlt
  have hsub : outsideNeighbors G (tr.tree j.castSucc) (tr.expanded j) ⊆
      outsideNeighbors G (tr.tree i.succ) (tr.expanded i) := by
    rw [← hij]
    exact outsideNeighbors_anti G (tr.verts_mono hle) (tr.expanded i)
  have hempty : outsideNeighbors G (tr.tree i.succ) (tr.expanded i) = ∅ := by
    rw [tr.tree_succ i]
    exact outsideNeighbors_expandSubgraph_self G (tr.expanded_mem_verts i)
  obtain ⟨v, hv⟩ := tr.outsideNeighbors_expanded_nonempty j
  have := hsub hv
  rw [hempty] at this
  exact this

omit [Finite V] in
/-- Every vertex `v ≠ a` joins `V(T)` at a unique iteration `i`. -/
theorem exists_unique_add_step {v : V} (hv : v ≠ a) :
    ∃! i : Fin tr.steps, v ∈ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i) := by
  classical
  have hmem_last : v ∈ (tr.tree (Fin.last tr.steps)).verts := tr.verts_last ▸ Set.mem_univ v
  have hex : ∃ k : ℕ, ∃ hk : k ≤ tr.steps, v ∈ (tr.tree ⟨k, Nat.lt_succ_of_le hk⟩).verts :=
    ⟨tr.steps, le_rfl, hmem_last⟩
  let k := Nat.find hex
  obtain ⟨hk_le, hk_mem⟩ := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    have hfin : (⟨k, Nat.lt_succ_of_le hk_le⟩ : Fin (tr.steps + 1)) = 0 := Fin.ext hk_eq
    have hv0 : v ∈ (tr.tree 0).verts := hfin ▸ hk_mem
    rw [tr.tree_zero] at hv0
    exact hv (by simpa [SimpleGraph.singletonSubgraph] using hv0)
  let i : Fin tr.steps := ⟨k - 1, by omega⟩
  have hnot_prev : v ∉ (tr.tree i.castSucc).verts := by
    intro hmem
    exact Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, hmem⟩
  have hmem_succ : v ∈ (tr.tree i.succ).verts := by
    have hfin : i.succ = ⟨k, Nat.lt_succ_of_le hk_le⟩ := Fin.ext (by simp [i]; omega)
    simpa [hfin] using hk_mem
  rw [tr.tree_succ i, verts_expandSubgraph G (tr.expanded_mem_verts i)] at hmem_succ
  have hv_out : v ∈ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i) :=
    hmem_succ.resolve_left hnot_prev
  refine ⟨i, hv_out, fun j hj ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem_j : v ∈ (tr.tree j.succ).verts := by
      rw [tr.tree_succ j, verts_expandSubgraph G (tr.expanded_mem_verts j)]
      exact Or.inr hj
    exact hv_out.1 (tr.verts_mono (show j.succ ≤ i.castSucc from hlt) hmem_j)
  · have hmem_i : v ∈ (tr.tree i.succ).verts := by
      rw [tr.tree_succ i, verts_expandSubgraph G (tr.expanded_mem_verts i)]
      exact Or.inr hv_out
    exact hj.1 (tr.verts_mono (show i.succ ≤ j.castSucc from hgt) hmem_i)

omit [Finite V] in
theorem mem_verts_iff_le_of_mem_outside {i : Fin tr.steps} {v : V}
    (hv : v ∈ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i))
    (j : Fin (tr.steps + 1)) :
    v ∈ (tr.tree j).verts ↔ i.succ ≤ j := by
  constructor
  · intro hmem
    by_contra hlt
    have hle : j ≤ i.castSucc := Fin.le_def.mpr (Nat.le_of_lt_succ (lt_of_not_ge hlt))
    exact hv.1 (tr.verts_mono hle hmem)
  · intro hle
    have hmem : v ∈ (tr.tree i.succ).verts := by
      rw [tr.tree_succ i, verts_expandSubgraph G (tr.expanded_mem_verts i)]
      exact Or.inr hv
    exact tr.verts_mono hle hmem

omit [Finite V] in
theorem outputTree_adj_of_mem_outside {i : Fin tr.steps} {v : V}
    (hv : v ∈ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i)) :
    tr.outputTree.Adj (tr.expanded i) v := by
  have hadj : (tr.tree i.succ).Adj (tr.expanded i) v := by
    rw [tr.tree_succ i, adj_expandSubgraph G (tr.expanded_mem_verts i)]
    exact Or.inr (Or.inl ⟨rfl, hv⟩)
  exact tr.outputTree_adj_iff.mpr ((tr.tree_mono (Fin.le_last i.succ)).2 hadj)

omit [Finite V] in
/-- If `v` joins `T` when expanding `u = expanded i`, then `p(v) = u` (`main.tex:274`). -/
theorem parent_eq_expanded_of_mem_outside {i : Fin tr.steps} {v : V}
    (hv : v ∈ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i)) :
    tr.parent v = tr.expanded i := by
  classical
  let u := tr.expanded i
  have hadj : tr.outputTree.Adj u v := tr.outputTree_adj_of_mem_outside hv
  have hva : v ≠ a := fun h ↦ hv.1 (h ▸ tr.root_mem_verts i.castSucc)
  rcases tr.outputTree_adj_iff_parent.mp hadj with ⟨hua, hpu⟩ | ⟨_, hpv⟩
  · exfalso
    have huT : u ∈ (tr.tree i.castSucc).verts := tr.expanded_mem_verts i
    have haT : a ∈ (tr.tree i.castSucc).verts := tr.root_mem_verts i.castSucc
    have hsub := tr.isSubtree_tree i.castSucc
    obtain ⟨p, hp⟩ := hsub.isTree.connected.exists_isPath ⟨u, huT⟩ ⟨a, haT⟩
    let f : (tr.tree i.castSucc).coe →g tr.outputTree :=
      { toFun := Subtype.val
        map_rel' := fun h ↦
          tr.outputTree_adj_iff.mpr ((tr.tree_mono (Fin.le_last i.castSucc)).2 h) }
    have hf_inj : Function.Injective f := Subtype.val_injective
    have hp_map : (p.map f).IsPath := hp.map hf_inj
    have hT := tr.isSpanningTree_outputTree.2
    have hpath_eq : p.map f = hT.pathTo a u := hT.eq_pathTo a hp_map
    have hv_not_supp : v ∉ (p.map f).support := by
      rw [Walk.support_map]
      intro hmem
      obtain ⟨x, _, hxv⟩ := List.mem_map.mp hmem
      exact hv.1 (hxv ▸ x.2)
    have hpu' : hT.parent a u = v := (tr.parent_eq_isTree_parent u).symm.trans hpu
    have hv_mem_supp : v ∈ (hT.pathTo a u).support := by
      have hcons : hT.pathTo a u = Walk.cons hadj (hT.pathTo a v) := by
        have hlen_v := hT.length_pathTo_parent a hua
        have hcons_path : (Walk.cons hadj (hT.pathTo a v)).IsPath := by
          rw [Walk.cons_isPath_iff]
          refine ⟨hT.isPath_pathTo a v, fun hu_mem ↦ ?_⟩
          let hsub_walk := (hT.pathTo a v).dropUntil u hu_mem
          have hsub_path : hsub_walk.IsPath := (hT.isPath_pathTo a v).dropUntil hu_mem
          have hsub_eq : hsub_walk = hT.pathTo a u := hT.eq_pathTo a hsub_path
          have hle : hsub_walk.length ≤ (hT.pathTo a v).length :=
            Walk.length_dropUntil_le_length (hT.pathTo a v) hu_mem
          rw [hsub_eq] at hle
          rw [hpu'] at hlen_v
          omega
        exact (hT.eq_pathTo a hcons_path).symm
      rw [hcons, Walk.support_cons]
      exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
    rw [← hpath_eq] at hv_mem_supp
    exact hv_not_supp hv_mem_supp
  · exact hpv

theorem mem_outside_iff_parent {i : Fin tr.steps} {v : V} :
    v ∈ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i) ↔
      v ≠ a ∧ tr.parent v = tr.expanded i := by
  constructor
  · intro hv
    exact ⟨fun h ↦ hv.1 (h ▸ tr.root_mem_verts i.castSucc),
      tr.parent_eq_expanded_of_mem_outside hv⟩
  · rintro ⟨hva, hpv⟩
    obtain ⟨j, hj, _⟩ := tr.exists_unique_add_step hva
    have hpj : tr.parent v = tr.expanded j := tr.parent_eq_expanded_of_mem_outside hj
    have hij : i = j := tr.expanded_injective (hpv.symm.trans hpj)
    exact hij ▸ hj

omit [Finite V] in
theorem expanded_of_parent {v : V} (hv : v ≠ a) :
    ∃ i : Fin tr.steps, tr.expanded i = tr.parent v ∧
      v ∈ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i) := by
  obtain ⟨i, hi, _⟩ := tr.exists_unique_add_step hv
  exact ⟨i, (tr.parent_eq_expanded_of_mem_outside hi).symm, hi⟩

theorem neighborSet_outputTree_root :
    tr.outputTree.neighborSet a = G.neighborSet a := by
  ext v
  simp only [mem_neighborSet]
  constructor
  · exact fun h ↦ tr.outputTree_le h
  · intro hadj
    have h0 : tr.expanded ⟨0, tr.steps_pos⟩ = a := tr.expanded_zero
    have hv_out : v ∈ outsideNeighbors G (tr.tree (⟨0, tr.steps_pos⟩ : Fin tr.steps).castSucc)
        (tr.expanded ⟨0, tr.steps_pos⟩) := by
      rw [h0]
      refine ⟨?_, hadj⟩
      change v ∉ (tr.tree 0).verts
      rw [tr.tree_zero]
      simpa [SimpleGraph.singletonSubgraph] using hadj.ne'
    simpa [h0] using tr.outputTree_adj_of_mem_outside hv_out

theorem root_mem_internalSet_outputTree : a ∈ internalSet tr.outputTree := by
  rw [mem_internalSet, tr.neighborSet_outputTree_root]
  exact tr.deg_root_ge_two

/-- A vertex is expanded during `tree(G)` iff it has degree at least 2 in `T` (`main.tex:270`). -/
theorem exists_expanded_iff_mem_internal {u : V} :
    (∃ i : Fin tr.steps, tr.expanded i = u) ↔ u ∈ internalSet tr.outputTree := by
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hua : tr.expanded i = a
    · rw [hua]; exact tr.root_mem_internalSet_outputTree
    · obtain ⟨v, hv⟩ := tr.outsideNeighbors_expanded_nonempty i
      have hpu_adj : tr.outputTree.Adj (tr.expanded i) (tr.parent (tr.expanded i)) :=
        tr.adj_parent hua
      have hv_adj : tr.outputTree.Adj (tr.expanded i) v := tr.outputTree_adj_of_mem_outside hv
      have hne : tr.parent (tr.expanded i) ≠ v := by
        intro heq
        have hmem_p : tr.parent (tr.expanded i) ∈ (tr.tree i.castSucc).verts := by
          obtain ⟨j, hj_exp, hj_out⟩ := tr.expanded_of_parent hua
          have hj_lt : j < i := by
            by_contra hge
            have hle : i.castSucc ≤ j.castSucc := not_lt.mp hge
            exact hj_out.1 (tr.verts_mono hle (tr.expanded_mem_verts i))
          exact tr.verts_mono (le_of_lt hj_lt) (hj_exp ▸ tr.expanded_mem_verts j)
        exact hv.1 (heq ▸ hmem_p)
      rw [mem_internalSet]
      have hsub : ({tr.parent (tr.expanded i), v} : Set V) ⊆
          tr.outputTree.neighborSet (tr.expanded i) := by
        intro w hw
        rcases hw with rfl | rfl
        · exact hpu_adj
        · exact hv_adj
      calc 2 = ({tr.parent (tr.expanded i), v} : Set V).ncard := (Set.ncard_pair hne).symm
        _ ≤ (tr.outputTree.neighborSet (tr.expanded i)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
  · intro hu
    by_cases hua : u = a
    · exact ⟨⟨0, tr.steps_pos⟩, tr.expanded_zero.trans hua.symm⟩
    · rw [mem_internalSet] at hu
      have hne_pair : ∃ v ∈ tr.outputTree.neighborSet u, v ≠ tr.parent u := by
        by_contra h
        push Not at h
        have hsub : tr.outputTree.neighborSet u ⊆ {tr.parent u} := fun v hv ↦ h v hv
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_singleton] at hle
        omega
      obtain ⟨v, hv_adj, hv_ne⟩ := hne_pair
      rcases tr.outputTree_adj_iff_parent.mp hv_adj with ⟨_, hpu⟩ | ⟨hva, hpv⟩
      · exact (hv_ne hpu.symm).elim
      · obtain ⟨i, hi_exp, _⟩ := tr.expanded_of_parent hva
        exact ⟨i, hi_exp.trans hpv⟩

theorem mem_leafSet_outputTree_iff_not_expanded {u : V} :
    u ∈ leafSet tr.outputTree ↔ ∀ i : Fin tr.steps, tr.expanded i ≠ u := by
  have hnot_iso : u ∉ isolatedSet tr.outputTree := by
    intro h0
    have := Fintype.ofFinite V
    have hcard : 2 ≤ Fintype.card V := by
      have hne : (G.neighborSet a).Nonempty :=
        (Set.ncard_pos (Set.toFinite _)).mp (by have := tr.deg_root_ge_two; omega)
      obtain ⟨b, hb⟩ := hne
      have hab : a ≠ b := hb.ne
      have hle : ({a, b} : Set V).ncard ≤ (Set.univ : Set V).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      rw [Set.ncard_pair hab, Set.ncard_univ, Nat.card_eq_fintype_card] at hle
      exact hle
    have hconn := tr.isSpanningTree_outputTree.2.connected
    obtain ⟨w, hw⟩ : ∃ w : V, w ≠ u := by
      by_contra h
      push Not at h
      have hsub : Subsingleton V := ⟨fun x y ↦ (h x).trans (h y).symm⟩
      have h1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    obtain ⟨p⟩ := hconn u w
    cases p with
    | nil => exact hw rfl
    | cons hadj _ => exact (mem_isolatedSet_iff_forall_not_adj.mp h0) _ hadj
  constructor
  · intro hleaf i hi
    have hint := tr.exists_expanded_iff_mem_internal.mp ⟨i, hi⟩
    exact Set.disjoint_left.mp (leafSet_disjoint_internalSet tr.outputTree) hleaf hint
  · intro hno
    rcases mem_isolated_or_leaf_or_internal tr.outputTree u with h0 | h1 | h2
    · exact (hnot_iso h0).elim
    · exact h1
    · obtain ⟨i, hi⟩ := tr.exists_expanded_iff_mem_internal.mpr h2
      exact (hno i hi).elim

/-! ### 2. Rank Monotonicity Invariant and Immediate-Next Lemma -/

omit [Finite V] in
/-- Once `v ∈ V(T^(k))`, its stepwise rank never changes at later steps. -/
theorem rankAtAux_eq_of_mem {k m : ℕ} (hk : k ≤ m) (hm : m ≤ tr.steps) {v : V}
    (hv : v ∈ (tr.tree ⟨k, Nat.lt_succ_of_le (hk.trans hm)⟩).verts) :
    rankAtAux tr m hm v = rankAtAux tr k (hk.trans hm) v := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · have hkm : k ≤ m := Nat.le_of_lt_succ hlt
      have hv_m : v ∈ (tr.tree (⟨m, hm⟩ : Fin tr.steps).castSucc).verts :=
        tr.verts_mono (show (⟨k, Nat.lt_succ_of_le (hk.trans hm)⟩ : Fin (tr.steps + 1)) ≤
          (⟨m, hm⟩ : Fin tr.steps).castSucc from hkm) hv
      have hnot_out : v ∉ outsideNeighbors G (tr.tree (⟨m, hm⟩ : Fin tr.steps).castSucc)
          (tr.expanded ⟨m, hm⟩) := fun hout ↦ hout.1 hv_m
      rw [tr.rankAtAux_succ_of_notMem hm hnot_out]
      exact ih hkm (Nat.le_of_succ_le hm) hv

omit [Finite V] in
theorem rank_eq_rankAtAux_of_mem {k : ℕ} (hk : k ≤ tr.steps) {v : V}
    (hv : v ∈ (tr.tree ⟨k, Nat.lt_succ_of_le hk⟩).verts) :
    tr.rank v = rankAtAux tr k hk v := by
  rw [tr.rank_eq_rankAtAux]
  exact tr.rankAtAux_eq_of_mem hk le_rfl hv

omit [Finite V] in
/-- `r(a) = 1` (`main.tex:276`). -/
theorem rank_root : tr.rank a = 1 := by
  rw [tr.rank_eq_rankAtAux_of_mem (Nat.zero_le _) (tr.root_mem_verts 0)]
  exact tr.rankAtAux_zero (Nat.zero_le _) a

/-- Maximum rank among vertices in `T^(k)`. -/
noncomputable def maxRank (k : Fin (tr.steps + 1)) : ℕ :=
  sSup (tr.rank '' (tr.tree k).verts)

theorem rank_le_maxRank {k : Fin (tr.steps + 1)} {v : V} (hv : v ∈ (tr.tree k).verts) :
    tr.rank v ≤ tr.maxRank k :=
  le_csSup ((Set.toFinite _).image tr.rank).bddAbove (Set.mem_image_of_mem tr.rank hv)

theorem maxRank_le_iff {k : Fin (tr.steps + 1)} {n : ℕ} :
    tr.maxRank k ≤ n ↔ ∀ v ∈ (tr.tree k).verts, tr.rank v ≤ n := by
  constructor
  · intro h v hv
    exact (tr.rank_le_maxRank hv).trans h
  · intro h
    refine csSup_le ⟨tr.rank a, Set.mem_image_of_mem tr.rank (tr.root_mem_verts k)⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv

theorem maxRank_zero : tr.maxRank 0 = 1 := by
  apply le_antisymm
  · rw [tr.maxRank_le_iff]
    intro v hv
    rw [tr.tree_zero] at hv
    have hva : v = a := by simpa [SimpleGraph.singletonSubgraph] using hv
    rw [hva, tr.rank_root]
  · have hle := tr.rank_le_maxRank (tr.root_mem_verts 0)
    rwa [tr.rank_root] at hle

theorem maxRank_mono {i j : Fin (tr.steps + 1)} (hij : i ≤ j) :
    tr.maxRank i ≤ tr.maxRank j := by
  rw [tr.maxRank_le_iff]
  intro v hv
  exact tr.rank_le_maxRank (tr.verts_mono hij hv)

omit [Finite V] in
theorem rank_of_mem_outside_W2 {i : Fin tr.steps} {v : V}
    (hv : v ∈ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i))
    (hW2 : tr.expanded i ∈ W2 G (tr.tree i.castSucc)) :
    tr.rank v = tr.rank (tr.expanded i) := by
  have hv_succ : v ∈ (tr.tree i.succ).verts := by
    rw [tr.tree_succ i, verts_expandSubgraph G (tr.expanded_mem_verts i)]
    exact Or.inr hv
  rw [tr.rank_eq_rankAtAux_of_mem (Nat.succ_le_of_lt i.2) hv_succ,
    tr.rankAtAux_succ_of_mem_W2 (Nat.succ_le_of_lt i.2) hv hW2,
    ← tr.rank_eq_rankAtAux_of_mem (Nat.le_of_lt i.2) (tr.expanded_mem_verts i)]

omit [Finite V] in
theorem rank_of_mem_outside_not_W2 {i : Fin tr.steps} {v : V}
    (hv : v ∈ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i))
    (hW2 : tr.expanded i ∉ W2 G (tr.tree i.castSucc)) :
    tr.rank v = 1 + tr.maxRank i.castSucc := by
  have hv_succ : v ∈ (tr.tree i.succ).verts := by
    rw [tr.tree_succ i, verts_expandSubgraph G (tr.expanded_mem_verts i)]
    exact Or.inr hv
  rw [tr.rank_eq_rankAtAux_of_mem (Nat.succ_le_of_lt i.2) hv_succ,
    tr.rankAtAux_succ_of_mem_not_W2 (Nat.succ_le_of_lt i.2) hv hW2]
  congr 1
  have himg : rankAtAux tr i.1 (Nat.le_of_lt i.2) '' (tr.tree i.castSucc).verts =
      tr.rank '' (tr.tree i.castSucc).verts := by
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, tr.rank_eq_rankAtAux_of_mem (Nat.le_of_lt i.2) hw⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, (tr.rank_eq_rankAtAux_of_mem (Nat.le_of_lt i.2) hw).symm⟩
  rw [himg]
  rfl

omit [Finite V] in
theorem one_le_rank (v : V) : 1 ≤ tr.rank v := by
  have hstep : ∀ k (hk : k ≤ tr.steps) (w : V), w ∈ (tr.tree ⟨k, Nat.lt_succ_of_le hk⟩).verts →
      1 ≤ tr.rank w := by
    intro k
    induction k with
    | zero =>
      intro _ w hw
      change w ∈ (tr.tree 0).verts at hw
      rw [tr.tree_zero] at hw
      have hwa : w = a := by simpa [SimpleGraph.singletonSubgraph] using hw
      rw [hwa, tr.rank_root]
    | succ k ih =>
      intro hk w hw
      let j : Fin tr.steps := ⟨k, hk⟩
      change w ∈ (tr.tree j.succ).verts at hw
      rw [tr.tree_succ j, verts_expandSubgraph G (tr.expanded_mem_verts j)] at hw
      rcases hw with hw_old | hw_new
      · exact ih (Nat.le_of_succ_le hk) w hw_old
      · by_cases hW2 : tr.expanded j ∈ W2 G (tr.tree j.castSucc)
        · rw [tr.rank_of_mem_outside_W2 hw_new hW2]
          exact ih (Nat.le_of_succ_le hk) _ (tr.expanded_mem_verts j)
        · rw [tr.rank_of_mem_outside_not_W2 hw_new hW2]
          omega
  exact hstep tr.steps le_rfl v (tr.verts_last ▸ Set.mem_univ v)

theorem rank_parent_le {v : V} (hv : v ≠ a) : tr.rank (tr.parent v) ≤ tr.rank v := by
  obtain ⟨i, hi_exp, hi_out⟩ := tr.expanded_of_parent hv
  by_cases hW2 : tr.expanded i ∈ W2 G (tr.tree i.castSucc)
  · rw [← hi_exp, tr.rank_of_mem_outside_W2 hi_out hW2]
  · rw [tr.rank_of_mem_outside_not_W2 hi_out hW2, ← hi_exp]
    have hle := tr.rank_le_maxRank (tr.expanded_mem_verts i)
    omega

/-- Simultaneous key rank invariant:
(1) if `u_i ∈ W₂(T^(i))` then `r(u_i) = maxRank i` and `maxRank (i + 1) = maxRank i`;
(2) if `u_i ∉ W₂(T^(i))` then `maxRank (i + 1) = maxRank i + 1`;
(3) every vertex added at step `i` gets rank `maxRank (i + 1)`. -/
private theorem rank_step_invariant :
    ∀ k (_ : k ≤ tr.steps),
      (∀ (j : Fin tr.steps), j.1 < k →
        (tr.expanded j ∈ W2 G (tr.tree j.castSucc) →
          tr.rank (tr.expanded j) = tr.maxRank j.castSucc ∧
          tr.maxRank j.succ = tr.maxRank j.castSucc) ∧
        (tr.expanded j ∉ W2 G (tr.tree j.castSucc) →
          tr.maxRank j.succ = tr.maxRank j.castSucc + 1) ∧
        (∀ v ∈ outsideNeighbors G (tr.tree j.castSucc) (tr.expanded j),
          tr.rank v = tr.maxRank j.succ)) := by
  intro k
  induction k with
  | zero =>
    intro _ j hj
    omega
  | succ k ih =>
    intro hk j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
    · exact ih (Nat.le_of_succ_le hk) j hlt
    · have hj_eq : j = ⟨k, hk⟩ := Fin.ext heq
      subst hj_eq
      have hprev := ih (Nat.le_of_succ_le hk)
      have hW2_eq : tr.expanded ⟨k, hk⟩ ∈ W2 G (tr.tree (⟨k, hk⟩ : Fin tr.steps).castSucc) →
          tr.rank (tr.expanded ⟨k, hk⟩) = tr.maxRank (⟨k, hk⟩ : Fin tr.steps).castSucc := by
        intro hW2
        set u := tr.expanded ⟨k, hk⟩
        have hle : tr.rank u ≤ tr.maxRank (⟨k, hk⟩ : Fin tr.steps).castSucc :=
          tr.rank_le_maxRank (tr.expanded_mem_verts ⟨k, hk⟩)
        by_contra hne
        have hlt : tr.rank u < tr.maxRank (⟨k, hk⟩ : Fin tr.steps).castSucc :=
          lt_of_le_of_ne hle hne
        have hex : ∃ m : ℕ, ∃ hm : m < k,
            tr.rank u < tr.maxRank (⟨m, hm.trans hk⟩ : Fin tr.steps).succ := by
          have h1 : tr.maxRank 0 ≤ tr.rank u := by rw [tr.maxRank_zero]; exact tr.one_le_rank u
          have hk_pos : 0 < k := by
            by_contra hk0
            have hk_eq : k = 0 := by omega
            have hfin : (⟨k, hk⟩ : Fin tr.steps).castSucc = 0 := Fin.ext hk_eq
            rw [hfin] at hlt
            omega
          refine ⟨k - 1, by omega, ?_⟩
          have hfin : (⟨k - 1, by omega⟩ : Fin tr.steps).succ =
              (⟨k, hk⟩ : Fin tr.steps).castSucc := Fin.ext (by simp; omega)
          simpa [hfin] using hlt
        classical
        set m := Nat.find hex
        obtain ⟨hm_lt, hm_gt⟩ := Nat.find_spec hex
        let jm : Fin tr.steps := ⟨m, hm_lt.trans hk⟩
        have hm_gt' : tr.rank u < tr.maxRank jm.succ := hm_gt
        have hm_le : tr.maxRank jm.castSucc ≤ tr.rank u := by
          by_cases hm0 : m = 0
          · have hfin : jm.castSucc = 0 := Fin.ext hm0
            rw [hfin, tr.maxRank_zero]
            exact tr.one_le_rank u
          · have hnot := Nat.find_min hex (show m - 1 < m by omega)
            push Not at hnot
            have hle' := hnot (by omega)
            have hfin : (⟨m - 1, by omega⟩ : Fin tr.steps).succ = jm.castSucc :=
              Fin.ext (by simp [jm]; omega)
            simpa [hfin] using hle'
        have hm_not_W2 : tr.expanded jm ∉ W2 G (tr.tree jm.castSucc) := by
          intro hW2m
          have heqm := ((hprev jm hm_lt).1 hW2m).2
          omega
        have hW2_empty : W2 G (tr.tree jm.castSucc) = ∅ := by
          by_contra hne_e
          exact hm_not_W2 ((tr.choice_rule jm).1 (Set.nonempty_iff_ne_empty.mpr hne_e))
        have hu_mem_jm : u ∈ (tr.tree jm.castSucc).verts := by
          by_contra hu_not
          have hua : u ≠ a := fun h ↦ hu_not (by rw [h]; exact tr.root_mem_verts jm.castSucc)
          obtain ⟨l, hl_out, _⟩ := tr.exists_unique_add_step hua
          have hl_lt_k : l.1 < k := by
            have hmem_k : u ∈ (tr.tree (⟨k, hk⟩ : Fin tr.steps).castSucc).verts :=
              tr.expanded_mem_verts ⟨k, hk⟩
            have hle_k := (tr.mem_verts_iff_le_of_mem_outside hl_out _).mp hmem_k
            exact hle_k
          have hjm_le_l : jm ≤ l := by
            by_contra hlt'
            have hle' : l.succ ≤ jm.castSucc :=
              Fin.le_def.mpr (by have : l.1 < jm.1 := not_le.mp hlt'; simp; omega)
            exact hu_not ((tr.mem_verts_iff_le_of_mem_outside hl_out _).mpr hle')
          have hru_eq : tr.rank u = tr.maxRank l.succ := (hprev l hl_lt_k).2.2 u hl_out
          have hmono : tr.maxRank jm.succ ≤ tr.maxRank l.succ :=
            tr.maxRank_mono (Fin.succ_le_succ_iff.mpr hjm_le_l)
          omega
        have hsub : (tr.tree jm.castSucc).verts ⊆
            (tr.tree (⟨k, hk⟩ : Fin tr.steps).castSucc).verts :=
          tr.verts_mono (show jm.castSucc ≤ (⟨k, hk⟩ : Fin tr.steps).castSucc from le_of_lt hm_lt)
        exact notMem_W2_of_W2_eq_empty G hsub hW2_empty hu_mem_jm hW2
      have hmax_W2 : tr.expanded ⟨k, hk⟩ ∈ W2 G (tr.tree (⟨k, hk⟩ : Fin tr.steps).castSucc) →
          tr.maxRank (⟨k, hk⟩ : Fin tr.steps).succ =
            tr.maxRank (⟨k, hk⟩ : Fin tr.steps).castSucc := by
        intro hW2
        apply le_antisymm
        · rw [tr.maxRank_le_iff]
          intro v hv
          rw [tr.tree_succ ⟨k, hk⟩, verts_expandSubgraph G (tr.expanded_mem_verts ⟨k, hk⟩)] at hv
          rcases hv with hv_old | hv_new
          · exact tr.rank_le_maxRank hv_old
          · rw [tr.rank_of_mem_outside_W2 hv_new hW2, hW2_eq hW2]
        · exact tr.maxRank_mono (Fin.castSucc_le_succ _)
      have hmax_not_W2 : tr.expanded ⟨k, hk⟩ ∉ W2 G (tr.tree (⟨k, hk⟩ : Fin tr.steps).castSucc) →
          tr.maxRank (⟨k, hk⟩ : Fin tr.steps).succ =
            tr.maxRank (⟨k, hk⟩ : Fin tr.steps).castSucc + 1 := by
        intro hnotW2
        apply le_antisymm
        · rw [tr.maxRank_le_iff]
          intro v hv
          rw [tr.tree_succ ⟨k, hk⟩, verts_expandSubgraph G (tr.expanded_mem_verts ⟨k, hk⟩)] at hv
          rcases hv with hv_old | hv_new
          · exact (tr.rank_le_maxRank hv_old).trans (Nat.le_succ _)
          · rw [tr.rank_of_mem_outside_not_W2 hv_new hnotW2]
            omega
        · obtain ⟨v, hv⟩ := tr.outsideNeighbors_expanded_nonempty ⟨k, hk⟩
          have hv_succ : v ∈ (tr.tree (⟨k, hk⟩ : Fin tr.steps).succ).verts := by
            rw [tr.tree_succ ⟨k, hk⟩, verts_expandSubgraph G (tr.expanded_mem_verts ⟨k, hk⟩)]
            exact Or.inr hv
          have hle := tr.rank_le_maxRank hv_succ
          rw [tr.rank_of_mem_outside_not_W2 hv hnotW2] at hle
          omega
      refine ⟨fun hW2 ↦ ⟨hW2_eq hW2, hmax_W2 hW2⟩, hmax_not_W2, fun v hv ↦ ?_⟩
      by_cases hW2 : tr.expanded ⟨k, hk⟩ ∈ W2 G (tr.tree (⟨k, hk⟩ : Fin tr.steps).castSucc)
      · rw [tr.rank_of_mem_outside_W2 hv hW2, hW2_eq hW2, hmax_W2 hW2]
      · rw [tr.rank_of_mem_outside_not_W2 hv hW2, hmax_not_W2 hW2]
        omega

theorem rank_expanded_eq_maxRank_of_W2 {i : Fin tr.steps}
    (hW2 : tr.expanded i ∈ W2 G (tr.tree i.castSucc)) :
    tr.rank (tr.expanded i) = tr.maxRank i.castSucc :=
  ((tr.rank_step_invariant tr.steps le_rfl i i.2).1 hW2).1

theorem maxRank_succ_of_W2 {i : Fin tr.steps}
    (hW2 : tr.expanded i ∈ W2 G (tr.tree i.castSucc)) :
    tr.maxRank i.succ = tr.maxRank i.castSucc :=
  ((tr.rank_step_invariant tr.steps le_rfl i i.2).1 hW2).2

theorem maxRank_succ_of_not_W2 {i : Fin tr.steps}
    (hW2 : tr.expanded i ∉ W2 G (tr.tree i.castSucc)) :
    tr.maxRank i.succ = tr.maxRank i.castSucc + 1 :=
  (tr.rank_step_invariant tr.steps le_rfl i i.2).2.1 hW2

theorem rank_eq_maxRank_succ_of_mem_outside {i : Fin tr.steps} {v : V}
    (hv : v ∈ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i)) :
    tr.rank v = tr.maxRank i.succ :=
  (tr.rank_step_invariant tr.steps le_rfl i i.2).2.2 v hv

/-- For any rank `c` strictly between `1` and some vertex's rank, there exists a step `i`
creating rank `c`, at which `W₂(T^(i)) = ∅` and `V(T^(i)) = {w | r(w) < c}`. -/
theorem exists_step_creating_rank {c : ℕ} (hc1 : 1 < c)
    (hcle : ∃ w : V, c ≤ tr.rank w) :
    ∃ i : Fin tr.steps,
      tr.maxRank i.castSucc = c - 1 ∧
      tr.maxRank i.succ = c ∧
      W2 G (tr.tree i.castSucc) = ∅ ∧
      ∀ w : V, w ∈ (tr.tree i.castSucc).verts ↔ tr.rank w < c := by
  classical
  obtain ⟨w, hw⟩ := hcle
  have hmax_last : c ≤ tr.maxRank (Fin.last tr.steps) :=
    hw.trans (tr.rank_le_maxRank (tr.verts_last ▸ Set.mem_univ w))
  have hex : ∃ k : ℕ, ∃ hk : k ≤ tr.steps, c ≤ tr.maxRank ⟨k, Nat.lt_succ_of_le hk⟩ :=
    ⟨tr.steps, le_rfl, hmax_last⟩
  set k := Nat.find hex
  obtain ⟨hk_le, hk_ge⟩ := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    have hfin : (⟨k, Nat.lt_succ_of_le hk_le⟩ : Fin (tr.steps + 1)) = 0 := Fin.ext hk_eq
    have hc0 : c ≤ tr.maxRank 0 := hfin ▸ hk_ge
    rw [tr.maxRank_zero] at hc0
    omega
  let i : Fin tr.steps := ⟨k - 1, by omega⟩
  have hlt_prev : tr.maxRank i.castSucc < c := by
    have hmin := Nat.find_min hex (show k - 1 < k by omega)
    push Not at hmin
    exact hmin (by omega)
  have hge_succ : c ≤ tr.maxRank i.succ := by
    have hfin : i.succ = ⟨k, Nat.lt_succ_of_le hk_le⟩ := Fin.ext (by simp [i]; omega)
    simpa [hfin] using hk_ge
  have hnot_W2 : tr.expanded i ∉ W2 G (tr.tree i.castSucc) := by
    intro hW2
    rw [tr.maxRank_succ_of_W2 hW2] at hge_succ
    omega
  have hstep : tr.maxRank i.succ = tr.maxRank i.castSucc + 1 := tr.maxRank_succ_of_not_W2 hnot_W2
  have hprev_eq : tr.maxRank i.castSucc = c - 1 := by omega
  have hsucc_eq : tr.maxRank i.succ = c := by omega
  have hW2_empty : W2 G (tr.tree i.castSucc) = ∅ := by
    by_contra hne
    exact hnot_W2 ((tr.choice_rule i).1 (Set.nonempty_iff_ne_empty.mpr hne))
  refine ⟨i, hprev_eq, hsucc_eq, hW2_empty, fun x ↦ ⟨fun hx ↦ ?_, fun hrx ↦ ?_⟩⟩
  · have := tr.rank_le_maxRank hx
    omega
  · by_contra hx_not
    have hxa : x ≠ a := fun h ↦ hx_not (h ▸ tr.root_mem_verts i.castSucc)
    obtain ⟨j, hj, _⟩ := tr.exists_unique_add_step hxa
    have hij : i ≤ j := by
      by_contra hlt'
      have hle' : j.succ ≤ i.castSucc :=
        Fin.le_def.mpr (by have : j.1 < i.1 := not_le.mp hlt'; simp; omega)
      exact hx_not ((tr.mem_verts_iff_le_of_mem_outside hj _).mpr hle')
    have hr_ge : tr.maxRank i.succ ≤ tr.rank x := by
      rw [tr.rank_eq_maxRank_succ_of_mem_outside hj]
      exact tr.maxRank_mono (Fin.succ_le_succ_iff.mpr hij)
    omega

/-- **Immediate-Next Lemma**: if `u = expanded i ∉ W₂(T^(i))` adds the unique vertex `v` and
`V_{T^(i+1)}(v) ≠ ∅`, then the very next iteration expands `v` (`T_v = T^u`). -/
theorem expanded_succ_of_not_W2 {i : Fin tr.steps} {v : V}
    (hnotW2 : tr.expanded i ∉ W2 G (tr.tree i.castSucc))
    (hv : v ∈ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i))
    (hv_out : (outsideNeighbors G (tr.tree i.succ) v).Nonempty) :
    ∃ hlt : i.1 + 1 < tr.steps, tr.expanded ⟨i.1 + 1, hlt⟩ = v := by
  have hW2_empty : W2 G (tr.tree i.castSucc) = ∅ := by
    by_contra hne
    exact hnotW2 ((tr.choice_rule i).1 (Set.nonempty_iff_ne_empty.mpr hne))
  have hsing : outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i) = {v} := by
    have hcard : (outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i)).ncard = 1 := by
      rcases tr.expanded_mem_W2_or_W1_or_W0 i with h2 | h1 | h0
      · exact (hnotW2 h2).elim
      · exact h1.2.1
      · exact h0.2.1
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hcard
    have : v = w := by simpa [hw] using hv
    exact this ▸ hw
  have hverts_succ : (tr.tree i.succ).verts = (tr.tree i.castSucc).verts ∪ {v} := by
    rw [tr.tree_succ i, verts_expandSubgraph G (tr.expanded_mem_verts i), hsing]
  have hlt : i.1 + 1 < tr.steps := by
    by_contra hge
    have hlast : i.succ = Fin.last tr.steps := Fin.ext (by simp; omega)
    obtain ⟨w, hw⟩ := hv_out
    rw [hlast, mem_outsideNeighbors, tr.verts_last] at hw
    exact hw.1 (Set.mem_univ w)
  let j : Fin tr.steps := ⟨i.1 + 1, hlt⟩
  have hj_tree : tr.tree j.castSucc = tr.tree i.succ := rfl
  have hv_mem : v ∈ (tr.tree j.castSucc).verts := by
    rw [hj_tree, hverts_succ]; exact Or.inr rfl
  have hno_old_W2 : ∀ w ∈ (tr.tree i.castSucc).verts, w ∉ W2 G (tr.tree j.castSucc) :=
    fun w hw ↦ notMem_W2_of_W2_eq_empty G (tr.verts_mono (Fin.castSucc_le_succ i)) hW2_empty hw
  refine ⟨hlt, ?_⟩
  rcases mem_W2_or_W1_or_W0 G hv_mem hv_out with hv2 | hv1 | hv0
  · have hchoice := (tr.choice_rule j).1 ⟨v, hv2⟩
    have hmem_s : tr.expanded j ∈ (tr.tree i.castSucc).verts ∪ {v} := by
      rw [← hverts_succ, ← hj_tree]; exact hchoice.1
    rcases hmem_s with hold | hnew
    · exact (hno_old_W2 _ hold hchoice).elim
    · exact hnew
  · have hW2_succ_empty : W2 G (tr.tree j.castSucc) = ∅ := by
      ext w
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hw2
      have hmem_s : w ∈ (tr.tree i.castSucc).verts ∪ {v} := by
        rw [← hverts_succ, ← hj_tree]; exact hw2.1
      rcases hmem_s with hold | rfl
      · exact hno_old_W2 w hold hw2
      · exact Set.disjoint_left.mp (W2_disjoint_W1 G _) hw2 hv1
    have hW1_empty : W1 G (tr.tree i.castSucc) = ∅ := by
      by_contra hne
      have hi1 : tr.expanded i ∈ W1 G (tr.tree i.castSucc) :=
        (tr.choice_rule i).2.1 hW2_empty (Set.nonempty_iff_ne_empty.mpr hne)
      obtain ⟨_, _, w, hw, hwge2⟩ := hi1
      have hwv : w = v := by simpa [hsing] using hw
      rw [hwv, ← tr.tree_succ i] at hwge2
      exact Set.disjoint_left.mp (W2_disjoint_W1 G _) ⟨hv_mem, hwge2⟩ hv1
    have hno_old_W1 : ∀ w ∈ (tr.tree i.castSucc).verts, w ∉ W1 G (tr.tree j.castSucc) :=
      fun w hw ↦ notMem_W1_of_W2_W1_eq_empty G (tr.verts_mono (Fin.castSucc_le_succ i))
        hW2_empty hW1_empty hw
    have hchoice := (tr.choice_rule j).2.1 hW2_succ_empty ⟨v, hv1⟩
    have hmem_s : tr.expanded j ∈ (tr.tree i.castSucc).verts ∪ {v} := by
      rw [← hverts_succ, ← hj_tree]; exact hchoice.1
    rcases hmem_s with hold | hnew
    · exact (hno_old_W1 _ hold hchoice).elim
    · exact hnew
  · have hW2_succ_empty : W2 G (tr.tree j.castSucc) = ∅ := by
      ext w
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hw2
      have hmem_s : w ∈ (tr.tree i.castSucc).verts ∪ {v} := by
        rw [← hverts_succ, ← hj_tree]; exact hw2.1
      rcases hmem_s with hold | rfl
      · exact hno_old_W2 w hold hw2
      · exact Set.disjoint_left.mp (W2_disjoint_W0 G _) hw2 hv0
    have hW1_empty : W1 G (tr.tree i.castSucc) = ∅ := by
      by_contra hne
      have hi1 : tr.expanded i ∈ W1 G (tr.tree i.castSucc) :=
        (tr.choice_rule i).2.1 hW2_empty (Set.nonempty_iff_ne_empty.mpr hne)
      obtain ⟨_, _, w, hw, hwge2⟩ := hi1
      have hwv : w = v := by simpa [hsing] using hw
      rw [hwv, ← tr.tree_succ i] at hwge2
      exact Set.disjoint_left.mp (W2_disjoint_W0 G _) ⟨hv_mem, hwge2⟩ hv0
    have hno_old_W1 : ∀ w ∈ (tr.tree i.castSucc).verts, w ∉ W1 G (tr.tree j.castSucc) :=
      fun w hw ↦ notMem_W1_of_W2_W1_eq_empty G (tr.verts_mono (Fin.castSucc_le_succ i))
        hW2_empty hW1_empty hw
    have hW1_succ_empty : W1 G (tr.tree j.castSucc) = ∅ := by
      ext w
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hw1
      have hmem_s : w ∈ (tr.tree i.castSucc).verts ∪ {v} := by
        rw [← hverts_succ, ← hj_tree]; exact hw1.1
      rcases hmem_s with hold | rfl
      · exact hno_old_W1 w hold hw1
      · exact Set.disjoint_left.mp (W1_disjoint_W0 G _) hw1 hv0
    obtain ⟨hmem_w0, hmax_join⟩ := (tr.choice_rule j).2.2 hW2_succ_empty hW1_succ_empty
    have hle_join : tr.joinOrder v ≤ tr.joinOrder (tr.expanded j) := hmax_join v hv0
    have hmem_s : tr.expanded j ∈ (tr.tree i.castSucc).verts ∪ {v} := by
      rw [← hverts_succ, ← hj_tree]; exact hmem_w0.1
    rcases hmem_s with hold | hnew
    · have hlt_join : tr.joinOrder (tr.expanded j) < tr.joinOrder v :=
        tr.joinOrder_step_lt i hold hv.1
      omega
    · exact hnew

/-- **Sentence 1 (`main.tex:286-287`)**: if `uv ∈ E(G)` with `r(u) < r(v)` and `u = expanded i`,
then `v ∉ V(T_u)` (hence `u = p(v)` and `u ∉ W₂(T_u)`). -/
theorem notMem_tree_before_of_adj_of_rank_lt {i : Fin tr.steps} {v : V}
    (hadj : G.Adj (tr.expanded i) v) (hr : tr.rank (tr.expanded i) < tr.rank v) :
    v ∉ (tr.tree i.castSucc).verts := by
  intro hv_mem
  set u := tr.expanded i
  have h1 : 1 < tr.rank u + 1 := by have := tr.one_le_rank u; omega
  obtain ⟨j, _, _, hW2_empty, hj_iff⟩ := tr.exists_step_creating_rank h1 ⟨v, hr⟩
  have hu_j : u ∈ (tr.tree j.castSucc).verts := (hj_iff u).mpr (Nat.lt_succ_self _)
  have hv_not_j : v ∉ (tr.tree j.castSucc).verts := fun h ↦ by
    have := (hj_iff v).mp h; omega
  have hj_lt_i : j < i := by
    by_contra hge
    exact hv_not_j (tr.verts_mono (not_lt.mp hge) hv_mem)
  obtain ⟨x, hx⟩ := tr.outsideNeighbors_expanded_nonempty i
  have hx_not_j : x ∉ (tr.tree j.castSucc).verts := fun h ↦
    hx.1 (tr.verts_mono (le_of_lt hj_lt_i) h)
  have hxv : x ≠ v := fun h ↦ hx.1 (h ▸ hv_mem)
  have hsub : ({x, v} : Set V) ⊆ outsideNeighbors G (tr.tree j.castSucc) u := by
    intro w hw
    rcases hw with rfl | rfl
    · exact ⟨hx_not_j, hx.2⟩
    · exact ⟨hv_not_j, hadj⟩
  have h2 : 2 ≤ (outsideNeighbors G (tr.tree j.castSucc) u).ncard := by
    calc 2 = ({x, v} : Set V).ncard := (Set.ncard_pair hxv).symm
      _ ≤ (outsideNeighbors G (tr.tree j.castSucc) u).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
  have : u ∈ W2 G (tr.tree j.castSucc) := ⟨hu_j, h2⟩
  rw [hW2_empty] at this
  exact this

/-- Rank-characterization bullet 1 (`main.tex:296`): for `u = p(v)`, `u ∈ W₂(T_u) ↔ r(u) = r(v)`. -/
theorem mem_W2_iff_rank_eq {i : Fin tr.steps} {v : V}
    (hv : v ∈ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i)) :
    tr.expanded i ∈ W2 G (tr.tree i.castSucc) ↔ tr.rank (tr.expanded i) = tr.rank v := by
  constructor
  · intro hW2
    exact (tr.rank_of_mem_outside_W2 hv hW2).symm
  · intro heq
    by_contra hnotW2
    have h1 := tr.rank_of_mem_outside_not_W2 hv hnotW2
    have h2 := tr.rank_le_maxRank (tr.expanded_mem_verts i)
    omega

/-- The root `a` does not have a unique rank (since `d_G(a) ≥ 2`). -/
theorem root_notMem_uniqueRankSet : a ∉ tr.uniqueRankSet := by
  intro haU
  have h0 : tr.expanded ⟨0, tr.steps_pos⟩ = a := tr.expanded_zero
  have hW2 : tr.expanded ⟨0, tr.steps_pos⟩ ∈
      W2 G (tr.tree (⟨0, tr.steps_pos⟩ : Fin tr.steps).castSucc) := by
    refine ⟨tr.expanded_mem_verts ⟨0, tr.steps_pos⟩, ?_⟩
    rw [h0]
    have hset : outsideNeighbors G (tr.tree (⟨0, tr.steps_pos⟩ : Fin tr.steps).castSucc) a =
        G.neighborSet a := by
      ext v
      simp only [mem_outsideNeighbors, mem_neighborSet]
      change (v ∉ (tr.tree 0).verts ∧ G.Adj a v) ↔ G.Adj a v
      rw [tr.tree_zero]
      constructor
      · exact fun h ↦ h.2
      · intro hadj
        exact ⟨by simpa [SimpleGraph.singletonSubgraph] using hadj.ne', hadj⟩
    rw [hset]
    exact tr.deg_root_ge_two
  obtain ⟨v, hv⟩ := tr.outsideNeighbors_expanded_nonempty ⟨0, tr.steps_pos⟩
  have hrv : tr.rank v = tr.rank a := by
    rw [tr.rank_of_mem_outside_W2 hv hW2, h0]
  have hva : v = a := haU v hrv
  rw [hva] at hv
  exact hv.1 (tr.root_mem_verts _)

/-- Rank-characterization bullet 2 (`main.tex:299`):
for `u = p(v)`, `u ∈ W₁(T_u) ↔ r(u) < r(v) ∧ v ∉ U`. -/
theorem mem_W1_iff_rank_lt_not_mem_U {i : Fin tr.steps} {v : V}
    (hv : v ∈ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i)) :
    tr.expanded i ∈ W1 G (tr.tree i.castSucc) ↔
      tr.rank (tr.expanded i) < tr.rank v ∧ v ∉ tr.uniqueRankSet := by
  constructor
  · intro hW1
    have hnotW2 : tr.expanded i ∉ W2 G (tr.tree i.castSucc) :=
      fun h2 ↦ Set.disjoint_left.mp (W2_disjoint_W1 G _) h2 hW1
    have hlt : tr.rank (tr.expanded i) < tr.rank v := by
      rw [tr.rank_of_mem_outside_not_W2 hv hnotW2]
      have := tr.rank_le_maxRank (tr.expanded_mem_verts i)
      omega
    refine ⟨hlt, fun hvU ↦ ?_⟩
    obtain ⟨_, hcard, v', hv', hv'2⟩ := hW1
    obtain ⟨w₀, hw₀⟩ := Set.ncard_eq_one.mp hcard
    have hvv' : v' = v := (by simpa [hw₀] using hv' : v' = w₀).trans
      (by simpa [hw₀] using hv : v = w₀).symm
    rw [hvv', ← tr.tree_succ i] at hv'2
    have hv_ne : (outsideNeighbors G (tr.tree i.succ) v).Nonempty :=
      (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    obtain ⟨hlt_s, hexp_v⟩ := tr.expanded_succ_of_not_W2 hnotW2 hv hv_ne
    let j : Fin tr.steps := ⟨i.1 + 1, hlt_s⟩
    have hj_W2 : tr.expanded j ∈ W2 G (tr.tree j.castSucc) := by
      rw [hexp_v]
      refine ⟨?_, hv'2⟩
      change v ∈ (tr.tree i.succ).verts
      rw [tr.tree_succ i, verts_expandSubgraph G (tr.expanded_mem_verts i)]
      exact Or.inr hv
    obtain ⟨w, hw⟩ := tr.outsideNeighbors_expanded_nonempty j
    have hrw : tr.rank w = tr.rank v := by
      rw [tr.rank_of_mem_outside_W2 hw hj_W2, hexp_v]
    have hwv : w = v := hvU w hrw
    exact hw.1 (hwv ▸ hexp_v ▸ tr.expanded_mem_verts j)
  · rintro ⟨hlt, hv_notU⟩
    have hnotW2 : tr.expanded i ∉ W2 G (tr.tree i.castSucc) := by
      rw [tr.mem_W2_iff_rank_eq hv]; omega
    rcases tr.expanded_mem_W2_or_W1_or_W0 i with h2 | h1 | h0
    · exact (hnotW2 h2).elim
    · exact h1
    · exfalso
      apply hv_notU
      intro w hrw
      by_contra hwv
      have hw_not_i : w ∉ (tr.tree i.castSucc).verts := by
        intro hw_mem
        have hle := tr.rank_le_maxRank hw_mem
        have hrv := tr.rank_of_mem_outside_not_W2 hv hnotW2
        omega
      have hwa : w ≠ a := fun h ↦ hw_not_i (h ▸ tr.root_mem_verts i.castSucc)
      obtain ⟨j, hj_out, _⟩ := tr.exists_unique_add_step hwa
      have hsing : outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i) = {v} := by
        obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp h0.2.1
        have : v = z := by simpa [hz] using hv
        exact this ▸ hz
      have hi_lt_j : i < j := by
        rcases lt_trichotomy i j with hlt' | rfl | hgt'
        · exact hlt'
        · exact (hwv (by simpa [hsing] using hj_out)).elim
        · exact (hw_not_i ((tr.mem_verts_iff_le_of_mem_outside hj_out _).mpr hgt')).elim
      have hW2_i_empty : W2 G (tr.tree i.castSucc) = ∅ := by
        by_contra hne
        exact hnotW2 ((tr.choice_rule i).1 (Set.nonempty_iff_ne_empty.mpr hne))
      have hW2_succ_empty : W2 G (tr.tree i.succ) = ∅ := by
        ext z
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hz2
        have hmem_s : z ∈ (tr.tree i.castSucc).verts ∪ {v} := by
          have := hz2.1
          rw [tr.tree_succ i, verts_expandSubgraph G (tr.expanded_mem_verts i), hsing] at this
          exact this
        rcases hmem_s with hold | hzv
        · exact notMem_W2_of_W2_eq_empty G (tr.verts_mono (Fin.castSucc_le_succ i))
            hW2_i_empty hold hz2
        · have hzv' : z = v := hzv
          rw [hzv'] at hz2
          obtain ⟨_, _, v', hv', hv'le1⟩ := h0
          have hvv' : v' = v := by simpa [hsing] using hv'
          rw [hvv', ← tr.tree_succ i] at hv'le1
          have := hz2.2
          omega
      let j₁ : Fin tr.steps := ⟨i.1 + 1, lt_of_le_of_lt hi_lt_j j.2⟩
      have hj₁_not_W2 : tr.expanded j₁ ∉ W2 G (tr.tree j₁.castSucc) := by
        change tr.expanded j₁ ∉ W2 G (tr.tree i.succ)
        rw [hW2_succ_empty]
        exact Set.notMem_empty _
      have hmax_jump : tr.maxRank j₁.succ = tr.maxRank i.succ + 1 :=
        tr.maxRank_succ_of_not_W2 hj₁_not_W2
      have hj₁_le_j : j₁ ≤ j := hi_lt_j
      have hrw_ge : tr.maxRank j₁.succ ≤ tr.rank w := by
        rw [tr.rank_eq_maxRank_succ_of_mem_outside hj_out]
        exact tr.maxRank_mono (Fin.succ_le_succ_iff.mpr hj₁_le_j)
      have hrv_eq : tr.rank v = tr.maxRank i.succ := tr.rank_eq_maxRank_succ_of_mem_outside hv
      omega

/-- Rank-characterization bullet 3 (`main.tex:303`):
for `u = p(v)`, `u ∈ W₀(T_u) ↔ r(u) < r(v) ∧ v ∈ U`. -/
theorem mem_W0_iff_rank_lt_mem_U {i : Fin tr.steps} {v : V}
    (hv : v ∈ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i)) :
    tr.expanded i ∈ W0 G (tr.tree i.castSucc) ↔
      tr.rank (tr.expanded i) < tr.rank v ∧ v ∈ tr.uniqueRankSet := by
  constructor
  · intro hW0
    have hnotW2 : tr.expanded i ∉ W2 G (tr.tree i.castSucc) :=
      fun h2 ↦ Set.disjoint_left.mp (W2_disjoint_W0 G _) h2 hW0
    have hnotW1 : tr.expanded i ∉ W1 G (tr.tree i.castSucc) :=
      fun h1 ↦ Set.disjoint_left.mp (W1_disjoint_W0 G _) h1 hW0
    have hlt : tr.rank (tr.expanded i) < tr.rank v := by
      rw [tr.rank_of_mem_outside_not_W2 hv hnotW2]
      have := tr.rank_le_maxRank (tr.expanded_mem_verts i)
      omega
    refine ⟨hlt, ?_⟩
    by_contra hv_notU
    exact hnotW1 ((tr.mem_W1_iff_rank_lt_not_mem_U hv).mpr ⟨hlt, hv_notU⟩)
  · rintro ⟨hlt, hvU⟩
    rcases tr.expanded_mem_W2_or_W1_or_W0 i with h2 | h1 | h0
    · have := (tr.mem_W2_iff_rank_eq hv).mp h2; omega
    · exact ((tr.mem_W1_iff_rank_lt_not_mem_U hv).mp h1).2 hvU |>.elim
    · exact h0

/-- **Unique-Rank Upward Edge Theorem**: if `u ∈ U`, `uv ∈ E(G)`, and `r(u) < r(v)`, then
`u` is expanded immediately after `p(u)`, `u = p(v)`, and `r(v) = r(u) + 1`. -/
theorem step_of_mem_U_of_adj_of_rank_lt {u v : V}
    (hu : u ∈ tr.uniqueRankSet) (hadj : G.Adj u v) (hr : tr.rank u < tr.rank v) :
    ∃ (ip iu : Fin tr.steps),
      tr.expanded ip = tr.parent u ∧
      u ∈ outsideNeighbors G (tr.tree ip.castSucc) (tr.expanded ip) ∧
      tr.expanded ip ∈ W0 G (tr.tree ip.castSucc) ∧
      iu.1 = ip.1 + 1 ∧
      tr.expanded iu = u ∧
      v ∈ outsideNeighbors G (tr.tree iu.castSucc) u ∧
      tr.parent v = u ∧
      tr.rank v = tr.rank u + 1 := by
  have hua : u ≠ a := fun h ↦ tr.root_notMem_uniqueRankSet (h ▸ hu)
  obtain ⟨ip, hip_exp, hip_out⟩ := tr.expanded_of_parent hua
  have hru_gt : tr.rank (tr.expanded ip) < tr.rank u := by
    have hle : tr.rank (tr.expanded ip) ≤ tr.rank u := hip_exp ▸ tr.rank_parent_le hua
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have : tr.expanded ip = u := hu _ heq
    exact hip_out.1 (this ▸ tr.expanded_mem_verts ip)
  have hip_W0 : tr.expanded ip ∈ W0 G (tr.tree ip.castSucc) :=
    (tr.mem_W0_iff_rank_lt_mem_U hip_out).mpr ⟨hru_gt, hu⟩
  have hip_not_W2 : tr.expanded ip ∉ W2 G (tr.tree ip.castSucc) :=
    fun h2 ↦ Set.disjoint_left.mp (W2_disjoint_W0 G _) h2 hip_W0
  have hv_not_succ : v ∉ (tr.tree ip.succ).verts := by
    intro hv_mem
    have hle := tr.rank_le_maxRank hv_mem
    have hru_max := tr.rank_eq_maxRank_succ_of_mem_outside hip_out
    omega
  have hv_out_succ : v ∈ outsideNeighbors G (tr.tree ip.succ) u := ⟨hv_not_succ, hadj⟩
  obtain ⟨hlt_s, hiu_exp⟩ := tr.expanded_succ_of_not_W2 hip_not_W2 hip_out ⟨v, hv_out_succ⟩
  let iu : Fin tr.steps := ⟨ip.1 + 1, hlt_s⟩
  have hv_out_iu : v ∈ outsideNeighbors G (tr.tree iu.castSucc) u := hv_out_succ
  have hv_out_iu' : v ∈ outsideNeighbors G (tr.tree iu.castSucc) (tr.expanded iu) := by
    rwa [hiu_exp]
  have hpv : tr.parent v = u := (tr.parent_eq_expanded_of_mem_outside hv_out_iu').trans hiu_exp
  have hiu_not_W2 : tr.expanded iu ∉ W2 G (tr.tree iu.castSucc) := by
    rw [tr.mem_W2_iff_rank_eq hv_out_iu', hiu_exp]; omega
  have hrv : tr.rank v = tr.rank u + 1 := by
    rw [tr.rank_of_mem_outside_not_W2 hv_out_iu' hiu_not_W2]
    change 1 + tr.maxRank ip.succ = tr.rank u + 1
    rw [← tr.rank_eq_maxRank_succ_of_mem_outside hip_out]
    omega
  exact ⟨ip, iu, hip_exp, hip_out, hip_W0, rfl, hiu_exp, hv_out_iu, hpv, hrv⟩

/-! ### 3. Lemmas 1–4 of Section 3 (`main.tex:305-375`) -/

/-- **Lemma 1** (`main.tex:305-310`): if `uvw` is a path of `G` with `{u, v} ⊆ U` and
`r(u) < r(v) < r(w)`, then `d_G(v) = 2`. -/
theorem lemma1_deg_eq_two {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w)
    (hu : u ∈ tr.uniqueRankSet) (hv : v ∈ tr.uniqueRankSet)
    (hruv : tr.rank u < tr.rank v) (hrvw : tr.rank v < tr.rank w) :
    (G.neighborSet v).ncard = 2 := by
  have huw : u ≠ w := fun h ↦ by rw [h] at hruv; omega
  have hpair_sub : ({u, w} : Set V) ⊆ G.neighborSet v := by
    intro x hx
    rcases hx with rfl | rfl
    · exact huv.symm
    · exact hvw
  suffices hsub : G.neighborSet v ⊆ {u, w} by
    have heq : G.neighborSet v = {u, w} := Set.Subset.antisymm hsub hpair_sub
    rw [heq, Set.ncard_pair huw]
  intro x hx
  by_contra hx_not
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx_not
  obtain ⟨hxu, hxw⟩ := hx_not
  have hxv : G.Adj x v := hx.symm
  obtain ⟨ip, iu, _, hip_out, hip_W0, _, hiu_exp, hv_out_iu, _, _⟩ :=
    tr.step_of_mem_U_of_adj_of_rank_lt hu huv hruv
  have hv_out_iu' : v ∈ outsideNeighbors G (tr.tree iu.castSucc) (tr.expanded iu) := by
    rwa [hiu_exp]
  have hiu_W0 : tr.expanded iu ∈ W0 G (tr.tree iu.castSucc) :=
    (tr.mem_W0_iff_rank_lt_mem_U hv_out_iu').mpr ⟨by rwa [hiu_exp], hv⟩
  have hrx_ne_v : tr.rank x ≠ tr.rank v := fun h ↦ hxv.ne (hv x h)
  have hrx_ne_u : tr.rank x ≠ tr.rank u := fun h ↦ hxu (hu x h)
  have hrx_not_gt_v : ¬tr.rank v < tr.rank x := by
    intro hgt
    have hnot_iu : x ∉ (tr.tree iu.succ).verts ∧ w ∉ (tr.tree iu.succ).verts := by
      have hrv_max : tr.rank v = tr.maxRank iu.succ :=
        tr.rank_eq_maxRank_succ_of_mem_outside hv_out_iu'
      exact ⟨fun h ↦ by have := tr.rank_le_maxRank h; omega,
        fun h ↦ by have := tr.rank_le_maxRank h; omega⟩
    have h2 : 2 ≤ (outsideNeighbors G (tr.tree iu.succ) v).ncard := by
      have hsub2 : ({x, w} : Set V) ⊆ outsideNeighbors G (tr.tree iu.succ) v := by
        intro y hy
        rcases hy with rfl | rfl
        · exact ⟨hnot_iu.1, hx⟩
        · exact ⟨hnot_iu.2, hvw⟩
      calc 2 = ({x, w} : Set V).ncard := (Set.ncard_pair hxw).symm
        _ ≤ (outsideNeighbors G (tr.tree iu.succ) v).ncard :=
          Set.ncard_le_ncard hsub2 (Set.toFinite _)
    obtain ⟨_, hcard, v', hv', hv'le1⟩ := hiu_W0
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hcard
    have hvv' : v' = v := (by simpa [hz] using hv' : v' = z).trans
      (by simpa [hz] using hv_out_iu' : v = z).symm
    rw [hvv', ← tr.tree_succ iu] at hv'le1
    omega
  have hrx_lt_u : tr.rank x < tr.rank u := by omega
  have hip_not_W2 : tr.expanded ip ∉ W2 G (tr.tree ip.castSucc) :=
    fun h2 ↦ Set.disjoint_left.mp (W2_disjoint_W0 G _) h2 hip_W0
  have hip_not_W1 : tr.expanded ip ∉ W1 G (tr.tree ip.castSucc) :=
    fun h1 ↦ Set.disjoint_left.mp (W1_disjoint_W0 G _) h1 hip_W0
  have hW2_ip : W2 G (tr.tree ip.castSucc) = ∅ := by
    by_contra hne
    exact hip_not_W2 ((tr.choice_rule ip).1 (Set.nonempty_iff_ne_empty.mpr hne))
  have hW1_ip : W1 G (tr.tree ip.castSucc) = ∅ := by
    by_contra hne
    exact hip_not_W1 ((tr.choice_rule ip).2.1 hW2_ip (Set.nonempty_iff_ne_empty.mpr hne))
  have hmax_ip : tr.maxRank ip.castSucc + 1 = tr.rank u := by
    rw [tr.rank_eq_maxRank_succ_of_mem_outside hip_out, tr.maxRank_succ_of_not_W2 hip_not_W2]
  have hx_mem_ip : x ∈ (tr.tree ip.castSucc).verts := by
    by_contra hx_not
    have hxa : x ≠ a := fun h ↦ hx_not (h ▸ tr.root_mem_verts ip.castSucc)
    obtain ⟨j, hj_out, _⟩ := tr.exists_unique_add_step hxa
    have hip_le_j : ip ≤ j := by
      by_contra hlt'
      have hle' : j.succ ≤ ip.castSucc :=
        Fin.le_def.mpr (by have : j.1 < ip.1 := not_le.mp hlt'; simp; omega)
      exact hx_not ((tr.mem_verts_iff_le_of_mem_outside hj_out _).mpr hle')
    have hrx_ge : tr.rank u ≤ tr.rank x := by
      rw [tr.rank_eq_maxRank_succ_of_mem_outside hip_out,
        tr.rank_eq_maxRank_succ_of_mem_outside hj_out]
      exact tr.maxRank_mono (Fin.succ_le_succ_iff.mpr hip_le_j)
    omega
  have hu_not_ip : u ∉ (tr.tree ip.castSucc).verts := hip_out.1
  have hv_not_ip : v ∉ (tr.tree ip.castSucc).verts := fun h ↦ by
    have := tr.rank_le_maxRank h; omega
  have hw_not_ip : w ∉ (tr.tree ip.castSucc).verts := fun h ↦ by
    have := tr.rank_le_maxRank h; omega
  have hv_out_x : v ∈ outsideNeighbors G (tr.tree ip.castSucc) x := ⟨hv_not_ip, hxv⟩
  rcases mem_W2_or_W1_or_W0 G hx_mem_ip ⟨v, hv_out_x⟩ with hx2 | hx1 | hx0
  · rw [hW2_ip] at hx2; exact hx2
  · rw [hW1_ip] at hx1; exact hx1
  · obtain ⟨_, hcard_x, v', hv', hv'le1⟩ := hx0
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hcard_x
    have hvv' : v' = v := (by simpa [hz] using hv' : v' = z).trans
      (by simpa [hz] using hv_out_x : v = z).symm
    have hsing_x : outsideNeighbors G (tr.tree ip.castSucc) x = {v} := by
      have : v = z := by simpa [hz] using hv_out_x
      exact this ▸ hz
    rw [hvv', outsideNeighbors_expandSubgraph_of_singleton G hx_mem_ip hsing_x] at hv'le1
    have hsub2 : ({u, w} : Set V) ⊆ outsideNeighbors G (tr.tree ip.castSucc) v := by
      intro y hy
      rcases hy with rfl | rfl
      · exact ⟨hu_not_ip, huv.symm⟩
      · exact ⟨hw_not_ip, hvw⟩
    have h2 : 2 ≤ (outsideNeighbors G (tr.tree ip.castSucc) v).ncard := by
      calc 2 = ({u, w} : Set V).ncard := (Set.ncard_pair huw).symm
        _ ≤ (outsideNeighbors G (tr.tree ip.castSucc) v).ncard :=
          Set.ncard_le_ncard hsub2 (Set.toFinite _)
    omega

/-- **Lemma 2** (`main.tex:322-325`): each vertex `u` of `G` has at most one neighbor `v` in `G`
with `r(u) < r(v)`. -/
theorem lemma2_at_most_one_higher_neighbor {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w)
    (hruv : tr.rank u < tr.rank v) (hruw : tr.rank u < tr.rank w) :
    v = w := by
  by_contra hvw
  have h1 : 1 < tr.rank u + 1 := by have := tr.one_le_rank u; omega
  obtain ⟨j, _, _, hW2_empty, hj_iff⟩ := tr.exists_step_creating_rank h1 ⟨v, hruv⟩
  have hu_mem : u ∈ (tr.tree j.castSucc).verts := (hj_iff u).mpr (Nat.lt_succ_self _)
  have hv_not : v ∉ (tr.tree j.castSucc).verts := fun h ↦ by have := (hj_iff v).mp h; omega
  have hw_not : w ∉ (tr.tree j.castSucc).verts := fun h ↦ by have := (hj_iff w).mp h; omega
  have hsub : ({v, w} : Set V) ⊆ outsideNeighbors G (tr.tree j.castSucc) u := by
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨hv_not, huv⟩
    · exact ⟨hw_not, huw⟩
  have h2 : 2 ≤ (outsideNeighbors G (tr.tree j.castSucc) u).ncard := by
    calc 2 = ({v, w} : Set V).ncard := (Set.ncard_pair hvw).symm
      _ ≤ (outsideNeighbors G (tr.tree j.castSucc) u).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
  have : u ∈ W2 G (tr.tree j.castSucc) := ⟨hu_mem, h2⟩
  rw [hW2_empty] at this
  exact this

/-- **Lemma 3** (`main.tex:352-356`): if `uv` is an edge of `G` with `u ∈ V₂(F)`, then
`r(u) ≥ r(v)`. -/
theorem lemma3_rank_ge_of_mem_V2 {u v : V}
    (hadj : G.Adj u v) (hu : u ∈ internalSet tr.rankForest) :
    tr.rank v ≤ tr.rank u := by
  by_contra hlt
  push Not at hlt
  have huT : u ∈ internalSet tr.outputTree := by
    rw [mem_internalSet] at hu ⊢
    have hsub : tr.rankForest.neighborSet u ⊆ tr.outputTree.neighborSet u :=
      fun _ hw ↦ hw.1
    exact hu.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
  obtain ⟨i, hi⟩ := tr.exists_expanded_iff_mem_internal.mpr huT
  have hv_not : v ∉ (tr.tree i.castSucc).verts :=
    tr.notMem_tree_before_of_adj_of_rank_lt (hi ▸ hadj) (hi ▸ hlt)
  have hv_out : v ∈ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i) :=
    ⟨hv_not, hi ▸ hadj⟩
  have hnotW2 : tr.expanded i ∉ W2 G (tr.tree i.castSucc) := by
    rw [tr.mem_W2_iff_rank_eq hv_out, hi]; omega
  have hua : u ≠ a := by
    intro h
    have hi0 : i = ⟨0, tr.steps_pos⟩ :=
      tr.expanded_injective (hi.trans (h.trans tr.expanded_zero.symm))
    subst hi0
    have hW2 : tr.expanded ⟨0, tr.steps_pos⟩ ∈
        W2 G (tr.tree (⟨0, tr.steps_pos⟩ : Fin tr.steps).castSucc) := by
      refine ⟨tr.expanded_mem_verts _, ?_⟩
      rw [tr.expanded_zero]
      have hset : outsideNeighbors G (tr.tree (⟨0, tr.steps_pos⟩ : Fin tr.steps).castSucc) a =
          G.neighborSet a := by
        ext x
        simp only [mem_outsideNeighbors, mem_neighborSet]
        change (x ∉ (tr.tree 0).verts ∧ G.Adj a x) ↔ G.Adj a x
        rw [tr.tree_zero]
        exact ⟨fun h ↦ h.2, fun h' ↦ ⟨by simpa [SimpleGraph.singletonSubgraph] using h'.ne', h'⟩⟩
      rw [hset]
      exact tr.deg_root_ge_two
    exact hnotW2 hW2
  have hsub_F : tr.rankForest.neighborSet u ⊆ {tr.parent u} := by
    intro w hw
    rcases tr.outputTree_adj_iff_parent.mp hw.1 with ⟨_, hpu⟩ | ⟨hwa, hpw⟩
    · exact hpu.symm
    · have hw_out : w ∈ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i) :=
        (tr.mem_outside_iff_parent).mpr ⟨hwa, hpw.trans hi.symm⟩
      have hW2 : tr.expanded i ∈ W2 G (tr.tree i.castSucc) :=
        (tr.mem_W2_iff_rank_eq hw_out).mpr (hi.symm ▸ hw.2)
      exact (hnotW2 hW2).elim
  have hle1 : (tr.rankForest.neighborSet u).ncard ≤ 1 := by
    calc (tr.rankForest.neighborSet u).ncard ≤ ({tr.parent u} : Set V).ncard :=
          Set.ncard_le_ncard hsub_F (Set.toFinite _)
      _ = 1 := Set.ncard_singleton _
  rw [mem_internalSet] at hu
  omega

/-- **Lemma 4** (`main.tex:362-368`): if `uv` is an edge of `G` with `u ∈ U` and `v ∈ L(F)`, then
`r(u) > r(v)`. -/
theorem lemma4_rank_gt_of_mem_U_of_mem_leaf {u v : V}
    (hadj : G.Adj u v) (hu : u ∈ tr.uniqueRankSet) (hv : v ∈ leafSet tr.rankForest) :
    tr.rank v < tr.rank u := by
  by_contra hle
  push Not at hle
  have hne : tr.rank u ≠ tr.rank v := fun h ↦ hadj.ne (hu v h.symm).symm
  have hlt : tr.rank u < tr.rank v := lt_of_le_of_ne hle hne
  obtain ⟨_, iu, _, _, _, _, hiu_exp, hv_out_iu, _, _⟩ :=
    tr.step_of_mem_U_of_adj_of_rank_lt hu hadj hlt
  have hv_out_iu' : v ∈ outsideNeighbors G (tr.tree iu.castSucc) (tr.expanded iu) := by
    rwa [hiu_exp]
  have hiu_not_W2 : tr.expanded iu ∉ W2 G (tr.tree iu.castSucc) := by
    rw [tr.mem_W2_iff_rank_eq hv_out_iu', hiu_exp]; omega
  rcases tr.expanded_mem_W2_or_W1_or_W0 iu with h2 | h1 | h0
  · exact hiu_not_W2 h2
  · obtain ⟨_, hcard, v', hv', hv'2⟩ := h1
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hcard
    have hvv' : v' = v := (by simpa [hz] using hv' : v' = z).trans
      (by simpa [hz] using hv_out_iu' : v = z).symm
    rw [hvv', ← tr.tree_succ iu] at hv'2
    have hv_ne : (outsideNeighbors G (tr.tree iu.succ) v).Nonempty :=
      (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    obtain ⟨hlt_s, hj_exp⟩ := tr.expanded_succ_of_not_W2 hiu_not_W2 hv_out_iu' hv_ne
    let j : Fin tr.steps := ⟨iu.1 + 1, hlt_s⟩
    have hj_W2 : tr.expanded j ∈ W2 G (tr.tree j.castSucc) := by
      rw [hj_exp]
      refine ⟨?_, hv'2⟩
      change v ∈ (tr.tree iu.succ).verts
      rw [tr.tree_succ iu, verts_expandSubgraph G (tr.expanded_mem_verts iu)]
      exact Or.inr hv_out_iu'
    have hsub : outsideNeighbors G (tr.tree j.castSucc) (tr.expanded j) ⊆
        tr.rankForest.neighborSet v := by
      intro w hw
      refine ⟨hj_exp ▸ tr.outputTree_adj_of_mem_outside hw, ?_⟩
      rw [tr.rank_of_mem_outside_W2 hw hj_W2, hj_exp]
    have h2' : 2 ≤ (tr.rankForest.neighborSet v).ncard := by
      calc 2 ≤ (outsideNeighbors G (tr.tree j.castSucc) (tr.expanded j)).ncard := hj_W2.2
        _ ≤ (tr.rankForest.neighborSet v).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [mem_leafSet] at hv
    omega
  · have hvU : v ∈ tr.uniqueRankSet := ((tr.mem_W0_iff_rank_lt_mem_U hv_out_iu').mp h0).2
    have h0' : (tr.rankForest.neighborSet v).ncard = 0 := by
      rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
      intro w hw
      exact hw.1.ne' (hvU w hw.2.symm)
    rw [mem_leafSet] at hv
    omega

end TreeAlgoTrace

end Papers.arxiv_2303_03125
