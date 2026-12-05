module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiri Chechik, Shay Mozes, Oren Weimann,
   "Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs", arXiv:2307.07222,
   https://arxiv.org/abs/2307.07222. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07222.DecompSepPaths

import Mathlib.Tactic.Linarith

/-!
# Apices and Boundary Subpaths of Decomposition Pieces (Section 2)

This module formalizes the apex-count bound and boundary-subpath decomposition of pieces in the
decomposition tree $\mathcal{T}$ of Chechik--Mozes--Weimann (`arXiv:2307.07222`, Section 2):

## Main definitions

* `Papers.arxiv_2307_07222.DecompTree.apices`: the $O(\log n)$ apices $\partial H \cap V(H_1)
  \cap V(H_2)$ of an internal piece $H$.
* `Papers.arxiv_2307_07222.BdrySubPathEntry` and `DecompTree.bdrySubPaths`: the $O(\log^3 n)$
  pairwise-disjoint nonempty forward directed subpaths of ancestor separator paths partitioning
  $\partial H$.

## Main results

* `Papers.arxiv_2307_07222.DecompTree.card_apices_le`: `|apices p| ≤ 2 * DT.depth + 2`.
* `Papers.arxiv_2307_07222.DecompTree.exists_bdrySubPaths`: $O(\log^3 n)$ partition of
  $\partial H$ into directed subpaths of ancestor separator paths.

## References

* Mikkel Thorup, *"Compact oracles for reachability and approximate distances in planar digraphs"*,
  Journal of the ACM **51**(6) (2004), 993--1024, Section 2.
* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

open SimpleGraph TauCeti ChenYuPlanar

section SharedCycleEdgesAndApices

variable {V : Type*} {G : Digraph V}
variable {Tri : PlanarTriangulation G.toSimpleGraphInclusive} {T : DipathSpanningTree G}

/-- If two vertices `a, b` on a simple path `p` in a tree `T.tree` are adjacent in `T.tree`, then
the edge `s(a, b)` belongs to `p.edges`. -/
lemma mem_edges_treePath_of_adj {u v a b : V}
    (p : T.tree.Walk u v) (hp : p.IsPath)
    (ha : a ∈ p.support) (hb : b ∈ p.support) (hab : T.tree.Adj a b) :
    s(a, b) ∈ p.edges := by
  classical
  have hwalk : ∃ q : T.tree.Walk a b, q.IsPath ∧ ∀ e ∈ q.edges, e ∈ p.edges := by
    by_cases hbd : b ∈ (p.dropUntil a ha).support
    · refine ⟨(p.dropUntil a ha).takeUntil b hbd, (hp.dropUntil ha).takeUntil hbd, fun e he ↦ ?_⟩
      exact Walk.edges_dropUntil_subset_edges _ ha (Walk.edges_takeUntil_subset_edges _ hbd he)
    · have had : a ∈ (p.dropUntil b hb).support := by
        have hb_t : b ∈ (p.takeUntil a ha).support := by
          have := congrArg Walk.support (p.take_spec ha)
          rw [Walk.support_append] at this
          have hmem : b ∈ (p.takeUntil a ha).support ++ (p.dropUntil a ha).support.tail := by
            rw [this]; exact hb
          rcases List.mem_append.mp hmem with h1 | h2
          · exact h1
          · exact (hbd (List.mem_of_mem_tail h2)).elim
        by_contra hna
        have ha_t : a ∈ (p.takeUntil b hb).support := by
          have := congrArg Walk.support (p.take_spec hb)
          rw [Walk.support_append] at this
          have hmem : a ∈ (p.takeUntil b hb).support ++ (p.dropUntil b hb).support.tail := by
            rw [this]; exact ha
          rcases List.mem_append.mp hmem with h1 | h2
          · exact h1
          · exact (hna (List.mem_of_mem_tail h2)).elim
        obtain ⟨ia, hia, hget_ia⟩ := List.getElem_of_mem ha
        obtain ⟨ib, hib, hget_ib⟩ := List.getElem_of_mem hb
        have hpre_a : (p.takeUntil a ha).support <+: p.support := by
          have := congrArg Walk.support (p.take_spec ha)
          rw [Walk.support_append] at this; exact ⟨_, this⟩
        have hpre_b : (p.takeUntil b hb).support <+: p.support := by
          have := congrArg Walk.support (p.take_spec hb)
          rw [Walk.support_append] at this; exact ⟨_, this⟩
        have hnd := hp.support_nodup
        have hlen_a : (p.takeUntil a ha).support.length = ia + 1 := by
          have hpos : 0 < (p.takeUntil a ha).support.length := by simp
          have hget : p.support[(p.takeUntil a ha).support.length - 1]'(by
              have := hpre_a.length_le; omega) = a := by
            rw [← hpre_a.getElem (by omega), ← List.getLast_eq_getElem (Walk.support_ne_nil _),
              Walk.getLast_support]
          have := (List.Nodup.getElem_inj_iff hnd).mp (hget.trans hget_ia.symm)
          omega
        have hlen_b : (p.takeUntil b hb).support.length = ib + 1 := by
          have hpos : 0 < (p.takeUntil b hb).support.length := by simp
          have hget : p.support[(p.takeUntil b hb).support.length - 1]'(by
              have := hpre_b.length_le; omega) = b := by
            rw [← hpre_b.getElem (by omega), ← List.getLast_eq_getElem (Walk.support_ne_nil _),
              Walk.getLast_support]
          have := (List.Nodup.getElem_inj_iff hnd).mp (hget.trans hget_ib.symm)
          omega
        obtain ⟨ja, hja, hja_eq⟩ := List.getElem_of_mem ha_t
        obtain ⟨jb, hjb, hjb_eq⟩ := List.getElem_of_mem hb_t
        have h1 := (List.Nodup.getElem_inj_iff hnd).mp
          ((hpre_b.getElem hja).symm.trans (hja_eq.trans hget_ia.symm))
        have h2 := (List.Nodup.getElem_inj_iff hnd).mp
          ((hpre_a.getElem hjb).symm.trans (hjb_eq.trans hget_ib.symm))
        have hiab : ia = ib := by omega
        have heq_ab : p.support[ia]'hia = p.support[ib]'hib := by congr 1
        exact hab.ne (hget_ia.symm.trans (heq_ab.trans hget_ib))
      refine ⟨((p.dropUntil b hb).takeUntil a had).reverse,
        ((hp.dropUntil hb).takeUntil had).reverse, fun e he ↦ ?_⟩
      rw [Walk.edges_reverse, List.mem_reverse] at he
      exact Walk.edges_dropUntil_subset_edges _ hb (Walk.edges_takeUntil_subset_edges _ had he)
  obtain ⟨q, hq_path, hq_sub⟩ := hwalk
  let ewalk : T.tree.Walk a b := Walk.cons hab Walk.nil
  have hewalk_path : ewalk.IsPath := by
    rw [Walk.isPath_def]; simp [ewalk, hab.ne]
  have hq_eq : q = ewalk := (T.isTree.existsUnique_path a b).unique hq_path hewalk_path
  exact hq_sub s(a, b) (by rw [hq_eq]; simp [ewalk])

/-- The `≤ 2` endpoint vertices of the intersection `C₁ ∩ C₂` along `C₁` (empty if disjoint). -/
noncomputable def interEndpoints (C₁ C₂ : List V) : Finset V := by
  classical
  let idxs := (Finset.range C₁.length).filter fun i ↦ ∃ hi : i < C₁.length, C₁[i]'hi ∈ C₂
  exact if h : idxs.Nonempty then
    let i₁ := idxs.min' h
    let i₂ := idxs.max' h
    have hi₁ : i₁ < C₁.length :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem idxs h)).1
    have hi₂ : i₂ < C₁.length :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem idxs h)).1
    {C₁[i₁]'hi₁, C₁[i₂]'hi₂}
  else
    ∅

lemma card_interEndpoints_le_two (C₁ C₂ : List V) : (interEndpoints C₁ C₂).card ≤ 2 := by
  classical
  unfold interEndpoints
  dsimp only
  split_ifs
  · exact Finset.card_le_two
  · simp

/-- **Shared degree-2 cycle edges**: if `C₁` and `C₂` are two fundamental cycles of `T` and
`v = C₁[k]` is strictly interior to `C₁` (`0 < k`, `k + 1 < C₁.length`) and `v ∈ C₂` with
`v ∉ interEndpoints C₁ C₂`, then `w = C₁[k - 1]` and `y = C₁[k + 1]` are distinct `Tri.M`-neighbors
of `v` whose edges `s(v, w)` and `s(v, y)` lie in BOTH `cycleEdgeSet C₁` and `cycleEdgeSet C₂`! -/
lemma shared_cycle_edges_of_not_interEndpoints
    {u₁ v₁ u₂ v₂ : V} (huv₁ : Tri.M.Adj u₁ v₁) (hnT₁ : ¬ T.tree.Adj u₁ v₁)
    (huv₂ : Tri.M.Adj u₂ v₂) (hnT₂ : ¬ T.tree.Adj u₂ v₂)
    {k : ℕ} (hk0 : 0 < k) (hk1 : k + 1 < (fundamentalCycle Tri T huv₁ hnT₁).length)
    (hmem2 : (fundamentalCycle Tri T huv₁ hnT₁)[k]'(by omega) ∈ fundamentalCycle Tri T huv₂ hnT₂)
    (hnot_ep : (fundamentalCycle Tri T huv₁ hnT₁)[k]'(by omega) ∉
      interEndpoints (fundamentalCycle Tri T huv₁ hnT₁) (fundamentalCycle Tri T huv₂ hnT₂)) :
    let C₁ := fundamentalCycle Tri T huv₁ hnT₁
    let C₂ := fundamentalCycle Tri T huv₂ hnT₂
    let v := C₁[k]'(by dsimp [C₁]; omega)
    let w := C₁[k - 1]'(by dsimp [C₁]; omega)
    let y := C₁[k + 1]'hk1
    Tri.M.Adj v w ∧ Tri.M.Adj v y ∧ w ≠ y ∧
    s(v, w) ∈ cycleEdgeSet C₁ ∧ s(v, y) ∈ cycleEdgeSet C₁ ∧
    s(v, w) ∈ cycleEdgeSet C₂ ∧ s(v, y) ∈ cycleEdgeSet C₂ := by
  classical
  set C₁ := fundamentalCycle Tri T huv₁ hnT₁
  set C₂ := fundamentalCycle Tri T huv₂ hnT₂
  have hC1_eq : C₁ = (treePath T u₁ v₁).1.support := fundamentalCycle_eq Tri T huv₁ hnT₁
  have hC2_eq : C₂ = (treePath T u₂ v₂).1.support := fundamentalCycle_eq Tri T huv₂ hnT₂
  have hSC₁ := fundamentalCycle_isSimpleCycle Tri T huv₁ hnT₁
  let idxs := (Finset.range C₁.length).filter fun i ↦ ∃ hi : i < C₁.length, C₁[i]'hi ∈ C₂
  have hk_in : k ∈ idxs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hmem2⟩
  have hne : idxs.Nonempty := ⟨k, hk_in⟩
  have hmin_spec := Finset.mem_filter.mp (Finset.min'_mem idxs hne)
  have hmax_spec := Finset.mem_filter.mp (Finset.max'_mem idxs hne)
  have hmin_le : idxs.min' hne ≤ k := Finset.min'_le idxs k hk_in
  have hmax_ge : k ≤ idxs.max' hne := Finset.le_max' idxs k hk_in
  have hmin_lt : idxs.min' hne < k := by
    by_contra hge
    have heq : idxs.min' hne = k := by omega
    apply hnot_ep
    unfold interEndpoints
    dsimp only
    split_ifs with hne'
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      left; congr 1; exact heq.symm
    · exact (hne' hne).elim
  have hk_lt_max : k < idxs.max' hne := by
    by_contra hge
    have heq : idxs.max' hne = k := by omega
    apply hnot_ep
    unfold interEndpoints
    dsimp only
    split_ifs with hne'
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      right; congr 1; exact heq.symm
    · exact (hne' hne).elim
  have hw_C2 : C₁[k - 1]'(by omega) ∈ C₂ := by
    have h1 := hmin_spec.2.1; have h2 := hmax_spec.2.1
    have h3 := hmin_spec.2.2; have h4 := hmax_spec.2.2
    simp only [hC1_eq, hC2_eq] at h1 h2 h3 h4 ⊢
    exact treePath_inter_contiguous (treePath T u₁ v₁).1 (treePath T u₁ v₁).2
      (treePath T u₂ v₂).1 (treePath T u₂ v₂).2 h1 h2 (by omega) (by omega) h3 h4
  have hy_C2 : C₁[k + 1]'hk1 ∈ C₂ := by
    have h1 := hmin_spec.2.1; have h2 := hmax_spec.2.1
    have h3 := hmin_spec.2.2; have h4 := hmax_spec.2.2
    simp only [hC1_eq, hC2_eq] at h1 h2 h3 h4 ⊢
    exact treePath_inter_contiguous (treePath T u₁ v₁).1 (treePath T u₁ v₁).2
      (treePath T u₂ v₂).1 (treePath T u₂ v₂).2 h1 h2 (by omega) (by omega) h3 h4
  have hT_vw : T.tree.Adj (C₁[k]'(by omega)) (C₁[k - 1]'(by omega)) := by
    have hch := List.isChain_iff_getElem.mp (treePath T u₁ v₁).1.isChain_adj_support (k - 1)
      (by rw [← hC1_eq]; omega)
    have hsub : k - 1 + 1 = k := by omega
    have hch' : T.tree.Adj (C₁[k - 1]'(by omega)) (C₁[k]'(by omega)) := by
      simpa only [hC1_eq, hsub] using hch
    exact hch'.symm
  have hT_vy : T.tree.Adj (C₁[k]'(by omega)) (C₁[k + 1]'hk1) := by
    simpa only [hC1_eq] using
      List.isChain_iff_getElem.mp (treePath T u₁ v₁).1.isChain_adj_support k
        (by rw [← hC1_eq]; exact hk1)
  have hle : T.tree ≤ Tri.M := tree_le_triangulation Tri T
  have hne_wy : C₁[k - 1]'(by omega) ≠ C₁[k + 1]'hk1 := fun heq ↦ by
    have := (List.Nodup.getElem_inj_iff hSC₁.1).mp heq; omega
  have hvw_C1 : s(C₁[k]'(by omega), C₁[k - 1]'(by omega)) ∈ cycleEdgeSet C₁ := by
    refine ⟨k - 1, by omega, ?_⟩
    have hmod : (k - 1 + 1) % C₁.length = k := by
      rw [Nat.sub_add_cancel hk0, Nat.mod_eq_of_lt (by omega)]
    rw [Sym2.eq_swap]; congr 1; simp [hmod]
  have hvy_C1 : s(C₁[k]'(by omega), C₁[k + 1]'hk1) ∈ cycleEdgeSet C₁ := by
    refine ⟨k, by omega, ?_⟩
    have hmod : (k + 1) % C₁.length = k + 1 := Nat.mod_eq_of_lt hk1
    simp [hmod]
  have hvw_C2 : s(C₁[k]'(by omega), C₁[k - 1]'(by omega)) ∈ cycleEdgeSet C₂ := by
    rw [cycleEdgeSet_fundamentalCycle]
    exact Set.mem_insert_of_mem _ (mem_edges_treePath_of_adj (treePath T u₂ v₂).1
      (treePath T u₂ v₂).2 (hC2_eq ▸ hmem2) (hC2_eq ▸ hw_C2) hT_vw)
  have hvy_C2 : s(C₁[k]'(by omega), C₁[k + 1]'hk1) ∈ cycleEdgeSet C₂ := by
    rw [cycleEdgeSet_fundamentalCycle]
    exact Set.mem_insert_of_mem _ (mem_edges_treePath_of_adj (treePath T u₂ v₂).1
      (treePath T u₂ v₂).2 (hC2_eq ▸ hmem2) (hC2_eq ▸ hy_C2) hT_vy)
  exact ⟨hle hT_vw, hle hT_vy, hne_wy, hvw_C1, hvy_C1, hvw_C2, hvy_C2⟩

/-- Apices of a piece `p`: boundary vertices of `p` belonging to BOTH children of `p`
(`∅` at leaves). -/
noncomputable def DecompTree.apices (DT : DecompTree Tri T Finset.univ) (p : PieceId) :
    Finset V := by
  classical
  exact if DT.isLeaf p then ∅
    else DT.bdry p ∩ DT.pieceVerts (p ++ [true]) ∩ DT.pieceVerts (p ++ [false])

lemma DecompTree.mem_apices_iff (DT : DecompTree Tri T Finset.univ) {p : PieceId} {v : V} :
    v ∈ DT.apices p ↔
      DT.isLeaf p = false ∧ v ∈ DT.bdry p ∧
        v ∈ DT.pieceVerts (p ++ [true]) ∧ v ∈ DT.pieceVerts (p ++ [false]) := by
  classical
  unfold DecompTree.apices
  cases h : DT.isLeaf p <;> simp [Finset.mem_inter]

lemma DecompTree.apices_subset_bdry (DT : DecompTree Tri T Finset.univ) (p : PieceId) :
    DT.apices p ⊆ DT.bdry p := by
  classical
  unfold DecompTree.apices
  split_ifs
  · exact Finset.empty_subset _
  · exact Finset.inter_subset_left.trans Finset.inter_subset_left

/-- **Apex count bound**: every piece `p ∈ DT.allPieces` has at most `2 * DT.depth + 2` apices! -/
theorem DecompTree.card_apices_le [Finite V] (DT : DecompTree Tri T Finset.univ)
    {p : PieceId} (hp : p ∈ DT.allPieces) :
    (DT.apices p).card ≤ 2 * DT.depth + 2 := by
  classical
  by_cases hleaf : DT.isLeaf p = true
  · simp [DecompTree.apices, hleaf]
  · have hnl : DT.isLeaf p = false := Bool.eq_false_iff.mpr hleaf
    obtain ⟨Cp, hCp⟩ := Option.isSome_iff_exists.mp ((DT.nodeCycle_isSome_iff hp).mpr hnl)
    obtain ⟨up, vp, huvp, hnTp, rfl, hSCp, _, hLp, hRp, _, _⟩ := DT.nodeCycle_spec hCp
    set Cp := fundamentalCycle Tri T huvp hnTp
    have hCp_eq : Cp = (treePath T up vp).1.support := fundamentalCycle_eq Tri T huvp hnTp
    -- Bound set: `{up, vp}` plus `interEndpoints Cp Ca` for all strict ancestors `a` of `p`
    let B : Finset V := {up, vp} ∪ (strictAncestors p).toFinset.biUnion fun a ↦
      match DT.nodeCycle a with
      | none => ∅
      | some Ca => interEndpoints Cp Ca
    have hsub : DT.apices p ⊆ B := by
      intro x hx
      obtain ⟨_, hx_bdry, hx_L, hx_R⟩ := DT.mem_apices_iff.mp hx
      obtain ⟨_, a, ha, Ca, hCa, hx_Ca⟩ := DT.mem_bdry_iff.mp hx_bdry
      obtain ⟨ua, va, huva, hnTa, rfl, hSCa, _, _, _, _, _⟩ := DT.nodeCycle_spec hCa
      rw [DT.mem_pieceVerts_iff] at hx_L hx_R
      obtain ⟨f₁, hf1_L, hxf1⟩ := hx_L
      obtain ⟨f₂, hf2_R, hxf2⟩ := hx_R
      have hx_Cp : x ∈ Cp :=
        vertex_mem_cycle_of_both_sides Tri hSCp ((hLp f₁).mp hf1_L).2 ((hRp f₂).mp hf2_R).2
          hxf1 hxf2
      obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hx_Cp
      by_cases hk0 : k = 0
      · subst hk0
        have : x = up := by
          rw [← hxk]
          have hhd := Walk.head_support (treePath T up vp).1
          rw [List.head_eq_getElem_zero] at hhd
          simpa only [hCp_eq] using hhd
        exact Finset.mem_union_left _ (by simp [this])
      · by_cases hk1 : k + 1 = Cp.length
        · have : x = vp := by
            rw [← hxk]
            have hgl := Walk.getLast_support (treePath T up vp).1
            rw [List.getLast_eq_getElem (Walk.support_ne_nil _)] at hgl
            have hidx : (treePath T up vp).1.support.length - 1 = k := by
              rw [← hCp_eq]; omega
            simpa only [hCp_eq, hidx] using hgl
          exact Finset.mem_union_left _ (by simp [this])
        · by_cases hep : x ∈ interEndpoints Cp (fundamentalCycle Tri T huva hnTa)
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨a, List.mem_toFinset.mpr ha, by simp [hCa, hep]⟩)
          · -- Contradiction via `two_sector_same_side_at_shared_degree_two`!
            exfalso
            have hk1' : k + 1 < (fundamentalCycle Tri T huvp hnTp).length := by
              change k + 1 < Cp.length; omega
            obtain ⟨hxw, hxy, hwy, hxw_p, hxy_p, hxw_a, hxy_a⟩ :=
              shared_cycle_edges_of_not_interEndpoints huvp hnTp huva hnTa
                (by omega) hk1' (hxk.symm ▸ hx_Ca) (hxk.symm ▸ hep)
            change Tri.M.Adj (Cp[k]'(by omega)) _ at hxw
            change Tri.M.Adj (Cp[k]'(by omega)) _ at hxy
            change s(Cp[k]'(by omega), _) ∈ cycleEdgeSet Cp at hxw_p hxy_p
            change s(Cp[k]'(by omega), _) ∈ cycleEdgeSet _ at hxw_a hxy_a
            rw [hxk] at hxw hxy hxw_p hxy_p hxw_a hxy_a
            set y := Cp[k + 1]'(by omega)
            obtain ⟨f_L, f_R, hfLR, hiff⟩ := Tri.edge_incident_two_faces hxy
            have hfL_on : Tri.edgeOnFace f_L x y := (hiff f_L).mpr (Or.inl rfl)
            have hfR_on : Tri.edgeOnFace f_R x y := (hiff f_R).mpr (Or.inr rfl)
            -- `f₁` and `f₂` lie on the SAME side of `C_a` (both belong to `pieceFaces p`)!
            have hf1_p : f₁ ∈ DT.pieceFaces p := (hLp f₁).mp hf1_L |>.1
            have hf2_p : f₂ ∈ DT.pieceFaces p := (hRp f₂).mp hf2_R |>.1
            have hsame_a : f₁ ∈ facesIn Tri (fundamentalCycle Tri T huva hnTa) ↔
                f₂ ∈ facesIn Tri (fundamentalCycle Tri T huva hnTa) := by
              obtain ⟨ha_pre, ha_ne⟩ := mem_strictAncestors_iff.mp ha
              have ha_lt : a.length < p.length := by
                have := ha_pre.length_le
                exact lt_of_le_of_ne this fun heq ↦ ha_ne (List.IsPrefix.eq_of_length ha_pre heq)
              have htake : p.take a.length = a := by
                obtain ⟨t, rfl⟩ := ha_pre; exact List.take_left
              obtain ⟨C1, hC1, hs1⟩ :=
                (DT.mem_pieceFaces_iff_ancestors hp f₁).mp hf1_p a.length ha_lt
              obtain ⟨C2, hC2, hs2⟩ :=
                (DT.mem_pieceFaces_iff_ancestors hp f₂).mp hf2_p a.length ha_lt
              rw [htake, hCa] at hC1 hC2
              have h1 := Option.some.inj hC1; have h2 := Option.some.inj hC2
              subst h1; subst h2
              cases hb : p[a.length]'ha_lt
              · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
                exact iff_of_false
                  ((not_mem_facesIn_iff_mem_facesOut Tri hSCa f₁).mpr hs1)
                  ((not_mem_facesIn_iff_mem_facesOut Tri hSCa f₂).mpr hs2)
              · simp only [hb, ↓reduceIte] at hs1 hs2
                exact iff_of_true hs1 hs2
            have hopp_a := edge_opposite_sides_of_mem_cycleEdgeSet Tri hSCa hxy hxy_a hfLR
              hfL_on hfR_on
            have hLR_diff_a : ¬ (f_L ∈ facesIn Tri (fundamentalCycle Tri T huva hnTa) ↔
                f_R ∈ facesIn Tri (fundamentalCycle Tri T huva hnTa)) := by
              rcases hopp_a with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · intro hiff'
                exact (not_mem_facesIn_iff_mem_facesOut Tri hSCa f_R).mpr h2 (hiff'.mp h1)
              · intro hiff'
                exact (not_mem_facesIn_iff_mem_facesOut Tri hSCa f_L).mpr h1 (hiff'.mpr h2)
            have h1_sec := two_sector_same_side_at_shared_degree_two Tri hxw hxy hwy hfLR
              hfL_on hfR_on hxf1
            have h2_sec := two_sector_same_side_at_shared_degree_two Tri hxw hxy hwy hfLR
              hfL_on hfR_on hxf2
            have h12_same_p : f₁ ∈ facesIn Tri Cp ↔ f₂ ∈ facesIn Tri Cp := by
              rcases h1_sec with h1L | h1R <;> rcases h2_sec with h2L | h2R
              · exact (h1L Cp hSCp hxw_p hxy_p).trans (h2L Cp hSCp hxw_p hxy_p).symm
              · exact (hLR_diff_a ((h1L _ hSCa hxw_a hxy_a).symm.trans
                  (hsame_a.trans (h2R _ hSCa hxw_a hxy_a)))).elim
              · exact (hLR_diff_a ((h2L _ hSCa hxw_a hxy_a).symm.trans
                  (hsame_a.symm.trans (h1R _ hSCa hxw_a hxy_a)))).elim
              · exact (h1R Cp hSCp hxw_p hxy_p).trans (h2R Cp hSCp hxw_p hxy_p).symm
            exact Set.disjoint_left.mp (disjoint_facesIn_facesOut Tri Cp)
              (h12_same_p.mp ((hLp f₁).mp hf1_L).2) ((hRp f₂).mp hf2_R).2
    have hB_card : B.card ≤ 2 * DT.depth + 2 := by
      have h1 : ({up, vp} : Finset V).card ≤ 2 := Finset.card_le_two
      have h2 : ((strictAncestors p).toFinset.biUnion fun a ↦
          match DT.nodeCycle a with | none => ∅ | some Ca => interEndpoints Cp Ca).card ≤
          2 * DT.depth := by
        calc _ ≤ ∑ a ∈ (strictAncestors p).toFinset,
              (match DT.nodeCycle a with
                | none => (∅ : Finset V)
                | some Ca => interEndpoints Cp Ca).card := Finset.card_biUnion_le
          _ ≤ ∑ _a ∈ (strictAncestors p).toFinset, 2 := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              cases DT.nodeCycle a <;> simp [card_interEndpoints_le_two]
          _ = (strictAncestors p).toFinset.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (strictAncestors p).length * 2 := Nat.mul_le_mul_right 2 (List.toFinset_card_le _)
          _ = p.length * 2 := by rw [length_strictAncestors]
          _ ≤ DT.depth * 2 := Nat.mul_le_mul_right 2 (DT.length_le_depth hp)
          _ = 2 * DT.depth := Nat.mul_comm _ _
      calc B.card ≤ ({up, vp} : Finset V).card + _ := Finset.card_union_le _ _
        _ ≤ 2 + 2 * DT.depth := Nat.add_le_add h1 h2
        _ = 2 * DT.depth + 2 := Nat.add_comm _ _
    exact le_trans (Finset.card_le_card hsub) hB_card

end SharedCycleEdgesAndApices

section BdrySubPaths

variable {V : Type*} {G : Digraph V}
variable {Tri : PlanarTriangulation G.toSimpleGraphInclusive} {T : DipathSpanningTree G}

/-- A single boundary subpath entry in `∂p`: a nonempty forward `DirectedPath G` that is a
contiguous subpath of `(DT.sepPaths ancPiece)[sepIdx].path` starting at index `offset`, completely
contained in `DT.bdry p`. -/
structure BdrySubPathEntry (Tri : PlanarTriangulation G.toSimpleGraphInclusive)
    (T : DipathSpanningTree G) [Finite V] (DT : DecompTree Tri T Finset.univ) (p : PieceId) where
  /-- Strict ancestor piece whose separator path contains this boundary subpath. -/
  ancPiece : PieceId
  ancMem : ancPiece ∈ strictAncestors p
  /-- Index of the separator path inside `DT.sepPaths ancPiece`. -/
  sepIdx : ℕ
  sepIdxLt : sepIdx < (DT.sepPaths ancPiece).length
  /-- Starting index of this subpath along `(DT.sepPaths ancPiece)[sepIdx].path`. -/
  offset : ℕ
  /-- The contiguous forward directed subpath lying in `DT.bdry p`. -/
  path : DirectedPath G
  nonempty : 0 < path.verts.length
  sub_sep : offset + path.verts.length ≤ ((DT.sepPaths ancPiece)[sepIdx]'sepIdxLt).path.verts.length
  get_eq : ∀ i, ∀ hi : i < path.verts.length,
    ((DT.sepPaths ancPiece)[sepIdx]'sepIdxLt).path.verts[offset + i]'(by
      have := sub_sep; omega) = path.verts[i]'hi
  subset_bdry : ∀ v ∈ path.verts, v ∈ DT.bdry p

/-- **Boundary subpath partition (`O(log³ n)` paths)**: for every piece `p ∈ DT.allPieces`,
`DT.bdry p` partitions into at most `DT.depth * (6 * (DT.depth + 1)) * (4 * DT.depth + 5)`
nonempty pairwise-disjoint forward `DirectedPath G`s, each a contiguous subpath of a unique
ancestor separator path in `DT.sepPaths a` (`a ∈ strictAncestors p`). -/
theorem DecompTree.exists_bdrySubPaths [Finite V] (DT : DecompTree Tri T Finset.univ)
    {p : PieceId} (hp : p ∈ DT.allPieces) :
    ∃ L : List (BdrySubPathEntry Tri T DT p),
      L.length ≤ DT.depth * (6 * (DT.depth + 1)) * (4 * DT.depth + 5) ∧
      (∀ v, v ∈ DT.bdry p ↔ ∃ e ∈ L, v ∈ e.path.verts) ∧
      (∀ i j, ∀ hi : i < L.length, ∀ hj : j < L.length, i ≠ j →
        ∀ v, v ∈ (L[i]'hi).path.verts → v ∉ (L[j]'hj).path.verts) := by
  classical
  -- For each strict ancestor `a ∈ strictAncestors p` and each `sepIdx < (DT.sepPaths a).length`,
  -- decompose `V(P) ∩ DT.pieceVerts p` into `≤ 4 * DT.depth + 5` contiguous subpaths!
  have hper_sep : ∀ (a : PieceId) (ha : a ∈ strictAncestors p)
      (sepIdx : ℕ) (hsep : sepIdx < (DT.sepPaths a).length),
      ∃ Lsp : List (BdrySubPathEntry Tri T DT p),
        Lsp.length ≤ 4 * DT.depth + 5 ∧
        (∀ v, v ∈ ((DT.sepPaths a)[sepIdx]'hsep).path.verts ∧ v ∈ DT.pieceVerts p ↔
          ∃ e ∈ Lsp, v ∈ e.path.verts) ∧
        (∀ e ∈ Lsp, ∀ v ∈ e.path.verts, v ∈ ((DT.sepPaths a)[sepIdx]'hsep).path.verts) ∧
        (∀ i j, ∀ hi : i < Lsp.length, ∀ hj : j < Lsp.length, i ≠ j →
          ∀ v, v ∈ (Lsp[i]'hi).path.verts → v ∉ (Lsp[j]'hj).path.verts) := by
    intro a ha sepIdx hsep
    obtain ⟨ha_pre, ha_ne⟩ := mem_strictAncestors_iff.mp ha
    have ha_all : a ∈ DT.allPieces := DT.prefix_mem_allPieces ha_pre hp
    have hnl_a : DT.isLeaf a = false := by
      obtain ⟨b, hb⟩ := exists_child_prefix_of_strictPrefix ha_pre ha_ne
      exact DT.isLeaf_eq_false_of_child_mem (DT.prefix_mem_allPieces hb hp)
    obtain ⟨Ca, hCa⟩ := Option.isSome_iff_exists.mp ((DT.nodeCycle_isSome_iff ha_all).mpr hnl_a)
    obtain ⟨ua, va, huva, hnTa, rfl, hSCa, _, hLa, hRa, _, _⟩ := DT.nodeCycle_spec hCa
    set Ca := fundamentalCycle Tri T huva hnTa
    have hCa_eq : Ca = (treePath T ua va).1.support := fundamentalCycle_eq Tri T huva hnTa
    let entry := (DT.sepPaths a)[sepIdx]'hsep
    let P := entry.path
    obtain ⟨C', offC, hC'_or, hP_lt, hoffC_le, hP_getC⟩ := entry.embed_in_cycle Ca hCa
    -- Breakpoint set `BP`: `{ua, va}` plus `interEndpoints Ca Cb` for all `b ∈ strictAncestors p`
    let BP : Finset V := {ua, va} ∪ (strictAncestors p).toFinset.biUnion fun b ↦
      match DT.nodeCycle b with
      | none => ∅
      | some Cb => interEndpoints Ca Cb
    have hBP_card : BP.card ≤ 2 * DT.depth + 2 := by
      have h1 : ({ua, va} : Finset V).card ≤ 2 := Finset.card_le_two
      have h2 : ((strictAncestors p).toFinset.biUnion fun b ↦
          match DT.nodeCycle b with | none => ∅ | some Cb => interEndpoints Ca Cb).card ≤
          2 * DT.depth := by
        calc _ ≤ ∑ b ∈ (strictAncestors p).toFinset,
              (match DT.nodeCycle b with
                | none => (∅ : Finset V)
                | some Cb => interEndpoints Ca Cb).card := Finset.card_biUnion_le
          _ ≤ ∑ _b ∈ (strictAncestors p).toFinset, 2 := by
              refine Finset.sum_le_sum fun b _ ↦ ?_
              cases DT.nodeCycle b <;> simp [card_interEndpoints_le_two]
          _ = (strictAncestors p).toFinset.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (strictAncestors p).length * 2 := Nat.mul_le_mul_right 2 (List.toFinset_card_le _)
          _ = p.length * 2 := by rw [length_strictAncestors]
          _ ≤ DT.depth * 2 := Nat.mul_le_mul_right 2 (DT.length_le_depth hp)
          _ = 2 * DT.depth := Nat.mul_comm _ _
      calc BP.card ≤ ({ua, va} : Finset V).card + _ := Finset.card_union_le _ _
        _ ≤ 2 + 2 * DT.depth := Nat.add_le_add h1 h2
        _ = 2 * DT.depth + 2 := Nat.add_comm _ _
    -- Key uniformity lemma: for consecutive vertices `P[j], P[j+1]` BOTH outside `BP`,
    -- `P[j] ∈ DT.pieceVerts p ↔ P[j+1] ∈ DT.pieceVerts p`!
    have hadj_same_pieceVerts : ∀ j, ∀ hj : j + 1 < P.verts.length,
        P.verts[j]'(by omega) ∉ BP → P.verts[j + 1]'hj ∉ BP →
        (P.verts[j]'(by omega) ∈ DT.pieceVerts p ↔ P.verts[j + 1]'hj ∈ DT.pieceVerts p) := by
      -- Prove the 1-way implication for ANY index `k` strictly interior to `Ca` whose neighbor `y`
      -- is `Ca[k ± 1]` and `x = Ca[k] ∈ P.verts \ BP`: `x ∈ V(p) ⟹ y ∈ V(p)`!
      have hone_way : ∀ (x y : V) (kx : ℕ) (hkx0 : 0 < kx) (hkx1 : kx + 1 < Ca.length),
          Ca[kx]'(by omega) = x → (y = Ca[kx - 1]'(by omega) ∨ y = Ca[kx + 1]'hkx1) →
          x ∈ P.verts → x ∉ BP → x ∈ DT.pieceVerts p → y ∈ DT.pieceVerts p := by
        intro x y kx hkx0 hkx1 hxk hy_or hxP hx_notBP hx_Vp
        rw [DT.mem_pieceVerts_iff] at hx_Vp
        obtain ⟨f, hf_p, hxf⟩ := hx_Vp
        -- Two cycle neighbors `w_other, y` of `x` on `Ca`!
        let n1 := Ca[kx - 1]'(by omega)
        let n2 := Ca[kx + 1]'hkx1
        have hT1 : T.tree.Adj x n1 := by
          have hch := List.isChain_iff_getElem.mp (treePath T ua va).1.isChain_adj_support (kx - 1)
            (by rw [← hCa_eq]; omega)
          have hsub : kx - 1 + 1 = kx := by omega
          have hch' : T.tree.Adj n1 x := by
            simpa only [n1, ← hxk, hCa_eq, hsub] using hch
          exact hch'.symm
        have hT2 : T.tree.Adj x n2 := by
          simpa only [n2, ← hxk, hCa_eq] using
            List.isChain_iff_getElem.mp (treePath T ua va).1.isChain_adj_support kx
              (by rw [← hCa_eq]; exact hkx1)
        have hle : T.tree ≤ Tri.M := tree_le_triangulation Tri T
        have hne12 : n1 ≠ n2 := fun heq ↦ by
          have := (List.Nodup.getElem_inj_iff hSCa.1).mp heq; omega
        have hn1_Ca : s(x, n1) ∈ cycleEdgeSet Ca := by
          refine ⟨kx - 1, by omega, ?_⟩
          have hmod : (kx - 1 + 1) % Ca.length = kx := by
            rw [Nat.sub_add_cancel hkx0, Nat.mod_eq_of_lt (by omega)]
          rw [Sym2.eq_swap]; congr 1; simp [hmod, hxk]
        have hn2_Ca : s(x, n2) ∈ cycleEdgeSet Ca := by
          refine ⟨kx, by omega, ?_⟩
          have hmod : (kx + 1) % Ca.length = kx + 1 := Nat.mod_eq_of_lt hkx1
          simp [hmod, hxk, n2]
        -- Set `w` to the OTHER neighbor of `x` on `Ca` besides `y`
        let w : V := if y = n1 then n2 else n1
        have hw_cases : (y = n1 ∧ w = n2) ∨ (y = n2 ∧ w = n1) := by
          rcases hy_or with rfl | rfl
          · exact Or.inl ⟨rfl, by simp [w, n1]⟩
          · exact Or.inr ⟨rfl, by simp [w, n1, n2, hne12.symm]⟩
        have hxy : Tri.M.Adj x y := by
          rcases hw_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hle hT1
          · exact hle hT2
        have hxw : Tri.M.Adj x w := by
          rcases hw_cases with ⟨_, hw⟩ | ⟨_, hw⟩
          · rw [hw]; exact hle hT2
          · rw [hw]; exact hle hT1
        have hwy : w ≠ y := by
          rcases hw_cases with ⟨hy, hw⟩ | ⟨hy, hw⟩
          · rw [hy, hw]; exact hne12.symm
          · rw [hy, hw]; exact hne12
        have hxy_Ca : s(x, y) ∈ cycleEdgeSet Ca := by
          rcases hw_cases with ⟨hy, _⟩ | ⟨hy, _⟩
          · rw [hy]; exact hn1_Ca
          · rw [hy]; exact hn2_Ca
        have hxw_Ca : s(x, w) ∈ cycleEdgeSet Ca := by
          rcases hw_cases with ⟨_, hw⟩ | ⟨_, hw⟩
          · rw [hw]; exact hn2_Ca
          · rw [hw]; exact hn1_Ca
        obtain ⟨f_L, f_R, hfLR, hiff⟩ := Tri.edge_incident_two_faces hxy
        have hfL_on : Tri.edgeOnFace f_L x y := (hiff f_L).mpr (Or.inl rfl)
        have hfR_on : Tri.edgeOnFace f_R x y := (hiff f_R).mpr (Or.inr rfl)
        have hsec := two_sector_same_side_at_shared_degree_two Tri hxw hxy hwy hfLR
          hfL_on hfR_on hxf
        -- Pick the face `g ∈ {f_L, f_R}` that agrees with `f` across ALL shared cycles of `(x, w,
        -- y)`!
        have hex_g : ∃ g : Tri.Face, Tri.edgeOnFace g x y ∧
            ∀ C : List V, IsSimpleCycle Tri.M C →
              s(x, w) ∈ cycleEdgeSet C → s(x, y) ∈ cycleEdgeSet C →
              (f ∈ facesIn Tri C ↔ g ∈ facesIn Tri C) := by
          rcases hsec with hL | hR
          · exact ⟨f_L, hfL_on, hL⟩
          · exact ⟨f_R, hfR_on, hR⟩
        obtain ⟨g, hg_on, hg_agree⟩ := hex_g
        have ⟨hxg, hyg⟩ := mem_of_mem_cycleEdgeSet ((Tri.edgeOnFace_iff_mem_cycleEdgeSet).mp hg_on)
        -- Show `g ∈ DT.pieceFaces p` by checking EVERY strict ancestor `b = p.take m` (`m <
        -- p.length`)!
        have hg_p : g ∈ DT.pieceFaces p := by
          rw [DT.mem_pieceFaces_iff_ancestors hp] at hf_p ⊢
          intro m hm
          obtain ⟨Cb, hCb, hside_f⟩ := hf_p m hm
          refine ⟨Cb, hCb, ?_⟩
          set b := p.take m
          have hb_anc : b ∈ strictAncestors p := mem_strictAncestors_iff.mpr
            ⟨List.take_prefix m p, fun heq ↦ by
              have := congrArg List.length heq
              rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hm)] at this; omega⟩
          obtain ⟨ub, vb, huvb, hnTb, rfl, hSCb, _, _, _, _, _⟩ := DT.nodeCycle_spec hCb
          have hsame_b : f ∈ facesIn Tri (fundamentalCycle Tri T huvb hnTb) ↔
              g ∈ facesIn Tri (fundamentalCycle Tri T huvb hnTb) := by
            by_cases hx_Cb : x ∈ fundamentalCycle Tri T huvb hnTb
            · -- `x ∈ Cb` AND `x ∉ BP`: so `x ∉ interEndpoints Ca Cb`!
              have hnot_ep : x ∉ interEndpoints Ca (fundamentalCycle Tri T huvb hnTb) := fun hep ↦
                hx_notBP (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                  ⟨b, List.mem_toFinset.mpr hb_anc, by simp [hCb, hep]⟩))
              obtain ⟨_, _, _, _, _, h1b, h2b⟩ :=
                shared_cycle_edges_of_not_interEndpoints huva hnTa huvb hnTb hkx0 hkx1
                  (hxk.symm ▸ hx_Cb) (hxk.symm ▸ hnot_ep)
              change s(Ca[kx]'(by omega), n1) ∈ _ at h1b
              change s(Ca[kx]'(by omega), n2) ∈ _ at h2b
              rw [hxk] at h1b h2b
              have hxw_Cb : s(x, w) ∈ cycleEdgeSet (fundamentalCycle Tri T huvb hnTb) := by
                rcases hw_cases with ⟨_, hw⟩ | ⟨_, hw⟩
                · rw [hw]; exact h2b
                · rw [hw]; exact h1b
              have hxy_Cb : s(x, y) ∈ cycleEdgeSet (fundamentalCycle Tri T huvb hnTb) := by
                rcases hw_cases with ⟨hy, _⟩ | ⟨hy, _⟩
                · rw [hy]; exact h1b
                · rw [hy]; exact h2b
              exact hg_agree _ hSCb hxw_Cb hxy_Cb
            · -- `x ∉ Cb`: `f` and `g` BOTH contain `x`, so they lie on the same side of `Cb`!
              constructor
              · intro hf_in
                rcases mem_facesIn_or_facesOut Tri hSCb g with hg_in | hg_out
                · exact hg_in
                · exact (hx_Cb (vertex_mem_cycle_of_both_sides Tri hSCb hf_in hg_out hxf hxg)).elim
              · intro hg_in
                rcases mem_facesIn_or_facesOut Tri hSCb f with hf_in | hf_out
                · exact hf_in
                · exact (hx_Cb (vertex_mem_cycle_of_both_sides Tri hSCb hg_in hf_out hxg hxf)).elim
          cases hpm : p[m]'hm
          · simp only [hpm, Bool.false_eq_true, ↓reduceIte] at hside_f ⊢
            exact (not_mem_facesIn_iff_mem_facesOut Tri hSCb g).mp fun hg_in ↦
              (not_mem_facesIn_iff_mem_facesOut Tri hSCb f).mpr hside_f (hsame_b.mpr hg_in)
          · simp only [hpm, ↓reduceIte] at hside_f ⊢
            exact hsame_b.mp hside_f
        exact DT.mem_pieceVerts_iff.mpr ⟨g, hg_p, hyg⟩
      -- Apply `hone_way` in both directions along `C'` (`Ca` or `Ca.reverse`)!
      intro j hj hj_nbp hj1_nbp
      have hne_end : ∀ z ∈ Ca, z ∉ BP → ∀ k, ∀ hk : k < Ca.length, Ca[k]'hk = z →
          0 < k ∧ k + 1 < Ca.length := by
        intro z _ hz_nbp k hk hkz
        refine ⟨?_, ?_⟩
        · by_contra h0; have hk0 : k = 0 := by omega
          apply hz_nbp; apply Finset.mem_union_left
          have : z = ua := by
            rw [← hkz]; subst hk0
            have hhd := Walk.head_support (treePath T ua va).1
            rw [List.head_eq_getElem_zero] at hhd
            simpa only [hCa_eq] using hhd
          simp [this]
        · by_contra hge; have : k + 1 = Ca.length := by omega
          apply hz_nbp; apply Finset.mem_union_left
          have : z = va := by
            rw [← hkz]
            have hgl := Walk.getLast_support (treePath T ua va).1
            rw [List.getLast_eq_getElem (Walk.support_ne_nil _)] at hgl
            have hidx : (treePath T ua va).1.support.length - 1 = k := by
              rw [← hCa_eq]; omega
            simpa only [hCa_eq, hidx] using hgl
          simp [this]
      have hP_entry_eq : P.verts.length = entry.path.verts.length := rfl
      rcases hC'_or with rfl | rfl
      · have h1 := hP_getC j (by omega) (by omega)
        have h2 := hP_getC (j + 1) (by omega) (by omega)
        have ⟨hk0, hk1⟩ := hne_end _ (h1 ▸ List.getElem_mem _) hj_nbp (offC + j) (by omega) h1
        have ⟨hk0', hk1'⟩ :=
          hne_end _ (h2 ▸ List.getElem_mem _) hj1_nbp (offC + (j + 1)) (by omega) h2
        constructor
        · intro hmem
          exact hone_way _ _ (offC + j) hk0 hk1 h1 (Or.inr (by simpa [Nat.add_assoc] using h2.symm))
            (List.getElem_mem _) hj_nbp hmem
        · intro hmem
          have hidx : offC + (j + 1) - 1 = offC + j := by omega
          exact hone_way _ _ (offC + (j + 1)) hk0' hk1' h2
            (Or.inl (by simpa [hidx] using h1.symm))
            (List.getElem_mem _) hj1_nbp hmem
      · simp only [List.length_reverse] at hoffC_le
        have h1 := hP_getC j (by omega) (by rw [List.length_reverse]; omega)
        have h2 := hP_getC (j + 1) (by omega) (by rw [List.length_reverse]; omega)
        rw [List.getElem_reverse] at h1 h2
        set k1 := Ca.length - 1 - (offC + j)
        set k2 := Ca.length - 1 - (offC + (j + 1))
        have ⟨hk0, hk1⟩ := hne_end _ (h1 ▸ List.getElem_mem _) hj_nbp k1 (by omega) h1
        have ⟨hk0', hk1'⟩ := hne_end _ (h2 ▸ List.getElem_mem _) hj1_nbp k2 (by omega) h2
        have hk2_eq : k2 = k1 - 1 := by omega
        have hk1_eq : k1 = k2 + 1 := by omega
        have h1' : P.verts[j]'(by omega) = Ca[k1]'(by omega) := h1.symm
        have h2' : P.verts[j + 1]'hj = Ca[k2]'(by omega) := h2.symm
        constructor
        · intro hmem
          exact hone_way _ _ k1 hk0 hk1 h1 (Or.inl (by simpa [hk2_eq] using h2'))
            (List.getElem_mem _) hj_nbp hmem
        · intro hmem
          exact hone_way _ _ k2 hk0' hk1' h2 (Or.inr (by simpa [hk1_eq] using h1'))
            (List.getElem_mem _) hj1_nbp hmem
    -- Now decompose `P.verts` into:
    -- (1) maximal contiguous runs of `notBP := fun w ↦ decide (w ∉ BP)` that meet `DT.pieceVerts p`
    -- (2) singleton paths `[P.verts[j]]` for indices `j` where `P.verts[j] ∈ BP ∩ DT.pieceVerts p`!
    let notBP : V → Bool := fun w ↦ decide (w ∉ BP)
    let allRuns := contiguousRuns notBP P.verts
    have ⟨hr1, hr2, hr3⟩ := contiguousRunsAux_spec notBP P.verts 0
    have hruns : allRuns = contiguousRunsAux notBP 0 P.verts := contiguousRuns_eq _ _
    rw [← hruns] at hr1 hr2 hr3
    -- Bound `allRuns.length ≤ 2 * DT.depth + 3`: each `v ∈ BP` occurs at ≤ 1 index of `P.verts`!
    have hallRuns_le : allRuns.length ≤ 2 * DT.depth + 3 := by
      let bpIdx : List (ℕ × ℕ) := (BP.toList.filterMap fun v ↦
        if h : ∃ j, ∃ hj : j < P.verts.length, P.verts[j]'hj = v then
          some (h.choose, h.choose)
        else none)
      have hbpIdx_len : bpIdx.length ≤ 2 * DT.depth + 2 := by
        calc bpIdx.length ≤ BP.toList.length := List.length_filterMap_le _ _
          _ = BP.card := Finset.length_toList BP
          _ ≤ 2 * DT.depth + 2 := hBP_card
      have hle := length_contiguousRuns_le_of_false_intervals notBP P.verts bpIdx
        (fun j hj hfalse ↦ by
          simp only [notBP, decide_eq_false_iff_not, not_not] at hfalse
          have hex : ∃ m, ∃ hm : m < P.verts.length, P.verts[m]'hm = P.verts[j]'hj := ⟨j, hj, rfl⟩
          have hchoose_eq : hex.choose = j :=
            (List.Nodup.getElem_inj_iff P.nodup).mp hex.choose_spec.2
          refine ⟨(j, j), ?_, le_rfl, le_rfl⟩
          exact List.mem_filterMap.mpr ⟨P.verts[j]'hj, Finset.mem_toList.mpr hfalse, by
            simp only [hex, ↓reduceDIte, hchoose_eq]⟩)
        (fun I hI j hj hI1 hI2 ↦ by
          obtain ⟨v, hv, hIv⟩ := List.mem_filterMap.mp hI
          split_ifs at hIv with hex
          have heq := Option.some.inj hIv
          subst heq
          have hj_eq : j = hex.choose := by omega
          have hv_eq : P.verts[j]'hj = v := by simpa [hj_eq] using hex.choose_spec.2
          simp only [notBP, decide_eq_false_iff_not, not_not, hv_eq]
          exact Finset.mem_toList.mp hv)
      change allRuns.length ≤ bpIdx.length + 1 at hle
      omega
    let goodRuns := allRuns.filter fun e ↦ decide (∃ w ∈ e.2, w ∈ DT.pieceVerts p)
    have hgood_le : goodRuns.length ≤ 2 * DT.depth + 3 :=
      le_trans (List.length_filter_le _ _) hallRuns_le
    -- Every vertex of every `e ∈ goodRuns` lies in `DT.pieceVerts p` (hence in `DT.bdry p`)!
    let hmkRun : ∀ e ∈ goodRuns, BdrySubPathEntry Tri T DT p := fun e he ↦
      have he_all : e ∈ allRuns := (List.mem_filter.mp he).1
      have he_meet : ∃ w ∈ e.2, w ∈ DT.pieceVerts p := of_decide_eq_true (List.mem_filter.mp he).2
      have hspec := hr1 e he_all
      have he_sub : ∀ i, ∀ hi : i < e.2.length, P.verts[e.1 + i]'(by omega) = e.2[i]'hi :=
        fun i hi ↦ by simpa [Nat.sub_zero] using hspec.2.2.2.1 i hi (by omega)
      have he_nd : e.2.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        have := (List.Nodup.getElem_inj_iff P.nodup).mp
          ((he_sub i hi).trans (heq.trans (he_sub j hj).symm))
        exact Fin.ext (by dsimp at *; omega)
      have he_ch : e.2.IsChain G.Adj := by
        rw [List.isChain_iff_getElem]
        intro i hi
        rw [← he_sub i (by omega), ← he_sub (i + 1) hi]
        simpa [Nat.add_assoc] using List.isChain_iff_getElem.mp P.chain (e.1 + i) (by omega)
      have he_notBP : ∀ i, ∀ hi : i < e.2.length, P.verts[e.1 + i]'(by omega) ∉ BP := fun i hi ↦ by
        rw [he_sub i hi]
        exact of_decide_eq_true (hspec.2.2.2.2 _ (List.getElem_mem hi))
      have hall_Vp : ∀ w ∈ e.2, w ∈ DT.pieceVerts p := by
        obtain ⟨w₀, hw₀_e, hw₀_p⟩ := he_meet
        obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem hw₀_e
        intro w hw
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        have hwalk : ∀ m n, ∀ hm : m < e.2.length, ∀ hn : n < e.2.length, m ≤ n →
            (e.2[m]'hm ∈ DT.pieceVerts p ↔ e.2[n]'hn ∈ DT.pieceVerts p) := by
          intro m n hm hn hmn
          induction n with
          | zero =>
            have : m = 0 := by omega
            subst this; rfl
          | succ n' ih =>
            by_cases hmn' : m ≤ n'
            · refine (ih (by omega) hmn').trans ?_
              rw [← he_sub n' (by omega), ← he_sub (n' + 1) hn]
              have hstep := hadj_same_pieceVerts (e.1 + n') (by omega)
                (he_notBP n' (by omega)) (by simpa [Nat.add_assoc] using he_notBP (n' + 1) hn)
              simpa [Nat.add_assoc] using hstep
            · have : m = n' + 1 := by omega
              subst this; rfl
        rcases le_total i₀ i with hle | hle
        · exact (hwalk i₀ i hi₀ hi hle).mp hw₀_p
        · exact (hwalk i i₀ hi hi₀ hle).mpr hw₀_p
      { ancPiece := a
        ancMem := ha
        sepIdx := sepIdx
        sepIdxLt := hsep
        offset := e.1
        path := ⟨e.2, he_nd, he_ch⟩
        nonempty := List.length_pos_of_ne_nil hspec.1
        sub_sep := by change e.1 + e.2.length ≤ P.verts.length; omega
        get_eq := fun i hi ↦ he_sub i hi
        subset_bdry := fun w hw ↦ by
          refine (DT.mem_bdry_iff_home_strictPrefix hp).mpr ⟨hall_Vp w hw, ?_⟩
          have hw_sep : w ∈ DT.sepVerts a := by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
            exact entry.subset_sepVerts _ (he_sub i hi ▸ List.getElem_mem _)
          rwa [← DT.eq_home_of_mem_sepVerts ha_all hw_sep] }
    have hmkRun_verts : ∀ e he, (hmkRun e he).path.verts = e.2 := fun _ _ ↦ rfl
    -- Singletons for `BP ∩ V(P) ∩ DT.pieceVerts p`
    let bpVerts : Finset V := BP.filter fun v ↦ v ∈ P.verts ∧ v ∈ DT.pieceVerts p
    let bpList := bpVerts.toList
    have hbpList_len : bpList.length ≤ 2 * DT.depth + 2 := by
      calc bpList.length = bpVerts.card := Finset.length_toList _
        _ ≤ BP.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ 2 * DT.depth + 2 := hBP_card
    let hmkSing : ∀ v ∈ bpList, BdrySubPathEntry Tri T DT p := fun v hv ↦
      have hv_spec := Finset.mem_filter.mp (Finset.mem_toList.mp hv)
      have hv_P : v ∈ P.verts := hv_spec.2.1
      have hv_Vp : v ∈ DT.pieceVerts p := hv_spec.2.2
      have hex : ∃ j, ∃ hj : j < P.verts.length, P.verts[j]'hj = v := by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv_P; exact ⟨j, hj, rfl⟩
      { ancPiece := a
        ancMem := ha
        sepIdx := sepIdx
        sepIdxLt := hsep
        offset := hex.choose
        path := ⟨[v], by simp, by simp⟩
        nonempty := by simp
        sub_sep := by
          have := hex.choose_spec.1
          change hex.choose + 1 ≤ P.verts.length
          omega
        get_eq := fun i hi ↦ by
          simp only [List.length_singleton] at hi
          have hi0 : i = 0 := by omega
          subst hi0; simpa using hex.choose_spec.2
        subset_bdry := fun w hw ↦ by
          simp only [List.mem_singleton] at hw; subst hw
          refine (DT.mem_bdry_iff_home_strictPrefix hp).mpr ⟨hv_Vp, ?_⟩
          rwa [← DT.eq_home_of_mem_sepVerts ha_all (entry.subset_sepVerts _ hv_P)] }
    have hmkSing_verts : ∀ v hv, (hmkSing v hv).path.verts = [v] := fun _ _ ↦ rfl
    let Lruns := goodRuns.attach.map fun ⟨e, he⟩ ↦ hmkRun e he
    let Lsings := bpList.attach.map fun ⟨v, hv⟩ ↦ hmkSing v hv
    let Lsp := Lruns ++ Lsings
    refine ⟨Lsp, ?_, ?_, ?_, ?_⟩
    · simp only [Lsp, Lruns, Lsings, List.length_append, List.length_map, List.length_attach]
      omega
    · intro w
      constructor
      · rintro ⟨hwP, hwVp⟩
        by_cases hwBP : w ∈ BP
        · have hw_bp : w ∈ bpList :=
            Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hwBP, hwP, hwVp⟩)
          exact ⟨hmkSing w hw_bp, List.mem_append_right _
            (List.mem_map.mpr ⟨⟨w, hw_bp⟩, List.mem_attach _ _, rfl⟩),
            by rw [hmkSing_verts w hw_bp]; simp⟩
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwP
          have hkeep : notBP (P.verts[j]'hj) = true := decide_eq_true hwBP
          obtain ⟨e, he_all, hle, hlt⟩ := hr2 j hj hkeep
          have hspec := hr1 e he_all
          have hw_e : P.verts[j]'hj ∈ e.2 := by
            have hget := hspec.2.2.2.1 (j - e.1) (by omega) (by omega)
            have hidx : e.1 - 0 + (j - e.1) = j := by omega
            simp only [hidx] at hget
            exact hget ▸ List.getElem_mem (by omega)
          have he_good : e ∈ goodRuns :=
            List.mem_filter.mpr ⟨he_all, decide_eq_true ⟨_, hw_e, hwVp⟩⟩
          exact ⟨hmkRun e he_good, List.mem_append_left _
            (List.mem_map.mpr ⟨⟨e, he_good⟩, List.mem_attach _ _, rfl⟩), hw_e⟩
      · rintro ⟨e, he, hwe⟩
        have hVp : w ∈ DT.pieceVerts p := (DT.mem_bdry_iff.mp (e.subset_bdry w hwe)).1
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwe
        rcases List.mem_append.mp he with h1 | h2
        · obtain ⟨⟨r, hr⟩, _, rfl⟩ := List.mem_map.mp h1
          exact ⟨(hmkRun r hr).get_eq i hi ▸ List.getElem_mem _, hVp⟩
        · obtain ⟨⟨v, hv⟩, _, rfl⟩ := List.mem_map.mp h2
          exact ⟨(hmkSing v hv).get_eq i hi ▸ List.getElem_mem _, hVp⟩
    · intro e he w hwe
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwe
      rcases List.mem_append.mp he with h1 | h2
      · obtain ⟨⟨r, hr⟩, _, rfl⟩ := List.mem_map.mp h1
        exact (hmkRun r hr).get_eq i hi ▸ List.getElem_mem _
      · obtain ⟨⟨v, hv⟩, _, rfl⟩ := List.mem_map.mp h2
        exact (hmkSing v hv).get_eq i hi ▸ List.getElem_mem _
    · -- Pairwise disjointness: `Lruns` runs are pairwise disjoint, `Lsings` are distinct
      -- `BP` verts, and every `Lruns` vertex is `∉ BP` while every `Lsings` vertex is `∈ BP`!
      have hrun_notBP : ∀ i, ∀ hi : i < Lruns.length, ∀ w ∈ (Lruns[i]'hi).path.verts, w ∉ BP := by
        intro i hi w hw
        simp only [Lruns, List.length_map, List.length_attach] at hi
        simp only [Lruns, List.getElem_map, List.getElem_attach, hmkRun_verts] at hw
        exact of_decide_eq_true ((hr1 _ (List.mem_filter.mp (List.getElem_mem hi)).1).2.2.2.2 w hw)
      have hsing_BP : ∀ i, ∀ hi : i < Lsings.length, ∀ w ∈ (Lsings[i]'hi).path.verts, w ∈ BP := by
        intro i hi w hw
        simp only [Lsings, List.length_map, List.length_attach] at hi
        simp only [Lsings, List.getElem_map, List.getElem_attach, hmkSing_verts,
          List.mem_singleton] at hw
        subst hw
        exact (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem hi))).1
      intro i j hi hj hne w hwi hwj
      by_cases hi1 : i < Lruns.length <;> by_cases hj1 : j < Lruns.length
      · wlog hlt : i < j generalizing i j
        · exact this j i hj hi (Ne.symm hne) hwj hwi hj1 hi1 (by omega)
        simp only [Lsp, List.getElem_append_left hi1, List.getElem_append_left hj1] at hwi hwj
        simp only [Lruns, List.length_map, List.length_attach] at hi1 hj1
        simp only [Lruns, List.getElem_map, List.getElem_attach, hmkRun_verts] at hwi hwj
        have hpw_g : List.Pairwise (fun a b : ℕ × List V ↦ a.1 + a.2.length < b.1) goodRuns :=
          hr3.filter _
        have hgap := (List.pairwise_iff_getElem.mp hpw_g) i j hi1 hj1 hlt
        have hsi := hr1 (goodRuns[i]'hi1) (List.mem_filter.mp (List.getElem_mem hi1)).1
        have hsj := hr1 (goodRuns[j]'hj1) (List.mem_filter.mp (List.getElem_mem hj1)).1
        obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hwi
        obtain ⟨y, hy, hwy⟩ := List.getElem_of_mem hwj
        have heq := (List.Nodup.getElem_inj_iff P.nodup).mp
          ((hsi.2.2.2.1 x hx (by omega)).trans (hwy.symm.trans (hsj.2.2.2.1 y hy (by omega)).symm))
        omega
      · simp only [Lsp, List.length_append] at hi hj
        simp only [Lsp, List.getElem_append_left hi1,
          List.getElem_append_right (by omega : Lruns.length ≤ j)] at hwi hwj
        exact hrun_notBP i hi1 w hwi (hsing_BP (j - Lruns.length) (by omega) w hwj)
      · simp only [Lsp, List.length_append] at hi hj
        simp only [Lsp, List.getElem_append_right (by omega : Lruns.length ≤ i),
          List.getElem_append_left hj1] at hwi hwj
        exact hrun_notBP j hj1 w hwj (hsing_BP (i - Lruns.length) (by omega) w hwi)
      · simp only [Lsp, List.length_append] at hi hj
        simp only [Lsp, List.getElem_append_right (by omega : Lruns.length ≤ i),
          List.getElem_append_right (by omega : Lruns.length ≤ j)] at hwi hwj
        have hi2 : i - Lruns.length < bpList.length := by
          simp only [Lsings, List.length_map, List.length_attach] at hi; omega
        have hj2 : j - Lruns.length < bpList.length := by
          simp only [Lsings, List.length_map, List.length_attach] at hj; omega
        simp only [Lsings, List.getElem_map, List.getElem_attach, hmkSing_verts,
          List.mem_singleton] at hwi hwj
        have heq : bpList[i - Lruns.length]'hi2 = bpList[j - Lruns.length]'hj2 := hwi.symm.trans hwj
        have := (List.Nodup.getElem_inj_iff (Finset.nodup_toList bpVerts)).mp heq
        omega
  -- Concatenate `Lsp` across all `a ∈ strictAncestors p` and all `sepIdx < (DT.sepPaths a).length`!
  let pairs : List (Σ a : {x // x ∈ strictAncestors p}, Fin (DT.sepPaths a.1).length) :=
    (strictAncestors p).attach.flatMap fun a ↦
      (List.finRange (DT.sepPaths a.1).length).map fun i ↦ ⟨a, i⟩
  have hpairs_nd : (pairs.map fun q ↦ (q.1.1, q.2.val)).Nodup := by
    have hanc_nd : (strictAncestors p).Nodup := strictAncestors_nodup p
    have hmap_eq : pairs.map (fun q ↦ (q.1.1, q.2.val)) =
        (strictAncestors p).flatMap fun a ↦
          (List.range (DT.sepPaths a).length).map fun i ↦ (a, i) := by
      simp only [pairs, List.map_flatMap, List.map_map]
      induction (strictAncestors p) with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.attach_cons, List.flatMap_cons, Function.comp_def]
        congr 1
        · exact List.ext_getElem (by simp) fun i hi _ ↦ by simp
        · rw [List.flatMap_map]; exact ih
    rw [hmap_eq, List.nodup_flatMap]
    refine ⟨fun a _ ↦ List.nodup_range.map fun _ _ h ↦ (Prod.mk.inj h).2, ?_⟩
    exact hanc_nd.imp fun {a₁ a₂} hne _ h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
      exact hne (Prod.mk.inj heq).1.symm
  let blocks : List (List (BdrySubPathEntry Tri T DT p)) :=
    pairs.map fun q ↦ (hper_sep q.1.1 q.1.2 q.2.val q.2.isLt).choose
  let L := blocks.flatten
  have hpairs_len : pairs.length ≤ DT.depth * (6 * (DT.depth + 1)) := by
    have hlen_fm : pairs.length =
        ((strictAncestors p).attach.map fun a ↦ (DT.sepPaths a.1).length).sum := by
      simp [pairs, List.length_flatMap]
    rw [hlen_fm]
    have hgen : ∀ (l : List ℕ) (B : ℕ), (∀ x ∈ l, x ≤ B) → l.sum ≤ l.length * B := by
      intro l B
      induction l with
      | nil => intro _; simp
      | cons y ys ih =>
        intro h
        simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
        have := h y (List.mem_cons_self ..)
        have := ih fun z hz ↦ h z (List.mem_cons_of_mem _ hz)
        omega
    have hle := hgen ((strictAncestors p).attach.map fun a ↦ (DT.sepPaths a.1).length)
      (6 * (DT.depth + 1)) fun x hx ↦ by
        obtain ⟨⟨a, _⟩, _, rfl⟩ := List.mem_map.mp hx
        exact DT.length_sepPaths_le a
    simp only [List.length_map, List.length_attach, length_strictAncestors] at hle
    exact le_trans hle (Nat.mul_le_mul_right _ (DT.length_le_depth hp))
  refine ⟨L, ?_, ?_, ?_⟩
  · have hflat_len : L.length = (blocks.map List.length).sum := List.length_flatten
    rw [hflat_len]
    have hgen : ∀ (l : List ℕ) (B : ℕ), (∀ x ∈ l, x ≤ B) → l.sum ≤ l.length * B := by
      intro l B
      induction l with
      | nil => intro _; simp
      | cons y ys ih =>
        intro h
        simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
        have := h y (List.mem_cons_self ..)
        have := ih fun z hz ↦ h z (List.mem_cons_of_mem _ hz)
        omega
    have hle := hgen (blocks.map List.length) (4 * DT.depth + 5) fun x hx ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hb
      exact (hper_sep q.1.1 q.1.2 q.2.val q.2.isLt).choose_spec.1
    simp only [blocks, List.length_map] at hle
    exact le_trans hle (Nat.mul_le_mul_right _ hpairs_len)
  · intro w
    constructor
    · intro hwb
      obtain ⟨hwVp, ha_anc⟩ := (DT.mem_bdry_iff_home_strictPrefix hp).mp hwb
      set a := DT.home w
      have ha_all : a ∈ DT.allPieces := DT.home_mem_allPieces w
      obtain ⟨e_sep, he_sep, hw_esep⟩ := (DT.mem_sepVerts_iff_exists_sepPaths ha_all w).mp
        (DT.mem_sepVerts_home w)
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he_sep
      obtain ⟨e, he, hwe⟩ := ((hper_sep a ha_anc idx hidx).choose_spec.2.1 w).mp ⟨hw_esep, hwVp⟩
      have hq_mem : (⟨⟨a, ha_anc⟩, ⟨idx, hidx⟩⟩ :
          Σ x : {x // x ∈ strictAncestors p}, Fin (DT.sepPaths x.1).length) ∈ pairs :=
        List.mem_flatMap.mpr ⟨⟨a, ha_anc⟩, List.mem_attach _ _,
          List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩⟩
      exact ⟨e, List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, hq_mem, rfl⟩, he⟩, hwe⟩
    · rintro ⟨e, he, hwe⟩
      exact e.subset_bdry w hwe
  · -- Pairwise disjointness across all entries of `L`!
    have hflat_idx : ∀ (bs : List (List (BdrySubPathEntry Tri T DT p))) (i : ℕ)
        (hi : i < bs.flatten.length),
        ∃ (k : ℕ) (hk : k < bs.length) (r : ℕ) (hr : r < (bs[k]'hk).length),
          bs.flatten[i]'hi = (bs[k]'hk)[r]'hr ∧
          i = ((bs.take k).map List.length).sum + r := by
      intro bs
      induction bs with
      | nil => intro _ hi; simp at hi
      | cons b rest ih =>
        intro i hi
        rw [List.flatten_cons] at hi
        by_cases hib : i < b.length
        · exact ⟨0, by simp, i, hib, by simp [List.getElem_append_left hib], by simp⟩
        · obtain ⟨k, hk, r, hr, hget, hidx⟩ := ih (i - b.length)
            (by rw [List.length_append] at hi; omega)
          refine ⟨k + 1, by simpa using Nat.succ_lt_succ hk, r, hr, ?_, ?_⟩
          · simp only [List.flatten_cons, List.getElem_append_right (by omega : b.length ≤ i)]
            exact hget
          · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega
    intro i j hi hj hne w hwi hwj
    obtain ⟨k₁, hk₁, r₁, hr₁, heq₁, hidx₁⟩ := hflat_idx blocks i hi
    obtain ⟨k₂, hk₂, r₂, hr₂, heq₂, hidx₂⟩ := hflat_idx blocks j hj
    have hk₁' : k₁ < pairs.length := by simpa [blocks] using hk₁
    have hk₂' : k₂ < pairs.length := by simpa [blocks] using hk₂
    set q₁ := pairs[k₁]'hk₁'
    set q₂ := pairs[k₂]'hk₂'
    have hr₁' : r₁ < ((hper_sep q₁.1.1 q₁.1.2 q₁.2.val q₁.2.isLt).choose).length := by
      simpa [blocks, q₁] using hr₁
    have hr₂' : r₂ < ((hper_sep q₂.1.1 q₂.1.2 q₂.2.val q₂.2.isLt).choose).length := by
      simpa [blocks, q₂] using hr₂
    have hwi' : w ∈ (((hper_sep q₁.1.1 q₁.1.2 q₁.2.val q₁.2.isLt).choose)[r₁]'hr₁').path.verts := by
      rw [heq₁] at hwi; simpa [blocks, q₁] using hwi
    have hwj' : w ∈ (((hper_sep q₂.1.1 q₂.1.2 q₂.2.val q₂.2.isLt).choose)[r₂]'hr₂').path.verts := by
      rw [heq₂] at hwj; simpa [blocks, q₂] using hwj
    by_cases hk : k₁ = k₂
    · subst hk
      have hr_ne : r₁ ≠ r₂ := by omega
      exact (hper_sep q₁.1.1 q₁.1.2 q₁.2.val q₁.2.isLt).choose_spec.2.2.2
        r₁ r₂ hr₁' hr₂' hr_ne w hwi' hwj'
    · have hw1 := (hper_sep q₁.1.1 q₁.1.2 q₁.2.val q₁.2.isLt).choose_spec.2.2.1
        _ (List.getElem_mem hr₁') w hwi'
      have hw2 := (hper_sep q₂.1.1 q₂.1.2 q₂.2.val q₂.2.isLt).choose_spec.2.2.1
        _ (List.getElem_mem hr₂') w hwj'
      have hpair_ne : (q₁.1.1, q₁.2.val) ≠ (q₂.1.1, q₂.2.val) := fun heq ↦ by
        have hget1 : (pairs.map fun q ↦ (q.1.1, q.2.val))[k₁]'(by simpa using hk₁') =
          (q₁.1.1, q₁.2.val) := by
          simp [q₁]
        have hget2 : (pairs.map fun q ↦ (q.1.1, q.2.val))[k₂]'(by simpa using hk₂') =
          (q₂.1.1, q₂.2.val) := by
          simp [q₂]
        exact hk ((List.Nodup.getElem_inj_iff hpairs_nd).mp (hget1.trans (heq.trans hget2.symm)))
      have ha1_all : q₁.1.1 ∈ DT.allPieces :=
        DT.prefix_mem_allPieces (mem_strictAncestors_iff.mp q₁.1.2).1 hp
      have ha2_all : q₂.1.1 ∈ DT.allPieces :=
        DT.prefix_mem_allPieces (mem_strictAncestors_iff.mp q₂.1.2).1 hp
      have hh1 := DT.eq_home_of_mem_sepVerts ha1_all
        (((DT.sepPaths q₁.1.1)[q₁.2.val]'q₁.2.isLt).subset_sepVerts w hw1)
      have hh2 := DT.eq_home_of_mem_sepVerts ha2_all
        (((DT.sepPaths q₂.1.1)[q₂.2.val]'q₂.2.isLt).subset_sepVerts w hw2)
      have ha_eq : q₁.1.1 = q₂.1.1 := hh1.trans hh2.symm
      have hi_ne : q₁.2.val ≠ q₂.2.val := fun heq ↦ hpair_ne (Prod.ext ha_eq heq)
      have hdisj_sep : ∀ (a₁ a₂ : PieceId) (ha₁ : a₁ ∈ DT.allPieces)
          (i₁ : ℕ) (hi₁ : i₁ < (DT.sepPaths a₁).length)
          (i₂ : ℕ) (hi₂ : i₂ < (DT.sepPaths a₂).length),
          a₁ = a₂ → i₁ ≠ i₂ →
          w ∈ ((DT.sepPaths a₁)[i₁]'hi₁).path.verts →
          w ∉ ((DT.sepPaths a₂)[i₂]'hi₂).path.verts := by
        rintro a₁ _ ha₁ i₁ hi₁ i₂ hi₂ rfl hne' h1
        exact DT.sepPaths_pairwise_disjoint ha₁ hi₁ hi₂ hne' h1
      exact hdisj_sep q₁.1.1 q₂.1.1 ha1_all q₁.2.val q₁.2.isLt q₂.2.val q₂.2.isLt
        ha_eq hi_ne hw1 hw2

/-- Canonical chosen $O(\log^3 n)$-size boundary subpath partition of piece `p`. -/
noncomputable def DecompTree.bdrySubPaths [Finite V] (DT : DecompTree Tri T Finset.univ)
    (p : PieceId) : List (BdrySubPathEntry Tri T DT p) :=
  if hp : p ∈ DT.allPieces then (DT.exists_bdrySubPaths hp).choose else []

lemma DecompTree.length_bdrySubPaths_le [Finite V] (DT : DecompTree Tri T Finset.univ)
    (p : PieceId) :
    (DT.bdrySubPaths p).length ≤ DT.depth * (6 * (DT.depth + 1)) * (4 * DT.depth + 5) := by
  by_cases hp : p ∈ DT.allPieces
  · simp only [DecompTree.bdrySubPaths, hp, ↓reduceDIte]
    exact (DT.exists_bdrySubPaths hp).choose_spec.1
  · simp [DecompTree.bdrySubPaths, hp]

lemma DecompTree.mem_bdry_iff_exists_bdrySubPaths [Finite V]
    (DT : DecompTree Tri T Finset.univ) {p : PieceId} (hp : p ∈ DT.allPieces) (v : V) :
    v ∈ DT.bdry p ↔ ∃ e ∈ DT.bdrySubPaths p, v ∈ e.path.verts := by
  simp only [DecompTree.bdrySubPaths, hp, ↓reduceDIte]
  exact (DT.exists_bdrySubPaths hp).choose_spec.2.1 v

lemma DecompTree.bdrySubPaths_pairwise_disjoint [Finite V] (DT : DecompTree Tri T Finset.univ)
    {p : PieceId} (hp : p ∈ DT.allPieces) {i j : ℕ}
    (hi : i < (DT.bdrySubPaths p).length) (hj : j < (DT.bdrySubPaths p).length) (hne : i ≠ j)
    {v : V} (hvi : v ∈ ((DT.bdrySubPaths p)[i]'hi).path.verts) :
    v ∉ ((DT.bdrySubPaths p)[j]'hj).path.verts := by
  simp only [DecompTree.bdrySubPaths, hp, ↓reduceDIte] at hi hj hvi ⊢
  exact (DT.exists_bdrySubPaths hp).choose_spec.2.2 i j hi hj hne v hvi

end BdrySubPaths

end Papers.arxiv_2307_07222
