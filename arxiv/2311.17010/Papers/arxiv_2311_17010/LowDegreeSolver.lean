module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.LowDegreeSolverAux
import Papers.arxiv_2311_17010.Obstructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Solver for Degree-`≤ 2` `4`-Obstruction Covering (`Lemma~\ref{lem:degree12edgecover}`)

Completes the exactness and optimality proof of `solveLowDegree4Obstruction`
(**Lemma (`lem:degree12edgecover`)**, `main.tex:243-246`) using the multigraph gadget reduction
defined in `LowDegreeSolverAux`.

## Main results

* `Papers.arxiv_2311_17010.solveLowDegree4Obstruction_none_iff`,
  `Papers.arxiv_2311_17010.solveLowDegree4Obstruction_some_spec`: exactness and optimality of
  `solveLowDegree4Obstruction`.
* `Papers.arxiv_2311_17010.lemma_degree12edgecover`: combined statement of
  `Lemma~\ref{lem:degree12edgecover}` (`main.tex:243-246`).
-/

public section

namespace Papers.arxiv_2311_17010

private lemma activeCornersList_pair_spec (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (c : ChainComponent (Fin inst.n))
    {c₁ c₂ : Fin inst.n} (hac : activeCornersList inst c = [c₁, c₂]) :
    c₁ ≠ c₂ ∧ c₁ ∈ activeCorners inst c ∧ c₂ ∈ activeCorners inst c := by
  have hnd := nodup_activeCornersList inst c; rw [hac] at hnd
  exact ⟨by simpa using (List.nodup_cons.mp hnd).1,
    (mem_activeCornersList_iff inst c c₁).mp (by rw [hac]; simp),
    (mem_activeCornersList_iff inst c c₂).mp (by rw [hac]; simp)⟩

/-- Forward direction: any feasible `4`-obstruction cover `F` induces a valid multigraph `N`-edge
cover `I` of `lowDegMultiEdgeCoverInst inst` with `cost(I) + baseline ≤ cost(F)`. -/
private lemma forward_lowDeg_reduction (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj]
    (hdeg2 : ∀ comp ∈ (findChainDecompositionData inst.graph).1,
      componentDegree inst.graph comp.verts ≤ 2)
    {F : Finset (Sym2 (Fin inst.n))} (hF : IsFeasibleObstructionCover inst F) :
    ((findChainDecompositionData inst.graph).1.all fun c =>
      (optLocalCover inst c (activeCorners inst c)).isSome) = true ∧
    ∃ I : Finset (Fin (lowDegMultiEdgeCoverInst inst).edges.length),
      IsMultiNEdgeCover (lowDegMultiEdgeCoverInst inst) I ∧
      multiNEdgeCoverCost (lowDegMultiEdgeCoverInst inst) I +
        (∑ i : Fin (findChainDecompositionData inst.graph).1.length,
          compBaseline inst (findChainDecompositionData inst.graph).1[i]) ≤
        (coverCost inst F : ℤ) := by
  have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
  set comps := (findChainDecompositionData inst.graph).1
  set lonely := (findChainDecompositionData inst.graph).2
  set k := comps.length
  set M := lowDegMultiEdgeCoverInst inst
  have hF_sub : F ⊆ inst.links := ((isFeasibleObstructionCover_four_iff inst F).mp hF).1
  obtain ⟨hF_lon, hF_loc⟩ := (isFeasible_iff_decomp inst hF_sub).mp hF
  set F_ext := F ∩ extLinks inst
  have hF_ext_sub : F_ext ⊆ extLinks inst := Finset.inter_subset_right
  -- Part 1: every component admits a local cover when all its active corners are covered.
  have hall_some : (comps.all fun c => (optLocalCover inst c (activeCorners inst c)).isSome) =
      true := by
    rw [List.all_eq_true]
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hloc := hF_loc ⟨i, hi⟩
    have hsub : extCoveredCorners inst comps[i] F_ext ⊆ activeCorners inst comps[i] :=
      Finset.filter_subset _ _
    cases hopt : optLocalCover inst comps[i] (activeCorners inst comps[i]) with
    | some _ => rfl
    | none =>
      exact absurd ⟨F ∩ internalLinks inst comps[i],
        isLocalCompCover_mono inst comps[i] hsub hloc⟩
        ((optLocalCover_none_iff inst (hspec.1 _ hc) _).mp hopt)
  refine ⟨hall_some, ?_⟩
  -- Part 2: build `I_ext` (one index per link in `F_ext`) and `I_gad i` (0 or 1 gadget edge).
  let I_ext : Finset (Fin M.edges.length) :=
    Finset.univ.filter fun idx =>
      (match lowDegTagAt inst idx with
      | (.ext u v, _) => decide (s(u, v) ∈ F_ext)
      | (.gadget _ _, _) => false) = true
  -- Helper: for each component `i`, pick a subset `G_i` of gadget indices covering `i`'s uncovered
  -- required terminals, with exact cost bound!
  have hcomp_gad : ∀ i : Fin k,
      ∃ G : Finset (Fin M.edges.length),
        (∀ idx ∈ G, ∃ kind,
          (lowDegTagAt inst idx).1 =
            .gadget i kind) ∧
        (∀ v ∈ (match activeCornersList inst comps[i] with
          | [c₁] => ({lgOrig inst.n k c₁} : Finset (Fin (inst.n + 2 * k)))
          | [c₁, c₂] =>
            if isCaseBComp inst comps[i] then {lgOrig inst.n k c₁}
            else {lgOrig inst.n k c₁, lgOrig inst.n k c₂}
          | _ => ∅),
          (∃ idx ∈ I_ext, v = (M.edges[idx]).1 ∨ v = (M.edges[idx]).2.1) ∨
          (∃ idx ∈ G, v = (M.edges[idx]).1 ∨ v = (M.edges[idx]).2.1)) ∧
        (∑ idx ∈ G, (M.edges[idx]).2.2) + compBaseline inst comps[i] +
            (∑ u ∈ extCoveredCorners inst comps[i] F_ext, lgVertShift inst u) ≤
          (coverCost inst (F ∩ internalLinks inst comps[i]) : ℤ) := by
    intro i
    set c := comps[i]
    have hc_mem : c ∈ comps := List.getElem_mem _
    have hc_val : c.IsValid inst.graph := hspec.1 c hc_mem
    have hlen2 : (activeCornersList inst c).length ≤ 2 :=
      activeCornersList_length_le_two inst hc_val (hdeg2 c hc_mem)
    set S_i := extCoveredCorners inst c F_ext
    have hS_opt : ∃ vS, optLocalCost inst c S_i = some vS ∧
        vS ≤ (coverCost inst (F ∩ internalLinks inst c) : ℤ) := by
      cases hopt : optLocalCover inst c S_i with
      | none =>
        exact absurd ⟨_, hF_loc i⟩ ((optLocalCover_none_iff inst hc_val S_i).mp hopt)
      | some Fopt =>
        refine ⟨(coverCost inst Fopt : ℤ), by simp [optLocalCost_eq, hopt], ?_⟩
        exact Int.ofNat_le.mpr ((optLocalCover_some_spec inst hc_val S_i hopt).2 _ (hF_loc i))
    obtain ⟨vS, hvS_eq, hvS_le⟩ := hS_opt
    -- Helper: if `u ∈ S_i`, then `lgMapVert inst u` is already covered by `I_ext`!
    have hcov_Iext : ∀ u ∈ S_i,
        ∃ idx ∈ I_ext, lgMapVert inst u = (M.edges[idx]).1 ∨
          lgMapVert inst u = (M.edges[idx]).2.1 := by
      intro u hu
      obtain ⟨e, heF_ext, hue⟩ := (Finset.mem_filter.mp hu).2
      have hadj := inst.links_subset_edges e (Finset.mem_filter.mp (hF_ext_sub heF_ext)).1
      have hex_ord : ∃ a b : Fin inst.n, a.1 < b.1 ∧ s(a, b) = e := by
        revert heF_ext hue hadj
        refine Sym2.ind (fun p q _ _ hadj => ?_) e
        have hne : p.1 ≠ q.1 := fun h => inst.graph.ne_of_adj hadj (Fin.ext h)
        rcases lt_or_gt_of_ne hne with h | h
        · exact ⟨p, q, h, rfl⟩
        · exact ⟨q, p, h, Sym2.eq_swap⟩
      obtain ⟨a, b, hab, rfl⟩ := hex_ord
      have hmem_ord : (a, b) ∈ extLinksOrderedList inst :=
        (mem_extLinksOrderedList_iff inst a b).mpr ⟨hab, hF_ext_sub heF_ext⟩
      have hmem_tag : (.ext a b, lgMapVert inst a, lgMapVert inst b,
          (inst.cost s(a, b) : ℤ) + lgVertShift inst a + lgVertShift inst b) ∈
          lowDegTaggedEdges inst := by
        simp only [lowDegTaggedEdges_eq]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨(a, b), hmem_ord, rfl⟩)
      obtain ⟨idx, htag, hedge⟩ := exists_idx_of_mem_lowDegTaggedEdges inst hmem_tag
      refine ⟨idx, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [htag]; exact decide_eq_true heF_ext⟩, ?_⟩
      rw [hedge]
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hmem_tag_gad : ∀ t ∈ compGadgetTaggedEdges inst i, t ∈ lowDegTaggedEdges inst :=
      fun t ht => List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ht⟩)
    cases hac : activeCornersList inst c with
    | nil =>
      have hS_empty : S_i = ∅ := by
        ext u; simp only [S_i, extCoveredCorners_eq, Finset.mem_filter, Finset.notMem_empty,
          iff_false, not_and]
        intro hu
        have := (mem_activeCornersList_iff inst c u).mpr hu
        rw [hac] at this; cases this
      rw [hS_empty] at hvS_eq
      refine ⟨∅, fun _ h => (by cases h), fun _ h => (by cases h), ?_⟩
      simp only [Finset.sum_empty, zero_add, hS_empty, add_zero, compBaseline_eq, hac, hvS_eq,
        Option.getD_some]
      exact hvS_le
    | cons c₁ tl =>
      cases tl with
      | nil =>
        have hc1_ac : c₁ ∈ activeCorners inst c :=
          (mem_activeCornersList_iff inst c c₁).mp (by rw [hac]; simp)
        have hS_sub : S_i ⊆ {c₁} := fun u hu => by
          have := (mem_activeCornersList_iff inst c u).mpr (Finset.mem_filter.mp hu).1
          rw [hac] at this; simpa using this
        have hnotB : isCaseBComp inst c = false := by rw [isCaseBComp_eq]; simp [hac]
        have hsh0 : ∑ u ∈ S_i, lgVertShift inst u = 0 := by
          refine Finset.sum_eq_zero fun u hu => ?_
          rw [lgVertShift_eq_on_comp inst hc_mem (activeCorner_mem_verts inst
            (Finset.mem_filter.mp hu).1), hnotB]; rfl
        obtain ⟨v1, hv1_eq, hv1_le⟩ := optLocalCost_mono_some inst hc_val hS_sub hvS_eq
        by_cases hc1S : c₁ ∈ S_i
        · have hSeq : S_i = {c₁} :=
            Finset.Subset.antisymm hS_sub (Finset.singleton_subset_iff.mpr hc1S)
          rw [hSeq] at hvS_eq; rw [hvS_eq] at hv1_eq; cases hv1_eq
          refine ⟨∅, fun _ h => (by cases h), fun v hv => Or.inl ?_, ?_⟩
          · rw [Finset.mem_singleton.mp hv]
            have hmap := lgMapVert_eq_on_comp inst hc_mem (activeCorner_mem_verts inst hc1_ac)
            rw [hnotB] at hmap
            have hcov := hcov_Iext c₁ hc1S
            rw [hmap] at hcov; exact hcov
          · simp only [Finset.sum_empty, zero_add, hsh0, add_zero, compBaseline_eq, hac, hvS_eq,
              Option.getD_some]
            exact hvS_le
        · have hS_emp : S_i = ∅ := by
            ext u; simp only [Finset.notMem_empty, iff_false]
            intro hu; exact hc1S (Finset.mem_singleton.mp (hS_sub hu) ▸ hu)
          rw [hS_emp] at hvS_eq
          have ht_mem : (.gadget i 0, lgOrig inst.n k c₁, lgDum1 inst.n k i, vS - v1) ∈
              compGadgetTaggedEdges inst i := by
            simp only [compGadgetTaggedEdges_eq]
            rw [show (findChainDecompositionData inst.graph).1[i] = c from rfl]
            simp [hac, hv1_eq, hvS_eq, k, comps]
          obtain ⟨idx, htag, hedge⟩ :=
            exists_idx_of_mem_lowDegTaggedEdges inst (hmem_tag_gad _ ht_mem)
          refine ⟨{idx}, fun idx' h => ?_, fun v hv => Or.inr ?_, ?_⟩
          · rw [Finset.mem_singleton.mp h]; exact ⟨0, by rw [htag]⟩
          · rw [Finset.mem_singleton.mp hv]
            exact ⟨idx, Finset.mem_singleton_self _, Or.inl (by rw [hedge])⟩
          · rw [Finset.sum_singleton, hedge]
            simp only [hsh0, add_zero, compBaseline_eq, hac, hv1_eq, Option.getD_some]
            linarith
      | cons c₂ tl2 =>
        cases tl2 with
        | cons _ _ => rw [hac] at hlen2; simp at hlen2
        | nil =>
          obtain ⟨hc12_ne, hc1_ac, hc2_ac⟩ := activeCornersList_pair_spec inst c hac
          have hS_sub : S_i ⊆ {c₁, c₂} := fun u hu => by
            have := (mem_activeCornersList_iff inst c u).mpr (Finset.mem_filter.mp hu).1
            rw [hac] at this; simpa using this
          obtain ⟨v12, hv12_eq, _⟩ := optLocalCost_mono_some inst hc_val hS_sub hvS_eq
          by_cases hB : isCaseBComp inst c = true
          · -- Case B (`isCaseBComp = true`): `v1, v2` exist!
            have hB_un := hB; simp only [isCaseBComp_eq] at hB_un
            simp only [hac, hv12_eq] at hB_un
            cases h1 : optLocalCost inst c {c₁} with
            | none => simp [h1] at hB_un
            | some v1 =>
              cases h2 : optLocalCost inst c {c₂} with
              | none => simp [h1, h2] at hB_un
              | some v2 =>
                have hsh_c1 : lgVertShift inst c₁ = v12 - v2 := by
                  rw [lgVertShift_eq_on_comp inst hc_mem (activeCorner_mem_verts inst hc1_ac)]
                  simp [hB, hac, hv12_eq, h1, h2]
                have hsh_c2 : lgVertShift inst c₂ = v12 - v1 := by
                  rw [lgVertShift_eq_on_comp inst hc_mem (activeCorner_mem_verts inst hc2_ac)]
                  simp [hB, hac, hv12_eq, h1, h2, hc12_ne.symm]
                have hmap_c1 : lgMapVert inst c₁ = lgOrig inst.n k c₁ := by
                  rw [lgMapVert_eq_on_comp inst hc_mem (activeCorner_mem_verts inst hc1_ac)]
                  simp only [hB, ↓reduceIte, hac, hc12_ne]; rfl
                have hmap_c2 : lgMapVert inst c₂ = lgOrig inst.n k c₁ := by
                  rw [lgMapVert_eq_on_comp inst hc_mem (activeCorner_mem_verts inst hc2_ac)]
                  simp only [hB, ↓reduceIte, hac]; rfl
                have hbase : compBaseline inst c = v1 + v2 - v12 := by
                  simp only [compBaseline_eq]; simp [hac, hB, hv12_eq, h1, h2]
                by_cases hc1S : c₁ ∈ S_i <;> by_cases hc2S : c₂ ∈ S_i
                · have hSeq : S_i = {c₁, c₂} := Finset.Subset.antisymm hS_sub
                    (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx <;>
                      [exact hc1S; exact Finset.mem_singleton.mp hx ▸ hc2S])
                  rw [hSeq] at hvS_eq; rw [hv12_eq] at hvS_eq; cases hvS_eq
                  refine ⟨∅, fun _ h => (by cases h), fun v hv => Or.inl ?_, ?_⟩
                  · simp only [hB, ↓reduceIte] at hv
                    rw [Finset.mem_singleton.mp hv, ← hmap_c1]
                    exact hcov_Iext c₁ hc1S
                  · rw [Finset.sum_empty, zero_add, hbase, hSeq, Finset.sum_pair hc12_ne,
                      hsh_c1, hsh_c2]
                    linarith
                · have hSeq : S_i = {c₁} := by
                    ext u; simp only [Finset.mem_singleton]
                    exact ⟨fun hu => by
                      rcases Finset.mem_insert.mp (hS_sub hu) with rfl | hu2
                      · rfl
                      · exact absurd (Finset.mem_singleton.mp hu2 ▸ hu) hc2S, fun h => h ▸ hc1S⟩
                  rw [hSeq] at hvS_eq; rw [h1] at hvS_eq; cases hvS_eq
                  refine ⟨∅, fun _ h => (by cases h), fun v hv => Or.inl ?_, ?_⟩
                  · simp only [hB, ↓reduceIte] at hv
                    rw [Finset.mem_singleton.mp hv, ← hmap_c1]
                    exact hcov_Iext c₁ hc1S
                  · rw [Finset.sum_empty, zero_add, hbase, hSeq, Finset.sum_singleton, hsh_c1]
                    linarith
                · have hSeq : S_i = {c₂} := by
                    ext u; simp only [Finset.mem_singleton]
                    exact ⟨fun hu => by
                      rcases Finset.mem_insert.mp (hS_sub hu) with rfl | hu2
                      · exact absurd hu hc1S
                      · exact Finset.mem_singleton.mp hu2, fun h => h ▸ hc2S⟩
                  rw [hSeq] at hvS_eq; rw [h2] at hvS_eq; cases hvS_eq
                  refine ⟨∅, fun _ h => (by cases h), fun v hv => Or.inl ?_, ?_⟩
                  · simp only [hB, ↓reduceIte] at hv
                    rw [Finset.mem_singleton.mp hv, ← hmap_c2]
                    exact hcov_Iext c₂ hc2S
                  · rw [Finset.sum_empty, zero_add, hbase, hSeq, Finset.sum_singleton, hsh_c2]
                    linarith
                · have hSeq : S_i = ∅ := by
                    ext u; simp only [Finset.notMem_empty, iff_false]
                    intro hu
                    rcases Finset.mem_insert.mp (hS_sub hu) with rfl | hu2
                    · exact hc1S hu
                    · exact hc2S (Finset.mem_singleton.mp hu2 ▸ hu)
                  rw [hSeq] at hvS_eq
                  have ht_mem : (.gadget i 0, lgOrig inst.n k c₁, lgDum1 inst.n k i,
                      vS + v12 - v1 - v2) ∈ compGadgetTaggedEdges inst i := by
                    simp only [compGadgetTaggedEdges_eq]
                    rw [show (findChainDecompositionData inst.graph).1[i] = c from rfl]
                    simp [hac, hB, hv12_eq, h1, h2, hvS_eq, k, comps]
                  obtain ⟨idx, htag, hedge⟩ :=
                    exists_idx_of_mem_lowDegTaggedEdges inst (hmem_tag_gad _ ht_mem)
                  refine ⟨{idx}, fun idx' h => ?_, fun v hv => Or.inr ?_, ?_⟩
                  · rw [Finset.mem_singleton.mp h]; exact ⟨0, by rw [htag]⟩
                  · simp only [hB, ↓reduceIte] at hv
                    rw [Finset.mem_singleton.mp hv]
                    exact ⟨idx, Finset.mem_singleton_self _, Or.inl (by rw [hedge])⟩
                  · rw [Finset.sum_singleton, hedge, hbase, hSeq, Finset.sum_empty, add_zero]
                    linarith
          · -- Case A (`isCaseBComp = false`): separate terminals `c₁, c₂`, zero shifts!
            have hBf : isCaseBComp inst c = false := Bool.eq_false_iff.mpr hB
            have hsh0 : ∑ u ∈ S_i, lgVertShift inst u = 0 := by
              refine Finset.sum_eq_zero fun u hu => ?_
              rw [lgVertShift_eq_on_comp inst hc_mem (activeCorner_mem_verts inst
                (Finset.mem_filter.mp hu).1), hBf]; rfl
            have hmap_c1 : lgMapVert inst c₁ = lgOrig inst.n k c₁ := by
              rw [lgMapVert_eq_on_comp inst hc_mem (activeCorner_mem_verts inst hc1_ac), hBf]; rfl
            have hmap_c2 : lgMapVert inst c₂ = lgOrig inst.n k c₂ := by
              rw [lgMapVert_eq_on_comp inst hc_mem (activeCorner_mem_verts inst hc2_ac), hBf]; rfl
            have hbase : compBaseline inst c = v12 := by
              simp only [compBaseline_eq]; simp [hac, hBf, hv12_eq]
            by_cases hc1S : c₁ ∈ S_i <;> by_cases hc2S : c₂ ∈ S_i
            · have hSeq : S_i = {c₁, c₂} := Finset.Subset.antisymm hS_sub
                (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx <;>
                  [exact hc1S; exact Finset.mem_singleton.mp hx ▸ hc2S])
              rw [hSeq] at hvS_eq; rw [hv12_eq] at hvS_eq; cases hvS_eq
              refine ⟨∅, fun _ h => (by cases h), fun v hv => Or.inl ?_, ?_⟩
              · simp only [hBf, Bool.false_eq_true, ↓reduceIte] at hv
                rcases Finset.mem_insert.mp hv with rfl | hv2
                · rw [← hmap_c1]; exact hcov_Iext c₁ hc1S
                · rw [Finset.mem_singleton.mp hv2, ← hmap_c2]; exact hcov_Iext c₂ hc2S
              · rw [Finset.sum_empty, zero_add, hbase, hsh0, add_zero]; exact hvS_le
            · have hSeq : S_i = {c₁} := by
                ext u; simp only [Finset.mem_singleton]
                exact ⟨fun hu => by
                  rcases Finset.mem_insert.mp (hS_sub hu) with rfl | hu2
                  · rfl
                  · exact absurd (Finset.mem_singleton.mp hu2 ▸ hu) hc2S, fun h => h ▸ hc1S⟩
              rw [hSeq] at hvS_eq
              have ht_mem : (.gadget i 1, lgOrig inst.n k c₂, lgDum2 inst.n k i, vS - v12) ∈
                  compGadgetTaggedEdges inst i := by
                simp only [compGadgetTaggedEdges_eq]
                rw [show (findChainDecompositionData inst.graph).1[i] = c from rfl]
                simp [hac, hBf, hv12_eq, hvS_eq, k, comps]
              obtain ⟨idx, htag, hedge⟩ :=
                exists_idx_of_mem_lowDegTaggedEdges inst (hmem_tag_gad _ ht_mem)
              refine ⟨{idx}, fun idx' h => ?_, fun v hv => ?_, ?_⟩
              · rw [Finset.mem_singleton.mp h]; exact ⟨1, by rw [htag]⟩
              · simp only [hBf, Bool.false_eq_true, ↓reduceIte] at hv
                rcases Finset.mem_insert.mp hv with rfl | hv2
                · left; rw [← hmap_c1]; exact hcov_Iext c₁ hc1S
                · right; rw [Finset.mem_singleton.mp hv2]
                  exact ⟨idx, Finset.mem_singleton_self _, Or.inl (by rw [hedge])⟩
              · rw [Finset.sum_singleton, hedge, hbase, hsh0, add_zero]; linarith
            · have hSeq : S_i = {c₂} := by
                ext u; simp only [Finset.mem_singleton]
                exact ⟨fun hu => by
                  rcases Finset.mem_insert.mp (hS_sub hu) with rfl | hu2
                  · exact absurd hu hc1S
                  · exact Finset.mem_singleton.mp hu2, fun h => h ▸ hc2S⟩
              rw [hSeq] at hvS_eq
              have ht_mem : (.gadget i 0, lgOrig inst.n k c₁, lgDum1 inst.n k i, vS - v12) ∈
                  compGadgetTaggedEdges inst i := by
                simp only [compGadgetTaggedEdges_eq]
                rw [show (findChainDecompositionData inst.graph).1[i] = c from rfl]
                simp [hac, hBf, hv12_eq, hvS_eq, k, comps]
              obtain ⟨idx, htag, hedge⟩ :=
                exists_idx_of_mem_lowDegTaggedEdges inst (hmem_tag_gad _ ht_mem)
              refine ⟨{idx}, fun idx' h => ?_, fun v hv => ?_, ?_⟩
              · rw [Finset.mem_singleton.mp h]; exact ⟨0, by rw [htag]⟩
              · simp only [hBf, Bool.false_eq_true, ↓reduceIte] at hv
                rcases Finset.mem_insert.mp hv with rfl | hv2
                · right; exact ⟨idx, Finset.mem_singleton_self _, Or.inl (by rw [hedge])⟩
                · left; rw [Finset.mem_singleton.mp hv2, ← hmap_c2]; exact hcov_Iext c₂ hc2S
              · rw [Finset.sum_singleton, hedge, hbase, hsh0, add_zero]; linarith
            · have hSeq : S_i = ∅ := by
                ext u; simp only [Finset.notMem_empty, iff_false]
                intro hu
                rcases Finset.mem_insert.mp (hS_sub hu) with rfl | hu2
                · exact hc1S hu
                · exact hc2S (Finset.mem_singleton.mp hu2 ▸ hu)
              rw [hSeq] at hvS_eq
              have ht_mem : (.gadget i 2, lgOrig inst.n k c₁, lgOrig inst.n k c₂, vS - v12) ∈
                  compGadgetTaggedEdges inst i := by
                simp only [compGadgetTaggedEdges_eq]
                rw [show (findChainDecompositionData inst.graph).1[i] = c from rfl]
                simp [hac, hBf, hv12_eq, hvS_eq, k, comps]
              obtain ⟨idx, htag, hedge⟩ :=
                exists_idx_of_mem_lowDegTaggedEdges inst (hmem_tag_gad _ ht_mem)
              refine ⟨{idx}, fun idx' h => ?_, fun v hv => Or.inr ?_, ?_⟩
              · rw [Finset.mem_singleton.mp h]; exact ⟨2, by rw [htag]⟩
              · simp only [hBf, Bool.false_eq_true, ↓reduceIte] at hv
                rcases Finset.mem_insert.mp hv with rfl | hv2
                · exact ⟨idx, Finset.mem_singleton_self _, Or.inl (by rw [hedge])⟩
                · rw [Finset.mem_singleton.mp hv2]
                  exact ⟨idx, Finset.mem_singleton_self _, Or.inr (by rw [hedge])⟩
              · rw [Finset.sum_singleton, hedge, hbase, hsh0, add_zero]; linarith
  -- Choose `G_i` for each `i : Fin k` and take `I := I_ext ∪ ⋃ i, G_i`:
  choose G hG_tag hG_cov hG_cost using hcomp_gad
  let I : Finset (Fin M.edges.length) := I_ext ∪ (Finset.univ : Finset (Fin k)).biUnion G
  have hpw_G : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)) : Set _) G := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro idx h1 h2
    obtain ⟨k1, ht1⟩ := hG_tag i idx h1
    obtain ⟨k2, ht2⟩ := hG_tag j idx h2
    rw [ht1] at ht2; cases ht2; exact hij rfl
  have hdisj_extG : Disjoint I_ext ((Finset.univ : Finset (Fin k)).biUnion G) := by
    rw [Finset.disjoint_biUnion_right]
    intro i _
    rw [Finset.disjoint_left]
    intro idx h1 h2
    obtain ⟨k1, ht1⟩ := hG_tag i idx h2
    have hm1 := (Finset.mem_filter.mp h1).2
    cases hget : lowDegTagAt inst idx with
    | mk tag e =>
      rw [hget] at hm1 ht1; dsimp only at ht1; rw [ht1] at hm1; cases hm1
  refine ⟨I, fun v hv => ?_, ?_⟩
  · -- Coverage of `M.req = lowDegReqVerts inst`:
    change v ∈ lowDegReqVerts inst at hv
    simp only [lowDegReqVerts_eq] at hv
    have hv' : (∃ u, (u ∈ (findChainDecompositionData inst.graph).2 ∧ inst.graph.degree u = 3) ∧
        lgOrig inst.n (findChainDecompositionData inst.graph).1.length u = v) ∨
        ∃ i : Fin (findChainDecompositionData inst.graph).1.length,
          v ∈ match activeCornersList inst (findChainDecompositionData inst.graph).1[i] with
            | [c₁] => {lgOrig inst.n (findChainDecompositionData inst.graph).1.length c₁}
            | [c₁, c₂] =>
              if isCaseBComp inst (findChainDecompositionData inst.graph).1[i] then
                {lgOrig inst.n (findChainDecompositionData inst.graph).1.length c₁}
              else {lgOrig inst.n (findChainDecompositionData inst.graph).1.length c₁,
                    lgOrig inst.n (findChainDecompositionData inst.graph).1.length c₂}
            | _ => (∅ : Finset (Fin (inst.n +
                2 * (findChainDecompositionData inst.graph).1.length))) := by
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · left
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv1
        exact ⟨u, Finset.mem_filter.mp hu, rfl⟩
      · right
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv2
        exact ⟨i, hi⟩
    rcases hv' with ⟨u, ⟨hu_lon, hu_deg3⟩, rfl⟩ | ⟨i, hvi⟩
    · obtain ⟨e, heF_ext, hue⟩ := hF_lon u hu_lon hu_deg3
      have hadj := inst.links_subset_edges e (Finset.mem_filter.mp (hF_ext_sub heF_ext)).1
      have hex_ord : ∃ a b : Fin inst.n, a.1 < b.1 ∧ s(a, b) = e := by
        revert heF_ext hue hadj
        refine Sym2.ind (fun p q _ _ hadj => ?_) e
        have hne : p.1 ≠ q.1 := fun h => inst.graph.ne_of_adj hadj (Fin.ext h)
        rcases lt_or_gt_of_ne hne with h | h
        · exact ⟨p, q, h, rfl⟩
        · exact ⟨q, p, h, Sym2.eq_swap⟩
      obtain ⟨a, b, hab, rfl⟩ := hex_ord
      have hmem_tag : (.ext a b, lgMapVert inst a, lgMapVert inst b,
          (inst.cost s(a, b) : ℤ) + lgVertShift inst a + lgVertShift inst b) ∈
          lowDegTaggedEdges inst :=
        List.mem_append_left _ (List.mem_map.mpr ⟨(a, b),
          (mem_extLinksOrderedList_iff inst a b).mpr ⟨hab, hF_ext_sub heF_ext⟩, rfl⟩)
      obtain ⟨idx, htag, hedge⟩ := exists_idx_of_mem_lowDegTaggedEdges inst hmem_tag
      refine ⟨idx, Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [htag]; exact decide_eq_true heF_ext⟩), ?_⟩
      rw [hedge, ← lgMapVert_eq_orig_of_lonely inst hu_lon]
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases hG_cov i v hvi with ⟨idx, hidx, hve⟩ | ⟨idx, hidx, hve⟩
      · exact ⟨idx, Finset.mem_union_left _ hidx, hve⟩
      · exact ⟨idx, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hidx⟩),
          hve⟩
  · -- Exact cost identity on `I_ext` + sum over `i : Fin k`!
    simp only [multiNEdgeCoverCost_eq_sum]
    rw [Finset.sum_union hdisj_extG, Finset.sum_biUnion hpw_G]
    -- Compute `∑ idx ∈ I_ext, (M.edges[idx]).2.2`:
    have hIext_sum : (∑ idx ∈ I_ext, (M.edges[idx]).2.2) =
        (coverCost inst F_ext : ℤ) +
          ∑ i : Fin k, ∑ u ∈ extCoveredCorners inst comps[i] F_ext, lgVertShift inst u := by
      rw [← extShiftSum_eq inst F_ext hF_ext_sub]
      unfold coverCost
      rw [Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_bij
        (fun idx hidx =>
          match lowDegTagAt inst idx with
          | (.ext u v, _) => s(u, v)
          | (.gadget _ _, _) => s(⟨0, by have := inst.hd; omega⟩, ⟨0, by have := inst.hd; omega⟩))
        ?_ ?_ ?_ ?_
      · intro idx hidx
        have hf := (Finset.mem_filter.mp hidx).2
        cases hget : lowDegTagAt inst idx with
        | mk tag e =>
          cases tag with
          | ext u v => simp only [hget, decide_eq_true_eq] at hf ⊢; exact hf
          | gadget _ _ => simp only [hget] at hf; cases hf
      · intro idx₁ h1 idx₂ h2 heq
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        have hlt_ext : ∀ idx : Fin M.edges.length,
            (∀ u v e, lowDegTagAt inst idx =
              (.ext u v, e) → ∃ hlt : idx.1 < (extLinksOrderedList inst).length,
                (extLinksOrderedList inst)[idx.1]'hlt = (u, v)) := by
          intro idx u v e hget
          by_cases hlt : idx.1 < (extLinksOrderedList inst).length
          · refine ⟨hlt, ?_⟩
            simp only [lowDegTagAt_eq, lowDegTaggedEdges_eq] at hget
            rw [List.getElem_append_left (by simpa using hlt), List.getElem_map] at hget
            cases hget; rfl
          · exfalso
            simp only [lowDegTagAt_eq, lowDegTaggedEdges_eq] at hget
            rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hlt)] at hget
            have hmem_r : (LowDegEdgeTag.ext u v, e) ∈
                (List.finRange k).flatMap (compGadgetTaggedEdges inst) := hget ▸ List.getElem_mem _
            obtain ⟨ci, _, hci⟩ := List.mem_flatMap.mp hmem_r
            obtain ⟨_, htag⟩ := compGadgetTaggedEdges_nodup_tag inst ci _ hci
            cases htag
        cases hg1 : lowDegTagAt inst idx₁ with
        | mk tag1 e1 =>
          cases tag1 with
          | gadget _ _ => simp only [hg1] at h1'; cases h1'
          | ext u1 v1 =>
            cases hg2 : lowDegTagAt inst idx₂ with
            | mk tag2 e2 =>
              cases tag2 with
              | gadget _ _ => simp only [hg2] at h2'; cases h2'
              | ext u2 v2 =>
                simp only [hg1, hg2] at heq
                obtain ⟨hlt1, hp1⟩ := hlt_ext idx₁ u1 v1 e1 hg1
                obtain ⟨hlt2, hp2⟩ := hlt_ext idx₂ u2 v2 e2 hg2
                have hu1v1 :=
                  ((mem_extLinksOrderedList_iff inst u1 v1).mp (hp1 ▸ List.getElem_mem hlt1)).1
                have hu2v2 :=
                  ((mem_extLinksOrderedList_iff inst u2 v2).mp (hp2 ▸ List.getElem_mem hlt2)).1
                rw [Sym2.eq_iff] at heq
                have hpeq : (u1, v1) = (u2, v2) := by
                  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rfl
                  · omega
                have hnd := nodup_extLinksOrderedList inst
                exact Fin.ext
                  ((List.Nodup.getElem_inj_iff hnd).mp (hp1.trans (hpeq.trans hp2.symm)))
      · intro e heF_ext
        have hadj := inst.links_subset_edges e (Finset.mem_filter.mp (hF_ext_sub heF_ext)).1
        have hex_ord : ∃ a b : Fin inst.n, a.1 < b.1 ∧ s(a, b) = e := by
          revert heF_ext hadj
          refine Sym2.ind (fun p q _ hadj => ?_) e
          have hne : p.1 ≠ q.1 := fun h => inst.graph.ne_of_adj hadj (Fin.ext h)
          rcases lt_or_gt_of_ne hne with h | h
          · exact ⟨p, q, h, rfl⟩
          · exact ⟨q, p, h, Sym2.eq_swap⟩
        obtain ⟨a, b, hab, rfl⟩ := hex_ord
        have hmem_tag : (.ext a b, lgMapVert inst a, lgMapVert inst b,
            (inst.cost s(a, b) : ℤ) + lgVertShift inst a + lgVertShift inst b) ∈
            lowDegTaggedEdges inst :=
          List.mem_append_left _ (List.mem_map.mpr ⟨(a, b),
            (mem_extLinksOrderedList_iff inst a b).mpr ⟨hab, hF_ext_sub heF_ext⟩, rfl⟩)
        obtain ⟨idx, htag, _⟩ := exists_idx_of_mem_lowDegTaggedEdges inst hmem_tag
        exact ⟨idx, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [htag]; exact decide_eq_true heF_ext⟩, by simp [htag]⟩
      · intro idx hidx
        have hf := (Finset.mem_filter.mp hidx).2
        cases hget : lowDegTagAt inst idx with
        | mk tag e =>
          cases tag with
          | gadget _ _ => simp only [hget] at hf; cases hf
          | ext u v =>
            have hedge := (lowDegTagAt_ext_spec inst idx u v e hget).2.2
            change ((lowDegMultiEdgeCoverInst inst).edges[idx]).2.2 = _
            rw [hedge]
            simp only [Sym2.lift_mk]; ring
    rw [hIext_sum, coverCost_decomp inst hF_sub, Nat.cast_add, Nat.cast_sum]
    have hsum_le :
        ∑ i : Fin k, ((∑ idx ∈ G i, (M.edges[idx]).2.2) + compBaseline inst comps[i] +
          ∑ u ∈ extCoveredCorners inst comps[i] F_ext, lgVertShift inst u) ≤
        ∑ i : Fin k, (coverCost inst (F ∩ internalLinks inst comps[i]) : ℤ) :=
      Finset.sum_le_sum fun i _ => hG_cost i
    simp only [Finset.sum_add_distrib] at hsum_le
    linarith

private lemma backward_lowDeg_comp_caseA (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj]
    {I : Finset (Fin (lowDegMultiEdgeCoverInst inst).edges.length)}
    (hI : IsMultiNEdgeCover (lowDegMultiEdgeCoverInst inst) I)
    (i : Fin (findChainDecompositionData inst.graph).1.length)
    (c₁ c₂ : Fin inst.n) (F12 : Finset (Sym2 (Fin inst.n)))
    (hac : activeCornersList inst (findChainDecompositionData inst.graph).1[i] = [c₁, c₂])
    (hB : ¬ isCaseBComp inst (findChainDecompositionData inst.graph).1[i] = true)
    (hF12 : optLocalCover inst (findChainDecompositionData inst.graph).1[i] {c₁, c₂} = some F12)
    (hgad_nn : ∀ idx ∈ lowDegGadIdx inst I i,
      0 ≤ ((lowDegMultiEdgeCoverInst inst).edges[idx]).2.2)
    (htouch_split : ∀ (u : Fin inst.n),
      u ∈ (findChainDecompositionData inst.graph).1[i].verts → ∀ idx ∈ I,
      lgOrig inst.n (findChainDecompositionData inst.graph).1.length u =
          ((lowDegMultiEdgeCoverInst inst).edges[idx]).1 ∨
      lgOrig inst.n (findChainDecompositionData inst.graph).1.length u =
          ((lowDegMultiEdgeCoverInst inst).edges[idx]).2.1 →
      idx ∈ lowDegExtIdx inst I ∨ idx ∈ lowDegGadIdx inst I i)
    (hmap_pre : ∀ (u w : Fin inst.n),
      u ∈ (findChainDecompositionData inst.graph).1[i].verts →
      lgMapVert inst w = lgOrig inst.n (findChainDecompositionData inst.graph).1.length u →
      w ∈ (findChainDecompositionData inst.graph).1[i].verts ∧
        (w = u ∨ (isCaseBComp inst (findChainDecompositionData inst.graph).1[i] = true ∧
          ∃ a₁ a₂, activeCornersList inst (findChainDecompositionData inst.graph).1[i] = [a₁, a₂] ∧
            u = a₁ ∧ w = a₂))) :
    ∃ F_i, optLocalCover inst (findChainDecompositionData inst.graph).1[i]
        (extCoveredCorners inst (findChainDecompositionData inst.graph).1[i]
          (extractExtLinks inst I)) = some F_i ∧
      (coverCost inst F_i : ℤ) ≤
        (∑ idx ∈ lowDegGadIdx inst I i, ((lowDegMultiEdgeCoverInst inst).edges[idx]).2.2) +
          compBaseline inst (findChainDecompositionData inst.graph).1[i] +
          ∑ u ∈ extCoveredCorners inst (findChainDecompositionData inst.graph).1[i]
            (extractExtLinks inst I), lgVertShift inst u := by
  let M := lowDegMultiEdgeCoverInst inst
  let F_ext := extractExtLinks inst I
  let I_ext := lowDegExtIdx inst I
  let I_gad := lowDegGadIdx inst I
  let comps := (findChainDecompositionData inst.graph).1
  let k := comps.length
  have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
  have htag_gad := lowDegTagAt_gad_spec inst
  have hext_touch : ∀ idx ∈ I_ext, ∀ x : Fin inst.n,
      lgOrig inst.n k x = (M.edges[idx]).1 ∨ lgOrig inst.n k x = (M.edges[idx]).2.1 →
      ∃ e ∈ F_ext, ∃ u : Fin inst.n, u ∈ e ∧ lgMapVert inst u = lgOrig inst.n k x :=
    fun idx hidx x hx => lowDegExtIdx_touch_spec inst hidx x hx
  let c := comps[i]
  have hc_mem : c ∈ comps := List.getElem_mem _
  have hc_val : c.IsValid inst.graph := hspec.1 c hc_mem
  let S_i := extCoveredCorners inst c F_ext
  change ∃ F_i, optLocalCover inst c S_i = some F_i ∧
    (coverCost inst F_i : ℤ) ≤
      (∑ idx ∈ I_gad i, (M.edges[idx]).2.2) + compBaseline inst c +
        ∑ u ∈ S_i, lgVertShift inst u
  change activeCornersList inst c = [c₁, c₂] at hac
  change ¬ isCaseBComp inst c = true at hB
  change optLocalCover inst c {c₁, c₂} = some F12 at hF12
  obtain ⟨hc12_ne, hc1_ac, hc2_ac⟩ := activeCornersList_pair_spec inst c hac
  have hac_eq : activeCorners inst c = {c₁, c₂} := by
    rw [← toFinset_activeCornersList, hac]; simp
  have hv12_eq : optLocalCost inst c {c₁, c₂} = some (coverCost inst F12 : ℤ) := by
    simp [optLocalCost_eq, hF12]
  let v12 : ℤ := (coverCost inst F12 : ℤ)
  have hS_sub : S_i ⊆ {c₁, c₂} := by rw [← hac_eq]; exact Finset.filter_subset _ _
  have hBf : isCaseBComp inst c = false := Bool.eq_false_iff.mpr hB
  have hsh0 : ∑ u ∈ S_i, lgVertShift inst u = 0 := Finset.sum_eq_zero fun u hu => by
    rw [lgVertShift_eq_on_comp inst hc_mem (activeCorner_mem_verts inst
      (Finset.mem_filter.mp hu).1), hBf]; rfl
  have hbase : compBaseline inst c = v12 := by
    simp only [compBaseline_eq]; simp [hac, hBf, hv12_eq]; rfl
  have hnn : 0 ≤ ∑ idx ∈ I_gad i, (M.edges[idx]).2.2 := Finset.sum_nonneg hgad_nn
  have hc1_req : lgOrig inst.n k c₁ ∈ M.req := by
    change lgOrig inst.n k c₁ ∈ lowDegReqVerts inst
    simp only [lowDegReqVerts_eq]
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inr ⟨i, by
      rw [show (findChainDecompositionData inst.graph).1[i] = c from rfl, hac]
      simp [hBf, k, comps]⟩
  have hc2_req : lgOrig inst.n k c₂ ∈ M.req := by
    change lgOrig inst.n k c₂ ∈ lowDegReqVerts inst
    simp only [lowDegReqVerts_eq]
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inr ⟨i, by
      rw [show (findChainDecompositionData inst.graph).1[i] = c from rfl, hac]
      simp [hBf, k, comps]⟩
  have hgad_touch_c1 : ∀ idx ∈ I_gad i,
      lgOrig inst.n k c₁ = (M.edges[idx]).1 ∨ lgOrig inst.n k c₁ = (M.edges[idx]).2.1 →
      (∃ v2, optLocalCost inst c {c₂} = some v2 ∧ (M.edges[idx]).2.2 = v2 - v12) ∨
      (∃ v0, optLocalCost inst c ∅ = some v0 ∧ (M.edges[idx]).2.2 = v0 - v12) :=
    fun _ hidx htc => lowDegGadTouch_caseA_c1 inst i hac hBf hv12_eq hidx htc
  have hgad_touch_c2 : ∀ idx ∈ I_gad i,
      lgOrig inst.n k c₂ = (M.edges[idx]).1 ∨ lgOrig inst.n k c₂ = (M.edges[idx]).2.1 →
      (∃ v1, optLocalCost inst c {c₁} = some v1 ∧ (M.edges[idx]).2.2 = v1 - v12) ∨
      (∃ v0, optLocalCost inst c ∅ = some v0 ∧ (M.edges[idx]).2.2 = v0 - v12) :=
    fun _ hidx htc => lowDegGadTouch_caseA_c2 inst i hac hBf hv12_eq hidx htc
  by_cases hc1S : c₁ ∈ S_i <;> by_cases hc2S : c₂ ∈ S_i
  · have hSeq : S_i = {c₁, c₂} := Finset.Subset.antisymm hS_sub
      (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx <;>
        [exact hc1S; exact Finset.mem_singleton.mp hx ▸ hc2S])
    refine ⟨F12, by rw [hSeq, hF12], ?_⟩
    rw [hbase, hsh0, add_zero]; linarith
  · have hSeq : S_i = {c₁} := by
      ext u; simp only [Finset.mem_singleton]
      exact ⟨fun hu => by
        rcases Finset.mem_insert.mp (hS_sub hu) with rfl | hu2
        · rfl
        · exact absurd (Finset.mem_singleton.mp hu2 ▸ hu) hc2S, fun h => h ▸ hc1S⟩
    obtain ⟨idx, hidxI, htc2⟩ := hI (lgOrig inst.n k c₂) hc2_req
    rcases htouch_split c₂ (activeCorner_mem_verts inst hc2_ac) idx hidxI htc2 with
      hext_i | hgad_i
    · exfalso
      obtain ⟨e, heF, w, hwe, hmw⟩ := hext_touch idx hext_i c₂ htc2
      obtain ⟨_, rfl | ⟨hB', _⟩⟩ := hmap_pre c₂ w (activeCorner_mem_verts inst hc2_ac) hmw
      · exact hc2S (Finset.mem_filter.mpr ⟨hc2_ac, e, heF, hwe⟩)
      · rw [hBf] at hB'; cases hB'
    · have hle_sum : (M.edges[idx]).2.2 ≤ ∑ j ∈ I_gad i, (M.edges[j]).2.2 :=
        Finset.single_le_sum hgad_nn hgad_i
      rcases hgad_touch_c2 idx hgad_i htc2 with ⟨v1, h1, hew⟩ | ⟨v0, h0, hew⟩
      · obtain ⟨F1, hF1, hF1c⟩ := (optLocalCost_some_iff inst hc_val {c₁} v1).mp h1
        refine ⟨F1, by rw [hSeq, hF1], ?_⟩
        rw [hbase, hsh0, add_zero]; linarith
      · obtain ⟨v1, h1, hv1_le⟩ :=
          optLocalCost_mono_some inst hc_val (Finset.empty_subset {c₁}) h0
        obtain ⟨F1, hF1, hF1c⟩ := (optLocalCost_some_iff inst hc_val {c₁} v1).mp h1
        refine ⟨F1, by rw [hSeq, hF1], ?_⟩
        rw [hbase, hsh0, add_zero]; linarith
  · have hSeq : S_i = {c₂} := by
      ext u; simp only [Finset.mem_singleton]
      exact ⟨fun hu => by
        rcases Finset.mem_insert.mp (hS_sub hu) with rfl | hu2
        · exact absurd hu hc1S
        · exact Finset.mem_singleton.mp hu2, fun h => h ▸ hc2S⟩
    obtain ⟨idx, hidxI, htc1⟩ := hI (lgOrig inst.n k c₁) hc1_req
    rcases htouch_split c₁ (activeCorner_mem_verts inst hc1_ac) idx hidxI htc1 with
      hext_i | hgad_i
    · exfalso
      obtain ⟨e, heF, w, hwe, hmw⟩ := hext_touch idx hext_i c₁ htc1
      obtain ⟨_, rfl | ⟨hB', _⟩⟩ := hmap_pre c₁ w (activeCorner_mem_verts inst hc1_ac) hmw
      · exact hc1S (Finset.mem_filter.mpr ⟨hc1_ac, e, heF, hwe⟩)
      · rw [hBf] at hB'; cases hB'
    · have hle_sum : (M.edges[idx]).2.2 ≤ ∑ j ∈ I_gad i, (M.edges[j]).2.2 :=
        Finset.single_le_sum hgad_nn hgad_i
      rcases hgad_touch_c1 idx hgad_i htc1 with ⟨v2, h2, hew⟩ | ⟨v0, h0, hew⟩
      · obtain ⟨F2, hF2, hF2c⟩ := (optLocalCost_some_iff inst hc_val {c₂} v2).mp h2
        refine ⟨F2, by rw [hSeq, hF2], ?_⟩
        rw [hbase, hsh0, add_zero]; linarith
      · obtain ⟨v2, h2, hv2_le⟩ :=
          optLocalCost_mono_some inst hc_val (Finset.empty_subset {c₂}) h0
        obtain ⟨F2, hF2, hF2c⟩ := (optLocalCost_some_iff inst hc_val {c₂} v2).mp h2
        refine ⟨F2, by rw [hSeq, hF2], ?_⟩
        rw [hbase, hsh0, add_zero]; linarith
  · have hSeq : S_i = ∅ := by
      ext u; simp only [Finset.notMem_empty, iff_false]
      intro hu
      rcases Finset.mem_insert.mp (hS_sub hu) with rfl | hu2
      · exact hc1S hu
      · exact hc2S (Finset.mem_singleton.mp hu2 ▸ hu)
    obtain ⟨idx1, hidx1I, htc1⟩ := hI (lgOrig inst.n k c₁) hc1_req
    obtain ⟨idx2, hidx2I, htc2⟩ := hI (lgOrig inst.n k c₂) hc2_req
    have hgad1 : idx1 ∈ I_gad i := by
      rcases htouch_split c₁ (activeCorner_mem_verts inst hc1_ac) idx1 hidx1I htc1 with
        hext_i | h
      · exfalso
        obtain ⟨e, heF, w, hwe, hmw⟩ := hext_touch idx1 hext_i c₁ htc1
        obtain ⟨_, rfl | ⟨hB', _⟩⟩ :=
          hmap_pre c₁ w (activeCorner_mem_verts inst hc1_ac) hmw
        · exact hc1S (Finset.mem_filter.mpr ⟨hc1_ac, e, heF, hwe⟩)
        · rw [hBf] at hB'; cases hB'
      · exact h
    have hgad2 : idx2 ∈ I_gad i := by
      rcases htouch_split c₂ (activeCorner_mem_verts inst hc2_ac) idx2 hidx2I htc2 with
        hext_i | h
      · exfalso
        obtain ⟨e, heF, w, hwe, hmw⟩ := hext_touch idx2 hext_i c₂ htc2
        obtain ⟨_, rfl | ⟨hB', _⟩⟩ :=
          hmap_pre c₂ w (activeCorner_mem_verts inst hc2_ac) hmw
        · exact hc2S (Finset.mem_filter.mpr ⟨hc2_ac, e, heF, hwe⟩)
        · rw [hBf] at hB'; cases hB'
      · exact h
    rcases hgad_touch_c1 idx1 hgad1 htc1 with ⟨v2, h2, hew1⟩ | ⟨v0, h0, hew1⟩
    · rcases hgad_touch_c2 idx2 hgad2 htc2 with ⟨v1, h1, hew2⟩ | ⟨v0, h0, hew2⟩
      · -- Both `v1, v2` exist and Case B fails, so `v0` exists with `v0 + v12 ≤ v1 + v2`:
        have hBf_un := hBf; simp only [isCaseBComp_eq] at hBf_un
        simp only [hac, hv12_eq, h1, h2] at hBf_un
        cases h0 : optLocalCost inst c ∅ with
        | none => simp [h0] at hBf_un
        | some v0 =>
          simp only [h0, decide_eq_false_iff_not, not_lt] at hBf_un
          obtain ⟨F0, hF0, hF0c⟩ := (optLocalCost_some_iff inst hc_val ∅ v0).mp h0
          refine ⟨F0, by rw [hSeq, hF0], ?_⟩
          by_cases h12 : idx1 = idx2
          · subst h12
            have hf := (Finset.mem_filter.mp hgad1).2
            cases hget : lowDegTagAt inst idx1 with
            | mk tag ed =>
              cases tag with
              | ext _ _ => simp only [hget] at hf; cases hf
              | gadget ci kind =>
                simp only [hget, decide_eq_true_eq] at hf; subst hf
                obtain ⟨hmem_g, hedge⟩ := htag_gad idx1 ci kind ed hget
                simp only [compGadgetTaggedEdges_eq] at hmem_g
                have hci_c : (findChainDecompositionData inst.graph).1[ci] = c := rfl
                rw [hci_c] at hmem_g
                simp only [hac, hBf, Bool.false_eq_true, ↓reduceIte, hv12_eq,
                  h1, h2, h0, List.mem_append, List.mem_cons, List.not_mem_nil,
                  or_false] at hmem_g
                rcases hmem_g with (h' | h') | h'
                · cases h'; rw [hedge] at htc2
                  rcases htc2 with h'' | h''
                  · exact absurd
                      (Fin.ext (by simpa [lgOrig_eq] using congrArg Fin.val h'')).symm
                      hc12_ne
                  · have := congrArg Fin.val h''
                    simp only [lgOrig_eq, lgDum1_eq] at this; omega
                · cases h'; rw [hedge] at htc1
                  rcases htc1 with h'' | h''
                  · exact absurd
                      (Fin.ext (by simpa [lgOrig_eq] using congrArg Fin.val h'')) hc12_ne
                  · have := congrArg Fin.val h''
                    simp only [lgOrig_eq, lgDum2_eq] at this; omega
                · cases h'
                  have hle1 : (M.edges[idx1]).2.2 ≤ ∑ j ∈ I_gad ci, (M.edges[j]).2.2 :=
                    Finset.single_le_sum hgad_nn hgad1
                  rw [hedge] at hle1
                  rw [hbase, hsh0, add_zero]; linarith
          · have hsum2 : (M.edges[idx1]).2.2 + (M.edges[idx2]).2.2 ≤
                ∑ j ∈ I_gad i, (M.edges[j]).2.2 := by
              have hsub2 : ({idx1, idx2} : Finset _) ⊆ I_gad i := by
                intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx <;>
                  [exact hgad1; exact Finset.mem_singleton.mp hx ▸ hgad2]
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub2
                (fun j hj _ => hgad_nn j hj)
              rwa [Finset.sum_pair h12] at hle
            rw [hbase, hsh0, add_zero]; linarith
      · obtain ⟨F0, hF0, hF0c⟩ := (optLocalCost_some_iff inst hc_val ∅ v0).mp h0
        refine ⟨F0, by rw [hSeq, hF0], ?_⟩
        have hle := Finset.single_le_sum hgad_nn hgad2
        rw [hbase, hsh0, add_zero]; linarith
    · obtain ⟨F0, hF0, hF0c⟩ := (optLocalCost_some_iff inst hc_val ∅ v0).mp h0
      refine ⟨F0, by rw [hSeq, hF0], ?_⟩
      have hle := Finset.single_le_sum hgad_nn hgad1
      rw [hbase, hsh0, add_zero]; linarith

private lemma backward_lowDeg_comp (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj]
    (hdeg2 : ∀ comp ∈ (findChainDecompositionData inst.graph).1,
      componentDegree inst.graph comp.verts ≤ 2)
    (hall_some : ((findChainDecompositionData inst.graph).1.all fun c =>
      (optLocalCover inst c (activeCorners inst c)).isSome) = true)
    {I : Finset (Fin (lowDegMultiEdgeCoverInst inst).edges.length)}
    (hI : IsMultiNEdgeCover (lowDegMultiEdgeCoverInst inst) I)
    (i : Fin (findChainDecompositionData inst.graph).1.length) :
    ∃ F_i, optLocalCover inst (findChainDecompositionData inst.graph).1[i]
        (extCoveredCorners inst (findChainDecompositionData inst.graph).1[i]
          (extractExtLinks inst I)) = some F_i ∧
      (coverCost inst F_i : ℤ) ≤
        (∑ idx ∈ lowDegGadIdx inst I i, ((lowDegMultiEdgeCoverInst inst).edges[idx]).2.2) +
          compBaseline inst (findChainDecompositionData inst.graph).1[i] +
          ∑ u ∈ extCoveredCorners inst (findChainDecompositionData inst.graph).1[i]
            (extractExtLinks inst I), lgVertShift inst u := by
  have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
  let comps := (findChainDecompositionData inst.graph).1
  let k := comps.length
  let M := lowDegMultiEdgeCoverInst inst
  let F_ext := extractExtLinks inst I
  let I_ext := lowDegExtIdx inst I
  let I_gad := lowDegGadIdx inst I
  have htag_ext := lowDegTagAt_ext_spec inst
  have htag_gad := lowDegTagAt_gad_spec inst
  have hext_touch : ∀ idx ∈ I_ext, ∀ x : Fin inst.n,
      lgOrig inst.n k x = (M.edges[idx]).1 ∨ lgOrig inst.n k x = (M.edges[idx]).2.1 →
      ∃ e ∈ F_ext, ∃ u : Fin inst.n, u ∈ e ∧ lgMapVert inst u = lgOrig inst.n k x :=
    fun idx hidx x hx => lowDegExtIdx_touch_spec inst hidx x hx
  let c := comps[i]
  have hc_mem : c ∈ comps := List.getElem_mem _
  have hc_val : c.IsValid inst.graph := hspec.1 c hc_mem
  have hlen2 : (activeCornersList inst c).length ≤ 2 :=
    activeCornersList_length_le_two inst hc_val (hdeg2 c hc_mem)
  let S_i := extCoveredCorners inst c F_ext
  change ∃ F_i, optLocalCover inst c S_i = some F_i ∧
    (coverCost inst F_i : ℤ) ≤
      (∑ idx ∈ I_gad i, (M.edges[idx]).2.2) + compBaseline inst c +
        ∑ u ∈ S_i, lgVertShift inst u
  have hall_c : (optLocalCover inst c (activeCorners inst c)).isSome = true :=
    List.all_eq_true.mp hall_some c hc_mem
  -- Every edge in `I_gad i` has weight `≥ 0`:
  have hgad_nn : ∀ idx ∈ I_gad i, 0 ≤ (M.edges[idx]).2.2 := by
    intro idx hidx
    have hf := (Finset.mem_filter.mp hidx).2
    cases hget : lowDegTagAt inst idx with
    | mk tag ed =>
      cases tag with
      | ext _ _ => simp only [hget] at hf; cases hf
      | gadget ci kind =>
        simp only [hget, decide_eq_true_eq] at hf; subst hf
        obtain ⟨hmem_g, hedge⟩ := htag_gad idx ci kind ed hget
        rw [hedge]
        exact (compGadgetTaggedEdges_nonneg_and_endpoints inst hc_val _ hmem_g).1
  -- Any `idx ∈ I` touching `lgOrig inst.n k u` (`u ∈ c.verts`) lies in `I_ext` or `I_gad i`:
  have htouch_split : ∀ (u : Fin inst.n), u ∈ c.verts → ∀ idx ∈ I,
      lgOrig inst.n k u = (M.edges[idx]).1 ∨ lgOrig inst.n k u = (M.edges[idx]).2.1 →
      idx ∈ I_ext ∨ idx ∈ I_gad i := by
    intro u huc idx hidxI htu
    cases hget : lowDegTagAt inst idx with
    | mk tag ed =>
      cases tag with
      | ext _ _ => exact Or.inl (Finset.mem_filter.mpr ⟨hidxI, by simp [hget]⟩)
      | gadget ci kind =>
        right
        obtain ⟨hmem_g, hedge⟩ := htag_gad idx ci kind ed hget
        rw [hedge] at htu
        have hu_ci : u ∈ activeCorners inst comps[ci] :=
          (compGadgetTaggedEdges_nonneg_and_endpoints inst (hspec.1 _ (List.getElem_mem _))
            _ hmem_g).2 u htu
        have hceq : comps[ci] = comps[i] :=
          activeCorner_unique_comp inst (List.getElem_mem _) hc_mem
            (activeCorner_mem_verts inst hu_ci) huc
        have hci_eq : ci = i := by
          by_contra hne
          have hdisj : Disjoint comps[ci].verts comps[i].verts := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · exact List.pairwise_iff_getElem.mp hspec.2.1 ci.1 i.1 ci.2 i.2 hlt
            · exact (List.pairwise_iff_getElem.mp hspec.2.1 i.1 ci.1 i.2 ci.2 hgt).symm
          exact Finset.disjoint_left.mp hdisj (activeCorner_mem_verts inst hu_ci) huc
        exact Finset.mem_filter.mpr ⟨hidxI, by simp [hget, hci_eq]⟩
  -- Helper: if `lgMapVert inst w = lgOrig inst.n k u` with `u ∈ c.verts`, then `w ∈ c.verts`!
  have hmap_pre : ∀ (u w : Fin inst.n), u ∈ c.verts →
      lgMapVert inst w = lgOrig inst.n k u → w ∈ c.verts ∧
      (w = u ∨ (isCaseBComp inst c = true ∧
        ∃ c₁ c₂, activeCornersList inst c = [c₁, c₂] ∧ u = c₁ ∧ w = c₂)) := by
    intro u w huc hmw
    have horig_inj : ∀ a b : Fin inst.n, lgOrig inst.n k a = lgOrig inst.n k b → a = b :=
      fun a b h => Fin.ext (by simpa [lgOrig_eq] using congrArg Fin.val h)
    rcases lgMapVert_eq_caseB_or_orig inst w with h | ⟨c', hc', c₁, c₂, hB, hac', hw2, hmap⟩
    · have heq := horig_inj w u (h.symm.trans hmw)
      exact ⟨heq ▸ huc, Or.inl heq⟩
    · have heq := horig_inj c₁ u (hmap.symm.trans hmw)
      subst heq
      have hc1_v : c₁ ∈ c'.verts := activeCorner_mem_verts inst
        ((mem_activeCornersList_iff inst c' c₁).mp (by rw [hac']; simp))
      have hce : c' = c := activeCorner_unique_comp inst hc' hc_mem hc1_v huc
      subst hce
      have hc2_v : w ∈ c.verts := hw2 ▸ activeCorner_mem_verts inst
        ((mem_activeCornersList_iff inst c c₂).mp (by rw [hac']; simp))
      exact ⟨hc2_v, Or.inr ⟨hB, c₁, c₂, hac', rfl, hw2⟩⟩
  cases hac : activeCornersList inst c with
  | nil =>
    have hS_emp : S_i = ∅ := by
      ext u; simp only [S_i, extCoveredCorners_eq, Finset.mem_filter, Finset.notMem_empty,
        iff_false, not_and]
      intro hu; have := (mem_activeCornersList_iff inst c u).mpr hu; rw [hac] at this; cases this
    have hac_emp : activeCorners inst c = ∅ := by
      rw [← toFinset_activeCornersList, hac]; rfl
    rw [hac_emp] at hall_c
    obtain ⟨F0, hF0⟩ := Option.isSome_iff_exists.mp hall_c
    refine ⟨F0, by rw [hS_emp, hF0], ?_⟩
    have hnn : 0 ≤ ∑ idx ∈ I_gad i, (M.edges[idx]).2.2 := Finset.sum_nonneg hgad_nn
    simp only [hS_emp, Finset.sum_empty, add_zero, compBaseline_eq, hac, optLocalCost_eq, hF0,
      Option.map_some, Option.getD_some]
    linarith
  | cons c₁ tl =>
    cases tl with
    | nil =>
      have hc1_ac : c₁ ∈ activeCorners inst c :=
        (mem_activeCornersList_iff inst c c₁).mp (by rw [hac]; simp)
      have hac_eq : activeCorners inst c = {c₁} := by
        rw [← toFinset_activeCornersList, hac]; simp
      rw [hac_eq] at hall_c
      obtain ⟨F1, hF1⟩ := Option.isSome_iff_exists.mp hall_c
      have hv1_eq : optLocalCost inst c {c₁} = some (coverCost inst F1 : ℤ) := by
        simp [optLocalCost_eq, hF1]
      have hnotB : isCaseBComp inst c = false := by rw [isCaseBComp_eq]; simp [hac]
      have hS_sub : S_i ⊆ {c₁} := by rw [← hac_eq]; exact Finset.filter_subset _ _
      have hsh0 : ∑ u ∈ S_i, lgVertShift inst u = 0 := Finset.sum_eq_zero fun u hu => by
        rw [lgVertShift_eq_on_comp inst hc_mem (activeCorner_mem_verts inst
          (Finset.mem_filter.mp hu).1), hnotB]; rfl
      by_cases hc1S : c₁ ∈ S_i
      · have hSeq : S_i = {c₁} :=
          Finset.Subset.antisymm hS_sub (Finset.singleton_subset_iff.mpr hc1S)
        refine ⟨F1, by rw [hSeq, hF1], ?_⟩
        have hnn : 0 ≤ ∑ idx ∈ I_gad i, (M.edges[idx]).2.2 := Finset.sum_nonneg hgad_nn
        simp only [hsh0, add_zero, compBaseline_eq, hac, hv1_eq, Option.getD_some]
        linarith
      · have hSeq : S_i = ∅ := by
          ext u; simp only [Finset.notMem_empty, iff_false]
          intro hu; exact hc1S (Finset.mem_singleton.mp (hS_sub hu) ▸ hu)
        -- `lgOrig c₁ ∈ M.req`, so some `idx ∈ I` covers `lgOrig c₁`; it CANNOT be in `I_ext`!
        have hc1_req : lgOrig inst.n k c₁ ∈ M.req := by
          change lgOrig inst.n k c₁ ∈ lowDegReqVerts inst
          simp only [lowDegReqVerts_eq]
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact Or.inr ⟨i, by
            rw [show (findChainDecompositionData inst.graph).1[i] = c from rfl, hac]
            simp [k, comps]⟩
        obtain ⟨idx, hidxI, htc1⟩ := hI (lgOrig inst.n k c₁) hc1_req
        rcases htouch_split c₁ (activeCorner_mem_verts inst hc1_ac) idx hidxI htc1 with
          hext_i | hgad_i
        · exfalso
          obtain ⟨e, heF, w, hwe, hmw⟩ := hext_touch idx hext_i c₁ htc1
          obtain ⟨_, rfl | ⟨hB', _⟩⟩ := hmap_pre c₁ w (activeCorner_mem_verts inst hc1_ac) hmw
          · exact hc1S (Finset.mem_filter.mpr ⟨hc1_ac, e, heF, hwe⟩)
          · rw [hnotB] at hB'; cases hB'
        · -- `idx ∈ I_gad i` forces `optLocalCost inst c ∅ = some v0` and weight `v0 - v1`:
          have hf := (Finset.mem_filter.mp hgad_i).2
          cases hget : lowDegTagAt inst idx with
          | mk tag ed =>
            cases tag with
            | ext _ _ => simp only [hget] at hf; cases hf
            | gadget ci kind =>
              simp only [hget, decide_eq_true_eq] at hf; subst hf
              obtain ⟨hmem_g, hedge⟩ := htag_gad idx ci kind ed hget
              simp only [compGadgetTaggedEdges_eq] at hmem_g
              rw [show (findChainDecompositionData inst.graph).1[ci] = c from rfl] at hmem_g
              simp only [hac, hv1_eq] at hmem_g
              cases h0 : optLocalCost inst c ∅ with
              | none => simp only [h0, List.not_mem_nil] at hmem_g
              | some v0 =>
                simp only [h0, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
                cases hmem_g
                obtain ⟨F0, hF0, hF0c⟩ := (optLocalCost_some_iff inst hc_val ∅ v0).mp h0
                refine ⟨F0, by rw [hSeq, hF0], ?_⟩
                have hle_sum : (M.edges[idx]).2.2 ≤ ∑ j ∈ I_gad ci, (M.edges[j]).2.2 :=
                  Finset.single_le_sum hgad_nn hgad_i
                rw [hedge] at hle_sum
                simp only [hsh0, add_zero, compBaseline_eq, hac, hv1_eq, Option.getD_some]
                linarith
    | cons c₂ tl2 =>
      cases tl2 with
      | cons _ _ => rw [hac] at hlen2; simp at hlen2
      | nil =>
        obtain ⟨hc12_ne, hc1_ac, hc2_ac⟩ := activeCornersList_pair_spec inst c hac
        have hac_eq : activeCorners inst c = {c₁, c₂} := by
          rw [← toFinset_activeCornersList, hac]; simp
        rw [hac_eq] at hall_c
        obtain ⟨F12, hF12⟩ := Option.isSome_iff_exists.mp hall_c
        have hv12_eq : optLocalCost inst c {c₁, c₂} = some (coverCost inst F12 : ℤ) := by
          simp [optLocalCost_eq, hF12]
        set v12 : ℤ := (coverCost inst F12 : ℤ)
        have hS_sub : S_i ⊆ {c₁, c₂} := by rw [← hac_eq]; exact Finset.filter_subset _ _
        by_cases hB : isCaseBComp inst c = true
        · -- Case B (`isCaseBComp = true`):
          have hB_un := hB; simp only [isCaseBComp_eq] at hB_un
          simp only [hac, hv12_eq] at hB_un
          cases h1 : optLocalCost inst c {c₁} with
          | none => simp [h1] at hB_un
          | some v1 =>
            cases h2 : optLocalCost inst c {c₂} with
            | none => simp [h1, h2] at hB_un
            | some v2 =>
              obtain ⟨F1, hF1, hF1c⟩ := (optLocalCost_some_iff inst hc_val {c₁} v1).mp h1
              obtain ⟨F2, hF2, hF2c⟩ := (optLocalCost_some_iff inst hc_val {c₂} v2).mp h2
              have hsh_c1 : lgVertShift inst c₁ = v12 - v2 := by
                rw [lgVertShift_eq_on_comp inst hc_mem (activeCorner_mem_verts inst hc1_ac)]
                simp [hB, hac, hv12_eq, h1, h2]
              have hsh_c2 : lgVertShift inst c₂ = v12 - v1 := by
                rw [lgVertShift_eq_on_comp inst hc_mem (activeCorner_mem_verts inst hc2_ac)]
                simp [hB, hac, hv12_eq, h1, h2, hc12_ne.symm]
              have hbase : compBaseline inst c = v1 + v2 - v12 := by
                simp only [compBaseline_eq]; simp [hac, hB, hv12_eq, h1, h2]
              have hnn : 0 ≤ ∑ idx ∈ I_gad i, (M.edges[idx]).2.2 := Finset.sum_nonneg hgad_nn
              by_cases hc1S : c₁ ∈ S_i <;> by_cases hc2S : c₂ ∈ S_i
              · have hSeq : S_i = {c₁, c₂} := Finset.Subset.antisymm hS_sub
                  (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx <;>
                    [exact hc1S; exact Finset.mem_singleton.mp hx ▸ hc2S])
                refine ⟨F12, by rw [hSeq, hF12], ?_⟩
                rw [hbase, hSeq, Finset.sum_pair hc12_ne, hsh_c1, hsh_c2]; linarith
              · have hSeq : S_i = {c₁} := by
                  ext u; simp only [Finset.mem_singleton]
                  exact ⟨fun hu => by
                    rcases Finset.mem_insert.mp (hS_sub hu) with rfl | hu2
                    · rfl
                    · exact absurd (Finset.mem_singleton.mp hu2 ▸ hu) hc2S, fun h => h ▸ hc1S⟩
                refine ⟨F1, by rw [hSeq, hF1], ?_⟩
                rw [hbase, hSeq, Finset.sum_singleton, hsh_c1]; linarith
              · have hSeq : S_i = {c₂} := by
                  ext u; simp only [Finset.mem_singleton]
                  exact ⟨fun hu => by
                    rcases Finset.mem_insert.mp (hS_sub hu) with rfl | hu2
                    · exact absurd hu hc1S
                    · exact Finset.mem_singleton.mp hu2, fun h => h ▸ hc2S⟩
                refine ⟨F2, by rw [hSeq, hF2], ?_⟩
                rw [hbase, hSeq, Finset.sum_singleton, hsh_c2]; linarith
              · have hSeq : S_i = ∅ := by
                  ext u; simp only [Finset.notMem_empty, iff_false]
                  intro hu
                  rcases Finset.mem_insert.mp (hS_sub hu) with rfl | hu2
                  · exact hc1S hu
                  · exact hc2S (Finset.mem_singleton.mp hu2 ▸ hu)
                have hc1_req : lgOrig inst.n k c₁ ∈ M.req := by
                  change lgOrig inst.n k c₁ ∈ lowDegReqVerts inst
                  simp only [lowDegReqVerts_eq]
                  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
                  exact Or.inr ⟨i, by
                    rw [show (findChainDecompositionData inst.graph).1[i] = c from rfl, hac]
                    simp [hB, k, comps]⟩
                obtain ⟨idx, hidxI, htc1⟩ := hI (lgOrig inst.n k c₁) hc1_req
                rcases htouch_split c₁ (activeCorner_mem_verts inst hc1_ac) idx hidxI htc1 with
                  hext_i | hgad_i
                · exfalso
                  obtain ⟨e, heF, w, hwe, hmw⟩ := hext_touch idx hext_i c₁ htc1
                  obtain ⟨_, rfl | ⟨_, a₁, a₂, haca, ha1, rfl⟩⟩ :=
                    hmap_pre c₁ w (activeCorner_mem_verts inst hc1_ac) hmw
                  · exact hc1S (Finset.mem_filter.mpr ⟨hc1_ac, e, heF, hwe⟩)
                  · rw [hac] at haca; cases haca
                    exact hc2S (Finset.mem_filter.mpr ⟨hc2_ac, e, heF, hwe⟩)
                · have hf := (Finset.mem_filter.mp hgad_i).2
                  cases hget : lowDegTagAt inst idx with
                  | mk tag ed =>
                    cases tag with
                    | ext _ _ => simp only [hget] at hf; cases hf
                    | gadget ci kind =>
                      simp only [hget, decide_eq_true_eq] at hf; subst hf
                      obtain ⟨hmem_g, hedge⟩ := htag_gad idx ci kind ed hget
                      simp only [compGadgetTaggedEdges_eq] at hmem_g
                      have hci_c : (findChainDecompositionData inst.graph).1[ci] = c := rfl
                      rw [hci_c] at hmem_g
                      simp only [hac, hB, ↓reduceIte, hv12_eq, h1, h2] at hmem_g
                      cases h0 : optLocalCost inst c ∅ with
                      | none => simp only [h0, List.not_mem_nil] at hmem_g
                      | some v0 =>
                        simp only [h0, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
                        cases hmem_g
                        obtain ⟨F0, hF0, hF0c⟩ := (optLocalCost_some_iff inst hc_val ∅ v0).mp h0
                        refine ⟨F0, by rw [hSeq, hF0], ?_⟩
                        have hle_sum : (M.edges[idx]).2.2 ≤ ∑ j ∈ I_gad ci, (M.edges[j]).2.2 :=
                          Finset.single_le_sum hgad_nn hgad_i
                        rw [hedge] at hle_sum
                        rw [hbase, hSeq, Finset.sum_empty, add_zero]; linarith
        · exact backward_lowDeg_comp_caseA inst hI i c₁ c₂ F12 hac hB hF12
            hgad_nn htouch_split hmap_pre

/-- Backward direction: any valid multigraph `N`-edge cover `I` of `lowDegMultiEdgeCoverInst inst`
decodes via `decodeLowDegCover inst I` to a feasible `4`-obstruction cover of `inst` whose cost is
at most `cost(I) + baseline`. -/
private lemma backward_lowDeg_reduction (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj]
    (hdeg2 : ∀ comp ∈ (findChainDecompositionData inst.graph).1,
      componentDegree inst.graph comp.verts ≤ 2)
    (hall_some : ((findChainDecompositionData inst.graph).1.all fun c =>
      (optLocalCover inst c (activeCorners inst c)).isSome) = true)
    {I : Finset (Fin (lowDegMultiEdgeCoverInst inst).edges.length)}
    (hI : IsMultiNEdgeCover (lowDegMultiEdgeCoverInst inst) I) :
    IsFeasibleObstructionCover inst (decodeLowDegCover inst I) ∧
    (coverCost inst (decodeLowDegCover inst I) : ℤ) ≤
      multiNEdgeCoverCost (lowDegMultiEdgeCoverInst inst) I +
        (∑ i : Fin (findChainDecompositionData inst.graph).1.length,
          compBaseline inst (findChainDecompositionData inst.graph).1[i]) := by
  have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
  let comps := (findChainDecompositionData inst.graph).1
  let k := comps.length
  let M := lowDegMultiEdgeCoverInst inst
  let F_ext := extractExtLinks inst I
  let I_ext := lowDegExtIdx inst I
  let I_gad := lowDegGadIdx inst I
  have htag_ext := lowDegTagAt_ext_spec inst
  have htag_gad := lowDegTagAt_gad_spec inst
  have hF_ext_sub : F_ext ⊆ extLinks inst := by
    intro e he
    obtain ⟨idx, _, hidx⟩ := Finset.mem_biUnion.mp he
    cases hget : lowDegTagAt inst idx with
    | mk tag ed =>
      cases tag with
      | ext u v =>
        simp only [hget, Finset.mem_singleton] at hidx
        rw [hidx]; exact (htag_ext idx u v ed hget).2.1
      | gadget _ _ => simp only [hget, Finset.notMem_empty] at hidx
  have hcomp_back : ∀ i : Fin k,
      ∃ F_i, optLocalCover inst comps[i] (extCoveredCorners inst comps[i] F_ext) = some F_i ∧
        (coverCost inst F_i : ℤ) ≤
          (∑ idx ∈ I_gad i, (M.edges[idx]).2.2) + compBaseline inst comps[i] +
            ∑ u ∈ extCoveredCorners inst comps[i] F_ext, lgVertShift inst u :=
    backward_lowDeg_comp inst hdeg2 hall_some hI
  -- Assemble feasibility and cost bound for `F := decodeLowDegCover inst I`:
  choose F_loc hF_loc_eq hF_loc_cost using hcomp_back
  set F := decodeLowDegCover inst I
  have hF_eq : F = F_ext ∪ (Finset.univ : Finset (Fin k)).biUnion F_loc := by
    unfold F; simp only [decodeLowDegCover_eq]
    congr 1; ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩
    · rwa [hF_loc_eq i, Option.getD_some] at hi
    · rwa [hF_loc_eq i, Option.getD_some]
  have hF_loc_valid : ∀ i : Fin k,
      IsLocalCompCover inst comps[i] (extCoveredCorners inst comps[i] F_ext) (F_loc i) := fun i =>
    (optLocalCover_some_spec inst (hspec.1 _ (List.getElem_mem _)) _ (hF_loc_eq i)).1
  have hF_sub : F ⊆ inst.links := by
    rw [hF_eq]
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · exact (Finset.mem_filter.mp (hF_ext_sub h1)).1
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h2
      exact (Finset.mem_filter.mp ((hF_loc_valid i).1 hi)).1
  have hF_inter_ext : F ∩ extLinks inst = F_ext := by
    ext e; rw [Finset.mem_inter, hF_eq, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h2, hext⟩
      · exact h1
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h2
        exact absurd ((hF_loc_valid i).1 hi)
          (Finset.disjoint_left.mp (extLinks_disjoint_internalLinks inst (List.getElem_mem _)) hext)
    · intro h1; exact ⟨Or.inl h1, hF_ext_sub h1⟩
  have hF_inter_loc : ∀ i : Fin k, F ∩ internalLinks inst comps[i] = F_loc i := by
    intro i; ext e; rw [Finset.mem_inter, hF_eq, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h2, hint⟩
      · exact absurd hint (Finset.disjoint_left.mp
          (extLinks_disjoint_internalLinks inst (List.getElem_mem _)) (hF_ext_sub h1))
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h2
        by_cases hij : j = i
        · exact hij ▸ hj
        · exfalso
          have hdisj := internalLinks_disjoint_of_ne inst (List.getElem_mem _) (List.getElem_mem _)
            (fun heq => by
              have hval := hspec.1 comps[j] (List.getElem_mem _)
              have hne : comps[j].verts.Nonempty := by
                cases hc : comps[j] with
                | ladder S u v =>
                  rw [hc] at hval; exact ⟨u[0]'(by have := hval.1; omega),
                    (hval.2.2.2.1 _).mpr (List.mem_append_left _ (List.getElem_mem _))⟩
                | hexagon S z _ _ _ _ _ _ =>
                  rw [hc] at hval; exact ⟨z, (hval.2.1 z).mpr (by simp)⟩
              have hdj : Disjoint comps[j].verts comps[i].verts := by
                rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
                · exact List.pairwise_iff_getElem.mp hspec.2.1 j.1 i.1 j.2 i.2 hlt
                · exact (List.pairwise_iff_getElem.mp hspec.2.1 i.1 j.1 i.2 j.2 hgt).symm
              obtain ⟨w, hw⟩ := hne
              exact Finset.disjoint_left.mp hdj hw (heq ▸ hw))
          exact Finset.disjoint_left.mp hdisj ((hF_loc_valid j).1 hj) hint
    · intro hi
      exact ⟨Or.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩), (hF_loc_valid i).1 hi⟩
  constructor
  · -- Feasibility of `F`:
    rw [isFeasible_iff_decomp inst hF_sub]
    refine ⟨fun v hv hdv => ?_, fun i => ?_⟩
    · rw [hF_inter_ext]
      have hv_req : lgOrig inst.n k v ∈ M.req := by
        change lgOrig inst.n k v ∈ lowDegReqVerts inst
        simp only [lowDegReqVerts_eq]
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        exact Or.inl ⟨v, ⟨hv, hdv⟩, rfl⟩
      obtain ⟨idx, hidxI, htv⟩ := hI (lgOrig inst.n k v) hv_req
      cases hget : lowDegTagAt inst idx with
      | mk tag ed =>
        cases tag with
        | gadget ci kind =>
          exfalso
          obtain ⟨hmem_g, hedge⟩ := htag_gad idx ci kind ed hget
          rw [hedge] at htv
          have hv_ci := (compGadgetTaggedEdges_nonneg_and_endpoints inst
            (hspec.1 _ (List.getElem_mem _)) _ hmem_g).2 v htv
          exact Finset.disjoint_left.mp (hspec.2.2.1 comps[ci] (List.getElem_mem _)) hv
            (activeCorner_mem_verts inst hv_ci)
        | ext a b =>
          have hidx_ext : idx ∈ I_ext := Finset.mem_filter.mpr ⟨hidxI, by simp [hget]⟩
          obtain ⟨e, heF, w, hwe, hmw⟩ := lowDegExtIdx_touch_spec inst hidx_ext v htv
          have hweq : w = v := by
            rcases lgMapVert_eq_caseB_or_orig inst w with h | ⟨c', hc', c₁, c₂, _, hac', _, hm⟩
            · exact Fin.ext (by simpa [lgOrig_eq] using congrArg Fin.val (h.symm.trans hmw))
            · exfalso
              have hvc' : v ∈ c'.verts := by
                have heq : c₁ = v :=
                  Fin.ext (by simpa [lgOrig_eq] using congrArg Fin.val (hm.symm.trans hmw))
                exact heq ▸ activeCorner_mem_verts inst
                  ((mem_activeCornersList_iff inst c' c₁).mp (by rw [hac']; simp))
              exact Finset.disjoint_left.mp (hspec.2.2.1 c' hc') hv hvc'
          exact ⟨e, heF, hweq ▸ hwe⟩
    · dsimp only; rw [hF_inter_ext, hF_inter_loc i]
      exact hF_loc_valid i
  · -- Cost bound:
    rw [coverCost_decomp inst hF_sub, hF_inter_ext]
    have hF_inter_loc' :
        ∀ i : Fin (findChainDecompositionData inst.graph).1.length,
          F ∩ internalLinks inst (findChainDecompositionData inst.graph).1[i] = F_loc i :=
      hF_inter_loc
    simp only [hF_inter_loc', Nat.cast_add, Nat.cast_sum]
    have hI_part : I = I_ext ∪ (Finset.univ : Finset (Fin k)).biUnion I_gad := by
      ext idx
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, I_ext, I_gad,
        lowDegExtIdx_eq, lowDegGadIdx_eq, Finset.mem_filter]
      constructor
      · intro hidx
        cases hget : lowDegTagAt inst idx with
        | mk tag ed =>
          cases tag with
          | ext _ _ => exact Or.inl ⟨hidx, by simp⟩
          | gadget ci _ => exact Or.inr ⟨ci, hidx, by simp⟩
      · rintro (⟨h, _⟩ | ⟨_, h, _⟩) <;> exact h
    have hpw_Ig : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)) : Set _) I_gad := by
      intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro idx h1 h2
      have hf1 := (Finset.mem_filter.mp h1).2; have hf2 := (Finset.mem_filter.mp h2).2
      cases hget : lowDegTagAt inst idx with
      | mk tag ed =>
        cases tag with
        | ext _ _ => simp [hget] at hf1
        | gadget ci _ =>
          simp only [hget, decide_eq_true_eq] at hf1 hf2; exact hij (hf1.symm.trans hf2)
    have hdisj_eIg : Disjoint I_ext ((Finset.univ : Finset (Fin k)).biUnion I_gad) := by
      rw [Finset.disjoint_biUnion_right]; intro i _; rw [Finset.disjoint_left]; intro idx h1 h2
      have hf1 := (Finset.mem_filter.mp h1).2; have hf2 := (Finset.mem_filter.mp h2).2
      cases hget : lowDegTagAt inst idx with
      | mk tag ed => cases tag <;> simp [hget] at hf1 hf2
    have hI_cost : multiNEdgeCoverCost M I =
        (∑ idx ∈ I_ext, (M.edges[idx]).2.2) + ∑ i : Fin k, ∑ idx ∈ I_gad i, (M.edges[idx]).2.2 := by
      simp only [multiNEdgeCoverCost_eq_sum]
      conv_lhs => rw [hI_part]
      rw [Finset.sum_union hdisj_eIg, Finset.sum_biUnion hpw_Ig]
    have hIext_sum : (∑ idx ∈ I_ext, (M.edges[idx]).2.2) =
        (coverCost inst F_ext : ℤ) +
          ∑ i : Fin k, ∑ u ∈ extCoveredCorners inst comps[i] F_ext, lgVertShift inst u := by
      rw [← extShiftSum_eq inst F_ext hF_ext_sub]
      simp only [coverCost_eq_sum]
      rw [Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_bij
        (fun idx hidx =>
          match lowDegTagAt inst idx with
          | (.ext u v, _) => s(u, v)
          | (.gadget _ _, _) => s(⟨0, by have := inst.hd; omega⟩, ⟨0, by have := inst.hd; omega⟩))
        ?_ ?_ ?_ ?_
      · intro idx hidx
        have hidxI := (Finset.mem_filter.mp hidx).1
        have hf := (Finset.mem_filter.mp hidx).2
        cases hget : lowDegTagAt inst idx with
        | mk tag ed =>
          cases tag with
          | ext u v => exact Finset.mem_biUnion.mpr ⟨idx, hidxI, by simp [hget]⟩
          | gadget _ _ => simp [hget] at hf
      · intro idx₁ h1 idx₂ h2 heq
        have hf1 := (Finset.mem_filter.mp h1).2; have hf2 := (Finset.mem_filter.mp h2).2
        cases hg1 : lowDegTagAt inst idx₁ with
        | mk tag1 e1 =>
          cases tag1 with
          | gadget _ _ => simp [hg1] at hf1
          | ext u1 v1 =>
            cases hg2 : lowDegTagAt inst idx₂ with
            | mk tag2 e2 =>
              cases tag2 with
              | gadget _ _ => simp [hg2] at hf2
              | ext u2 v2 =>
                simp only [hg1, hg2] at heq
                have hlt1 : idx₁.1 < (extLinksOrderedList inst).length := by
                  by_contra hge; push Not at hge
                  simp only [lowDegTagAt_eq, lowDegTaggedEdges_eq] at hg1
                  rw [List.getElem_append_right (by simpa using hge)] at hg1
                  obtain ⟨ci, _, hci⟩ := List.mem_flatMap.mp (hg1 ▸ List.getElem_mem _)
                  obtain ⟨_, ht⟩ := compGadgetTaggedEdges_nodup_tag inst ci _ hci; cases ht
                have hlt2 : idx₂.1 < (extLinksOrderedList inst).length := by
                  by_contra hge; push Not at hge
                  simp only [lowDegTagAt_eq, lowDegTaggedEdges_eq] at hg2
                  rw [List.getElem_append_right (by simpa using hge)] at hg2
                  obtain ⟨ci, _, hci⟩ := List.mem_flatMap.mp (hg2 ▸ List.getElem_mem _)
                  obtain ⟨_, ht⟩ := compGadgetTaggedEdges_nodup_tag inst ci _ hci; cases ht
                have hp1 : (extLinksOrderedList inst)[idx₁.1]'hlt1 = (u1, v1) := by
                  simp only [lowDegTagAt_eq, lowDegTaggedEdges_eq] at hg1
                  rw [List.getElem_append_left (by simpa using hlt1), List.getElem_map] at hg1
                  cases hg1; rfl
                have hp2 : (extLinksOrderedList inst)[idx₂.1]'hlt2 = (u2, v2) := by
                  simp only [lowDegTagAt_eq, lowDegTaggedEdges_eq] at hg2
                  rw [List.getElem_append_left (by simpa using hlt2), List.getElem_map] at hg2
                  cases hg2; rfl
                have h1lt := (htag_ext idx₁ u1 v1 e1 hg1).1
                have h2lt := (htag_ext idx₂ u2 v2 e2 hg2).1
                rw [Sym2.eq_iff] at heq
                have hpeq : (u1, v1) = (u2, v2) := by
                  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; omega]
                exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_extLinksOrderedList inst)).mp
                  (hp1.trans (hpeq.trans hp2.symm)))
      · intro e he
        obtain ⟨idx, hidxI, hmem⟩ := Finset.mem_biUnion.mp he
        cases hget : lowDegTagAt inst idx with
        | mk tag ed =>
          cases tag with
          | gadget _ _ => simp [hget] at hmem
          | ext u v =>
            simp only [hget, Finset.mem_singleton] at hmem
            exact ⟨idx, Finset.mem_filter.mpr ⟨hidxI, by simp [hget]⟩, by simp [hget, hmem]⟩
      · intro idx hidx
        have hf := (Finset.mem_filter.mp hidx).2
        cases hget : lowDegTagAt inst idx with
        | mk tag ed =>
          cases tag with
          | gadget _ _ => simp [hget] at hf
          | ext u v =>
            have hedge := (htag_ext idx u v ed hget).2.2
            change ((lowDegMultiEdgeCoverInst inst).edges[idx]).2.2 = _
            rw [hedge]
            simp only [Sym2.lift_mk]; ring
    have hsum_le :
        ∑ i : Fin k, (coverCost inst (F_loc i) : ℤ) ≤
        ∑ i : Fin k, ((∑ idx ∈ I_gad i, (M.edges[idx]).2.2) + compBaseline inst comps[i] +
          ∑ u ∈ extCoveredCorners inst comps[i] F_ext, lgVertShift inst u) :=
      Finset.sum_le_sum fun i _ => hF_loc_cost i
    simp only [Finset.sum_add_distrib] at hsum_le
    change (coverCost inst F_ext : ℤ) + ∑ i : Fin k, (coverCost inst (F_loc i) : ℤ) ≤
      multiNEdgeCoverCost M I + ∑ i : Fin k, compBaseline inst comps[i]
    linarith

/-! ### Main Theorems (`Lemma~\ref{lem:degree12edgecover}`) -/

/-- `solveLowDegree4Obstruction inst = none` iff `inst` admits no feasible `4`-obstruction cover
(assuming every chain component of `inst.graph` has cut degree at most `2`). -/
theorem solveLowDegree4Obstruction_none_iff (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj]
    (hdeg2 : ∀ comp ∈ (findChainDecompositionData inst.graph).1,
      componentDegree inst.graph comp.verts ≤ 2) :
    solveLowDegree4Obstruction inst = none ↔ ¬ ∃ F, IsFeasibleObstructionCover inst F := by
  simp only [solveLowDegree4Obstruction_eq]
  split_ifs with hall
  · cases hsol : solveMultiNEdgeCover (lowDegMultiEdgeCoverInst inst) with
    | none =>
      simp only [true_iff]
      rintro ⟨F, hF⟩
      obtain ⟨_, I, hI, _⟩ := forward_lowDeg_reduction inst hdeg2 hF
      exact (solveMultiNEdgeCover_none_iff (lowDegMultiEdgeCoverInst inst)).mp hsol ⟨I, hI⟩
    | some I =>
      simp only [reduceCtorEq, false_iff, not_not]
      have hI := (solveMultiNEdgeCover_some_spec (lowDegMultiEdgeCoverInst inst) hsol).1
      exact ⟨decodeLowDegCover inst I, (backward_lowDeg_reduction inst hdeg2 hall hI).1⟩
  · simp only [true_iff]
    rintro ⟨F, hF⟩
    exact hall (forward_lowDeg_reduction inst hdeg2 hF).1

/-- If `solveLowDegree4Obstruction inst = some F`, then `F` is a minimum-cost feasible
`4`-obstruction cover of `inst` (assuming every chain component has cut degree at most `2`). -/
theorem solveLowDegree4Obstruction_some_spec (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj]
    (hdeg2 : ∀ comp ∈ (findChainDecompositionData inst.graph).1,
      componentDegree inst.graph comp.verts ≤ 2)
    {F : Finset (Sym2 (Fin inst.n))} (h : solveLowDegree4Obstruction inst = some F) :
    IsFeasibleObstructionCover inst F ∧
      ∀ F', IsFeasibleObstructionCover inst F' → coverCost inst F ≤ coverCost inst F' := by
  simp only [solveLowDegree4Obstruction_eq] at h
  split_ifs at h with hall
  cases hsol : solveMultiNEdgeCover (lowDegMultiEdgeCoverInst inst) with
  | none => rw [hsol] at h; cases h
  | some I =>
    rw [hsol] at h; cases h
    obtain ⟨hI_cov, hI_opt⟩ :=
      solveMultiNEdgeCover_some_spec (lowDegMultiEdgeCoverInst inst) hsol
    obtain ⟨hF_feas, hF_cost⟩ := backward_lowDeg_reduction inst hdeg2 hall hI_cov
    refine ⟨hF_feas, fun F' hF' => ?_⟩
    obtain ⟨_, I', hI'_cov, hI'_cost⟩ := forward_lowDeg_reduction inst hdeg2 hF'
    have hopt := hI_opt I' hI'_cov
    have hle : (coverCost inst (decodeLowDegCover inst I) : ℤ) ≤ (coverCost inst F' : ℤ) := by
      linarith
    exact Int.ofNat_le.mp hle

/-- **Lemma (`lem:degree12edgecover`, `main.tex:243-246`)**: if every chain component of a
`4`-Obstruction Covering instance `(G, 4, L, c)` has cut degree at most `2`, then
`solveLowDegree4Obstruction` decides feasibility and computes a minimum-cost feasible
`4`-obstruction cover. -/
theorem lemma_degree12edgecover (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (hdeg2 : ∀ comp ∈ (findChainDecompositionData inst.graph).1,
      componentDegree inst.graph comp.verts ≤ 2) :
    (solveLowDegree4Obstruction inst = none ↔ ¬ ∃ F, IsFeasibleObstructionCover inst F) ∧
    (∀ F, solveLowDegree4Obstruction inst = some F →
      IsFeasibleObstructionCover inst F ∧
      ∀ F', IsFeasibleObstructionCover inst F' → coverCost inst F ≤ coverCost inst F') :=
  ⟨solveLowDegree4Obstruction_none_iff inst hdeg2,
   fun _ h => solveLowDegree4Obstruction_some_spec inst hdeg2 h⟩

end Papers.arxiv_2311_17010
