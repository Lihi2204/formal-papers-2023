module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Friggstad, Ramin Mousavi, "An
   $O(\log k)$-Approximation for Directed Steiner Tree in Planar Graphs", arXiv:2302.04747,
   https://arxiv.org/abs/2302.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04747.ComputableSep

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Single-Rooted Separator and Parallel-Edge-Exact Solution Merging (Lemmas 7 & 11)

This module certifies the polynomial-time single-rooted planar separator `findSingleRootSep`
(Corollary 4) and establishes the parallel-edge-exact bitmask merging and OPT-subadditivity
theorem `buildSubInsts_merge_spec` (Lemmas 7 & 11) for `buildSubInsts`, along with planarity and
root-count preservation for both single-rooted and multi-rooted recursive calls.

## Main definitions

* `Papers.arxiv_2302_04747.findSingleRootSep`: polynomial-time Corollary 4 separator with
  unconditional terminal-halving check.

## Main results

* `Papers.arxiv_2302_04747.computableInPolyTime_findSingleRootSep`,
  `Papers.arxiv_2302_04747.findSingleRootSep_uncond`,
  `Papers.arxiv_2302_04747.findSingleRootSep_spec`
* `Papers.arxiv_2302_04747.buildOneSubInst_wellFormed`
* `Papers.arxiv_2302_04747.buildSubInsts_merge_spec`
* `Papers.arxiv_2302_04747.buildSubInsts_isPlanar_single`,
  `Papers.arxiv_2302_04747.buildSubInsts_isPlanar_multi`
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM
open scoped Cslib.Complexity List

/-! ### Polynomial-Time Single-Rooted Separator (`findSingleRootSep`) -/

/-- Polynomial-time single-rooted separator finder (Corollary 4) with unconditional
terminal-halving check: runs `findDirectedSeparator` with terminal indicator weights and verifies
`r₀ ∈ W.verts`, `r₀ ∈ Tverts`, and `2 * sub.terminals.length ≤ W.terminals.length` on every
subinstance of `buildSubInsts W Tverts r₀`. -/
@[expose] def findSingleRootSep (W : WorkInst) : Option (List ℕ × (List ℕ × ℕ)) :=
  match W.roots with
  | [] => none
  | r₀ :: _ =>
    if !memNat r₀ W.verts then none
    else
      let weights := W.verts.map fun v => if memNat v W.terminals then 1 else 0
      (findDirectedSeparator W.verts W.edges r₀ weights).elim none fun res =>
        let Tverts := res.1
        let Tids := res.2.2
        if memNat r₀ Tverts &&
            (buildSubInsts W Tverts r₀).all fun sub =>
              decide (sub.terminals.length + sub.terminals.length ≤ W.terminals.length)
        then some (Tverts, (Tids, r₀))
        else none

/-- `findSingleRootSep` is computable in polynomial time. -/
theorem computableInPolyTime_findSingleRootSep :
    ComputableInPolyTime findSingleRootSep encWorkInst
      (encOption (encPair (encList encNat) (encPair (encList encNat) encNat))) := by
  let encOut := encPair (encList encNat) (encPair (encList encNat) encNat)
  let encRes := encPair (encList encNat) (encPair (encList encNat) (encList encNat))
  have hV := encWorkInst_verts_polyTime (ComputableInPolyTime.id' (encIn := encWorkInst))
  have hE := encWorkInst_edges_polyTime (ComputableInPolyTime.id' (encIn := encWorkInst))
  have hR := encWorkInst_roots_polyTime (ComputableInPolyTime.id' (encIn := encWorkInst))
  have hT := encWorkInst_terminals_polyTime (ComputableInPolyTime.id' (encIn := encWorkInst))
  have hisNil : ComputableInPolyTime (fun W : WorkInst => W.roots.length == 0)
      encWorkInst encBool :=
    natBeqPoly
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encNat).comp hR))
      (ComputableInPolyTime.const 0)
  have hr0 : ComputableInPolyTime (fun W : WorkInst => W.roots.getD 0 0) encWorkInst encNat :=
    ComputableInPolyTime.listGetDWithInput hR (ComputableInPolyTime.const 0) 0
  have hr0_in : ComputableInPolyTime (fun W : WorkInst => !memNat (W.roots.getD 0 0) W.verts)
      encWorkInst encBool :=
    boolNotPoly (computableInPolyTime_memNat.comp (hr0.prod hV))
  have hw : ComputableInPolyTime
      (fun W : WorkInst => W.verts.map fun v => if memNat v W.terminals then 1 else 0)
      encWorkInst (encList encNat) :=
    ComputableInPolyTime.mapWithInput hV
      ((computableInPolyTime_memNat.comp
          ((ComputableInPolyTime.snd encWorkInst encNat).prod
            (hT.comp (ComputableInPolyTime.fst encWorkInst encNat)))).ite
        (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0))
  have hsep0 := computableInPolyTime_findDirectedSeparator.comp
    ((((hV.prod hE).prod hr0).prod hw))
  have hsep : ComputableInPolyTime
      (fun W : WorkInst => findDirectedSeparator W.verts W.edges (W.roots.getD 0 0)
        (W.verts.map fun v => if memNat v W.terminals then 1 else 0))
      encWorkInst (encOption encRes) := hsep0
  let encWR := encPair encWorkInst encRes
  have hW_wr := ComputableInPolyTime.fst encWorkInst encRes
  have hres_wr := ComputableInPolyTime.snd encWorkInst encRes
  have hr0_wr := hr0.comp hW_wr
  have hTv_wr := hres_wr.fst'
  have hTids_wr := hres_wr.snd'.snd'
  have hsubs0 := computableInPolyTime_buildSubInsts.comp ((hW_wr.prod hTv_wr).prod hr0_wr)
  have hsubs : ComputableInPolyTime
      (fun q : WorkInst × (List ℕ × (List ℕ × List ℕ)) =>
        buildSubInsts q.1 q.2.1 (q.1.roots.getD 0 0))
      encWR (encList encWorkInst) := hsubs0
  have hlen_sub : ComputableInPolyTime
      (fun r : (WorkInst × (List ℕ × (List ℕ × List ℕ))) × WorkInst => r.2.terminals.length)
      (encPair encWR encWorkInst) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encNat).comp
        (hT.comp (ComputableInPolyTime.snd encWR encWorkInst)))
  have hlen_W : ComputableInPolyTime
      (fun r : (WorkInst × (List ℕ × (List ℕ × List ℕ))) × WorkInst => r.1.1.terminals.length)
      (encPair encWR encWorkInst) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encNat).comp
        (hT.comp (hW_wr.comp (ComputableInPolyTime.fst encWR encWorkInst))))
  have hhalf_test : ComputableInPolyTime
      (fun r : (WorkInst × (List ℕ × (List ℕ × List ℕ))) × WorkInst =>
        decide (r.2.terminals.length + r.2.terminals.length ≤ r.1.1.terminals.length))
      (encPair encWR encWorkInst) encBool :=
    ComputableInPolyTime.binary_le.comp
      ((ComputableInPolyTime.binary_add.comp (hlen_sub.prod hlen_sub)).prod hlen_W)
  have hall_half := ComputableInPolyTime.allWithInput
    (test := fun q sub =>
      decide (sub.terminals.length + sub.terminals.length ≤ q.1.terminals.length))
    hsubs hhalf_test
  have hcond := boolAndPoly
    (computableInPolyTime_memNat.comp (hr0_wr.prod hTv_wr)) hall_half
  have hbody := hcond.ite
    ((ComputableInPolyTime.optionSome encOut).comp (hTv_wr.prod (hTids_wr.prod hr0_wr)))
    (ComputableInPolyTime.const none)
  have helim := ComputableInPolyTime.optionElimWithInput
    (encA := encWorkInst) (encB := encRes) (encC := encOption encOut)
    (body := fun W res =>
      if memNat (W.roots.getD 0 0) res.1 &&
          (buildSubInsts W res.1 (W.roots.getD 0 0)).all fun sub =>
            decide (sub.terminals.length + sub.terminals.length ≤ W.terminals.length)
      then some (res.1, (res.2.2, W.roots.getD 0 0)) else none)
    hsep (ComputableInPolyTime.const none) hbody
  have hcomb := hisNil.ite (ComputableInPolyTime.const none)
    (hr0_in.ite (ComputableInPolyTime.const none) helim)
  have heq : findSingleRootSep = fun W =>
      if (W.roots.length == 0) then none
      else if !memNat (W.roots.getD 0 0) W.verts then none
      else (findDirectedSeparator W.verts W.edges (W.roots.getD 0 0)
          (W.verts.map fun v => if memNat v W.terminals then 1 else 0)).elim none fun res =>
        if memNat (W.roots.getD 0 0) res.1 &&
            (buildSubInsts W res.1 (W.roots.getD 0 0)).all fun sub =>
              decide (sub.terminals.length + sub.terminals.length ≤ W.terminals.length)
        then some (res.1, (res.2.2, W.roots.getD 0 0)) else none := by
    funext W
    cases hR : W.roots with
    | nil => simp [findSingleRootSep, hR]
    | cons r₀ rs => simp [findSingleRootSep, hR]
  rw [heq]
  exact hcomb

/-- Unconditional guarantee of `findSingleRootSep`: whenever it returns `some (Tverts, (Tids, rT))`,
`rT ∈ W.verts`, `rT ∈ Tverts`, and every subinstance in `buildSubInsts W Tverts rT` has at most
half as many terminals as `W`. -/
theorem findSingleRootSep_uncond {W : WorkInst} {Tverts Tids : List ℕ} {rT : ℕ}
    (h : findSingleRootSep W = some (Tverts, (Tids, rT))) :
    rT ∈ W.verts ∧ rT ∈ Tverts ∧
      ∀ sub ∈ buildSubInsts W Tverts rT, 2 * sub.terminals.length ≤ W.terminals.length := by
  dsimp only [findSingleRootSep] at h
  cases hR : W.roots with
  | nil => rw [hR] at h; cases h
  | cons r₀ rs =>
    rw [hR] at h
    dsimp only at h
    by_cases hnot : (!memNat r₀ W.verts) = true
    · simp only [hnot] at h; cases h
    · simp only [hnot] at h
      cases hf : findDirectedSeparator W.verts W.edges r₀
          (W.verts.map fun v => if memNat v W.terminals then 1 else 0) with
      | none => rw [hf] at h; simp at h
      | some res =>
        rw [hf] at h
        simp only [Option.elim_some] at h
        by_cases hcond : (memNat r₀ res.1 &&
            (buildSubInsts W res.1 r₀).all fun sub =>
              decide (sub.terminals.length + sub.terminals.length ≤ W.terminals.length)) = true
        · simp only [hcond, ↓reduceIte] at h
          injection h with heq
          obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcond
          have hr0_V : r₀ ∈ W.verts := by
            cases hm : memNat r₀ W.verts with
            | false => exact (hnot (by simp [hm])).elim
            | true => exact (memNat_eq_true_iff _ _).mp hm
          refine ⟨hr0_V, (memNat_eq_true_iff _ _).mp hcond.1, fun sub hsub => ?_⟩
          have hle := hcond.2 sub hsub
          omega
        · simp only [hcond] at h; cases h

/-- Exact correctness of `findSingleRootSep` (**Polynomial-Time Corollary 4** for single-rooted
planar distance-bounded `WorkInst`). -/
theorem findSingleRootSep_spec (W : WorkInst) (hwf : W.WellFormed) (costs : List ℕ)
    (hids : W.OrigIdsValid costs) {r₀ : ℕ} (hR : W.roots = [r₀])
    (hP : IsPlanar (W.toMRDSTInstance hwf).graph)
    (hdist : ∀ v ∈ W.verts,
      distFromSet (W.toMRDSTInstance hwf).graph (W.toMRDSTInstance hwf).cost
        (W.toMRDSTInstance hwf).roots v ≤ ((W.est : ℝ) : WithTop ℝ)) :
    let M := W.toMRDSTInstance hwf
    ∃ (Tverts Tids : List ℕ) (T : PartialArborescence M.graph r₀),
      findSingleRootSep W = some (Tverts, (Tids, r₀)) ∧
      Tverts.toFinset = T.verts ∧
      MaskRepresents W hwf costs.length (maskOfIds costs.length Tids) T.edges ∧
      edgeSetCost M.cost T.edges ≤ 3 * (W.est : ℝ) ∧
      IsHalfWeightSeparator M.graph (fun v => if v ∈ M.terminals then (1 : ℝ) else 0) T.verts := by
  intro M
  have hr0_V : r₀ ∈ W.verts := hwf.2.2.1 r₀ (by simp [hR])
  have hMR : M.roots = {r₀} := by simp [M, WorkInst.toMRDSTInstance_roots, hR]
  have hreach : ∀ v ∈ W.verts, Reachable M.graph Finset.univ r₀ v := by
    intro v hv
    have hd := hdist v hv
    rw [hMR, distFromSet_singleton] at hd
    exact dist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hd)
  let weights : List ℕ := W.verts.map fun v => if memNat v W.terminals then 1 else 0
  obtain ⟨Tverts, Tpos, Tids, T, v₁, v₂, v₃, hfind, -, -, -, hTv_eq, -, -, hTids_iff,
      hv₁, hv₂, hv₃, hcost_le, hsep⟩ :=
    findDirectedSeparator_spec W.verts W.edges r₀ weights hwf.1 hwf.2.1 hr0_V hP hreach
  have hw_eq : (fun v => (weights.getD (W.verts.idxOf v) 0 : ℝ)) =
      (fun v => if v ∈ M.terminals then (1 : ℝ) else 0) := by
    funext v
    by_cases hv : v ∈ W.verts
    · have hi : W.verts.idxOf v < W.verts.length := List.idxOf_lt_length_iff.mpr hv
      have hvi : W.verts[W.verts.idxOf v]'hi = v := List.getElem_idxOf hi
      rw [List.getD_eq_getElem _ _ (by simp [weights, hi])]
      simp only [weights, List.getElem_map, hvi]
      by_cases ht : v ∈ W.terminals
      · simp [M, WorkInst.toMRDSTInstance_terminals, ht, (memNat_eq_true_iff _ _).mpr ht]
      · simp [M, WorkInst.toMRDSTInstance_terminals, ht, mt (memNat_eq_true_iff _ _).mp ht]
    · have hge : weights.length ≤ W.verts.idxOf v := by
        simp only [weights, List.length_map, List.idxOf_eq_length_iff.mpr hv, le_refl]
      rw [List.getD_eq_default _ _ hge]
      have ht : v ∉ M.terminals := fun h => hv (hwf.2.2.2.2.2.1 v (List.mem_toFinset.mp h))
      simp [ht]
  rw [hw_eq] at hsep
  have hr0_Tv : r₀ ∈ Tverts := List.mem_toFinset.mp (hTv_eq.symm ▸ T.root_mem)
  have hwc := weakCompsAfter_spec W.verts (W.edges.map Prod.fst) Tverts hwf.1
    (fun e he => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hwf.2.1 x hx)
  have hall_half : ((buildSubInsts W Tverts r₀).all fun sub =>
      decide (sub.terminals.length + sub.terminals.length ≤ W.terminals.length)) = true := by
    rw [List.all_eq_true]
    intro sub hsub
    rw [decide_eq_true_eq]
    obtain ⟨C, hC_ne, rfl⟩ := List.mem_map.mp hsub
    have hC_in : C.toFinset ∈ weakComponentsAfterRemoval M.graph T.verts := by
      change C.toFinset ∈ weakComponentsAfterRemoval ⟨W.verts, W.edges.map Prod.fst⟩ T.verts
      rw [← hTv_eq]
      exact (hwc.1 C (List.mem_filter.mp hC_ne).1).2.2
    have hcard := card_inter_terminals_le_half M.terminals_sub hsep hC_in
    have hXsub : (W.terminals.filter fun t => memNat t C).length =
        (C.toFinset ∩ M.terminals).card := by
      have hset : (W.terminals.filter fun t => memNat t C).toFinset = C.toFinset ∩ M.terminals := by
        ext x; simp [M, WorkInst.toMRDSTInstance_terminals, memNat_eq_true_iff, and_comm]
      rw [← hset, List.toFinset_card_of_nodup (hwf.2.2.2.2.2.2.1.filter _)]
    have hXW : W.terminals.length = M.terminals.card :=
      (List.toFinset_card_of_nodup hwf.2.2.2.2.2.2.1).symm
    change (W.terminals.filter fun t => memNat t C).length +
        (W.terminals.filter fun t => memNat t C).length ≤ W.terminals.length
    omega
  have hfs : findSingleRootSep W = some (Tverts, (Tids, r₀)) := by
    simp only [findSingleRootSep, hR, (memNat_eq_true_iff _ _).mpr hr0_V, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    change (findDirectedSeparator W.verts W.edges r₀ weights).elim none _ = _
    rw [hfind]
    simp only [Option.elim_some, (memNat_eq_true_iff _ _).mpr hr0_Tv, Bool.true_and, hall_half,
      ↓reduceIte]
  have hmask : MaskRepresents W hwf costs.length (maskOfIds costs.length Tids) T.edges := by
    refine maskRepresents_maskOfIds (fun id hid => ?_) hTids_iff
    obtain ⟨e, -, rfl⟩ := (hTids_iff id).mp hid
    have he_lt : e.val < W.edges.length := by
      rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact e.isLt
    exact (hids.2 _ (List.getElem_mem he_lt)).1
  have hcost3 : edgeSetCost M.cost T.edges ≤ 3 * (W.est : ℝ) := by
    have hd1 : dist M.graph M.cost r₀ v₁ ≤ ((W.est : ℝ) : WithTop ℝ) := by
      have := hdist v₁ hv₁; rwa [hMR, distFromSet_singleton] at this
    have hd2 : dist M.graph M.cost r₀ v₂ ≤ ((W.est : ℝ) : WithTop ℝ) := by
      have := hdist v₂ hv₂; rwa [hMR, distFromSet_singleton] at this
    have hd3 : dist M.graph M.cost r₀ v₃ ≤ ((W.est : ℝ) : WithTop ℝ) := by
      have := hdist v₃ hv₃; rwa [hMR, distFromSet_singleton] at this
    have hsum_le : dist M.graph M.cost r₀ v₁ + dist M.graph M.cost r₀ v₂ +
        dist M.graph M.cost r₀ v₃ ≤
        (((W.est : ℝ) + (W.est : ℝ) + (W.est : ℝ) : ℝ) : WithTop ℝ) := by
      rw [WithTop.coe_add, WithTop.coe_add]
      exact add_le_add (add_le_add hd1 hd2) hd3
    have hreal : edgeSetCost M.cost T.edges ≤ (W.est : ℝ) + (W.est : ℝ) + (W.est : ℝ) :=
      WithTop.coe_le_coe.mp (hcost_le.trans hsum_le)
    linarith
  exact ⟨Tverts, Tids, T, hfs, hTv_eq, hmask, hcost3, hsep⟩

/-! ### Parallel-Edge-Exact Solution Merging and OPT Subadditivity (Lemmas 7 & 11) -/

/-- Well-formedness of `buildOneSubInst` for any component `C` of `weakCompsAfter`. -/
theorem buildOneSubInst_wellFormed {W : WorkInst} (hwf : W.WellFormed)
    {Tverts : List ℕ} {rT : ℕ} (hrT : rT ∈ Tverts) {C : List ℕ}
    (hC : C ∈ weakCompsAfter W.verts (W.edges.map Prod.fst) Tverts) :
    (buildOneSubInst W Tverts rT C).WellFormed := by
  have hwc := weakCompsAfter_spec W.verts (W.edges.map Prod.fst) Tverts hwf.1
    (fun e he => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hwf.2.1 x hx)
  obtain ⟨hC_nd, -, hC_in⟩ := hwc.1 C hC
  have hsub_sd := subset_of_mem_weakComponentsAfterRemoval hC_in
  have hrT_not_C : rT ∉ C := fun h =>
    (Finset.mem_sdiff.mp (hsub_sd (List.mem_toFinset.mpr h))).2 (List.mem_toFinset.mpr hrT)
  refine ⟨List.nodup_cons.mpr ⟨hrT_not_C, hC_nd⟩, ?_, ?_, List.cons_ne_nil _ _,
    List.nodup_cons.mpr ⟨fun h => hrT_not_C ((memNat_eq_true_iff _ _).mp
      (List.mem_filter.mp h).2), hwf.2.2.2.2.1.filter _⟩, ?_,
    hwf.2.2.2.2.2.2.1.filter _, ?_⟩
  · intro e he
    rw [buildOneSubInst_edges] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hf := (List.mem_filter.mp he₀).2
    simp only [Bool.and_eq_true, Bool.or_eq_true, memNat_eq_true_iff] at hf
    constructor
    · dsimp only
      split_ifs with h1
      · exact List.mem_cons_self
      · have h1n : e₀.1.1 ∉ Tverts := fun h => h1 ((memNat_eq_true_iff _ _).mpr h)
        exact List.mem_cons_of_mem _ (hf.1.2.resolve_left h1n)
    · dsimp only
      split_ifs with h2
      · exact List.mem_cons_self
      · have h2n : e₀.1.2 ∉ Tverts := fun h => h2 ((memNat_eq_true_iff _ _).mpr h)
        exact List.mem_cons_of_mem _ (hf.2.resolve_left h2n)
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ((memNat_eq_true_iff _ _).mp (List.mem_filter.mp h).2)
  · intro t ht
    exact List.mem_cons_of_mem _ ((memNat_eq_true_iff _ _).mp (List.mem_filter.mp ht).2)
  · intro r hr ht
    have ht_W := (List.mem_filter.mp ht).1
    have ht_C := (memNat_eq_true_iff _ _).mp (List.mem_filter.mp ht).2
    rcases List.mem_cons.mp hr with rfl | h
    · exact hrT_not_C ht_C
    · exact hwf.2.2.2.2.2.2.2 r (List.mem_filter.mp h).1 ht_W

/-- Every subinstance returned by `buildSubInsts` is well-formed when `W.WellFormed` and
`rT ∈ Tverts`. -/
theorem buildSubInsts_wellFormed {W : WorkInst} (hwf : W.WellFormed)
    {Tverts : List ℕ} {rT : ℕ} (hrT : rT ∈ Tverts) {sub : WorkInst}
    (hsub : sub ∈ buildSubInsts W Tverts rT) : sub.WellFormed := by
  obtain ⟨C, hC_ne, rfl⟩ := List.mem_map.mp hsub
  exact buildOneSubInst_wellFormed hwf hrT (List.mem_filter.mp hC_ne).1

/-- Edge filter predicate of `buildOneSubInst`. -/
private def subWorkPred (Tverts C : List ℕ) (e : WorkEdge) : Bool :=
  !(memNat e.1.1 Tverts && memNat e.1.2 Tverts) &&
  (memNat e.1.1 Tverts || memNat e.1.1 C) &&
  (memNat e.1.2 Tverts || memNat e.1.2 C)

/-- Exact parallel-edge-preserving injection from `buildOneSubInst`'s edges into `W.edges`. -/
private theorem exists_subWorkBack (W : WorkInst) (hwf : W.WellFormed)
    (Tverts C : List ℕ) (rT : ℕ) (hwf_s : (buildOneSubInst W Tverts rT C).WellFormed) :
    let sub := buildOneSubInst W Tverts rT C
    let M := W.toMRDSTInstance hwf
    let Ms := sub.toMRDSTInstance hwf_s
    ∃ back : Fin Ms.graph.edges.length → Fin M.graph.edges.length,
      Function.Injective back ∧
      (∀ j, subWorkPred Tverts C (W.edges[(back j).val]'(by
        rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (back j).isLt)) = true) ∧
      (∀ e : Fin M.graph.edges.length,
        subWorkPred Tverts C (W.edges[e.val]'(by
          rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact e.isLt)) = true →
        ∃ j, back j = e) ∧
      (∀ j,
        let e0 := W.edges[(back j).val]'(by
          rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (back j).isLt)
        Ms.graph.edges[j] =
          (if memNat e0.1.1 Tverts then rT else e0.1.1,
           if memNat e0.1.2 Tverts then rT else e0.1.2) ∧
        Ms.cost j = M.cost (back j) ∧
        (sub.edges[j.val]'(by
          rw [← WorkInst.toMRDSTInstance_edges_length sub hwf_s]; exact j.isLt)).2.2 = e0.2.2) := by
  intro sub M Ms
  obtain ⟨φ, hφ_eq⟩ := exists_list_filter_equiv W.edges (subWorkPred Tverts C)
  have hlen : Ms.graph.edges.length = (W.edges.filter (subWorkPred Tverts C)).length := by
    rw [WorkInst.toMRDSTInstance_edges_length, buildOneSubInst_edges, List.length_map]
    rfl
  let back : Fin Ms.graph.edges.length → Fin M.graph.edges.length := fun j =>
    let idx := (φ (finCongr hlen j)).1
    ⟨idx.val, by rw [WorkInst.toMRDSTInstance_edges_length]; exact idx.isLt⟩
  refine ⟨back, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have h1 : (φ (finCongr hlen a)).1 = (φ (finCongr hlen b)).1 :=
      Fin.ext (by simpa [back] using congrArg Fin.val hab)
    exact (finCongr hlen).injective (φ.injective (Subtype.ext h1))
  · intro j
    exact (φ (finCongr hlen j)).2
  · intro e he
    have he_lt : e.val < W.edges.length := by
      rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact e.isLt
    let j := (finCongr hlen).symm (φ.symm ⟨⟨e.val, he_lt⟩, he⟩)
    refine ⟨j, Fin.ext ?_⟩
    change (φ (finCongr hlen j)).1.val = e.val
    simp [j]
  · intro j
    have hj_lt : j.val < (W.edges.filter (subWorkPred Tverts C)).length := hlen ▸ j.isLt
    have hfilt_eq : (W.edges.filter (subWorkPred Tverts C))[j.val]'hj_lt =
        W.edges[(back j).val]'(by
          rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (back j).isLt) :=
      hφ_eq (finCongr hlen j)
    have hsub_get : sub.edges[j.val]'(by
        rw [← WorkInst.toMRDSTInstance_edges_length sub hwf_s]; exact j.isLt) =
        ((if memNat (W.edges[(back j).val]'(by
              rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (back j).isLt)).1.1 Tverts
          then rT else (W.edges[(back j).val]'(by
              rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (back j).isLt)).1.1,
          if memNat (W.edges[(back j).val]'(by
              rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (back j).isLt)).1.2 Tverts
          then rT else (W.edges[(back j).val]'(by
              rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (back j).isLt)).1.2),
         (W.edges[(back j).val]'(by
              rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (back j).isLt)).2) := by
      simp only [sub, buildOneSubInst_edges, List.getElem_map]
      exact congrArg (fun e : WorkEdge =>
        ((if memNat e.1.1 Tverts then rT else e.1.1,
          if memNat e.1.2 Tverts then rT else e.1.2), e.2)) hfilt_eq
    refine ⟨?_, ?_, ?_⟩
    · have hj_s : j.val < sub.edges.length := by
        rw [← WorkInst.toMRDSTInstance_edges_length sub hwf_s]; exact j.isLt
      have hmap : Ms.graph.edges[j] = (sub.edges[j.val]'hj_s).1 := List.getElem_map _
      rw [hmap, hsub_get]
    · change ((sub.edges[j.val]'(by
        rw [← WorkInst.toMRDSTInstance_edges_length sub hwf_s]; exact j.isLt)).2.1 : ℝ) = _
      rw [hsub_get]; rfl
    · rw [hsub_get]

/-- Helper: congruence of `Feasible` across equal `WorkInst`s. -/
private theorem toMRDSTInstance_feasible_congr {W₁ W₂ : WorkInst} (h : W₁ = W₂)
    (h₁ : W₁.WellFormed) (h₂ : W₂.WellFormed) :
    (W₁.toMRDSTInstance h₁).Feasible ↔ (W₂.toMRDSTInstance h₂).Feasible := by
  subst h; rfl

/-- Helper: congruence of `optCost` across equal `WorkInst`s. -/
private theorem toMRDSTInstance_optCost_congr {W₁ W₂ : WorkInst} (h : W₁ = W₂)
    (h₁ : W₁.WellFormed) (h₂ : W₂.WellFormed) :
    (W₁.toMRDSTInstance h₁).optCost = (W₂.toMRDSTInstance h₂).optCost := by
  subst h; rfl

/-- Helper: folding `orMask` over masks representing `F_i` represents the union `F₀ ∪ ⋃ F_i`. -/
private theorem maskRepresents_foldl_orMask {W : WorkInst} {hwf : W.WellFormed} {m₀ : ℕ}
    {acc : List Bool} {F₀ : Finset (Fin (W.toMRDSTInstance hwf).graph.edges.length)}
    (hacc : MaskRepresents W hwf m₀ acc F₀)
    {ms : List (List Bool)}
    {Fs : List (Finset (Fin (W.toMRDSTInstance hwf).graph.edges.length))}
    (hlen : ms.length = Fs.length)
    (hrep : ∀ (i : ℕ) (hi : i < ms.length),
      MaskRepresents W hwf m₀ (ms[i]'hi) (Fs[i]'(hlen ▸ hi))) :
    MaskRepresents W hwf m₀ (ms.foldl orMask acc) (Fs.foldl (· ∪ ·) F₀) := by
  induction ms generalizing acc F₀ Fs with
  | nil =>
    cases Fs with
    | nil => exact hacc
    | cons _ _ => simp at hlen
  | cons m rest ih =>
    cases Fs with
    | nil => simp at hlen
    | cons F Frest =>
      simp only [List.foldl_cons]
      have h0 := hrep 0 (Nat.zero_lt_succ _)
      have hnext := maskRepresents_orMask hacc h0
      exact ih hnext (by simpa using hlen) fun i hi =>
        hrep (i + 1) (Nat.succ_lt_succ hi)

/-- Standalone backward OPT-subadditivity half of `buildSubInsts_merge_spec`, parametrized over
`ne` to avoid unfolding `weakCompsAfter` during `isDefEq`. -/
private theorem buildSubInsts_merge_bwd (W : WorkInst) (hwf : W.WellFormed)
    (Tverts : List ℕ) (rT : ℕ) (hrT_T : rT ∈ Tverts)
    (ne : List (List ℕ))
    (hne_comps : ∀ i : Fin ne.length,
      ne[i] ∈ weakCompsAfter W.verts (W.edges.map Prod.fst) Tverts)
    (hsubs_ne : buildSubInsts W Tverts rT = ne.map (buildOneSubInst W Tverts rT))
    (hne_disj' : ∀ i₁ i₂ : Fin ne.length, i₁ ≠ i₂ →
      Disjoint (ne[i₁]).toFinset (ne[i₂]).toFinset)
    (hF : (W.toMRDSTInstance hwf).Feasible) :
    let M := W.toMRDSTInstance hwf
    let subs := buildSubInsts W Tverts rT
    (∀ (i : ℕ) (hi : i < subs.length),
      ((subs[i]'hi).toMRDSTInstance
        (buildSubInsts_wellFormed hwf hrT_T (List.getElem_mem hi))).Feasible) ∧
    (∑ i : Fin subs.length,
      ((subs[i.val]'i.isLt).toMRDSTInstance
        (buildSubInsts_wellFormed hwf hrT_T (List.getElem_mem i.isLt))).optCost) ≤ M.optCost := by
  intro M subs
  classical
  have hwc := weakCompsAfter_spec W.verts (W.edges.map Prod.fst) Tverts hwf.1
    (fun e he => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hwf.2.1 x hx)
  have hlen_ne' : subs.length = ne.length := by simp [subs, hsubs_ne]
  have hback_ex' : ∀ i : Fin ne.length,
      let C := ne[i]
      let hwf_i := buildOneSubInst_wellFormed hwf hrT_T (hne_comps i)
      ∃ b : Fin ((buildOneSubInst W Tverts rT C).toMRDSTInstance hwf_i).graph.edges.length →
          Fin M.graph.edges.length,
        Function.Injective b ∧
        (∀ j, subWorkPred Tverts C (W.edges[(b j).val]'(by
          rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (b j).isLt)) = true) ∧
        (∀ e : Fin M.graph.edges.length,
          subWorkPred Tverts C (W.edges[e.val]'(by
            rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact e.isLt)) = true →
          ∃ j, b j = e) ∧
        (∀ j,
          let e0 := W.edges[(b j).val]'(by
            rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (b j).isLt)
          ((buildOneSubInst W Tverts rT C).toMRDSTInstance hwf_i).graph.edges[j] =
            (if memNat e0.1.1 Tverts then rT else e0.1.1,
             if memNat e0.1.2 Tverts then rT else e0.1.2) ∧
          ((buildOneSubInst W Tverts rT C).toMRDSTInstance hwf_i).cost j = M.cost (b j) ∧
          ((buildOneSubInst W Tverts rT C).edges[j.val]'(by
            rw [← WorkInst.toMRDSTInstance_edges_length _ hwf_i]; exact j.isLt)).2.2 = e0.2.2) :=
    fun i => exists_subWorkBack W hwf Tverts ne[i] rT _
  choose b hb_inj hb_pred hb_surj hb_get using hback_ex'
  have hdisj_b : ∀ (i₁ i₂ : Fin ne.length), i₁ ≠ i₂ → ∀ j₁ j₂, b i₁ j₁ ≠ b i₂ j₂ := by
    intro i₁ i₂ hne j₁ j₂ heq
    have hp₁ := hb_pred i₁ j₁
    have hp₂ := hb_pred i₂ j₂
    rw [← heq] at hp₂
    simp only [subWorkPred, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      Bool.or_eq_true, memNat_eq_true_iff] at hp₁ hp₂
    have hd := Finset.disjoint_left.mp (hne_disj' i₁ i₂ hne)
    rcases hp₁.1.2 with h1T | h1C₁
    · have h2nT : (W.edges[(b i₁ j₁).val]'(by
          rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (b i₁ j₁).isLt)).1.2 ∉
          Tverts := fun h2T => by
        rcases hp₁.1.1 with h | h
        · exact Bool.noConfusion (((memNat_eq_true_iff _ _).mpr h1T).symm.trans h)
        · exact Bool.noConfusion (((memNat_eq_true_iff _ _).mpr h2T).symm.trans h)
      exact hd (List.mem_toFinset.mpr (hp₁.2.resolve_left h2nT))
        (List.mem_toFinset.mpr (hp₂.2.resolve_left h2nT))
    · have h1nT : (W.edges[(b i₁ j₁).val]'(by
          rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (b i₁ j₁).isLt)).1.1 ∉
          Tverts := fun h1T =>
        (Finset.mem_sdiff.mp (subset_of_mem_weakComponentsAfterRemoval
          (hwc.1 _ (hne_comps i₁)).2.2
          (List.mem_toFinset.mpr h1C₁))).2 (List.mem_toFinset.mpr h1T)
      exact hd (List.mem_toFinset.mpr h1C₁)
        (List.mem_toFinset.mpr (hp₂.1.2.resolve_left h1nT))
  obtain ⟨F_opt, hF_opt, hopt_eq⟩ := M.exists_opt_solution hF
  rw [MRDSTInstance.isFeasible_iff M F_opt] at hF_opt
  have hsub_get : ∀ i : Fin ne.length,
      subs[i.val]'(hlen_ne'.symm ▸ i.isLt) = buildOneSubInst W Tverts rT ne[i] := fun i => by
    simp [subs, hsubs_ne]
  let Frest : ∀ i : Fin ne.length,
      Finset (Fin ((buildOneSubInst W Tverts rT ne[i]).toMRDSTInstance
        (buildOneSubInst_wellFormed hwf hrT_T (hne_comps i))).graph.edges.length) := fun i =>
    Finset.univ.filter fun j => b i j ∈ F_opt
  have hrest_feas : ∀ i : Fin ne.length,
      ((buildOneSubInst W Tverts rT ne[i]).toMRDSTInstance
        (buildOneSubInst_wellFormed hwf hrT_T (hne_comps i))).IsFeasible (Frest i) := by
    intro i
    let C := ne[i]
    let hwf_i := buildOneSubInst_wellFormed hwf hrT_T (hne_comps i)
    let Ms := (buildOneSubInst W Tverts rT C).toMRDSTInstance hwf_i
    have hC_in := (hwc.1 C (hne_comps i)).2.2
    rw [MRDSTInstance.isFeasible_iff Ms (Frest i)]
    intro t ht
    have ht_W : t ∈ M.terminals := by
      simp only [Ms, WorkInst.toMRDSTInstance_terminals, buildOneSubInst_terminals,
        List.mem_toFinset, List.mem_filter] at ht
      exact List.mem_toFinset.mpr ht.1
    have ht_C : t ∈ C := by
      simp only [Ms, WorkInst.toMRDSTInstance_terminals, buildOneSubInst_terminals,
        List.mem_toFinset, List.mem_filter, memNat_eq_true_iff] at ht
      exact ht.2
    obtain ⟨r, hr, hreach⟩ := hF_opt t ht_W
    obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp hreach
    have hwalk_rest : ∀ (a : ℕ) (l : List (Fin M.graph.edges.length)),
        IsDiwalk M.graph F_opt a t l →
        (∃ r' ∈ Ms.roots, Reachable Ms.graph (Frest i) r' t) ∨
        (a ∈ C ∧ Reachable Ms.graph (Frest i) a t) := by
      intro a l hl
      induction l generalizing a with
      | nil =>
        rw [isDiwalk_nil] at hl; subst hl
        exact Or.inr ⟨ht_C, Reachable.refl _ _ _⟩
      | cons e es ih =>
        rw [isDiwalk_cons] at hl
        rcases ih _ hl.2.2 with hdone | ⟨hbC, hreach_b⟩
        · exact Or.inl hdone
        · have hb_nT : (M.graph.edges[e]).2 ∉ Tverts := fun hbT =>
            (Finset.mem_sdiff.mp (subset_of_mem_weakComponentsAfterRemoval hC_in
              (List.mem_toFinset.mpr hbC))).2 (List.mem_toFinset.mpr hbT)
          have he_lt : e.val < W.edges.length := by
            rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact e.isLt
          have hMe_eq : M.graph.edges[e] = (W.edges[e.val]'he_lt).1 := List.getElem_map _
          by_cases haT : a ∈ Tverts
          · have hpred : subWorkPred Tverts C (W.edges[e.val]'he_lt) = true := by
              simp only [subWorkPred, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
                Bool.or_eq_true, memNat_eq_true_iff]
              have h1 : (W.edges[e.val]'he_lt).1.1 = a := by rw [← hMe_eq]; exact hl.2.1
              have h2 : (W.edges[e.val]'he_lt).1.2 = (M.graph.edges[e]).2 := by rw [← hMe_eq]
              refine ⟨⟨Or.inr ?_, Or.inl (h1.symm ▸ haT)⟩, Or.inr (h2.symm ▸ hbC)⟩
              cases hm : memNat (W.edges[e.val]'he_lt).1.2 Tverts with
              | false => rfl
              | true => exact (hb_nT (h2 ▸ (memNat_eq_true_iff _ _).mp hm)).elim
            obtain ⟨j, hj⟩ := hb_surj i e hpred
            have hj_in : j ∈ Frest i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm ▸ hl.1⟩
            have hj_ge := (hb_get i j).1
            have hstep_e : Ms.graph.edges[j] = (rT, (M.graph.edges[e]).2) := by
              rw [hj_ge]
              have he0 : W.edges[(b i j).val]'(by
                  rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (b i j).isLt) =
                  W.edges[e.val]'he_lt := by congr 1; exact congrArg Fin.val hj
              rw [he0]
              have h1 : (W.edges[e.val]'he_lt).1.1 = a := by rw [← hMe_eq]; exact hl.2.1
              have h2 : (W.edges[e.val]'he_lt).1.2 = (M.graph.edges[e]).2 := by rw [← hMe_eq]
              have h1b : memNat (W.edges[e.val]'he_lt).1.1 Tverts = true :=
                (memNat_eq_true_iff _ _).mpr (h1.symm ▸ haT)
              have h2b : memNat (W.edges[e.val]'he_lt).1.2 Tverts = false := by
                cases hm : memNat (W.edges[e.val]'he_lt).1.2 Tverts with
                | false => rfl
                | true => exact (hb_nT (h2 ▸ (memNat_eq_true_iff _ _).mp hm)).elim
              rw [h1b, h2b]
              exact Prod.ext rfl h2
            have hrT_root : rT ∈ Ms.roots := by
              simp [Ms, WorkInst.toMRDSTInstance_roots, buildOneSubInst_roots]
            have hstep : Reachable Ms.graph (Frest i) rT (M.graph.edges[e]).2 := by
              have hof := Reachable.of_edge (G := Ms.graph) hj_in
              rwa [hstep_e] at hof
            exact Or.inl ⟨rT, hrT_root, hstep.trans hreach_b⟩
          · have haC : a ∈ C := by
              have hmem_e := mem_weakComponent_of_edge M.valid hC_in (e := e)
                (by rw [hl.2.1]; simpa using haT) (by simpa using hb_nT)
              rw [hl.2.1] at hmem_e
              exact List.mem_toFinset.mp (hmem_e.mpr (List.mem_toFinset.mpr hbC))
            have hpred : subWorkPred Tverts C (W.edges[e.val]'he_lt) = true := by
              simp only [subWorkPred, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
                Bool.or_eq_true, memNat_eq_true_iff]
              have h1 : (W.edges[e.val]'he_lt).1.1 = a := by rw [← hMe_eq]; exact hl.2.1
              have h2 : (W.edges[e.val]'he_lt).1.2 = (M.graph.edges[e]).2 := by rw [← hMe_eq]
              refine ⟨⟨Or.inr ?_, Or.inr (h1.symm ▸ haC)⟩, Or.inr (h2.symm ▸ hbC)⟩
              cases hm : memNat (W.edges[e.val]'he_lt).1.2 Tverts with
              | false => rfl
              | true => exact (hb_nT (h2 ▸ (memNat_eq_true_iff _ _).mp hm)).elim
            obtain ⟨j, hj⟩ := hb_surj i e hpred
            have hj_in : j ∈ Frest i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm ▸ hl.1⟩
            have hj_ge := (hb_get i j).1
            have hstep_e : Ms.graph.edges[j] = (a, (M.graph.edges[e]).2) := by
              rw [hj_ge]
              have he0 : W.edges[(b i j).val]'(by
                  rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (b i j).isLt) =
                  W.edges[e.val]'he_lt := by congr 1; exact congrArg Fin.val hj
              rw [he0]
              have h1 : (W.edges[e.val]'he_lt).1.1 = a := by rw [← hMe_eq]; exact hl.2.1
              have h2 : (W.edges[e.val]'he_lt).1.2 = (M.graph.edges[e]).2 := by rw [← hMe_eq]
              have h1b : memNat (W.edges[e.val]'he_lt).1.1 Tverts = false := by
                cases hm : memNat (W.edges[e.val]'he_lt).1.1 Tverts with
                | false => rfl
                | true => exact (haT (h1 ▸ (memNat_eq_true_iff _ _).mp hm)).elim
              have h2b : memNat (W.edges[e.val]'he_lt).1.2 Tverts = false := by
                cases hm : memNat (W.edges[e.val]'he_lt).1.2 Tverts with
                | false => rfl
                | true => exact (hb_nT (h2 ▸ (memNat_eq_true_iff _ _).mp hm)).elim
              rw [h1b, h2b]
              exact Prod.ext h1 h2
            have hstep : Reachable Ms.graph (Frest i) a (M.graph.edges[e]).2 := by
              have hof := Reachable.of_edge (G := Ms.graph) hj_in
              rwa [hstep_e] at hof
            exact Or.inr ⟨haC, hstep.trans hreach_b⟩
    rcases hwalk_rest r p hp.isDiwalk with hdone | ⟨hrC, hreach_r⟩
    · exact hdone
    · refine ⟨r, ?_, hreach_r⟩
      simp only [Ms, WorkInst.toMRDSTInstance_roots, buildOneSubInst_roots, List.toFinset_cons,
        Finset.mem_insert, List.mem_toFinset, List.mem_filter, memNat_eq_true_iff]
      exact Or.inr ⟨List.mem_toFinset.mp hr, hrC⟩
  have hfeas_idx : ∀ (i : ℕ) (hi : i < subs.length),
      ((subs[i]'hi).toMRDSTInstance
        (buildSubInsts_wellFormed hwf hrT_T (List.getElem_mem hi))).Feasible := by
    intro i hi
    let i' : Fin ne.length := ⟨i, hlen_ne' ▸ hi⟩
    have hfe := (MRDSTInstance.feasible_iff_exists _).mpr ⟨Frest i', hrest_feas i'⟩
    exact (toMRDSTInstance_feasible_congr (hsub_get i') _ _).mpr hfe
  refine ⟨hfeas_idx, ?_⟩
  have hsum_cast :
      (∑ i : Fin subs.length,
        ((subs[i.val]'i.isLt).toMRDSTInstance
          (buildSubInsts_wellFormed hwf hrT_T (List.getElem_mem i.isLt))).optCost) =
      ∑ i : Fin ne.length,
        ((buildOneSubInst W Tverts rT ne[i]).toMRDSTInstance
          (buildOneSubInst_wellFormed hwf hrT_T (hne_comps i))).optCost :=
    Fintype.sum_equiv (finCongr hlen_ne') _ _ fun i =>
      toMRDSTInstance_optCost_congr (hsub_get (finCongr hlen_ne' i)) _ _
  rw [hsum_cast]
  have hdisj_rest : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin ne.length)) : Set (Fin ne.length))
      (fun i => (Frest i).image (b i)) := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨j₂, -, hjeq⟩ := Finset.mem_image.mp he₂
    exact hdisj_b i₁ i₂ hne j₁ j₂ hjeq.symm
  have hsub_Fopt : Finset.univ.biUnion (fun i => (Frest i).image (b i)) ⊆ F_opt := by
    intro e he
    obtain ⟨i, -, hei⟩ := Finset.mem_biUnion.mp he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hei
    exact (Finset.mem_filter.mp hj).2
  calc ∑ i : Fin ne.length,
          ((buildOneSubInst W Tverts rT ne[i]).toMRDSTInstance _).optCost
      ≤ ∑ i : Fin ne.length,
          edgeSetCost ((buildOneSubInst W Tverts rT ne[i]).toMRDSTInstance _).cost
            (Frest i) :=
        Finset.sum_le_sum fun i _ => MRDSTInstance.optCost_le (hrest_feas i)
    _ = ∑ i : Fin ne.length, edgeSetCost M.cost ((Frest i).image (b i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [edgeSetCost_eq_sum, edgeSetCost_eq_sum,
          Finset.sum_image (fun _ _ _ _ h => hb_inj i h)]
        exact Finset.sum_congr rfl fun j _ => (hb_get i j).2.1
    _ = edgeSetCost M.cost (Finset.univ.biUnion fun i => (Frest i).image (b i)) := by
        rw [edgeSetCost_eq_sum, Finset.sum_biUnion hdisj_rest]
        exact Finset.sum_congr rfl fun i _ => edgeSetCost_eq_sum M.cost _
    _ ≤ edgeSetCost M.cost F_opt := edgeSetCost_mono M.cost_nonneg hsub_Fopt
    _ = M.optCost := hopt_eq

/-- Standalone forward bitmask-merging half of `buildSubInsts_merge_spec`, parametrized over
`comps` and `nonEmpty` to avoid unfolding `weakCompsAfter` during `isDefEq`. -/
private theorem buildSubInsts_merge_fwd (W : WorkInst) (hwf : W.WellFormed)
    (costs : List ℕ) (hids : W.OrigIdsValid costs)
    (Tverts Tids : List ℕ) (rT : ℕ) (hrT_T : rT ∈ Tverts)
    (arbEdges : Finset (Fin (W.toMRDSTInstance hwf).graph.edges.length))
    (harb_in : ∀ e ∈ arbEdges,
      ((W.toMRDSTInstance hwf).graph.edges[e]).1 ∈ Tverts ∧
      ((W.toMRDSTInstance hwf).graph.edges[e]).2 ∈ Tverts)
    (harb_reach : ∀ v ∈ Tverts,
      ∃ r ∈ (W.toMRDSTInstance hwf).roots, Reachable (W.toMRDSTInstance hwf).graph arbEdges r v)
    (hTmask : MaskRepresents W hwf costs.length (maskOfIds costs.length Tids) arbEdges)
    (comps nonEmpty : List (List ℕ))
    (hcomps_finset : (comps.map List.toFinset).toFinset =
      weakComponentsAfterRemoval (W.toMRDSTInstance hwf).graph Tverts.toFinset)
    (hne_eq : nonEmpty = comps.filter fun C => W.terminals.any fun t => memNat t C)
    (hne_mem_comps : ∀ i : Fin nonEmpty.length,
      nonEmpty[i] ∈ weakCompsAfter W.verts (W.edges.map Prod.fst) Tverts)
    (hsubs_eq : buildSubInsts W Tverts rT = nonEmpty.map (buildOneSubInst W Tverts rT))
    (hne_disj : ∀ i₁ i₂ : Fin nonEmpty.length, i₁ ≠ i₂ →
      Disjoint (nonEmpty[i₁]).toFinset (nonEmpty[i₂]).toFinset)
    (masks : List (List Bool))
    (hmlen : masks.length = (buildSubInsts W Tverts rT).length)
    (hF_ex : ∀ (i : ℕ) (hi : i < (buildSubInsts W Tverts rT).length),
      let hwf_i := buildSubInsts_wellFormed hwf hrT_T (List.getElem_mem hi)
      ∃ F_i : Finset (Fin (((buildSubInsts W Tverts rT)[i]'hi).toMRDSTInstance
          hwf_i).graph.edges.length),
        MaskRepresents ((buildSubInsts W Tverts rT)[i]'hi) hwf_i costs.length
          (masks.getD i []) F_i ∧
        (((buildSubInsts W Tverts rT)[i]'hi).toMRDSTInstance hwf_i).IsFeasible F_i) :
    let M := W.toMRDSTInstance hwf
    let mergedMask := masks.foldl orMask (maskOfIds costs.length Tids)
    ∃ Fmerged : Finset (Fin M.graph.edges.length),
      MaskRepresents W hwf costs.length mergedMask Fmerged ∧
      M.IsFeasible Fmerged ∧
      (maskCost costs mergedMask : ℝ) =
        edgeSetCost M.cost arbEdges +
          (masks.map fun m => (maskCost costs m : ℝ)).sum := by
  intro M
  classical
  let subs := buildSubInsts W Tverts rT
  have hwc := weakCompsAfter_spec W.verts (W.edges.map Prod.fst) Tverts hwf.1
    (fun e he => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hwf.2.1 x hx)
  have hlen_ne : (buildSubInsts W Tverts rT).length = nonEmpty.length := by simp [hsubs_eq]
  -- Choose exact `back` map for each index `i : Fin nonEmpty.length`.
  have hback_ex : ∀ i : Fin nonEmpty.length,
      let C := nonEmpty[i]
      let hwf_i := buildOneSubInst_wellFormed hwf hrT_T (hne_mem_comps i)
      ∃ back : Fin ((buildOneSubInst W Tverts rT C).toMRDSTInstance hwf_i).graph.edges.length →
          Fin M.graph.edges.length,
        Function.Injective back ∧
        (∀ j, subWorkPred Tverts C (W.edges[(back j).val]'(by
          rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (back j).isLt)) = true) ∧
        (∀ e : Fin M.graph.edges.length,
          subWorkPred Tverts C (W.edges[e.val]'(by
            rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact e.isLt)) = true →
          ∃ j, back j = e) ∧
        (∀ j,
          let e0 := W.edges[(back j).val]'(by
            rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (back j).isLt)
          ((buildOneSubInst W Tverts rT C).toMRDSTInstance hwf_i).graph.edges[j] =
            (if memNat e0.1.1 Tverts then rT else e0.1.1,
             if memNat e0.1.2 Tverts then rT else e0.1.2) ∧
          ((buildOneSubInst W Tverts rT C).toMRDSTInstance hwf_i).cost j = M.cost (back j) ∧
          ((buildOneSubInst W Tverts rT C).edges[j.val]'(by
            rw [← WorkInst.toMRDSTInstance_edges_length _ hwf_i]; exact j.isLt)).2.2 = e0.2.2) :=
    fun i => exists_subWorkBack W hwf Tverts nonEmpty[i] rT _
  choose back hback_inj hback_pred hback_surj hback_get using hback_ex
  have hdisj_arb : ∀ (i : Fin nonEmpty.length) (j), back i j ∉ arbEdges := by
    intro i j he
    have hp := hback_pred i j
    simp only [subWorkPred, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hp
    have hin := harb_in (back i j) he
    have he_lt : (back i j).val < W.edges.length := by
      rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (back i j).isLt
    have hge : M.graph.edges[back i j] = (W.edges[(back i j).val]'he_lt).1 := List.getElem_map _
    rw [hge] at hin
    have h1 : memNat (W.edges[(back i j).val]'he_lt).1.1 Tverts = true :=
      (memNat_eq_true_iff _ _).mpr hin.1
    have h2 : memNat (W.edges[(back i j).val]'he_lt).1.2 Tverts = true :=
      (memNat_eq_true_iff _ _).mpr hin.2
    rcases hp.1.1 with h | h
    · rw [h1] at h; cases h
    · rw [h2] at h; cases h
  have hdisj_comp : ∀ (i₁ i₂ : Fin nonEmpty.length), i₁ ≠ i₂ →
      ∀ j₁ j₂, back i₁ j₁ ≠ back i₂ j₂ := by
    intro i₁ i₂ hne j₁ j₂ heq
    have hp₁ := hback_pred i₁ j₁
    have hp₂ := hback_pred i₂ j₂
    rw [← heq] at hp₂
    simp only [subWorkPred, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      Bool.or_eq_true, memNat_eq_true_iff] at hp₁ hp₂
    have hd := Finset.disjoint_left.mp (hne_disj i₁ i₂ hne)
    rcases hp₁.1.2 with h1T | h1C₁
    · have h2nT : (W.edges[(back i₁ j₁).val]'(by
          rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (back i₁ j₁).isLt)).1.2 ∉
          Tverts := fun h2T => by
        rcases hp₁.1.1 with h | h
        · exact Bool.noConfusion (((memNat_eq_true_iff _ _).mpr h1T).symm.trans h)
        · exact Bool.noConfusion (((memNat_eq_true_iff _ _).mpr h2T).symm.trans h)
      have h2C₁ := hp₁.2.resolve_left h2nT
      have h2C₂ := hp₂.2.resolve_left h2nT
      exact hd (List.mem_toFinset.mpr h2C₁) (List.mem_toFinset.mpr h2C₂)
    · have h1nT : (W.edges[(back i₁ j₁).val]'(by
          rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (back i₁ j₁).isLt)).1.1 ∉
          Tverts := fun h1T =>
        (Finset.mem_sdiff.mp (subset_of_mem_weakComponentsAfterRemoval
          (hwc.1 _ (hne_mem_comps i₁)).2.2
          (List.mem_toFinset.mpr h1C₁))).2 (List.mem_toFinset.mpr h1T)
      have h1C₂ := hp₂.1.2.resolve_left h1nT
      exact hd (List.mem_toFinset.mpr h1C₁) (List.mem_toFinset.mpr h1C₂)
  choose F_of hrep_of hfeas_of using fun (i : Fin nonEmpty.length) =>
    hF_ex i.val (hlen_ne.symm ▸ i.isLt)
  have hsub_get : ∀ i : Fin nonEmpty.length,
      (buildSubInsts W Tverts rT)[i.val]'(hlen_ne.symm ▸ i.isLt) =
        buildOneSubInst W Tverts rT nonEmpty[i] := fun i => by
    simp [hsubs_eq]
  have hlen_sub : ∀ i : Fin nonEmpty.length,
      (subs[i.val]'(hlen_ne.symm ▸ i.isLt)).edges.length =
      (buildOneSubInst W Tverts rT nonEmpty[i]).edges.length :=
    fun i => congrArg (fun x => x.edges.length) (hsub_get i)
  let castJ (i : Fin nonEmpty.length)
      (j : Fin ((subs[i.val]'(hlen_ne.symm ▸ i.isLt)).toMRDSTInstance
        (buildSubInsts_wellFormed hwf hrT_T (List.getElem_mem _))).graph.edges.length) :
      Fin ((buildOneSubInst W Tverts rT nonEmpty[i]).toMRDSTInstance
        (buildOneSubInst_wellFormed hwf hrT_T (hne_mem_comps i))).graph.edges.length :=
    ⟨j.val, by
      have hj1 : j.val < (subs[i.val]'(hlen_ne.symm ▸ i.isLt)).edges.length := by
        rw [← WorkInst.toMRDSTInstance_edges_length]; exact j.isLt
      rw [hlen_sub i] at hj1
      have hlen2 := WorkInst.toMRDSTInstance_edges_length
        (buildOneSubInst W Tverts rT nonEmpty[i])
        (buildOneSubInst_wellFormed hwf hrT_T (hne_mem_comps i))
      omega⟩
  let Flift : Fin nonEmpty.length → Finset (Fin M.graph.edges.length) := fun i =>
    (F_of i).image fun j => back i (castJ i j)
  let Fmerged : Finset (Fin M.graph.edges.length) :=
    arbEdges ∪ Finset.univ.biUnion Flift
  have hrep_lift : ∀ i : Fin nonEmpty.length,
      MaskRepresents W hwf costs.length (masks[i.val]'(by omega)) (Flift i) := by
    intro i
    have hgetD : masks.getD i.val [] = masks[i.val]'(by omega) :=
      List.getD_eq_getElem _ _ (by omega)
    have hri := hrep_of i
    rw [hgetD] at hri
    refine ⟨hri.1, fun id => ?_⟩
    rw [hri.2 id]
    constructor
    · rintro ⟨j, hjF, hid⟩
      refine ⟨back i (castJ i j), Finset.mem_image.mpr ⟨j, hjF, rfl⟩, ?_⟩
      have h3 := (hback_get i (castJ i j)).2.2
      rw [← h3]
      have heq_sub : (buildOneSubInst W Tverts rT nonEmpty[i]).edges =
          (subs[i.val]'(hlen_ne.symm ▸ i.isLt)).edges := congrArg WorkInst.edges (hsub_get i).symm
      have hget_e := congrArg (fun xs => (xs.getD j.val ((0, 0), (0, 0))).2.2) heq_sub
      rw [List.getD_eq_getElem _ _ (by
            rw [← WorkInst.toMRDSTInstance_edges_length]; exact (castJ i j).isLt),
        List.getD_eq_getElem _ _ (by
            rw [← WorkInst.toMRDSTInstance_edges_length]; exact j.isLt)] at hget_e
      exact hget_e.trans hid
    · rintro ⟨e, heF, hid⟩
      obtain ⟨j, hjF, rfl⟩ := Finset.mem_image.mp heF
      refine ⟨j, hjF, ?_⟩
      have h3 := (hback_get i (castJ i j)).2.2
      have heq_sub : (buildOneSubInst W Tverts rT nonEmpty[i]).edges =
          (subs[i.val]'(hlen_ne.symm ▸ i.isLt)).edges := congrArg WorkInst.edges (hsub_get i).symm
      have hget_e := congrArg (fun xs => (xs.getD j.val ((0, 0), (0, 0))).2.2) heq_sub
      rw [List.getD_eq_getElem _ _ (by
            rw [← WorkInst.toMRDSTInstance_edges_length]; exact (castJ i j).isLt),
        List.getD_eq_getElem _ _ (by
            rw [← WorkInst.toMRDSTInstance_edges_length]; exact j.isLt)] at hget_e
      exact hget_e.symm.trans (h3.trans hid)
  let Fs_list : List (Finset (Fin M.graph.edges.length)) := List.ofFn Flift
  have hfold_eq : Fs_list.foldl (· ∪ ·) arbEdges = Fmerged := by
    have hgen : ∀ (l : List (Finset (Fin M.graph.edges.length)))
        (acc : Finset (Fin M.graph.edges.length)),
        l.foldl (· ∪ ·) acc = acc ∪ l.toFinset.biUnion id := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc
        rw [List.foldl_cons, ih, List.toFinset_cons, Finset.biUnion_insert]
        ext e; simp
    rw [hgen]
    ext e
    simp only [Fmerged, Fs_list, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset,
      List.mem_ofFn, Finset.mem_univ, true_and, id_eq]
    constructor
    · rintro (h | ⟨S, ⟨i, rfl⟩, heS⟩); exacts [Or.inl h, Or.inr ⟨i, heS⟩]
    · rintro (h | ⟨i, heS⟩); exacts [Or.inl h, Or.inr ⟨Flift i, ⟨i, rfl⟩, heS⟩]
  have hrep_merged : MaskRepresents W hwf costs.length
      (masks.foldl orMask (maskOfIds costs.length Tids)) Fmerged := by
    rw [← hfold_eq]
    exact maskRepresents_foldl_orMask hTmask
      (by simp [Fs_list, hmlen, hlen_ne])
      (fun i hi => by
        have hi' : i < nonEmpty.length := by omega
        simpa [Fs_list] using hrep_lift ⟨i, hi'⟩)
  have hfeas_merged : M.IsFeasible Fmerged := by
    rw [MRDSTInstance.isFeasible_iff M Fmerged]
    intro t ht
    by_cases htT : t ∈ Tverts
    · obtain ⟨r, hr, hreach⟩ := harb_reach t htT
      exact ⟨r, hr, hreach.mono Finset.subset_union_left⟩
    · have ht_sd : t ∈ vertexFinset M.graph \ Tverts.toFinset :=
        Finset.mem_sdiff.mpr ⟨mem_vertexFinset.mpr (M.terminals_sub t ht), by simpa using htT⟩
      obtain ⟨C', hC'_in, htC'⟩ := exists_mem_weakComponentsAfterRemoval ht_sd
      have hC'_mem : C' ∈ comps.map List.toFinset := by
        rw [← List.mem_toFinset, hcomps_finset]; exact hC'_in
      obtain ⟨C, hC_comps, rfl⟩ := List.mem_map.mp hC'_mem
      have hC_ne : C ∈ nonEmpty := by
        rw [hne_eq]
        exact List.mem_filter.mpr ⟨hC_comps, List.any_eq_true.mpr
          ⟨t, List.mem_toFinset.mp ht, (memNat_eq_true_iff _ _).mpr (List.mem_toFinset.mp htC')⟩⟩
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hC_ne
      let i : Fin nonEmpty.length := ⟨idx, hidx_lt⟩
      have hCi : nonEmpty[i] = C := hidx_eq
      have hsub_feas := hfeas_of i
      rw [MRDSTInstance.isFeasible_iff _ _] at hsub_feas
      have hi_sub : i.val < subs.length := hlen_ne.symm ▸ i.isLt
      let hwf_si := buildSubInsts_wellFormed hwf hrT_T (List.getElem_mem hi_sub)
      have ht_sub : t ∈ ((subs[i.val]'hi_sub).toMRDSTInstance hwf_si).terminals := by
        simp only [subs, WorkInst.toMRDSTInstance_terminals, hsub_get i, buildOneSubInst_terminals,
          List.mem_toFinset, List.mem_filter, memNat_eq_true_iff, hCi]
        exact ⟨List.mem_toFinset.mp ht, List.mem_toFinset.mp htC'⟩
      obtain ⟨r', hr', hreach'⟩ := hsub_feas t ht_sub
      obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp hreach'
      have hrT_not_C : rT ∉ C := fun h =>
        (Finset.mem_sdiff.mp (subset_of_mem_weakComponentsAfterRemoval hC'_in
          (List.mem_toFinset.mpr h))).2 (List.mem_toFinset.mpr hrT_T)
      have hlift_walk : ∀ (a : ℕ)
          (l : List (Fin ((subs[i.val]'hi_sub).toMRDSTInstance hwf_si).graph.edges.length)),
          IsDiwalk ((subs[i.val]'hi_sub).toMRDSTInstance hwf_si).graph (F_of i) a t l →
          (a = rT ∨ ∃ r ∈ M.roots, Reachable M.graph Fmerged r a) →
          ∃ r ∈ M.roots, Reachable M.graph Fmerged r t := by
        intro a l hl ha
        induction l generalizing a with
        | nil =>
          rw [isDiwalk_nil] at hl; subst hl
          rcases ha with rfl | hreach
          · exact (htT hrT_T).elim
          · exact hreach
        | cons j js ih =>
          rw [isDiwalk_cons] at hl
          let j' := castJ i j
          have he_mem : back i j' ∈ Fmerged :=
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, hl.1, rfl⟩⟩)
          have hge_sub : ((subs[i.val]'hi_sub).toMRDSTInstance hwf_si).graph.edges[j] =
              ((buildOneSubInst W Tverts rT nonEmpty[i]).toMRDSTInstance
                (buildOneSubInst_wellFormed hwf hrT_T (hne_mem_comps i))).graph.edges[j'] := by
            have heq_e := congrArg (fun w : WorkInst => w.toGraph.edges) (hsub_get i)
            have hget := congrArg (fun xs => xs.getD j.val (0, 0)) heq_e
            change ((subs[i.val]'hi_sub).toMRDSTInstance hwf_si).graph.edges.getD j.val (0, 0) =
              ((buildOneSubInst W Tverts rT nonEmpty[i]).toMRDSTInstance
                (buildOneSubInst_wellFormed hwf hrT_T (hne_mem_comps i))).graph.edges.getD
                j'.val (0, 0) at hget
            rw [List.getD_eq_getElem _ _ j.isLt, List.getD_eq_getElem _ _ j'.isLt] at hget
            exact hget
          have hge := hge_sub.trans (hback_get i j').1
          let e0 := W.edges[(back i j').val]'(by
            rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (back i j').isLt)
          have hMe : M.graph.edges[back i j'] = e0.1 := List.getElem_map _
          by_cases h2T : memNat e0.1.2 Tverts = true
          · have htgt_rT :
                (((subs[i.val]'hi_sub).toMRDSTInstance hwf_si).graph.edges[j]).2 = rT := by
              rw [hge]; simp only [e0, h2T, ↓reduceIte]
            exact ih _ (htgt_rT ▸ hl.2.2) (Or.inl rfl)
          · have htgt_e0 :
                (((subs[i.val]'hi_sub).toMRDSTInstance hwf_si).graph.edges[j]).2 = e0.1.2 := by
              rw [hge]; simp only [e0, h2T, Bool.false_eq_true, ↓reduceIte]
            by_cases h1T : memNat e0.1.1 Tverts = true
            · obtain ⟨r_u, hr_u, hreach_u⟩ :=
                harb_reach e0.1.1 ((memNat_eq_true_iff _ _).mp h1T)
              have hreach_v : Reachable M.graph Fmerged r_u e0.1.2 :=
                (hreach_u.mono Finset.subset_union_left).trans
                  (by rw [← hMe]; exact Reachable.of_edge he_mem)
              exact ih _ (htgt_e0 ▸ hl.2.2) (Or.inr ⟨r_u, hr_u, hreach_v⟩)
            · have hsrc_e0 : a = e0.1.1 := by
                have h1 := hl.2.1; rw [hge] at h1; simpa [e0, h1T] using h1.symm
              have hpred := hback_pred i j'
              simp only [subWorkPred, Bool.and_eq_true, Bool.or_eq_true,
                memNat_eq_true_iff] at hpred
              have haC : e0.1.1 ∈ C := by
                have h1in : e0.1.1 ∈ Tverts ∨ e0.1.1 ∈ nonEmpty[i] := hpred.1.2
                rw [hCi] at h1in
                exact h1in.resolve_left fun ht' => h1T ((memNat_eq_true_iff _ _).mpr ht')
              have ha_ne_rT : a ≠ rT := fun h => hrT_not_C (h ▸ hsrc_e0 ▸ haC)
              obtain ⟨r_u, hr_u, hreach_a⟩ := ha.resolve_left ha_ne_rT
              have hreach_v : Reachable M.graph Fmerged r_u e0.1.2 :=
                (hsrc_e0 ▸ hreach_a).trans (by rw [← hMe]; exact Reachable.of_edge he_mem)
              exact ih _ (htgt_e0 ▸ hl.2.2) (Or.inr ⟨r_u, hr_u, hreach_v⟩)
      have hr'_cond : r' = rT ∨ ∃ r ∈ M.roots, Reachable M.graph Fmerged r r' := by
        simp only [WorkInst.toMRDSTInstance_roots, hsub_get i, buildOneSubInst_roots,
          List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_filter] at hr'
        rcases hr' with rfl | ⟨hr'R, -⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨r', List.mem_toFinset.mpr hr'R, Reachable.refl _ _ _⟩
      exact hlift_walk r' p hp.isDiwalk hr'_cond
  have hcost_eq : (maskCost costs (masks.foldl orMask (maskOfIds costs.length Tids)) : ℝ) =
      edgeSetCost M.cost arbEdges + (masks.map fun m => (maskCost costs m : ℝ)).sum := by
    rw [maskCost_eq_edgeSetCost_of_represents hids hrep_merged]
    have hdisj_union : Disjoint arbEdges (Finset.univ.biUnion Flift) := by
      rw [Finset.disjoint_left]
      intro e he_a he_u
      obtain ⟨i, -, he_i⟩ := Finset.mem_biUnion.mp he_u
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp he_i
      exact hdisj_arb i _ he_a
    have hdisj_pair : Set.PairwiseDisjoint
        ((Finset.univ : Finset (Fin nonEmpty.length)) : Set (Fin nonEmpty.length)) Flift := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨j₂, -, hjeq⟩ := Finset.mem_image.mp he₂
      exact hdisj_comp i₁ i₂ hne _ _ hjeq.symm
    rw [edgeSetCost_union_of_disjoint M.cost hdisj_union]
    congr 1
    rw [edgeSetCost_eq_sum, Finset.sum_biUnion hdisj_pair]
    have hsum_i : ∑ i : Fin nonEmpty.length, ∑ e ∈ Flift i, M.cost e =
        ∑ i : Fin nonEmpty.length, (maskCost costs (masks[i.val]'(by omega)) : ℝ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← edgeSetCost_eq_sum, ← maskCost_eq_edgeSetCost_of_represents hids (hrep_lift i)]
    rw [hsum_i]
    have hlist_eq : (masks.map fun m => (maskCost costs m : ℝ)) =
        List.ofFn (fun i : Fin nonEmpty.length =>
          (maskCost costs (masks[i.val]'(by omega)) : ℝ)) := by
      apply List.ext_getElem (by simp [hmlen, hlen_ne])
      intro k hk1 hk2; simp
    rw [hlist_eq, List.sum_ofFn]
  exact ⟨Fmerged, hrep_merged, hfeas_merged, hcost_eq⟩

/-- Unified parallel-edge-exact **Lemmas 7 & 11** for `buildSubInsts W Tverts rT`:
given any separator edge set `arbEdges` supported inside `Tverts` whose vertices are all reachable
from `M.roots` via `arbEdges` and represented by `Tids`, proves:
1. Forward bitmask merging: folding `orMask` over `maskOfIds m₀ Tids` and feasible subinstance
   masks yields a feasible solution mask for `M` with exact additive cost.
2. Backward OPT subadditivity: if `M.Feasible`, every subinstance in `buildSubInsts W Tverts rT`
   is feasible and the sum of their `optCost`s is at most `M.optCost`. -/
theorem buildSubInsts_merge_spec (W : WorkInst) (hwf : W.WellFormed)
    (costs : List ℕ) (hids : W.OrigIdsValid costs)
    (Tverts Tids : List ℕ) (rT : ℕ) (hrT_T : rT ∈ Tverts)
    (arbEdges : Finset (Fin (W.toMRDSTInstance hwf).graph.edges.length))
    (harb_in : ∀ e ∈ arbEdges,
      ((W.toMRDSTInstance hwf).graph.edges[e]).1 ∈ Tverts ∧
      ((W.toMRDSTInstance hwf).graph.edges[e]).2 ∈ Tverts)
    (harb_reach : ∀ v ∈ Tverts,
      ∃ r ∈ (W.toMRDSTInstance hwf).roots, Reachable (W.toMRDSTInstance hwf).graph arbEdges r v)
    (hTmask : MaskRepresents W hwf costs.length (maskOfIds costs.length Tids) arbEdges) :
    let M := W.toMRDSTInstance hwf
    let subs := buildSubInsts W Tverts rT
    (∀ (masks : List (List Bool)),
      masks.length = subs.length →
      (∀ (i : ℕ) (hi : i < subs.length),
        let hwf_i := buildSubInsts_wellFormed hwf hrT_T (List.getElem_mem hi)
        ∃ F_i : Finset (Fin ((subs[i]'hi).toMRDSTInstance hwf_i).graph.edges.length),
          MaskRepresents (subs[i]'hi) hwf_i costs.length (masks.getD i []) F_i ∧
          ((subs[i]'hi).toMRDSTInstance hwf_i).IsFeasible F_i) →
      let mergedMask := masks.foldl orMask (maskOfIds costs.length Tids)
      ∃ Fmerged : Finset (Fin M.graph.edges.length),
        MaskRepresents W hwf costs.length mergedMask Fmerged ∧
        M.IsFeasible Fmerged ∧
        (maskCost costs mergedMask : ℝ) =
          edgeSetCost M.cost arbEdges +
            (masks.map fun m => (maskCost costs m : ℝ)).sum) ∧
    (M.Feasible →
      (∀ (i : ℕ) (hi : i < subs.length),
        ((subs[i]'hi).toMRDSTInstance
          (buildSubInsts_wellFormed hwf hrT_T (List.getElem_mem hi))).Feasible) ∧
      (∑ i : Fin subs.length,
        ((subs[i.val]'i.isLt).toMRDSTInstance
          (buildSubInsts_wellFormed hwf hrT_T (List.getElem_mem i.isLt))).optCost) ≤
        M.optCost) := by
  intro M subs
  classical
  have hwc := weakCompsAfter_spec W.verts (W.edges.map Prod.fst) Tverts hwf.1
    (fun e he => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hwf.2.1 x hx)
  let comps := weakCompsAfter W.verts (W.edges.map Prod.fst) Tverts
  let nonEmpty := comps.filter fun C => W.terminals.any fun t => memNat t C
  have hsubs_eq : subs = nonEmpty.map (buildOneSubInst W Tverts rT) := rfl
  have hne_mem_comps : ∀ i : Fin nonEmpty.length,
      nonEmpty[i] ∈ weakCompsAfter W.verts (W.edges.map Prod.fst) Tverts := fun i =>
    (List.mem_filter.mp (List.getElem_mem i.isLt)).1
  have hnd_ne : (nonEmpty.map List.toFinset).Nodup :=
    hwc.2.1.sublist (List.filter_sublist.map _)
  have hne_disj : ∀ i₁ i₂ : Fin nonEmpty.length, i₁ ≠ i₂ →
      Disjoint (nonEmpty[i₁]).toFinset (nonEmpty[i₂]).toFinset := by
    intro i₁ i₂ hne
    have hC₁ := (hwc.1 _ (hne_mem_comps i₁)).2.2
    have hC₂ := (hwc.1 _ (hne_mem_comps i₂)).2.2
    have hneq_set : (nonEmpty[i₁]).toFinset ≠ (nonEmpty[i₂]).toFinset := by
      intro heq
      have hidx := (hnd_ne.getElem_inj_iff (i := i₁.val) (j := i₂.val)
        (hi := by simp) (hj := by simp)).mp (by simpa using heq)
      exact hne (Fin.ext hidx)
    exact weakComponentsAfterRemoval_pairwiseDisjoint M.graph Tverts.toFinset hC₁ hC₂ hneq_set
  exact ⟨fun masks hmlen hF_ex =>
      buildSubInsts_merge_fwd W hwf costs hids Tverts Tids rT hrT_T arbEdges harb_in harb_reach
        hTmask comps nonEmpty hwc.2.2 rfl hne_mem_comps hsubs_eq hne_disj masks hmlen hF_ex,
    buildSubInsts_merge_bwd W hwf Tverts rT hrT_T nonEmpty hne_mem_comps hsubs_eq hne_disj⟩

/-! ### Planarity & Root-Count Corollaries for Single-Root and Multi-Root Recursive Calls -/

/-- For a single-rooted `PartialArborescence T`, every subinstance in `buildSubInsts W Tverts r₀`
preserves planarity and keeps `sub.roots = [r₀]`! -/
theorem buildSubInsts_isPlanar_single (W : WorkInst) (hwf : W.WellFormed)
    {r₀ : ℕ} (hR : W.roots = [r₀]) (hP : IsPlanar (W.toMRDSTInstance hwf).graph)
    (T : PartialArborescence (W.toMRDSTInstance hwf).graph r₀) (Tverts : List ℕ)
    (hTv_eq : Tverts.toFinset = T.verts) :
    ∀ sub ∈ buildSubInsts W Tverts r₀,
      ∃ hwf_s : sub.WellFormed,
        IsPlanar (sub.toMRDSTInstance hwf_s).graph ∧ sub.roots = [r₀] := by
  intro sub hsub
  have hr0_T : r₀ ∈ Tverts := List.mem_toFinset.mp (hTv_eq.symm ▸ T.root_mem)
  have hwf_s := buildSubInsts_wellFormed hwf hr0_T hsub
  obtain ⟨C, hC_ne, rfl⟩ := List.mem_map.mp hsub
  have hwc := weakCompsAfter_spec W.verts (W.edges.map Prod.fst) Tverts hwf.1
    (fun e he => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hwf.2.1 x hx)
  have hC_in := (hwc.1 C (List.mem_filter.mp hC_ne).1).2.2
  have hr0_not_C : r₀ ∉ C := fun h =>
    (Finset.mem_sdiff.mp (subset_of_mem_weakComponentsAfterRemoval hC_in
      (List.mem_toFinset.mpr h))).2 (List.mem_toFinset.mpr hr0_T)
  have hroots_eq : (buildOneSubInst W Tverts r₀ C).roots = [r₀] := by
    simp only [buildOneSubInst_roots, hR, List.filter_cons, List.filter_nil]
    have hf : memNat r₀ C = false := by
      cases hm : memNat r₀ C with
      | false => rfl
      | true => exact (hr0_not_C ((memNat_eq_true_iff _ _).mp hm)).elim
    simp [hf]
  have hP_c : IsPlanar (contractedSubgraph (W.toMRDSTInstance hwf).graph
      Tverts.toFinset r₀ C.toFinset) := by
    rw [hTv_eq]
    have hC_in_T :
        C.toFinset ∈ weakComponentsAfterRemoval (W.toMRDSTInstance hwf).graph T.verts := by
      change C.toFinset ∈ weakComponentsAfterRemoval ⟨W.verts, W.edges.map Prod.fst⟩ T.verts
      rw [← hTv_eq]; exact hC_in
    let I_dst : DSTInstance :=
      { graph := (W.toMRDSTInstance hwf).graph
        cost := (W.toMRDSTInstance hwf).cost
        cost_nonneg := (W.toMRDSTInstance hwf).cost_nonneg
        valid := (W.toMRDSTInstance hwf).valid
        root := r₀
        root_mem := T.verts_sub r₀ T.root_mem
        terminals := (W.toMRDSTInstance hwf).terminals
        terminals_sub := (W.toMRDSTInstance hwf).terminals_sub
        root_notMem_terminals := fun ht =>
          hwf.2.2.2.2.2.2.2 r₀ (by simp [hR]) (List.mem_toFinset.mp ht) }
    exact I_dst.isPlanar_inducedSubinstance hP T C.toFinset hC_in_T
  have hedges_eq := buildOneSubInst_edges_eq W Tverts r₀ hr0_T C
  exact ⟨hwf_s, isPlanar_of_edges_eq (validGraph_contractedSubgraph _ _ _ _)
    ((buildOneSubInst W Tverts r₀ C).toMRDSTInstance hwf_s).valid hedges_eq.symm hP_c, hroots_eq⟩

/-- For a multi-rooted `MultiRootedPartialArborescence T`, every subinstance in
`buildSubInsts W Tverts rT` preserves planarity and satisfies
`sub.roots.length ≤ W.roots.length - T.usedRoots.card + 1`! -/
theorem buildSubInsts_isPlanar_multi (W : WorkInst) (hwf : W.WellFormed)
    (hP : IsPlanar (W.toMRDSTInstance hwf).graph)
    (T : MultiRootedPartialArborescence (W.toMRDSTInstance hwf).graph
      (W.toMRDSTInstance hwf).roots)
    (Tverts : List ℕ) (rT : ℕ) (hTv_eq : Tverts.toFinset = T.verts) (hrT : rT ∈ T.verts) :
    ∀ sub ∈ buildSubInsts W Tverts rT,
      ∃ hwf_s : sub.WellFormed,
        IsPlanar (sub.toMRDSTInstance hwf_s).graph ∧
        sub.roots.length ≤ W.roots.length - T.usedRoots.card + 1 := by
  intro sub hsub
  have hrT_T : rT ∈ Tverts := List.mem_toFinset.mp (hTv_eq.symm ▸ hrT)
  have hwf_s := buildSubInsts_wellFormed hwf hrT_T hsub
  obtain ⟨C, hC_ne, rfl⟩ := List.mem_map.mp hsub
  have hwc := weakCompsAfter_spec W.verts (W.edges.map Prod.fst) Tverts hwf.1
    (fun e he => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hwf.2.1 x hx)
  have hC_in0 := (hwc.1 C (List.mem_filter.mp hC_ne).1).2.2
  have hC_in : C.toFinset ∈ weakComponentsAfterRemoval (W.toMRDSTInstance hwf).graph T.verts := by
    change C.toFinset ∈ weakComponentsAfterRemoval ⟨W.verts, W.edges.map Prod.fst⟩ T.verts
    rw [← hTv_eq]; exact hC_in0
  have hP_c : IsPlanar (contractedSubgraph (W.toMRDSTInstance hwf).graph
      Tverts.toFinset rT C.toFinset) := by
    rw [hTv_eq]
    exact (W.toMRDSTInstance hwf).isPlanar_inducedSubinstance hP T rT hrT C.toFinset hC_in
  have hedges_eq := buildOneSubInst_edges_eq W Tverts rT hrT_T C
  have hroots_le : (buildOneSubInst W Tverts rT C).roots.length ≤
      W.roots.length - T.usedRoots.card + 1 := by
    have hcard_s : (buildOneSubInst W Tverts rT C).roots.length =
        ((buildOneSubInst W Tverts rT C).toMRDSTInstance hwf_s).roots.card :=
      (List.toFinset_card_of_nodup hwf_s.2.2.2.2.1).symm
    have hcard_W : W.roots.length = (W.toMRDSTInstance hwf).roots.card :=
      (List.toFinset_card_of_nodup hwf.2.2.2.2.1).symm
    have hsub_r : ((buildOneSubInst W Tverts rT C).toMRDSTInstance hwf_s).roots =
        ((W.toMRDSTInstance hwf).inducedSubinstance T rT hrT C.toFinset hC_in).roots := by
      ext x
      simp only [WorkInst.toMRDSTInstance_roots, buildOneSubInst_roots,
        MRDSTInstance.inducedSubinstance_roots,
        List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_filter,
        memNat_eq_true_iff, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (rfl | ⟨hxR, hxC⟩)
        · exact Or.inl rfl
        · refine Or.inr ⟨hxC, hxR, fun hxU => ?_⟩
          exact (Finset.mem_sdiff.mp (subset_of_mem_weakComponentsAfterRemoval hC_in
            (List.mem_toFinset.mpr hxC))).2 (T.usedRoot_mem_verts hxU)
      · rintro (rfl | ⟨hxC, hxR, -⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hxR, hxC⟩
    rw [hcard_s, hcard_W, hsub_r]
    exact (W.toMRDSTInstance hwf).card_roots_inducedSubinstance_le T rT hrT C.toFinset hC_in
  exact ⟨hwf_s, isPlanar_of_edges_eq (validGraph_contractedSubgraph _ _ _ _)
    ((buildOneSubInst W Tverts rT C).toMRDSTInstance hwf_s).valid hedges_eq.symm hP_c, hroots_le⟩

end Papers.arxiv_2302_04747
