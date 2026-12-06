module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Webster, "The Recursive Arrival
   Problem", arXiv:2310.01004, https://arxiv.org/abs/2310.01004, DOI:
   https://doi.org/10.4204/EPTCS.390.11. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01004.FlowCheck

import Mathlib.Data.Fintype.Card

/-!
# Section 4 (Part 3b): Semantic Soundness and Completeness of Raw Flow Checkers and `Adv`/`Prev`

Proves exact equivalence between the executable raw checkers/operators of `FlowCheck`
(`rawCheckRunLike`, `rawCheckFinishedWitness`, `rawCheckAcceptTarget`, `rawAdvFlow`, `rawPrevFlow`)
and the semantic recursive switching-flow definitions on `G.toGraph` (and `I.toGraph`).
-/

public section

namespace Papers.arxiv_2310_01004

private theorem fcs_isLueValid_iff {V : Type*} (next : V → Option V) (d : V) :
    PaperLib.FuncDigraph.IsLueValid next d ↔
      PaperLib.FuncDigraph.IsAcyclic next ∨
        PaperLib.FuncDigraph.HasUniqueCycleThrough next d := Iff.rfl

private theorem fcs_hasUniqueCycle_iff {V : Type*} (next : V → Option V) (d : V) :
    PaperLib.FuncDigraph.HasUniqueCycleThrough next d ↔
      PaperLib.FuncDigraph.OnCycle next d ∧
        ∀ v, PaperLib.FuncDigraph.OnCycle next v →
          Relation.ReflTransGen (PaperLib.FuncDigraph.Step next) d v := Iff.rfl

namespace RecArrivalGraphInstance

variable (G : RecArrivalGraphInstance)

private theorem rtg_mono {α : Type*} {r s : α → α → Prop} (h : ∀ a b, r a b → s a b)
    {x y : α} (hr : Relation.ReflTransGen r x y) : Relation.ReflTransGen s x y := by
  induction hr with
  | refl => exact .refl
  | tail _ hab ih => exact ih.tail (h _ _ hab)

theorem rawCompLueNext_eq (w : List Bool) (l : Fin G.numComps)
    (hsf : G.toGraph.IsCompSwitchingFlow l (G.unpackFlow w l)) (v : G.toGraph.Vertex l) :
    rawCompLueNext G.raw w l.val (G.vertToRaw v) =
      (G.toGraph.compLueNext l (G.unpackFlow w l) v).map G.vertToRaw := by
  by_cases hs : v.IsSource
  · simp only [rawCompLueNext_apply, RecArrivalGraph.compLueNext_apply]
    rw [(G.rawSourceSuccs_spec l v).1 hs, dite_eq_left hs]
    have h0 := G.rawEdgeFlow_eq_unpackFlow w l (G.toGraph.s0_mem_flowEdges l ⟨v, hs⟩)
    have h1 := G.rawEdgeFlow_eq_unpackFlow w l (G.toGraph.s1_mem_flowEdges l ⟨v, hs⟩)
    simp only [edgeToRaw_apply] at h0 h1
    dsimp only
    simp only [h0, h1, decide_eq_true_eq]
    split_ifs <;> rfl
  · simp only [rawCompLueNext_apply, RecArrivalGraph.compLueNext_apply]
    rw [(G.rawSourceSuccs_spec l v).2 hs, dite_eq_right hs]
    cases v with
    | node _ => simp [vertToRaw_node]
    | retPort _ _ => exact (hs trivial).elim
    | callPort b =>
      simp only [vertToRaw_callPort, G.comp_eq_getD l, b.isLt, and_self, decide_true, ↓reduceIte]
      have hd := hsf.spec
      cases hf : (rawBoxEdgeList G.raw l.val b.val).find?
          (fun e => decide (0 < rawEdgeFlow G.raw w l.val e)) with
      | none =>
        have hemp : ((G.toGraph.boxEdges l b).filter fun f => 0 < G.unpackFlow w l f) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro f hfm
          obtain ⟨hfb, hfp⟩ := Finset.mem_filter.mp hfm
          obtain ⟨dx, rfl⟩ := G.toGraph.mem_boxEdges_iff.mp hfb
          have hm : ((1, (b.val, 0)), (2, (b.val, dx.1.val))) ∈
              rawBoxEdgeList G.raw l.val b.val :=
            List.mem_map.mpr ⟨dx.1.val,
              G.rawCalleeExits_eq l b ▸ (Finset.mem_filter.mp dx.2).2, rfl⟩
          have he := G.rawEdgeFlow_eq_unpackFlow w l (G.toGraph.boxEdge_mem_flowEdges l b dx)
          simp only [edgeToRaw_apply, vertToRaw_callPort, vertToRaw_retPort] at he
          exact absurd (decide_eq_true (he.symm ▸ hfp)) (List.find?_eq_none.mp hf _ hm)
        simp [hemp]
      | some re =>
        have hrm := List.mem_of_find?_eq_some hf
        have hrp : 0 < rawEdgeFlow G.raw w l.val re := of_decide_eq_true
          (List.find?_some (p := fun e => decide (0 < rawEdgeFlow G.raw w l.val e)) hf)
        obtain ⟨dv, hdv, rfl⟩ := List.mem_map.mp hrm
        rw [G.rawCalleeExits_eq] at hdv
        have hwf := G.comp_wf (G.toGraph.boxLabel l b)
        simp only [rawCompWF_apply, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
        let dx : G.toGraph.ExitNode (G.toGraph.boxLabel l b) :=
          ⟨⟨dv, hwf.1.1.1.1.1.1.1.2 dv hdv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv⟩⟩
        have hpx : 0 < G.unpackFlow w l (.callPort b, .retPort b dx) := by
          rw [← G.rawEdgeFlow_eq_unpackFlow w l (G.toGraph.boxEdge_mem_flowEdges l b dx)]
          exact hrp
        have hsing : ((G.toGraph.boxEdges l b).filter fun f => 0 < G.unpackFlow w l f) =
            {(.callPort b, .retPort b dx)} := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hfb, hfp⟩ => hd.boxUnique b hfb (G.toGraph.boxEdge_mem_boxEdges l b dx)
            hfp hpx, fun h => h ▸ ⟨G.toGraph.boxEdge_mem_boxEdges l b dx, hpx⟩⟩
        simp [hsing, vertToRaw_retPort]; rfl

private theorem rawVertIdx_spec (l : Fin G.numComps) (v : G.toGraph.Vertex l) :
    rawVertIdx G.raw l.val (some (G.vertToRaw v)) < (rawVertList G.raw l.val).length ∧
      (rawVertList G.raw l.val).getD (rawVertIdx G.raw l.val (some (G.vertToRaw v)))
        defaultRawVert = G.vertToRaw v := by
  have hm : G.vertToRaw v ∈ rawVertList G.raw l.val := (G.mem_rawVertList_iff l _).mpr ⟨v, rfl⟩
  obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hm
  have hf : (rawVertList G.raw l.val).findIdx? (fun x => decide (x = G.vertToRaw v)) =
      some idx := by
    rw [List.findIdx?_eq_some_iff_findIdx_eq]
    set fi := (rawVertList G.raw l.val).findIdx (fun x => decide (x = G.vertToRaw v))
    have hle : fi ≤ idx := by
      by_contra hgt
      have hno := List.not_of_lt_findIdx (Nat.lt_of_not_ge hgt)
      simp [heq] at hno
    refine ⟨hlt, le_antisymm hle ?_⟩
    by_contra h
    have h' : fi < idx := by omega
    have htr := of_decide_eq_true (List.findIdx_getElem (w := h'.trans hlt))
    have := (List.Nodup.getElem_inj_iff (G.rawVertList_nodup_and_card l).1).mp (htr.trans heq.symm)
    omega
  have hvi : rawVertIdx G.raw l.val (some (G.vertToRaw v)) = idx := by
    simp only [rawVertIdx_apply]
    have hz := zipIdx_find?_eq_findIdx? (rawVertList G.raw l.val)
      (fun x => decide (x = G.vertToRaw v))
    rw [hf] at hz
    cases hzf : (rawVertList G.raw l.val).zipIdx.find?
        (fun x => decide (x.1 = G.vertToRaw v)) with
    | none => rw [hzf] at hz; cases hz
    | some p => rw [hzf, Option.map_some] at hz; exact Option.some_injective _ hz
  rw [hvi]
  exact ⟨hlt, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, heq]⟩

private theorem rawVertIdx_inj (l : Fin G.numComps) {u v : G.toGraph.Vertex l}
    (h : rawVertIdx G.raw l.val (some (G.vertToRaw u)) =
         rawVertIdx G.raw l.val (some (G.vertToRaw v))) : u = v := by
  have hu := (G.rawVertIdx_spec l u).2
  have hv := (G.rawVertIdx_spec l v).2
  rw [h] at hu
  exact G.vertToRaw_injective l (hu.symm.trans hv)

private theorem rawCompLueStepIdx_iter (w : List Bool) (l : Fin G.numComps)
    (hsf : G.toGraph.IsCompSwitchingFlow l (G.unpackFlow w l)) (s : ℕ) (v : G.toGraph.Vertex l) :
    (rawCompLueStepIdx G.raw w l.val)^[s] (rawVertIdx G.raw l.val (some (G.vertToRaw v))) =
      rawVertIdx G.raw l.val
        ((PaperLib.FuncDigraph.iter (G.toGraph.compLueNext l (G.unpackFlow w l)) s v).map
          G.vertToRaw) := by
  induction s generalizing v with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply, PaperLib.FuncDigraph.iter_succ']
    obtain ⟨hlt, hgd⟩ := G.rawVertIdx_spec l v
    have h1 : rawCompLueStepIdx G.raw w l.val (rawVertIdx G.raw l.val (some (G.vertToRaw v))) =
        rawVertIdx G.raw l.val
          ((G.toGraph.compLueNext l (G.unpackFlow w l) v).map G.vertToRaw) := by
      simp only [rawCompLueStepIdx_apply, hlt, decide_true, ↓reduceIte, hgd,
        G.rawCompLueNext_eq w l hsf v]
    rw [h1]
    cases G.toGraph.compLueNext l (G.unpackFlow w l) v with
    | none =>
      simp only [Option.map_none, Option.bind_none, rawVertIdx_apply]
      have hfix : ∀ m, (rawCompLueStepIdx G.raw w l.val)^[m]
          (rawVertList G.raw l.val).length = (rawVertList G.raw l.val).length := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm]; simp [rawCompLueStepIdx_apply]
      exact hfix s
    | some v' => exact ih v'

theorem rawLueOnCycleIdx_iff (w : List Bool) (l : Fin G.numComps)
    (hsf : G.toGraph.IsCompSwitchingFlow l (G.unpackFlow w l)) (v : G.toGraph.Vertex l) :
    rawLueOnCycleIdx G.raw w l.val (rawVertIdx G.raw l.val (some (G.vertToRaw v))) = true ↔
      PaperLib.FuncDigraph.OnCycle (G.toGraph.compLueNext l (G.unpackFlow w l)) v := by
  rw [PaperLib.FuncDigraph.onCycle_iff_bounded]
  obtain ⟨hlt, _⟩ := G.rawVertIdx_spec l v
  simp only [rawLueOnCycleIdx_apply]
  simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq, hlt, true_and,
    Finset.mem_Icc, G.rawCompLueStepIdx_iter w l hsf]
  rw [(G.rawVertList_nodup_and_card l).2]
  constructor
  · rintro ⟨s, hs, heq⟩
    refine ⟨s + 1, ⟨by omega, by omega⟩, ?_⟩
    cases hit : PaperLib.FuncDigraph.iter (G.toGraph.compLueNext l (G.unpackFlow w l)) (s +
      1) v with
    | none =>
      rw [hit, Option.map_none] at heq
      change (rawVertList G.raw l.val).length = _ at heq
      omega
    | some v' =>
      rw [hit, Option.map_some] at heq
      exact congrArg some (G.rawVertIdx_inj l heq)
  · rintro ⟨m, ⟨hm1, hm2⟩, hit⟩
    refine ⟨m - 1, by omega, ?_⟩
    rw [show m - 1 + 1 = m by omega, hit, Option.map_some]

private theorem exists_vert_of_idx (l : Fin G.numComps) {vi : ℕ}
    (hvi : vi < (rawVertList G.raw l.val).length) :
    ∃ v : G.toGraph.Vertex l, rawVertIdx G.raw l.val (some (G.vertToRaw v)) = vi := by
  obtain ⟨v, hv⟩ := (G.mem_rawVertList_iff l (rawVertList G.raw l.val)[vi]).mp
    (List.getElem_mem hvi)
  refine ⟨v, ?_⟩
  obtain ⟨hlt', hgd'⟩ := G.rawVertIdx_spec l v
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some] at hgd'
  exact (List.Nodup.getElem_inj_iff (G.rawVertList_nodup_and_card l).1).mp (hgd'.trans hv)

theorem rawCheckCompLueValid_iff (w : List Bool) (l : Fin G.numComps)
    (hsf : G.toGraph.IsCompSwitchingFlow l (G.unpackFlow w l)) :
    rawCheckCompLueValid G.raw w l.val = true ↔
      PaperLib.FuncDigraph.IsLueValid (G.toGraph.compLueNext l (G.unpackFlow w l))
        (G.toGraph.currVertex l (G.unpackFlow w l)) := by
  set d := G.toGraph.currVertex l (G.unpackFlow w l)
  set nxt := G.toGraph.compLueNext l (G.unpackFlow w l)
  rw [fcs_isLueValid_iff]; simp only [rawCheckCompLueValid_apply]
  rw [G.rawCurrVert_eq_of_isCompSF w l hsf, Bool.or_eq_true]
  apply or_congr
  · simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
    exact ⟨fun hall v hv =>
        hall _ (G.rawVertIdx_spec l v).1 ((G.rawLueOnCycleIdx_iff w l hsf v).mpr hv),
      fun hac vi hvi ht => by
        obtain ⟨v, rfl⟩ := G.exists_vert_of_idx l hvi
        exact hac v ((G.rawLueOnCycleIdx_iff w l hsf v).mp ht)⟩
  · rw [Bool.and_eq_true, fcs_hasUniqueCycle_iff]
    refine and_congr (G.rawLueOnCycleIdx_iff w l hsf d) ?_
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true, decide_eq_true_eq, G.rawCompLueStepIdx_iter w l hsf]
    constructor
    · intro hall v hv
      have hvi := (G.rawVertIdx_spec l v).1
      rcases hall _ hvi with hf | ⟨s, hs, heq⟩
      · exact absurd ((G.rawLueOnCycleIdx_iff w l hsf v).mpr hv) (by rw [hf]; decide)
      · rw [PaperLib.FuncDigraph.reflTransGen_iff_bounded]
        refine ⟨s, Finset.mem_range.mpr
          (by rw [← (G.rawVertList_nodup_and_card l).2]; exact hs), ?_⟩
        cases hit : PaperLib.FuncDigraph.iter nxt s d with
        | none =>
          rw [hit, Option.map_none] at heq
          change (rawVertList G.raw l.val).length = _ at heq; omega
        | some v' =>
          rw [hit, Option.map_some] at heq
          exact congrArg some (G.rawVertIdx_inj l heq)
    · intro hall vi hvi
      obtain ⟨v, rfl⟩ := G.exists_vert_of_idx l hvi
      by_cases hcv : rawLueOnCycleIdx G.raw w l.val
          (rawVertIdx G.raw l.val (some (G.vertToRaw v))) = true
      · obtain ⟨s, hs, hit⟩ := (PaperLib.FuncDigraph.reflTransGen_iff_bounded.mp
          (hall v ((G.rawLueOnCycleIdx_iff w l hsf v).mp hcv)))
        exact .inr ⟨s, by rw [(G.rawVertList_nodup_and_card l).2]; exact Finset.mem_range.mp hs,
          by rw [hit, Option.map_some]⟩
      · exact .inl (Bool.eq_false_iff.mpr hcv)

theorem rawIsCompComplete_iff (w : List Bool) (l : Fin G.numComps)
    (hsf : G.toGraph.IsCompSwitchingFlow l (G.unpackFlow w l)) :
    rawIsCompComplete G.raw w l.val = true ↔
      l ∈ G.toGraph.completeComps (G.unpackFlow w) := by
  simp only [rawIsCompComplete_apply, G.rawCurrVert_eq_of_isCompSF w l hsf, G.comp_eq_getD l,
    decide_eq_true_eq, RecArrivalGraph.mem_completeComps_iff]
  cases G.toGraph.currVertex l (G.unpackFlow w l) with
  | node n =>
    simp only [vertToRaw_node, true_and, CompVertex.isExit_node]
    exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ n, h⟩,
      fun h => (Finset.mem_filter.mp h).2⟩
  | callPort _ => simp [vertToRaw_callPort, CompVertex.not_isExit_callPort]
  | retPort _ _ => simp [vertToRaw_retPort, CompVertex.not_isExit_retPort]

theorem rawIsCompPending_iff (w : List Bool) (l : Fin G.numComps)
    (hsf : G.toGraph.IsCompSwitchingFlow l (G.unpackFlow w l)) :
    rawIsCompPending G.raw w l.val = true ↔
      l ∈ G.toGraph.pendingComps (G.unpackFlow w) := by
  simp only [rawIsCompPending_apply, G.rawCurrVert_eq_of_isCompSF w l hsf, G.comp_eq_getD l,
    decide_eq_true_eq, RecArrivalGraph.mem_pendingComps_iff]
  cases G.toGraph.currVertex l (G.unpackFlow w l) with
  | node _ => simp [vertToRaw_node, CompVertex.not_isCall_node]
  | callPort b => simp [vertToRaw_callPort, CompVertex.isCall_callPort, b.isLt]
  | retPort _ _ => simp [vertToRaw_retPort, CompVertex.not_isCall_retPort]

private theorem rawPendingStepIdx_eq (w : List Bool)
    (hrsf : G.toGraph.IsRecSwitchingFlow (G.unpackFlow w)) (l : Fin G.numComps) :
    rawPendingStepIdx G.raw w l.val =
      match G.toGraph.pendingNext (G.unpackFlow w) l with
      | some c => c.val
      | none => G.numComps := by
  simp only [rawPendingStepIdx_apply, RecArrivalGraph.pendingNext_apply]
  have hlt : l.val < G.raw.length := l.isLt
  cases hcv : G.toGraph.currVertex l (G.unpackFlow w l) with
  | node _ =>
    have hnp : rawIsCompPending G.raw w l.val = false := by
      simp [rawIsCompPending_apply, G.rawCurrVert_eq_of_isCompSF w l (hrsf.comp l), hcv,
        vertToRaw_node]
    simp only [hlt, decide_true, hnp, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rfl
  | retPort _ _ =>
    have hnp : rawIsCompPending G.raw w l.val = false := by
      simp [rawIsCompPending_apply, G.rawCurrVert_eq_of_isCompSF w l (hrsf.comp l), hcv,
        vertToRaw_retPort]
    simp only [hlt, decide_true, hnp, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rfl
  | callPort b =>
    have hbl : b.val < (rawBoxLabels (G.raw.getD l.val defaultRawComp)).length := by
      rw [G.comp_eq_getD l]; exact b.isLt
    have hp : rawIsCompPending G.raw w l.val = true := by
      simp only [rawIsCompPending_apply]
      rw [G.rawCurrVert_eq_of_isCompSF w l (hrsf.comp l), hcv]
      simp only [vertToRaw_callPort, hbl, and_self, decide_true]
    have hblt : (rawBoxLabels (G.comp l))[b.val] ≤ G.raw.length := (G.boxLabel_lt l b).le
    simp only [hlt, decide_true, hp, Bool.and_self, ↓reduceIte,
      G.rawCurrVert_eq_of_isCompSF w l (hrsf.comp l), hcv, vertToRaw_callPort, G.comp_eq_getD l,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b.isLt, Option.getD_some]
    exact Nat.min_eq_right hblt

private theorem rawPendingStepIdx_iter (w : List Bool)
    (hrsf : G.toGraph.IsRecSwitchingFlow (G.unpackFlow w)) (m : ℕ) (l : Fin G.numComps) :
    (rawPendingStepIdx G.raw w)^[m] l.val =
      match PaperLib.FuncDigraph.iter (G.toGraph.pendingNext (G.unpackFlow w)) m l with
      | some c => c.val
      | none => G.numComps := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, PaperLib.FuncDigraph.iter_succ',
      G.rawPendingStepIdx_eq w hrsf l]
    cases G.toGraph.pendingNext (G.unpackFlow w) l with
    | none =>
      simp only [Option.bind_none]
      have hfix : ∀ s, (rawPendingStepIdx G.raw w)^[s] G.numComps = G.numComps := by
        intro s; induction s with
        | zero => rfl
        | succ s ihs => rw [Function.iterate_succ_apply', ihs]; simp [rawPendingStepIdx_apply,
          numComps_apply]
      exact hfix m
    | some c => exact ih c

private theorem rawPendingList_length (w : List Bool)
    (hrsf : G.toGraph.IsRecSwitchingFlow (G.unpackFlow w)) :
    (rawPendingList G.raw w).length = (G.toGraph.pendingComps (G.unpackFlow w)).card := by
  have hnd : (rawPendingList G.raw w).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hfs : (rawPendingList G.raw w).toFinset =
      (G.toGraph.pendingComps (G.unpackFlow w)).image Fin.val := by
    ext lv
    simp only [rawPendingList_apply, List.mem_toFinset, List.mem_filter, List.mem_range,
      Finset.mem_image]
    exact ⟨fun ⟨hlv, hp⟩ => ⟨⟨lv, hlv⟩, (G.rawIsCompPending_iff w ⟨lv, hlv⟩ (hrsf.comp _)).mp hp,
        rfl⟩,
      fun ⟨l, hp, heq⟩ => heq ▸ ⟨l.isLt, (G.rawIsCompPending_iff w l (hrsf.comp l)).mpr hp⟩⟩
  rw [hfs, Finset.card_image_of_injective _ Fin.val_injective]

theorem rawActiveComp_eq (w : List Bool)
    (hrl : G.toGraph.IsRunLikeRSF (G.unpackFlow w)) :
    rawActiveComp G.raw w = (G.toGraph.activeComp (G.unpackFlow w)).val := by
  obtain ⟨j, hj⟩ := hrl.pendingChain
  simp only [rawActiveComp_apply]
  rw [G.rawPendingList_length w hrl.rsf,
    show (0 : ℕ) = (0 : Fin G.numComps).val from rfl,
    G.rawPendingStepIdx_iter w hrl.rsf _ 0, hj.activeComp_eq, hj.iter_eq _ le_rfl]
  rfl

theorem rawPrevPendingComp_eq (w : List Bool)
    (hrl : G.toGraph.IsRunLikeRSF (G.unpackFlow w)) :
    rawPrevPendingComp G.raw w = (G.toGraph.prevPendingComp (G.unpackFlow w)).val := by
  obtain ⟨j, hj⟩ := hrl.pendingChain
  simp only [rawPrevPendingComp_apply, RecArrivalGraph.prevPendingComp_apply]
  set r := (G.toGraph.pendingComps (G.unpackFlow w)).card
  rw [G.rawPendingList_length w hrl.rsf,
    show (0 : ℕ) = (0 : Fin G.numComps).val from rfl,
    G.rawPendingStepIdx_iter w hrl.rsf (r - 1) 0, hj.iter_eq (r - 1) (Nat.sub_le r 1)]
  rfl

theorem rawCompletedAdj_iff (w : List Bool) (i j : Fin G.numComps) :
    rawCompletedAdj G.raw w i.val j.val = true ↔
      G.toGraph.completedEdge (G.unpackFlow w) i j := by
  simp only [rawCompletedAdj_apply, G.comp_eq_getD i, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, RecArrivalGraph.completedEdge_iff]
  constructor
  · rintro ⟨bv, hbv, hbl, re, hre, hp⟩
    let b : G.toGraph.Box i := ⟨bv, hbv⟩
    have hbj : G.toGraph.boxLabel i b = j := by
      apply Fin.ext
      simpa only [toGraph_boxLabel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbv,
        Option.getD_some] using hbl
    obtain ⟨dv, hdv, rfl⟩ := List.mem_map.mp hre
    change dv ∈ rawCalleeExits G.raw i.val b.val at hdv
    rw [G.rawCalleeExits_eq] at hdv
    have hwf := G.comp_wf (G.toGraph.boxLabel i b)
    simp only [rawCompWF_apply, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
    let dx : G.toGraph.ExitNode (G.toGraph.boxLabel i b) :=
      ⟨⟨dv, hwf.1.1.1.1.1.1.1.2 dv hdv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv⟩⟩
    refine ⟨b, hbj, (.callPort b, .retPort b dx), G.toGraph.boxEdge_mem_boxEdges i b dx, ?_⟩
    rw [← G.rawEdgeFlow_eq_unpackFlow w i (G.toGraph.boxEdge_mem_flowEdges i b dx)]
    exact hp
  · rintro ⟨b, rfl, f, hfb, hfp⟩
    obtain ⟨dx, rfl⟩ := G.toGraph.mem_boxEdges_iff.mp hfb
    refine ⟨b.val, b.isLt, ?_, G.edgeToRaw (.callPort b, .retPort b dx), ?_, ?_⟩
    · simp only [toGraph_boxLabel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b.isLt,
        Option.getD_some]
    · exact List.mem_map.mpr ⟨dx.1.val,
        G.rawCalleeExits_eq i b ▸ (Finset.mem_filter.mp dx.2).2, rfl⟩
    · rw [G.rawEdgeFlow_eq_unpackFlow w i (G.toGraph.boxEdge_mem_flowEdges i b dx)]
      exact hfp

theorem rawCheckCompletedAcyclic_iff (w : List Bool) :
    rawCheckCompletedAcyclic G.raw w = true ↔
      ∀ l : Fin G.numComps, ¬Relation.TransGen (G.toGraph.completedEdge (G.unpackFlow w)) l l := by
  simp only [rawCheckCompletedAcyclic_apply, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq]
  constructor
  · intro hac_b l htr
    have hll : l.val < G.raw.length := l.isLt
    refine hac_b l.val hll ((getD_iter_rawReachStep (k := G.raw.length) _ _ _ l.val hll).mpr ?_)
    obtain ⟨z, hlz, hzl⟩ := Relation.TransGen.head'_iff.mp htr
    have hzl_lt : z.val < G.raw.length := z.isLt
    refine ⟨z.val, hzl_lt, ?_, reflTransGen_to_reachIn
      (rtg_mono (fun a b h => (G.rawCompletedAdj_iff w a b).mpr h) hzl)⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hzl_lt,
      Option.map_some, Option.getD_some, (G.rawCompletedAdj_iff w l z).mpr hlz]
  · intro hac sv hsv hbad
    obtain ⟨uv, huv, hi, hrin⟩ :=
      (getD_iter_rawReachStep (k := G.raw.length) _ _ _ sv hsv).mp hbad
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range huv,
      Option.map_some, Option.getD_some] at hi
    have h1 := (G.rawCompletedAdj_iff w ⟨sv, hsv⟩ ⟨uv, huv⟩).mp hi
    have h2 := rtg_mono (fun a b h => (G.rawCompletedAdj_iff w a b).mp h)
      (reachIn_to_reflTransGen (u := ⟨uv, huv⟩) (v := ⟨sv, hsv⟩) hrin)
    exact hac ⟨sv, hsv⟩ (Relation.TransGen.head' h1 h2)

theorem rawCheckCallDepReachable_iff (w : List Bool)
    (hrsf : G.toGraph.IsRecSwitchingFlow (G.unpackFlow w)) :
    rawCheckCallDepReachable G.raw w = true ↔
      ∀ l : Fin G.numComps, G.unpackFlow w l ≠ G.toGraph.zeroCompFlow l →
        Relation.ReflTransGen (G.toGraph.callDepEdge (G.unpackFlow w)) 0 l := by
  have hcall_iff : ∀ a b : Fin G.numComps,
      rawCallDepAdj G.raw w a.val b.val = true ↔ G.toGraph.callDepEdge (G.unpackFlow w) a b := by
    intro a b
    simp only [rawCallDepAdj_apply, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      G.rawIsCompPending_iff w a (hrsf.comp a), G.rawCompletedAdj_iff w a b,
      RecArrivalGraph.callDepEdge_iff, RecArrivalGraph.pendingEdge_iff,
        G.rawPendingStepIdx_eq w hrsf a]
    apply or_congr_left
    exact ⟨fun ⟨_, hb⟩ => by
        cases hp : G.toGraph.pendingNext (G.unpackFlow w) a with
        | none => rw [hp] at hb; exact absurd (hb ▸ b.isLt) (lt_irrefl _)
        | some c => rw [hp] at hb; exact congrArg some (Fin.ext hb),
      fun hp => ⟨(G.toGraph.pendingNext_isSome_iff).mp (by rw [hp]; rfl), by rw [hp]⟩⟩
  simp only [rawCheckCallDepReachable_apply, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  constructor
  · intro hreach_b l hnz
    rcases hreach_b l.val l.isLt with hz | hr
    · exact (hnz ((G.rawCheckCompZero_iff w l).mp hz)).elim
    · obtain ⟨u, hu, hi, hrin⟩ :=
        (getD_iter_rawReachStep (k := G.raw.length) _ _ _ l.val l.isLt).mp hr
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu,
        Option.map_some, Option.getD_some, decide_eq_true_eq] at hi
      subst hi
      exact rtg_mono (fun a b h => (hcall_iff a b).mp h)
        (reachIn_to_reflTransGen (u := (0 : Fin G.numComps)) (v := l) hrin)
  · intro hreach lv hlv
    by_cases hz : G.unpackFlow w ⟨lv, hlv⟩ = G.toGraph.zeroCompFlow ⟨lv, hlv⟩
    · exact .inl ((G.rawCheckCompZero_iff w ⟨lv, hlv⟩).mpr hz)
    · have h0_lt : 0 < G.raw.length := G.numComps_pos
      refine .inr ((getD_iter_rawReachStep (k := G.raw.length) _ _ _ lv hlv).mpr
        ⟨0, h0_lt, ?_, ?_⟩)
      · simp [List.getD_eq_getElem?_getD, List.getElem?_range h0_lt]
      · exact reflTransGen_to_reachIn (u := (0 : Fin G.numComps)) (v := ⟨lv, hlv⟩)
          (rtg_mono (fun a b h => (hcall_iff a b).mpr h) (hreach ⟨lv, hlv⟩ hz))

theorem rawCheckRunLike_iff (w : List Bool) :
    rawCheckRunLike G.raw w = true ↔ G.toGraph.IsRunLikeRSF (G.unpackFlow w) := by
  set X := G.unpackFlow w
  simp only [rawCheckRunLike_apply, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨hrsf_b, hlue_b⟩, hpen_b⟩, hstat_b⟩, hac_b⟩, hreach_b⟩
    have hrsf : G.toGraph.IsRecSwitchingFlow X := (G.rawCheckRecSF_iff w).mp hrsf_b
    have hlue : ∀ l, PaperLib.FuncDigraph.IsLueValid (G.toGraph.compLueNext l (X l))
        (G.toGraph.currVertex l (X l)) := fun l => by
      simp only [List.all_eq_true, List.mem_range] at hlue_b
      exact (G.rawCheckCompLueValid_iff w l (hrsf.comp l)).mp (hlue_b l.val l.isLt)
    -- Pending chain from `hpen_b`.
    set r := (G.toGraph.pendingComps X).card
    simp only [rawCheckPendingChain_apply, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hpen_b
    obtain ⟨⟨hm_pen, hr_lt⟩, hJ_surj⟩ := hpen_b
    have hr_eq : (rawPendingList G.raw w).length = r := G.rawPendingList_length w hrsf
    rw [hr_eq] at hm_pen hr_lt hJ_surj
    have hlt_all : ∀ i : Fin (r + 1), (rawPendingStepIdx G.raw w)^[i.val] 0 < G.numComps := by
      intro i
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with h | heq
      · exact (hm_pen i.val h).1
      · rw [heq]; exact hr_lt
    let j : Fin (r + 1) → Fin G.numComps := fun i => ⟨_, hlt_all i⟩
    have hJ_iff : ∀ l : Fin G.numComps, l ∈ G.toGraph.pendingComps X ↔
      ∃ m : Fin r, j m.castSucc = l := by
      intro l
      constructor
      · intro hl
        have hlm : l.val ∈ rawPendingList G.raw w :=
          List.mem_filter.mpr ⟨List.mem_range.mpr l.isLt,
            (G.rawIsCompPending_iff w l (hrsf.comp l)).mpr hl⟩
        obtain ⟨m, hm, heq⟩ := List.any_eq_true.mp (hJ_surj l.val hlm)
        exact ⟨⟨m, List.mem_range.mp hm⟩, Fin.ext (of_decide_eq_true heq)⟩
      · rintro ⟨m, rfl⟩
        exact (G.rawIsCompPending_iff w _ (hrsf.comp _)).mp (hm_pen m.val m.isLt).2
    have hstep_m : ∀ m : Fin r, G.toGraph.pendingNext X (j m.castSucc) = some (j m.succ) := by
      intro m
      have h1 : rawPendingStepIdx G.raw w (j m.castSucc).val = (j m.succ).val :=
        (Function.iterate_succ_apply' (rawPendingStepIdx G.raw w) m.val 0).symm
      rw [G.rawPendingStepIdx_eq w hrsf (j m.castSucc)] at h1
      cases hp : G.toGraph.pendingNext X (j m.castSucc) with
      | none =>
        rw [hp] at h1
        exact absurd (h1 ▸ (j m.succ).isLt) (lt_irrefl _)
      | some c =>
        rw [hp] at h1; dsimp only at h1
        exact congrArg some (Fin.ext h1)
    -- Surjection `Fin r → pendingComps X` gives injectivity on `Fin r`.
    let g : Fin r → G.toGraph.pendingComps X :=
      fun m => ⟨j m.castSucc, (hJ_iff _).mpr ⟨m, rfl⟩⟩
    have hg_surj : Function.Surjective g := fun ⟨l, hl⟩ => by
      obtain ⟨m, hm⟩ := (hJ_iff l).mp hl
      exact ⟨m, Subtype.ext hm⟩
    have hg_inj : Function.Injective g :=
      Finite.injective_iff_surjective_of_equiv
        (Fintype.equivOfCardEq (by simp [r])).symm |>.mpr hg_surj
    have hj_inj : ∀ a b : Fin r, j a.castSucc = j b.castSucc → a = b :=
      fun a b h => hg_inj (Subtype.ext h)
    have hchain : G.toGraph.IsPendingChain X j := by
      refine ⟨rfl, Fin.ext rfl, hj_inj, hJ_iff, fun a c => ?_⟩
      change G.toGraph.pendingNext X a = some c ↔ _
      constructor
      · intro hac
        have ha : a ∈ G.toGraph.pendingComps X :=
          (G.toGraph.pendingNext_isSome_iff).mp (by rw [hac]; rfl)
        obtain ⟨m, rfl⟩ := (hJ_iff a).mp ha
        exact ⟨m, rfl, (Option.some_injective _ ((hstep_m m).symm.trans hac)).symm⟩
      · rintro ⟨m, rfl, rfl⟩; exact hstep_m m
    have hact_val : rawActiveComp G.raw w = (G.toGraph.activeComp X).val := by
      simp only [rawActiveComp_apply]
      rw [hr_eq, hchain.activeComp_eq]; rfl
    have hstat : ∀ l, l ∈ G.toGraph.pendingComps X ∨ l ∈ G.toGraph.completeComps X ∨
        X l = G.toGraph.zeroCompFlow l ∨ l = G.toGraph.activeComp X := fun l => by
      simp only [rawCheckCompStatus_apply, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        decide_eq_true_eq, hact_val] at hstat_b
      rcases hstat_b l.val l.isLt with ((hp | hc) | hz) | ha
      · exact .inl ((G.rawIsCompPending_iff w l (hrsf.comp l)).mp hp)
      · exact .inr (.inl ((G.rawIsCompComplete_iff w l (hrsf.comp l)).mp hc))
      · exact .inr (.inr (.inl ((G.rawCheckCompZero_iff w l).mp hz)))
      · exact .inr (.inr (.inr (Fin.ext ha)))
    exact ⟨hrsf, hlue, ⟨j, hchain⟩, hstat, (G.rawCheckCompletedAcyclic_iff w).mp hac_b,
      (G.rawCheckCallDepReachable_iff w hrsf).mp hreach_b⟩
  · intro hrl
    have hrsf := hrl.rsf
    refine ⟨⟨⟨⟨⟨(G.rawCheckRecSF_iff w).mpr hrsf, ?_⟩, ?_⟩, ?_⟩,
      (G.rawCheckCompletedAcyclic_iff w).mpr hrl.comAcyclic⟩,
      (G.rawCheckCallDepReachable_iff w hrsf).mpr hrl.reachable⟩
    · simp only [List.all_eq_true, List.mem_range]
      intro lv hlv
      exact (G.rawCheckCompLueValid_iff w ⟨lv, hlv⟩ (hrsf.comp _)).mpr (hrl.compLue ⟨lv, hlv⟩)
    · set r := (G.toGraph.pendingComps X).card
      obtain ⟨j, hj⟩ := hrl.pendingChain
      have hr_eq : (rawPendingList G.raw w).length = r := G.rawPendingList_length w hrsf
      simp only [rawCheckPendingChain_apply, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        List.any_eq_true, decide_eq_true_eq, hr_eq]
      have hit_eq : ∀ n (hn : n ≤ r),
          (rawPendingStepIdx G.raw w)^[n] 0 = (j ⟨n, Nat.lt_succ_of_le hn⟩).val :=
        fun n hn => by
          rw [show (0 : ℕ) = (0 : Fin G.numComps).val from rfl,
            G.rawPendingStepIdx_iter w hrsf n 0, hj.iter_eq n hn]
      refine ⟨⟨fun m hm => ?_, ?_⟩, fun lv hlm => ?_⟩
      · rw [hit_eq m hm.le]
        exact ⟨(j ⟨m, Nat.lt_succ_of_le hm.le⟩).isLt,
          (G.rawIsCompPending_iff w _ (hrsf.comp _)).mpr ((hj.2.2.2.1 _).mpr ⟨⟨m, hm⟩, rfl⟩)⟩
      · rw [hit_eq r le_rfl]; exact (j ⟨r, Nat.lt_succ_self r⟩).isLt
      · simp only [rawPendingList_apply, List.mem_filter, List.mem_range] at hlm
        obtain ⟨hlv, hp⟩ := hlm
        obtain ⟨m, hm⟩ := (hj.2.2.2.1 ⟨lv, hlv⟩).mp
          ((G.rawIsCompPending_iff w ⟨lv, hlv⟩ (hrsf.comp _)).mp hp)
        exact ⟨m.val, m.isLt, by rw [hit_eq m.val m.isLt.le]; exact congrArg Fin.val hm⟩
    · have hst : ∀ lv : ℕ, lv < G.raw.length →
          (rawIsCompPending G.raw w lv || rawIsCompComplete G.raw w lv ||
            rawCheckCompZero G.raw w lv ||
            decide (lv = (G.toGraph.activeComp (G.unpackFlow w)).val)) = true := by
        intro lv hlv
        let l₀ : Fin G.numComps := ⟨lv, hlv⟩
        rcases hrl.compStatus l₀ with hp | hc | hz | ha
        · rw [(G.rawIsCompPending_iff w l₀ (hrsf.comp l₀)).mpr hp]; rfl
        · rw [(G.rawIsCompComplete_iff w l₀ (hrsf.comp l₀)).mpr hc, Bool.or_true]; rfl
        · rw [(G.rawCheckCompZero_iff w l₀).mpr hz, Bool.or_true]; rfl
        · rw [decide_eq_true (congrArg Fin.val ha), Bool.or_true]
      simp only [rawCheckCompStatus_apply, List.all_eq_true, List.mem_range,
        G.rawActiveComp_eq w hrl]
      exact hst

theorem rawCheckComplete_iff (w : List Bool)
    (hrsf : G.toGraph.IsRecSwitchingFlow (G.unpackFlow w)) :
    rawCheckComplete G.raw w = true ↔ G.toGraph.IsCompleteRSF (G.unpackFlow w) :=
  G.rawIsCompComplete_iff w 0 (hrsf.comp 0)

theorem rawCheckLassoed_iff (w : List Bool)
    (hrl : G.toGraph.IsRunLikeRSF (G.unpackFlow w)) :
    rawCheckLassoed G.raw w = true ↔ G.toGraph.IsLassoedRSF (G.unpackFlow w) := by
  simp only [rawCheckLassoed_apply, RecArrivalGraph.isLassoedRSF_iff]
  rw [G.rawActiveComp_eq w hrl]
  exact G.rawIsCompPending_iff w _ (hrl.rsf.comp _)

theorem rawCheckOverflowing_iff (w : List Bool) :
    rawCheckOverflowing G.raw w = true ↔ G.toGraph.IsOverflowing (G.unpackFlow w) := by
  simp only [rawCheckOverflowing_apply, List.any_eq_true, List.mem_range, decide_eq_true_eq,
    RecArrivalGraph.isOverflowing_iff]
  constructor
  · rintro ⟨lv, hlv, re, hre, hge⟩
    obtain ⟨e, he, rfl⟩ := ((G.rawCompEdges_spec ⟨lv, hlv⟩).2 re).mp hre
    refine ⟨⟨lv, hlv⟩, e, he, ?_⟩
    simpa only [rawCompOverflowBound_apply, (G.rawVertList_nodup_and_card ⟨lv, hlv⟩).2,
      RecArrivalGraph.compOverflowBound_eq, G.rawEdgeFlow_eq_unpackFlow w ⟨lv, hlv⟩ he] using hge
  · rintro ⟨l, e, he, hge⟩
    refine ⟨l.val, l.isLt, G.edgeToRaw e, ((G.rawCompEdges_spec l).2 _).mpr ⟨e, he, rfl⟩, ?_⟩
    simpa only [rawCompOverflowBound_apply, (G.rawVertList_nodup_and_card l).2,
      RecArrivalGraph.compOverflowBound_eq, G.rawEdgeFlow_eq_unpackFlow w l he] using hge

theorem rawApplyDelta_add_eq {X : G.toGraph.RecFlow}
    (hb : G.toGraph.IsBoundedFlow G.toGraph.maxFlowBound X)
    (i : Fin G.numComps) {e : G.toGraph.Vertex i × G.toGraph.Vertex i}
    (he : e ∈ G.toGraph.flowEdges i)
    (hb' : G.toGraph.IsBoundedFlow G.toGraph.maxFlowBound
      (G.toGraph.addFlow X (G.toGraph.unitFlow i e))) :
    rawApplyDelta G.raw (G.encodeFlow X) (i.val, G.edgeToRaw e) true =
      G.encodeFlow (G.toGraph.addFlow X (G.toGraph.unitFlow i e)) := by
  set X' := G.toGraph.addFlow X (G.toGraph.unitFlow i e)
  have hmap : ((List.range (rawAllEdges G.raw).length).map fun idx =>
      if decide ((rawAllEdges G.raw).getD idx defaultRawGlobalEdge = (i.val, G.edgeToRaw e)) then
        readFlowSlice (rawCoordBits G.raw) (G.encodeFlow X) idx + 1
      else readFlowSlice (rawCoordBits G.raw) (G.encodeFlow X) idx) =
      (rawAllEdges G.raw).map (G.evalGlobalEdge X') := by
    apply List.ext_getElem (by simp)
    intro idx h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hlt : idx < (rawAllEdges G.raw).length := by simpa using h1
    have hgd : (rawAllEdges G.raw).getD idx defaultRawGlobalEdge =
        (rawAllEdges G.raw)[idx] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [hgd]
    set ge0 := (rawAllEdges G.raw)[idx]
    have hmem : ge0 ∈ rawAllEdges G.raw := List.getElem_mem hlt
    simp only [rawAllEdges_apply] at hmem
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hmem
    obtain ⟨lv, hlv, re, hre, hge⟩ := hmem
    let l₀ : Fin G.numComps := ⟨lv, hlv⟩
    obtain ⟨e₀, he₀, her₀⟩ := ((G.rawCompEdges_spec l₀).2 re).mp hre
    have hsl : readFlowSlice (rawCoordBits G.raw) (G.encodeFlow X) idx = X l₀ e₀ := by
      have hlk := G.lookupPackedFlow_encodeFlow hb l₀ he₀
      simp only [lookupPackedFlow_apply] at hlk
      rw [her₀, show (l₀.val, re) = ge0 from hge, G.findIdx?_rawAllEdges_self idx hlt] at hlk
      exact hlk
    have hev : G.evalGlobalEdge X' ge0 = X' l₀ e₀ := by
      classical
      rw [← hge, ← her₀]; simp only [evalGlobalEdge_apply]
      have hex : ∃ e' ∈ G.toGraph.flowEdges l₀,
          G.edgeToRaw e' = G.edgeToRaw e₀ := ⟨e₀, he₀, rfl⟩
      rw [dite_eq_left l₀.isLt, dite_eq_left hex]
      exact congrArg (X' l₀) (G.edgeToRaw_injective l₀ hex.choose_spec.2)
    rw [hsl, hev, ← hge, ← her₀]
    by_cases hli : l₀ = i
    · subst hli
      have hlv_eq : lv = l₀.val := rfl
      by_cases hee : e₀ = e
      · subst hee
        simp [hlv_eq, X', RecArrivalGraph.addFlow_apply, RecArrivalGraph.unitFlow_self,
          RecArrivalGraph.addCompFlow_apply, RecArrivalGraph.unitCompFlow_apply]
      · have hne : G.edgeToRaw e₀ ≠ G.edgeToRaw e := fun h => hee (G.edgeToRaw_injective _ h)
        simp [hlv_eq, hee, hne, X', RecArrivalGraph.addFlow_apply, RecArrivalGraph.unitFlow_self,
          RecArrivalGraph.addCompFlow_apply, RecArrivalGraph.unitCompFlow_apply]
    · have hne : lv ≠ i.val := fun h => hli (Fin.ext h)
      simp [hne, X', RecArrivalGraph.addFlow_apply, G.toGraph.unitFlow_of_ne e hli,
        RecArrivalGraph.addCompFlow_apply, RecArrivalGraph.zeroCompFlow_apply]
  simp only [rawApplyDelta_apply]
  simp only [↓reduceIte]
  rw [← List.flatMap_map, hmap, List.flatMap_map]; rfl

theorem rawApplyDelta_sub_eq {X : G.toGraph.RecFlow}
    (hb : G.toGraph.IsBoundedFlow G.toGraph.maxFlowBound X)
    (i : Fin G.numComps) {e : G.toGraph.Vertex i × G.toGraph.Vertex i}
    (he : e ∈ G.toGraph.flowEdges i) :
    rawApplyDelta G.raw (G.encodeFlow X) (i.val, G.edgeToRaw e) false =
      G.encodeFlow (G.toGraph.subUnitFlow X i e) := by
  set X' := G.toGraph.subUnitFlow X i e
  have hmap : ((List.range (rawAllEdges G.raw).length).map fun idx =>
      if decide ((rawAllEdges G.raw).getD idx defaultRawGlobalEdge = (i.val, G.edgeToRaw e)) then
        readFlowSlice (rawCoordBits G.raw) (G.encodeFlow X) idx - 1
      else readFlowSlice (rawCoordBits G.raw) (G.encodeFlow X) idx) =
      (rawAllEdges G.raw).map (G.evalGlobalEdge X') := by
    apply List.ext_getElem (by simp)
    intro idx h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hlt : idx < (rawAllEdges G.raw).length := by simpa using h1
    have hgd : (rawAllEdges G.raw).getD idx defaultRawGlobalEdge =
        (rawAllEdges G.raw)[idx] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [hgd]
    set ge0 := (rawAllEdges G.raw)[idx]
    have hmem : ge0 ∈ rawAllEdges G.raw := List.getElem_mem hlt
    simp only [rawAllEdges_apply] at hmem
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hmem
    obtain ⟨lv, hlv, re, hre, hge⟩ := hmem
    let l₀ : Fin G.numComps := ⟨lv, hlv⟩
    obtain ⟨e₀, he₀, her₀⟩ := ((G.rawCompEdges_spec l₀).2 re).mp hre
    have hsl : readFlowSlice (rawCoordBits G.raw) (G.encodeFlow X) idx = X l₀ e₀ := by
      have hlk := G.lookupPackedFlow_encodeFlow hb l₀ he₀
      simp only [lookupPackedFlow_apply] at hlk
      rw [her₀, show (l₀.val, re) = ge0 from hge, G.findIdx?_rawAllEdges_self idx hlt] at hlk
      exact hlk
    have hev : G.evalGlobalEdge X' ge0 = X' l₀ e₀ := by
      classical
      rw [← hge, ← her₀]; simp only [evalGlobalEdge_apply]
      have hex : ∃ e' ∈ G.toGraph.flowEdges l₀,
          G.edgeToRaw e' = G.edgeToRaw e₀ := ⟨e₀, he₀, rfl⟩
      rw [dite_eq_left l₀.isLt, dite_eq_left hex]
      exact congrArg (X' l₀) (G.edgeToRaw_injective l₀ hex.choose_spec.2)
    rw [hsl, hev, ← hge, ← her₀]
    by_cases hli : l₀ = i
    · subst hli
      have hlv_eq : lv = l₀.val := rfl
      by_cases hee : e₀ = e
      · subst hee
        simp [hlv_eq, X', RecArrivalGraph.subUnitFlow_apply, RecArrivalGraph.unitFlow_self,
          RecArrivalGraph.subCompFlow_apply, RecArrivalGraph.unitCompFlow_apply]
      · have hne : G.edgeToRaw e₀ ≠ G.edgeToRaw e := fun h => hee (G.edgeToRaw_injective _ h)
        simp [hlv_eq, hee, hne, X', RecArrivalGraph.subUnitFlow_apply,
          RecArrivalGraph.unitFlow_self,
          RecArrivalGraph.subCompFlow_apply, RecArrivalGraph.unitCompFlow_apply]
    · have hne : lv ≠ i.val := fun h => hli (Fin.ext h)
      simp [hne, X', RecArrivalGraph.subUnitFlow_apply, G.toGraph.unitFlow_of_ne e hli,
        RecArrivalGraph.subCompFlow_apply, RecArrivalGraph.zeroCompFlow_apply]
  simp only [rawApplyDelta_apply]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← List.flatMap_map, hmap, List.flatMap_map]; rfl

theorem rawComputeIncEdge_eq (w : List Bool)
    (hrl : G.toGraph.IsRunLikeRSF (G.unpackFlow w))
    (hnc : ¬G.toGraph.IsCompleteRSF (G.unpackFlow w))
    (hnl : ¬G.toGraph.IsLassoedRSF (G.unpackFlow w))
    {p : Σ i : Fin G.numComps, G.toGraph.Vertex i × G.toGraph.Vertex i}
    (hp : G.toGraph.computeIncPair (G.unpackFlow w) = some p) :
    rawComputeIncEdge G.raw w = (p.1.val, G.edgeToRaw p.2) := by
  set X := G.unpackFlow w
  set c := G.toGraph.activeComp X
  have hac_eq : rawActiveComp G.raw w = c.val := G.rawActiveComp_eq w hrl
  simp only [rawComputeIncEdge_apply]
  rw [hac_eq, G.rawCurrVert_eq_of_isCompSF w c (hrl.rsf.comp c)]
  simp only [RecArrivalGraph.computeIncPair_apply] at hp
  rw [ite_eq_right (not_or.mpr ⟨hnc, hnl⟩)] at hp
  by_cases hs : (G.toGraph.currVertex c (X c)).IsSource
  · rw [dite_eq_left hs, Option.some.injEq] at hp
    subst hp
    rw [(G.rawSourceSuccs_spec c _).1 hs]
    dsimp only [RecArrivalGraph.nextSwitchDest_apply, edgeToRaw_apply]
    have h0 := G.rawEdgeFlow_eq_unpackFlow w c
      (G.toGraph.s0_mem_flowEdges c ⟨G.toGraph.currVertex c (X c), hs⟩)
    have h1 := G.rawEdgeFlow_eq_unpackFlow w c
      (G.toGraph.s1_mem_flowEdges c ⟨G.toGraph.currVertex c (X c), hs⟩)
    simp only [edgeToRaw_apply] at h0 h1
    rw [h0, h1]
    by_cases heq : X c (G.toGraph.currVertex c (X c), (G.toGraph.s0 c ⟨_, hs⟩).1) =
        X c (G.toGraph.currVertex c (X c), (G.toGraph.s1 c ⟨_, hs⟩).1)
    · rw [ite_eq_left (decide_eq_true heq), ite_eq_left heq]
    · have hdf : decide (G.unpackFlow w c
          (G.toGraph.currVertex c (X c), (G.toGraph.s0 c ⟨_, hs⟩).1) =
          G.unpackFlow w c (G.toGraph.currVertex c (X c), (G.toGraph.s1 c ⟨_, hs⟩).1)) = false :=
        decide_eq_false heq
      rw [hdf, ite_eq_right Bool.false_ne_true, ite_eq_right heq]
  · rw [dite_eq_right hs] at hp
    rw [(G.rawSourceSuccs_spec c _).2 hs, G.rawPrevPendingComp_eq w hrl]
    set i := G.toGraph.prevPendingComp X
    rw [G.rawCurrVert_eq_of_isCompSF w i (hrl.rsf.comp i)]
    have hpeq : (match G.toGraph.currVertex c (X c) with
        | .node d' =>
          if hd' : d' ∈ G.toGraph.exits c then
            match G.toGraph.currVertex i (X i) with
            | .callPort b =>
              if hbc : G.toGraph.boxLabel i b = c then
                some (⟨i, (.callPort b, .retPort b (hbc.symm ▸ ⟨d', hd'⟩))⟩ :
                  Σ j, G.toGraph.Vertex j × G.toGraph.Vertex j)
              else none
            | _ => none
          else none
        | _ => none) = some p := by
      rw [← hp]
      exact (match G.toGraph.currVertex (G.toGraph.activeComp X)
          (X (G.toGraph.activeComp X)), hs with
        | .node _, _ => by
          dsimp only
          split_ifs
          · exact match G.toGraph.currVertex i (X i) with
              | .callPort _ => rfl
              | .node _ => rfl
              | .retPort _ _ => rfl
          · rfl
        | .callPort _, _ => rfl
        | .retPort _ _, _ => rfl)
    have hdval : ∀ {l₁ l₂ : Fin G.numComps} (he : l₁ = l₂) (x : G.toGraph.ExitNode l₂),
        (he.symm ▸ x : G.toGraph.ExitNode l₁).1.val = x.1.val := by rintro _ _ rfl _; rfl
    cases hvc : G.toGraph.currVertex c (X c) with
    | callPort _ => rw [hvc] at hpeq; cases hpeq
    | retPort _ _ => rw [hvc] at hpeq; cases hpeq
    | node d =>
      rw [hvc] at hpeq; dsimp only at hpeq
      split_ifs at hpeq with hd
      cases hvi : G.toGraph.currVertex i (X i) with
      | node _ => rw [hvi] at hpeq; cases hpeq
      | retPort _ _ => rw [hvi] at hpeq; cases hpeq
      | callPort b =>
        rw [hvi] at hpeq; dsimp only at hpeq
        split_ifs at hpeq with hbc
        cases Option.some_injective _ hpeq
        simp [vertToRaw_node, vertToRaw_callPort, vertToRaw_retPort, edgeToRaw_apply,
          hdval hbc ⟨d, hd⟩]

theorem rawComputeDecEdge_eq (w : List Bool)
    (hrl : G.toGraph.IsRunLikeRSF (G.unpackFlow w))
    (hnz : G.unpackFlow w ≠ G.toGraph.zeroFlow)
    {p : Σ i : Fin G.numComps, G.toGraph.Vertex i × G.toGraph.Vertex i}
    (hp : G.toGraph.computeDecPair (G.unpackFlow w) = some p) :
    rawComputeDecEdge G.raw w = (p.1.val, G.edgeToRaw p.2) := by
  set X := G.unpackFlow w
  set c := G.toGraph.activeComp X
  have hcc_iff : rawCheckCCZero G.raw w c.val = true ↔ G.toGraph.completedCallCount X c = 0 := by
    rw [← not_iff_not, Bool.not_eq_true, ← ne_eq, ← Nat.pos_iff_ne_zero,
      G.toGraph.completedCallCount_pos_iff_exists_completedEdge]
    simp only [rawCheckCCZero_apply, List.all_eq_false, List.mem_range, Bool.not_eq_true',
      Bool.not_eq_false]
    exact ⟨fun ⟨iv, hiv, h⟩ => ⟨⟨iv, hiv⟩, (G.rawCompletedAdj_iff w ⟨iv, hiv⟩ c).mp h⟩,
      fun ⟨i, h⟩ => ⟨i.val, i.isLt, (G.rawCompletedAdj_iff w i c).mpr h⟩⟩
  have hfv_iff : G.toGraph.compFlowVal c (X c) = 0 ↔ X c = G.toGraph.zeroCompFlow c :=
    ((hrl.rsf.comp c).spec.eq_zeroCompFlow_iff_compFlowVal_eq_zero).symm
  have hcond_eq :
      ((!(rawIsCompPending G.raw w c.val) && !(rawCheckCompZero G.raw w c.val) &&
        rawCheckCCZero G.raw w c.val) = true) ↔
      (c ∉ G.toGraph.pendingComps X ∧ G.toGraph.compFlowVal c (X c) ≠ 0 ∧
        G.toGraph.completedCallCount X c = 0) := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      G.rawIsCompPending_iff w c (hrl.rsf.comp c), G.rawCheckCompZero_iff w c, hcc_iff, hfv_iff,
      ne_eq, and_assoc]
    rfl
  have hval_nz : G.toGraph.flowVal X ≠ 0 := by
    intro hv0; apply hnz; funext l e
    by_cases he : e ∈ G.toGraph.flowEdges l
    · have hl0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hv0 l
        (Finset.mem_univ l)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hl0 e he
    · exact (hrl.rsf.comp l).spec.supported e he
  simp only [RecArrivalGraph.computeDecPair_apply] at hp
  rw [ite_eq_right hval_nz] at hp
  set i : Fin G.numComps :=
    if c ∉ G.toGraph.pendingComps X ∧ G.toGraph.compFlowVal c (X c) ≠ 0 ∧
        G.toGraph.completedCallCount X c = 0 then c
    else G.toGraph.prevPendingComp X
  have hi_val :
      (if !(rawIsCompPending G.raw w c.val) && !(rawCheckCompZero G.raw w c.val) &&
          rawCheckCCZero G.raw w c.val then c.val
       else rawPrevPendingComp G.raw w) = i.val := by
    by_cases hc : c ∉ G.toGraph.pendingComps X ∧ G.toGraph.compFlowVal c (X c) ≠ 0 ∧
        G.toGraph.completedCallCount X c = 0
    · rw [ite_eq_left (hcond_eq.mpr hc)]; simp only [i, ite_eq_left hc]
    · have hfb : (!(rawIsCompPending G.raw w c.val) && !(rawCheckCompZero G.raw w c.val) &&
          rawCheckCCZero G.raw w c.val) = false :=
        Bool.eq_false_iff.mpr fun ht => hc (hcond_eq.mp ht)
      rw [hfb, ite_eq_right Bool.false_ne_true, G.rawPrevPendingComp_eq w hrl]
      simp only [i, ite_eq_right hc]; rfl
  have hac_eq : rawActiveComp G.raw w = c.val := G.rawActiveComp_eq w hrl
  simp only [rawComputeDecEdge_apply]
  rw [hac_eq, hi_val]
  set wt := G.toGraph.currVertex i (X i)
  cases hfl : (Finset.univ.filter fun u : G.toGraph.Vertex i =>
      G.toGraph.IsCompLastUsedPred i (X i) wt u).toList with
  | nil =>
    have hpeq : (none : Option (Σ j, G.toGraph.Vertex j × G.toGraph.Vertex j)) = some p := by
      rw [← hp]; simp only [i, wt, c] at hfl; rw [hfl]
    cases hpeq
  | cons u rest =>
    have hpeq : some (⟨i, (u, wt)⟩ : Σ j, G.toGraph.Vertex j × G.toGraph.Vertex j) = some p := by
      rw [← hp]; simp only [i, wt, c] at hfl ⊢; rw [hfl]
    have hp' := Option.some_injective _ hpeq.symm
    clear hp; rename' hp' => hp
    have hu_mem : u ∈ Finset.univ.filter (fun u' => G.toGraph.IsCompLastUsedPred i (X i) wt u') :=
      Finset.mem_toList.mp (hfl ▸ List.mem_cons_self)
    have hu_pred : G.toGraph.IsCompLastUsedPred i (X i) wt u := (Finset.mem_filter.mp hu_mem).2
    have hi_nz : X i ≠ G.toGraph.zeroCompFlow i := by
      intro hiz
      have hpos := ((hrl.rsf.comp i).spec.pos_and_mem_of_lueStep hu_pred.1).2
      rw [hiz] at hpos; exact Nat.lt_irrefl 0 hpos
    obtain ⟨_, _, huniq⟩ :=
      (hrl.rsf.comp i).spec.existsUnique_lastUsedPred (hrl.compLue i) hi_nz
    have hpred_idx : ∀ u' : G.toGraph.Vertex i,
        let ui := rawVertIdx G.raw i.val (some (G.vertToRaw u'))
        let wIdx := rawVertIdx G.raw i.val (some (G.vertToRaw wt))
        (decide (rawCompLueStepIdx G.raw w i.val ui = wIdx) &&
          (!(rawLueOnCycleIdx G.raw w i.val wIdx) ||
            rawLueOnCycleIdx G.raw w i.val ui)) = true ↔
        G.toGraph.IsCompLastUsedPred i (X i) wt u' := by
      intro u'
      have hstep : rawCompLueStepIdx G.raw w i.val
          (rawVertIdx G.raw i.val (some (G.vertToRaw u'))) =
          rawVertIdx G.raw i.val ((G.toGraph.compLueNext i (X i) u').map G.vertToRaw) :=
        G.rawCompLueStepIdx_iter w i (hrl.rsf.comp i) 1 u'
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        hstep, RecArrivalGraph.isCompLastUsedPred_iff]
      apply and_congr
      · constructor
        · intro heq
          cases hn : G.toGraph.compLueNext i (X i) u' with
          | none =>
            rw [hn, Option.map_none] at heq
            have := (G.rawVertIdx_spec i wt).1
            change (rawVertList G.raw i.val).length = _ at heq; omega
          | some z =>
            rw [hn, Option.map_some] at heq
            exact congrArg some (G.rawVertIdx_inj i heq)
        · intro hn; rw [hn, Option.map_some]
      · constructor
        · intro hor hcw
          rcases hor with hf | ht
          · exact absurd ((G.rawLueOnCycleIdx_iff w i (hrl.rsf.comp i) wt).mpr hcw)
              (by rw [hf]; decide)
          · exact (G.rawLueOnCycleIdx_iff w i (hrl.rsf.comp i) u').mp ht
        · intro himp
          by_cases hcw : PaperLib.FuncDigraph.OnCycle (G.toGraph.compLueNext i (X i)) wt
          · exact .inr ((G.rawLueOnCycleIdx_iff w i (hrl.rsf.comp i) u').mpr (himp hcw))
          · exact .inl (Bool.eq_false_iff.mpr fun ht =>
              hcw ((G.rawLueOnCycleIdx_iff w i (hrl.rsf.comp i) wt).mp ht))
    subst hp
    rw [G.rawCurrVert_eq_of_isCompSF w i (hrl.rsf.comp i)]
    cases hf : (List.range (rawVertList G.raw i.val).length).find? _ with
    | none =>
      have hno := List.find?_eq_none.mp hf _ (List.mem_range.mpr (G.rawVertIdx_spec i u).1)
      exact (hno ((hpred_idx u).mpr hu_pred)).elim
    | some ui =>
      have hui_lt : ui < (rawVertList G.raw i.val).length :=
        List.mem_range.mp (List.mem_of_find?_eq_some hf)
      obtain ⟨u', rfl⟩ := G.exists_vert_of_idx i hui_lt
      have hu'_pred : G.toGraph.IsCompLastUsedPred i (X i) wt u' :=
        (hpred_idx u').mp (List.find?_some (p := fun ui =>
          let wIdx := rawVertIdx G.raw i.val (some (G.vertToRaw wt))
          decide (rawCompLueStepIdx G.raw w i.val ui = wIdx) &&
            (!(rawLueOnCycleIdx G.raw w i.val wIdx) ||
              rawLueOnCycleIdx G.raw w i.val ui)) hf)
      have hu'_eq : u' = u := (huniq u' hu'_pred).trans (huniq u hu_pred).symm
      subst hu'_eq
      simp only [Option.getD_some, (G.rawVertIdx_spec i u').2, edgeToRaw_apply]
      rfl

theorem rawCheckJustOverflowing_iff (w : List Bool)
    (hw : G.isValidFlowBits w = true)
    (hrl : G.toGraph.IsRunLikeRSF (G.unpackFlow w)) :
    rawCheckJustOverflowing G.raw w = true ↔ G.toGraph.IsJustOverflowing (G.unpackFlow w) := by
  obtain ⟨hb, henc⟩ := G.unpackFlow_isBoundedFlow_and_encode hw
  set X := G.unpackFlow w
  simp only [rawCheckJustOverflowing_apply, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    G.rawCheckComplete_iff w hrl.rsf, G.rawCheckOverflowing_iff w, G.rawCheckAllZero_iff w hw,
    RecArrivalGraph.isJustOverflowing_iff]
  constructor
  · rintro ⟨⟨⟨hnc, hov⟩, hnz⟩, hno_dec⟩
    obtain ⟨p, hp, hpm, -, hsub_rl, -⟩ := hrl.computeDecPair_spec.2 hnz
    refine ⟨hnc, hov, ?_⟩
    rw [hp]
    have hdelta : rawApplyDelta G.raw w (rawComputeDecEdge G.raw w) false =
        G.encodeFlow (G.toGraph.subUnitFlow X p.1 p.2) := by
      rw [G.rawComputeDecEdge_eq w hrl hnz hp]
      conv_lhs => rw [← henc]
      exact G.rawApplyDelta_sub_eq hb p.1 hpm
    have hsub_b : G.toGraph.IsBoundedFlow G.toGraph.maxFlowBound
        (G.toGraph.subUnitFlow X p.1 p.2) :=
      ⟨fun l e he => (hsub_rl.rsf.comp l).spec.supported e he,
        fun l e he => (Nat.sub_le _ _).trans (hb.2 l e he)⟩
    rw [hdelta, G.rawCheckOverflowing_iff, G.unpackFlow_encodeFlow hsub_b] at hno_dec
    exact hno_dec
  · rintro ⟨hnc, hov, hno_dec⟩
    have hnz : X ≠ G.toGraph.zeroFlow := fun hz => G.toGraph.not_isOverflowing_zeroFlow (hz ▸ hov)
    obtain ⟨p, hp, hpm, -, hsub_rl, -⟩ := hrl.computeDecPair_spec.2 hnz
    rw [hp] at hno_dec
    refine ⟨⟨⟨hnc, hov⟩, hnz⟩, ?_⟩
    have hdelta : rawApplyDelta G.raw w (rawComputeDecEdge G.raw w) false =
        G.encodeFlow (G.toGraph.subUnitFlow X p.1 p.2) := by
      rw [G.rawComputeDecEdge_eq w hrl hnz hp]
      conv_lhs => rw [← henc]
      exact G.rawApplyDelta_sub_eq hb p.1 hpm
    have hsub_b : G.toGraph.IsBoundedFlow G.toGraph.maxFlowBound
        (G.toGraph.subUnitFlow X p.1 p.2) :=
      ⟨fun l e he => (hsub_rl.rsf.comp l).spec.supported e he,
        fun l e he => (Nat.sub_le _ _).trans (hb.2 l e he)⟩
    rw [hdelta, G.rawCheckOverflowing_iff, G.unpackFlow_encodeFlow hsub_b]
    exact hno_dec

theorem rawCheckPostOverflowing_iff (w : List Bool)
    (hw : G.isValidFlowBits w = true)
    (hrl : G.toGraph.IsRunLikeRSF (G.unpackFlow w)) :
    rawCheckPostOverflowing G.raw w = true ↔ G.toGraph.IsPostOverflowing (G.unpackFlow w) := by
  simp only [rawCheckPostOverflowing_apply, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    G.rawCheckComplete_iff w hrl.rsf, G.rawCheckOverflowing_iff w,
    G.rawCheckJustOverflowing_iff w hw hrl, RecArrivalGraph.isPostOverflowing_iff, and_assoc]

theorem rawCheckFinished_iff (w : List Bool)
    (hw : G.isValidFlowBits w = true)
    (hrl : G.toGraph.IsRunLikeRSF (G.unpackFlow w)) :
    rawCheckFinished G.raw w = true ↔ G.toGraph.IsFinishedRSF (G.unpackFlow w) := by
  simp only [rawCheckFinished_apply, Bool.or_eq_true, G.rawCheckComplete_iff w hrl.rsf,
    G.rawCheckLassoed_iff w hrl, G.rawCheckJustOverflowing_iff w hw hrl,
    RecArrivalGraph.isFinishedRSF_iff, or_assoc]

theorem rawCheckFinishedWitness_iff (w : List Bool) :
    rawCheckFinishedWitness G.raw w = true ↔ SearchRecursiveArrival G w := by
  simp only [rawCheckFinishedWitness_apply, Bool.and_eq_true, G.rawCheckValidFlow_eq]
  constructor
  · rintro ⟨⟨hw, hrl_b⟩, hfin_b⟩
    have hrl := (G.rawCheckRunLike_iff w).mp hrl_b
    have hfin := (G.rawCheckFinished_iff w hw hrl).mp hfin_b
    exact ⟨G.unpackFlow w, hrl, hfin, (G.unpackFlow_isBoundedFlow_and_encode hw).2.symm⟩
  · rintro ⟨X, hrl, hfin, rfl⟩
    have hb := hrl.isBoundedFlow_of_isFinishedRSF hfin
    have hw := G.isValidFlowBits_encodeFlow hb
    have hup := G.unpackFlow_encodeFlow hb
    refine ⟨⟨hw, (G.rawCheckRunLike_iff _).mpr (hup.symm ▸ hrl)⟩,
      (G.rawCheckFinished_iff _ hw (hup.symm ▸ hrl)).mpr (hup.symm ▸ hfin)⟩

theorem rawAdvFlow_eq_of_valid (w : List Bool) (hw : G.isValidFlowBits w = true) :
    rawAdvFlow G.raw w = G.encodeFlow (G.toGraph.advFlow (G.unpackFlow w)) := by
  classical
  obtain ⟨hb, henc⟩ := G.unpackFlow_isBoundedFlow_and_encode hw
  set X := G.unpackFlow w
  simp only [rawAdvFlow_apply, RecArrivalGraph.advFlow_apply]
  rw [G.rawCheckValidFlow_eq, hw, Bool.true_and]
  by_cases hrl : G.toGraph.IsRunLikeRSF X
  · have hrl_b := (G.rawCheckRunLike_iff w).mpr hrl
    rw [hrl_b, Bool.true_and]
    by_cases hgo : ¬G.toGraph.IsCompleteRSF X ∧ ¬G.toGraph.IsLassoedRSF X ∧
        ¬G.toGraph.IsOverflowing X
    · obtain ⟨hnc, hnl, hno⟩ := hgo
      have hcb : rawCheckComplete G.raw w = false :=
        Bool.eq_false_iff.mpr fun h => hnc ((G.rawCheckComplete_iff w hrl.rsf).mp h)
      have hlb : rawCheckLassoed G.raw w = false :=
        Bool.eq_false_iff.mpr fun h => hnl ((G.rawCheckLassoed_iff w hrl).mp h)
      have hob : rawCheckOverflowing G.raw w = false :=
        Bool.eq_false_iff.mpr fun h => hno ((G.rawCheckOverflowing_iff w).mp h)
      simp only [hcb, hlb, hob, Bool.not_false, Bool.and_self, ↓reduceIte,
        hrl, hnc, hnl, hno, not_false_eq_true, and_self]
      obtain ⟨p, hp, hpm, -, -⟩ := hrl.computeIncPair_spec.2 ⟨hnc, hnl⟩
      rw [hp, G.rawComputeIncEdge_eq w hrl hnc hnl hp]
      have hb' : G.toGraph.IsBoundedFlow G.toGraph.maxFlowBound
          (G.toGraph.addFlow X (G.toGraph.unitFlow p.1 p.2)) := by
        simpa only [RecArrivalGraph.advFlow_apply, hrl, hnc, hnl, hno, not_false_eq_true, and_self,
          ↓reduceIte, hp] using G.toGraph.advFlow_isBoundedFlow hb
      conv_lhs => rw [← henc]
      exact G.rawApplyDelta_add_eq hb p.1 hpm hb'
    · have hfb : ((!(rawCheckComplete G.raw w) && !(rawCheckLassoed G.raw w)) &&
          !(rawCheckOverflowing G.raw w)) = false := by
        apply Bool.eq_false_iff.mpr; intro ht
        simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
          G.rawCheckComplete_iff w hrl.rsf, G.rawCheckLassoed_iff w hrl,
          G.rawCheckOverflowing_iff w] at ht
        exact hgo ⟨ht.1.1, ht.1.2, ht.2⟩
      have hnf : ¬(G.toGraph.IsRunLikeRSF X ∧ ¬G.toGraph.IsCompleteRSF X ∧
          ¬G.toGraph.IsLassoedRSF X ∧ ¬G.toGraph.IsOverflowing X) := fun h => hgo h.2
      rw [hfb, ite_eq_right Bool.false_ne_true, ite_eq_right hnf, henc]
  · have hrl_b : rawCheckRunLike G.raw w = false :=
      Bool.eq_false_iff.mpr fun h => hrl ((G.rawCheckRunLike_iff w).mp h)
    simp only [hrl_b, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hrl, false_and, henc]

theorem rawAdvFlow_eq_self_of_invalid (w : List Bool) (hw : G.isValidFlowBits w = false) :
    rawAdvFlow G.raw w = w := by
  simp only [rawAdvFlow_apply, G.rawCheckValidFlow_eq, hw, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]

theorem rawPrevFlow_eq_of_valid (w : List Bool) (hw : G.isValidFlowBits w = true) :
    rawPrevFlow G.raw w = G.encodeFlow (G.toGraph.prevFlow (G.unpackFlow w)) := by
  classical
  obtain ⟨hb, henc⟩ := G.unpackFlow_isBoundedFlow_and_encode hw
  set X := G.unpackFlow w
  simp only [rawPrevFlow_apply, RecArrivalGraph.prevFlow_apply]
  rw [G.rawCheckValidFlow_eq, hw, Bool.true_and]
  by_cases hrl : G.toGraph.IsRunLikeRSF X
  · rw [(G.rawCheckRunLike_iff w).mpr hrl, Bool.true_and]
    by_cases hgo : ¬G.toGraph.IsPostOverflowing X ∧ X ≠ G.toGraph.zeroFlow
    · obtain ⟨hnpo, hnz⟩ := hgo
      have hpb : rawCheckPostOverflowing G.raw w = false :=
        Bool.eq_false_iff.mpr fun h => hnpo ((G.rawCheckPostOverflowing_iff w hw hrl).mp h)
      have hzb : rawCheckAllZero G.raw w = false :=
        Bool.eq_false_iff.mpr fun h => hnz ((G.rawCheckAllZero_iff w hw).mp h)
      simp only [hpb, hzb, Bool.not_false, Bool.and_self, ↓reduceIte, hrl, hnpo, hnz,
        not_false_eq_true, and_self, ne_eq]
      obtain ⟨p, hp, hpm, -, -⟩ := hrl.computeDecPair_spec.2 hnz
      rw [hp, G.rawComputeDecEdge_eq w hrl hnz hp]
      conv_lhs => rw [← henc]
      exact G.rawApplyDelta_sub_eq hb p.1 hpm
    · have hfb : (!(rawCheckPostOverflowing G.raw w) && !(rawCheckAllZero G.raw w)) =
      false := by
        apply Bool.eq_false_iff.mpr; intro ht
        simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
          G.rawCheckPostOverflowing_iff w hw hrl, G.rawCheckAllZero_iff w hw] at ht
        exact hgo ht
      have hnf : ¬(G.toGraph.IsRunLikeRSF X ∧ ¬G.toGraph.IsPostOverflowing X ∧
          X ≠ G.toGraph.zeroFlow) := fun h => hgo h.2
      rw [hfb, ite_eq_right Bool.false_ne_true, ite_eq_right hnf, henc]
  · have hrl_b : rawCheckRunLike G.raw w = false :=
      Bool.eq_false_iff.mpr fun h => hrl ((G.rawCheckRunLike_iff w).mp h)
    simp only [hrl_b, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hrl, false_and, henc]

theorem rawPrevFlow_eq_self_of_invalid (w : List Bool) (hw : G.isValidFlowBits w = false) :
    rawPrevFlow G.raw w = w := by
  simp only [rawPrevFlow_apply, G.rawCheckValidFlow_eq, hw, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]

end RecArrivalGraphInstance

namespace RecursiveArrivalInstance

variable (I : RecursiveArrivalInstance)

theorem rawCheckAcceptTarget_iff {w : List Bool} (hw : SearchRecursiveArrival I.toGraphInst w) :
    rawCheckAcceptTarget I.raw w = true ↔ I ∈ RecursiveArrival := by
  obtain ⟨hdec, -⟩ := searchRecursiveArrival_decides hw
  rw [hdec]
  obtain ⟨X, hrl, hfin, rfl⟩ := hw
  have hup := I.toGraphInst.unpackFlow_encodeFlow (hrl.isBoundedFlow_of_isFinishedRSF hfin)
  rw [I.unpackFlow_eq_toGraphInst, hup]
  have hcv0 : rawCurrVert I.raw.1 (I.toGraphInst.encodeFlow X) 0 =
      I.vertToRaw (I.toGraph.currVertex 0 (X 0)) := by
    have := I.toGraphInst.rawCurrVert_eq_of_isCompSF (I.toGraphInst.encodeFlow X)
      (0 : Fin I.numComps) (hup.symm ▸ hrl.rsf.comp 0)
    rwa [hup] at this
  have hcomp_iff : rawCheckComplete I.raw.1 (I.toGraphInst.encodeFlow X) = true ↔
      I.toGraph.IsCompleteRSF X := by
    have := I.toGraphInst.rawCheckComplete_iff (I.toGraphInst.encodeFlow X) (hup.symm ▸ hrl.rsf)
    rwa [hup] at this
  simp only [rawCheckAcceptTarget_apply, Bool.and_eq_true, hcomp_iff, hcv0, decide_eq_true_eq]
  apply and_congr_right fun _ => ?_
  have hte : (0, (I.raw.2, 0)) = I.vertToRaw (l := 0) (.node I.targetExit.1) := rfl
  rw [hte]
  exact ⟨fun h => I.vertToRaw_injective 0 h, congrArg I.vertToRaw⟩

end RecursiveArrivalInstance

end Papers.arxiv_2310_01004
