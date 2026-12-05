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
and the semantic recursive switching-flow definitions on `I.toGraph`.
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

namespace RecursiveArrivalInstance

variable (I : RecursiveArrivalInstance)

private theorem rtg_mono {α : Type*} {r s : α → α → Prop} (h : ∀ a b, r a b → s a b)
    {x y : α} (hr : Relation.ReflTransGen r x y) : Relation.ReflTransGen s x y := by
  induction hr with
  | refl => exact .refl
  | tail _ hab ih => exact ih.tail (h _ _ hab)

theorem rawCompLueNext_eq (w : List Bool) (l : Fin I.numComps)
    (hsf : I.toGraph.IsCompSwitchingFlow l (I.unpackFlow w l)) (v : I.toGraph.Vertex l) :
    rawCompLueNext I.raw.1 w l.val (I.vertToRaw v) =
      (I.toGraph.compLueNext l (I.unpackFlow w l) v).map I.vertToRaw := by
  by_cases hs : v.IsSource
  · simp only [rawCompLueNext_apply, RecArrivalGraph.compLueNext_apply]
    rw [(I.rawSourceSuccs_spec l v).1 hs, dite_eq_left hs]
    have h0 := I.rawEdgeFlow_eq_unpackFlow w l (I.toGraph.s0_mem_flowEdges l ⟨v, hs⟩)
    have h1 := I.rawEdgeFlow_eq_unpackFlow w l (I.toGraph.s1_mem_flowEdges l ⟨v, hs⟩)
    simp only [edgeToRaw_apply] at h0 h1
    dsimp only
    simp only [h0, h1, decide_eq_true_eq]
    split_ifs <;> rfl
  · simp only [rawCompLueNext_apply, RecArrivalGraph.compLueNext_apply]
    rw [(I.rawSourceSuccs_spec l v).2 hs, dite_eq_right hs]
    cases v with
    | node _ => simp [vertToRaw_node]
    | retPort _ _ => exact (hs trivial).elim
    | callPort b =>
      simp only [vertToRaw_callPort, I.comp_eq_getD l, b.isLt, and_self, decide_true, ↓reduceIte]
      have hd := hsf.spec
      cases hf : (rawBoxEdgeList I.raw.1 l.val b.val).find?
          (fun e => decide (0 < rawEdgeFlow I.raw.1 w l.val e)) with
      | none =>
        have hemp : ((I.toGraph.boxEdges l b).filter fun f => 0 < I.unpackFlow w l f) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro f hfm
          obtain ⟨hfb, hfp⟩ := Finset.mem_filter.mp hfm
          obtain ⟨dx, rfl⟩ := I.toGraph.mem_boxEdges_iff.mp hfb
          have hm : ((1, (b.val, 0)), (2, (b.val, dx.1.val))) ∈
              rawBoxEdgeList I.raw.1 l.val b.val :=
            List.mem_map.mpr ⟨dx.1.val,
              I.rawCalleeExits_eq l b ▸ (Finset.mem_filter.mp dx.2).2, rfl⟩
          have he := I.rawEdgeFlow_eq_unpackFlow w l (I.toGraph.boxEdge_mem_flowEdges l b dx)
          simp only [edgeToRaw_apply, vertToRaw_callPort, vertToRaw_retPort] at he
          exact absurd (decide_eq_true (he.symm ▸ hfp)) (List.find?_eq_none.mp hf _ hm)
        simp [hemp]
      | some re =>
        have hrm := List.mem_of_find?_eq_some hf
        have hrp : 0 < rawEdgeFlow I.raw.1 w l.val re := of_decide_eq_true
          (List.find?_some (p := fun e => decide (0 < rawEdgeFlow I.raw.1 w l.val e)) hf)
        obtain ⟨dv, hdv, rfl⟩ := List.mem_map.mp hrm
        rw [I.rawCalleeExits_eq] at hdv
        have hwf := I.comp_wf (I.toGraph.boxLabel l b)
        simp only [rawCompWF_apply, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
        let dx : I.toGraph.ExitNode (I.toGraph.boxLabel l b) :=
          ⟨⟨dv, hwf.1.1.1.1.1.1.1.2 dv hdv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv⟩⟩
        have hpx : 0 < I.unpackFlow w l (.callPort b, .retPort b dx) := by
          rw [← I.rawEdgeFlow_eq_unpackFlow w l (I.toGraph.boxEdge_mem_flowEdges l b dx)]
          exact hrp
        have hsing : ((I.toGraph.boxEdges l b).filter fun f => 0 < I.unpackFlow w l f) =
            {(.callPort b, .retPort b dx)} := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hfb, hfp⟩ => hd.boxUnique b hfb (I.toGraph.boxEdge_mem_boxEdges l b dx)
            hfp hpx, fun h => h ▸ ⟨I.toGraph.boxEdge_mem_boxEdges l b dx, hpx⟩⟩
        simp [hsing, vertToRaw_retPort]; rfl

private theorem rawVertIdx_spec (l : Fin I.numComps) (v : I.toGraph.Vertex l) :
    rawVertIdx I.raw.1 l.val (some (I.vertToRaw v)) < (rawVertList I.raw.1 l.val).length ∧
      (rawVertList I.raw.1 l.val).getD (rawVertIdx I.raw.1 l.val (some (I.vertToRaw v)))
        defaultRawVert = I.vertToRaw v := by
  have hm : I.vertToRaw v ∈ rawVertList I.raw.1 l.val := (I.mem_rawVertList_iff l _).mpr ⟨v, rfl⟩
  obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hm
  have hf : (rawVertList I.raw.1 l.val).findIdx? (fun x => decide (x = I.vertToRaw v)) =
      some idx := by
    rw [List.findIdx?_eq_some_iff_findIdx_eq]
    set fi := (rawVertList I.raw.1 l.val).findIdx (fun x => decide (x = I.vertToRaw v))
    have hle : fi ≤ idx := by
      by_contra hgt
      have hno := List.not_of_lt_findIdx (Nat.lt_of_not_ge hgt)
      simp [heq] at hno
    refine ⟨hlt, le_antisymm hle ?_⟩
    by_contra h
    have h' : fi < idx := by omega
    have htr := of_decide_eq_true (List.findIdx_getElem (w := h'.trans hlt))
    have := (List.Nodup.getElem_inj_iff (I.rawVertList_nodup_and_card l).1).mp (htr.trans heq.symm)
    omega
  have hvi : rawVertIdx I.raw.1 l.val (some (I.vertToRaw v)) = idx := by
    simp only [rawVertIdx_apply]
    have hz := zipIdx_find?_eq_findIdx? (rawVertList I.raw.1 l.val)
      (fun x => decide (x = I.vertToRaw v))
    rw [hf] at hz
    cases hzf : (rawVertList I.raw.1 l.val).zipIdx.find?
        (fun x => decide (x.1 = I.vertToRaw v)) with
    | none => rw [hzf] at hz; cases hz
    | some p => rw [hzf, Option.map_some] at hz; exact Option.some_injective _ hz
  rw [hvi]
  exact ⟨hlt, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, heq]⟩

private theorem rawVertIdx_inj (l : Fin I.numComps) {u v : I.toGraph.Vertex l}
    (h : rawVertIdx I.raw.1 l.val (some (I.vertToRaw u)) =
         rawVertIdx I.raw.1 l.val (some (I.vertToRaw v))) : u = v := by
  have hu := (I.rawVertIdx_spec l u).2
  have hv := (I.rawVertIdx_spec l v).2
  rw [h] at hu
  exact I.vertToRaw_injective l (hu.symm.trans hv)

private theorem rawCompLueStepIdx_iter (w : List Bool) (l : Fin I.numComps)
    (hsf : I.toGraph.IsCompSwitchingFlow l (I.unpackFlow w l)) (s : ℕ) (v : I.toGraph.Vertex l) :
    (rawCompLueStepIdx I.raw.1 w l.val)^[s] (rawVertIdx I.raw.1 l.val (some (I.vertToRaw v))) =
      rawVertIdx I.raw.1 l.val
        ((PaperLib.FuncDigraph.iter (I.toGraph.compLueNext l (I.unpackFlow w l)) s v).map
          I.vertToRaw) := by
  induction s generalizing v with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply, PaperLib.FuncDigraph.iter_succ']
    obtain ⟨hlt, hgd⟩ := I.rawVertIdx_spec l v
    have h1 : rawCompLueStepIdx I.raw.1 w l.val (rawVertIdx I.raw.1 l.val (some (I.vertToRaw v))) =
        rawVertIdx I.raw.1 l.val
          ((I.toGraph.compLueNext l (I.unpackFlow w l) v).map I.vertToRaw) := by
      simp only [rawCompLueStepIdx_apply, hlt, decide_true, ↓reduceIte, hgd,
        I.rawCompLueNext_eq w l hsf v]
    rw [h1]
    cases I.toGraph.compLueNext l (I.unpackFlow w l) v with
    | none =>
      simp only [Option.map_none, Option.bind_none, rawVertIdx_apply]
      have hfix : ∀ m, (rawCompLueStepIdx I.raw.1 w l.val)^[m]
          (rawVertList I.raw.1 l.val).length = (rawVertList I.raw.1 l.val).length := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm]; simp [rawCompLueStepIdx_apply]
      exact hfix s
    | some v' => exact ih v'

theorem rawLueOnCycleIdx_iff (w : List Bool) (l : Fin I.numComps)
    (hsf : I.toGraph.IsCompSwitchingFlow l (I.unpackFlow w l)) (v : I.toGraph.Vertex l) :
    rawLueOnCycleIdx I.raw.1 w l.val (rawVertIdx I.raw.1 l.val (some (I.vertToRaw v))) = true ↔
      PaperLib.FuncDigraph.OnCycle (I.toGraph.compLueNext l (I.unpackFlow w l)) v := by
  rw [PaperLib.FuncDigraph.onCycle_iff_bounded]
  obtain ⟨hlt, _⟩ := I.rawVertIdx_spec l v
  simp only [rawLueOnCycleIdx_apply]
  simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq, hlt, true_and,
    Finset.mem_Icc, I.rawCompLueStepIdx_iter w l hsf]
  rw [(I.rawVertList_nodup_and_card l).2]
  constructor
  · rintro ⟨s, hs, heq⟩
    refine ⟨s + 1, ⟨by omega, by omega⟩, ?_⟩
    cases hit : PaperLib.FuncDigraph.iter (I.toGraph.compLueNext l (I.unpackFlow w l)) (s +
      1) v with
    | none =>
      rw [hit, Option.map_none] at heq
      change (rawVertList I.raw.1 l.val).length = _ at heq
      omega
    | some v' =>
      rw [hit, Option.map_some] at heq
      exact congrArg some (I.rawVertIdx_inj l heq)
  · rintro ⟨m, ⟨hm1, hm2⟩, hit⟩
    refine ⟨m - 1, by omega, ?_⟩
    rw [show m - 1 + 1 = m by omega, hit, Option.map_some]

private theorem exists_vert_of_idx (l : Fin I.numComps) {vi : ℕ}
    (hvi : vi < (rawVertList I.raw.1 l.val).length) :
    ∃ v : I.toGraph.Vertex l, rawVertIdx I.raw.1 l.val (some (I.vertToRaw v)) = vi := by
  obtain ⟨v, hv⟩ := (I.mem_rawVertList_iff l (rawVertList I.raw.1 l.val)[vi]).mp
    (List.getElem_mem hvi)
  refine ⟨v, ?_⟩
  obtain ⟨hlt', hgd'⟩ := I.rawVertIdx_spec l v
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some] at hgd'
  exact (List.Nodup.getElem_inj_iff (I.rawVertList_nodup_and_card l).1).mp (hgd'.trans hv)

theorem rawCheckCompLueValid_iff (w : List Bool) (l : Fin I.numComps)
    (hsf : I.toGraph.IsCompSwitchingFlow l (I.unpackFlow w l)) :
    rawCheckCompLueValid I.raw.1 w l.val = true ↔
      PaperLib.FuncDigraph.IsLueValid (I.toGraph.compLueNext l (I.unpackFlow w l))
        (I.toGraph.currVertex l (I.unpackFlow w l)) := by
  set d := I.toGraph.currVertex l (I.unpackFlow w l)
  set nxt := I.toGraph.compLueNext l (I.unpackFlow w l)
  rw [fcs_isLueValid_iff]; simp only [rawCheckCompLueValid_apply]
  rw [I.rawCurrVert_eq_of_isCompSF w l hsf, Bool.or_eq_true]
  apply or_congr
  · simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
    exact ⟨fun hall v hv =>
        hall _ (I.rawVertIdx_spec l v).1 ((I.rawLueOnCycleIdx_iff w l hsf v).mpr hv),
      fun hac vi hvi ht => by
        obtain ⟨v, rfl⟩ := I.exists_vert_of_idx l hvi
        exact hac v ((I.rawLueOnCycleIdx_iff w l hsf v).mp ht)⟩
  · rw [Bool.and_eq_true, fcs_hasUniqueCycle_iff]
    refine and_congr (I.rawLueOnCycleIdx_iff w l hsf d) ?_
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true, decide_eq_true_eq, I.rawCompLueStepIdx_iter w l hsf]
    constructor
    · intro hall v hv
      have hvi := (I.rawVertIdx_spec l v).1
      rcases hall _ hvi with hf | ⟨s, hs, heq⟩
      · exact absurd ((I.rawLueOnCycleIdx_iff w l hsf v).mpr hv) (by rw [hf]; decide)
      · rw [PaperLib.FuncDigraph.reflTransGen_iff_bounded]
        refine ⟨s, Finset.mem_range.mpr
          (by rw [← (I.rawVertList_nodup_and_card l).2]; exact hs), ?_⟩
        cases hit : PaperLib.FuncDigraph.iter nxt s d with
        | none =>
          rw [hit, Option.map_none] at heq
          change (rawVertList I.raw.1 l.val).length = _ at heq; omega
        | some v' =>
          rw [hit, Option.map_some] at heq
          exact congrArg some (I.rawVertIdx_inj l heq)
    · intro hall vi hvi
      obtain ⟨v, rfl⟩ := I.exists_vert_of_idx l hvi
      by_cases hcv : rawLueOnCycleIdx I.raw.1 w l.val
          (rawVertIdx I.raw.1 l.val (some (I.vertToRaw v))) = true
      · obtain ⟨s, hs, hit⟩ := (PaperLib.FuncDigraph.reflTransGen_iff_bounded.mp
          (hall v ((I.rawLueOnCycleIdx_iff w l hsf v).mp hcv)))
        exact .inr ⟨s, by rw [(I.rawVertList_nodup_and_card l).2]; exact Finset.mem_range.mp hs,
          by rw [hit, Option.map_some]⟩
      · exact .inl (Bool.eq_false_iff.mpr hcv)

theorem rawIsCompComplete_iff (w : List Bool) (l : Fin I.numComps)
    (hsf : I.toGraph.IsCompSwitchingFlow l (I.unpackFlow w l)) :
    rawIsCompComplete I.raw.1 w l.val = true ↔
      l ∈ I.toGraph.completeComps (I.unpackFlow w) := by
  simp only [rawIsCompComplete_apply, I.rawCurrVert_eq_of_isCompSF w l hsf, I.comp_eq_getD l,
    decide_eq_true_eq, RecArrivalGraph.mem_completeComps_iff]
  cases I.toGraph.currVertex l (I.unpackFlow w l) with
  | node n =>
    simp only [vertToRaw_node, true_and, CompVertex.isExit_node]
    exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ n, h⟩,
      fun h => (Finset.mem_filter.mp h).2⟩
  | callPort _ => simp [vertToRaw_callPort, CompVertex.not_isExit_callPort]
  | retPort _ _ => simp [vertToRaw_retPort, CompVertex.not_isExit_retPort]

theorem rawIsCompPending_iff (w : List Bool) (l : Fin I.numComps)
    (hsf : I.toGraph.IsCompSwitchingFlow l (I.unpackFlow w l)) :
    rawIsCompPending I.raw.1 w l.val = true ↔
      l ∈ I.toGraph.pendingComps (I.unpackFlow w) := by
  simp only [rawIsCompPending_apply, I.rawCurrVert_eq_of_isCompSF w l hsf, I.comp_eq_getD l,
    decide_eq_true_eq, RecArrivalGraph.mem_pendingComps_iff]
  cases I.toGraph.currVertex l (I.unpackFlow w l) with
  | node _ => simp [vertToRaw_node, CompVertex.not_isCall_node]
  | callPort b => simp [vertToRaw_callPort, CompVertex.isCall_callPort, b.isLt]
  | retPort _ _ => simp [vertToRaw_retPort, CompVertex.not_isCall_retPort]

private theorem rawPendingStepIdx_eq (w : List Bool)
    (hrsf : I.toGraph.IsRecSwitchingFlow (I.unpackFlow w)) (l : Fin I.numComps) :
    rawPendingStepIdx I.raw.1 w l.val =
      match I.toGraph.pendingNext (I.unpackFlow w) l with
      | some c => c.val
      | none => I.numComps := by
  simp only [rawPendingStepIdx_apply, RecArrivalGraph.pendingNext_apply]
  have hlt : l.val < I.raw.1.length := l.isLt
  cases hcv : I.toGraph.currVertex l (I.unpackFlow w l) with
  | node _ =>
    have hnp : rawIsCompPending I.raw.1 w l.val = false := by
      simp [rawIsCompPending_apply, I.rawCurrVert_eq_of_isCompSF w l (hrsf.comp l), hcv,
        vertToRaw_node]
    simp only [hlt, decide_true, hnp, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rfl
  | retPort _ _ =>
    have hnp : rawIsCompPending I.raw.1 w l.val = false := by
      simp [rawIsCompPending_apply, I.rawCurrVert_eq_of_isCompSF w l (hrsf.comp l), hcv,
        vertToRaw_retPort]
    simp only [hlt, decide_true, hnp, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rfl
  | callPort b =>
    have hbl : b.val < (rawBoxLabels (I.raw.1.getD l.val defaultRawComp)).length := by
      rw [I.comp_eq_getD l]; exact b.isLt
    have hp : rawIsCompPending I.raw.1 w l.val = true := by
      simp only [rawIsCompPending_apply]
      rw [I.rawCurrVert_eq_of_isCompSF w l (hrsf.comp l), hcv]
      simp only [vertToRaw_callPort, hbl, and_self, decide_true]
    have hblt : (rawBoxLabels (I.comp l))[b.val] ≤ I.raw.1.length := (I.boxLabel_lt l b).le
    simp only [hlt, decide_true, hp, Bool.and_self, ↓reduceIte,
      I.rawCurrVert_eq_of_isCompSF w l (hrsf.comp l), hcv, vertToRaw_callPort, I.comp_eq_getD l,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b.isLt, Option.getD_some]
    exact Nat.min_eq_right hblt

private theorem rawPendingStepIdx_iter (w : List Bool)
    (hrsf : I.toGraph.IsRecSwitchingFlow (I.unpackFlow w)) (m : ℕ) (l : Fin I.numComps) :
    (rawPendingStepIdx I.raw.1 w)^[m] l.val =
      match PaperLib.FuncDigraph.iter (I.toGraph.pendingNext (I.unpackFlow w)) m l with
      | some c => c.val
      | none => I.numComps := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, PaperLib.FuncDigraph.iter_succ',
      I.rawPendingStepIdx_eq w hrsf l]
    cases I.toGraph.pendingNext (I.unpackFlow w) l with
    | none =>
      simp only [Option.bind_none]
      have hfix : ∀ s, (rawPendingStepIdx I.raw.1 w)^[s] I.numComps = I.numComps := by
        intro s; induction s with
        | zero => rfl
        | succ s ihs => rw [Function.iterate_succ_apply', ihs]; simp [rawPendingStepIdx_apply,
          numComps_apply]
      exact hfix m
    | some c => exact ih c

private theorem rawPendingList_length (w : List Bool)
    (hrsf : I.toGraph.IsRecSwitchingFlow (I.unpackFlow w)) :
    (rawPendingList I.raw.1 w).length = (I.toGraph.pendingComps (I.unpackFlow w)).card := by
  have hnd : (rawPendingList I.raw.1 w).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hfs : (rawPendingList I.raw.1 w).toFinset =
      (I.toGraph.pendingComps (I.unpackFlow w)).image Fin.val := by
    ext lv
    simp only [rawPendingList_apply, List.mem_toFinset, List.mem_filter, List.mem_range,
      Finset.mem_image]
    exact ⟨fun ⟨hlv, hp⟩ => ⟨⟨lv, hlv⟩, (I.rawIsCompPending_iff w ⟨lv, hlv⟩ (hrsf.comp _)).mp hp,
        rfl⟩,
      fun ⟨l, hp, heq⟩ => heq ▸ ⟨l.isLt, (I.rawIsCompPending_iff w l (hrsf.comp l)).mpr hp⟩⟩
  rw [hfs, Finset.card_image_of_injective _ Fin.val_injective]

theorem rawActiveComp_eq (w : List Bool)
    (hrl : I.toGraph.IsRunLikeRSF (I.unpackFlow w)) :
    rawActiveComp I.raw.1 w = (I.toGraph.activeComp (I.unpackFlow w)).val := by
  obtain ⟨j, hj⟩ := hrl.pendingChain
  simp only [rawActiveComp_apply]
  rw [I.rawPendingList_length w hrl.rsf,
    show (0 : ℕ) = (0 : Fin I.numComps).val from rfl,
    I.rawPendingStepIdx_iter w hrl.rsf _ 0, hj.activeComp_eq, hj.iter_eq _ le_rfl]
  rfl

theorem rawPrevPendingComp_eq (w : List Bool)
    (hrl : I.toGraph.IsRunLikeRSF (I.unpackFlow w)) :
    rawPrevPendingComp I.raw.1 w = (I.toGraph.prevPendingComp (I.unpackFlow w)).val := by
  obtain ⟨j, hj⟩ := hrl.pendingChain
  simp only [rawPrevPendingComp_apply, RecArrivalGraph.prevPendingComp_apply]
  set r := (I.toGraph.pendingComps (I.unpackFlow w)).card
  rw [I.rawPendingList_length w hrl.rsf,
    show (0 : ℕ) = (0 : Fin I.numComps).val from rfl,
    I.rawPendingStepIdx_iter w hrl.rsf (r - 1) 0, hj.iter_eq (r - 1) (Nat.sub_le r 1)]
  rfl

theorem rawCompletedAdj_iff (w : List Bool) (i j : Fin I.numComps) :
    rawCompletedAdj I.raw.1 w i.val j.val = true ↔
      I.toGraph.completedEdge (I.unpackFlow w) i j := by
  simp only [rawCompletedAdj_apply, I.comp_eq_getD i, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, RecArrivalGraph.completedEdge_iff]
  constructor
  · rintro ⟨bv, hbv, hbl, re, hre, hp⟩
    let b : I.toGraph.Box i := ⟨bv, hbv⟩
    have hbj : I.toGraph.boxLabel i b = j := by
      apply Fin.ext
      simpa only [toGraph_boxLabel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbv,
        Option.getD_some] using hbl
    obtain ⟨dv, hdv, rfl⟩ := List.mem_map.mp hre
    change dv ∈ rawCalleeExits I.raw.1 i.val b.val at hdv
    rw [I.rawCalleeExits_eq] at hdv
    have hwf := I.comp_wf (I.toGraph.boxLabel i b)
    simp only [rawCompWF_apply, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
    let dx : I.toGraph.ExitNode (I.toGraph.boxLabel i b) :=
      ⟨⟨dv, hwf.1.1.1.1.1.1.1.2 dv hdv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv⟩⟩
    refine ⟨b, hbj, (.callPort b, .retPort b dx), I.toGraph.boxEdge_mem_boxEdges i b dx, ?_⟩
    rw [← I.rawEdgeFlow_eq_unpackFlow w i (I.toGraph.boxEdge_mem_flowEdges i b dx)]
    exact hp
  · rintro ⟨b, rfl, f, hfb, hfp⟩
    obtain ⟨dx, rfl⟩ := I.toGraph.mem_boxEdges_iff.mp hfb
    refine ⟨b.val, b.isLt, ?_, I.edgeToRaw (.callPort b, .retPort b dx), ?_, ?_⟩
    · simp only [toGraph_boxLabel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b.isLt,
        Option.getD_some]
    · exact List.mem_map.mpr ⟨dx.1.val,
        I.rawCalleeExits_eq i b ▸ (Finset.mem_filter.mp dx.2).2, rfl⟩
    · rw [I.rawEdgeFlow_eq_unpackFlow w i (I.toGraph.boxEdge_mem_flowEdges i b dx)]
      exact hfp

theorem rawCheckCompletedAcyclic_iff (w : List Bool) :
    rawCheckCompletedAcyclic I.raw.1 w = true ↔
      ∀ l : Fin I.numComps, ¬Relation.TransGen (I.toGraph.completedEdge (I.unpackFlow w)) l l := by
  simp only [rawCheckCompletedAcyclic_apply, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq]
  constructor
  · intro hac_b l htr
    have hll : l.val < I.raw.1.length := l.isLt
    refine hac_b l.val hll ((getD_iter_rawReachStep (k := I.raw.1.length) _ _ _ l.val hll).mpr ?_)
    obtain ⟨z, hlz, hzl⟩ := Relation.TransGen.head'_iff.mp htr
    have hzl_lt : z.val < I.raw.1.length := z.isLt
    refine ⟨z.val, hzl_lt, ?_, reflTransGen_to_reachIn
      (rtg_mono (fun a b h => (I.rawCompletedAdj_iff w a b).mpr h) hzl)⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hzl_lt,
      Option.map_some, Option.getD_some, (I.rawCompletedAdj_iff w l z).mpr hlz]
  · intro hac sv hsv hbad
    obtain ⟨uv, huv, hi, hrin⟩ :=
      (getD_iter_rawReachStep (k := I.raw.1.length) _ _ _ sv hsv).mp hbad
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range huv,
      Option.map_some, Option.getD_some] at hi
    have h1 := (I.rawCompletedAdj_iff w ⟨sv, hsv⟩ ⟨uv, huv⟩).mp hi
    have h2 := rtg_mono (fun a b h => (I.rawCompletedAdj_iff w a b).mp h)
      (reachIn_to_reflTransGen (u := ⟨uv, huv⟩) (v := ⟨sv, hsv⟩) hrin)
    exact hac ⟨sv, hsv⟩ (Relation.TransGen.head' h1 h2)

theorem rawCheckCallDepReachable_iff (w : List Bool)
    (hrsf : I.toGraph.IsRecSwitchingFlow (I.unpackFlow w)) :
    rawCheckCallDepReachable I.raw.1 w = true ↔
      ∀ l : Fin I.numComps, I.unpackFlow w l ≠ I.toGraph.zeroCompFlow l →
        Relation.ReflTransGen (I.toGraph.callDepEdge (I.unpackFlow w)) 0 l := by
  have hcall_iff : ∀ a b : Fin I.numComps,
      rawCallDepAdj I.raw.1 w a.val b.val = true ↔ I.toGraph.callDepEdge (I.unpackFlow w) a b := by
    intro a b
    simp only [rawCallDepAdj_apply, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      I.rawIsCompPending_iff w a (hrsf.comp a), I.rawCompletedAdj_iff w a b,
      RecArrivalGraph.callDepEdge_iff, RecArrivalGraph.pendingEdge_iff,
        I.rawPendingStepIdx_eq w hrsf a]
    apply or_congr_left
    exact ⟨fun ⟨_, hb⟩ => by
        cases hp : I.toGraph.pendingNext (I.unpackFlow w) a with
        | none => rw [hp] at hb; exact absurd (hb ▸ b.isLt) (lt_irrefl _)
        | some c => rw [hp] at hb; exact congrArg some (Fin.ext hb),
      fun hp => ⟨(I.toGraph.pendingNext_isSome_iff).mp (by rw [hp]; rfl), by rw [hp]⟩⟩
  simp only [rawCheckCallDepReachable_apply, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  constructor
  · intro hreach_b l hnz
    rcases hreach_b l.val l.isLt with hz | hr
    · exact (hnz ((I.rawCheckCompZero_iff w l).mp hz)).elim
    · obtain ⟨u, hu, hi, hrin⟩ :=
        (getD_iter_rawReachStep (k := I.raw.1.length) _ _ _ l.val l.isLt).mp hr
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu,
        Option.map_some, Option.getD_some, decide_eq_true_eq] at hi
      subst hi
      exact rtg_mono (fun a b h => (hcall_iff a b).mp h)
        (reachIn_to_reflTransGen (u := (0 : Fin I.numComps)) (v := l) hrin)
  · intro hreach lv hlv
    by_cases hz : I.unpackFlow w ⟨lv, hlv⟩ = I.toGraph.zeroCompFlow ⟨lv, hlv⟩
    · exact .inl ((I.rawCheckCompZero_iff w ⟨lv, hlv⟩).mpr hz)
    · have h0_lt : 0 < I.raw.1.length := I.numComps_pos
      refine .inr ((getD_iter_rawReachStep (k := I.raw.1.length) _ _ _ lv hlv).mpr
        ⟨0, h0_lt, ?_, ?_⟩)
      · simp [List.getD_eq_getElem?_getD, List.getElem?_range h0_lt]
      · exact reflTransGen_to_reachIn (u := (0 : Fin I.numComps)) (v := ⟨lv, hlv⟩)
          (rtg_mono (fun a b h => (hcall_iff a b).mpr h) (hreach ⟨lv, hlv⟩ hz))

theorem rawCheckRunLike_iff (w : List Bool) :
    rawCheckRunLike I.raw.1 w = true ↔ I.toGraph.IsRunLikeRSF (I.unpackFlow w) := by
  set X := I.unpackFlow w
  simp only [rawCheckRunLike_apply, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨hrsf_b, hlue_b⟩, hpen_b⟩, hstat_b⟩, hac_b⟩, hreach_b⟩
    have hrsf : I.toGraph.IsRecSwitchingFlow X := (I.rawCheckRecSF_iff w).mp hrsf_b
    have hlue : ∀ l, PaperLib.FuncDigraph.IsLueValid (I.toGraph.compLueNext l (X l))
        (I.toGraph.currVertex l (X l)) := fun l => by
      simp only [List.all_eq_true, List.mem_range] at hlue_b
      exact (I.rawCheckCompLueValid_iff w l (hrsf.comp l)).mp (hlue_b l.val l.isLt)
    -- Pending chain from `hpen_b`.
    set r := (I.toGraph.pendingComps X).card
    simp only [rawCheckPendingChain_apply, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hpen_b
    obtain ⟨⟨hm_pen, hr_lt⟩, hJ_surj⟩ := hpen_b
    have hr_eq : (rawPendingList I.raw.1 w).length = r := I.rawPendingList_length w hrsf
    rw [hr_eq] at hm_pen hr_lt hJ_surj
    have hlt_all : ∀ i : Fin (r + 1), (rawPendingStepIdx I.raw.1 w)^[i.val] 0 < I.numComps := by
      intro i
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with h | heq
      · exact (hm_pen i.val h).1
      · rw [heq]; exact hr_lt
    let j : Fin (r + 1) → Fin I.numComps := fun i => ⟨_, hlt_all i⟩
    have hJ_iff : ∀ l : Fin I.numComps, l ∈ I.toGraph.pendingComps X ↔
      ∃ m : Fin r, j m.castSucc = l := by
      intro l
      constructor
      · intro hl
        have hlm : l.val ∈ rawPendingList I.raw.1 w :=
          List.mem_filter.mpr ⟨List.mem_range.mpr l.isLt,
            (I.rawIsCompPending_iff w l (hrsf.comp l)).mpr hl⟩
        obtain ⟨m, hm, heq⟩ := List.any_eq_true.mp (hJ_surj l.val hlm)
        exact ⟨⟨m, List.mem_range.mp hm⟩, Fin.ext (of_decide_eq_true heq)⟩
      · rintro ⟨m, rfl⟩
        exact (I.rawIsCompPending_iff w _ (hrsf.comp _)).mp (hm_pen m.val m.isLt).2
    have hstep_m : ∀ m : Fin r, I.toGraph.pendingNext X (j m.castSucc) = some (j m.succ) := by
      intro m
      have h1 : rawPendingStepIdx I.raw.1 w (j m.castSucc).val = (j m.succ).val :=
        (Function.iterate_succ_apply' (rawPendingStepIdx I.raw.1 w) m.val 0).symm
      rw [I.rawPendingStepIdx_eq w hrsf (j m.castSucc)] at h1
      cases hp : I.toGraph.pendingNext X (j m.castSucc) with
      | none =>
        rw [hp] at h1
        exact absurd (h1 ▸ (j m.succ).isLt) (lt_irrefl _)
      | some c =>
        rw [hp] at h1; dsimp only at h1
        exact congrArg some (Fin.ext h1)
    -- Surjection `Fin r → pendingComps X` gives injectivity on `Fin r`.
    let g : Fin r → I.toGraph.pendingComps X :=
      fun m => ⟨j m.castSucc, (hJ_iff _).mpr ⟨m, rfl⟩⟩
    have hg_surj : Function.Surjective g := fun ⟨l, hl⟩ => by
      obtain ⟨m, hm⟩ := (hJ_iff l).mp hl
      exact ⟨m, Subtype.ext hm⟩
    have hg_inj : Function.Injective g :=
      Finite.injective_iff_surjective_of_equiv
        (Fintype.equivOfCardEq (by simp [r])).symm |>.mpr hg_surj
    have hj_inj : ∀ a b : Fin r, j a.castSucc = j b.castSucc → a = b :=
      fun a b h => hg_inj (Subtype.ext h)
    have hchain : I.toGraph.IsPendingChain X j := by
      refine ⟨rfl, Fin.ext rfl, hj_inj, hJ_iff, fun a c => ?_⟩
      change I.toGraph.pendingNext X a = some c ↔ _
      constructor
      · intro hac
        have ha : a ∈ I.toGraph.pendingComps X :=
          (I.toGraph.pendingNext_isSome_iff).mp (by rw [hac]; rfl)
        obtain ⟨m, rfl⟩ := (hJ_iff a).mp ha
        exact ⟨m, rfl, (Option.some_injective _ ((hstep_m m).symm.trans hac)).symm⟩
      · rintro ⟨m, rfl, rfl⟩; exact hstep_m m
    have hact_val : rawActiveComp I.raw.1 w = (I.toGraph.activeComp X).val := by
      simp only [rawActiveComp_apply]
      rw [hr_eq, hchain.activeComp_eq]; rfl
    have hstat : ∀ l, l ∈ I.toGraph.pendingComps X ∨ l ∈ I.toGraph.completeComps X ∨
        X l = I.toGraph.zeroCompFlow l ∨ l = I.toGraph.activeComp X := fun l => by
      simp only [rawCheckCompStatus_apply, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        decide_eq_true_eq, hact_val] at hstat_b
      rcases hstat_b l.val l.isLt with ((hp | hc) | hz) | ha
      · exact .inl ((I.rawIsCompPending_iff w l (hrsf.comp l)).mp hp)
      · exact .inr (.inl ((I.rawIsCompComplete_iff w l (hrsf.comp l)).mp hc))
      · exact .inr (.inr (.inl ((I.rawCheckCompZero_iff w l).mp hz)))
      · exact .inr (.inr (.inr (Fin.ext ha)))
    exact ⟨hrsf, hlue, ⟨j, hchain⟩, hstat, (I.rawCheckCompletedAcyclic_iff w).mp hac_b,
      (I.rawCheckCallDepReachable_iff w hrsf).mp hreach_b⟩
  · intro hrl
    have hrsf := hrl.rsf
    refine ⟨⟨⟨⟨⟨(I.rawCheckRecSF_iff w).mpr hrsf, ?_⟩, ?_⟩, ?_⟩,
      (I.rawCheckCompletedAcyclic_iff w).mpr hrl.comAcyclic⟩,
      (I.rawCheckCallDepReachable_iff w hrsf).mpr hrl.reachable⟩
    · simp only [List.all_eq_true, List.mem_range]
      intro lv hlv
      exact (I.rawCheckCompLueValid_iff w ⟨lv, hlv⟩ (hrsf.comp _)).mpr (hrl.compLue ⟨lv, hlv⟩)
    · set r := (I.toGraph.pendingComps X).card
      obtain ⟨j, hj⟩ := hrl.pendingChain
      have hr_eq : (rawPendingList I.raw.1 w).length = r := I.rawPendingList_length w hrsf
      simp only [rawCheckPendingChain_apply, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        List.any_eq_true, decide_eq_true_eq, hr_eq]
      have hit_eq : ∀ n (hn : n ≤ r),
          (rawPendingStepIdx I.raw.1 w)^[n] 0 = (j ⟨n, Nat.lt_succ_of_le hn⟩).val :=
        fun n hn => by
          rw [show (0 : ℕ) = (0 : Fin I.numComps).val from rfl,
            I.rawPendingStepIdx_iter w hrsf n 0, hj.iter_eq n hn]
      refine ⟨⟨fun m hm => ?_, ?_⟩, fun lv hlm => ?_⟩
      · rw [hit_eq m hm.le]
        exact ⟨(j ⟨m, Nat.lt_succ_of_le hm.le⟩).isLt,
          (I.rawIsCompPending_iff w _ (hrsf.comp _)).mpr ((hj.2.2.2.1 _).mpr ⟨⟨m, hm⟩, rfl⟩)⟩
      · rw [hit_eq r le_rfl]; exact (j ⟨r, Nat.lt_succ_self r⟩).isLt
      · simp only [rawPendingList_apply, List.mem_filter, List.mem_range] at hlm
        obtain ⟨hlv, hp⟩ := hlm
        obtain ⟨m, hm⟩ := (hj.2.2.2.1 ⟨lv, hlv⟩).mp
          ((I.rawIsCompPending_iff w ⟨lv, hlv⟩ (hrsf.comp _)).mp hp)
        exact ⟨m.val, m.isLt, by rw [hit_eq m.val m.isLt.le]; exact congrArg Fin.val hm⟩
    · have hst : ∀ lv : ℕ, lv < I.raw.1.length →
          (rawIsCompPending I.raw.1 w lv || rawIsCompComplete I.raw.1 w lv ||
            rawCheckCompZero I.raw.1 w lv ||
            decide (lv = (I.toGraph.activeComp (I.unpackFlow w)).val)) = true := by
        intro lv hlv
        let l₀ : Fin I.numComps := ⟨lv, hlv⟩
        rcases hrl.compStatus l₀ with hp | hc | hz | ha
        · rw [(I.rawIsCompPending_iff w l₀ (hrsf.comp l₀)).mpr hp]; rfl
        · rw [(I.rawIsCompComplete_iff w l₀ (hrsf.comp l₀)).mpr hc, Bool.or_true]; rfl
        · rw [(I.rawCheckCompZero_iff w l₀).mpr hz, Bool.or_true]; rfl
        · rw [decide_eq_true (congrArg Fin.val ha), Bool.or_true]
      simp only [rawCheckCompStatus_apply, List.all_eq_true, List.mem_range,
        I.rawActiveComp_eq w hrl]
      exact hst

theorem rawCheckComplete_iff (w : List Bool)
    (hrsf : I.toGraph.IsRecSwitchingFlow (I.unpackFlow w)) :
    rawCheckComplete I.raw.1 w = true ↔ I.toGraph.IsCompleteRSF (I.unpackFlow w) :=
  I.rawIsCompComplete_iff w 0 (hrsf.comp 0)

theorem rawCheckLassoed_iff (w : List Bool)
    (hrl : I.toGraph.IsRunLikeRSF (I.unpackFlow w)) :
    rawCheckLassoed I.raw.1 w = true ↔ I.toGraph.IsLassoedRSF (I.unpackFlow w) := by
  simp only [rawCheckLassoed_apply, RecArrivalGraph.isLassoedRSF_iff]
  rw [I.rawActiveComp_eq w hrl]
  exact I.rawIsCompPending_iff w _ (hrl.rsf.comp _)

theorem rawCheckOverflowing_iff (w : List Bool) :
    rawCheckOverflowing I.raw.1 w = true ↔ I.toGraph.IsOverflowing (I.unpackFlow w) := by
  simp only [rawCheckOverflowing_apply, List.any_eq_true, List.mem_range, decide_eq_true_eq,
    RecArrivalGraph.isOverflowing_iff]
  constructor
  · rintro ⟨lv, hlv, re, hre, hge⟩
    obtain ⟨e, he, rfl⟩ := ((I.rawCompEdges_spec ⟨lv, hlv⟩).2 re).mp hre
    refine ⟨⟨lv, hlv⟩, e, he, ?_⟩
    simpa only [rawCompOverflowBound_apply, (I.rawVertList_nodup_and_card ⟨lv, hlv⟩).2,
      RecArrivalGraph.compOverflowBound_eq, I.rawEdgeFlow_eq_unpackFlow w ⟨lv, hlv⟩ he] using hge
  · rintro ⟨l, e, he, hge⟩
    refine ⟨l.val, l.isLt, I.edgeToRaw e, ((I.rawCompEdges_spec l).2 _).mpr ⟨e, he, rfl⟩, ?_⟩
    simpa only [rawCompOverflowBound_apply, (I.rawVertList_nodup_and_card l).2,
      RecArrivalGraph.compOverflowBound_eq, I.rawEdgeFlow_eq_unpackFlow w l he] using hge

theorem rawApplyDelta_add_eq {X : I.toGraph.RecFlow}
    (hb : I.toGraph.IsBoundedFlow I.toGraph.maxFlowBound X)
    (i : Fin I.numComps) {e : I.toGraph.Vertex i × I.toGraph.Vertex i}
    (he : e ∈ I.toGraph.flowEdges i)
    (hb' : I.toGraph.IsBoundedFlow I.toGraph.maxFlowBound
      (I.toGraph.addFlow X (I.toGraph.unitFlow i e))) :
    rawApplyDelta I.raw.1 (I.encodeFlow X) (i.val, I.edgeToRaw e) true =
      I.encodeFlow (I.toGraph.addFlow X (I.toGraph.unitFlow i e)) := by
  set X' := I.toGraph.addFlow X (I.toGraph.unitFlow i e)
  have hmap : ((List.range (rawAllEdges I.raw.1).length).map fun idx =>
      if decide ((rawAllEdges I.raw.1).getD idx defaultRawGlobalEdge = (i.val, I.edgeToRaw e)) then
        readFlowSlice (rawCoordBits I.raw.1) (I.encodeFlow X) idx + 1
      else readFlowSlice (rawCoordBits I.raw.1) (I.encodeFlow X) idx) =
      (rawAllEdges I.raw.1).map (I.evalGlobalEdge X') := by
    apply List.ext_getElem (by simp)
    intro idx h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hlt : idx < (rawAllEdges I.raw.1).length := by simpa using h1
    have hgd : (rawAllEdges I.raw.1).getD idx defaultRawGlobalEdge =
        (rawAllEdges I.raw.1)[idx] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [hgd]
    set ge0 := (rawAllEdges I.raw.1)[idx]
    have hmem : ge0 ∈ rawAllEdges I.raw.1 := List.getElem_mem hlt
    simp only [rawAllEdges_apply] at hmem
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hmem
    obtain ⟨lv, hlv, re, hre, hge⟩ := hmem
    let l₀ : Fin I.numComps := ⟨lv, hlv⟩
    obtain ⟨e₀, he₀, her₀⟩ := ((I.rawCompEdges_spec l₀).2 re).mp hre
    have hsl : readFlowSlice (rawCoordBits I.raw.1) (I.encodeFlow X) idx = X l₀ e₀ := by
      have hlk := I.lookupPackedFlow_encodeFlow hb l₀ he₀
      simp only [lookupPackedFlow_apply] at hlk
      rw [her₀, show (l₀.val, re) = ge0 from hge, I.findIdx?_rawAllEdges_self idx hlt] at hlk
      exact hlk
    have hev : I.evalGlobalEdge X' ge0 = X' l₀ e₀ := by
      classical
      rw [← hge, ← her₀]; simp only [evalGlobalEdge_apply]
      have hex : ∃ e' ∈ I.toGraph.flowEdges l₀,
          I.edgeToRaw e' = I.edgeToRaw e₀ := ⟨e₀, he₀, rfl⟩
      rw [dite_eq_left l₀.isLt, dite_eq_left hex]
      exact congrArg (X' l₀) (I.edgeToRaw_injective l₀ hex.choose_spec.2)
    rw [hsl, hev, ← hge, ← her₀]
    by_cases hli : l₀ = i
    · subst hli
      have hlv_eq : lv = l₀.val := rfl
      by_cases hee : e₀ = e
      · subst hee
        simp [hlv_eq, X', RecArrivalGraph.addFlow_apply, RecArrivalGraph.unitFlow_self,
          RecArrivalGraph.addCompFlow_apply, RecArrivalGraph.unitCompFlow_apply]
      · have hne : I.edgeToRaw e₀ ≠ I.edgeToRaw e := fun h => hee (I.edgeToRaw_injective _ h)
        simp [hlv_eq, hee, hne, X', RecArrivalGraph.addFlow_apply, RecArrivalGraph.unitFlow_self,
          RecArrivalGraph.addCompFlow_apply, RecArrivalGraph.unitCompFlow_apply]
    · have hne : lv ≠ i.val := fun h => hli (Fin.ext h)
      simp [hne, X', RecArrivalGraph.addFlow_apply, I.toGraph.unitFlow_of_ne e hli,
        RecArrivalGraph.addCompFlow_apply, RecArrivalGraph.zeroCompFlow_apply]
  simp only [rawApplyDelta_apply]
  simp only [↓reduceIte]
  rw [← List.flatMap_map, hmap, List.flatMap_map]; rfl

theorem rawApplyDelta_sub_eq {X : I.toGraph.RecFlow}
    (hb : I.toGraph.IsBoundedFlow I.toGraph.maxFlowBound X)
    (i : Fin I.numComps) {e : I.toGraph.Vertex i × I.toGraph.Vertex i}
    (he : e ∈ I.toGraph.flowEdges i) :
    rawApplyDelta I.raw.1 (I.encodeFlow X) (i.val, I.edgeToRaw e) false =
      I.encodeFlow (I.toGraph.subUnitFlow X i e) := by
  set X' := I.toGraph.subUnitFlow X i e
  have hmap : ((List.range (rawAllEdges I.raw.1).length).map fun idx =>
      if decide ((rawAllEdges I.raw.1).getD idx defaultRawGlobalEdge = (i.val, I.edgeToRaw e)) then
        readFlowSlice (rawCoordBits I.raw.1) (I.encodeFlow X) idx - 1
      else readFlowSlice (rawCoordBits I.raw.1) (I.encodeFlow X) idx) =
      (rawAllEdges I.raw.1).map (I.evalGlobalEdge X') := by
    apply List.ext_getElem (by simp)
    intro idx h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hlt : idx < (rawAllEdges I.raw.1).length := by simpa using h1
    have hgd : (rawAllEdges I.raw.1).getD idx defaultRawGlobalEdge =
        (rawAllEdges I.raw.1)[idx] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [hgd]
    set ge0 := (rawAllEdges I.raw.1)[idx]
    have hmem : ge0 ∈ rawAllEdges I.raw.1 := List.getElem_mem hlt
    simp only [rawAllEdges_apply] at hmem
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hmem
    obtain ⟨lv, hlv, re, hre, hge⟩ := hmem
    let l₀ : Fin I.numComps := ⟨lv, hlv⟩
    obtain ⟨e₀, he₀, her₀⟩ := ((I.rawCompEdges_spec l₀).2 re).mp hre
    have hsl : readFlowSlice (rawCoordBits I.raw.1) (I.encodeFlow X) idx = X l₀ e₀ := by
      have hlk := I.lookupPackedFlow_encodeFlow hb l₀ he₀
      simp only [lookupPackedFlow_apply] at hlk
      rw [her₀, show (l₀.val, re) = ge0 from hge, I.findIdx?_rawAllEdges_self idx hlt] at hlk
      exact hlk
    have hev : I.evalGlobalEdge X' ge0 = X' l₀ e₀ := by
      classical
      rw [← hge, ← her₀]; simp only [evalGlobalEdge_apply]
      have hex : ∃ e' ∈ I.toGraph.flowEdges l₀,
          I.edgeToRaw e' = I.edgeToRaw e₀ := ⟨e₀, he₀, rfl⟩
      rw [dite_eq_left l₀.isLt, dite_eq_left hex]
      exact congrArg (X' l₀) (I.edgeToRaw_injective l₀ hex.choose_spec.2)
    rw [hsl, hev, ← hge, ← her₀]
    by_cases hli : l₀ = i
    · subst hli
      have hlv_eq : lv = l₀.val := rfl
      by_cases hee : e₀ = e
      · subst hee
        simp [hlv_eq, X', RecArrivalGraph.subUnitFlow_apply, RecArrivalGraph.unitFlow_self,
          RecArrivalGraph.subCompFlow_apply, RecArrivalGraph.unitCompFlow_apply]
      · have hne : I.edgeToRaw e₀ ≠ I.edgeToRaw e := fun h => hee (I.edgeToRaw_injective _ h)
        simp [hlv_eq, hee, hne, X', RecArrivalGraph.subUnitFlow_apply,
          RecArrivalGraph.unitFlow_self,
          RecArrivalGraph.subCompFlow_apply, RecArrivalGraph.unitCompFlow_apply]
    · have hne : lv ≠ i.val := fun h => hli (Fin.ext h)
      simp [hne, X', RecArrivalGraph.subUnitFlow_apply, I.toGraph.unitFlow_of_ne e hli,
        RecArrivalGraph.subCompFlow_apply, RecArrivalGraph.zeroCompFlow_apply]
  simp only [rawApplyDelta_apply]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← List.flatMap_map, hmap, List.flatMap_map]; rfl

theorem rawComputeIncEdge_eq (w : List Bool)
    (hrl : I.toGraph.IsRunLikeRSF (I.unpackFlow w))
    (hnc : ¬I.toGraph.IsCompleteRSF (I.unpackFlow w))
    (hnl : ¬I.toGraph.IsLassoedRSF (I.unpackFlow w))
    {p : Σ i : Fin I.numComps, I.toGraph.Vertex i × I.toGraph.Vertex i}
    (hp : I.toGraph.computeIncPair (I.unpackFlow w) = some p) :
    rawComputeIncEdge I.raw.1 w = (p.1.val, I.edgeToRaw p.2) := by
  set X := I.unpackFlow w
  set c := I.toGraph.activeComp X
  have hac_eq : rawActiveComp I.raw.1 w = c.val := I.rawActiveComp_eq w hrl
  simp only [rawComputeIncEdge_apply]
  rw [hac_eq, I.rawCurrVert_eq_of_isCompSF w c (hrl.rsf.comp c)]
  simp only [RecArrivalGraph.computeIncPair_apply] at hp
  rw [ite_eq_right (not_or.mpr ⟨hnc, hnl⟩)] at hp
  by_cases hs : (I.toGraph.currVertex c (X c)).IsSource
  · rw [dite_eq_left hs, Option.some.injEq] at hp
    subst hp
    rw [(I.rawSourceSuccs_spec c _).1 hs]
    dsimp only [RecArrivalGraph.nextSwitchDest_apply, edgeToRaw_apply]
    have h0 := I.rawEdgeFlow_eq_unpackFlow w c
      (I.toGraph.s0_mem_flowEdges c ⟨I.toGraph.currVertex c (X c), hs⟩)
    have h1 := I.rawEdgeFlow_eq_unpackFlow w c
      (I.toGraph.s1_mem_flowEdges c ⟨I.toGraph.currVertex c (X c), hs⟩)
    simp only [edgeToRaw_apply] at h0 h1
    rw [h0, h1]
    by_cases heq : X c (I.toGraph.currVertex c (X c), (I.toGraph.s0 c ⟨_, hs⟩).1) =
        X c (I.toGraph.currVertex c (X c), (I.toGraph.s1 c ⟨_, hs⟩).1)
    · rw [ite_eq_left (decide_eq_true heq), ite_eq_left heq]
    · have hdf : decide (I.unpackFlow w c
          (I.toGraph.currVertex c (X c), (I.toGraph.s0 c ⟨_, hs⟩).1) =
          I.unpackFlow w c (I.toGraph.currVertex c (X c), (I.toGraph.s1 c ⟨_, hs⟩).1)) = false :=
        decide_eq_false heq
      rw [hdf, ite_eq_right Bool.false_ne_true, ite_eq_right heq]
  · rw [dite_eq_right hs] at hp
    rw [(I.rawSourceSuccs_spec c _).2 hs, I.rawPrevPendingComp_eq w hrl]
    set i := I.toGraph.prevPendingComp X
    rw [I.rawCurrVert_eq_of_isCompSF w i (hrl.rsf.comp i)]
    have hpeq : (match I.toGraph.currVertex c (X c) with
        | .node d' =>
          if hd' : d' ∈ I.toGraph.exits c then
            match I.toGraph.currVertex i (X i) with
            | .callPort b =>
              if hbc : I.toGraph.boxLabel i b = c then
                some (⟨i, (.callPort b, .retPort b (hbc.symm ▸ ⟨d', hd'⟩))⟩ :
                  Σ j, I.toGraph.Vertex j × I.toGraph.Vertex j)
              else none
            | _ => none
          else none
        | _ => none) = some p := by
      rw [← hp]
      exact (match I.toGraph.currVertex (I.toGraph.activeComp X)
          (X (I.toGraph.activeComp X)), hs with
        | .node _, _ => by
          dsimp only
          split_ifs
          · exact match I.toGraph.currVertex i (X i) with
              | .callPort _ => rfl
              | .node _ => rfl
              | .retPort _ _ => rfl
          · rfl
        | .callPort _, _ => rfl
        | .retPort _ _, _ => rfl)
    have hdval : ∀ {l₁ l₂ : Fin I.numComps} (he : l₁ = l₂) (x : I.toGraph.ExitNode l₂),
        (he.symm ▸ x : I.toGraph.ExitNode l₁).1.val = x.1.val := by rintro _ _ rfl _; rfl
    cases hvc : I.toGraph.currVertex c (X c) with
    | callPort _ => rw [hvc] at hpeq; cases hpeq
    | retPort _ _ => rw [hvc] at hpeq; cases hpeq
    | node d =>
      rw [hvc] at hpeq; dsimp only at hpeq
      split_ifs at hpeq with hd
      cases hvi : I.toGraph.currVertex i (X i) with
      | node _ => rw [hvi] at hpeq; cases hpeq
      | retPort _ _ => rw [hvi] at hpeq; cases hpeq
      | callPort b =>
        rw [hvi] at hpeq; dsimp only at hpeq
        split_ifs at hpeq with hbc
        cases Option.some_injective _ hpeq
        simp [vertToRaw_node, vertToRaw_callPort, vertToRaw_retPort, edgeToRaw_apply,
          hdval hbc ⟨d, hd⟩]

theorem rawComputeDecEdge_eq (w : List Bool)
    (hrl : I.toGraph.IsRunLikeRSF (I.unpackFlow w))
    (hnz : I.unpackFlow w ≠ I.toGraph.zeroFlow)
    {p : Σ i : Fin I.numComps, I.toGraph.Vertex i × I.toGraph.Vertex i}
    (hp : I.toGraph.computeDecPair (I.unpackFlow w) = some p) :
    rawComputeDecEdge I.raw.1 w = (p.1.val, I.edgeToRaw p.2) := by
  set X := I.unpackFlow w
  set c := I.toGraph.activeComp X
  have hcc_iff : rawCheckCCZero I.raw.1 w c.val = true ↔ I.toGraph.completedCallCount X c = 0 := by
    rw [← not_iff_not, Bool.not_eq_true, ← ne_eq, ← Nat.pos_iff_ne_zero,
      I.toGraph.completedCallCount_pos_iff_exists_completedEdge]
    simp only [rawCheckCCZero_apply, List.all_eq_false, List.mem_range, Bool.not_eq_true',
      Bool.not_eq_false]
    exact ⟨fun ⟨iv, hiv, h⟩ => ⟨⟨iv, hiv⟩, (I.rawCompletedAdj_iff w ⟨iv, hiv⟩ c).mp h⟩,
      fun ⟨i, h⟩ => ⟨i.val, i.isLt, (I.rawCompletedAdj_iff w i c).mpr h⟩⟩
  have hfv_iff : I.toGraph.compFlowVal c (X c) = 0 ↔ X c = I.toGraph.zeroCompFlow c :=
    ((hrl.rsf.comp c).spec.eq_zeroCompFlow_iff_compFlowVal_eq_zero).symm
  have hcond_eq :
      ((!(rawIsCompPending I.raw.1 w c.val) && !(rawCheckCompZero I.raw.1 w c.val) &&
        rawCheckCCZero I.raw.1 w c.val) = true) ↔
      (c ∉ I.toGraph.pendingComps X ∧ I.toGraph.compFlowVal c (X c) ≠ 0 ∧
        I.toGraph.completedCallCount X c = 0) := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      I.rawIsCompPending_iff w c (hrl.rsf.comp c), I.rawCheckCompZero_iff w c, hcc_iff, hfv_iff,
      ne_eq, and_assoc]
    rfl
  have hval_nz : I.toGraph.flowVal X ≠ 0 := by
    intro hv0; apply hnz; funext l e
    by_cases he : e ∈ I.toGraph.flowEdges l
    · have hl0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hv0 l
        (Finset.mem_univ l)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hl0 e he
    · exact (hrl.rsf.comp l).spec.supported e he
  simp only [RecArrivalGraph.computeDecPair_apply] at hp
  rw [ite_eq_right hval_nz] at hp
  set i : Fin I.numComps :=
    if c ∉ I.toGraph.pendingComps X ∧ I.toGraph.compFlowVal c (X c) ≠ 0 ∧
        I.toGraph.completedCallCount X c = 0 then c
    else I.toGraph.prevPendingComp X
  have hi_val :
      (if !(rawIsCompPending I.raw.1 w c.val) && !(rawCheckCompZero I.raw.1 w c.val) &&
          rawCheckCCZero I.raw.1 w c.val then c.val
       else rawPrevPendingComp I.raw.1 w) = i.val := by
    by_cases hc : c ∉ I.toGraph.pendingComps X ∧ I.toGraph.compFlowVal c (X c) ≠ 0 ∧
        I.toGraph.completedCallCount X c = 0
    · rw [ite_eq_left (hcond_eq.mpr hc)]; simp only [i, ite_eq_left hc]
    · have hfb : (!(rawIsCompPending I.raw.1 w c.val) && !(rawCheckCompZero I.raw.1 w c.val) &&
          rawCheckCCZero I.raw.1 w c.val) = false :=
        Bool.eq_false_iff.mpr fun ht => hc (hcond_eq.mp ht)
      rw [hfb, ite_eq_right Bool.false_ne_true, I.rawPrevPendingComp_eq w hrl]
      simp only [i, ite_eq_right hc]; rfl
  have hac_eq : rawActiveComp I.raw.1 w = c.val := I.rawActiveComp_eq w hrl
  simp only [rawComputeDecEdge_apply]
  rw [hac_eq, hi_val]
  set wt := I.toGraph.currVertex i (X i)
  cases hfl : (Finset.univ.filter fun u : I.toGraph.Vertex i =>
      I.toGraph.IsCompLastUsedPred i (X i) wt u).toList with
  | nil =>
    have hpeq : (none : Option (Σ j, I.toGraph.Vertex j × I.toGraph.Vertex j)) = some p := by
      rw [← hp]; simp only [i, wt, c] at hfl; rw [hfl]
    cases hpeq
  | cons u rest =>
    have hpeq : some (⟨i, (u, wt)⟩ : Σ j, I.toGraph.Vertex j × I.toGraph.Vertex j) = some p := by
      rw [← hp]; simp only [i, wt, c] at hfl ⊢; rw [hfl]
    have hp' := Option.some_injective _ hpeq.symm
    clear hp; rename' hp' => hp
    have hu_mem : u ∈ Finset.univ.filter (fun u' => I.toGraph.IsCompLastUsedPred i (X i) wt u') :=
      Finset.mem_toList.mp (hfl ▸ List.mem_cons_self)
    have hu_pred : I.toGraph.IsCompLastUsedPred i (X i) wt u := (Finset.mem_filter.mp hu_mem).2
    have hi_nz : X i ≠ I.toGraph.zeroCompFlow i := by
      intro hiz
      have hpos := ((hrl.rsf.comp i).spec.pos_and_mem_of_lueStep hu_pred.1).2
      rw [hiz] at hpos; exact Nat.lt_irrefl 0 hpos
    obtain ⟨_, _, huniq⟩ :=
      (hrl.rsf.comp i).spec.existsUnique_lastUsedPred (hrl.compLue i) hi_nz
    have hpred_idx : ∀ u' : I.toGraph.Vertex i,
        let ui := rawVertIdx I.raw.1 i.val (some (I.vertToRaw u'))
        let wIdx := rawVertIdx I.raw.1 i.val (some (I.vertToRaw wt))
        (decide (rawCompLueStepIdx I.raw.1 w i.val ui = wIdx) &&
          (!(rawLueOnCycleIdx I.raw.1 w i.val wIdx) ||
            rawLueOnCycleIdx I.raw.1 w i.val ui)) = true ↔
        I.toGraph.IsCompLastUsedPred i (X i) wt u' := by
      intro u'
      have hstep : rawCompLueStepIdx I.raw.1 w i.val
          (rawVertIdx I.raw.1 i.val (some (I.vertToRaw u'))) =
          rawVertIdx I.raw.1 i.val ((I.toGraph.compLueNext i (X i) u').map I.vertToRaw) :=
        I.rawCompLueStepIdx_iter w i (hrl.rsf.comp i) 1 u'
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        hstep, RecArrivalGraph.isCompLastUsedPred_iff]
      apply and_congr
      · constructor
        · intro heq
          cases hn : I.toGraph.compLueNext i (X i) u' with
          | none =>
            rw [hn, Option.map_none] at heq
            have := (I.rawVertIdx_spec i wt).1
            change (rawVertList I.raw.1 i.val).length = _ at heq; omega
          | some z =>
            rw [hn, Option.map_some] at heq
            exact congrArg some (I.rawVertIdx_inj i heq)
        · intro hn; rw [hn, Option.map_some]
      · constructor
        · intro hor hcw
          rcases hor with hf | ht
          · exact absurd ((I.rawLueOnCycleIdx_iff w i (hrl.rsf.comp i) wt).mpr hcw)
              (by rw [hf]; decide)
          · exact (I.rawLueOnCycleIdx_iff w i (hrl.rsf.comp i) u').mp ht
        · intro himp
          by_cases hcw : PaperLib.FuncDigraph.OnCycle (I.toGraph.compLueNext i (X i)) wt
          · exact .inr ((I.rawLueOnCycleIdx_iff w i (hrl.rsf.comp i) u').mpr (himp hcw))
          · exact .inl (Bool.eq_false_iff.mpr fun ht =>
              hcw ((I.rawLueOnCycleIdx_iff w i (hrl.rsf.comp i) wt).mp ht))
    subst hp
    rw [I.rawCurrVert_eq_of_isCompSF w i (hrl.rsf.comp i)]
    cases hf : (List.range (rawVertList I.raw.1 i.val).length).find? _ with
    | none =>
      have hno := List.find?_eq_none.mp hf _ (List.mem_range.mpr (I.rawVertIdx_spec i u).1)
      exact (hno ((hpred_idx u).mpr hu_pred)).elim
    | some ui =>
      have hui_lt : ui < (rawVertList I.raw.1 i.val).length :=
        List.mem_range.mp (List.mem_of_find?_eq_some hf)
      obtain ⟨u', rfl⟩ := I.exists_vert_of_idx i hui_lt
      have hu'_pred : I.toGraph.IsCompLastUsedPred i (X i) wt u' :=
        (hpred_idx u').mp (List.find?_some (p := fun ui =>
          let wIdx := rawVertIdx I.raw.1 i.val (some (I.vertToRaw wt))
          decide (rawCompLueStepIdx I.raw.1 w i.val ui = wIdx) &&
            (!(rawLueOnCycleIdx I.raw.1 w i.val wIdx) ||
              rawLueOnCycleIdx I.raw.1 w i.val ui)) hf)
      have hu'_eq : u' = u := (huniq u' hu'_pred).trans (huniq u hu_pred).symm
      subst hu'_eq
      simp only [Option.getD_some, (I.rawVertIdx_spec i u').2, edgeToRaw_apply]
      rfl

theorem rawCheckJustOverflowing_iff (w : List Bool)
    (hw : I.isValidFlowBits w = true)
    (hrl : I.toGraph.IsRunLikeRSF (I.unpackFlow w)) :
    rawCheckJustOverflowing I.raw.1 w = true ↔ I.toGraph.IsJustOverflowing (I.unpackFlow w) := by
  obtain ⟨hb, henc⟩ := I.unpackFlow_isBoundedFlow_and_encode hw
  set X := I.unpackFlow w
  simp only [rawCheckJustOverflowing_apply, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    I.rawCheckComplete_iff w hrl.rsf, I.rawCheckOverflowing_iff w, I.rawCheckAllZero_iff w hw,
    RecArrivalGraph.isJustOverflowing_iff]
  constructor
  · rintro ⟨⟨⟨hnc, hov⟩, hnz⟩, hno_dec⟩
    obtain ⟨p, hp, hpm, -, hsub_rl, -⟩ := hrl.computeDecPair_spec.2 hnz
    refine ⟨hnc, hov, ?_⟩
    rw [hp]
    have hdelta : rawApplyDelta I.raw.1 w (rawComputeDecEdge I.raw.1 w) false =
        I.encodeFlow (I.toGraph.subUnitFlow X p.1 p.2) := by
      rw [I.rawComputeDecEdge_eq w hrl hnz hp]
      conv_lhs => rw [← henc]
      exact I.rawApplyDelta_sub_eq hb p.1 hpm
    have hsub_b : I.toGraph.IsBoundedFlow I.toGraph.maxFlowBound
        (I.toGraph.subUnitFlow X p.1 p.2) :=
      ⟨fun l e he => (hsub_rl.rsf.comp l).spec.supported e he,
        fun l e he => (Nat.sub_le _ _).trans (hb.2 l e he)⟩
    rw [hdelta, I.rawCheckOverflowing_iff, I.unpackFlow_encodeFlow hsub_b] at hno_dec
    exact hno_dec
  · rintro ⟨hnc, hov, hno_dec⟩
    have hnz : X ≠ I.toGraph.zeroFlow := fun hz => I.toGraph.not_isOverflowing_zeroFlow (hz ▸ hov)
    obtain ⟨p, hp, hpm, -, hsub_rl, -⟩ := hrl.computeDecPair_spec.2 hnz
    rw [hp] at hno_dec
    refine ⟨⟨⟨hnc, hov⟩, hnz⟩, ?_⟩
    have hdelta : rawApplyDelta I.raw.1 w (rawComputeDecEdge I.raw.1 w) false =
        I.encodeFlow (I.toGraph.subUnitFlow X p.1 p.2) := by
      rw [I.rawComputeDecEdge_eq w hrl hnz hp]
      conv_lhs => rw [← henc]
      exact I.rawApplyDelta_sub_eq hb p.1 hpm
    have hsub_b : I.toGraph.IsBoundedFlow I.toGraph.maxFlowBound
        (I.toGraph.subUnitFlow X p.1 p.2) :=
      ⟨fun l e he => (hsub_rl.rsf.comp l).spec.supported e he,
        fun l e he => (Nat.sub_le _ _).trans (hb.2 l e he)⟩
    rw [hdelta, I.rawCheckOverflowing_iff, I.unpackFlow_encodeFlow hsub_b]
    exact hno_dec

theorem rawCheckPostOverflowing_iff (w : List Bool)
    (hw : I.isValidFlowBits w = true)
    (hrl : I.toGraph.IsRunLikeRSF (I.unpackFlow w)) :
    rawCheckPostOverflowing I.raw.1 w = true ↔ I.toGraph.IsPostOverflowing (I.unpackFlow w) := by
  simp only [rawCheckPostOverflowing_apply, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    I.rawCheckComplete_iff w hrl.rsf, I.rawCheckOverflowing_iff w,
    I.rawCheckJustOverflowing_iff w hw hrl, RecArrivalGraph.isPostOverflowing_iff, and_assoc]

theorem rawCheckFinished_iff (w : List Bool)
    (hw : I.isValidFlowBits w = true)
    (hrl : I.toGraph.IsRunLikeRSF (I.unpackFlow w)) :
    rawCheckFinished I.raw.1 w = true ↔ I.toGraph.IsFinishedRSF (I.unpackFlow w) := by
  simp only [rawCheckFinished_apply, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, I.rawCheckComplete_iff w hrl.rsf, I.rawCheckLassoed_iff w hrl,
    I.rawCheckOverflowing_iff w, I.rawCheckJustOverflowing_iff w hw hrl,
    RecArrivalGraph.isFinishedRSF_iff, or_assoc]

theorem rawCheckFinishedWitness_iff (w : List Bool) :
    rawCheckFinishedWitness I.raw.1 w = true ↔ SearchRecursiveArrival I w := by
  simp only [rawCheckFinishedWitness_apply, Bool.and_eq_true, I.rawCheckValidFlow_eq]
  constructor
  · rintro ⟨⟨hw, hrl_b⟩, hfin_b⟩
    have hrl := (I.rawCheckRunLike_iff w).mp hrl_b
    have hfin := (I.rawCheckFinished_iff w hw hrl).mp hfin_b
    exact ⟨I.unpackFlow w, hrl, hfin, (I.unpackFlow_isBoundedFlow_and_encode hw).2.symm⟩
  · rintro ⟨X, hrl, hfin, rfl⟩
    have hb := hrl.isBoundedFlow_of_isFinishedRSF hfin
    have hw := I.isValidFlowBits_encodeFlow hb
    have hup := I.unpackFlow_encodeFlow hb
    refine ⟨⟨hw, (I.rawCheckRunLike_iff _).mpr (hup.symm ▸ hrl)⟩,
      (I.rawCheckFinished_iff _ hw (hup.symm ▸ hrl)).mpr (hup.symm ▸ hfin)⟩

theorem rawCheckAcceptTarget_iff {w : List Bool} (hw : SearchRecursiveArrival I w) :
    rawCheckAcceptTarget I.raw w = true ↔ I ∈ RecursiveArrival := by
  obtain ⟨hdec, -⟩ := searchRecursiveArrival_decides hw
  rw [hdec]
  obtain ⟨X, hrl, hfin, rfl⟩ := hw
  have hup := I.unpackFlow_encodeFlow (hrl.isBoundedFlow_of_isFinishedRSF hfin)
  have hrsf : I.toGraph.IsRecSwitchingFlow (I.unpackFlow (I.encodeFlow X)) := hup.symm ▸ hrl.rsf
  have hcv0 : rawCurrVert I.raw.1 (I.encodeFlow X) 0 =
      I.vertToRaw (I.toGraph.currVertex 0 (I.unpackFlow (I.encodeFlow X) 0)) :=
    I.rawCurrVert_eq_of_isCompSF _ (0 : Fin I.numComps) (hrsf.comp 0)
  simp only [rawCheckAcceptTarget_apply, Bool.and_eq_true, I.rawCheckComplete_iff _ hrsf, hcv0,
    decide_eq_true_eq]
  apply and_congr_right fun _ => ?_
  rw [hup]
  have hte : (0, (I.raw.2, 0)) = I.vertToRaw (l := 0) (.node I.targetExit.1) := rfl
  rw [hte]
  exact ⟨fun h => I.vertToRaw_injective 0 h, congrArg I.vertToRaw⟩

theorem rawAdvFlow_eq_of_valid (w : List Bool) (hw : I.isValidFlowBits w = true) :
    rawAdvFlow I.raw.1 w = I.encodeFlow (I.toGraph.advFlow (I.unpackFlow w)) := by
  classical
  obtain ⟨hb, henc⟩ := I.unpackFlow_isBoundedFlow_and_encode hw
  set X := I.unpackFlow w
  simp only [rawAdvFlow_apply, RecArrivalGraph.advFlow_apply]
  rw [I.rawCheckValidFlow_eq, hw, Bool.true_and]
  by_cases hrl : I.toGraph.IsRunLikeRSF X
  · have hrl_b := (I.rawCheckRunLike_iff w).mpr hrl
    rw [hrl_b, Bool.true_and]
    by_cases hgo : ¬I.toGraph.IsCompleteRSF X ∧ ¬I.toGraph.IsLassoedRSF X ∧
        ¬I.toGraph.IsOverflowing X
    · obtain ⟨hnc, hnl, hno⟩ := hgo
      have hcb : rawCheckComplete I.raw.1 w = false :=
        Bool.eq_false_iff.mpr fun h => hnc ((I.rawCheckComplete_iff w hrl.rsf).mp h)
      have hlb : rawCheckLassoed I.raw.1 w = false :=
        Bool.eq_false_iff.mpr fun h => hnl ((I.rawCheckLassoed_iff w hrl).mp h)
      have hob : rawCheckOverflowing I.raw.1 w = false :=
        Bool.eq_false_iff.mpr fun h => hno ((I.rawCheckOverflowing_iff w).mp h)
      simp only [hcb, hlb, hob, Bool.not_false, Bool.and_self, ↓reduceIte,
        hrl, hnc, hnl, hno, not_false_eq_true, and_self]
      obtain ⟨p, hp, hpm, -, -⟩ := hrl.computeIncPair_spec.2 ⟨hnc, hnl⟩
      rw [hp, I.rawComputeIncEdge_eq w hrl hnc hnl hp]
      have hb' : I.toGraph.IsBoundedFlow I.toGraph.maxFlowBound
          (I.toGraph.addFlow X (I.toGraph.unitFlow p.1 p.2)) := by
        simpa only [RecArrivalGraph.advFlow_apply, hrl, hnc, hnl, hno, not_false_eq_true, and_self,
          ↓reduceIte, hp] using I.toGraph.advFlow_isBoundedFlow hb
      conv_lhs => rw [← henc]
      exact I.rawApplyDelta_add_eq hb p.1 hpm hb'
    · have hfb : ((!(rawCheckComplete I.raw.1 w) && !(rawCheckLassoed I.raw.1 w)) &&
          !(rawCheckOverflowing I.raw.1 w)) = false := by
        apply Bool.eq_false_iff.mpr; intro ht
        simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
          I.rawCheckComplete_iff w hrl.rsf, I.rawCheckLassoed_iff w hrl,
          I.rawCheckOverflowing_iff w] at ht
        exact hgo ⟨ht.1.1, ht.1.2, ht.2⟩
      have hnf : ¬(I.toGraph.IsRunLikeRSF X ∧ ¬I.toGraph.IsCompleteRSF X ∧
          ¬I.toGraph.IsLassoedRSF X ∧ ¬I.toGraph.IsOverflowing X) := fun h => hgo h.2
      rw [hfb, ite_eq_right Bool.false_ne_true, ite_eq_right hnf, henc]
  · have hrl_b : rawCheckRunLike I.raw.1 w = false :=
      Bool.eq_false_iff.mpr fun h => hrl ((I.rawCheckRunLike_iff w).mp h)
    simp only [hrl_b, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hrl, false_and, henc]

theorem rawAdvFlow_eq_self_of_invalid (w : List Bool) (hw : I.isValidFlowBits w = false) :
    rawAdvFlow I.raw.1 w = w := by
  simp only [rawAdvFlow_apply, I.rawCheckValidFlow_eq, hw, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]

theorem rawPrevFlow_eq_of_valid (w : List Bool) (hw : I.isValidFlowBits w = true) :
    rawPrevFlow I.raw.1 w = I.encodeFlow (I.toGraph.prevFlow (I.unpackFlow w)) := by
  classical
  obtain ⟨hb, henc⟩ := I.unpackFlow_isBoundedFlow_and_encode hw
  set X := I.unpackFlow w
  simp only [rawPrevFlow_apply, RecArrivalGraph.prevFlow_apply]
  rw [I.rawCheckValidFlow_eq, hw, Bool.true_and]
  by_cases hrl : I.toGraph.IsRunLikeRSF X
  · rw [(I.rawCheckRunLike_iff w).mpr hrl, Bool.true_and]
    by_cases hgo : ¬I.toGraph.IsPostOverflowing X ∧ X ≠ I.toGraph.zeroFlow
    · obtain ⟨hnpo, hnz⟩ := hgo
      have hpb : rawCheckPostOverflowing I.raw.1 w = false :=
        Bool.eq_false_iff.mpr fun h => hnpo ((I.rawCheckPostOverflowing_iff w hw hrl).mp h)
      have hzb : rawCheckAllZero I.raw.1 w = false :=
        Bool.eq_false_iff.mpr fun h => hnz ((I.rawCheckAllZero_iff w hw).mp h)
      simp only [hpb, hzb, Bool.not_false, Bool.and_self, ↓reduceIte, hrl, hnpo, hnz,
        not_false_eq_true, and_self, ne_eq]
      obtain ⟨p, hp, hpm, -, -⟩ := hrl.computeDecPair_spec.2 hnz
      rw [hp, I.rawComputeDecEdge_eq w hrl hnz hp]
      conv_lhs => rw [← henc]
      exact I.rawApplyDelta_sub_eq hb p.1 hpm
    · have hfb : (!(rawCheckPostOverflowing I.raw.1 w) && !(rawCheckAllZero I.raw.1 w)) =
      false := by
        apply Bool.eq_false_iff.mpr; intro ht
        simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
          I.rawCheckPostOverflowing_iff w hw hrl, I.rawCheckAllZero_iff w hw] at ht
        exact hgo ht
      have hnf : ¬(I.toGraph.IsRunLikeRSF X ∧ ¬I.toGraph.IsPostOverflowing X ∧
          X ≠ I.toGraph.zeroFlow) := fun h => hgo h.2
      rw [hfb, ite_eq_right Bool.false_ne_true, ite_eq_right hnf, henc]
  · have hrl_b : rawCheckRunLike I.raw.1 w = false :=
      Bool.eq_false_iff.mpr fun h => hrl ((I.rawCheckRunLike_iff w).mp h)
    simp only [hrl_b, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hrl, false_and, henc]

theorem rawPrevFlow_eq_self_of_invalid (w : List Bool) (hw : I.isValidFlowBits w = false) :
    rawPrevFlow I.raw.1 w = w := by
  simp only [rawPrevFlow_apply, I.rawCheckValidFlow_eq, hw, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]

end RecursiveArrivalInstance

end Papers.arxiv_2310_01004
