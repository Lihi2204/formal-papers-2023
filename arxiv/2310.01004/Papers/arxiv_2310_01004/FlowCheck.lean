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

public import Papers.arxiv_2310_01004.Encoding

import Mathlib.Data.Fintype.Card

/-!
# Section 4 (Part 3a): Executable Verification and `Adv`/`Prev`/`Val` on Packed Flow Bitstrings

This module defines total, purely executable algorithms operating directly on raw Recursive Arrival
component lists `comps : List RawComponent` and fixed-width packed flow bitstrings `w : List Bool`,
and proves their exact agreement with the semantic predicates and operators on `G.toGraph`:

* `rawCheckValidFlow`, `rawValFlow`, `rawCheckAllZero` — validation of `w ∈ ℱ^N`, total flow
  `Val(X)`, and zero-flow test `X = 0`.
* `rawCurrVert`, `rawCheckCompSF`, `rawCheckRecSF`, `rawCheckCompLueValid`, `rawCheckPendingChain`,
  `rawCheckCompStatus`, `rawCheckCompletedAcyclic`, `rawCheckCallDepReachable`, `rawCheckRunLike` —
  exact check for `X ∈ 𝒳` (`IsRunLikeRSF`, `local-rec-arrival.tex:263-286`).
* `rawCheckComplete`, `rawCheckLassoed`, `rawCheckOverflowing`, `rawComputeIncEdge`,
  `rawComputeDecEdge`, `rawApplyDelta`, `rawCheckJustOverflowing`, `rawCheckPostOverflowing`,
  `rawCheckFinished`, `rawCheckFinishedWitness`, `rawCheckAcceptTarget` — exact checks for finished
  run-like flows and target-exit acceptance (`local-rec-arrival.tex:336-359`).
* `rawAdvFlow` (`Adv`) and `rawPrevFlow` (`Prev`) — exact executable local-search successor and
  predecessor on `{0, 1}^{flowBitWidth G}` (`local-rec-arrival.tex:374-407`).
-/

public section

namespace Papers.arxiv_2310_01004

private theorem fc_indicator_eq {V : Type*} [DecidableEq V] (a b : V) :
    PaperLib.SwitchGraph.indicator a b = if a = b then 1 else 0 := rfl

/-! ### 1. Executable Flow Lookup, Component Switching Flow, and Graph Reachability Helpers -/

/-- Default fallback raw global edge used solely for total `List.getD` indexing. -/
def defaultRawGlobalEdge : RawGlobalEdge := (0, ((0, (0, 0)), (0, (0, 0))))

/-- Default fallback raw vertex used solely for total `List.getD` indexing. -/
@[expose] def defaultRawVert : RawVert := (0, (0, 0))

/-- Callee exit list `Ex_{Y_l(b)}` for box `b` of component `l`. -/
@[expose] def rawCalleeExits (comps : List RawComponent) (l b : ℕ) : List ℕ :=
  let c := comps.getD l defaultRawComp
  rawExits (comps.getD ((rawBoxLabels c).getD b 0) defaultRawComp)

/-- Potential summary edges `F_{b, l}` of box `b` in component `l`. -/
@[expose] def rawBoxEdgeList (comps : List RawComponent) (l b : ℕ) : List RawEdge :=
  (rawCalleeExits comps l b).map fun d => ((1, (b, 0)), (2, (b, d)))

/-- Per-component overflow bound `2 ^ (2 * |V_l|)`. -/
@[expose] def rawCompOverflowBound (comps : List RawComponent) (l : ℕ) : ℕ :=
  2 ^ (2 * (rawVertList comps l).length)

theorem rawCompOverflowBound_apply (comps : List RawComponent) (l : ℕ) :
    rawCompOverflowBound comps l =
    2 ^ (2 * (rawVertList comps l).length) := rfl

/-- Global flow cap `N = 2 ^ (2 * max_l |V_l|) + 1`. -/
@[expose] def rawMaxFlowBound (comps : List RawComponent) : ℕ :=
  2 ^ (2 * rawMaxVerts comps) + 1

/-- Lookup edge flow via `zipIdx` (yielding a unary slice index). -/
@[expose] def rawEdgeFlow (comps : List RawComponent) (w : List Bool) (l : ℕ) (e : RawEdge) : ℕ :=
  match (rawAllEdges comps).zipIdx.find? (fun p => decide (p.1 = (l, e))) with
  | some p => readFlowSlice (rawCoordBits comps) w p.2
  | none => 0

theorem rawEdgeFlow_apply (comps : List RawComponent) (w : List Bool) (l : ℕ) (e : RawEdge) :
    rawEdgeFlow comps w l e =
    match (rawAllEdges comps).zipIdx.find? (fun p => decide (p.1 = (l, e))) with
    | some p => readFlowSlice (rawCoordBits comps) w p.2
    | none => 0 := rfl

/-- Validate that `w` encodes a bounded flow tuple in `ℱ^N`. -/
@[expose] def rawCheckValidFlow (comps : List RawComponent) (w : List Bool) : Bool :=
  decide (w.length = rawFlowBitWidth comps) &&
  (List.range (rawAllEdges comps).length).all fun idx =>
    decide (readFlowSlice (rawCoordBits comps) w idx ≤ rawMaxFlowBound comps)

/-- Check whether component `l`'s flow vector is identically zero. -/
@[expose] def rawCheckCompZero (comps : List RawComponent) (w : List Bool) (l : ℕ) : Bool :=
  (rawCompEdges comps l).all fun e => decide (rawEdgeFlow comps w l e = 0)

/-- Check whether the entire flow tuple `X` is identically zero. -/
@[expose] def rawCheckAllZero (comps : List RawComponent) (w : List Bool) : Bool :=
  (List.range (rawAllEdges comps).length).all fun idx =>
    decide (readFlowSlice (rawCoordBits comps) w idx = 0)

/-- Total flow `Val(X) = ∑_{l, e} x^l_e` (returning `0` on invalid bitstrings). -/
@[expose] def rawValFlow (comps : List RawComponent) (w : List Bool) : ℕ :=
  if rawCheckValidFlow comps w then
    ((List.range (rawAllEdges comps).length).map (readFlowSlice (rawCoordBits comps) w)).sum
  else 0

/-- Incoming flow into raw vertex `v` in component `l`. -/
@[expose] def rawInFlow (comps : List RawComponent) (w : List Bool) (l : ℕ) (v : RawVert) : ℕ :=
  (((rawCompEdges comps l).filter fun e => decide (e.2 = v)).map (rawEdgeFlow comps w l)).sum

/-- Outgoing flow out of raw vertex `v` in component `l`. -/
@[expose] def rawOutFlow (comps : List RawComponent) (w : List Bool) (l : ℕ) (v : RawVert) : ℕ :=
  (((rawCompEdges comps l).filter fun e => decide (e.1 = v)).map (rawEdgeFlow comps w l)).sum

/-- Entry vertex `(0, (o_l, 0))` of raw component `l`. -/
@[expose] def rawEntryVert (comps : List RawComponent) (l : ℕ) : RawVert :=
  (0, (rawEntry (comps.getD l defaultRawComp), 0))

/-- Current vertex `d^l_x` of component `l`, determined purely by `ℕ` flow balance. -/
@[expose] def rawCurrVert (comps : List RawComponent) (w : List Bool) (l : ℕ) : RawVert :=
  let o := rawEntryVert comps l
  if decide (rawInFlow comps w l o = rawOutFlow comps w l o) then o
  else
    ((rawVertList comps l).find? fun v =>
      decide (rawInFlow comps w l v = rawOutFlow comps w l v + 1)).getD o

/-- Check `IsCompSwitchingFlow l (X l)` (flow conservation, switching parity, Box Condition). -/
@[expose] def rawCheckCompSF (comps : List RawComponent) (w : List Bool) (l : ℕ) : Bool :=
  let c := comps.getD l defaultRawComp
  let o := rawEntryVert comps l
  let d := rawCurrVert comps w l
  let consOk := (rawVertList comps l).all fun v =>
    decide (rawInFlow comps w l v + (if v = o then 1 else 0) =
      rawOutFlow comps w l v + (if v = d then 1 else 0))
  let nodeParOk := ((List.range (rawNumNodes c)).filter fun n => decide (n ∉ rawExits c)).all
    fun n =>
      let p := lookupNodeRule c n
      let v0 := rawDestToVert p.1
      let v1 := rawDestToVert p.2
      let x0 := rawEdgeFlow comps w l ((0, (n, 0)), v0)
      let x1 := rawEdgeFlow comps w l ((0, (n, 0)), v1)
      decide (v0 = v1) || decide (x1 = x0) || decide (x0 = x1 + 1)
  let retParOk := (List.range (rawBoxLabels c).length).all fun b =>
    (rawCalleeExits comps l b).all fun dx =>
      let p := lookupRetRule c b dx
      let v0 := rawDestToVert p.1
      let v1 := rawDestToVert p.2
      let x0 := rawEdgeFlow comps w l ((2, (b, dx)), v0)
      let x1 := rawEdgeFlow comps w l ((2, (b, dx)), v1)
      decide (v0 = v1) || decide (x1 = x0) || decide (x0 = x1 + 1)
  let boxOk := (List.range (rawBoxLabels c).length).all fun b =>
    decide (((rawBoxEdgeList comps l b).filter fun e =>
      decide (0 < rawEdgeFlow comps w l e)).length ≤ 1)
  let entryOk := !(decide (d = o)) || rawCheckCompZero comps w l
  consOk && nodeParOk && retParOk && boxOk && entryOk

theorem rawCheckCompSF_apply (comps : List RawComponent) (w : List Bool) (l : ℕ) :
    rawCheckCompSF comps w l = (
    let c := comps.getD l defaultRawComp
    let o := rawEntryVert comps l
    let d := rawCurrVert comps w l
    let consOk := (rawVertList comps l).all fun v =>
      decide (rawInFlow comps w l v + (if v = o then 1 else 0) =
        rawOutFlow comps w l v + (if v = d then 1 else 0))
    let nodeParOk := ((List.range (rawNumNodes c)).filter fun n => decide (n ∉ rawExits c)).all
      fun n =>
        let p := lookupNodeRule c n
        let v0 := rawDestToVert p.1
        let v1 := rawDestToVert p.2
        let x0 := rawEdgeFlow comps w l ((0, (n, 0)), v0)
        let x1 := rawEdgeFlow comps w l ((0, (n, 0)), v1)
        decide (v0 = v1) || decide (x1 = x0) || decide (x0 = x1 + 1)
    let retParOk := (List.range (rawBoxLabels c).length).all fun b =>
      (rawCalleeExits comps l b).all fun dx =>
        let p := lookupRetRule c b dx
        let v0 := rawDestToVert p.1
        let v1 := rawDestToVert p.2
        let x0 := rawEdgeFlow comps w l ((2, (b, dx)), v0)
        let x1 := rawEdgeFlow comps w l ((2, (b, dx)), v1)
        decide (v0 = v1) || decide (x1 = x0) || decide (x0 = x1 + 1)
    let boxOk := (List.range (rawBoxLabels c).length).all fun b =>
      decide (((rawBoxEdgeList comps l b).filter fun e =>
        decide (0 < rawEdgeFlow comps w l e)).length ≤ 1)
    let entryOk := !(decide (d = o)) || rawCheckCompZero comps w l
    consOk && nodeParOk && retParOk && boxOk && entryOk) := rfl

/-- Check `IsRecSwitchingFlow X` (`X ∈ ℛ`). -/
@[expose] def rawCheckRecSF (comps : List RawComponent) (w : List Bool) : Bool :=
  (List.range comps.length).all (rawCheckCompSF comps w) &&
  (List.range comps.length).all fun l =>
    let c := comps.getD l defaultRawComp
    (List.range (rawBoxLabels c).length).all fun b =>
      let cal := (rawBoxLabels c).getD b 0
      (rawCalleeExits comps l b).all fun d =>
        decide (rawEdgeFlow comps w l ((1, (b, 0)), (2, (b, d))) = 0) ||
        decide (rawCurrVert comps w cal = (0, (d, 0)))

/-- Outgoing transition pair `(s⁰(u), s¹(u))` of a raw source vertex `u` in component `l`. -/
@[expose] def rawSourceSuccs (comps : List RawComponent) (l : ℕ) (u : RawVert)
  : Option (RawVert × RawVert) :=
  let c := comps.getD l defaultRawComp
  if u.1 = 0 then
    if decide (u.2.1 < rawNumNodes c ∧ u.2.1 ∉ rawExits c) then
      let p := lookupNodeRule c u.2.1
      some (rawDestToVert p.1, rawDestToVert p.2)
    else none
  else if u.1 = 2 then
    if decide (u.2.1 < (rawBoxLabels c).length ∧ u.2.2 ∈ rawCalleeExits comps l u.2.1) then
      let p := lookupRetRule c u.2.1 u.2.2
      some (rawDestToVert p.1, rawDestToVert p.2)
    else none
  else none

theorem rawSourceSuccs_apply (comps : List RawComponent) (l : ℕ) (u : RawVert) :
    rawSourceSuccs comps l u =
    let c := comps.getD l defaultRawComp
    if u.1 = 0 then
      if decide (u.2.1 < rawNumNodes c ∧ u.2.1 ∉ rawExits c) then
        let p := lookupNodeRule c u.2.1
        some (rawDestToVert p.1, rawDestToVert p.2)
      else none
    else if u.1 = 2 then
      if decide (u.2.1 < (rawBoxLabels c).length ∧ u.2.2 ∈ rawCalleeExits comps l u.2.1) then
        let p := lookupRetRule c u.2.1 u.2.2
        some (rawDestToVert p.1, rawDestToVert p.2)
      else none
    else none := rfl

/-- Functional successor `compLueNext l (X l)` on raw vertices of component `l`. -/
@[expose] def rawCompLueNext (comps : List RawComponent) (w : List Bool) (l : ℕ) (v : RawVert) :
    Option RawVert :=
  match rawSourceSuccs comps l v with
  | some pr =>
    let x0 := rawEdgeFlow comps w l (v, pr.1)
    let x1 := rawEdgeFlow comps w l (v, pr.2)
    if decide (x0 ≠ x1) then some pr.1
    else if decide (0 < x0) then some pr.2
    else none
  | none =>
    let c := comps.getD l defaultRawComp
    if decide (v.1 = 1 ∧ v.2.1 < (rawBoxLabels c).length ∧ v.2.2 = 0) then
      (((rawBoxEdgeList comps l v.2.1).find? fun e =>
        decide (0 < rawEdgeFlow comps w l e)).map Prod.snd)
    else none

theorem rawCompLueNext_apply (comps : List RawComponent) (w : List Bool) (l : ℕ) (v : RawVert) :
    rawCompLueNext comps w l v =
    match rawSourceSuccs comps l v with
    | some pr =>
      let x0 := rawEdgeFlow comps w l (v, pr.1)
      let x1 := rawEdgeFlow comps w l (v, pr.2)
      if decide (x0 ≠ x1) then some pr.1
      else if decide (0 < x0) then some pr.2
      else none
    | none =>
      let c := comps.getD l defaultRawComp
      if decide (v.1 = 1 ∧ v.2.1 < (rawBoxLabels c).length ∧ v.2.2 = 0) then
        (((rawBoxEdgeList comps l v.2.1).find? fun e =>
          decide (0 < rawEdgeFlow comps w l e)).map Prod.snd)
      else none := rfl

/-- Index of raw vertex `v` in `rawVertList comps l` (or `|V_l|` for `none`). -/
@[expose] def rawVertIdx (comps : List RawComponent) (l : ℕ) (ov : Option RawVert) : ℕ :=
  let vs := rawVertList comps l
  match ov with
  | none => vs.length
  | some v =>
    match vs.zipIdx.find? (fun p => decide (p.1 = v)) with
    | some p => p.2
    | none => vs.length

theorem rawVertIdx_apply (comps : List RawComponent) (l : ℕ) (ov : Option RawVert) :
    rawVertIdx comps l ov =
    let vs := rawVertList comps l
    match ov with
    | none => vs.length
    | some v =>
      match vs.zipIdx.find? (fun p => decide (p.1 = v)) with
      | some p => p.2
      | none => vs.length := rfl

/-- Unary-index transition `0..|V_l| → 0..|V_l|` for `rawCompLueNext comps w l`. -/
@[expose] def rawCompLueStepIdx (comps : List RawComponent) (w : List Bool) (l vi : ℕ) : ℕ :=
  let vs := rawVertList comps l
  if decide (vi < vs.length) then
    rawVertIdx comps l (rawCompLueNext comps w l (vs.getD vi defaultRawVert))
  else vs.length

theorem rawCompLueStepIdx_apply (comps : List RawComponent) (w : List Bool) (l vi : ℕ) :
    rawCompLueStepIdx comps w l vi =
    let vs := rawVertList comps l
    if decide (vi < vs.length) then
      rawVertIdx comps l (rawCompLueNext comps w l (vs.getD vi defaultRawVert))
    else vs.length := rfl

/-- Check whether vertex index `vi < |V_l|` lies on a directed cycle of `G*_{l, x^l}`. -/
@[expose] def rawLueOnCycleIdx (comps : List RawComponent) (w : List Bool) (l vi : ℕ) : Bool :=
  let V := (rawVertList comps l).length
  decide (vi < V) &&
  (List.range V).any fun s =>
    decide ((rawCompLueStepIdx comps w l)^[s + 1] vi = vi)

theorem rawLueOnCycleIdx_apply (comps : List RawComponent) (w : List Bool) (l vi : ℕ) :
    rawLueOnCycleIdx comps w l vi = (
    let V := (rawVertList comps l).length
    decide (vi < V) &&
    (List.range V).any fun s =>
      decide ((rawCompLueStepIdx comps w l)^[s + 1] vi = vi)) := rfl

/-- Check `FuncDigraph.IsLueValid (compLueNext l (X l)) (currVertex l (X l))`. -/
@[expose] def rawCheckCompLueValid (comps : List RawComponent) (w : List Bool) (l : ℕ) : Bool :=
  let V := (rawVertList comps l).length
  let dIdx := rawVertIdx comps l (some (rawCurrVert comps w l))
  let isAcyclic := (List.range V).all fun vi => !(rawLueOnCycleIdx comps w l vi)
  let uniqCyc := rawLueOnCycleIdx comps w l dIdx &&
    (List.range V).all fun vi =>
      !(rawLueOnCycleIdx comps w l vi) ||
      (List.range (V + 1)).any fun s =>
        decide ((rawCompLueStepIdx comps w l)^[s] dIdx = vi)
  isAcyclic || uniqCyc

theorem rawCheckCompLueValid_apply (comps : List RawComponent) (w : List Bool) (l : ℕ) :
    rawCheckCompLueValid comps w l = (
    let V := (rawVertList comps l).length
    let dIdx := rawVertIdx comps l (some (rawCurrVert comps w l))
    let isAcyclic := (List.range V).all fun vi => !(rawLueOnCycleIdx comps w l vi)
    let uniqCyc := rawLueOnCycleIdx comps w l dIdx &&
      (List.range V).all fun vi =>
        !(rawLueOnCycleIdx comps w l vi) ||
        (List.range (V + 1)).any fun s =>
          decide ((rawCompLueStepIdx comps w l)^[s] dIdx = vi)
    isAcyclic || uniqCyc) := rfl

/-- Check whether component `l` is complete (`d^l_X ∈ Ex_l`). -/
@[expose] def rawIsCompComplete (comps : List RawComponent) (w : List Bool) (l : ℕ) : Bool :=
  let d := rawCurrVert comps w l
  decide (d.1 = 0 ∧ d.2.2 = 0 ∧ d.2.1 ∈ rawExits (comps.getD l defaultRawComp))

theorem rawIsCompComplete_apply (comps : List RawComponent) (w : List Bool) (l : ℕ) :
    rawIsCompComplete comps w l =
    let d := rawCurrVert comps w l
    decide (d.1 = 0 ∧ d.2.2 = 0 ∧ d.2.1 ∈ rawExits (comps.getD l defaultRawComp)) := rfl

/-- Check whether component `l` is call-pending (`d^l_X ∈ Call_l`). -/
@[expose] def rawIsCompPending (comps : List RawComponent) (w : List Bool) (l : ℕ) : Bool :=
  let d := rawCurrVert comps w l
  decide (d.1 = 1 ∧ d.2.2 = 0 ∧ d.2.1 < (rawBoxLabels (comps.getD l defaultRawComp)).length)

theorem rawIsCompPending_apply (comps : List RawComponent) (w : List Bool) (l : ℕ) :
    rawIsCompPending comps w l =
    let d := rawCurrVert comps w l
    decide (d.1 = 1 ∧ d.2.2 = 0 ∧ d.2.1 < (rawBoxLabels (comps.getD l defaultRawComp)).length) :=
      rfl

/-- Pending-call transition on `0..k` (with `k` representing `none`, clamped to `≤ k`). -/
@[expose] def rawPendingStepIdx (comps : List RawComponent) (w : List Bool) (l : ℕ) : ℕ :=
  let k := comps.length
  if decide (l < k) && rawIsCompPending comps w l then
    let b := (rawCurrVert comps w l).2.1
    min k ((rawBoxLabels (comps.getD l defaultRawComp)).getD b k)
  else k

theorem rawPendingStepIdx_apply (comps : List RawComponent) (w : List Bool) (l : ℕ) :
    rawPendingStepIdx comps w l = (
    let k := comps.length
    if decide (l < k) && rawIsCompPending comps w l then
      let b := (rawCurrVert comps w l).2.1
      min k ((rawBoxLabels (comps.getD l defaultRawComp)).getD b k)
    else k) := rfl

/-- Pending-component list `J_X`. -/
@[expose] def rawPendingList (comps : List RawComponent) (w : List Bool) : List ℕ :=
  (List.range comps.length).filter (rawIsCompPending comps w)

theorem rawPendingList_apply (comps : List RawComponent) (w : List Bool) :
    rawPendingList comps w =
    (List.range comps.length).filter (rawIsCompPending comps w) := rfl

/-- Active component index `j_{r_X + 1}`. -/
@[expose] def rawActiveComp (comps : List RawComponent) (w : List Bool) : ℕ :=
  (rawPendingStepIdx comps w)^[(rawPendingList comps w).length] 0

theorem rawActiveComp_apply (comps : List RawComponent) (w : List Bool) :
    rawActiveComp comps w =
    (rawPendingStepIdx comps w)^[(rawPendingList comps w).length] 0 := rfl

/-- Predecessor pending component index `j_{r_X}` (when `r_X ≥ 1`). -/
@[expose] def rawPrevPendingComp (comps : List RawComponent) (w : List Bool) : ℕ :=
  (rawPendingStepIdx comps w)^[(rawPendingList comps w).length - 1] 0

theorem rawPrevPendingComp_apply (comps : List RawComponent) (w : List Bool) :
    rawPrevPendingComp comps w =
    (rawPendingStepIdx comps w)^[(rawPendingList comps w).length - 1] 0 := rfl

/-- Check bullet 2 of `IsRunLikeRSF`: `J_X` forms a single pending-call chain from `0` to
`j_{r_X + 1}`. -/
@[expose] def rawCheckPendingChain (comps : List RawComponent) (w : List Bool) : Bool :=
  let k := comps.length
  let J := rawPendingList comps w
  let r := J.length
  let step := rawPendingStepIdx comps w
  ((List.range r).all fun m =>
    let jm := step^[m] 0
    decide (jm < k) && rawIsCompPending comps w jm) &&
  decide (step^[r] 0 < k) &&
  (J.all fun l => (List.range r).any fun m => decide (step^[m] 0 = l))

theorem rawCheckPendingChain_apply (comps : List RawComponent) (w : List Bool) :
    rawCheckPendingChain comps w = (
    let k := comps.length
    let J := rawPendingList comps w
    let r := J.length
    let step := rawPendingStepIdx comps w
    ((List.range r).all fun m =>
      let jm := step^[m] 0
      decide (jm < k) && rawIsCompPending comps w jm) &&
    decide (step^[r] 0 < k) &&
    (J.all fun l => (List.range r).any fun m => decide (step^[m] 0 = l))) := rfl

/-- Check bullet 3 of `IsRunLikeRSF`: every component is in `J_X`, in `K_X`, zero, or active. -/
@[expose] def rawCheckCompStatus (comps : List RawComponent) (w : List Bool) : Bool :=
  let act := rawActiveComp comps w
  (List.range comps.length).all fun l =>
    rawIsCompPending comps w l || rawIsCompComplete comps w l ||
    rawCheckCompZero comps w l || decide (l = act)

theorem rawCheckCompStatus_apply (comps : List RawComponent) (w : List Bool) :
    rawCheckCompStatus comps w = (
    let act := rawActiveComp comps w
    (List.range comps.length).all fun l =>
      rawIsCompPending comps w l || rawIsCompComplete comps w l ||
      rawCheckCompZero comps w l || decide (l = act)) := rfl

/-- Completed-call edge test `(i, j) ∈ E^Com_X`. -/
@[expose] def rawCompletedAdj (comps : List RawComponent) (w : List Bool) (i j : ℕ) : Bool :=
  let c := comps.getD i defaultRawComp
  (List.range (rawBoxLabels c).length).any fun b =>
    decide ((rawBoxLabels c).getD b comps.length = j) &&
    (rawBoxEdgeList comps i b).any fun e => decide (0 < rawEdgeFlow comps w i e)

theorem rawCompletedAdj_apply (comps : List RawComponent) (w : List Bool) (i j : ℕ) :
    rawCompletedAdj comps w i j = (
    let c := comps.getD i defaultRawComp
    (List.range (rawBoxLabels c).length).any fun b =>
      decide ((rawBoxLabels c).getD b comps.length = j) &&
      (rawBoxEdgeList comps i b).any fun e => decide (0 < rawEdgeFlow comps w i e)) := rfl

/-- Combined call-dependency edge test `(i, j) ∈ E^Pen_X ∪ E^Com_X`. -/
@[expose] def rawCallDepAdj (comps : List RawComponent) (w : List Bool) (i j : ℕ) : Bool :=
  (rawIsCompPending comps w i && decide (rawPendingStepIdx comps w i = j)) ||
  rawCompletedAdj comps w i j

theorem rawCallDepAdj_apply (comps : List RawComponent) (w : List Bool) (i j : ℕ) :
    rawCallDepAdj comps w i j = (
    (rawIsCompPending comps w i && decide (rawPendingStepIdx comps w i = j)) ||
    rawCompletedAdj comps w i j) := rfl

/-- One-step Boolean reachability relaxation on `{0, …, k - 1}` (fixed mask length `k`). -/
@[expose] def rawReachStep (k : ℕ) (adj : ℕ → ℕ → Bool) (mask : List Bool) : List Bool :=
  (List.range k).map fun v =>
    mask.getD v false || (List.range k).any fun u => mask.getD u false && adj u v

/-- Check bullet 4 of `IsRunLikeRSF`: `C^Com_X = ([k], E^Com_X)` is acyclic. -/
@[expose] def rawCheckCompletedAcyclic (comps : List RawComponent) (w : List Bool) : Bool :=
  let k := comps.length
  let adj := rawCompletedAdj comps w
  (List.range k).all fun s =>
    let init := (List.range k).map fun v => adj s v
    let fin := (rawReachStep k adj)^[k] init
    !(fin.getD s false)

theorem rawCheckCompletedAcyclic_apply (comps : List RawComponent) (w : List Bool) :
    rawCheckCompletedAcyclic comps w =
    let k := comps.length
    let adj := rawCompletedAdj comps w
    (List.range k).all fun s =>
      let init := (List.range k).map fun v => adj s v
      let fin := (rawReachStep k adj)^[k] init
      !(fin.getD s false) := rfl

/-- Check bullet 5 of `IsRunLikeRSF`: every non-zero component is reachable from `0` in
`E^Pen_X ∪ E^Com_X`. -/
@[expose] def rawCheckCallDepReachable (comps : List RawComponent) (w : List Bool) : Bool :=
  let k := comps.length
  let adj := rawCallDepAdj comps w
  let init := (List.range k).map fun v => decide (v = 0)
  let fin := (rawReachStep k adj)^[k] init
  (List.range k).all fun l => rawCheckCompZero comps w l || fin.getD l false

theorem rawCheckCallDepReachable_apply (comps : List RawComponent) (w : List Bool) :
    rawCheckCallDepReachable comps w = (
    let k := comps.length
    let adj := rawCallDepAdj comps w
    let init := (List.range k).map fun v => decide (v = 0)
    let fin := (rawReachStep k adj)^[k] init
    (List.range k).all fun l => rawCheckCompZero comps w l || fin.getD l false) := rfl

/-- Exact executable test for `X ∈ 𝒳` (`IsRunLikeRSF X`). -/
@[expose] def rawCheckRunLike (comps : List RawComponent) (w : List Bool) : Bool :=
  rawCheckRecSF comps w &&
  (List.range comps.length).all (rawCheckCompLueValid comps w) &&
  rawCheckPendingChain comps w &&
  rawCheckCompStatus comps w &&
  rawCheckCompletedAcyclic comps w &&
  rawCheckCallDepReachable comps w

theorem rawCheckRunLike_apply (comps : List RawComponent) (w : List Bool) :
    rawCheckRunLike comps w = (
    rawCheckRecSF comps w &&
    (List.range comps.length).all (rawCheckCompLueValid comps w) &&
    rawCheckPendingChain comps w &&
    rawCheckCompStatus comps w &&
    rawCheckCompletedAcyclic comps w &&
    rawCheckCallDepReachable comps w) := rfl

/-- Check `IsCompleteRSF X` (`0 ∈ K_X`). -/
@[expose] def rawCheckComplete (comps : List RawComponent) (w : List Bool) : Bool :=
  rawIsCompComplete comps w 0

/-- Check `IsLassoedRSF X` (`j_{r_X + 1} ∈ J_X`). -/
@[expose] def rawCheckLassoed (comps : List RawComponent) (w : List Bool) : Bool :=
  rawIsCompPending comps w (rawActiveComp comps w)

theorem rawCheckLassoed_apply (comps : List RawComponent) (w : List Bool) :
    rawCheckLassoed comps w =
    rawIsCompPending comps w (rawActiveComp comps w) := rfl

/-- Check `IsOverflowing X` (`∃ l, ∃ e ∈ E_l ∪ F_l, x^l_e ≥ 2^{2|V_l|} + 1`). -/
@[expose] def rawCheckOverflowing (comps : List RawComponent) (w : List Bool) : Bool :=
  (List.range comps.length).any fun l =>
    let B := rawCompOverflowBound comps l
    (rawCompEdges comps l).any fun e => decide (B + 1 ≤ rawEdgeFlow comps w l e)

theorem rawCheckOverflowing_apply (comps : List RawComponent) (w : List Bool) :
    rawCheckOverflowing comps w =
    (List.range comps.length).any fun l =>
      let B := rawCompOverflowBound comps l
      (rawCompEdges comps l).any fun e => decide (B + 1 ≤ rawEdgeFlow comps w l e) := rfl

/-- Check whether `completedCallCount X l = 0`. -/
@[expose] def rawCheckCCZero (comps : List RawComponent) (w : List Bool) (l : ℕ) : Bool :=
  (List.range comps.length).all fun i => !(rawCompletedAdj comps w i l)

theorem rawCheckCCZero_apply (comps : List RawComponent) (w : List Bool) (l : ℕ) :
    rawCheckCCZero comps w l =
    (List.range comps.length).all fun i => !(rawCompletedAdj comps w i l) := rfl

/-- Compute the unique increment global edge `(i, e)` of Lemma 4.1. -/
@[expose] def rawComputeIncEdge (comps : List RawComponent) (w : List Bool) : RawGlobalEdge :=
  let c := rawActiveComp comps w
  let vc := rawCurrVert comps w c
  match rawSourceSuccs comps c vc with
  | some pr =>
    let x0 := rawEdgeFlow comps w c (vc, pr.1)
    let x1 := rawEdgeFlow comps w c (vc, pr.2)
    let dst := if decide (x0 = x1) then pr.1 else pr.2
    (c, (vc, dst))
  | none =>
    let i := rawPrevPendingComp comps w
    let b := (rawCurrVert comps w i).2.1
    let d := vc.2.1
    (i, ((1, (b, 0)), (2, (b, d))))

theorem rawComputeIncEdge_apply (comps : List RawComponent) (w : List Bool) :
    rawComputeIncEdge comps w =
    let c := rawActiveComp comps w
    let vc := rawCurrVert comps w c
    match rawSourceSuccs comps c vc with
    | some pr =>
      let x0 := rawEdgeFlow comps w c (vc, pr.1)
      let x1 := rawEdgeFlow comps w c (vc, pr.2)
      let dst := if decide (x0 = x1) then pr.1 else pr.2
      (c, (vc, dst))
    | none =>
      let i := rawPrevPendingComp comps w
      let b := (rawCurrVert comps w i).2.1
      let d := vc.2.1
      (i, ((1, (b, 0)), (2, (b, d)))) := rfl

/-- Compute the unique decrement global edge `(i, e)` of Lemma 4.2. -/
@[expose] def rawComputeDecEdge (comps : List RawComponent) (w : List Bool) : RawGlobalEdge :=
  let c := rawActiveComp comps w
  let i :=
    if !(rawIsCompPending comps w c) && !(rawCheckCompZero comps w c) &&
        rawCheckCCZero comps w c then
      c
    else
      rawPrevPendingComp comps w
  let vs := rawVertList comps i
  let wt := rawCurrVert comps w i
  let wIdx := rawVertIdx comps i (some wt)
  let wCyc := rawLueOnCycleIdx comps w i wIdx
  let uIdx := ((List.range vs.length).find? fun ui =>
    decide (rawCompLueStepIdx comps w i ui = wIdx) &&
    (!wCyc || rawLueOnCycleIdx comps w i ui)).getD 0
  (i, (vs.getD uIdx defaultRawVert, wt))

theorem rawComputeDecEdge_apply (comps : List RawComponent) (w : List Bool) :
    rawComputeDecEdge comps w = (
    let c := rawActiveComp comps w
    let i :=
      if !(rawIsCompPending comps w c) && !(rawCheckCompZero comps w c) &&
          rawCheckCCZero comps w c then
        c
      else
        rawPrevPendingComp comps w
    let vs := rawVertList comps i
    let wt := rawCurrVert comps w i
    let wIdx := rawVertIdx comps i (some wt)
    let wCyc := rawLueOnCycleIdx comps w i wIdx
    let uIdx := ((List.range vs.length).find? fun ui =>
      decide (rawCompLueStepIdx comps w i ui = wIdx) &&
      (!wCyc || rawLueOnCycleIdx comps w i ui)).getD 0
    (i, (vs.getD uIdx defaultRawVert, wt))) := rfl

/-- Add (`isAdd = true`) or subtract (`isAdd = false`) `1` at global edge `target` in packed flow
bitstring `w`, preserving total bit-length `rawFlowBitWidth comps`. -/
@[expose] def rawApplyDelta (comps : List RawComponent) (w : List Bool) (target : RawGlobalEdge)
    (isAdd : Bool) : List Bool :=
  let W := rawCoordBits comps
  let es := rawAllEdges comps
  (List.range es.length).flatMap fun idx =>
    let v := readFlowSlice W w idx
    let v' :=
      if decide (es.getD idx defaultRawGlobalEdge = target) then
        if isAdd then v + 1 else v - 1
      else v
    natToFixedBits W v'

theorem rawApplyDelta_apply (comps : List RawComponent) (w : List Bool) (target : RawGlobalEdge)
    (isAdd : Bool) :
    rawApplyDelta comps w target isAdd =
    let W := rawCoordBits comps
    let es := rawAllEdges comps
    (List.range es.length).flatMap fun idx =>
      let v := readFlowSlice W w idx
      let v' :=
        if decide (es.getD idx defaultRawGlobalEdge = target) then
          if isAdd then v + 1 else v - 1
        else v
      natToFixedBits W v' := rfl

/-- Check `IsJustOverflowing X` on a non-zero `X ∈ 𝒳`. -/
@[expose] def rawCheckJustOverflowing (comps : List RawComponent) (w : List Bool) : Bool :=
  !(rawCheckComplete comps w) &&
  rawCheckOverflowing comps w &&
  !(rawCheckAllZero comps w) &&
  !(rawCheckOverflowing comps (rawApplyDelta comps w (rawComputeDecEdge comps w) false))

theorem rawCheckJustOverflowing_apply (comps : List RawComponent) (w : List Bool) :
    rawCheckJustOverflowing comps w = (
    !(rawCheckComplete comps w) &&
    rawCheckOverflowing comps w &&
    !(rawCheckAllZero comps w) &&
    !(rawCheckOverflowing comps (rawApplyDelta comps w (rawComputeDecEdge comps w) false))) := rfl

/-- Check `IsPostOverflowing X` on `X ∈ 𝒳`. -/
@[expose] def rawCheckPostOverflowing (comps : List RawComponent) (w : List Bool) : Bool :=
  !(rawCheckComplete comps w) &&
  rawCheckOverflowing comps w &&
  !(rawCheckJustOverflowing comps w)

theorem rawCheckPostOverflowing_apply (comps : List RawComponent) (w : List Bool) :
    rawCheckPostOverflowing comps w = (
    !(rawCheckComplete comps w) &&
    rawCheckOverflowing comps w &&
    !(rawCheckJustOverflowing comps w)) := rfl

/-- Check `IsFinishedRSF X` on `X ∈ 𝒳`. -/
@[expose] def rawCheckFinished (comps : List RawComponent) (w : List Bool) : Bool :=
  rawCheckComplete comps w ||
  rawCheckLassoed comps w ||
  rawCheckJustOverflowing comps w

theorem rawCheckFinished_apply (comps : List RawComponent) (w : List Bool) :
    rawCheckFinished comps w = (
    rawCheckComplete comps w ||
    rawCheckLassoed comps w ||
    rawCheckJustOverflowing comps w) := rfl

/-- Full polynomial-time witness verifier for `SearchRecursiveArrival`: checks `w ∈ ℱ^N`,
`X ∈ 𝒳`, and `IsFinishedRSF X`. -/
@[expose] def rawCheckFinishedWitness (comps : List RawComponent) (w : List Bool) : Bool :=
  rawCheckValidFlow comps w && rawCheckRunLike comps w && rawCheckFinished comps w

theorem rawCheckFinishedWitness_apply (comps : List RawComponent) (w : List Bool) :
    rawCheckFinishedWitness comps w = (
    rawCheckValidFlow comps w && rawCheckRunLike comps w && rawCheckFinished comps w) := rfl

/-- Check whether packed flow `w` is complete and terminates at target exit `targetExit ∈ Ex_1`. -/
@[expose] def rawCheckAcceptTarget (raw : RawRecInstance) (w : List Bool) : Bool :=
  rawCheckComplete raw.1 w && decide (rawCurrVert raw.1 w 0 = (0, (raw.2, 0)))

theorem rawCheckAcceptTarget_apply (raw : RawRecInstance) (w : List Bool) :
    rawCheckAcceptTarget raw w = (
    rawCheckComplete raw.1 w && decide (rawCurrVert raw.1 w 0 = (0, (raw.2, 0)))) := rfl

/-- Executable local-search successor **`Adv`** on packed flow bitstrings
(`local-rec-arrival.tex:377-386`). -/
@[expose] def rawAdvFlow (comps : List RawComponent) (w : List Bool) : List Bool :=
  if rawCheckValidFlow comps w && rawCheckRunLike comps w &&
      !(rawCheckComplete comps w) && !(rawCheckLassoed comps w) &&
      !(rawCheckOverflowing comps w) then
    rawApplyDelta comps w (rawComputeIncEdge comps w) true
  else w

theorem rawAdvFlow_apply (comps : List RawComponent) (w : List Bool) :
    rawAdvFlow comps w = (
    if rawCheckValidFlow comps w && rawCheckRunLike comps w &&
        !(rawCheckComplete comps w) && !(rawCheckLassoed comps w) &&
        !(rawCheckOverflowing comps w) then
      rawApplyDelta comps w (rawComputeIncEdge comps w) true
    else w) := rfl

/-- Executable local-search predecessor **`Prev`** on packed flow bitstrings
(`local-rec-arrival.tex:387-395`). -/
@[expose] def rawPrevFlow (comps : List RawComponent) (w : List Bool) : List Bool :=
  if rawCheckValidFlow comps w && rawCheckRunLike comps w &&
      !(rawCheckPostOverflowing comps w) && !(rawCheckAllZero comps w) then
    rawApplyDelta comps w (rawComputeDecEdge comps w) false
  else w

theorem rawPrevFlow_apply (comps : List RawComponent) (w : List Bool) :
    rawPrevFlow comps w = (
    if rawCheckValidFlow comps w && rawCheckRunLike comps w &&
        !(rawCheckPostOverflowing comps w) && !(rawCheckAllZero comps w) then
      rawApplyDelta comps w (rawComputeDecEdge comps w) false
    else w) := rfl

/-! ### 2. Generic Reachability-Mask and Functional-Index Equivalence Lemmas -/

private theorem length_rawReachStep (k : ℕ) (adj : ℕ → ℕ → Bool) (mask : List Bool) :
    (rawReachStep k adj mask).length = k := by
  simp only [rawReachStep, List.length_map, List.length_range]

theorem length_iter_rawReachStep (k n : ℕ) (adj : ℕ → ℕ → Bool) {mask : List Bool}
    (hm : mask.length = k) :
    ((rawReachStep k adj)^[n] mask).length = k := by
  induction n generalizing mask with
  | zero => exact hm
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (length_rawReachStep k adj mask)

private theorem getD_rawReachStep {k v : ℕ} (hv : v < k) (adj : ℕ → ℕ → Bool) (mask : List Bool) :
    (rawReachStep k adj mask).getD v false = true ↔
      mask.getD v false = true ∨ ∃ u < k, mask.getD u false = true ∧ adj u v = true := by
  simp only [rawReachStep, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hv, Option.map_some, Option.getD_some, Bool.or_eq_true,
    List.any_eq_true, List.mem_range, Bool.and_eq_true]

/-- Exact bounded-step relation `ReachIn k adj n u v`: `u` reaches `v` in `≤ n` steps inside
`Fin k`. -/
inductive ReachIn (k : ℕ) (adj : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Prop
  | refl (n u : ℕ) : ReachIn k adj n u u
  | step {n u z v : ℕ} : ReachIn k adj n u z → z < k → adj z v = true → ReachIn k adj (n + 1) u v

private theorem reachIn_mono {k : ℕ} {adj : ℕ → ℕ → Bool} {n m u v : ℕ}
    (h : ReachIn k adj n u v) (hle : n ≤ m) : ReachIn k adj m u v := by
  induction h generalizing m with
  | refl _ u => exact .refl m u
  | @step n u z v _ hzk hadj ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .step (ih (by omega)) hzk hadj

theorem reachIn_to_reflTransGen {k : ℕ} {adj : ℕ → ℕ → Bool} {n : ℕ} {u v : Fin k}
    (h : ReachIn k adj n u.val v.val) :
    Relation.ReflTransGen (fun a b : Fin k => adj a.val b.val = true) u v := by
  suffices ∀ n' u' v', ReachIn k adj n' u' v' → ∀ (hu : u' < k) (hv : v' < k),
      Relation.ReflTransGen (fun a b : Fin k => adj a.val b.val = true) ⟨u', hu⟩ ⟨v', hv⟩ from
    this n u.val v.val h u.isLt v.isLt
  intro n' u' v' hr
  induction hr with
  | refl _ _ => intro _ _; exact .refl
  | @step _ _ z _ _ hzk hadj ih => intro hu _; exact (ih hu hzk).tail hadj

theorem reflTransGen_to_reachIn {k : ℕ} {adj : ℕ → ℕ → Bool} {u v : Fin k}
    (h : Relation.ReflTransGen (fun a b : Fin k => adj a.val b.val = true) u v) :
    ReachIn k adj k u.val v.val := by
  classical
  have hex : ∃ n, ReachIn k adj n u.val v.val := by
    induction h with
    | refl => exact ⟨0, .refl 0 u.val⟩
    | @tail a b _ hab ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .step hn a.isLt hab⟩
  let m := Nat.find hex
  have hm : ReachIn k adj m u.val v.val := Nat.find_spec hex
  suffices m ≤ k from reachIn_mono hm this
  -- Convert minimal `ReachIn` into a vertex sequence `f : Fin (m + 1) → Fin k`.
  have hseq : ∀ n a' b' (ha : a' < k) (hb : b' < k), ReachIn k adj n a' b' →
      (∀ n' < n, ¬ReachIn k adj n' a' b') →
      ∃ f : Fin (n + 1) → Fin k, f 0 = ⟨a', ha⟩ ∧ f (Fin.last n) = ⟨b', hb⟩ ∧
        ∀ i : Fin n, adj (f i.castSucc).val (f i.succ).val = true := by
    intro n
    induction n with
    | zero =>
      intro a' b' ha hb hr _
      cases hr
      exact ⟨fun _ => ⟨a', ha⟩, rfl, rfl, fun i => i.elim0⟩
    | succ n ih =>
      intro a' b' ha hb hr hmin
      cases hr with
      | refl _ _ => exact (hmin 0 (Nat.zero_lt_succ n) (.refl 0 a')).elim
      | @step _ _ z _ hprev hzk hadj =>
        obtain ⟨g, hg0, hgl, hge⟩ := ih a' z ha hzk hprev fun n' hn' hr' =>
          hmin (n' + 1) (Nat.succ_lt_succ hn') (.step hr' hzk hadj)
        refine ⟨Fin.snoc g ⟨b', hb⟩, ?_, Fin.snoc_last _ _, fun i => ?_⟩
        · simpa only [← Fin.castSucc_zero, Fin.snoc_castSucc] using hg0
        · refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hgl, hadj]
          · simp only [Fin.snoc_castSucc, ← Fin.castSucc_succ, hge j]
  obtain ⟨f, hf0, hfl, hfe⟩ := hseq m u.val v.val u.isLt v.isLt hm fun n' hn' =>
    Nat.find_min hex hn'
  by_contra hgt
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp only [Fintype.card_fin]; omega)
  have hcut : ∀ (a b : ℕ) (hab : a < b) (hbm : b ≤ m),
      f ⟨a, by omega⟩ = f ⟨b, by omega⟩ → False := by
    intro a b hab hbm hfab
    have hpref : ∀ t (ht : t ≤ m), ReachIn k adj t u.val (f ⟨t, by omega⟩).val := by
      intro t
      induction t with
      | zero => intro _; rw [show (⟨0, _⟩ : Fin (m + 1)) = 0 from rfl, hf0]; exact .refl 0 _
      | succ t iht =>
        intro ht
        exact .step (iht (by omega)) (f ⟨t, by omega⟩).isLt (hfe ⟨t, ht⟩)
    have hsuf : ∀ d (hd : b + d ≤ m),
        ReachIn k adj (a + d) u.val (f ⟨b + d, by omega⟩).val := by
      intro d
      induction d with
      | zero => simpa only [add_zero, ← hfab] using fun _ => hpref a (by omega)
      | succ d ihd =>
        intro hd
        have he_step : adj (f ⟨b + d, by omega⟩).val (f ⟨b + (d + 1), by omega⟩).val = true := by
          have hstep := hfe ⟨b + d, hd⟩
          have h1 : (⟨b + d, hd⟩ : Fin m).castSucc = ⟨b + d, by omega⟩ := rfl
          have h2 : (⟨b + d, hd⟩ : Fin m).succ = ⟨b + (d + 1), by omega⟩ :=
            Fin.ext (Nat.add_assoc b d 1).symm
          rw [h1, h2] at hstep
          exact hstep
        exact .step (ihd (by omega)) (f ⟨b + d, by omega⟩).isLt he_step
    have hfin := hsuf (m - b) (by omega)
    have hlast : (⟨b + (m - b), by omega⟩ : Fin (m + 1)) = Fin.last m :=
      Fin.ext (Nat.add_sub_of_le hbm)
    rw [hlast, hfl] at hfin
    exact Nat.find_min hex (show a + (m - b) < m by omega) hfin
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact hcut i.val j.val h (by omega) heq
  · exact hcut j.val i.val h (by omega) heq.symm

theorem getD_iter_rawReachStep {k : ℕ} (adj : ℕ → ℕ → Bool) (init : List Bool) :
    ∀ (n v : ℕ), v < k →
      (((rawReachStep k adj)^[n] init).getD v false = true ↔
        ∃ u < k, init.getD u false = true ∧ ReachIn k adj n u v)
  | 0, v, hv =>
    ⟨fun h => ⟨v, hv, h, .refl 0 v⟩, fun ⟨_, _, hi, hr⟩ => by cases hr; exact hi⟩
  | n + 1, v, hv => by
    rw [Function.iterate_succ_apply', getD_rawReachStep hv, getD_iter_rawReachStep adj init n v hv]
    constructor
    · rintro (⟨u, hu, hi, hr⟩ | ⟨z, hz, hmz, hadj⟩)
      · exact ⟨u, hu, hi, reachIn_mono hr (Nat.le_succ n)⟩
      · obtain ⟨u, hu, hi, hr⟩ := (getD_iter_rawReachStep adj init n z hz).mp hmz
        exact ⟨u, hu, hi, .step hr hz hadj⟩
    · rintro ⟨u, hu, hi, hr⟩
      cases hr with
      | refl _ _ => exact .inl ⟨v, hv, hi, .refl n v⟩
      | @step _ _ z _ hprev hzk hadj =>
        exact .inr ⟨z, hzk, (getD_iter_rawReachStep adj init n z hzk).mpr ⟨u, hu, hi, hprev⟩, hadj⟩

theorem zipIdx_find?_eq_findIdx? {α : Type*} (xs : List α) (p : α → Bool) :
    (xs.zipIdx.find? (fun q => p q.1)).map Prod.snd = xs.findIdx? p := by
  have hgen : ∀ (ys : List α) (m : ℕ),
      ((ys.zipIdx m).find? (fun q => p q.1)).map Prod.snd = (ys.findIdx? p).map (· + m) := by
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons a ys ih =>
      intro m
      simp only [List.zipIdx_cons, List.find?_cons, List.findIdx?_cons]
      cases p a
      · simp only [Bool.false_eq_true, ↓reduceIte, ih (m + 1), Option.map_map]
        congr 1; funext x; change x + (m + 1) = x + 1 + m; omega
      · simp only [↓reduceIte, Option.map_some, zero_add]
  have h0 := hgen xs 0
  have hid : (fun x : ℕ => x + 0) = id := funext Nat.add_zero
  rw [hid, Option.map_id] at h0
  exact h0

theorem rawEdgeFlow_eq_lookupPackedFlow (comps : List RawComponent) (w : List Bool) (l : ℕ)
    (e : RawEdge) :
    rawEdgeFlow comps w l e = lookupPackedFlow comps w l e := by
  unfold rawEdgeFlow; simp only [lookupPackedFlow_apply]
  rw [← zipIdx_find?_eq_findIdx?]
  cases (rawAllEdges comps).zipIdx.find? (fun p => decide (p.1 = (l, e))) <;> rfl

theorem length_rawApplyDelta (comps : List RawComponent) (w : List Bool) (target : RawGlobalEdge)
    (isAdd : Bool) :
    (rawApplyDelta comps w target isAdd).length = rawFlowBitWidth comps := by
  simp only [rawApplyDelta, rawFlowBitWidth_apply, List.length_flatMap, length_natToFixedBits,
    List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]

theorem length_rawAdvFlow (comps : List RawComponent) (w : List Bool)
    (hw : w.length = rawFlowBitWidth comps) :
    (rawAdvFlow comps w).length = rawFlowBitWidth comps := by
  unfold rawAdvFlow
  split_ifs
  · exact length_rawApplyDelta comps w _ true
  · exact hw

theorem length_rawPrevFlow (comps : List RawComponent) (w : List Bool)
    (hw : w.length = rawFlowBitWidth comps) :
    (rawPrevFlow comps w).length = rawFlowBitWidth comps := by
  unfold rawPrevFlow
  split_ifs
  · exact length_rawApplyDelta comps w _ false
  · exact hw

/-! ### 3. Semantic Equivalence on Well-Formed `RecArrivalGraphInstance`s -/

namespace RecArrivalGraphInstance

variable (G : RecArrivalGraphInstance)

theorem rawCalleeExits_eq (l : Fin G.numComps) (b : G.toGraph.Box l) :
    rawCalleeExits G.raw l.val b.val = rawExits (G.comp (G.toGraph.boxLabel l b)) := by
  unfold rawCalleeExits
  dsimp only
  rw [G.comp_eq_getD l]
  have hbg : (rawBoxLabels (G.comp l)).getD b.val 0 = (G.toGraph.boxLabel l b).val := by
    change (rawBoxLabels (G.comp l)).getD b.val 0 = (rawBoxLabels (G.comp l))[b.val]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b.isLt, Option.getD_some]
  rw [hbg, G.comp_eq_getD (G.toGraph.boxLabel l b)]

theorem rawCheckValidFlow_eq (w : List Bool) :
    rawCheckValidFlow G.raw w = G.isValidFlowBits w := by
  simp only [rawCheckValidFlow, isValidFlowBits_apply, flowBitWidth_apply, coordBits_apply,
    rawMaxFlowBound, G.rawMaxVerts_eq, RecArrivalGraph.maxFlowBound_eq]
  rfl

theorem rawEdgeFlow_eq_unpackFlow (w : List Bool) (l : Fin G.numComps)
    {e : G.toGraph.Vertex l × G.toGraph.Vertex l} (he : e ∈ G.toGraph.flowEdges l) :
    rawEdgeFlow G.raw w l.val (G.edgeToRaw e) = G.unpackFlow w l e := by
  simp only [rawEdgeFlow_eq_lookupPackedFlow, unpackFlow_apply, he, ↓reduceIte]

theorem findIdx?_rawAllEdges_self (idx : ℕ) (h : idx < (rawAllEdges G.raw).length) :
    (rawAllEdges G.raw).findIdx? (fun ge => decide (ge = (rawAllEdges G.raw)[idx])) =
      some idx := by
  rw [List.findIdx?_eq_some_iff_findIdx_eq]
  set fi := (rawAllEdges G.raw).findIdx (fun ge => decide (ge = (rawAllEdges G.raw)[idx]))
  have hle : fi ≤ idx := by
    by_contra hgt
    have hno := List.not_of_lt_findIdx (Nat.lt_of_not_ge hgt)
    simp at hno
  refine ⟨h, le_antisymm hle ?_⟩
  by_contra hlt
  have hlt' : fi < idx := by omega
  have htr := List.findIdx_getElem (w := hlt'.trans h)
  simp only [decide_eq_true_eq] at htr
  have := (List.Nodup.getElem_inj_iff G.rawAllEdges_nodup).mp htr
  omega

private theorem sum_rawCompEdges_eq (w : List Bool) (l : Fin G.numComps)
    (P : G.toGraph.Vertex l × G.toGraph.Vertex l → Prop) [DecidablePred P]
    (PR : RawEdge → Bool)
    (hP : ∀ e ∈ G.toGraph.flowEdges l, PR (G.edgeToRaw e) = decide (P e)) :
    (((rawCompEdges G.raw l.val).filter PR).map (rawEdgeFlow G.raw w l.val)).sum =
      ∑ e ∈ (G.toGraph.flowEdges l).filter P, G.unpackFlow w l e := by
  have hnd : ((rawCompEdges G.raw l.val).filter PR).Nodup :=
    (G.rawCompEdges_spec l).1.filter PR
  rw [← List.sum_toFinset _ hnd]
  have hfs : ((rawCompEdges G.raw l.val).filter PR).toFinset =
      ((G.toGraph.flowEdges l).filter P).image G.edgeToRaw := by
    ext re
    simp only [List.mem_toFinset, List.mem_filter, (G.rawCompEdges_spec l).2, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hpr⟩
      rw [hP e he, decide_eq_true_eq] at hpr
      exact ⟨e, ⟨he, hpr⟩, rfl⟩
    · rintro ⟨e, ⟨he, hpe⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, by rw [hP e he]; exact decide_eq_true hpe⟩
  rw [hfs, Finset.sum_image fun e₁ _ e₂ _ h => G.edgeToRaw_injective l h]
  refine Finset.sum_congr rfl fun e he => ?_
  exact G.rawEdgeFlow_eq_unpackFlow w l (Finset.mem_filter.mp he).1

theorem rawInFlow_eq (w : List Bool) (l : Fin G.numComps) (v : G.toGraph.Vertex l) :
    rawInFlow G.raw w l.val (G.vertToRaw v) = G.toGraph.compInFlow l (G.unpackFlow w l) v :=
  G.sum_rawCompEdges_eq w l (fun e => e.2 = v) (fun re => decide (re.2 = G.vertToRaw v))
    fun _ _ =>
      decide_eq_decide.mpr ⟨fun h => G.vertToRaw_injective l h, congrArg G.vertToRaw⟩

theorem rawOutFlow_eq (w : List Bool) (l : Fin G.numComps) (v : G.toGraph.Vertex l) :
    rawOutFlow G.raw w l.val (G.vertToRaw v) = G.toGraph.compOutFlow l (G.unpackFlow w l) v :=
  G.sum_rawCompEdges_eq w l (fun e => e.1 = v) (fun re => decide (re.1 = G.vertToRaw v))
    fun _ _ =>
      decide_eq_decide.mpr ⟨fun h => G.vertToRaw_injective l h, congrArg G.vertToRaw⟩

theorem rawValFlow_eq (w : List Bool) (hw : G.isValidFlowBits w = true) :
    rawValFlow G.raw w = G.toGraph.flowVal (G.unpackFlow w) := by
  have hsum_all :
      ((List.range (rawAllEdges G.raw).length).map (readFlowSlice G.coordBits w)).sum =
        ((rawAllEdges G.raw).map fun ge => rawEdgeFlow G.raw w ge.1 ge.2).sum := by
    congr 1
    apply List.ext_getElem (by simp)
    intro idx h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hlt : idx < (rawAllEdges G.raw).length := by simpa using h1
    rw [rawEdgeFlow_eq_lookupPackedFlow, lookupPackedFlow_apply, Prod.mk.eta,
      G.findIdx?_rawAllEdges_self idx hlt]
    rfl
  unfold rawValFlow
  simp only [G.rawCheckValidFlow_eq, hw, ↓reduceIte]
  change ((List.range (rawAllEdges G.raw).length).map (readFlowSlice G.coordBits w)).sum = _
  rw [hsum_all]
  simp only [rawAllEdges_apply, RecArrivalGraph.flowVal_eq_sum, RecArrivalGraph.compFlowVal_eq_sum]
  rw [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, List.map_map,
    Fin.sum_univ_def]
  have hfr : List.range G.raw.length = (List.finRange G.numComps).map Fin.val :=
    List.ext_getElem (by simp; rfl) fun i _ _ => by simp
  rw [hfr, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  change (((rawCompEdges G.raw l.val).map fun e => (l.val, e)).map
    fun ge => rawEdgeFlow G.raw w ge.1 ge.2).sum = _
  rw [List.map_map]
  change ((rawCompEdges G.raw l.val).map (rawEdgeFlow G.raw w l.val)).sum = _
  simpa only [List.filter_true, Finset.filter_true] using
    G.sum_rawCompEdges_eq w l (fun _ => True) (fun _ => true) (fun _ _ => rfl)

theorem rawValFlow_zero_of_invalid (w : List Bool) (hw : G.isValidFlowBits w = false) :
    rawValFlow G.raw w = 0 := by
  simp only [rawValFlow, G.rawCheckValidFlow_eq, hw, Bool.false_eq_true, ↓reduceIte]

theorem rawCheckCompZero_iff (w : List Bool) (l : Fin G.numComps) :
    rawCheckCompZero G.raw w l.val = true ↔ G.unpackFlow w l = G.toGraph.zeroCompFlow l := by
  simp only [rawCheckCompZero, List.all_eq_true, (G.rawCompEdges_spec l).2, decide_eq_true_eq]
  constructor
  · intro hall
    funext e
    by_cases he : e ∈ G.toGraph.flowEdges l
    · rw [← G.rawEdgeFlow_eq_unpackFlow w l he]; exact hall _ ⟨e, he, rfl⟩
    · simp only [unpackFlow_apply, he, ↓reduceIte, RecArrivalGraph.zeroCompFlow_apply]
  · rintro h _ ⟨e, he, rfl⟩
    rw [G.rawEdgeFlow_eq_unpackFlow w l he, h]; rfl

theorem rawCheckAllZero_iff (w : List Bool) (hw : G.isValidFlowBits w = true) :
    rawCheckAllZero G.raw w = true ↔ G.unpackFlow w = G.toGraph.zeroFlow := by
  simp only [rawCheckAllZero, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro hall
    have hv : G.toGraph.flowVal (G.unpackFlow w) = 0 := by
      rw [← G.rawValFlow_eq w hw]
      simp only [rawValFlow, G.rawCheckValidFlow_eq, hw, ↓reduceIte]
      exact List.sum_eq_zero fun x hx => by
        obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hx
        exact hall idx (List.mem_range.mp hidx)
    funext l e
    by_cases he : e ∈ G.toGraph.flowEdges l
    · have hl0 : G.toGraph.compFlowVal l (G.unpackFlow w l) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hv l (Finset.mem_univ l)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hl0 e he
    · simp only [unpackFlow_apply, he, ↓reduceIte, RecArrivalGraph.zeroFlow_apply,
        RecArrivalGraph.zeroCompFlow_apply]
  · intro hz idx hidx
    set ge0 := (rawAllEdges G.raw)[idx]
    have hmem : ge0 ∈ rawAllEdges G.raw := List.getElem_mem hidx
    simp only [rawAllEdges_apply] at hmem
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hmem
    obtain ⟨lv, hlv, re, hre, hge⟩ := hmem
    obtain ⟨e, he, her⟩ := ((G.rawCompEdges_spec ⟨lv, hlv⟩).2 re).mp hre
    have hval := G.rawEdgeFlow_eq_unpackFlow w ⟨lv, hlv⟩ he
    rw [rawEdgeFlow_eq_lookupPackedFlow, lookupPackedFlow_apply, her, hge,
      G.findIdx?_rawAllEdges_self idx hidx, hz] at hval
    exact hval

theorem mem_rawVertList_iff (l : Fin G.numComps) (rv : RawVert) :
    rv ∈ rawVertList G.raw l.val ↔ ∃ v : G.toGraph.Vertex l, G.vertToRaw v = rv := by
  simp only [rawVertList_apply]
  rw [G.comp_eq_getD l]
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
  constructor
  · rintro ((⟨n, hn, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨b, hb, d, hd, rfl⟩)
    · exact ⟨.node ⟨n, hn⟩, rfl⟩
    · exact ⟨.callPort ⟨b, hb⟩, rfl⟩
    · have hce := G.rawCalleeExits_eq l ⟨b, hb⟩
      unfold rawCalleeExits at hce; rw [G.comp_eq_getD l] at hce
      rw [hce] at hd
      have hwf := G.comp_wf (G.toGraph.boxLabel l ⟨b, hb⟩)
      simp only [rawCompWF_apply, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
      have hdl : d < rawNumNodes (G.comp (G.toGraph.boxLabel l ⟨b, hb⟩)) :=
        hwf.1.1.1.1.1.1.1.2 d hd
      exact ⟨.retPort ⟨b, hb⟩ ⟨⟨d, hdl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩, rfl⟩
  · rintro ⟨v, rfl⟩
    cases v with
    | node n => exact .inl (.inl ⟨n.val, n.isLt, rfl⟩)
    | callPort b => exact .inl (.inr ⟨b.val, b.isLt, rfl⟩)
    | retPort b d =>
      have hce := G.rawCalleeExits_eq l b
      unfold rawCalleeExits at hce; rw [G.comp_eq_getD l] at hce
      exact .inr ⟨b.val, b.isLt, d.1.val, hce.symm ▸ (Finset.mem_filter.mp d.2).2, rfl⟩

theorem rawCurrVert_eq_of_isCompSF (w : List Bool) (l : Fin G.numComps)
    (hsf : G.toGraph.IsCompSwitchingFlow l (G.unpackFlow w l)) :
    rawCurrVert G.raw w l.val = G.vertToRaw (G.toGraph.currVertex l (G.unpackFlow w l)) := by
  set d := G.toGraph.currVertex l (G.unpackFlow w l)
  set o := G.toGraph.entryVertex l
  have hd : G.toGraph.IsCompSwitchingFlowTo l (G.unpackFlow w l) d := hsf.spec
  have hro : rawEntryVert G.raw l.val = G.vertToRaw o := by
    simp only [rawEntryVert, G.comp_eq_getD l, o, RecArrivalGraph.entryVertex_eq_node,
      vertToRaw_node]; rfl
  have hbal : ∀ v : G.toGraph.Vertex l,
      rawInFlow G.raw w l.val (G.vertToRaw v) + (if v = o then 1 else 0) =
        rawOutFlow G.raw w l.val (G.vertToRaw v) + (if v = d then 1 else 0) := by
    intro v
    rw [G.rawInFlow_eq, G.rawOutFlow_eq]
    have hc := hd.conservation v
    simp only [fc_indicator_eq] at hc
    split_ifs at hc ⊢ <;> omega
  unfold rawCurrVert
  rw [hro]
  by_cases hdo : d = o
  · have heq : rawInFlow G.raw w l.val (G.vertToRaw o) =
        rawOutFlow G.raw w l.val (G.vertToRaw o) := by
      have := hbal o; simp only [↓reduceIte, hdo] at this; omega
    simp only [heq, decide_true, ↓reduceIte, hdo]
  · have hne : rawInFlow G.raw w l.val (G.vertToRaw o) ≠
        rawOutFlow G.raw w l.val (G.vertToRaw o) := by
      have := hbal o; simp only [↓reduceIte, Ne.symm hdo] at this; omega
    simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
    have hd_mem : G.vertToRaw d ∈ rawVertList G.raw l.val :=
      (G.mem_rawVertList_iff l _).mpr ⟨d, rfl⟩
    have hd_sat : rawInFlow G.raw w l.val (G.vertToRaw d) =
        rawOutFlow G.raw w l.val (G.vertToRaw d) + 1 := by
      have := hbal d; simp only [hdo, ↓reduceIte] at this; omega
    cases hf : (rawVertList G.raw l.val).find?
        (fun v => decide (rawInFlow G.raw w l.val v = rawOutFlow G.raw w l.val v + 1)) with
    | none =>
      exact absurd (decide_eq_true hd_sat) (List.find?_eq_none.mp hf _ hd_mem)
    | some rv =>
      have hfs := List.find?_some (p := fun v =>
        decide (rawInFlow G.raw w l.val v = rawOutFlow G.raw w l.val v + 1)) hf
      obtain ⟨v, rfl⟩ := (G.mem_rawVertList_iff l rv).mp (List.mem_of_find?_eq_some hf)
      have hv_sat : rawInFlow G.raw w l.val (G.vertToRaw v) =
          rawOutFlow G.raw w l.val (G.vertToRaw v) + 1 :=
        of_decide_eq_true hfs
      have hb := hbal v
      have hvd : v = d := by by_contra hvd; split_ifs at hb <;> omega
      simp only [Option.getD_some, hvd]

theorem rawSourceSuccs_spec (l : Fin G.numComps) (v : G.toGraph.Vertex l) :
    (∀ hs : v.IsSource,
      rawSourceSuccs G.raw l.val (G.vertToRaw v) =
        some (G.vertToRaw (G.toGraph.s0 l ⟨v, hs⟩).1,
              G.vertToRaw (G.toGraph.s1 l ⟨v, hs⟩).1)) ∧
    (¬v.IsSource → rawSourceSuccs G.raw l.val (G.vertToRaw v) = none) := by
  have hd0 : ∀ dst (hd : rawDestWF (G.comp l) dst = true),
      G.vertToRaw (G.destOfRaw l dst hd).1 = rawDestToVert dst := by
    intro dst hd; exact G.vertToRaw_destOfRaw hd
  cases v with
  | node n =>
    by_cases hne : n.val ∉ rawExits (G.comp l)
    · have hs : (CompVertex.node n : G.toGraph.Vertex l).IsSource :=
        fun hm => hne (Finset.mem_filter.mp hm).2
      refine ⟨fun hs' => ?_, fun h => (h hs).elim⟩
      have hcond : n.val < rawNumNodes (G.comp l) ∧ n.val ∉ rawExits (G.comp l) := ⟨n.isLt, hne⟩
      change rawSourceSuccs G.raw l.val (0, (n.val, 0)) = _
      unfold rawSourceSuccs; dsimp only; rw [G.comp_eq_getD l, ite_eq_left rfl,
        ite_eq_left (decide_eq_true hcond)]
      congr 1; apply Prod.ext
      · exact (hd0 _ (lookupNodeRule_wf (G.comp_wf l) n.isLt hne).1).symm
      · exact (hd0 _ (lookupNodeRule_wf (G.comp_wf l) n.isLt hne).2).symm
    · push Not at hne
      have hns : ¬(CompVertex.node n : G.toGraph.Vertex l).IsSource :=
        fun hs => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hne⟩)
      refine ⟨fun hs => (hns hs).elim, fun _ => ?_⟩
      unfold rawSourceSuccs; dsimp only; rw [G.comp_eq_getD l]
      simp [vertToRaw_node, hne]
  | callPort b =>
    exact ⟨fun hs => hs.elim, fun _ => by simp [rawSourceSuccs, vertToRaw_callPort]⟩
  | retPort b d =>
    refine ⟨fun _ => ?_, fun hns => (hns trivial).elim⟩
    have hd_mem : d.1.val ∈ rawCalleeExits G.raw l.val b.val := by
      rw [G.rawCalleeExits_eq]; exact (Finset.mem_filter.mp d.2).2
    have hcond : b.val < (rawBoxLabels (G.comp l)).length ∧
        d.1.val ∈ rawCalleeExits G.raw l.val b.val := ⟨b.isLt, hd_mem⟩
    change rawSourceSuccs G.raw l.val (2, (b.val, d.1.val)) = _
    unfold rawSourceSuccs; dsimp only; rw [G.comp_eq_getD l,
      ite_eq_right (by omega : (2 : ℕ) ≠ 0), ite_eq_left rfl, ite_eq_left (decide_eq_true hcond)]
    have hd_mem' : d.1.val ∈ rawExits
        (G.raw.getD ((rawBoxLabels (G.comp l)).getD b.val 0) defaultRawComp) := by
      unfold rawCalleeExits at hd_mem; rw [G.comp_eq_getD l] at hd_mem; exact hd_mem
    congr 1; apply Prod.ext
    · exact (hd0 _ (lookupRetRule_wf (G.comp_wf l) b.isLt hd_mem').1).symm
    · exact (hd0 _ (lookupRetRule_wf (G.comp_wf l) b.isLt hd_mem').2).symm

theorem rawCheckCompSF_iff (w : List Bool) (l : Fin G.numComps) :
    rawCheckCompSF G.raw w l.val = true ↔
      G.toGraph.IsCompSwitchingFlow l (G.unpackFlow w l) := by
  have hro : rawEntryVert G.raw l.val = G.vertToRaw (G.toGraph.entryVertex l) := by
    simp only [rawEntryVert, G.comp_eq_getD l, RecArrivalGraph.entryVertex_eq_node,
      vertToRaw_node]; rfl
  constructor
  · intro h
    simp only [rawCheckCompSF, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨hcons, hnpar⟩, hrpar⟩, hbox⟩, hentry⟩
    have hd_mem : rawCurrVert G.raw w l.val ∈ rawVertList G.raw l.val := by
      unfold rawCurrVert; dsimp only
      split_ifs
      · rw [hro]; exact (G.mem_rawVertList_iff l _).mpr ⟨_, rfl⟩
      · cases hf : (rawVertList G.raw l.val).find? _ with
        | none => rw [Option.getD_none, hro]; exact (G.mem_rawVertList_iff l _).mpr ⟨_, rfl⟩
        | some v => exact List.mem_of_find?_eq_some hf
    obtain ⟨d, hd_eq⟩ := (G.mem_rawVertList_iff l _).mp hd_mem
    refine ⟨d, fun e he => by simp only [unpackFlow_apply, he, ↓reduceIte], fun v => ?_,
      fun u hne => ?_, fun b e₁ e₂ h₁ h₂ hp₁ hp₂ => ?_, fun hdo => ?_⟩
    · simp only [List.all_eq_true, decide_eq_true_eq] at hcons
      have hv := hcons (G.vertToRaw v) ((G.mem_rawVertList_iff l _).mpr ⟨v, rfl⟩)
      rw [hro, ← hd_eq, G.rawInFlow_eq, G.rawOutFlow_eq] at hv
      have h1 : (G.vertToRaw v = G.vertToRaw (G.toGraph.entryVertex l)) ↔
          v = G.toGraph.entryVertex l :=
        ⟨fun h => G.vertToRaw_injective l h, congrArg G.vertToRaw⟩
      have h2 : (G.vertToRaw v = G.vertToRaw d) ↔ v = d :=
        ⟨fun h => G.vertToRaw_injective l h, congrArg G.vertToRaw⟩
      simp only [h1, h2] at hv
      simp only [fc_indicator_eq]
      split_ifs at hv ⊢ <;> omega
    · rcases u with ⟨uv, huv⟩
      have hss := (G.rawSourceSuccs_spec l uv).1 huv
      have he0 := G.rawEdgeFlow_eq_unpackFlow w l (G.toGraph.s0_mem_flowEdges l ⟨uv, huv⟩)
      have he1 := G.rawEdgeFlow_eq_unpackFlow w l (G.toGraph.s1_mem_flowEdges l ⟨uv, huv⟩)
      cases uv with
      | node n =>
        have hnx : n.val ∉ rawExits (G.comp l) :=
          fun hm => huv (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hm⟩)
        have hcond : n.val < rawNumNodes (G.comp l) ∧ n.val ∉ rawExits (G.comp l) := ⟨n.isLt, hnx⟩
        simp only [G.comp_eq_getD l, List.all_eq_true, List.mem_filter, List.mem_range,
          Bool.or_eq_true, decide_eq_true_eq] at hnpar
        have hp := hnpar n.val hcond
        have hss_l : rawSourceSuccs G.raw l.val (G.vertToRaw (.node n)) =
            some (rawDestToVert (lookupNodeRule (G.comp l) n.val).1,
                  rawDestToVert (lookupNodeRule (G.comp l) n.val).2) := by
          change rawSourceSuccs G.raw l.val (0, (n.val, 0)) = _
          unfold rawSourceSuccs; dsimp only
          rw [G.comp_eq_getD l, ite_eq_left rfl, ite_eq_left (decide_eq_true hcond)]
        rw [hss_l, Option.some.injEq, Prod.mk.injEq] at hss
        obtain ⟨hss1, hss2⟩ := hss
        change rawEdgeFlow G.raw w l.val
          ((0, (n.val, 0)), G.vertToRaw (G.toGraph.s0 l ⟨.node n, huv⟩).1) = _ at he0
        change rawEdgeFlow G.raw w l.val
          ((0, (n.val, 0)), G.vertToRaw (G.toGraph.s1 l ⟨.node n, huv⟩).1) = _ at he1
        rw [← hss1] at he0; rw [← hss2] at he1
        rw [he0, he1] at hp
        rcases hp with (h01 | h10) | h01'
        · exact (hne (G.vertToRaw_injective l (hss1.symm.trans (h01.trans hss2)))).elim
        · exact .inl h10
        · exact .inr h01'
      | callPort _ => exact huv.elim
      | retPort b dx =>
        have hdx : dx.1.val ∈ rawCalleeExits G.raw l.val b.val := by
          rw [G.rawCalleeExits_eq]; exact (Finset.mem_filter.mp dx.2).2
        have hcond : b.val < (rawBoxLabels (G.comp l)).length ∧
            dx.1.val ∈ rawCalleeExits G.raw l.val b.val := ⟨b.isLt, hdx⟩
        simp only [G.comp_eq_getD l, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          decide_eq_true_eq] at hrpar
        have hp := hrpar b.val b.isLt dx.1.val hdx
        have hss_l : rawSourceSuccs G.raw l.val (G.vertToRaw (.retPort b dx)) =
            some (rawDestToVert (lookupRetRule (G.comp l) b.val dx.1.val).1,
                  rawDestToVert (lookupRetRule (G.comp l) b.val dx.1.val).2) := by
          change rawSourceSuccs G.raw l.val (2, (b.val, dx.1.val)) = _
          unfold rawSourceSuccs; dsimp only
          rw [G.comp_eq_getD l, ite_eq_right (by omega : (2 : ℕ) ≠ 0), ite_eq_left rfl,
            ite_eq_left (decide_eq_true hcond)]
        rw [hss_l, Option.some.injEq, Prod.mk.injEq] at hss
        obtain ⟨hss1, hss2⟩ := hss
        change rawEdgeFlow G.raw w l.val
          ((2, (b.val, dx.1.val)), G.vertToRaw (G.toGraph.s0 l ⟨.retPort b dx, huv⟩).1) = _ at he0
        change rawEdgeFlow G.raw w l.val
          ((2, (b.val, dx.1.val)), G.vertToRaw (G.toGraph.s1 l ⟨.retPort b dx, huv⟩).1) = _ at he1
        rw [← hss1] at he0; rw [← hss2] at he1
        rw [he0, he1] at hp
        rcases hp with (h01 | h10) | h01'
        · exact (hne (G.vertToRaw_injective l (hss1.symm.trans (h01.trans hss2)))).elim
        · exact .inl h10
        · exact .inr h01'
    · obtain ⟨d₁, rfl⟩ := G.toGraph.mem_boxEdges_iff.mp h₁
      obtain ⟨d₂, rfl⟩ := G.toGraph.mem_boxEdges_iff.mp h₂
      simp only [G.comp_eq_getD l, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hbox
      have hlen := hbox b.val b.isLt
      set fl := (rawBoxEdgeList G.raw l.val b.val).filter
        fun e => decide (0 < rawEdgeFlow G.raw w l.val e)
      have hm : ∀ dx : G.toGraph.ExitNode (G.toGraph.boxLabel l b),
          0 < G.unpackFlow w l (.callPort b, .retPort b dx) →
          ((1, (b.val, 0)), (2, (b.val, dx.1.val))) ∈ fl := by
        intro dx hpx
        rw [List.mem_filter]
        refine ⟨List.mem_map.mpr ⟨dx.1.val, ?_, rfl⟩, decide_eq_true ?_⟩
        · rw [G.rawCalleeExits_eq]; exact (Finset.mem_filter.mp dx.2).2
        · simpa only [edgeToRaw_apply, vertToRaw_callPort, vertToRaw_retPort] using
            (G.rawEdgeFlow_eq_unpackFlow w l (G.toGraph.boxEdge_mem_flowEdges l b dx)).symm ▸ hpx
      have h1m := hm d₁ hp₁
      have h2m := hm d₂ hp₂
      have heq_raw : ((1, (b.val, 0)), (2, (b.val, d₁.1.val))) =
          ((1, (b.val, 0)), (2, (b.val, d₂.1.val))) := by
        rcases fl with _ | ⟨a, _ | ⟨_, _⟩⟩
        · cases h1m
        · exact (List.mem_singleton.mp h1m).trans (List.mem_singleton.mp h2m).symm
        · simp only [List.length_cons] at hlen; omega
      have hd_eq' : d₁ = d₂ :=
        Subtype.ext (Fin.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq_raw).2).2).2)
      rw [hd_eq']
    · have hrc : rawCurrVert G.raw w l.val = rawEntryVert G.raw l.val :=
        hd_eq.symm.trans (hdo ▸ hro.symm)
      simp only [hrc, decide_true, Bool.not_true, Bool.false_or] at hentry
      exact (G.rawCheckCompZero_iff w l).mp hentry
  · intro hsf
    have hd := hsf.spec
    have hcv := G.rawCurrVert_eq_of_isCompSF w l hsf
    simp only [rawCheckCompSF, Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [List.all_eq_true]
      intro rv hrv
      obtain ⟨v, rfl⟩ := (G.mem_rawVertList_iff l rv).mp hrv
      rw [decide_eq_true_iff, hro, hcv, G.rawInFlow_eq, G.rawOutFlow_eq]
      have hc := hd.conservation v
      have h1 : (G.vertToRaw v = G.vertToRaw (G.toGraph.entryVertex l)) ↔
          v = G.toGraph.entryVertex l :=
        ⟨fun h => G.vertToRaw_injective l h, congrArg G.vertToRaw⟩
      have h2 : (G.vertToRaw v = G.vertToRaw (G.toGraph.currVertex l (G.unpackFlow w l))) ↔
          v = G.toGraph.currVertex l (G.unpackFlow w l) :=
        ⟨fun h => G.vertToRaw_injective l h, congrArg G.vertToRaw⟩
      simp only [h1, h2]; simp only [fc_indicator_eq] at hc
      split_ifs at hc ⊢ <;> omega
    · simp only [G.comp_eq_getD l, List.all_eq_true, List.mem_filter, List.mem_range,
        Bool.or_eq_true, decide_eq_true_eq]
      rintro nv ⟨hnl, hnx⟩
      have hcond : nv < rawNumNodes (G.comp l) ∧ nv ∉ rawExits (G.comp l) := ⟨hnl, hnx⟩
      let u : G.toGraph.Source l :=
        ⟨.node ⟨nv, hnl⟩, fun hm => hnx (Finset.mem_filter.mp hm).2⟩
      have hss := (G.rawSourceSuccs_spec l u.1).1 u.2
      have hss_l : rawSourceSuccs G.raw l.val (G.vertToRaw u.1) =
          some (rawDestToVert (lookupNodeRule (G.comp l) nv).1,
                rawDestToVert (lookupNodeRule (G.comp l) nv).2) := by
        change rawSourceSuccs G.raw l.val (0, (nv, 0)) = _
        unfold rawSourceSuccs; dsimp only
        rw [G.comp_eq_getD l, ite_eq_left rfl, ite_eq_left (decide_eq_true hcond)]
      rw [hss_l, Option.some.injEq, Prod.mk.injEq] at hss
      obtain ⟨hss1, hss2⟩ := hss
      have he0 : rawEdgeFlow G.raw w l.val ((0, (nv, 0)), G.vertToRaw (G.toGraph.s0 l u).1) =
          G.unpackFlow w l (u.1, (G.toGraph.s0 l u).1) :=
        G.rawEdgeFlow_eq_unpackFlow w l (G.toGraph.s0_mem_flowEdges l u)
      have he1 : rawEdgeFlow G.raw w l.val ((0, (nv, 0)), G.vertToRaw (G.toGraph.s1 l u).1) =
          G.unpackFlow w l (u.1, (G.toGraph.s1 l u).1) :=
        G.rawEdgeFlow_eq_unpackFlow w l (G.toGraph.s1_mem_flowEdges l u)
      rw [hss1, hss2, he0, he1]
      by_cases hsame : (G.toGraph.s0 l u).1 = (G.toGraph.s1 l u).1
      · exact .inl (.inl (congrArg G.vertToRaw hsame))
      · exact (hd.parity u hsame).elim (.inl ∘ .inr) .inr
    · simp only [G.comp_eq_getD l, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        decide_eq_true_eq]
      intro bv hbl dv hdm
      have hcond : bv < (rawBoxLabels (G.comp l)).length ∧
          dv ∈ rawCalleeExits G.raw l.val bv := ⟨hbl, hdm⟩
      let b : G.toGraph.Box l := ⟨bv, hbl⟩
      have hdm' : dv ∈ rawExits (G.comp (G.toGraph.boxLabel l b)) :=
        G.rawCalleeExits_eq l b ▸ hdm
      have hwf := G.comp_wf (G.toGraph.boxLabel l b)
      simp only [rawCompWF_apply, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
      let dx : G.toGraph.ExitNode (G.toGraph.boxLabel l b) :=
        ⟨⟨dv, hwf.1.1.1.1.1.1.1.2 dv hdm'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdm'⟩⟩
      let u : G.toGraph.Source l := ⟨.retPort b dx, trivial⟩
      have hss := (G.rawSourceSuccs_spec l u.1).1 u.2
      have hss_l : rawSourceSuccs G.raw l.val (G.vertToRaw u.1) =
          some (rawDestToVert (lookupRetRule (G.comp l) bv dv).1,
                rawDestToVert (lookupRetRule (G.comp l) bv dv).2) := by
        change rawSourceSuccs G.raw l.val (2, (bv, dv)) = _
        unfold rawSourceSuccs; dsimp only
        rw [G.comp_eq_getD l, ite_eq_right (by omega : (2 : ℕ) ≠ 0), ite_eq_left rfl,
          ite_eq_left (decide_eq_true hcond)]
      rw [hss_l, Option.some.injEq, Prod.mk.injEq] at hss
      obtain ⟨hss1, hss2⟩ := hss
      have he0 : rawEdgeFlow G.raw w l.val ((2, (bv, dv)), G.vertToRaw (G.toGraph.s0 l u).1) =
          G.unpackFlow w l (u.1, (G.toGraph.s0 l u).1) :=
        G.rawEdgeFlow_eq_unpackFlow w l (G.toGraph.s0_mem_flowEdges l u)
      have he1 : rawEdgeFlow G.raw w l.val ((2, (bv, dv)), G.vertToRaw (G.toGraph.s1 l u).1) =
          G.unpackFlow w l (u.1, (G.toGraph.s1 l u).1) :=
        G.rawEdgeFlow_eq_unpackFlow w l (G.toGraph.s1_mem_flowEdges l u)
      rw [hss1, hss2, he0, he1]
      by_cases hsame : (G.toGraph.s0 l u).1 = (G.toGraph.s1 l u).1
      · exact .inl (.inl (congrArg G.vertToRaw hsame))
      · exact (hd.parity u hsame).elim (.inl ∘ .inr) .inr
    · simp only [G.comp_eq_getD l, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      intro bv hbl
      let b : G.toGraph.Box l := ⟨bv, hbl⟩
      have hwf := G.comp_wf (G.toGraph.boxLabel l b)
      simp only [rawCompWF_apply, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
      have hnd_box : (rawBoxEdgeList G.raw l.val bv).Nodup := by
        unfold rawBoxEdgeList
        change ((rawCalleeExits G.raw l.val b.val).map _).Nodup
        rw [G.rawCalleeExits_eq]
        exact hwf.1.1.1.1.1.1.1.1.2.map fun _ _ h =>
          (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
      set fl := (rawBoxEdgeList G.raw l.val bv).filter
        fun e => decide (0 < rawEdgeFlow G.raw w l.val e)
      have hnd_fl : fl.Nodup := hnd_box.filter _
      have hall_eq : ∀ e₁ ∈ fl, ∀ e₂ ∈ fl, e₁ = e₂ := by
        intro e₁ h₁ e₂ h₂
        obtain ⟨h1m, h1p⟩ := List.mem_filter.mp h₁
        obtain ⟨h2m, h2p⟩ := List.mem_filter.mp h₂
        obtain ⟨d₁, hd₁, rfl⟩ := List.mem_map.mp h1m
        obtain ⟨d₂, hd₂, rfl⟩ := List.mem_map.mp h2m
        change d₁ ∈ rawCalleeExits G.raw l.val b.val at hd₁
        change d₂ ∈ rawCalleeExits G.raw l.val b.val at hd₂
        rw [G.rawCalleeExits_eq] at hd₁ hd₂
        let dx₁ : G.toGraph.ExitNode (G.toGraph.boxLabel l b) :=
          ⟨⟨d₁, hwf.1.1.1.1.1.1.1.2 d₁ hd₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₁⟩⟩
        let dx₂ : G.toGraph.ExitNode (G.toGraph.boxLabel l b) :=
          ⟨⟨d₂, hwf.1.1.1.1.1.1.1.2 d₂ hd₂⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₂⟩⟩
        have hp₁ : 0 < G.unpackFlow w l (.callPort b, .retPort b dx₁) := by
          rw [← G.rawEdgeFlow_eq_unpackFlow w l (G.toGraph.boxEdge_mem_flowEdges l b dx₁)]
          exact of_decide_eq_true h1p
        have hp₂ : 0 < G.unpackFlow w l (.callPort b, .retPort b dx₂) := by
          rw [← G.rawEdgeFlow_eq_unpackFlow w l (G.toGraph.boxEdge_mem_flowEdges l b dx₂)]
          exact of_decide_eq_true h2p
        have heq := hd.boxUnique b (G.toGraph.boxEdge_mem_boxEdges l b dx₁)
          (G.toGraph.boxEdge_mem_boxEdges l b dx₂) hp₁ hp₂
        exact congrArg G.edgeToRaw heq
      rcases fl with _ | ⟨a, _ | ⟨c, rest⟩⟩
      · simp
      · simp
      · exfalso
        have hab : a = c :=
          hall_eq a List.mem_cons_self c (List.mem_cons_of_mem a List.mem_cons_self)
        exact (List.nodup_cons.mp hnd_fl).1 (hab ▸ List.mem_cons_self)
    · rw [Bool.or_eq_true, hro, hcv]
      by_cases hde : G.toGraph.currVertex l (G.unpackFlow w l) = G.toGraph.entryVertex l
      · exact .inr ((G.rawCheckCompZero_iff w l).mpr (hd.zero_of_entry hde))
      · exact .inl (congrArg not (decide_eq_false fun h => hde (G.vertToRaw_injective l h)))

theorem rawCheckRecSF_iff (w : List Bool) :
    rawCheckRecSF G.raw w = true ↔ G.toGraph.IsRecSwitchingFlow (G.unpackFlow w) := by
  simp only [rawCheckRecSF, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hcomp, hbox⟩
    have hsf : ∀ l : Fin G.numComps, G.toGraph.IsCompSwitchingFlow l (G.unpackFlow w l) :=
      fun l => (G.rawCheckCompSF_iff w l).mp (hcomp l.val l.isLt)
    refine ⟨hsf, fun l b d hp => ?_⟩
    have hdm : d.1.val ∈ rawCalleeExits G.raw l.val b.val := by
      rw [G.rawCalleeExits_eq]; exact (Finset.mem_filter.mp d.2).2
    have hb := hbox l.val l.isLt b.val (by rw [G.comp_eq_getD l]; exact b.isLt) d.1.val hdm
    have he := G.rawEdgeFlow_eq_unpackFlow w l (G.toGraph.boxEdge_mem_flowEdges l b d)
    simp only [edgeToRaw_apply, vertToRaw_callPort, vertToRaw_retPort] at he
    rw [he] at hb
    have hcal : (rawBoxLabels (G.raw.getD l.val defaultRawComp)).getD b.val 0 =
        (G.toGraph.boxLabel l b).val := by
      rw [G.comp_eq_getD l]
      simp only [toGraph_boxLabel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b.isLt,
        Option.getD_some]
    rcases hb with h0 | hcv
    · omega
    · rw [hcal, G.rawCurrVert_eq_of_isCompSF w _ (hsf _)] at hcv
      exact G.vertToRaw_injective _ hcv
  · rintro ⟨hsf, hbox⟩
    refine ⟨fun lv hlv => (G.rawCheckCompSF_iff w ⟨lv, hlv⟩).mpr (hsf ⟨lv, hlv⟩),
      fun lv hlv bv hbv dv hdv => ?_⟩
    let l : Fin G.numComps := ⟨lv, hlv⟩
    rw [G.comp_eq_getD l] at hbv ⊢
    let b : G.toGraph.Box l := ⟨bv, hbv⟩
    have hdm' : dv ∈ rawExits (G.comp (G.toGraph.boxLabel l b)) :=
      G.rawCalleeExits_eq l b ▸ hdv
    have hwf := G.comp_wf (G.toGraph.boxLabel l b)
    simp only [rawCompWF_apply, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
    let d : G.toGraph.ExitNode (G.toGraph.boxLabel l b) :=
      ⟨⟨dv, hwf.1.1.1.1.1.1.1.2 dv hdm'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdm'⟩⟩
    have he := G.rawEdgeFlow_eq_unpackFlow w l (G.toGraph.boxEdge_mem_flowEdges l b d)
    simp only [edgeToRaw_apply, vertToRaw_callPort, vertToRaw_retPort] at he
    rw [he]
    by_cases h0 : G.unpackFlow w l (.callPort b, .retPort b d) = 0
    · exact .inl h0
    · refine .inr ?_
      have hcal : (rawBoxLabels (G.comp l)).getD bv 0 = (G.toGraph.boxLabel l b).val := by
        simp only [toGraph_boxLabel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbv,
          Option.getD_some]; rfl
      rw [hcal, G.rawCurrVert_eq_of_isCompSF w _ (hsf _), hbox l b d (Nat.pos_of_ne_zero h0)]
      rfl

end RecArrivalGraphInstance

attribute [nolint defsWithUnderscore] defaultRawGlobalEdge defaultRawVert rawCalleeExits
  rawBoxEdgeList rawCompOverflowBound rawMaxFlowBound rawEdgeFlow rawCheckValidFlow
  rawCheckCompZero rawCheckAllZero rawValFlow rawInFlow rawOutFlow rawEntryVert rawCurrVert
  rawCheckCompSF rawCheckRecSF rawSourceSuccs rawCompLueNext rawVertIdx rawCompLueStepIdx
  rawLueOnCycleIdx rawCheckCompLueValid rawIsCompComplete rawIsCompPending rawPendingStepIdx
  rawPendingList rawActiveComp rawPrevPendingComp rawCheckPendingChain rawCheckCompStatus
  rawCompletedAdj rawCallDepAdj rawReachStep rawCheckCompletedAcyclic rawCheckCallDepReachable
  rawCheckRunLike rawCheckComplete rawCheckLassoed rawCheckOverflowing rawCheckCCZero
  rawComputeIncEdge rawComputeDecEdge rawApplyDelta rawCheckJustOverflowing
  rawCheckPostOverflowing rawCheckFinished rawCheckFinishedWitness rawCheckAcceptTarget
  rawAdvFlow rawPrevFlow

end Papers.arxiv_2310_01004
