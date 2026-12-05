module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Chan, Simon C. Benjamin, "Actis: A
   Strictly Local Union-Find Decoder", arXiv:2305.18534, https://arxiv.org/abs/2305.18534, DOI:
   https://doi.org/10.22331/q-2023-11-14-1183. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18534.ALUFCorrectness

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Strictly Local Union-Find State Machine, Proposition 1 (Doppler Effect), and Countdown Safety

Formalization of the Strictly Local Union-Find (SLUF) state machine (**Algorithms 5 and 6**,
`main.tex`, Section 4.1–4.2, L1249–1481), **Proposition 1 (Doppler effect)** (`prop:doppler`,
`main.tex`, L1389–1412) for `merging` together with its exact analogues for `syncing` and
`peeling`, boundary non-activity in `syncing` (`main.tex`, L1379–1383), and the Controller
Countdown Safety & Termination Theorems (`main.tex`, L1346–1352, L1384–1388).

## Main definitions

* `Papers.arxiv_2305_18534.SLUFState` and `Papers.arxiv_2305_18534.slufInit`: complete SLUF
  controller and per-node state (`main.tex`, Section 4.1, L1249–1304).
* `Papers.arxiv_2305_18534.advanceLocalController`: **Algorithm 5**
  (`alg:controller_advance_strictly_local`, L1319–1355).
* `Papers.arxiv_2305_18534.slufStep`: one synchronous SLUF timestep executing **Algorithms 5
  and 6** (`alg:wrappers`, L1430–1481) across the controller and all nodes.
* `Papers.arxiv_2305_18534.controllerSeesBusy` and
  `Papers.arxiv_2305_18534.countdownTrace`: arrival predicate of relayed `busy_signal`s at the
  controller and the resulting Algorithm 5 countdown trajectory.

## Main results

* `Papers.arxiv_2305_18534.causal_predecessor_merging`,
  `Papers.arxiv_2305_18534.causal_predecessor_syncing`, and
  `Papers.arxiv_2305_18534.causal_predecessor_peeling`: every busy node `v` at timestep `t + 1`
  of an arbitrary-duration stage has a busy predecessor `u ∈ {v} ∪ accessibles(v)` at timestep `t`.
* `Papers.arxiv_2305_18534.syncing_boundary_never_active` and
  `Papers.arxiv_2305_18534.syncing_boundary_never_busy`: boundary nodes are never active or busy
  during `syncing` (`main.tex`, L1379–1383).
* `Papers.arxiv_2305_18534.doppler_effect_general`,
  `Papers.arxiv_2305_18534.doppler_effect_merging` (**Proposition 1**, `prop:doppler`),
  `Papers.arxiv_2305_18534.doppler_effect_syncing`, and
  `Papers.arxiv_2305_18534.doppler_effect_peeling`: any `busy_signal` arriving at the controller
  after the initial wait `W` (`span + 1` for `merging`/`peeling`, `span` for `syncing`) is
  strictly preceded by another `busy_signal` `≤ 2` timesteps earlier.
* `Papers.arxiv_2305_18534.controller_countdown_safe` and
  `Papers.arxiv_2305_18534.controller_countdown_terminates`: Algorithm 5's `countdown` never
  hits `0` before all `busy_signal`s have arrived and reaches `0` within `≤ B + W + 2` steps.
-/

public section

namespace Papers.arxiv_2305_18534

section SLUFStateMachine

/-- Complete synchronous state of Strictly Local Union-Find (SLUF) (`main.tex`, Section 4.1,
L1249–1304): controller attributes, per-node staging/signalling attributes, and underlying ALUF
node/edge data. -/
@[ext]
structure SLUFState (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Controller's current stage (`main.tex`, Algorithm 5). -/
  ctrlStage : Stage
  /-- Controller's countdown register (`main.tex`, L1257–1260). -/
  ctrlCountdown : ℕ
  /-- Whether the controller currently receives a `busy_signal` (`main.tex`, L1261–1263). -/
  ctrlBusySignal : Bool
  /-- Sticky flag: whether the controller has received an `active_signal` during the current
  `syncing` stage (`main.tex`, L1264–1267). -/
  ctrlActiveSignal : Bool
  /-- Each node's local stage register (`main.tex`, L1289–1291). -/
  nodeStage : V → Stage
  /-- Each node's local staging countdown register (`main.tex`, L1292–1295). -/
  nodeCountdown : V → ℕ
  /-- Each node's outgoing `busy_signal` bit (`main.tex`, L1296–1299). -/
  busySignal : V → Bool
  /-- Each node's outgoing `active_signal` bit (`main.tex`, L1300–1303). -/
  activeSignal : V → Bool
  /-- Underlying ALUF node/edge data fields (`defect`, `active`, `cid`, `anyon`, `pointer`, `busy`,
  `support`, `correction`). -/
  data : ALUFState V

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Initial SLUF state for syndrome `S` (`main.tex`, Section 4.1, L1260, L1267, L1291, L1295). -/
def slufInit (L : LocalDecodingGraph V) (S : Finset V) : SLUFState V where
  ctrlStage := .growing
  ctrlCountdown := 0
  ctrlBusySignal := false
  ctrlActiveSignal := false
  nodeStage _ := .growing
  nodeCountdown _ := 0
  busySignal _ := false
  activeSignal _ := false
  data := alufInit L.toIndexedDecodingGraph S

/-- Field projections of `slufInit`. -/
@[simp] theorem slufInit_ctrlStage (L : LocalDecodingGraph V) (S : Finset V) :
    (slufInit L S).ctrlStage = .growing := by unfold slufInit; rfl
@[simp] theorem slufInit_ctrlCountdown (L : LocalDecodingGraph V) (S : Finset V) :
    (slufInit L S).ctrlCountdown = 0 := by unfold slufInit; rfl
@[simp] theorem slufInit_ctrlBusySignal (L : LocalDecodingGraph V) (S : Finset V) :
    (slufInit L S).ctrlBusySignal = false := by unfold slufInit; rfl
@[simp] theorem slufInit_ctrlActiveSignal (L : LocalDecodingGraph V) (S : Finset V) :
    (slufInit L S).ctrlActiveSignal = false := by unfold slufInit; rfl
@[simp] theorem slufInit_nodeStage (L : LocalDecodingGraph V) (S : Finset V) (v : V) :
    (slufInit L S).nodeStage v = .growing := by unfold slufInit; rfl
@[simp] theorem slufInit_nodeCountdown (L : LocalDecodingGraph V) (S : Finset V) (v : V) :
    (slufInit L S).nodeCountdown v = 0 := by unfold slufInit; rfl
@[simp] theorem slufInit_busySignal (L : LocalDecodingGraph V) (S : Finset V) (v : V) :
    (slufInit L S).busySignal v = false := by unfold slufInit; rfl
@[simp] theorem slufInit_activeSignal (L : LocalDecodingGraph V) (S : Finset V) (v : V) :
    (slufInit L S).activeSignal v = false := by unfold slufInit; rfl
@[simp] theorem slufInit_data (L : LocalDecodingGraph V) (S : Finset V) :
    (slufInit L S).data = alufInit L.toIndexedDecodingGraph S := by unfold slufInit; rfl

/-- Stage visible to node `v` from its signalee (the controller for `L.rootNode`, or the neighbour
`u` when `L.signalee v = some u`; `main.tex`, L1275–1286, L1467). -/
def signaleeStage (L : LocalDecodingGraph V) (s : SLUFState V) (v : V) : Stage :=
  match L.signalee v with
  | none => s.ctrlStage
  | some u => s.nodeStage u

/-- `signaleeStage` at `L.rootNode` is `s.ctrlStage`. -/
@[simp]
theorem signaleeStage_root (L : LocalDecodingGraph V) (s : SLUFState V) :
    signaleeStage L s L.rootNode = s.ctrlStage := by
  unfold signaleeStage
  rw [L.signalee_root]

/-- `signaleeStage` when `L.signalee v = some u`. -/
theorem signaleeStage_of_some (L : LocalDecodingGraph V) (s : SLUFState V) {v u : V}
    (h : L.signalee v = some u) : signaleeStage L s v = s.nodeStage u := by
  unfold signaleeStage
  rw [h]

/-- `signaleeStage` when `L.signalee v = none` (at the root node). -/
theorem signaleeStage_of_none (L : LocalDecodingGraph V) (s : SLUFState V) {v : V}
    (h : L.signalee v = none) : signaleeStage L s v = s.ctrlStage := by
  unfold signaleeStage
  rw [h]

/-- **Algorithm 5 — AdvanceLocalController** (`main.tex`, `alg:controller_advance_strictly_local`,
L1319–1355): returns the controller's updated `(stage, countdown)` pair. -/
def advanceLocalController (span : ℕ) (stage : Stage) (countdown : ℕ)
    (busySignal activeSignal : Bool) : Stage × ℕ :=
  if countdown = 0 then
    let nextStage :=
      if stage = .syncing then
        if !activeSignal then .burning else .growing
      else stage.next
    let nextCountdown :=
      if nextStage = .merging ∨ nextStage = .peeling then span + 1 else span
    (nextStage, nextCountdown)
  else if busySignal = true ∧ (countdown = 1 ∨ countdown = 2) then
    (stage, 2)
  else
    (stage, countdown - 1)

/-- Unfolding lemma for `advanceLocalController`. -/
theorem advanceLocalController_eq (span : ℕ) (stage : Stage) (countdown : ℕ)
    (busySignal activeSignal : Bool) :
    advanceLocalController span stage countdown busySignal activeSignal =
      if countdown = 0 then
        let nextStage :=
          if stage = .syncing then
            if !activeSignal then .burning else .growing
          else stage.next
        let nextCountdown :=
          if nextStage = .merging ∨ nextStage = .peeling then span + 1 else span
        (nextStage, nextCountdown)
      else if busySignal = true ∧ (countdown = 1 ∨ countdown = 2) then
        (stage, 2)
      else
        (stage, countdown - 1) := by
  unfold advanceLocalController; rfl

/-- Helper predicates recording whether node `v` executes its local stage procedure in the current
SLUF timestep (`main.tex`, Algorithm 6, `alg:wrappers`, L1437–1477). -/
def slufExecutesFixed (s : SLUFState V) (st : Stage) (v : V) : Bool :=
  decide (s.nodeStage v = st ∧ s.nodeCountdown v = 0)

/-- Helper predicate: whether node `v` executes arbitrary-duration stage `st` in the current SLUF
timestep (its local stage equals its signalee's stage; `main.tex`, Algorithm 6, L1467–1470). -/
def slufExecutesArbitrary (L : LocalDecodingGraph V) (s : SLUFState V) (st : Stage) (v : V) :
    Bool :=
  decide (s.nodeStage v = st ∧ s.nodeStage v = signaleeStage L s v)

/-- **Algorithm 6 — AdvanceLocalNode** (`main.tex`, `alg:wrappers`, L1430–1481) composed with
**Algorithm 5 — AdvanceLocalController** (`alg:controller_advance_strictly_local`, L1319–1355):
one synchronous strictly local timestep across the controller and all lattice nodes. -/
noncomputable def slufStep (L : LocalDecodingGraph V) [DecidableRel L.graph.Adj]
    (s : SLUFState V) : SLUFState V :=
  let idg := L.toIndexedDecodingGraph
  let ctrlNext := advanceLocalController L.span s.ctrlStage s.ctrlCountdown
    s.ctrlBusySignal s.ctrlActiveSignal
  let execG := slufExecutesFixed s .growing
  let execM := slufExecutesArbitrary L s .merging
  let execP := slufExecutesFixed s .presyncing
  let execS := slufExecutesArbitrary L s .syncing
  let execB := slufExecutesFixed s .burning
  let execL := slufExecutesArbitrary L s .peeling
  let newNodeBusy (v : V) : Bool :=
    if execM v then (stepMerging idg s.data).busy v
    else if execS v then (stepSyncing idg s.data).busy v
    else if execL v then (stepPeeling idg s.data).busy v
    else false
  let inArbitrary (v : V) : Bool :=
    execM v || execS v || execL v
  let newBusySig (v : V) : Bool :=
    if inArbitrary v then
      newNodeBusy v || decide (∃ w : V, L.signalee w = some v ∧ s.busySignal w = true)
    else false
  let newActiveSig (v : V) : Bool :=
    if execP v then (stepPresyncing idg s.data).active v
    else if execS v then
      decide (∃ w : V, L.signalee w = some v ∧ s.activeSignal w = true)
    else false
  let newCtrlBusy : Bool :=
    if s.ctrlCountdown = 0 then false else newBusySig L.rootNode
  let newCtrlActive : Bool :=
    if s.ctrlCountdown = 0 then false
    else if s.ctrlStage = .syncing then s.ctrlActiveSignal || s.activeSignal L.rootNode
    else false
  let newNodeStage (v : V) : Stage :=
    if (s.nodeStage v).isArbitrary then
      if s.nodeStage v = signaleeStage L s v then s.nodeStage v else signaleeStage L s v
    else
      if s.nodeCountdown v = 0 then (s.nodeStage v).next else s.nodeStage v
  let newNodeCountdown (v : V) : ℕ :=
    if (s.nodeStage v).isArbitrary then
      if s.nodeStage v = signaleeStage L s v then s.nodeCountdown v else L.nodeSpan v
    else
      if s.nodeCountdown v = 0 then 0 else s.nodeCountdown v - 1
  let newData : ALUFState V :=
    { stage := ctrlNext.1
      defect := fun u ↦
        if execL u then
          if peelsLeaf idg s.data u then false
          else
            let flips := (Finset.univ.filter fun v ↦
              execL v = true ∧ peelsLeaf idg s.data v = true ∧
                s.data.defect v = true ∧ peelTarget idg s.data v = some u).card
            xor (s.data.defect u) (decide (flips % 2 = 1))
        else s.data.defect u
      active := fun v ↦
        if execP v then (stepPresyncing idg s.data).active v
        else if execS v then (stepSyncing idg s.data).active v
        else s.data.active v
      cid := fun v ↦
        if execM v then (stepMerging idg s.data).cid v else s.data.cid v
      anyon := fun u ↦
        if execM u then
          let kept := if relaysAnyon idg s.data u then false else s.data.anyon u
          let inc := (Finset.univ.filter fun v ↦
            execM v = true ∧ relaysAnyon idg s.data v = true ∧
              s.data.pointer v = some u).card
          xor kept (decide (inc % 2 = 1))
        else s.data.anyon u
      pointer := fun v ↦
        if execM v then (stepMerging idg s.data).pointer v else s.data.pointer v
      busy := newNodeBusy
      support := fun e ↦
        Sym2.lift ⟨fun u w ↦
          if execG u = true ∨ execG w = true then
            match execG u && s.data.active u, execG w && s.data.active w with
            | true, true => (s.data.support s(u, w)).incHalf.incHalf
            | true, false => (s.data.support s(u, w)).incHalf
            | false, true => (s.data.support s(u, w)).incHalf
            | false, false => s.data.support s(u, w)
          else if execB u = true ∨ execB w = true then
            if s.data.support s(u, w) = .full ∧ s.data.pointer u ≠ some w ∧
                s.data.pointer w ≠ some u then .zero
            else s.data.support s(u, w)
          else if (execL u = true ∧ peelsLeaf idg s.data u = true ∧
              peelTarget idg s.data u = some w) ∨
              (execL w = true ∧ peelsLeaf idg s.data w = true ∧
              peelTarget idg s.data w = some u) then .zero
          else s.data.support s(u, w),
          fun u w ↦ by
            dsimp only
            rw [Sym2.eq_swap]
            by_cases hg : execG w = true ∨ execG u = true
            · have hg' : execG u = true ∨ execG w = true := hg.symm
              simp only [hg, hg', ↓reduceIte]
              cases execG w && s.data.active w <;> cases execG u && s.data.active u <;> rfl
            · have hg' : ¬ (execG u = true ∨ execG w = true) := fun h ↦ hg h.symm
              simp only [hg, hg', ↓reduceIte]
              by_cases hb : execB w = true ∨ execB u = true
              · have hb' : execB u = true ∨ execB w = true := hb.symm
                simp only [hb, hb', ↓reduceIte]
                by_cases hcond : s.data.support s(w, u) = .full ∧
                    s.data.pointer w ≠ some u ∧ s.data.pointer u ≠ some w
                · simp [hcond]
                · have hcond' : ¬ (s.data.support s(w, u) = .full ∧
                      s.data.pointer u ≠ some w ∧ s.data.pointer w ≠ some u) :=
                    fun h ↦ hcond ⟨h.1, h.2.2, h.2.1⟩
                  simp [hcond, hcond']
              · have hb' : ¬ (execB u = true ∨ execB w = true) := fun h ↦ hb h.symm
                simp only [hb, hb', ↓reduceIte]
                by_cases hl : (execL w = true ∧ peelsLeaf idg s.data w = true ∧
                      peelTarget idg s.data w = some u) ∨
                    (execL u = true ∧ peelsLeaf idg s.data u = true ∧
                      peelTarget idg s.data u = some w)
                · simp [hl, hl.symm]
                · have hl' : ¬ ((execL u = true ∧ peelsLeaf idg s.data u = true ∧
                        peelTarget idg s.data u = some w) ∨
                      (execL w = true ∧ peelsLeaf idg s.data w = true ∧
                        peelTarget idg s.data w = some u)) :=
                    fun h ↦ hl h.symm
                  simp [hl, hl']⟩ e
      correction :=
        s.data.correction ∪
          ((Finset.univ.filter fun v ↦
            execL v = true ∧ peelsLeaf idg s.data v = true ∧ s.data.defect v = true).biUnion
            fun v ↦ match peelTarget idg s.data v with | some u => {s(v, u)} | none => ∅) }
  { ctrlStage := ctrlNext.1
    ctrlCountdown := ctrlNext.2
    ctrlBusySignal := newCtrlBusy
    ctrlActiveSignal := newCtrlActive
    nodeStage := newNodeStage
    nodeCountdown := newNodeCountdown
    busySignal := newBusySig
    activeSignal := newActiveSig
    data := newData }

/-- Projection equations for `slufStep`'s controller fields. -/
theorem slufStep_ctrl (L : LocalDecodingGraph V) [DecidableRel L.graph.Adj] (s : SLUFState V) :
    (slufStep L s).ctrlStage =
      (advanceLocalController L.span s.ctrlStage s.ctrlCountdown
        s.ctrlBusySignal s.ctrlActiveSignal).1 ∧
    (slufStep L s).ctrlCountdown =
      (advanceLocalController L.span s.ctrlStage s.ctrlCountdown
        s.ctrlBusySignal s.ctrlActiveSignal).2 := by
  unfold slufStep; exact ⟨rfl, rfl⟩

/-- Projection equations for `slufStep`'s per-node staging fields. -/
theorem slufStep_nodeStaging (L : LocalDecodingGraph V) [DecidableRel L.graph.Adj]
    (s : SLUFState V) (v : V) :
    (slufStep L s).nodeStage v =
      (if (s.nodeStage v).isArbitrary then
        if s.nodeStage v = signaleeStage L s v then s.nodeStage v else signaleeStage L s v
      else if s.nodeCountdown v = 0 then (s.nodeStage v).next else s.nodeStage v) ∧
    (slufStep L s).nodeCountdown v =
      (if (s.nodeStage v).isArbitrary then
        if s.nodeStage v = signaleeStage L s v then s.nodeCountdown v else L.nodeSpan v
      else if s.nodeCountdown v = 0 then 0 else s.nodeCountdown v - 1) := by
  unfold slufStep; exact ⟨rfl, rfl⟩

/-- When all nodes execute the same fixed-duration stage `st ∈ {.growing, .presyncing, .burning}`
with `nodeCountdown = 0` and `ctrlCountdown = 0`, `slufStep` executes the exact ALUF procedure
`stepGrowing` / `stepPresyncing` / `stepBurning` on `s.data`. -/
theorem slufStep_data_fixed_lockstep (L : LocalDecodingGraph V) [DecidableRel L.graph.Adj]
    {s : SLUFState V} {st : Stage}
    (hst : st = .growing ∨ st = .presyncing ∨ st = .burning)
    (hnodes : ∀ v : V, s.nodeStage v = st ∧ s.nodeCountdown v = 0) :
    let d' := (slufStep L s).data
    match st with
    | .growing =>
      let ref := stepGrowing s.data
      d'.defect = ref.defect ∧ d'.active = ref.active ∧ d'.cid = ref.cid ∧
      d'.anyon = ref.anyon ∧ d'.pointer = ref.pointer ∧ d'.support = ref.support ∧
      d'.correction = ref.correction
    | .presyncing =>
      let ref := stepPresyncing L.toIndexedDecodingGraph s.data
      d'.defect = ref.defect ∧ d'.active = ref.active ∧ d'.cid = ref.cid ∧
      d'.anyon = ref.anyon ∧ d'.pointer = ref.pointer ∧ d'.support = ref.support ∧
      d'.correction = ref.correction
    | .burning =>
      let ref := stepBurning s.data
      d'.defect = ref.defect ∧ d'.active = s.data.active ∧ d'.cid = ref.cid ∧
      d'.anyon = s.data.anyon ∧ d'.pointer = ref.pointer ∧ d'.support = ref.support ∧
      d'.correction = ref.correction
    | _ => True := by
  rcases hst with rfl | rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext u; unfold slufStep slufExecutesArbitrary; simp [hnodes u, stepGrowing_defect]
    · ext v; unfold slufStep slufExecutesFixed slufExecutesArbitrary
      simp [hnodes v, stepGrowing_active]
    · ext v; unfold slufStep slufExecutesArbitrary; simp [hnodes v, stepGrowing_cid]
    · ext u; unfold slufStep slufExecutesArbitrary; simp [hnodes u, stepGrowing_anyon]
    · ext v; unfold slufStep slufExecutesArbitrary; simp [hnodes v, stepGrowing_pointer]
    · funext e
      induction e using Sym2.ind with
      | _ u w =>
        unfold slufStep
        dsimp only
        rw [stepGrowing_support_mk]
        have hu : slufExecutesFixed s .growing u = true := by
          unfold slufExecutesFixed; simp [hnodes u]
        have hw : slufExecutesFixed s .growing w = true := by
          unfold slufExecutesFixed; simp [hnodes w]
        simp only [Sym2.lift_mk, hu, hw, or_self, ↓reduceIte, Bool.true_and]
        cases s.data.active u <;> cases s.data.active w <;> rfl
    · unfold slufStep slufExecutesArbitrary
      dsimp only
      have hf : (Finset.univ.filter fun v ↦
          decide (s.nodeStage v = Stage.peeling ∧ s.nodeStage v = signaleeStage L s v) = true ∧
            peelsLeaf L.toIndexedDecodingGraph s.data v = true ∧ s.data.defect v = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v _ h; simp [(hnodes v).1] at h
      rw [hf, Finset.biUnion_empty, Finset.union_empty, stepGrowing_correction]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext u; unfold slufStep slufExecutesArbitrary; simp [hnodes u, stepPresyncing_defect]
    · ext v; unfold slufStep slufExecutesFixed slufExecutesArbitrary; simp [hnodes v]
    · ext v; unfold slufStep slufExecutesArbitrary; simp [hnodes v, stepPresyncing_cid]
    · ext u; unfold slufStep slufExecutesArbitrary; simp [hnodes u, stepPresyncing_anyon]
    · ext v; unfold slufStep slufExecutesArbitrary; simp [hnodes v, stepPresyncing_pointer]
    · funext e
      induction e using Sym2.ind with
      | _ u w =>
        unfold slufStep slufExecutesFixed slufExecutesArbitrary
        simp [hnodes u, hnodes w, stepPresyncing_support]
    · unfold slufStep slufExecutesArbitrary
      dsimp only
      have hf : (Finset.univ.filter fun v ↦
          decide (s.nodeStage v = Stage.peeling ∧ s.nodeStage v = signaleeStage L s v) = true ∧
            peelsLeaf L.toIndexedDecodingGraph s.data v = true ∧ s.data.defect v = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v _ h; simp [(hnodes v).1] at h
      rw [hf, Finset.biUnion_empty, Finset.union_empty, stepPresyncing_correction]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext u; unfold slufStep slufExecutesArbitrary; simp [hnodes u, stepBurning_defect]
    · ext v; unfold slufStep slufExecutesFixed slufExecutesArbitrary; simp [hnodes v]
    · ext v; unfold slufStep slufExecutesArbitrary; simp [hnodes v, stepBurning_cid]
    · ext u; unfold slufStep slufExecutesArbitrary; simp [hnodes u]
    · ext v; unfold slufStep slufExecutesArbitrary; simp [hnodes v, stepBurning_pointer]
    · funext e
      induction e using Sym2.ind with
      | _ u w =>
        unfold slufStep slufExecutesFixed
        dsimp only
        rw [stepBurning_support_mk]
        simp [hnodes u, hnodes w]
    · unfold slufStep slufExecutesArbitrary
      dsimp only
      have hf : (Finset.univ.filter fun v ↦
          decide (s.nodeStage v = Stage.peeling ∧ s.nodeStage v = signaleeStage L s v) = true ∧
            peelsLeaf L.toIndexedDecodingGraph s.data v = true ∧ s.data.defect v = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v _ h; simp [(hnodes v).1] at h
      rw [hf, Finset.biUnion_empty, Finset.union_empty, stepBurning_correction]

/-- When all nodes and controller share the same arbitrary-duration stage
`st ∈ {.merging, .syncing, .peeling}`, `slufStep` executes the exact ALUF procedure
`stepMerging` / `stepSyncing` / `stepPeeling` on `s.data`, and updates `busySignal` and
`activeSignal` by 1-hop relaying along `L.signalee`. -/
theorem slufStep_data_arbitrary_lockstep (L : LocalDecodingGraph V) [DecidableRel L.graph.Adj]
    {s : SLUFState V} {st : Stage}
    (hst : st = .merging ∨ st = .syncing ∨ st = .peeling)
    (hctrl : s.ctrlStage = st)
    (hnodes : ∀ v : V, s.nodeStage v = st) :
    let idg := L.toIndexedDecodingGraph
    let d' := (slufStep L s).data
    (match st with
      | .merging =>
        let ref := stepMerging idg s.data
        d'.defect = ref.defect ∧ d'.active = ref.active ∧ d'.cid = ref.cid ∧
        d'.anyon = ref.anyon ∧ d'.pointer = ref.pointer ∧ d'.busy = ref.busy ∧
        d'.support = ref.support ∧ d'.correction = ref.correction
      | .syncing =>
        let ref := stepSyncing idg s.data
        d'.defect = ref.defect ∧ d'.active = ref.active ∧ d'.cid = ref.cid ∧
        d'.anyon = ref.anyon ∧ d'.pointer = ref.pointer ∧ d'.busy = ref.busy ∧
        d'.support = ref.support ∧ d'.correction = ref.correction
      | .peeling =>
        let ref := stepPeeling idg s.data
        d'.defect = ref.defect ∧ d'.active = s.data.active ∧ d'.cid = ref.cid ∧
        d'.anyon = s.data.anyon ∧ d'.pointer = s.data.pointer ∧ d'.busy = ref.busy ∧
        d'.support = ref.support ∧ d'.correction = ref.correction
      | _ => True) ∧
    (∀ v : V, (slufStep L s).busySignal v =
      (d'.busy v || decide (∃ w : V, L.signalee w = some v ∧ s.busySignal w = true))) ∧
    ((s.ctrlCountdown ≠ 0) →
      (slufStep L s).ctrlBusySignal = (slufStep L s).busySignal L.rootNode) := by
  have hsig : ∀ v : V, signaleeStage L s v = st := by
    intro v
    unfold signaleeStage
    cases h : L.signalee v with
    | none => exact hctrl
    | some u => exact hnodes u
  rcases hst with rfl | rfl | rfl
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · ext u; unfold slufStep slufExecutesArbitrary; simp [hnodes u, stepMerging_defect]
    · ext v; unfold slufStep slufExecutesFixed slufExecutesArbitrary
      simp [hnodes v, stepMerging_active]
    · ext v; unfold slufStep slufExecutesArbitrary; simp [hnodes v, hsig v]
    · ext u
      unfold slufStep slufExecutesArbitrary
      dsimp only
      rw [stepMerging_anyon]
      simp [hnodes, hsig]
    · ext v; unfold slufStep slufExecutesArbitrary; simp [hnodes v, hsig v]
    · ext v; unfold slufStep slufExecutesArbitrary; simp [hnodes v, hsig v]
    · funext e
      induction e using Sym2.ind with
      | _ u w =>
        unfold slufStep slufExecutesFixed slufExecutesArbitrary
        simp [hnodes u, hnodes w, stepMerging_support]
    · unfold slufStep slufExecutesArbitrary
      dsimp only
      have hf : (Finset.univ.filter fun v ↦
          decide (s.nodeStage v = Stage.peeling ∧ s.nodeStage v = signaleeStage L s v) = true ∧
            peelsLeaf L.toIndexedDecodingGraph s.data v = true ∧ s.data.defect v = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro v _ h; simp [hnodes v] at h
      rw [hf, Finset.biUnion_empty, Finset.union_empty, stepMerging_correction]
    · intro v; unfold slufStep slufExecutesArbitrary; simp [hnodes v, hsig v]
    · intro hne; unfold slufStep; simp [hne]
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · ext u; unfold slufStep slufExecutesArbitrary; simp [hnodes u, stepSyncing_defect]
    · ext v; unfold slufStep slufExecutesFixed slufExecutesArbitrary; simp [hnodes v, hsig v]
    · ext v; unfold slufStep slufExecutesArbitrary; simp [hnodes v, stepSyncing_cid]
    · ext u; unfold slufStep slufExecutesArbitrary; simp [hnodes u, stepSyncing_anyon]
    · ext v; unfold slufStep slufExecutesArbitrary; simp [hnodes v, stepSyncing_pointer]
    · ext v; unfold slufStep slufExecutesArbitrary; simp [hnodes v, hsig v]
    · funext e
      induction e using Sym2.ind with
      | _ u w =>
        unfold slufStep slufExecutesFixed slufExecutesArbitrary
        simp [hnodes u, hnodes w, stepSyncing_support]
    · unfold slufStep slufExecutesArbitrary
      dsimp only
      have hf : (Finset.univ.filter fun v ↦
          decide (s.nodeStage v = Stage.peeling ∧ s.nodeStage v = signaleeStage L s v) = true ∧
            peelsLeaf L.toIndexedDecodingGraph s.data v = true ∧ s.data.defect v = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro v _ h; simp [hnodes v] at h
      rw [hf, Finset.biUnion_empty, Finset.union_empty, stepSyncing_correction]
    · intro v; unfold slufStep slufExecutesArbitrary; simp [hnodes v, hsig v]
    · intro hne; unfold slufStep; simp [hne]
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · ext u
      unfold slufStep slufExecutesArbitrary
      dsimp only
      rw [stepPeeling_defect]
      simp [hnodes, hsig]
    · ext v; unfold slufStep slufExecutesFixed slufExecutesArbitrary; simp [hnodes v]
    · ext v; unfold slufStep slufExecutesArbitrary; simp [hnodes v, stepPeeling_cid]
    · ext u; unfold slufStep slufExecutesArbitrary; simp [hnodes u]
    · ext v; unfold slufStep slufExecutesArbitrary; simp [hnodes v]
    · ext v; unfold slufStep slufExecutesArbitrary; simp [hnodes v, hsig v]
    · funext e
      induction e using Sym2.ind with
      | _ u w =>
        unfold slufStep slufExecutesFixed slufExecutesArbitrary
        dsimp only
        rw [stepPeeling_support_mk]
        simp [hnodes u, hnodes w, hsig u, hsig w]
    · unfold slufStep slufExecutesArbitrary
      dsimp only
      rw [stepPeeling_correction]
      congr 1
      apply Finset.biUnion_congr _ (fun _ _ ↦ rfl)
      ext x
      simp [hnodes x, hsig x]
    · intro v; unfold slufStep slufExecutesArbitrary; simp [hnodes v, hsig v]
    · intro hne; unfold slufStep; simp [hne]

/-- During staging of a fixed-duration stage `stFixed` (every node either has `nodeStage v =
stFixed` with `nodeCountdown v > 0`, or is still in a quiescent arbitrary stage `stArb`),
`slufStep` preserves all `7` data fields (`defect`, `active`, `cid`, `anyon`, `pointer`,
`support`, `correction`) and sets `busy = false`. -/
theorem slufStep_data_staging_noop (L : LocalDecodingGraph V) [DecidableRel L.graph.Adj]
    {s : SLUFState V} {stArb stFixed : Stage}
    (harb : stArb = .merging ∨ stArb = .syncing ∨ stArb = .peeling)
    (hfix : stFixed = .growing ∨ stFixed = .presyncing ∨ stFixed = .burning ∨ stFixed = .done)
    (hpart : ∀ v : V,
      (s.nodeStage v = stFixed ∧ 0 < s.nodeCountdown v) ∨ s.nodeStage v = stArb)
    (hquiesc :
      match stArb with
      | .merging => ∀ v : V, (stepMerging L.toIndexedDecodingGraph s.data).busy v = false
      | .syncing => ∀ v : V, (stepSyncing L.toIndexedDecodingGraph s.data).busy v = false
      | .peeling => ∀ v : V, (stepPeeling L.toIndexedDecodingGraph s.data).busy v = false
      | _ => True) :
    let d' := (slufStep L s).data
    d'.defect = s.data.defect ∧ d'.active = s.data.active ∧ d'.cid = s.data.cid ∧
    d'.anyon = s.data.anyon ∧ d'.pointer = s.data.pointer ∧ d'.support = s.data.support ∧
    d'.correction = s.data.correction ∧ (∀ v : V, d'.busy v = false) := by
  have hno_fix : ∀ (st : Stage) (v : V), st.isArbitrary = false →
      slufExecutesFixed s st v = false := by
    intro st v hst_f
    unfold slufExecutesFixed
    simp only [decide_eq_false_iff_not, not_and]
    intro hEq hcd0
    rcases hpart v with ⟨_, hpos⟩ | hvs
    · omega
    · rw [hvs] at hEq
      subst hEq
      rcases harb with rfl | rfl | rfl <;> cases hst_f
  have hno_other_arb : ∀ (st : Stage) (v : V), st.isArbitrary = true → st ≠ stArb →
      slufExecutesArbitrary L s st v = false := by
    intro st v hst_a hne
    unfold slufExecutesArbitrary
    simp only [decide_eq_false_iff_not, not_and]
    intro hEq _
    rcases hpart v with ⟨hvf, _⟩ | hvs
    · rw [hvf] at hEq
      subst hEq
      rcases hfix with rfl | rfl | rfl | rfl <;> cases hst_a
    · exact hne (hEq.symm.trans hvs)
  have hG : ∀ v, slufExecutesFixed s .growing v = false := fun v ↦ hno_fix .growing v rfl
  have hP : ∀ v, slufExecutesFixed s .presyncing v = false := fun v ↦ hno_fix .presyncing v rfl
  have hB : ∀ v, slufExecutesFixed s .burning v = false := fun v ↦ hno_fix .burning v rfl
  rcases harb with rfl | rfl | rfl
  · have hS : ∀ v, slufExecutesArbitrary L s .syncing v = false :=
      fun v ↦ hno_other_arb .syncing v rfl (by decide)
    have hL : ∀ v, slufExecutesArbitrary L s .peeling v = false :=
      fun v ↦ hno_other_arb .peeling v rfl (by decide)
    have hrel0 : ∀ v, relaysAnyon L.toIndexedDecodingGraph s.data v = false := by
      intro v; have hb := hquiesc v
      rw [stepMerging_busy, Bool.or_eq_false_iff] at hb; exact hb.1
    have hbln0 : ∀ v, bestLowerNeighbor L.toIndexedDecodingGraph s.data v = none := by
      intro v; have hb := hquiesc v
      rw [stepMerging_busy, Bool.or_eq_false_iff, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at hb; exact hb.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext u; unfold slufStep; simp [hL u]
    · ext v; unfold slufStep; simp [hP v, hS v]
    · ext v; unfold slufStep; simp only [stepMerging_cid, hbln0 v, ite_self]
    · ext u
      unfold slufStep
      dsimp only
      have hf : (Finset.univ.filter fun v ↦
          slufExecutesArbitrary L s .merging v = true ∧
            relaysAnyon L.toIndexedDecodingGraph s.data v = true ∧
            s.data.pointer v = some u) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro v _ h; rw [hrel0 v] at h; cases h.2.1
      rw [hf]
      simp [hrel0 u]
    · ext v; unfold slufStep; simp only [stepMerging_pointer, hbln0 v, ite_self]
    · funext e; induction e using Sym2.ind with | _ u w =>
        unfold slufStep; simp [hG u, hG w, hB u, hB w, hL u, hL w]
    · unfold slufStep
      dsimp only
      have hf : (Finset.univ.filter fun v ↦
          slufExecutesArbitrary L s .peeling v = true ∧
            peelsLeaf L.toIndexedDecodingGraph s.data v = true ∧ s.data.defect v = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro v _ h; rw [hL v] at h; cases h.1
      rw [hf]; simp
    · intro v; unfold slufStep; simp [hquiesc v, hS v, hL v]
  · have hM : ∀ v, slufExecutesArbitrary L s .merging v = false :=
      fun v ↦ hno_other_arb .merging v rfl (by decide)
    have hL : ∀ v, slufExecutesArbitrary L s .peeling v = false :=
      fun v ↦ hno_other_arb .peeling v rfl (by decide)
    have hact_eq : ∀ v,
        (stepSyncing L.toIndexedDecodingGraph s.data).active v = s.data.active v := by
      intro v
      have hb := hquiesc v
      rw [stepSyncing_busy] at hb
      rw [stepSyncing_active]
      cases ha : s.data.active v with
      | true => simp
      | false =>
        simp only [ha, Bool.not_false, Bool.true_and, decide_eq_false_iff_not] at hb
        simp only [Bool.false_or, decide_eq_false_iff_not]; exact hb
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext u; unfold slufStep; simp [hL u]
    · ext v; unfold slufStep; simp [hP v, hact_eq v]
    · ext v; unfold slufStep; simp [hM v]
    · ext u; unfold slufStep; simp [hM u]
    · ext v; unfold slufStep; simp [hM v]
    · funext e; induction e using Sym2.ind with | _ u w =>
        unfold slufStep; simp [hG u, hG w, hB u, hB w, hL u, hL w]
    · unfold slufStep
      dsimp only
      have hf : (Finset.univ.filter fun v ↦
          slufExecutesArbitrary L s .peeling v = true ∧
            peelsLeaf L.toIndexedDecodingGraph s.data v = true ∧ s.data.defect v = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro v _ h; rw [hL v] at h; cases h.1
      rw [hf]; simp
    · intro v; unfold slufStep; simp [hM v, hquiesc v, hL v]
  · have hM : ∀ v, slufExecutesArbitrary L s .merging v = false :=
      fun v ↦ hno_other_arb .merging v rfl (by decide)
    have hS : ∀ v, slufExecutesArbitrary L s .syncing v = false :=
      fun v ↦ hno_other_arb .syncing v rfl (by decide)
    have hpl0 : ∀ v, peelsLeaf L.toIndexedDecodingGraph s.data v = false := by
      intro v; simpa [stepPeeling_busy] using hquiesc v
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext u
      unfold slufStep
      dsimp only
      have hf : (Finset.univ.filter fun v ↦
          slufExecutesArbitrary L s .peeling v = true ∧
            peelsLeaf L.toIndexedDecodingGraph s.data v = true ∧
            s.data.defect v = true ∧
            peelTarget L.toIndexedDecodingGraph s.data v = some u) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro v _ h; rw [hpl0 v] at h; cases h.2.1
      rw [hf]
      simp [hpl0 u]
    · ext v; unfold slufStep; simp [hP v, hS v]
    · ext v; unfold slufStep; simp [hM v]
    · ext u; unfold slufStep; simp [hM u]
    · ext v; unfold slufStep; simp [hM v]
    · funext e; induction e using Sym2.ind with | _ u w =>
        unfold slufStep; simp [hG u, hG w, hB u, hB w, hpl0 u, hpl0 w]
    · unfold slufStep
      dsimp only
      have hf : (Finset.univ.filter fun v ↦
          slufExecutesArbitrary L s .peeling v = true ∧
            peelsLeaf L.toIndexedDecodingGraph s.data v = true ∧ s.data.defect v = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro v _ h; rw [hpl0 v] at h; cases h.2.1
      rw [hf]; simp
    · intro v; unfold slufStep; simp [hM v, hS v, hpl0 v]

/-- Signal updates during lockstep execution of a fixed-duration stage (`growing`, `presyncing`,
or `burning`) with `ctrlCountdown = 0`. -/
theorem slufStep_signals_fixed_lockstep (L : LocalDecodingGraph V) [DecidableRel L.graph.Adj]
    {s : SLUFState V} {st : Stage}
    (hst : st = .growing ∨ st = .presyncing ∨ st = .burning)
    (hcd0 : s.ctrlCountdown = 0)
    (hnodes : ∀ v : V, s.nodeStage v = st ∧ s.nodeCountdown v = 0) :
    (slufStep L s).ctrlBusySignal = false ∧
    (slufStep L s).ctrlActiveSignal = false ∧
    (∀ v : V, (slufStep L s).busySignal v = false) ∧
    (∀ v : V, (slufStep L s).activeSignal v =
      if st = .presyncing then (stepPresyncing L.toIndexedDecodingGraph s.data).active v
      else false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold slufStep; simp [hcd0]
  · unfold slufStep; simp [hcd0]
  · intro v; unfold slufStep slufExecutesArbitrary
    rcases hst with rfl | rfl | rfl <;> simp [(hnodes v).1]
  · intro v; unfold slufStep slufExecutesFixed slufExecutesArbitrary
    rcases hst with rfl | rfl | rfl <;> simp [hnodes v]

/-- Signal updates when all nodes and controller are in `.syncing` (`ctrlCountdown ≠ 0`). -/
theorem slufStep_activeSignal_syncing (L : LocalDecodingGraph V) [DecidableRel L.graph.Adj]
    {s : SLUFState V}
    (hctrl : s.ctrlStage = .syncing) (hcd : s.ctrlCountdown ≠ 0)
    (hnodes : ∀ v : V, s.nodeStage v = .syncing) :
    (slufStep L s).ctrlActiveSignal = (s.ctrlActiveSignal || s.activeSignal L.rootNode) ∧
    (∀ v : V, (slufStep L s).activeSignal v =
      decide (∃ w : V, L.signalee w = some v ∧ s.activeSignal w = true)) := by
  have hsig : ∀ v : V, signaleeStage L s v = .syncing := by
    intro v; unfold signaleeStage
    cases h : L.signalee v with | none => exact hctrl | some u => exact hnodes u
  refine ⟨by unfold slufStep; simp [hcd, hctrl], ?_⟩
  intro v; unfold slufStep slufExecutesFixed slufExecutesArbitrary
  simp [hnodes v, hsig v]

/-- Signal updates on the exit step (`ctrlCountdown = 0`) of an arbitrary-duration stage. -/
theorem slufStep_signals_arbitrary_exit (L : LocalDecodingGraph V) [DecidableRel L.graph.Adj]
    {s : SLUFState V} (hcd0 : s.ctrlCountdown = 0)
    (hbusy : ∀ v : V, (slufStep L s).data.busy v = false)
    (hsig0 : ∀ v : V, s.busySignal v = false) :
    (slufStep L s).ctrlBusySignal = false ∧
    (slufStep L s).ctrlActiveSignal = false ∧
    (∀ v : V, (slufStep L s).busySignal v = false) := by
  refine ⟨by unfold slufStep; simp [hcd0], by unfold slufStep; simp [hcd0], ?_⟩
  intro v
  have hbv := hbusy v
  unfold slufStep at hbv ⊢
  dsimp only at hbv ⊢
  rw [hbv]
  simp [hsig0]

/-- Signal updates during staging of a fixed-duration stage: when all `busySignal`s are `false`
and `data.busy` is `false`, `busySignal` and `ctrlBusySignal` remain `false`. -/
theorem slufStep_signals_staging_false (L : LocalDecodingGraph V) [DecidableRel L.graph.Adj]
    {s : SLUFState V}
    (hbusy : ∀ v : V, (slufStep L s).data.busy v = false)
    (hsig0 : ∀ v : V, s.busySignal v = false) :
    (slufStep L s).ctrlBusySignal = false ∧
    (∀ v : V, (slufStep L s).busySignal v = false) := by
  have hnode : ∀ v : V, (slufStep L s).busySignal v = false := by
    intro v
    have hbv := hbusy v
    unfold slufStep at hbv ⊢
    dsimp only at hbv ⊢
    rw [hbv]
    simp [hsig0]
  refine ⟨?_, hnode⟩
  have hroot := hnode L.rootNode
  unfold slufStep at hroot ⊢
  dsimp only at hroot ⊢
  by_cases h0 : s.ctrlCountdown = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    exact hroot

/-- The `data.stage` field updated by `slufStep` always equals the new `ctrlStage`. -/
theorem slufStep_data_stage (L : LocalDecodingGraph V) [DecidableRel L.graph.Adj]
    (s : SLUFState V) : (slufStep L s).data.stage = (slufStep L s).ctrlStage := by
  unfold slufStep; rfl

/-- During lockstep `.merging` with `ctrlCountdown ≠ 0` and `s.data.stage = .merging`,
`(slufStep L s).data` equals `stepMerging L.toIndexedDecodingGraph s.data` literally across all `9`
`ALUFState` fields. -/
theorem slufStep_data_merging_eq (L : LocalDecodingGraph V) [DecidableRel L.graph.Adj]
    {s : SLUFState V} (hctrl : s.ctrlStage = .merging) (hcd : s.ctrlCountdown ≠ 0)
    (hdstage : s.data.stage = .merging) (hnodes : ∀ v : V, s.nodeStage v = .merging) :
    (slufStep L s).data = stepMerging L.toIndexedDecodingGraph s.data := by
  have hlock := slufStep_data_arbitrary_lockstep L (st := .merging) (Or.inl rfl) hctrl hnodes
  dsimp only at hlock
  have hst : (slufStep L s).data.stage = (stepMerging L.toIndexedDecodingGraph s.data).stage := by
    rw [stepMerging_stage, hdstage, slufStep_data_stage, (slufStep_ctrl L s).1,
      advanceLocalController_eq, hctrl]
    simp only [hcd, ↓reduceIte]
    split_ifs <;> rfl
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, _, _⟩ := hlock
  cases hd1 : (slufStep L s).data
  cases hd2 : stepMerging L.toIndexedDecodingGraph s.data
  rw [hd1, hd2] at hst h1 h2 h3 h4 h5 h6 h7 h8
  dsimp only at hst h1 h2 h3 h4 h5 h6 h7 h8
  subst hst h1 h2 h3 h4 h5 h6 h7 h8
  rfl

end SLUFStateMachine

section CausalPredecessorsAndBoundary

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Causal Predecessor Lemma for `Merging`** (`main.tex`, proof of Proposition 1, L1403–1408):
under `PointerValid`, if node `v` is busy at timestep `t + 1` of `Merging`, then some node
`u ∈ {v} ∪ accessibles(v)` was busy at timestep `t`. -/
theorem causal_predecessor_merging (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    {s : ALUFState V} (hptr : PointerValid idg s.support s.cid s.pointer) {v : V}
    (hv : (stepMerging idg (stepMerging idg s)).busy v = true) :
    ∃ u : V, (u = v ∨ u ∈ accessibles idg s.support v) ∧ (stepMerging idg s).busy u = true := by
  let s' := stepMerging idg s
  rw [stepMerging_busy, Bool.or_eq_true] at hv
  rcases hv with hrel | hbln
  · obtain ⟨hvb, hvcid', hvany'⟩ := (relaysAnyon_eq_true_iff idg s' v).mp hrel
    rw [stepMerging_anyon] at hvany'
    by_cases hinc : (Finset.univ.filter fun u ↦
        relaysAnyon idg s u = true ∧ s.pointer u = some v).card % 2 = 1
    · have hne : (Finset.univ.filter fun u ↦
          relaysAnyon idg s u = true ∧ s.pointer u = some v).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := hne
      obtain ⟨hru, hpu⟩ := (Finset.mem_filter.mp hu).2
      have hadj := (hptr.pointer_spec hpu).1
      have hfull := (hptr.pointer_spec hpu).2.1
      have hu_acc : u ∈ accessibles idg s.support v :=
        (mem_accessibles_iff idg s.support).mpr ⟨hadj.symm, by simpa [Sym2.eq_swap] using hfull⟩
      refine ⟨u, Or.inr hu_acc, ?_⟩
      rw [stepMerging_busy, hru]; rfl
    · have hdec : decide ((Finset.univ.filter fun u ↦
          relaysAnyon idg s u = true ∧ s.pointer u = some v).card % 2 = 1) = false :=
        decide_eq_false hinc
      rw [hdec, Bool.xor_false] at hvany'
      by_cases hrv : relaysAnyon idg s v = true
      · simp [hrv] at hvany'
      · have hrv_f : relaysAnyon idg s v = false := Bool.eq_false_iff.mpr hrv
        simp only [hrv_f, Bool.false_eq_true, ↓reduceIte] at hvany'
        have hvcid0 : s.cid v = idg.nodeId v := by
          by_contra hne
          exact hrv ((relaysAnyon_eq_true_iff idg s v).mpr ⟨hvb, hne, hvany'⟩)
        have hbln_v : (bestLowerNeighbor idg s v).isSome = true := by
          cases hb : bestLowerNeighbor idg s v with
          | some _ => rfl
          | none =>
            have hEq : s'.cid v = s.cid v := by rw [stepMerging_cid, hb]
            exact absurd (hEq.trans hvcid0) hvcid'
        refine ⟨v, Or.inl rfl, ?_⟩
        rw [stepMerging_busy, hbln_v, Bool.or_true]
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hbln
    have hspec := bestLowerNeighbor_spec idg s' hw
    have hw_acc : w ∈ accessibles idg s.support v := by
      simpa [s', stepMerging_support] using hspec.1
    by_cases hwc : s'.cid w < s.cid w
    · have hbln_w : (bestLowerNeighbor idg s w).isSome = true := by
        cases hb : bestLowerNeighbor idg s w with
        | some _ => rfl
        | none =>
          have hEq : s'.cid w = s.cid w := by rw [stepMerging_cid, hb]
          omega
      refine ⟨w, Or.inr hw_acc, ?_⟩
      rw [stepMerging_busy, hbln_w, Bool.or_true]
    · have hw_le : s'.cid w ≤ s.cid w := by
        rw [stepMerging_cid]
        cases hb : bestLowerNeighbor idg s w with
        | none => exact le_rfl
        | some z => exact le_of_lt (bestLowerNeighbor_spec idg s hb).2.1
      have hv_le : s'.cid v ≤ s.cid v := by
        rw [stepMerging_cid]
        cases hb : bestLowerNeighbor idg s v with
        | none => exact le_rfl
        | some z => exact le_of_lt (bestLowerNeighbor_spec idg s hb).2.1
      have hbln_v : (bestLowerNeighbor idg s v).isSome = true := by
        cases hb : bestLowerNeighbor idg s v with
        | some _ => rfl
        | none =>
          have hle := (bestLowerNeighbor_eq_none_iff idg s v).mp hb w hw_acc
          omega
      refine ⟨v, Or.inl rfl, ?_⟩
      rw [stepMerging_busy, hbln_v, Bool.or_true]

/-- **Causal Predecessor Lemma for `Syncing`**: if node `v` is busy at timestep `t + 1` of
`Syncing`, then some accessible neighbour `u ∈ accessibles(v)` was busy at timestep `t`. -/
theorem causal_predecessor_syncing (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    {s : ALUFState V} {v : V}
    (hv : (stepSyncing idg (stepSyncing idg s)).busy v = true) :
    ∃ u : V, u ∈ accessibles idg s.support v ∧ (stepSyncing idg s).busy u = true := by
  rw [stepSyncing_busy, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    stepSyncing_support] at hv
  obtain ⟨hv_f, u, hu_acc, hu_act'⟩ := hv
  have hu_f : s.active u = false := by
    by_contra hne
    have hut : s.active u = true := by
      cases h : s.active u with | false => exact absurd h hne | true => rfl
    have hvt : (stepSyncing idg s).active v = true := by
      rw [stepSyncing_active, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨u, hu_acc, hut⟩
    rw [hv_f] at hvt; cases hvt
  rw [stepSyncing_active, hu_f, Bool.false_or, decide_eq_true_eq] at hu_act'
  refine ⟨u, hu_acc, ?_⟩
  rw [stepSyncing_busy, hu_f]
  simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq]
  exact hu_act'

/-- **Causal Predecessor Lemma for `Peeling`**: if node `v` is busy at timestep `t + 1` of
`Peeling`, then some accessible neighbour `u ∈ accessibles(v)` was busy at timestep `t`. -/
theorem causal_predecessor_peeling (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    {s : ALUFState V} {v : V}
    (hv : (stepPeeling idg (stepPeeling idg s)).busy v = true) :
    ∃ u : V, u ∈ accessibles idg s.support v ∧ (stepPeeling idg s).busy u = true := by
  rw [stepPeeling_busy, peelsLeaf_eq_true_iff, stepPeeling_cid] at hv
  obtain ⟨hv_nr, hv_card'⟩ := hv
  have hsub : accessibles idg (stepPeeling idg s).support v ⊆ accessibles idg s.support v := by
    intro w hw
    rw [mem_accessibles_iff] at hw ⊢
    refine ⟨hw.1, ?_⟩
    have hfull := hw.2
    rw [stepPeeling_support_mk] at hfull
    by_cases hc : (peelsLeaf idg s v = true ∧ peelTarget idg s v = some w) ∨
        (peelsLeaf idg s w = true ∧ peelTarget idg s w = some v)
    · simp [hc] at hfull
    · simpa [hc] using hfull
  have hv_not_peel : peelsLeaf idg s v = false := by
    by_contra hne
    have hvt : peelsLeaf idg s v = true := by
      cases h : peelsLeaf idg s v with | false => exact absurd h hne | true => rfl
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hv_card'
    have hw_mem : w ∈ accessibles idg (stepPeeling idg s).support v := by rw [hw]; simp
    have hw_old : w ∈ accessibles idg s.support v := hsub hw_mem
    have hv_card0 := ((peelsLeaf_eq_true_iff idg s v).mp hvt).2
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hv_card0
    have hwz : w = z := by rw [hz, Finset.mem_singleton] at hw_old; exact hw_old
    have hpt : peelTarget idg s v = some w := (peelTarget_eq_some_iff idg s).mpr (hwz ▸ hz)
    have hfull := ((mem_accessibles_iff idg _).mp hw_mem).2
    rw [stepPeeling_support_mk] at hfull
    simp [hvt, hpt] at hfull
  have hv_card_gt : 1 < (accessibles idg s.support v).card := by
    have hle := Finset.card_le_card hsub
    have hne1 : (accessibles idg s.support v).card ≠ 1 := fun h1 ↦ by
      have ht : peelsLeaf idg s v = true := (peelsLeaf_eq_true_iff idg s v).mpr ⟨hv_nr, h1⟩
      rw [hv_not_peel] at ht; cases ht
    omega
  have hssub : accessibles idg (stepPeeling idg s).support v ⊂ accessibles idg s.support v :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ by rw [hEq] at hv_card'; omega⟩
  obtain ⟨u, hu_old, hu_not_new⟩ := Finset.exists_of_ssubset hssub
  obtain ⟨hvu, hfull0⟩ := (mem_accessibles_iff idg s.support).mp hu_old
  have hnot_full' : (stepPeeling idg s).support s(v, u) ≠ .full := fun hf ↦
    hu_not_new ((mem_accessibles_iff idg _).mpr ⟨hvu, hf⟩)
  rw [stepPeeling_support_mk] at hnot_full'
  have hcond : (peelsLeaf idg s v = true ∧ peelTarget idg s v = some u) ∨
      (peelsLeaf idg s u = true ∧ peelTarget idg s u = some v) := by
    by_contra hnc
    exact hnot_full' (by simpa [hnc] using hfull0)
  rcases hcond with ⟨hvt, _⟩ | ⟨hut, _⟩
  · rw [hv_not_peel] at hvt; cases hvt
  · exact ⟨u, hu_old, by rw [stepPeeling_busy]; exact hut⟩

/-- **Boundary Non-Activity in `Syncing`** (`main.tex`, Section 4.2, L1379–1383):
starting from a quiescent `Merging` state under `PointerValid` and `AnyonParityValid`, no boundary
node is ever active during `Syncing`. -/
theorem syncing_boundary_never_active (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    {S : Finset V} {s : ALUFState V}
    (hptr : PointerValid idg s.support s.cid s.pointer)
    (hpar : AnyonParityValid idg S s)
    (hquiesc : ∀ v : V, (stepMerging idg s).busy v = false) :
    ∀ (t : ℕ) (b : V), b ∈ idg.boundary →
      ((stepSyncing idg)^[t] (stepPresyncing idg s)).active b = false := by
  have hm := merging_quiescent_correct idg hptr hpar hquiesc
  intro t b hb
  by_contra hne
  have hbt : ((stepSyncing idg)^[t] (stepPresyncing idg s)).active b = true := by
    cases h : ((stepSyncing idg)^[t] (stepPresyncing idg s)).active b with
    | false => exact absurd h hne | true => rfl
  obtain ⟨r, hr_pre, hrb, _⟩ := (stepSyncing_active_iff idg (stepPresyncing idg s) t b).mp hbt
  rw [stepPresyncing_support] at hrb
  rw [stepPresyncing_active] at hr_pre
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr_pre
  obtain ⟨r₀, hrr₀, hr₀cid, hr₀min, _⟩ := hm.2.2 r
  have hr_eq : r = r₀ := by
    apply idg.nodeId_injective
    rw [← hr_pre.1.2, ← hr₀cid]
    exact hm.1 r r₀ hrr₀
  subst hr_eq
  have hle := hr₀min b hrb
  have hlt := idg.boundary_lt_bulk (idg.mem_boundary_iff.mp hb) hr_pre.1.1
  omega

/-- **Boundary Non-Busyness in `Syncing`** (`main.tex`, Section 4.2, L1379–1383):
starting from a quiescent `Merging` state, no boundary node is ever busy during `Syncing`. -/
theorem syncing_boundary_never_busy (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    {S : Finset V} {s : ALUFState V}
    (hptr : PointerValid idg s.support s.cid s.pointer)
    (hpar : AnyonParityValid idg S s)
    (hquiesc : ∀ v : V, (stepMerging idg s).busy v = false) :
    ∀ (t : ℕ) (b : V), b ∈ idg.boundary →
      (stepSyncing idg ((stepSyncing idg)^[t] (stepPresyncing idg s))).busy b = false := by
  intro t b hb
  have hnext := syncing_boundary_never_active idg hptr hpar hquiesc (t + 1) b hb
  rw [Function.iterate_succ_apply', stepSyncing_active, Bool.or_eq_false_iff] at hnext
  rw [stepSyncing_busy, hnext.2, Bool.and_false]

end CausalPredecessorsAndBoundary

section DopplerAndCountdownSafety

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Arrival predicate of relayed `busy_signal`s at the controller (`main.tex`, Section 4.2,
L1390–1412): a `busy_signal` emitted by node `v` at arbitrary-stage timestep `t ≥ 1` reaches the
controller at timestep `T = t + L.hop v`. -/
def controllerSeesBusy (L : LocalDecodingGraph V) (busyAt : ℕ → V → Bool) (T : ℕ) : Prop :=
  ∃ t : ℕ, ∃ v : V, 1 ≤ t ∧ busyAt t v = true ∧ t + L.hop v = T

/-- Characterization of `controllerSeesBusy` by witness time and node. -/
theorem controllerSeesBusy_iff (L : LocalDecodingGraph V) (busyAt : ℕ → V → Bool) (T : ℕ) :
    controllerSeesBusy L busyAt T ↔
      ∃ t : ℕ, ∃ v : V, 1 ≤ t ∧ busyAt t v = true ∧ t + L.hop v = T := by
  unfold controllerSeesBusy; rfl

/-- **General Doppler Effect Theorem**: for any arbitrary-duration stage busyness schedule
`busyAt : ℕ → V → Bool` satisfying:
1. every timestep-1 busy signal arrives by `W` (`∀ v, busyAt 1 v = true → 1 + L.hop v ≤ W`), and
2. every busy node `v` at timestep `t + 1` (`t ≥ 1`) has a busy causal predecessor `u` at
   timestep `t` with `u = v ∨ L.graph.Adj v u`,

every `busy_signal` received by the controller at time `T > W` is strictly preceded by another
`busy_signal` received at time `T'` with `T' < T` and `T - T' ≤ 2`. -/
theorem doppler_effect_general (L : LocalDecodingGraph V) (busyAt : ℕ → V → Bool) (W : ℕ)
    (hfirst : ∀ v : V, busyAt 1 v = true → 1 + L.hop v ≤ W)
    (hcausal : ∀ t ≥ 1, ∀ v : V, busyAt (t + 1) v = true →
      ∃ u : V, (u = v ∨ L.graph.Adj v u) ∧ busyAt t u = true)
    {T : ℕ} (hT : W < T) (hsee : controllerSeesBusy L busyAt T) :
    ∃ T' : ℕ, 1 ≤ T' ∧ T' < T ∧ T - T' ≤ 2 ∧ controllerSeesBusy L busyAt T' := by
  classical
  obtain ⟨t, v, ht1, hvbusy, hTeq⟩ := hsee
  -- Build a causal chain `f : Fin t → V` backwards from `(t, v)` down to `(1, f 0)`.
  have hchain : ∀ (k : ℕ) (w : V), busyAt (k + 1) w = true →
      ∃ f : Fin (k + 1) → V,
        f ⟨k, Nat.lt_succ_self k⟩ = w ∧
        (∀ i : Fin (k + 1), busyAt (i.val + 1) (f i) = true) ∧
        (∀ i : Fin k, f i.castSucc = f i.succ ∨ L.graph.Adj (f i.succ) (f i.castSucc)) := by
    intro k
    induction k with
    | zero =>
      intro w hw
      exact ⟨fun _ ↦ w, rfl, fun i ↦ by simpa [Fin.eq_zero i] using hw, fun i ↦ i.elim0⟩
    | succ k ih =>
      intro w hw
      obtain ⟨u, huv, hubusy⟩ := hcausal (k + 1) (by omega) w hw
      obtain ⟨f, hfend, hfbusy, hfstep⟩ := ih u hubusy
      let f' : Fin (k + 2) → V := fun i ↦ if h : i.val < k + 1 then f ⟨i.val, h⟩ else w
      refine ⟨f', ?_, ?_, ?_⟩
      · simp [f']
      · intro i
        dsimp only [f']
        split_ifs with hlt
        · exact hfbusy ⟨i.val, hlt⟩
        · have hi_eq : i.val = k + 1 := by omega
          rw [hi_eq]; exact hw
      · intro i
        dsimp only [f']
        have hi_lt : i.val < k + 1 := i.isLt
        simp only [Fin.val_castSucc, Fin.val_succ, hi_lt, ↓reduceDIte]
        split_ifs with hs_lt
        · have hi_k : i.val < k := by omega
          exact hfstep ⟨i.val, hi_k⟩
        · have hi_eq : i.val = k := by omega
          have hfin_eq : (⟨i.val, hi_lt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi_eq
          rw [hfin_eq, hfend]
          exact huv
  cases t with
  | zero => omega
  | succ k =>
    obtain ⟨f, hfend, hfbusy, hfstep⟩ := hchain k v hvbusy
    let A : Fin (k + 1) → ℕ := fun i ↦ (i.val + 1) + L.hop (f i)
    have hA0 : A ⟨0, Nat.zero_lt_succ k⟩ < T := by
      have h1 := hfirst (f ⟨0, Nat.zero_lt_succ k⟩) (hfbusy ⟨0, Nat.zero_lt_succ k⟩)
      dsimp only [A]; omega
    have hAend : A ⟨k, Nat.lt_succ_self k⟩ = T := by
      dsimp only [A]; rw [hfend]; exact hTeq
    have hAstep : ∀ i : Fin k, A i.succ ≤ A i.castSucc + 2 := by
      intro i
      dsimp only [A]
      simp only [Fin.val_succ, Fin.val_castSucc]
      rcases hfstep i with hEq | hadj
      · rw [← hEq]; omega
      · have hlip := L.hop_adj_le hadj.symm
        omega
    let below : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ A i < T
    have hne : below.Nonempty :=
      ⟨⟨0, Nat.zero_lt_succ k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA0⟩⟩
    let j := below.max' hne
    have hj_mem : j ∈ below := Finset.max'_mem below hne
    have hj_lt_T : A j < T := (Finset.mem_filter.mp hj_mem).2
    have hj_ne_end : j.val < k := by
      have hj_lt : j.val < k + 1 := j.isLt
      by_contra hge
      have hval : j.val = k := by omega
      have hEq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hval
      rw [hEq, hAend] at hj_lt_T
      exact lt_irrefl T hj_lt_T
    let j' : Fin k := ⟨j.val, hj_ne_end⟩
    have hj_eq : j'.castSucc = j := Fin.ext rfl
    have hj_succ_ge : T ≤ A j'.succ := by
      by_contra hlt
      push Not at hlt
      have hmem : j'.succ ∈ below := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hle := Finset.le_max' below j'.succ hmem
      have hval : j'.succ.val ≤ j.val := hle
      dsimp only [j', Fin.succ] at hval
      omega
    have hstep_j := hAstep j'
    rw [hj_eq] at hstep_j
    refine ⟨A j, ?_, hj_lt_T, by omega, j.val + 1, f j, by omega, hfbusy j, rfl⟩
    dsimp only [A]; omega

/-- **Proposition 1 (Doppler Effect for `Merging`)** (`main.tex`, `prop:doppler`, L1389–1412):
for any `busy_signal` received by the controller after `span + 1` timesteps in `merging`, another
`busy_signal` must have been received strictly earlier and at most `2` timesteps earlier. -/
theorem doppler_effect_merging (L : LocalDecodingGraph V) [DecidableRel L.graph.Adj]
    {s : ALUFState V} (hptr : PointerValid L.toIndexedDecodingGraph s.support s.cid s.pointer)
    {T : ℕ} (hT : L.span + 1 < T)
    (hsee : controllerSeesBusy L
      (fun t v ↦ match t with
        | 0 => false
        | k + 1 => (stepMerging L.toIndexedDecodingGraph
            ((stepMerging L.toIndexedDecodingGraph)^[k] s)).busy v) T) :
    ∃ T' : ℕ, 1 ≤ T' ∧ T' < T ∧ T - T' ≤ 2 ∧
      controllerSeesBusy L
        (fun t v ↦ match t with
          | 0 => false
          | k + 1 => (stepMerging L.toIndexedDecodingGraph
              ((stepMerging L.toIndexedDecodingGraph)^[k] s)).busy v) T' := by
  let idg := L.toIndexedDecodingGraph
  have hptr_iter : ∀ k, PointerValid idg ((stepMerging idg)^[k] s).support
      ((stepMerging idg)^[k] s).cid ((stepMerging idg)^[k] s).pointer := by
    intro k; induction k with
    | zero => exact hptr
    | succ k ih => rw [Function.iterate_succ_apply']; exact pointerValid_stepMerging ih
  apply doppler_effect_general L _ (L.span + 1)
  · intro v _; have := L.hop_le_span v; omega
  · intro t ht v hv
    cases t with
    | zero => omega
    | succ k =>
      dsimp only at hv
      rw [Function.iterate_succ_apply'] at hv
      obtain ⟨u, huv, hub⟩ := causal_predecessor_merging idg (hptr_iter k) hv
      refine ⟨u, ?_, hub⟩
      rcases huv with rfl | hu_acc
      · exact Or.inl rfl
      · exact Or.inr ((mem_accessibles_iff idg _).mp hu_acc).1
  · exact hT
  · exact hsee

/-- **Doppler Effect for `Syncing`** (`main.tex`, Section 4.2, L1379–1388):
whenever all furthest nodes (`hop v = span`) are boundary nodes, any `busy_signal` received by
the controller after `span` timesteps in `syncing` is strictly preceded by another `busy_signal`
at most `2` timesteps earlier. -/
theorem doppler_effect_syncing (L : LocalDecodingGraph V) [DecidableRel L.graph.Adj]
    (hfurthest : ∀ v : V, L.hop v = L.span → v ∈ L.boundary)
    {S : Finset V} {s : ALUFState V}
    (hptr : PointerValid L.toIndexedDecodingGraph s.support s.cid s.pointer)
    (hpar : AnyonParityValid L.toIndexedDecodingGraph S s)
    (hquiesc : ∀ v : V, (stepMerging L.toIndexedDecodingGraph s).busy v = false)
    {T : ℕ} (hT : L.span < T)
    (hsee : controllerSeesBusy L
      (fun t v ↦ match t with
        | 0 => false
        | k + 1 => (stepSyncing L.toIndexedDecodingGraph
            ((stepSyncing L.toIndexedDecodingGraph)^[k]
              (stepPresyncing L.toIndexedDecodingGraph s))).busy v) T) :
    ∃ T' : ℕ, 1 ≤ T' ∧ T' < T ∧ T - T' ≤ 2 ∧
      controllerSeesBusy L
        (fun t v ↦ match t with
          | 0 => false
          | k + 1 => (stepSyncing L.toIndexedDecodingGraph
              ((stepSyncing L.toIndexedDecodingGraph)^[k]
                (stepPresyncing L.toIndexedDecodingGraph s))).busy v) T' := by
  let idg := L.toIndexedDecodingGraph
  apply doppler_effect_general L _ L.span
  · intro v hv
    have hle := L.hop_le_span v
    have hne : L.hop v ≠ L.span := by
      intro hEq
      have hnb := syncing_boundary_never_busy idg hptr hpar hquiesc 0 v (hfurthest v hEq)
      rw [Function.iterate_zero_apply] at hnb
      dsimp only at hv
      rw [Function.iterate_zero_apply] at hv
      rw [hnb] at hv; cases hv
    omega
  · intro t ht v hv
    cases t with
    | zero => omega
    | succ k =>
      dsimp only at hv
      rw [Function.iterate_succ_apply'] at hv
      obtain ⟨u, hu_acc, hub⟩ := causal_predecessor_syncing idg hv
      exact ⟨u, Or.inr ((mem_accessibles_iff idg _).mp hu_acc).1, hub⟩
  · exact hT
  · exact hsee

/-- **Doppler Effect for `Peeling`** (`main.tex`, Section 4.2, L1384–1388):
for any `busy_signal` received by the controller after `span + 1` timesteps in `peeling`, another
`busy_signal` must have been received strictly earlier and at most `2` timesteps earlier. -/
theorem doppler_effect_peeling (L : LocalDecodingGraph V) [DecidableRel L.graph.Adj]
    (s : ALUFState V) {T : ℕ} (hT : L.span + 1 < T)
    (hsee : controllerSeesBusy L
      (fun t v ↦ match t with
        | 0 => false
        | k + 1 => (stepPeeling L.toIndexedDecodingGraph
            ((stepPeeling L.toIndexedDecodingGraph)^[k] s)).busy v) T) :
    ∃ T' : ℕ, 1 ≤ T' ∧ T' < T ∧ T - T' ≤ 2 ∧
      controllerSeesBusy L
        (fun t v ↦ match t with
          | 0 => false
          | k + 1 => (stepPeeling L.toIndexedDecodingGraph
              ((stepPeeling L.toIndexedDecodingGraph)^[k] s)).busy v) T' := by
  let idg := L.toIndexedDecodingGraph
  apply doppler_effect_general L _ (L.span + 1)
  · intro v _; have := L.hop_le_span v; omega
  · intro t ht v hv
    cases t with
    | zero => omega
    | succ k =>
      dsimp only at hv
      rw [Function.iterate_succ_apply'] at hv
      obtain ⟨u, hu_acc, hub⟩ := causal_predecessor_peeling idg hv
      exact ⟨u, Or.inr ((mem_accessibles_iff idg _).mp hu_acc).1, hub⟩
  · exact hT
  · exact hsee

/-- Pure Algorithm 5 countdown trajectory starting at `W` during an arbitrary-duration stage,
given the boolean arrival stream `sig : ℕ → Bool` (where `sig T` is the `busy_signal` seen by the
controller at timestep `T ≥ 1`, i.e., starting from `countdownTrace W sig 0 = W`). -/
def countdownTrace (W : ℕ) (sig : ℕ → Bool) : ℕ → ℕ
  | 0 => W
  | k + 1 =>
    let c := countdownTrace W sig k
    if c = 0 then 0
    else if sig (k + 1) = true ∧ (c = 1 ∨ c = 2) then 2
    else c - 1

/-- Initial value of `countdownTrace`. -/
@[simp]
theorem countdownTrace_zero (W : ℕ) (sig : ℕ → Bool) : countdownTrace W sig 0 = W := by
  unfold countdownTrace; rfl

/-- One-step recurrence for `countdownTrace`. -/
theorem countdownTrace_succ (W : ℕ) (sig : ℕ → Bool) (k : ℕ) :
    countdownTrace W sig (k + 1) =
      let c := countdownTrace W sig k
      if c = 0 then 0
      else if sig (k + 1) = true ∧ (c = 1 ∨ c = 2) then 2
      else c - 1 := by
  rw [countdownTrace]

/-- Lower bound: `countdownTrace W sig` drops by at most `1` per timestep before hitting `0`. -/
private theorem countdownTrace_step_ge (W : ℕ) (sig : ℕ → Bool) (k : ℕ) :
    countdownTrace W sig k - 1 ≤ countdownTrace W sig (k + 1) := by
  rw [countdownTrace]
  split_ifs <;> omega

/-- **Controller Countdown Safety Theorem** (`main.tex`, Section 4.2, L1346–1352, L1384–1388):
for any arrival stream `sig : ℕ → Bool` obeying the Doppler property with initial wait `W`
(every arrival `sig T = true` at `T > W` is preceded by an arrival `sig T' = true` with
`1 ≤ T' < T` and `T - T' ≤ 2`), the Algorithm 5 countdown never reaches `0` before or at any
arriving `busy_signal`: whenever `sig T = true` (`T ≥ 1`), both `countdownTrace W sig (T - 1) ≥ 1`
and `countdownTrace W sig T ≥ 2`. -/
theorem controller_countdown_safe (W : ℕ) (sig : ℕ → Bool)
    (hdoppler : ∀ T > W, sig T = true →
      ∃ T' : ℕ, 1 ≤ T' ∧ T' < T ∧ T - T' ≤ 2 ∧ sig T' = true) :
    ∀ T ≥ 1, sig T = true →
      1 ≤ countdownTrace W sig (T - 1) ∧ 2 ≤ countdownTrace W sig T := by
  intro T
  induction T using Nat.strong_induction_on with
  | ind T ih =>
    intro hT1 hsig
    have hprev_pos : 1 ≤ countdownTrace W sig (T - 1) := by
      by_cases hle : T ≤ W
      · have hlin : ∀ m ≤ W, W - m ≤ countdownTrace W sig m := by
          intro m _
          induction m with
          | zero => simp [countdownTrace]
          | succ m ihm =>
            have h1 := countdownTrace_step_ge W sig m
            have h2 := ihm (by omega)
            omega
        have := hlin (T - 1) (by omega)
        omega
      · obtain ⟨T', hT'1, hT'lt, hgap, hsig'⟩ := hdoppler T (by omega) hsig
        have hcd' := (ih T' hT'lt hT'1 hsig').2
        have hcases : T - 1 = T' ∨ T - 1 = T' + 1 := by omega
        rcases hcases with h1 | h2
        · rw [h1]; omega
        · rw [h2]
          have hstep := countdownTrace_step_ge W sig T'
          omega
    refine ⟨hprev_pos, ?_⟩
    have hTeq : T = (T - 1) + 1 := by omega
    conv_rhs => rw [hTeq, countdownTrace]
    rw [← hTeq]
    split_ifs with h0 hreset
    · omega
    · exact le_rfl
    · have hne12 : ¬ (countdownTrace W sig (T - 1) = 1 ∨ countdownTrace W sig (T - 1) = 2) :=
        fun h ↦ hreset ⟨hsig, h⟩
      omega

/-- **Controller Countdown Termination Theorem**: if no `busy_signal` arrives after timestep `Tmax`
(`∀ T > Tmax, sig T = false`), then `countdownTrace W sig` reaches `0` at some timestep
`T_exit ≤ max W Tmax + 2` (and in particular `T_exit ≤ Tmax + W + 2`). -/
theorem controller_countdown_terminates (W : ℕ) (sig : ℕ → Bool) (Tmax : ℕ)
    (hquiet : ∀ T > Tmax, sig T = false) :
    ∃ T_exit ≤ Tmax + max W 2,
      countdownTrace W sig T_exit = 0 ∧
      ∀ k < T_exit, 0 < countdownTrace W sig k := by
  have hle_max : ∀ k : ℕ, countdownTrace W sig k ≤ max W 2 := by
    intro k
    induction k with
    | zero => simp [countdownTrace]
    | succ k ih =>
      rw [countdownTrace]
      split_ifs <;> omega
  have hdrop : ∀ j : ℕ, countdownTrace W sig (Tmax + j) ≤ countdownTrace W sig Tmax - j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show Tmax + (j + 1) = (Tmax + j) + 1 by omega, countdownTrace]
      have hsf : sig (Tmax + j + 1) = false := hquiet (Tmax + j + 1) (by omega)
      simp only [hsf, Bool.false_eq_true, false_and, ↓reduceIte]
      split_ifs <;> omega
  have hex : ∃ T : ℕ, countdownTrace W sig T = 0 := by
    refine ⟨Tmax + max W 2, ?_⟩
    have h1 := hdrop (max W 2)
    have h2 := hle_max Tmax
    omega
  classical
  let T_exit := Nat.find hex
  refine ⟨T_exit, ?_, Nat.find_spec hex, fun k hk ↦ Nat.pos_of_ne_zero (Nat.find_min hex hk)⟩
  exact Nat.find_min' hex (by
    have h1 := hdrop (max W 2)
    have h2 := hle_max Tmax
    omega)

end DopplerAndCountdownSafety

end Papers.arxiv_2305_18534
