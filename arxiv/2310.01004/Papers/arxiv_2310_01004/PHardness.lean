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

public import CslibFrontier.Computability.Complexity.Problems.MonotoneCircuitValue.Completeness
public import Papers.arxiv_2310_01004.Encoding

import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Section 3: P-Hardness of 2-Exit Recursive Arrival (`thm:loc:2ex-phard`)

This module formalizes Section 3 (`local-rec-arrival.tex`, lines 87–139) of Thomas Webster,
*The Recursive Arrival Problem* (`arXiv:2310.01004`):

* Explicit logspace reduction `mcvpToRecArrival` from `Cslib.Complexity.MonotoneCircuitValue`
  (Goldschlager, 1977) to `TwoExitRecursiveArrival` (and `RecursiveArrival`), translating each input
  bit and monotone constant gate to a constant 2-exit component (`⊤ = 1`, `⊥ = 2`), each `∧`/`∨`
  gate `(u, v)` to the lazy 2-box 2-exit component depicted in Figures 1 and 2
  (`local-rec-arrival.tex:105-134`), and the designated output wire to initial component `G¹` with
  target exit `⊤ = 1`.
* **Theorem 3.1 (`thm:loc:2ex-phard`, `twoExitRecursiveArrival_logSpaceHard`):**
  `2-exit Recursive Arrival` is `P`-hard under logarithmic-space (and hence polynomial-time)
  many-one reductions, as is unrestricted `Recursive Arrival` (`recursiveArrival_logSpaceHard`).
-/

public section

namespace Papers.arxiv_2310_01004

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM
  Turing.MultiTapeTM.ComputableInLogSpace

/-! ### 1. Component Gadgets for Monotone Circuit Gates (Figures 1 & 2) -/

/-- Exit node encoding of a Boolean truth value in every gadget component: `1` represents `⊤`
(`true`) and `2` represents `⊥` (`false`), while `0` is the unique entry node. -/
def boolExitNode (b : Bool) : ℕ :=
  if b then 1 else 2

/-- Constant 2-exit component immediately routing entry `0` to `⊤ = 1` (`b = true`) or `⊥ = 2`
(`b = false`). -/
def constBoolComp (b : Bool) : RawComponent :=
  mkRawComponent 3 0 [1, 2] []
    [(0, ((false, boolExitNode b), (false, boolExitNode b)))]
    []

/-- Output-wrapper 2-exit component `G¹` containing one box calling component `targetComp` and
forwarding its `⊤`/`⊥` return ports directly to exits `1`/`2`. -/
def wrapperComp (targetComp : ℕ) : RawComponent :=
  mkRawComponent 3 0 [1, 2] [targetComp]
    [(0, ((true, 0), (true, 0)))]
    [((0, 1), ((false, 1), (false, 1))),
     ((0, 2), ((false, 2), (false, 2)))]

/-- Return-port transition table for the lazy `∧` component (`isAnd = true`, Figure 1,
`local-rec-arrival.tex:105-118`) and lazy `∨` component (`isAnd = false`, Figure 2,
`local-rec-arrival.tex:120-134`). -/
def binaryGateRetRules (isAnd : Bool) : List RawRetRule :=
  if isAnd then
    [((0, 1), ((true, 1), (true, 1))),
     ((0, 2), ((false, 2), (false, 2))),
     ((1, 1), ((false, 1), (false, 1))),
     ((1, 2), ((false, 2), (false, 2)))]
  else
    [((0, 1), ((false, 1), (false, 1))),
     ((0, 2), ((true, 1), (true, 1))),
     ((1, 1), ((false, 1), (false, 1))),
     ((1, 2), ((false, 2), (false, 2)))]

/-- Binary monotone gate component with box labels `boxes` (`[u + 1, v + 1]` on arity-2 gates),
evaluating `∧` when `isAnd = true` and `∨` when `isAnd = false`. -/
def binaryGateComp (isAnd : Bool) (boxes : List ℕ) : RawComponent :=
  mkRawComponent 3 0 [1, 2] boxes
    [(0, ((true, 0), (true, 0)))]
    (binaryGateRetRules isAnd)

/-- Translate one raw De Morgan gate `(op, args)` (arising from a monotone circuit) into its 2-exit
component, shifting each referenced wire index `w` to component index `w + 1`. -/
def gateToRawComp (g : Boolean.Op × List ℕ) : RawComponent :=
  match g.1 with
  | .const b => constBoolComp b
  | .not => constBoolComp false
  | .and => binaryGateComp true (g.2.map (· + 1))
  | .or => binaryGateComp false (g.2.map (· + 1))

/-- Raw instance produced from a `MonotoneCircuitValueInstance`:
component `0` wraps the output wire `outWire + 1`, components `1 .. n` encode the input bits,
components `n + 1 .. n + |gates|` encode the monotone gates in topological order, and the target
exit is `⊤ = 1`. -/
def mcvpToRawRecInstance (x : MonotoneCircuitValueInstance) : RawRecInstance :=
  let dm := (x.circuit.mapOp Monotone.toDeMorgan).code
  let outWire := dm.2.headD 0
  ([wrapperComp (outWire + 1)] ++ (List.ofFn x.input).map constBoolComp ++
      dm.1.map gateToRawComp,
    1)

private theorem rawExits_gateToRawComp (g : Boolean.Op × List ℕ) :
    rawExits (gateToRawComp g) = [1, 2] := by
  rcases g with ⟨(_ | _) | _ | _ | _, _⟩ <;> rfl

private theorem rawExits_mcvp_comp (x : MonotoneCircuitValueInstance) {j : ℕ}
    (hj : j < (mcvpToRawRecInstance x).1.length) :
    rawExits ((mcvpToRawRecInstance x).1.getD j defaultRawComp) = [1, 2] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  set c := (mcvpToRawRecInstance x).1[j]
  have hmem : c ∈ (mcvpToRawRecInstance x).1 := List.getElem_mem hj
  unfold mcvpToRawRecInstance at hmem
  simp only [List.mem_append, List.mem_singleton, List.mem_map] at hmem
  rcases hmem with (heq | ⟨b, -, heq⟩) | ⟨g, -, heq⟩
  · rw [heq]; rfl
  · rw [← heq]; rfl
  · rw [← heq]; exact rawExits_gateToRawComp g

private theorem rawCompWF_constBool (comps : List RawComponent) (b : Bool) :
    rawCompWF comps (constBoolComp b) = true := by
  cases b <;> rfl

private theorem rawCompWF_wrapper {comps : List RawComponent} {t : ℕ} (ht : t < comps.length)
    (hex : rawExits (comps.getD t defaultRawComp) = [1, 2]) :
    rawCompWF comps (wrapperComp t) = true := by
  have hr1 : List.range 1 = [0] := rfl
  have hr3 : List.range 3 = [0, 1, 2] := rfl
  have hex' : comps[t].1.2.2 = [1, 2] := by
    simpa only [rawExits_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht,
      Option.getD_some] using hex
  simp [rawCompWF_apply, wrapperComp, mkRawComponent_apply, rawEntry_apply, rawNumNodes_apply,
    rawExits_apply, rawBoxLabels_apply,
    rawNodeRules_apply, rawRetRules_apply, rawDestWF_apply, hr1, hr3, hex', ht, List.Nodup]

private theorem rawCompWF_binaryGate {comps : List RawComponent} (isAnd : Bool) {u v : ℕ}
    (hu : u < comps.length) (hv : v < comps.length)
    (hexu : rawExits (comps.getD u defaultRawComp) = [1, 2])
    (hexv : rawExits (comps.getD v defaultRawComp) = [1, 2]) :
    rawCompWF comps (binaryGateComp isAnd [u, v]) = true := by
  have hr2 : List.range 2 = [0, 1] := rfl
  have hr3 : List.range 3 = [0, 1, 2] := rfl
  have hexu' : comps[u].1.2.2 = [1, 2] := by
    simpa only [rawExits_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu,
      Option.getD_some] using hexu
  have hexv' : comps[v].1.2.2 = [1, 2] := by
    simpa only [rawExits_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv,
      Option.getD_some] using hexv
  cases isAnd <;>
    simp [rawCompWF_apply, binaryGateComp, binaryGateRetRules, mkRawComponent_apply, rawEntry_apply,
      rawNumNodes_apply,
      rawExits_apply, rawBoxLabels_apply, rawNodeRules_apply, rawRetRules_apply, rawDestWF_apply,
        hr2, hr3, hexu', hexv', hu, hv,
      List.Nodup]

/-- Well-formedness of every monotone gate in `p.code`. -/
private theorem program_code_gate_wf {n s : ℕ} (p : Program Monotone.signature n s) :
    p.code.length = s ∧
      ∀ (j : ℕ) (hj : j < p.code.length),
        let g := p.code[j]
        g.2.length = Monotone.signature.Arity g.1 ∧ ∀ w ∈ g.2, w < n + j := by
  refine ⟨p.length_code, fun j hj => ?_⟩
  have hcf : Program.IsCodeFrom Monotone.signature n 0 p.code :=
    Program.isSome_ofCode_iff.mp (by simp)
  simpa only [Nat.add_zero] using hcf.getElem j hj

private theorem mcvpToRawRecInstance_wf (x : MonotoneCircuitValueInstance) :
    rawRecInstanceWF (mcvpToRawRecInstance x) = true := by
  set comps := (mcvpToRawRecInstance x).1
  obtain ⟨hlen_p, hgate_wf⟩ := program_code_gate_wf x.circuit.program
  have hmap_gates : (x.circuit.mapOp Monotone.toDeMorgan).code.1 =
      x.circuit.program.code.map (fun g => (Monotone.toDeMorgan g.1, g.2)) :=
    congrArg Prod.fst (Circuit.code_mapOp Monotone.toDeMorgan x.circuit)
  have hcomps_len : comps.length = 1 + x.arity + x.circuit.program.code.length := by
    simp only [comps, mcvpToRawRecInstance, List.length_append, List.length_singleton,
      List.length_map, List.length_ofFn, hmap_gates]
  have hout_eq : (x.circuit.mapOp Monotone.toDeMorgan).code.2.headD 0 =
      (x.circuit.outputs 0).toNat := by
    simp [Circuit.code, Circuit.mapOp]
  have hout_lt : (x.circuit.outputs 0).toNat + 1 < comps.length := by
    have hlt : (x.circuit.outputs 0).toNat < x.arity + x.circuit.size :=
      (x.circuit.outputs 0).toNat_lt
    rw [hcomps_len, hlen_p]; omega
  simp only [rawRecInstanceWF_apply, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨by change 1 ≤ comps.length; omega,
      by rw [rawExits_mcvp_comp x (by change 0 < comps.length; omega)]
         simp [mcvpToRawRecInstance]⟩, fun c hc => ?_⟩
  change c ∈ comps at hc
  simp only [comps, mcvpToRawRecInstance, List.mem_append, List.mem_singleton,
    List.mem_map] at hc
  rcases hc with (rfl | ⟨b, -, rfl⟩) | ⟨g, hg, rfl⟩
  · rw [hout_eq]
    exact rawCompWF_wrapper hout_lt (rawExits_mcvp_comp x hout_lt)
  · exact rawCompWF_constBool comps b
  · rw [hmap_gates, List.mem_map] at hg
    obtain ⟨⟨op, args⟩, hgm, rfl⟩ := hg
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hgm
    obtain ⟨har, hwlt⟩ := hgate_wf j hj
    rw [hj_eq] at har hwlt
    rcases op with b | _ | _
    · exact rawCompWF_constBool comps b
    · rcases args with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;> simp at har
      have hu : u + 1 < comps.length := by have := hwlt u (by simp); omega
      have hv : v + 1 < comps.length := by have := hwlt v (by simp); omega
      exact rawCompWF_binaryGate true hu hv (rawExits_mcvp_comp x hu) (rawExits_mcvp_comp x hv)
    · rcases args with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;> simp at har
      have hu : u + 1 < comps.length := by have := hwlt u (by simp); omega
      have hv : v + 1 < comps.length := by have := hwlt v (by simp); omega
      exact rawCompWF_binaryGate false hu hv (rawExits_mcvp_comp x hu) (rawExits_mcvp_comp x hv)

/-- Total reduction mapping a `MonotoneCircuitValueInstance` to a well-formed 2-exit
`RecursiveArrivalInstance` (`local-rec-arrival.tex:95-139`). -/
def mcvpToRecArrival (x : MonotoneCircuitValueInstance) : RecursiveArrivalInstance where
  raw := mcvpToRawRecInstance x
  wf := mcvpToRawRecInstance_wf x

/-- Every output of `mcvpToRecArrival` has strictly 2 exits in every component. -/
theorem mcvpToRecArrival_isTwoExit (x : MonotoneCircuitValueInstance) :
    (mcvpToRecArrival x).IsTwoExit := by
  intro l
  rw [(mcvpToRecArrival x).exits_card_eq l, ← (mcvpToRecArrival x).comp_eq_getD l]
  change (rawExits ((mcvpToRawRecInstance x).1.getD l.val defaultRawComp)).length = 2
  rw [rawExits_mcvp_comp x l.isLt]
  rfl

/-! ### 2. Semantic Correctness of the Reduction -/

private theorem compTerminatesAt_of_reaches_exit {k : ℕ} (G : RecArrivalGraph k) (l : Fin k)
    (d : G.Node l) (hd : d ∈ G.exits l) {t : ℕ} {q : G.SwitchPos l}
    (ht : G.compRun l t = ⟨l, .nil, .node d, q⟩) :
    G.CompTerminatesAt l d :=
  ⟨hd, t, fun i hi =>
    ⟨q, (G.compRun_eq_of_isRootExit (by rw [ht]; exact ⟨rfl, hd⟩) hi).trans ht⟩⟩

private theorem exitOf_val_eq {k : ℕ} (G : RecArrivalGraph k) {l : Fin k} {d : G.Node l}
    (ht : G.CompTerminatesAt l d) (hc : G.CompTerminates l) :
    (G.exitOf hc).1 = d :=
  G.compTerminatesAt_unique (G.compTerminatesAt_exitOf hc) ht

private theorem isPrefix_getElem? {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂) {i : ℕ}
    (hi : i < l₁.length) : l₂[i]? = l₁[i]? := by
  obtain ⟨t, rfl⟩ := h
  exact List.getElem?_append_left hi

private theorem destOfRaw_eq_node (I : RecursiveArrivalInstance) (l : Fin I.numComps)
    {r : RawDest} {hwf : rawDestWF (I.comp l) r = true} {n : I.toGraph.Node l}
    (hr : r = (false, n.val)) :
    (I.destOfRaw l r hwf).1 = .node n := by
  subst hr; rfl

private theorem destOfRaw_eq_callPort (I : RecursiveArrivalInstance) (l : Fin I.numComps)
    {r : RawDest} {hwf : rawDestWF (I.comp l) r = true} {b : I.toGraph.Box l}
    (hr : r = (true, b.val)) :
    (I.destOfRaw l r hwf).1 = .callPort b := by
  subst hr; rfl

private theorem s0_retPort_eq_node (I : RecursiveArrivalInstance) (l : Fin I.numComps)
    (b : I.toGraph.Box l) (d : I.toGraph.ExitNode (I.toGraph.boxLabel l b))
    {n : I.toGraph.Node l} (hr : (lookupRetRule (I.comp l) b.val d.1.val).1 = (false, n.val)) :
    (I.toGraph.s0 l ⟨.retPort b d, trivial⟩).1 = .node n := by
  obtain ⟨_, h⟩ := I.toGraph_s0_retPort l b d
  exact h ▸ destOfRaw_eq_node I l hr

private theorem s0_retPort_eq_callPort (I : RecursiveArrivalInstance) (l : Fin I.numComps)
    (b : I.toGraph.Box l) (d : I.toGraph.ExitNode (I.toGraph.boxLabel l b))
    {b' : I.toGraph.Box l} (hr : (lookupRetRule (I.comp l) b.val d.1.val).1 = (true, b'.val)) :
    (I.toGraph.s0 l ⟨.retPort b d, trivial⟩).1 = .callPort b' := by
  obtain ⟨_, h⟩ := I.toGraph_s0_retPort l b d
  exact h ▸ destOfRaw_eq_callPort I l hr

/-- Stepping a `constBoolComp val` component reaches `boolExitNode val` in `1` step. -/
private theorem compTerminatesAt_constBool (I : RecursiveArrivalInstance) (l : Fin I.numComps)
    (val : Bool) (hc : I.comp l = constBoolComp val) :
    ∃ (d : I.toGraph.Node l), d.val = boolExitNode val ∧ I.toGraph.CompTerminatesAt l d := by
  have hnum : rawNumNodes (I.comp l) = 3 := by rw [hc]; rfl
  let d : I.toGraph.Node l := ⟨boolExitNode val, by rw [hnum]; cases val <;> decide⟩
  have hd_ex : d ∈ I.toGraph.exits l :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ d, by
      change boolExitNode val ∈ rawExits (I.comp l); rw [hc]; cases val <;> simp [boolExitNode,
        constBoolComp, mkRawComponent_apply, rawExits_apply]⟩
  have h0_nex : I.toGraph.entry l ∉ I.toGraph.exits l := fun hm => by
    have hmem : rawEntry (I.comp l) ∈ rawExits (I.comp l) := (Finset.mem_filter.mp hm).2
    rw [hc] at hmem; simp [constBoolComp, mkRawComponent_apply, rawEntry_apply,
      rawExits_apply] at hmem
  have hstep1 : I.toGraph.compRun l 1 =
      ⟨l, .nil, .node d, I.toGraph.flip l ⟨.node (I.toGraph.entry l), h0_nex⟩
        (I.toGraph.initSwitch l)⟩ := by
    change I.toGraph.step (I.toGraph.initState l) = _
    simp only [RecArrivalGraph.initState_eq_mk, RecArrivalGraph.step_apply, h0_nex, ↓reduceDIte,
      RecArrivalGraph.initSwitch_apply, RecArrivalGraph.succ_false]
    congr 1
    exact destOfRaw_eq_node I l
      (hwf := (lookupNodeRule_wf (I.comp_wf l) (I.toGraph.entry l).isLt
        (fun hm => h0_nex (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))).1)
      (n := d) (by
        change (lookupNodeRule (I.comp l) (rawEntry (I.comp l))).1 = (false, boolExitNode val)
        rw [hc]; cases val <;> rfl)
  exact ⟨d, rfl, compTerminatesAt_of_reaches_exit I.toGraph l d hd_ex hstep1⟩

/-- Stepping `binaryGateComp isAnd [cu, cv]` terminates at `boolExitNode (val_u && val_v)`
(when `isAnd = true`) or `boolExitNode (val_u || val_v)` (when `isAnd = false`). -/
private theorem compTerminatesAt_binaryGate (I : RecursiveArrivalInstance) (l : Fin I.numComps)
    (isAnd : Bool) (cu cv : Fin I.numComps) (vu vv : Bool)
    (hc : I.comp l = binaryGateComp isAnd [cu.val, cv.val])
    (hu : ∃ du : I.toGraph.Node cu, du.val = boolExitNode vu ∧ I.toGraph.CompTerminatesAt cu du)
    (hv : ∃ dv : I.toGraph.Node cv, dv.val = boolExitNode vv ∧ I.toGraph.CompTerminatesAt cv dv) :
    let out := if isAnd then (vu && vv) else (vu || vv)
    ∃ d : I.toGraph.Node l, d.val = boolExitNode out ∧ I.toGraph.CompTerminatesAt l d := by
  intro out
  obtain ⟨du, hdu_val, htu⟩ := hu
  obtain ⟨dv, hdv_val, htv⟩ := hv
  have hnum : rawNumNodes (I.comp l) = 3 := by rw [hc]; rfl
  have hblen : (rawBoxLabels (I.comp l)).length = 2 := by rw [hc]; rfl
  let b0 : I.toGraph.Box l := ⟨0, show 0 < (rawBoxLabels (I.comp l)).length by omega⟩
  let b1 : I.toGraph.Box l := ⟨1, show 1 < (rawBoxLabels (I.comp l)).length by omega⟩
  have hb0_lbl : I.toGraph.boxLabel l b0 = cu := by
    apply Fin.ext; change (rawBoxLabels (I.comp l))[0] = cu.val; simp [hc, binaryGateComp,
      mkRawComponent_apply, rawBoxLabels_apply]
  have hb1_lbl : I.toGraph.boxLabel l b1 = cv := by
    apply Fin.ext; change (rawBoxLabels (I.comp l))[1] = cv.val; simp [hc, binaryGateComp,
      mkRawComponent_apply, rawBoxLabels_apply]
  have hcu_t : I.toGraph.CompTerminates (I.toGraph.boxLabel l b0) := hb0_lbl ▸ ⟨du, htu⟩
  have hcv_t : I.toGraph.CompTerminates (I.toGraph.boxLabel l b1) := hb1_lbl ▸ ⟨dv, htv⟩
  have hexu_v : (I.toGraph.exitOf hcu_t).1.val = boolExitNode vu := by
    have : ∀ (c' : Fin I.numComps) (h : c' = cu) (ht : I.toGraph.CompTerminates c'),
        (I.toGraph.exitOf ht).1.val = du.val := by
      rintro _ rfl ht; exact congrArg Fin.val (exitOf_val_eq I.toGraph htu ht)
    exact (this _ hb0_lbl hcu_t).trans hdu_val
  have hexv_v : (I.toGraph.exitOf hcv_t).1.val = boolExitNode vv := by
    have : ∀ (c' : Fin I.numComps) (h : c' = cv) (ht : I.toGraph.CompTerminates c'),
        (I.toGraph.exitOf ht).1.val = dv.val := by
      rintro _ rfl ht; exact congrArg Fin.val (exitOf_val_eq I.toGraph htv ht)
    exact (this _ hb1_lbl hcv_t).trans hdv_val
  have h0_nex : I.toGraph.entry l ∉ I.toGraph.exits l := fun hm => by
    have hmem : rawEntry (I.comp l) ∈ rawExits (I.comp l) := (Finset.mem_filter.mp hm).2
    rw [hc] at hmem; simp [binaryGateComp, mkRawComponent_apply, rawEntry_apply,
      rawExits_apply] at hmem
  let q1 := I.toGraph.flip l ⟨.node (I.toGraph.entry l), h0_nex⟩ (I.toGraph.initSwitch l)
  have hr1 : I.toGraph.compRun l 1 = ⟨l, .nil, .callPort b0, q1⟩ := by
    change I.toGraph.step (I.toGraph.initState l) = _
    simp only [RecArrivalGraph.initState_eq_mk, RecArrivalGraph.step_apply, h0_nex, ↓reduceDIte,
      RecArrivalGraph.initSwitch_apply, RecArrivalGraph.succ_false]
    congr 1
    exact destOfRaw_eq_callPort I l
      (hwf := (lookupNodeRule_wf (I.comp_wf l) (I.toGraph.entry l).isLt
        (fun hm => h0_nex (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))).1)
      (b := b0) (by
        change (lookupNodeRule (I.comp l) (rawEntry (I.comp l))).1 = (true, 0)
        rw [hc]; rfl)
  set Tu := I.toGraph.firstExitTime hcu_t
  have hr_u : I.toGraph.compRun l (1 + (Tu + 2)) =
      ⟨l, .nil, .retPort b0 (I.toGraph.exitOf hcu_t), q1⟩ := by
    rw [RecArrivalGraph.compRun_eq_iterate, Nat.add_comm, Function.iterate_add_apply,
      ← RecArrivalGraph.compRun_eq_iterate, hr1,
        (I.toGraph.step_iter_callPort_return .nil b0 q1 hcu_t).1]
  have hq1_ret : ∀ (bx : I.toGraph.Box l) (dx : I.toGraph.ExitNode (I.toGraph.boxLabel l bx)),
      q1 ⟨.retPort bx dx, trivial⟩ = false := fun bx dx =>
    I.toGraph.flip_of_ne l (fun h => by cases Subtype.ext_iff.mp h) (I.toGraph.initSwitch l)
  let dOut : I.toGraph.Node l := ⟨boolExitNode out, by rw [hnum]; cases out <;> decide⟩
  have hdOut_ex : dOut ∈ I.toGraph.exits l :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ dOut, by
      change boolExitNode out ∈ rawExits (I.comp l); rw [hc]; cases out <;>
        simp [boolExitNode, binaryGateComp, mkRawComponent_apply, rawExits_apply]⟩
  have hsecond_box : ∀ (t0 : ℕ) (qt : I.toGraph.SwitchPos l),
      (∀ dx, qt ⟨.retPort b1 dx, trivial⟩ = false) →
      I.toGraph.compRun l t0 = ⟨l, .nil, .callPort b1, qt⟩ →
      ∃ d : I.toGraph.Node l, d.val = boolExitNode vv ∧ I.toGraph.CompTerminatesAt l d := by
    intro t0 qt hqt ht0
    set Tv := I.toGraph.firstExitTime hcv_t
    have hrv : I.toGraph.compRun l (t0 + (Tv + 2)) =
        ⟨l, .nil, .retPort b1 (I.toGraph.exitOf hcv_t), qt⟩ := by
      rw [RecArrivalGraph.compRun_eq_iterate, Nat.add_comm, Function.iterate_add_apply,
        ← RecArrivalGraph.compRun_eq_iterate, ht0,
          (I.toGraph.step_iter_callPort_return .nil b1 qt hcv_t).1]
    let dV : I.toGraph.Node l := ⟨boolExitNode vv, by rw [hnum]; cases vv <;> decide⟩
    have hdV_ex : dV ∈ I.toGraph.exits l :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ dV, by
        change boolExitNode vv ∈ rawExits (I.comp l); rw [hc]; cases vv <;>
          simp [boolExitNode, binaryGateComp, mkRawComponent_apply, rawExits_apply]⟩
    have hfin : I.toGraph.compRun l (t0 + (Tv + 2) + 1) =
        ⟨l, .nil, .node dV, I.toGraph.flip l ⟨.retPort b1 (I.toGraph.exitOf hcv_t),
          trivial⟩ qt⟩ := by
      rw [RecArrivalGraph.compRun_succ, hrv]
      simp only [RecArrivalGraph.step_apply, hqt, RecArrivalGraph.succ_false]
      congr 1
      apply s0_retPort_eq_node
      change (lookupRetRule (I.comp l) 1 (I.toGraph.exitOf hcv_t).1.val).1 =
        (false, boolExitNode vv)
      rw [hexv_v, hc]; cases isAnd <;> cases vv <;> rfl
    exact ⟨dV, rfl, compTerminatesAt_of_reaches_exit I.toGraph l dV hdV_ex hfin⟩
  by_cases hcont : (isAnd = true ∧ vu = true) ∨ (isAnd = false ∧ vu = false)
  · have hcall1 : I.toGraph.compRun l (1 + (Tu + 2) + 1) =
        ⟨l, .nil, .callPort b1,
          I.toGraph.flip l ⟨.retPort b0 (I.toGraph.exitOf hcu_t), trivial⟩ q1⟩ := by
      rw [RecArrivalGraph.compRun_succ, hr_u]
      simp only [RecArrivalGraph.step_apply, hq1_ret, RecArrivalGraph.succ_false]
      congr 1
      apply s0_retPort_eq_callPort
      change (lookupRetRule (I.comp l) 0 (I.toGraph.exitOf hcu_t).1.val).1 = (true, 1)
      rw [hexu_v, hc]; rcases hcont with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hout_vv : out = vv := by rcases hcont with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [out]
    rw [hout_vv]
    refine hsecond_box _ _ (fun dx => ?_) hcall1
    rw [I.toGraph.flip_of_ne l (fun h => by
      have := Subtype.ext_iff.mp h
      injection this with hb _
      have hbv : (1 : ℕ) = 0 := congrArg Fin.val hb; omega), hq1_ret]
  · have hshort : isAnd = true ∧ vu = false ∧ out = false ∨
        isAnd = false ∧ vu = true ∧ out = true := by
      cases isAnd <;> cases vu <;> simp_all [out]
    have hfin : I.toGraph.compRun l (1 + (Tu + 2) + 1) =
        ⟨l, .nil, .node dOut,
          I.toGraph.flip l ⟨.retPort b0 (I.toGraph.exitOf hcu_t), trivial⟩ q1⟩ := by
      rw [RecArrivalGraph.compRun_succ, hr_u]
      simp only [RecArrivalGraph.step_apply, hq1_ret, RecArrivalGraph.succ_false]
      congr 1
      apply s0_retPort_eq_node
      change (lookupRetRule (I.comp l) 0 (I.toGraph.exitOf hcu_t).1.val).1 =
        (false, boolExitNode out)
      rw [hexu_v, hc]
      rcases hshort with ⟨rfl, rfl, hout⟩ | ⟨rfl, rfl, hout⟩ <;> (rw [hout]; rfl)
    exact ⟨dOut, rfl, compTerminatesAt_of_reaches_exit I.toGraph l dOut hdOut_ex hfin⟩

/-- Exact reduction equivalence: `mcvpToRecArrival x` terminates at target exit `⊤ = 1` if and only
if `x ∈ MonotoneCircuitValue`. -/
theorem mcvpToRecArrival_mem_iff (x : MonotoneCircuitValueInstance) :
    mcvpToRecArrival x ∈ RecursiveArrival ↔ x ∈ MonotoneCircuitValue := by
  set I := mcvpToRecArrival x
  set gates := x.circuit.program.code
  set vals := evalCode Monotone.interpretation false (List.ofFn x.input) gates
  obtain ⟨_, hgate_wf⟩ := program_code_gate_wf x.circuit.program
  have hmap_gates : (x.circuit.mapOp Monotone.toDeMorgan).code.1 =
      gates.map (fun g => (Monotone.toDeMorgan g.1, g.2)) :=
    congrArg Prod.fst (Circuit.code_mapOp Monotone.toDeMorgan x.circuit)
  have hk_eq : I.numComps = 1 + x.arity + gates.length := by
    simp only [I, RecursiveArrivalInstance.numComps_apply, mcvpToRecArrival, mcvpToRawRecInstance,
      List.length_append, List.length_singleton, List.length_map, List.length_ofFn, hmap_gates]
  have hvals_len : vals.length = x.arity + gates.length := by
    simp only [vals, length_evalCode, List.length_ofFn]
  have hgate_eval : ∀ (j : ℕ) (hj : j < gates.length),
      vals.getD (x.arity + j) false =
        Monotone.interpretation gates[j].1
          (fun a => gates[j].2[a.val]?.elim false (vals.getD · false)) := by
    intro j hj
    have hsplit : gates = gates.take j ++ [gates[j]] ++ gates.drop (j + 1) := by
      rw [← List.take_succ_eq_append_getElem hj, List.take_append_drop]
    have hpref : evalCode Monotone.interpretation false (List.ofFn x.input)
        (gates.take j ++ [gates[j]]) <+: vals := by
      conv_rhs => rw [show vals = evalCode _ _ _ gates from rfl, hsplit, evalCode_append]
      exact prefix_evalCode _ _ _ _
    have hlen_t : (evalCode Monotone.interpretation false (List.ofFn x.input)
        (gates.take j)).length = x.arity + j := by
      simp [List.length_take, Nat.min_eq_left hj.le]
    have hpref_j : evalCode Monotone.interpretation false (List.ofFn x.input)
        (gates.take j) <+: vals :=
      (by rw [evalCode_append_singleton]; exact List.prefix_append _ _ : _ <+: _).trans hpref
    have hget_last : vals.getD (x.arity + j) false =
        (evalCode Monotone.interpretation false (List.ofFn x.input)
          (gates.take j ++ [gates[j]])).getD (x.arity + j) false := by
      simp only [List.getD_eq_getElem?_getD]
      rw [isPrefix_getElem? hpref (by
        rw [evalCode_append_singleton, List.length_append, hlen_t, List.length_singleton]; omega)]
    rw [hget_last, evalCode_append_singleton, List.getD_eq_getElem?_getD,
      List.getElem?_append_right hlen_t.le, hlen_t, Nat.sub_self, List.getElem?_singleton]
    simp only [↓reduceIte, Option.getD_some]
    congr 1; funext a
    obtain ⟨har, hwlt⟩ := hgate_wf j hj
    have ha_lt : a.val < gates[j].2.length := har ▸ a.isLt
    simp only [List.getElem?_eq_getElem ha_lt, Option.elim_some, List.getD_eq_getElem?_getD]
    have hw := hwlt _ (List.getElem_mem ha_lt)
    rw [isPrefix_getElem? hpref_j (by rw [hlen_t]; exact hw)]
  -- Strong induction over every wire `w < x.arity + gates.length`: component `w + 1` terminates at
  -- `boolExitNode (vals.getD w false)`!
  have hwire : ∀ (w : ℕ) (hw : w < x.arity + gates.length),
      let lw : Fin I.numComps := ⟨w + 1, by omega⟩
      ∃ d : I.toGraph.Node lw, d.val = boolExitNode (vals.getD w false) ∧
        I.toGraph.CompTerminatesAt lw d := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw lw
      rcases lt_or_ge w x.arity with hlt | hge
      · have hcomp_w : I.comp lw = constBoolComp (x.input ⟨w, hlt⟩) := by
          change (mcvpToRawRecInstance x).1[w + 1]'lw.isLt = _
          simp only [mcvpToRawRecInstance]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp)]
          simp
        have hval_w : vals.getD w false = x.input ⟨w, hlt⟩ := by
          have hp := prefix_evalCode Monotone.interpretation false (List.ofFn x.input) gates
          have hlt' : w < (List.ofFn x.input).length := by rw [List.length_ofFn]; exact hlt
          rw [List.getD_eq_getElem?_getD, isPrefix_getElem? hp hlt',
            List.getElem?_eq_getElem hlt', List.getElem_ofFn, Option.getD_some]
        rw [hval_w]
        exact compTerminatesAt_constBool I lw _ hcomp_w
      · set j := w - x.arity
        have hj : j < gates.length := by omega
        have hw_eq : w = x.arity + j := by omega
        have hcomp_w : I.comp lw = gateToRawComp (Monotone.toDeMorgan gates[j].1, gates[j].2) := by
          change (mcvpToRawRecInstance x).1[w + 1]'lw.isLt = _
          simp only [mcvpToRawRecInstance, hmap_gates]
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_singleton, List.length_map, List.length_ofFn,
            List.getElem_map]
          have hidx : w + 1 - (1 + x.arity) = j := by omega
          simp only [hidx]
        obtain ⟨har, hwlt⟩ := hgate_wf j hj
        have hev := hgate_eval j hj
        rw [← hw_eq] at hev
        rcases hgj : gates[j] with ⟨op, args⟩
        rw [hgj] at har hwlt hcomp_w hev
        dsimp only at har hwlt hcomp_w hev
        rcases op with b | _ | _
        · simp only [Monotone.interpretation_const] at hev
          rw [hev]
          exact compTerminatesAt_constBool I lw b hcomp_w
        · rcases args with _ | ⟨u, _ | ⟨v, _ | _⟩⟩
          · simp at har
          · simp at har
          · have hu_lt : u < w := by have := hwlt u (by simp); omega
            have hv_lt : v < w := by have := hwlt v (by simp); omega
            rw [Monotone.interpretation_and] at hev
            have ha0 : ([u, v] : List ℕ)[(0 : Fin 2).val]? = some u := rfl
            have ha1 : ([u, v] : List ℕ)[(1 : Fin 2).val]? = some v := rfl
            rw [ha0, ha1, Option.elim_some, Option.elim_some] at hev
            rw [hev]
            exact compTerminatesAt_binaryGate I lw true ⟨u + 1, by omega⟩ ⟨v + 1, by omega⟩
              (vals.getD u false) (vals.getD v false) hcomp_w
              (ih u hu_lt (by omega)) (ih v hv_lt (by omega))
          · simp at har
        · rcases args with _ | ⟨u, _ | ⟨v, _ | _⟩⟩
          · simp at har
          · simp at har
          · have hu_lt : u < w := by have := hwlt u (by simp); omega
            have hv_lt : v < w := by have := hwlt v (by simp); omega
            rw [Monotone.interpretation_or] at hev
            have ha0 : ([u, v] : List ℕ)[(0 : Fin 2).val]? = some u := rfl
            have ha1 : ([u, v] : List ℕ)[(1 : Fin 2).val]? = some v := rfl
            rw [ha0, ha1, Option.elim_some, Option.elim_some] at hev
            rw [hev]
            exact compTerminatesAt_binaryGate I lw false ⟨u + 1, by omega⟩ ⟨v + 1, by omega⟩
              (vals.getD u false) (vals.getD v false) hcomp_w
              (ih u hu_lt (by omega)) (ih v hv_lt (by omega))
          · simp at har
  -- Now evaluate wrapper component `0`, which calls `outWire + 1`!
  set ow := (x.circuit.outputs 0).toNat
  have how_lt : ow < x.arity + gates.length := by
    have h1 : ow < x.arity + x.circuit.size := (x.circuit.outputs 0).toNat_lt
    have hl : gates.length = x.circuit.size := x.circuit.program.length_code
    omega
  set outVal := vals.getD ow false
  have heval_eq : x.circuit.eval Monotone.interpretation x.input 0 = outVal :=
    x.circuit.eval_eq_getD Monotone.interpretation false x.input 0
  obtain ⟨dow, hdow_val, htow⟩ := hwire ow how_lt
  have h0_lt : 0 < (mcvpToRawRecInstance x).1.length := (0 : Fin I.numComps).isLt
  have hc0 : I.comp 0 = wrapperComp (ow + 1) := by
    change (mcvpToRawRecInstance x).1[0]'h0_lt = _
    simp [mcvpToRawRecInstance, Circuit.code, Circuit.mapOp, ow]
  let b0 : I.toGraph.Box 0 := ⟨0, show 0 < (rawBoxLabels (I.comp 0)).length by
    rw [hc0]; exact Nat.zero_lt_one⟩
  have hb0_lbl : I.toGraph.boxLabel 0 b0 = ⟨ow + 1, by omega⟩ := by
    apply Fin.ext
    change (rawBoxLabels (I.comp 0))[0]'b0.isLt = ow + 1
    simp [hc0, wrapperComp, mkRawComponent_apply, rawBoxLabels_apply]
  have hcal_t : I.toGraph.CompTerminates (I.toGraph.boxLabel 0 b0) := hb0_lbl ▸ ⟨dow, htow⟩
  have hex_v : (I.toGraph.exitOf hcal_t).1.val = boolExitNode outVal := by
    have : ∀ (c' : Fin I.numComps) (h : c' = ⟨ow + 1, by omega⟩) (ht : I.toGraph.CompTerminates c'),
        (I.toGraph.exitOf ht).1.val = dow.val := by
      rintro _ rfl ht; exact congrArg Fin.val (exitOf_val_eq I.toGraph htow ht)
    exact (this _ hb0_lbl hcal_t).trans hdow_val
  have h0_nex : I.toGraph.entry 0 ∉ I.toGraph.exits 0 := fun hm => by
    have hmem : rawEntry (I.comp 0) ∈ rawExits (I.comp 0) := (Finset.mem_filter.mp hm).2
    rw [hc0] at hmem; simp [wrapperComp, mkRawComponent_apply, rawEntry_apply,
      rawExits_apply] at hmem
  let q1 := I.toGraph.flip 0 ⟨.node (I.toGraph.entry 0), h0_nex⟩ (I.toGraph.initSwitch 0)
  have hr1 : I.toGraph.compRun 0 1 = ⟨0, .nil, .callPort b0, q1⟩ := by
    change I.toGraph.step (I.toGraph.initState 0) = _
    have hs0 : (I.toGraph.s0 0 ⟨.node (I.toGraph.entry 0), h0_nex⟩).1 = .callPort b0 :=
      destOfRaw_eq_callPort I 0
        (hwf := (lookupNodeRule_wf (I.comp_wf 0) (I.toGraph.entry 0).isLt
          (fun hm => h0_nex (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))).1)
        (b := b0) (by
          change (lookupNodeRule (I.comp 0) (rawEntry (I.comp 0))).1 = (true, 0); rw [hc0]; rfl)
    simp only [RecArrivalGraph.initState_eq_mk, RecArrivalGraph.step_apply, h0_nex, ↓reduceDIte,
      RecArrivalGraph.initSwitch_apply, RecArrivalGraph.succ_false, hs0]
    rfl
  set To := I.toGraph.firstExitTime hcal_t
  have hro : I.toGraph.compRun 0 (1 + (To + 2)) =
      ⟨0, .nil, .retPort b0 (I.toGraph.exitOf hcal_t), q1⟩ := by
    rw [RecArrivalGraph.compRun_eq_iterate, Nat.add_comm, Function.iterate_add_apply,
      ← RecArrivalGraph.compRun_eq_iterate, hr1,
        (I.toGraph.step_iter_callPort_return .nil b0 q1 hcal_t).1]
  have hq1_r : q1 ⟨.retPort b0 (I.toGraph.exitOf hcal_t), trivial⟩ = false :=
    I.toGraph.flip_of_ne 0 (fun h => by cases Subtype.ext_iff.mp h) (I.toGraph.initSwitch 0)
  let d0 : I.toGraph.Node 0 := ⟨boolExitNode outVal,
    show boolExitNode outVal < rawNumNodes (I.comp 0) by
      rw [hc0]; cases outVal <;> simp [boolExitNode, wrapperComp, mkRawComponent_apply,
        rawNumNodes_apply]⟩
  have hd0_ex : d0 ∈ I.toGraph.exits 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ d0, by
      change boolExitNode outVal ∈ rawExits (I.comp 0); rw [hc0]; cases outVal <;>
        simp [boolExitNode, wrapperComp, mkRawComponent_apply, rawExits_apply]⟩
  have hfin0 : I.toGraph.compRun 0 (1 + (To + 2) + 1) =
      ⟨0, .nil, .node d0, I.toGraph.flip 0 ⟨.retPort b0 (I.toGraph.exitOf hcal_t),
        trivial⟩ q1⟩ := by
    rw [RecArrivalGraph.compRun_succ, hro]
    simp only [RecArrivalGraph.step_apply, hq1_r, RecArrivalGraph.succ_false]
    congr 1
    apply s0_retPort_eq_node
    change (lookupRetRule (I.comp 0) 0 (I.toGraph.exitOf hcal_t).1.val).1 =
      (false, boolExitNode outVal)
    rw [hex_v, hc0]; cases outVal <;> rfl
  have ht0 : I.toGraph.CompTerminatesAt 0 d0 :=
    compTerminatesAt_of_reaches_exit I.toGraph 0 d0 hd0_ex hfin0
  have htarg_val : I.targetExit.1.val = 1 := rfl
  rw [mem_MonotoneCircuitValue, heval_eq]
  change I.toGraph.CompTerminatesAt 0 I.targetExit.1 ↔ outVal = true
  constructor
  · intro ht
    have hv := congrArg Fin.val (I.toGraph.compTerminatesAt_unique ht0 ht)
    rw [htarg_val] at hv
    change boolExitNode outVal = 1 at hv
    cases hov : outVal <;> simp [hov, boolExitNode] at hv ⊢
  · intro hout
    have hd_eq : d0 = I.targetExit.1 :=
      Fin.ext (by rw [htarg_val]; change boolExitNode outVal = 1; rw [hout]; rfl)
    exact hd_eq ▸ ht0

theorem mcvpToRecArrival_mem_twoExit_iff (x : MonotoneCircuitValueInstance) :
    mcvpToRecArrival x ∈ TwoExitRecursiveArrival ↔ x ∈ MonotoneCircuitValue :=
  ⟨fun h => (mcvpToRecArrival_mem_iff x).mp h.2,
   fun h => ⟨mcvpToRecArrival_isTwoExit x, (mcvpToRecArrival_mem_iff x).mpr h⟩⟩

/-! ### 3. Logarithmic-Space Computability (via Constant-State Transducers) -/

/-- Framing payload `w.flatMap fun b => [true, b]`, with `frame w = frameBody w ++ [false]`. -/
private def frameBody (w : List Bool) : List Bool :=
  w.flatMap fun b => [true, b]

private theorem frame_eq_frameBody (w : List Bool) :
    frame w = frameBody w ++ [false] := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [frame_cons, ih, frameBody, List.flatMap_cons, List.cons_append,
      List.nil_append]

private theorem frameBody_append (a b : List Bool) :
    frameBody (a ++ b) = frameBody a ++ frameBody b :=
  List.flatMap_append

/-- Two-state transducer incrementing an LSB-first binary number (`encNat n ↦ encNat (n + 1)`). -/
private def natSuccT : Transducer Bool Bool where
  q₀ := true
  step
    | true, true => (true, [false])
    | true, false => (false, [true])
    | false, b => (false, [b])
  final
    | true => [true]
    | false => []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le q := by cases q <;> simp

private theorem natSuccT_run_false (bs : List Bool) : natSuccT.run false bs = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => change [b] ++ natSuccT.run false bs = b :: bs; rw [ih]; rfl

private theorem natSuccT_run_encNat (n : ℕ) :
    natSuccT.run true (encNat n) = encNat (n + 1) := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b m ih =>
    have hbits : ∀ (c : Bool) (k : ℕ), (k = 0 → c = true) →
        encNat (Nat.bit c k) = c :: encNat k := fun c k hck => by
      simp only [encNat_apply]; exact Nat.bits_append_bit k c hck
    by_cases hbm : b = false ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hbm; rfl
    · have hok : m = 0 → b = true := fun hm => by
        cases b with
        | false => exact (hbm ⟨rfl, hm⟩).elim
        | true => rfl
      rw [hbits b m hok]
      cases b
      · have hs : Nat.bit false m + 1 = Nat.bit true m := rfl
        rw [hs, hbits true m (fun _ => rfl)]
        change [true] ++ natSuccT.run false (encNat m) = true :: encNat m
        rw [natSuccT_run_false]; rfl
      · have hs : Nat.bit true m + 1 = Nat.bit false (m + 1) := by simp [Nat.bit]; omega
        rw [hs, hbits false (m + 1) (by omega)]
        change [false] ++ natSuccT.run true (encNat m) = false :: encNat (m + 1)
        rw [ih]; rfl

private theorem computableInLogSpace_natSucc :
    ComputableInLogSpace (fun n : ℕ => n + 1) encNat encNat :=
  natSuccT.computableInLogSpace fun n => (natSuccT_run_encNat n).symm

/-- Symbol-doubling transducer `bs ↦ bs.flatMap fun b => [b, b]`. -/
private def dupBitsT : Transducer Bool Unit where
  q₀ := ()
  step _ b := ((), [b, b])
  final _ := []
  length_step_le _ _ := le_rfl
  length_final_le _ := Nat.zero_le _

private theorem computableInLogSpace_stretchBits (d : ℕ) :
    ComputableInLogSpace (fun bs : List Bool => bs.flatMap (List.replicate (2 ^ d)))
      encBits encBits := by
  induction d with
  | zero =>
    refine of_eq fun bs => ?_
    change bs.flatMap (fun b => [b]) = bs
    induction bs with
    | nil => rfl
    | cons b bs ih => exact congrArg (b :: ·) ih
  | succ d ih =>
    have hdup : ComputableInLogSpace (fun bs : List Bool => bs.flatMap fun b => [b, b])
        encBits encBits :=
      dupBitsT.computableInLogSpace fun bs => by
        induction bs with
        | nil => rfl
        | cons b bs ihb =>
          change b :: b :: bs.flatMap (fun x => [x, x]) = [b, b] ++ dupBitsT.run () bs
          exact congrArg (fun t => b :: b :: t) ihb
    have hrep : ∀ (m : ℕ) (b : Bool),
        (List.replicate m b).flatMap (fun x => [x, x]) = List.replicate (m * 2) b := by
      intro m b
      induction m with
      | zero => rfl
      | succ m ihm =>
        simp only [List.replicate_succ, List.flatMap_cons, ihm, Nat.succ_mul]
        rfl
    refine (hdup.comp ih).congr fun bs => ?_
    simp only [Function.comp_apply, Nat.pow_succ, encBits_apply]
    induction bs with
    | nil => rfl
    | cons b bs ihb =>
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, hrep (2 ^ d) b, ihb]

/-- Any finite-state transducer emitting arbitrarily bounded chunks per input bit is computable in
deterministic logarithmic space (by stretching each input bit `2 ^ d` times and emitting at most
`1` bit per stretched step). -/
private def runBoundedStep {Q : Type} (step : Q → Bool → Q × List Bool) :
    Q → List Bool → Q × List Bool
  | q, [] => (q, [])
  | q, b :: bs =>
    let r := step q b
    let p := runBoundedStep step r.1 bs
    (p.1, r.2 ++ p.2)

private theorem computableInLogSpace_of_boundedStep {α β Q : Type} [Finite Q]
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
    (q₀ : Q) (step : Q → Bool → Q × List Bool)
    (hrun : ∀ a, encOut (f a) = (runBoundedStep step q₀ (encIn a)).2) :
    ComputableInLogSpace f encIn encOut := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let maxLen : ℕ := Finset.univ.sup fun p : Q × Bool => (step p.1 p.2).2.length
  let m : ℕ := 2 ^ maxLen
  have hm : 0 < m := Nat.two_pow_pos maxLen
  have hle_m : ∀ q b, (step q b).2.length ≤ m := fun q b =>
    le_trans (Finset.le_sup (f := fun p : Q × Bool => (step p.1 p.2).2.length)
      (Finset.mem_univ (q, b))) Nat.lt_two_pow_self.le
  let slowT : Transducer Bool (Q × Fin m) :=
    { q₀ := (q₀, ⟨0, hm⟩)
      step := fun ⟨q, i⟩ b =>
        let r := step q b
        let emit := match r.2[i.val]? with | some c => [c] | none => []
        if h : i.val + 1 < m then ((q, ⟨i.val + 1, h⟩), emit)
        else ((r.1, ⟨0, hm⟩), emit)
      final := fun _ => []
      length_step_le := fun ⟨q, i⟩ b => by
        dsimp only; split_ifs <;> (cases (step q b).2[i.val]? <;> simp)
      length_final_le := fun _ => Nat.zero_le _ }
  have hemit : ∀ (xs : List Bool) (i : ℕ),
      (match xs[i]? with | some c => [c] | none => []) ++ xs.drop (i + 1) = xs.drop i := by
    intro xs i
    by_cases hi : i < xs.length
    · rw [List.getElem?_eq_getElem hi, List.drop_eq_getElem_cons hi]; rfl
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi),
        List.drop_eq_nil_of_le (Nat.le_of_not_lt hi),
        List.drop_eq_nil_of_le (by omega : xs.length ≤ i + 1)]
      rfl
  have hchunk : ∀ (q : Q) (b : Bool) (rest : List Bool) (k : ℕ) (hk : 0 < k) (hkm : k ≤ m),
      slowT.run (q, ⟨m - k, by omega⟩) (List.replicate k b ++ rest) =
        (step q b).2.drop (m - k) ++ slowT.run ((step q b).1, ⟨0, hm⟩) rest := by
    intro q b rest k
    induction k with
    | zero => intro hk; omega
    | succ k ihk =>
      intro _ hkm
      cases k with
      | zero =>
        have hnot : ¬(m - 1 + 1 < m) := by omega
        change (slowT.step (q, ⟨m - 1, by omega⟩) b).2 ++
            slowT.run (slowT.step (q, ⟨m - 1, by omega⟩) b).1 rest = _
        have hst : slowT.step (q, ⟨m - 1, by omega⟩) b =
            (((step q b).1, ⟨0, hm⟩),
              match (step q b).2[m - 1]? with | some c => [c] | none => []) := by
          dsimp only [slowT]; exact dite_eq_right hnot
        rw [hst]
        have hdrop_m : (step q b).2.drop (m - 1 + 1) = [] :=
          List.drop_eq_nil_of_le (by have := hle_m q b; omega)
        have he := hemit (step q b).2 (m - 1)
        rw [hdrop_m, List.append_nil] at he
        dsimp only; rw [he]
      | succ k' =>
        set k1 := k' + 1
        have hlt : m - (k1 + 1) + 1 < m := by omega
        have hval : m - (k1 + 1) + 1 = m - k1 := by omega
        have hidx : (⟨m - (k1 + 1) + 1, hlt⟩ : Fin m) = ⟨m - k1, by omega⟩ := Fin.ext hval
        change (slowT.step (q, ⟨m - (k1 + 1), by omega⟩) b).2 ++
            slowT.run (slowT.step (q, ⟨m - (k1 + 1), by omega⟩) b).1
              (List.replicate k1 b ++ rest) = _
        have hst : slowT.step (q, ⟨m - (k1 + 1), by omega⟩) b =
            ((q, ⟨m - k1, by omega⟩),
              match (step q b).2[m - (k1 + 1)]? with | some c => [c] | none => []) := by
          dsimp only [slowT]; rw [dite_eq_left hlt, hidx]
        rw [hst]; dsimp only
        rw [ihk (Nat.succ_pos k') (by omega), ← List.append_assoc, ← hval,
          hemit (step q b).2 (m - (k1 + 1))]
  have hfull : ∀ (bs : List Bool) (q : Q),
      slowT.run (q, ⟨0, hm⟩) (bs.flatMap (List.replicate m)) =
        (runBoundedStep step q bs).2 := by
    intro bs
    induction bs with
    | nil => intro _; rfl
    | cons b bs ihb =>
      intro q
      simp only [List.flatMap_cons, runBoundedStep]
      have hc := hchunk q b (bs.flatMap (List.replicate m)) m hm le_rfl
      have h0 : (⟨m - m, by omega⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext (Nat.sub_self m)
      rw [h0, Nat.sub_self, List.drop_zero, ihb] at hc
      exact hc
  have hstretch : ComputableInLogSpace
      (fun a : α => (encIn a).flatMap (List.replicate m)) encIn encBits :=
    (computableInLogSpace_stretchBits maxLen).comp (of_eq fun _ => rfl)
  have hslow : ComputableInLogSpace
      (fun w : List Bool => slowT.run slowT.q₀ w) encBits encBits :=
    slowT.computableInLogSpace fun _ => rfl
  have hraw : ComputableInLogSpace (fun a : α => encOut (f a)) encIn encBits :=
    (hslow.comp hstretch).congr fun a =>
      (hrun a).trans (hfull (encIn a) q₀).symm
  rcases hraw with ⟨t, c, k, S, hS, tm, htm⟩
  exact ⟨t, c, k, S, hS, tm, fun a => htm a⟩

private theorem computableInLogSpace_inpComps :
    ComputableInLogSpace (List.map constBoolComp) encBits (encList encRawComponent) :=
  computableInLogSpace_of_boundedStep ()
    (fun _ b => ((), frame (encRawComponent (constBoolComp b))))
    fun bs => by
      induction bs with
      | nil => rfl
      | cons b bs ih =>
        change frame (encRawComponent (constBoolComp b)) ++
            encList encRawComponent (bs.map constBoolComp) =
          frame (encRawComponent (constBoolComp b)) ++ (runBoundedStep _ () bs).2
        exact congrArg (frame (encRawComponent (constBoolComp b)) ++ ·) ih

/-- Constant encoded header `frame (enc (3, (0, [1, 2])))` shared by every `binaryGateComp`. -/
private def binaryGateHeaderBits : List Bool :=
  frame (encPair encUnary (encPair encNat (encList encNat)) (3, (0, [1, 2])))

/-- Constant encoded footer `enc ([(0, ((true, 0), (true, 0)))], binaryGateRetRules isAnd)`. -/
private def binaryGateFooterBits (isAnd : Bool) : List Bool :=
  encPair (encList encRawNodeRule) (encList encRawRetRule)
    ([(0, ((true, 0), (true, 0)))], binaryGateRetRules isAnd)

private theorem frame_encRawComponent_binaryGate (isAnd : Bool) (boxes : List ℕ) :
    frame (encRawComponent (binaryGateComp isAnd boxes)) =
      frameBody binaryGateHeaderBits ++
        frameBody (frameBody (encList encNat boxes)) ++
        (frameBody ([false] ++ binaryGateFooterBits isAnd) ++ [false]) := by
  change frame (binaryGateHeaderBits ++ frame (encList encNat boxes) ++
      binaryGateFooterBits isAnd) = _
  simp only [frame_eq_frameBody, frameBody_append, List.append_assoc]

/-- State machine reading one unframed `encGate g = frame (encOp op) ++ encList encNat args`. -/
private inductive GateInner : Type
  | readOp (cnt : Fin 5) (expectBit : Bool)
  | streamArgs (isAnd : Bool) (expectBit : Bool) (carry : Bool)
  | skip
  deriving DecidableEq

private instance instFintypeGateInner : Fintype GateInner :=
  Fintype.ofEquiv (Fin 5 × Bool ⊕ (Bool × Bool × Bool) ⊕ Unit)
    { toFun
        | .inl (c, e) => .readOp c e
        | .inr (.inl (a, e, c)) => .streamArgs a e c
        | .inr (.inr ()) => .skip
      invFun
        | .readOp c e => .inl (c, e)
        | .streamArgs a e c => .inr (.inl (a, e, c))
        | .skip => .inr (.inr ())
      left_inv x := by rcases x with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨⟩ <;> rfl
      right_inv x := by cases x <;> rfl }

/-- Payload transition preserving carry across `frame`'s `[true, bit]` pairs. -/
private def gateInnerStep : GateInner → Bool → GateInner × List Bool
  | .readOp cnt false, true => (.readOp cnt true, [])
  | .readOp cnt true, _ => (.readOp ⟨min (cnt.val + 1) 4, by omega⟩ false, [])
  | .readOp cnt false, false =>
    if cnt.val = 0 then (.skip, frame (encRawComponent (constBoolComp false)))
    else if cnt.val = 1 then (.skip, frame (encRawComponent (constBoolComp true)))
    else if cnt.val = 2 then (.skip, frame (encRawComponent (constBoolComp false)))
    else if cnt.val = 3 then (.streamArgs true false true, frameBody binaryGateHeaderBits)
    else (.streamArgs false false true, frameBody binaryGateHeaderBits)
  | .streamArgs isAnd false carry, true => (.streamArgs isAnd true carry, [])
  | .streamArgs isAnd true carry, x =>
    let x' := xor x carry
    let carry' := carry && x
    (.streamArgs isAnd false carry', frameBody (frameBody [true, x']))
  | .streamArgs isAnd false carry, false =>
    (.streamArgs isAnd false true,
      (if carry then frameBody (frameBody [true, true]) else []) ++
        frameBody (frameBody [false]))
  | .skip, _ => (.skip, [])

private def gateInnerFinish : GateInner → List Bool
  | .streamArgs isAnd _ _ => frameBody ([false] ++ binaryGateFooterBits isAnd) ++ [false]
  | _ => []

/-- Constant-state step function streaming `encList encGate gates` into
`encList encRawComponent (gates.map gateToRawComp)` in zero workspace. -/
private def gateListStep : Bool × GateInner → Bool → (Bool × GateInner) × List Bool
  | (false, st), true => ((true, st), [])
  | (false, st), false => ((false, .readOp 0 false), gateInnerFinish st)
  | (true, st), b => let r := gateInnerStep st b; ((false, r.1), r.2)

/-- Running `gateListStep` across one outer-framed payload `frame w ++ rest`. -/
private theorem gateListStep_run_frame :
    ∀ (w rest : List Bool) (st : GateInner),
      (runBoundedStep gateListStep (false, st) (frame w ++ rest)).2 =
        let (st', out) := w.foldl
          (fun (acc : GateInner × List Bool) b =>
            let r := gateInnerStep acc.1 b
            (r.1, acc.2 ++ r.2))
          (st, [])
        out ++ gateInnerFinish st' ++
          (runBoundedStep gateListStep (false, .readOp 0 false) rest).2
  | [], rest, st => by simp [frame_nil, runBoundedStep, gateListStep]
  | b :: w, rest, st => by
    have hshift : ∀ (xs : List Bool) (s : GateInner) (pref : List Bool),
        (xs.foldl (fun (acc : GateInner × List Bool) x =>
          let r := gateInnerStep acc.1 x; (r.1, acc.2 ++ r.2)) (s, pref)) =
        let p := xs.foldl (fun (acc : GateInner × List Bool) x =>
          let r := gateInnerStep acc.1 x; (r.1, acc.2 ++ r.2)) (s, [])
        (p.1, pref ++ p.2) := by
      intro xs
      induction xs with
      | nil => intro s pref; simp
      | cons x xs ih =>
        intro s pref
        simp only [List.foldl_cons]
        rw [ih _ (pref ++ (gateInnerStep s x).2), ih _ ([] ++ (gateInnerStep s x).2)]
        simp [List.append_assoc]
    simp only [frame_cons, List.cons_append, runBoundedStep, gateListStep, List.nil_append,
      List.foldl_cons]
    have hsh := hshift w (gateInnerStep st b).1 (gateInnerStep st b).2
    rw [Prod.mk.eta] at hsh
    rw [gateListStep_run_frame w rest (gateInnerStep st b).1, hsh]
    simp [List.append_assoc]

private def runGateInner (st : GateInner) (w : List Bool) : GateInner × List Bool :=
  w.foldl (fun acc b => let r := gateInnerStep acc.1 b; (r.1, acc.2 ++ r.2)) (st, [])

private theorem runGateInner_nil (st : GateInner) : runGateInner st [] = (st, []) := rfl

private theorem runGateInner_cons (st : GateInner) (b : Bool) (w : List Bool) :
    runGateInner st (b :: w) =
      let r := gateInnerStep st b
      let p := runGateInner r.1 w
      (p.1, r.2 ++ p.2) := by
  unfold runGateInner
  simp only [List.foldl_cons, List.nil_append]
  suffices ∀ (xs : List Bool) (s : GateInner) (pref : List Bool),
      xs.foldl (fun (acc : GateInner × List Bool) x =>
        let r := gateInnerStep acc.1 x; (r.1, acc.2 ++ r.2)) (s, pref) =
      let p := xs.foldl (fun (acc : GateInner × List Bool) x =>
        let r := gateInnerStep acc.1 x; (r.1, acc.2 ++ r.2)) (s, [])
      (p.1, pref ++ p.2) from this w (gateInnerStep st b).1 (gateInnerStep st b).2
  intro xs
  induction xs with
  | nil => intro s pref; simp
  | cons x xs ih =>
    intro s pref
    simp only [List.foldl_cons]
    rw [ih _ (pref ++ _), ih _ ([] ++ _)]
    simp [List.append_assoc]

private theorem runGateInner_append (st : GateInner) (a b : List Bool) :
    runGateInner st (a ++ b) =
      let p := runGateInner st a
      let q := runGateInner p.1 b
      (q.1, p.2 ++ q.2) := by
  induction a generalizing st with
  | nil => simp [runGateInner_nil]
  | cons x a ih => simp [runGateInner_cons, ih, List.append_assoc]

private theorem runGateInner_skip (w : List Bool) : runGateInner .skip w = (.skip, []) := by
  induction w <;> simp [runGateInner_nil, runGateInner_cons, gateInnerStep, *]

private theorem runGateInner_streamNat (isAnd : Bool) :
    ∀ (bs : List Bool) (carry : Bool),
      runGateInner (.streamArgs isAnd false carry) (frame bs) =
        (.streamArgs isAnd false true,
          frameBody (frameBody (frame (if carry then natSuccT.run true bs else bs))))
  | [], false => by simp [frame_nil, runGateInner_cons, runGateInner_nil, gateInnerStep]
  | [], true => by
    simp only [frame_nil, runGateInner_cons, runGateInner_nil, gateInnerStep, ↓reduceIte,
      List.append_nil, ← frameBody_append]
    rfl
  | false :: bs, false => by
    simp only [frame_cons, runGateInner_cons, gateInnerStep, Bool.false_eq_true, ↓reduceIte,
      List.nil_append]
    change ((runGateInner (.streamArgs isAnd false false) (frame bs)).1,
        frameBody (frameBody [true, false]) ++
          (runGateInner (.streamArgs isAnd false false) (frame bs)).2) = _
    rw [runGateInner_streamNat isAnd bs false]
    simp only [Bool.false_eq_true, ↓reduceIte, ← frameBody_append]; rfl
  | true :: bs, false => by
    simp only [frame_cons, runGateInner_cons, gateInnerStep, Bool.false_eq_true, ↓reduceIte,
      List.nil_append]
    change ((runGateInner (.streamArgs isAnd false false) (frame bs)).1,
        frameBody (frameBody [true, true]) ++
          (runGateInner (.streamArgs isAnd false false) (frame bs)).2) = _
    rw [runGateInner_streamNat isAnd bs false]
    simp only [Bool.false_eq_true, ↓reduceIte, ← frameBody_append]; rfl
  | false :: bs, true => by
    have hns : natSuccT.run true (false :: bs) = true :: bs := by
      change [true] ++ natSuccT.run false bs = true :: bs
      rw [natSuccT_run_false]; rfl
    simp only [frame_cons, runGateInner_cons, gateInnerStep, ↓reduceIte, List.nil_append, hns]
    change ((runGateInner (.streamArgs isAnd false false) (frame bs)).1,
        frameBody (frameBody [true, true]) ++
          (runGateInner (.streamArgs isAnd false false) (frame bs)).2) = _
    rw [runGateInner_streamNat isAnd bs false]
    simp only [Bool.false_eq_true, ↓reduceIte, ← frameBody_append]; rfl
  | true :: bs, true => by
    have hns : natSuccT.run true (true :: bs) = false :: natSuccT.run true bs := rfl
    simp only [frame_cons, runGateInner_cons, gateInnerStep, ↓reduceIte, List.nil_append, hns]
    change ((runGateInner (.streamArgs isAnd false true) (frame bs)).1,
        frameBody (frameBody [true, false]) ++
          (runGateInner (.streamArgs isAnd false true) (frame bs)).2) = _
    rw [runGateInner_streamNat isAnd bs true]
    simp only [↓reduceIte, ← frameBody_append]; rfl

private theorem runGateInner_streamArgs (isAnd : Bool) (args : List ℕ) :
    runGateInner (.streamArgs isAnd false true) (encList encNat args) =
      (.streamArgs isAnd false true,
        frameBody (frameBody (encList encNat (args.map (· + 1))))) := by
  induction args with
  | nil => rfl
  | cons u args ih =>
    simp only [encList_cons, List.map_cons, runGateInner_append,
      runGateInner_streamNat isAnd (encNat u) true, ↓reduceIte, natSuccT_run_encNat, ih,
      frameBody_append]

private theorem gateListStep_run_encGate (g : Boolean.Op × List ℕ) (rest : List Bool) :
    (runBoundedStep gateListStep (false, .readOp 0 false) (frame (Boolean.encGate g) ++ rest)).2 =
      frame (encRawComponent (gateToRawComp g)) ++
        (runBoundedStep gateListStep (false, .readOp 0 false) rest).2 := by
  rw [gateListStep_run_frame]
  change (runGateInner (.readOp 0 false)
      (frame (List.replicate g.1.toNat true) ++ encList encNat g.2)).2 ++
    gateInnerFinish (runGateInner (.readOp 0 false)
      (frame (List.replicate g.1.toNat true) ++ encList encNat g.2)).1 ++ _ = _
  rw [runGateInner_append]
  rcases g with ⟨(_ | _) | _ | _ | _, args⟩
  · have hop : runGateInner (.readOp 0 false) (frame []) =
        (.skip, frame (encRawComponent (constBoolComp false))) := rfl
    simp only [Boolean.Op.toNat, show List.replicate 0 true = [] from rfl, hop,
      runGateInner_skip, gateInnerFinish, gateToRawComp, List.append_nil]
  · have hop : runGateInner (.readOp 0 false) (frame [true]) =
        (.skip, frame (encRawComponent (constBoolComp true))) := rfl
    simp only [Boolean.Op.toNat, show List.replicate 1 true = [true] from rfl, hop,
      runGateInner_skip, gateInnerFinish, gateToRawComp, List.append_nil]
  · have hop : runGateInner (.readOp 0 false) (frame [true, true]) =
        (.skip, frame (encRawComponent (constBoolComp false))) := rfl
    simp only [Boolean.Op.toNat, show List.replicate 2 true = [true, true] from rfl, hop,
      runGateInner_skip, gateInnerFinish, gateToRawComp, List.append_nil]
  · have hop : runGateInner (.readOp 0 false) (frame [true, true, true]) =
        (.streamArgs true false true, frameBody binaryGateHeaderBits) := rfl
    simp only [Boolean.Op.toNat, show List.replicate 3 true = [true, true, true] from rfl, hop,
      runGateInner_streamArgs, gateInnerFinish, gateToRawComp, frame_encRawComponent_binaryGate,
      List.append_assoc]
  · have hop : runGateInner (.readOp 0 false) (frame [true, true, true, true]) =
        (.streamArgs false false true, frameBody binaryGateHeaderBits) := rfl
    simp only [Boolean.Op.toNat, show List.replicate 4 true = [true, true, true, true] from rfl,
      hop, runGateInner_streamArgs, gateInnerFinish, gateToRawComp,
      frame_encRawComponent_binaryGate, List.append_assoc]

private theorem computableInLogSpace_gateComps :
    ComputableInLogSpace (List.map gateToRawComp)
      (encList Boolean.encGate) (encList encRawComponent) :=
  computableInLogSpace_of_boundedStep (false, GateInner.readOp 0 false) gateListStep
    fun gates => by
      induction gates with
      | nil => rfl
      | cons g gates ih =>
        simp only [List.map_cons, encList_cons]
        rw [gateListStep_run_encGate, ← ih]

/-- **Logarithmic-space computability of the MCVP reduction:** `mcvpToRecArrival` is computable in
deterministic logarithmic space (indeed by composing constant-state transducers!). -/
theorem computableInLogSpace_mcvpToRecArrival :
    ComputableInLogSpace mcvpToRecArrival encMonotoneCircuitValue encRecursiveArrival := by
  let encRawIn := encPair (encPair encUnary Boolean.encCode) encBits
  have hview : ComputableInLogSpace
      (fun x : MonotoneCircuitValueInstance =>
        ((x.arity, (x.circuit.mapOp Monotone.toDeMorgan).code), List.ofFn x.input))
      encMonotoneCircuitValue encRawIn :=
    of_eq fun _ => rfl
  have hcode : ComputableInLogSpace
      (fun x : MonotoneCircuitValueInstance => (x.circuit.mapOp Monotone.toDeMorgan).code)
      encMonotoneCircuitValue Boolean.encCode :=
    (snd encUnary Boolean.encCode).comp ((fst _ encBits).comp hview)
  have hgates := (fst (encList Boolean.encGate) (encList encNat)).comp hcode
  have houts := (snd (encList Boolean.encGate) (encList encNat)).comp hcode
  have hinp := (snd _ encBits).comp hview
  have houtSucc := computableInLogSpace_natSucc.comp ((listHeadD 0).comp houts)
  have hwrap : ComputableInLogSpace
      (fun x : MonotoneCircuitValueInstance =>
        wrapperComp (((x.circuit.mapOp Monotone.toDeMorgan).code.2.headD 0) + 1))
      encMonotoneCircuitValue encRawComponent :=
    pair (const (3, (0, [1, 2])))
      (pair (listSingleton.comp houtSucc)
        (const ([(0, ((true, 0), (true, 0)))],
          [((0, 1), ((false, 1), (false, 1))), ((0, 2), ((false, 2), (false, 2)))])))
  have hinpC := computableInLogSpace_inpComps.comp hinp
  have hgateC := computableInLogSpace_gateComps.comp hgates
  have hallC := listAppend (listCons hwrap hinpC) hgateC
  exact (pair hallC (const 1)).congr fun _ => rfl

/-! ### 4. Headline Theorem 3.1 (`thm:loc:2ex-phard`) -/

/-- Logspace many-one reduction from `MonotoneCircuitValue` to `TwoExitRecursiveArrival`. -/
theorem monotoneCircuitValue_logSpaceReducible_twoExitRecursiveArrival :
    LogSpaceReducible encMonotoneCircuitValue encRecursiveArrival
      MonotoneCircuitValue TwoExitRecursiveArrival :=
  ⟨mcvpToRecArrival, computableInLogSpace_mcvpToRecArrival,
    fun x => (mcvpToRecArrival_mem_twoExit_iff x).symm⟩

/-- Logarithmic-space many-one reduction from `MonotoneCircuitValue` to `RecursiveArrival`. -/
theorem monotoneCircuitValue_logSpaceReducible_recursiveArrival :
    LogSpaceReducible encMonotoneCircuitValue encRecursiveArrival
      MonotoneCircuitValue RecursiveArrival :=
  ⟨mcvpToRecArrival, computableInLogSpace_mcvpToRecArrival,
    fun x => (mcvpToRecArrival_mem_iff x).symm⟩

/-- **Theorem 3.1 (`thm:loc:2ex-phard`, `local-rec-arrival.tex:92-94`):** the `2-exit Recursive
Arrival` problem is `P`-hard (under logarithmic-space many-one reductions). -/
theorem twoExitRecursiveArrival_logSpaceHard :
    LogSpaceHard @P encRecursiveArrival TwoExitRecursiveArrival :=
  MonotoneCircuitValue.logSpaceHard.trans
    monotoneCircuitValue_logSpaceReducible_twoExitRecursiveArrival

/-- Corollary of Theorem 3.1 under polynomial-time many-one reductions. -/
theorem twoExitRecursiveArrival_polyTimeHard :
    PolyTimeHard @P encRecursiveArrival TwoExitRecursiveArrival :=
  twoExitRecursiveArrival_logSpaceHard.polyTimeHard

/-- Unrestricted `Recursive Arrival` is `P`-hard under logarithmic-space many-one reductions. -/
theorem recursiveArrival_logSpaceHard :
    LogSpaceHard @P encRecursiveArrival RecursiveArrival :=
  MonotoneCircuitValue.logSpaceHard.trans
    monotoneCircuitValue_logSpaceReducible_recursiveArrival

/-- Unrestricted `Recursive Arrival` is `P`-hard under polynomial-time many-one reductions. -/
theorem recursiveArrival_polyTimeHard :
    PolyTimeHard @P encRecursiveArrival RecursiveArrival :=
  recursiveArrival_logSpaceHard.polyTimeHard

attribute [nolint defsWithUnderscore] boolExitNode constBoolComp wrapperComp binaryGateRetRules
  binaryGateComp gateToRawComp mcvpToRawRecInstance mcvpToRecArrival

end Papers.arxiv_2310_01004
