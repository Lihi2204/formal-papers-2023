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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2310_01004.FlowCheckSpec

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Section 4 (Part 3c): Polynomial-Time Certificates for Flow Checkers and Local Search

Proves multi-tape Turing machine polynomial-time computability (`ComputableInPolyTime`) of the
executable recursive switching-flow verifier, target-exit acceptance predicate, flow bit-width, and
local-search operators (`Adv`, `Prev`, `Val`) from `FlowCheck`, providing the complexity inputs for
Theorems 4.3 and 4.4 of Thomas Webster, *The Recursive Arrival Problem* (`arXiv:2310.01004`).

## Main results

* `computableInPolyTime_graphFinishedWitness`, `computableInPolyTime_isFinishedWitness`:
  polynomial-time verifiers for `SearchRecursiveArrival`.
* `computableInPolyTime_acceptTarget`: polynomial-time target-exit check on finished flows.
* `computableInPolyTime_graphFlowBitWidth`, `computableInPolyTime_flowBitWidth`:
  polynomial-time (unary) packed flow bit-width.
* `computableInPolyTime_graphAdvFlowBits`, `computableInPolyTime_graphPrevFlowBits`,
  `computableInPolyTime_graphValFlowBits`, `computableInPolyTime_advFlowBits`,
  `computableInPolyTime_prevFlowBits`, `computableInPolyTime_valFlowBits`: polynomial-time
  local-search operators `Adv`, `Prev`, and `Val`.
-/

public section

namespace Papers.arxiv_2310_01004

open Cslib.BitString
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Polynomial-Time Combinator Helpers -/

private abbrev RawCW : Type := List RawComponent × List Bool
/-- Injective binary encoding of raw component lists. -/
@[nolint defsWithUnderscore]
abbrev encComps : List RawComponent ↪ List Bool := encList encRawComponent
private abbrev encRV : RawVert ↪ List Bool := encPair encNat (encPair encNat encNat)
private abbrev encRE : RawEdge ↪ List Bool := encPair encRV encRV
private abbrev encRGE : RawGlobalEdge ↪ List Bool := encPair encNat encRE
private abbrev encCW : RawCW ↪ List Bool := encPair encComps encBits
private abbrev encCWN : (RawCW × ℕ) ↪ List Bool := encPair encCW encNat
private abbrev encCWU : (RawCW × ℕ) ↪ List Bool := encPair encCW encUnary
private abbrev encCN : (List RawComponent × ℕ) ↪ List Bool := encPair encComps encNat

private theorem poly_congr {α β : Type} {f g : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (hf : ComputableInPolyTime f encIn encOut) (h : ∀ x, g x = f x) :
    ComputableInPolyTime g encIn encOut := by
  have heq : g = f := funext h
  exact heq ▸ hf

private theorem pid {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun x : α => x) enc enc := ComputableInPolyTime.id'
private theorem pfst {γ α β : Type} {encIn : γ ↪ List Bool}
    {enc₁ : α ↪ List Bool} {enc₂ : β ↪ List Bool} {f : γ → α × β}
    (hf : ComputableInPolyTime f encIn (encPair enc₁ enc₂)) :
    ComputableInPolyTime (fun x => (f x).1) encIn enc₁ := (fst enc₁ enc₂).comp hf
private theorem psnd {γ α β : Type} {encIn : γ ↪ List Bool}
    {enc₁ : α ↪ List Bool} {enc₂ : β ↪ List Bool} {f : γ → α × β}
    (hf : ComputableInPolyTime f encIn (encPair enc₁ enc₂)) :
    ComputableInPolyTime (fun x => (f x).2) encIn enc₂ := (snd enc₁ enc₂).comp hf
private theorem pcomp {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {g : β → γ} {f : α → β}
    (hg : ComputableInPolyTime g encB encC) (hf : ComputableInPolyTime f encA encB) :
    ComputableInPolyTime (fun x => g (f x)) encA encC := hg.comp hf
private theorem pubin {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime f encIn encNat := unary_to_binary.comp hf
private theorem plen {γ α : Type} {encIn : γ ↪ List Bool} (encA : α ↪ List Bool)
    {f : γ → List α} (hf : ComputableInPolyTime f encIn (encList encA)) :
    ComputableInPolyTime (fun x => (f x).length) encIn encUnary := (length_list encA).comp hf
private theorem pnot {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Bool}
    (hf : ComputableInPolyTime f encIn encBool) :
    ComputableInPolyTime (fun x => !(f x)) encIn encBool := bool_not.comp hf
private theorem cnat {γ : Type} {encIn : γ ↪ List Bool} (n : ℕ) :
    ComputableInPolyTime (fun _ : γ => n) encIn encNat := const n
private theorem cunary {γ : Type} {encIn : γ ↪ List Bool} (n : ℕ) :
    ComputableInPolyTime (fun _ : γ => n) encIn encUnary := const n
private theorem cbool {γ : Type} {encIn : γ ↪ List Bool} (b : Bool) :
    ComputableInPolyTime (fun _ : γ => b) encIn encBool := const b

private theorem poly_iter_unary {α π : Type} (encIn : α ↪ List Bool) (encPar : π ↪ List Bool)
    {par : α → π} {count init bound : α → ℕ} (step : π → ℕ → ℕ)
    (hpar : ComputableInPolyTime par encIn encPar)
    (hcount : ComputableInPolyTime count encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encUnary)
    (hstep : ComputableInPolyTime (fun p : π × ℕ => step p.1 p.2) (encPair encPar encUnary)
      encUnary)
    (hbound : ComputableInPolyTime bound encIn encUnary)
    (hle : ∀ x i, init x ≤ bound x ∧ step (par x) i ≤ bound x) :
    ComputableInPolyTime (fun x => (step (par x))^[count x] (init x)) encIn encUnary := by
  refine iterateWith hpar hcount hinit hstep hbound.polyBounded fun x i _ => ?_
  simp only [encUnary_apply, List.length_replicate]
  rcases i with _ | i
  · exact (hle x 0).1
  · rw [Function.iterate_succ_apply']; exact (hle x _).2

private theorem poly_optElim {α β γ : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (encC : γ ↪ List Bool) {val : α → Option β} {fb : α → γ} (body : α → β → γ)
    (hval : ComputableInPolyTime val encA (encOption encB))
    (hfb : ComputableInPolyTime fb encA encC)
    (hbody : ComputableInPolyTime (fun p : α × β => body p.1 p.2) (encPair encA encB) encC) :
    ComputableInPolyTime (fun a => (val a).elim (fb a) (body a)) encA encC :=
  optionElimWithInput hval hfb hbody

private theorem poly_umul {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary) (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => a x * b x) encIn encUnary := unary_mul.comp (ha.prod hb)

private theorem poly_ite_prop {γ β : Type} {encIn : γ ↪ List Bool} {encOut : β ↪ List Bool}
    {P : γ → Prop} [∀ x, Decidable (P x)] {t e : γ → β}
    (hc : ComputableInPolyTime (fun x => decide (P x)) encIn encBool)
    (ht : ComputableInPolyTime t encIn encOut) (he : ComputableInPolyTime e encIn encOut) :
    ComputableInPolyTime (fun x => if P x then t x else e x) encIn encOut :=
  poly_congr (ite' hc ht he) fun x => by
    by_cases h : P x <;> simp [h]

private theorem poly_mkRV {γ : Type} {encIn : γ ↪ List Bool} {t a b : γ → ℕ}
    (ht : ComputableInPolyTime t encIn encNat)
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => (t x, (a x, b x))) encIn encRV := ht.prod (ha.prod hb)

private theorem list_getD_min_length {α : Type*} (xs : List α) (i : ℕ) (d : α) :
    xs.getD i d = xs.getD (min xs.length i) d := by
  by_cases h : i < xs.length
  · rw [Nat.min_eq_right h.le]
  · have hge : xs.length ≤ i := by omega
    rw [Nat.min_eq_left hge, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none hge, List.getElem?_eq_none le_rfl]

private theorem poly_getD_nat {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {idx : γ → ℕ}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encNat) (fallback : α) :
    ComputableInPolyTime (fun x => (list x).getD (idx x) fallback) encIn encA := by
  have hcl := binary_min_unary' ((length_list encA).comp hlist) hidx
  exact poly_congr (listGetDWithInput hlist hcl fallback) fun x =>
    list_getD_min_length (list x) (idx x) fallback

private theorem poly_getD_nat_dyn {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {idx : γ → ℕ} {fb : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hfb : ComputableInPolyTime fb encIn encA) (dummy : α) :
    ComputableInPolyTime (fun x => (list x).getD (idx x) (fb x)) encIn encA := poly_congr
    (ite' (unary_lt' hidx ((length_list encA).comp hlist))
      (listGetDWithInput hlist hidx dummy) hfb)
    fun x => by
      by_cases h : idx x < (list x).length
      · simp [h, List.getD_eq_getElem?_getD]
      · simp [h, List.getD_eq_getElem?_getD]

private theorem poly_getD_nat_bin_dyn {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {idx : γ → ℕ} {fb : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encNat)
    (hfb : ComputableInPolyTime fb encIn encA) (dummy : α) :
    ComputableInPolyTime (fun x => (list x).getD (idx x) (fb x)) encIn encA := by
  have hlen := (length_list encA).comp hlist
  have hcl := binary_min_unary' hlen hidx
  exact poly_congr
    (ite' (binary_lt' hidx (unary_to_binary.comp hlen))
      (listGetDWithInput hlist hcl dummy) hfb)
    fun x => by
      by_cases h : idx x < (list x).length
      · simp [h, Nat.min_eq_right h.le, List.getD_eq_getElem?_getD]
      · simp [h, List.getD_eq_getElem?_getD]

private theorem poly_mem_list {γ α : Type} [DecidableEq α] {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {elem : γ → α} {list : γ → List α}
    (helem : ComputableInPolyTime elem encIn encA)
    (hlist : ComputableInPolyTime list encIn (encList encA)) :
    ComputableInPolyTime (fun x => decide (elem x ∈ list x)) encIn encBool :=
  poly_congr (anyWith (decide_eq' (fst encA encA) (snd encA encA)) helem hlist) fun x => by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨elem x, h, rfl⟩, fun ⟨a, ha, he⟩ => he ▸ ha⟩

private theorem poly_binary_le {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => decide (a x ≤ b x)) encIn encBool :=
  poly_congr (bool_not.comp (binary_lt' hb ha)) fun _ => by
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, not_lt]

private theorem fixedBitsToNat_eq_binaryValue_reverse (bs : List Bool) :
    fixedBitsToNat bs = binaryValue bs.reverse := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [fixedBitsToNat_cons, ih, List.reverse_cons, binaryValue_snoc]
    cases b <;> simp only [Bool.toNat, Bool.cond_false, Bool.cond_true, ↓reduceIte,
      Bool.false_eq_true] <;> omega

private theorem poly_fixedBitsToNat : ComputableInPolyTime fixedBitsToNat encBits encNat :=
  poly_congr (bitsBinaryValue.comp bitsReverse) fixedBitsToNat_eq_binaryValue_reverse

private theorem poly_natToFixedBits_list {γ : Type} {encIn : γ ↪ List Bool} {W n : γ → ℕ}
    (hW : ComputableInPolyTime W encIn encUnary) (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => natToFixedBits (W x) (n x)) encIn (encList encBool) :=
  mapWith (binary_testBit (fst encNat encUnary) (snd encNat encUnary)) hn (unary_range' hW)

private theorem poly_readFlowSlice {γ : Type} {encIn : γ ↪ List Bool}
    {W idx : γ → ℕ} {w : γ → List Bool}
    (hW : ComputableInPolyTime W encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits)
    (hidx : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun x => readFlowSlice (W x) (w x) (idx x)) encIn encNat :=
  poly_fixedBitsToNat.comp (bitsTakeWithInput (bitsDropWithInput hw (poly_umul hidx hW)) hW)

/-! ### 2. Polynomial-Time Raw Component, Vertex, and Edge Enumerators -/

private theorem poly_rawNumNodes : ComputableInPolyTime rawNumNodes encRawComponent encUnary :=
  pfst (pfst (pid encRawComponent))

private theorem poly_rawEntry : ComputableInPolyTime rawEntry encRawComponent encNat :=
  pfst (psnd (pfst (pid encRawComponent)))

/-- Polynomial-time projection of the exit-node list `rawExits` from a raw component. -/
theorem poly_rawExits : ComputableInPolyTime rawExits encRawComponent (encList encNat) :=
  psnd (psnd (pfst (pid encRawComponent)))

private theorem poly_rawBoxLabels :
    ComputableInPolyTime rawBoxLabels encRawComponent (encList encNat) :=
  pfst (psnd (pid encRawComponent))

private theorem poly_rawNodeRules :
    ComputableInPolyTime rawNodeRules encRawComponent (encList encRawNodeRule) :=
  pfst (psnd (psnd (pid encRawComponent)))

private theorem poly_rawRetRules :
    ComputableInPolyTime rawRetRules encRawComponent (encList encRawRetRule) :=
  psnd (psnd (psnd (pid encRawComponent)))

private theorem poly_rawDestToVert : ComputableInPolyTime rawDestToVert encRawDest encRV :=
  ite' (fst encBool encNat)
    (poly_mkRV (cnat 1) (snd encBool encNat) (cnat 0))
    (poly_mkRV (cnat 0) (snd encBool encNat) (cnat 0))

private theorem poly_lookupNodeRule :
    ComputableInPolyTime (fun p : RawComponent × ℕ => lookupNodeRule p.1 p.2)
      (encPair encRawComponent encNat) (encPair encRawDest encRawDest) := by
  have h0 := pid (encPair encRawComponent encNat)
  have ht := pid (encPair encNat encRawNodeRule)
  have hf := findWith (decide_eq' (pfst (psnd ht)) (pfst ht))
    (psnd h0) (pcomp poly_rawNodeRules (pfst h0))
  have hb := pid (encPair (encPair encRawComponent encNat) encRawNodeRule)
  exact poly_congr
    (optionElimWithInput (body := fun _ r => r.2) hf
      (const ((false, 0), (false, 0))) (psnd (psnd hb)))
    fun p => by
      simp only [lookupNodeRule_apply]
      cases (rawNodeRules p.1).find? _ <;> rfl

private theorem poly_lookupRetRule :
    ComputableInPolyTime (fun p : RawComponent × (ℕ × ℕ) => lookupRetRule p.1 p.2.1 p.2.2)
      (encPair encRawComponent (encPair encNat encNat)) (encPair encRawDest encRawDest) := by
  have h0 := pid (encPair encRawComponent (encPair encNat encNat))
  have ht := pid (encPair (encPair encNat encNat) encRawRetRule)
  have hf := findWith (decide_eq' (pfst (psnd ht)) (pfst ht))
    (psnd h0) (pcomp poly_rawRetRules (pfst h0))
  have hb := pid (encPair (encPair encRawComponent (encPair encNat encNat)) encRawRetRule)
  exact poly_congr
    (optionElimWithInput (body := fun _ r => r.2) hf
      (const ((false, 0), (false, 0))) (psnd (psnd hb)))
    fun p => by
      simp only [lookupRetRule_apply]
      cases (rawRetRules p.1).find? _ <;> rfl

private theorem poly_rawCalleeExits :
    ComputableInPolyTime (fun p : (List RawComponent × ℕ) × ℕ => rawCalleeExits p.1.1 p.1.2 p.2)
      (encPair encCN encNat) (encList encNat) := by
  have h0 := pid (encPair encCN encNat)
  have hcomps := pfst (pfst h0)
  have hl := psnd (pfst h0)
  have hb := psnd h0
  have hc := poly_getD_nat hcomps hl defaultRawComp
  have hcal := poly_getD_nat (pcomp poly_rawBoxLabels hc) hb 0
  exact pcomp poly_rawExits (poly_getD_nat hcomps hcal defaultRawComp)

private theorem poly_rawBoxEdgeList :
    ComputableInPolyTime (fun p : (List RawComponent × ℕ) × ℕ => rawBoxEdgeList p.1.1 p.1.2 p.2)
      (encPair encCN encNat) (encList encRE) := mapWith
    ((poly_mkRV (cnat 1) (fst encNat encNat) (cnat 0)).prod
      (poly_mkRV (cnat 2) (fst encNat encNat) (snd encNat encNat)))
    (psnd (pid (encPair encCN encNat))) poly_rawCalleeExits

private theorem poly_rawVertList :
    ComputableInPolyTime (fun p : List RawComponent × ℕ => rawVertList p.1 p.2)
      encCN (encList encRV) := by
  have h0 := pid encCN
  have hc := poly_getD_nat (pfst h0) (psnd h0) defaultRawComp
  have hnodes := mapWith
    (poly_mkRV (cnat 0) (pubin (snd encBool encUnary)) (cnat 0))
    (cbool false) (unary_range' (pcomp poly_rawNumNodes hc))
  have hblen := plen encNat (pcomp poly_rawBoxLabels hc)
  have hcalls := mapWith
    (poly_mkRV (cnat 1) (pubin (snd encBool encUnary)) (cnat 0))
    (cbool false) (unary_range' hblen)
  have hretStep : ComputableInPolyTime
      (fun q : (List RawComponent × ℕ) × ℕ =>
        (rawCalleeExits q.1.1 q.1.2 q.2).map fun d => ((2 : ℕ), (q.2, d)))
      (encPair encCN encUnary) (encList encRV) := by
    have hq := pid (encPair encCN encUnary)
    have hb_nat := pubin (psnd hq)
    have hce := pcomp poly_rawCalleeExits ((pfst hq).prod hb_nat)
    exact mapWith (poly_mkRV (cnat 2) (fst encNat encNat) (snd encNat encNat)) hb_nat hce
  have hrets := flatMapWith hretStep h0 (unary_range' hblen)
  exact poly_congr
    (pcomp (listAppend encRV) ((pcomp (listAppend encRV) (hnodes.prod hcalls)).prod hrets))
    fun _ => rfl

private theorem poly_pairOrSingle :
    ComputableInPolyTime (fun p : RawEdge × RawEdge => if p.1 = p.2 then [p.1] else [p.1, p.2])
      (encPair encRE encRE) (encList encRE) := by
  have h1 := pcomp (cons encRE) ((fst encRE encRE).prod (const ([] : List RawEdge)))
  have h2 := pcomp (cons encRE) ((fst encRE encRE).prod
    (pcomp (cons encRE) ((snd encRE encRE).prod (const ([] : List RawEdge)))))
  exact poly_ite_prop (decide_eq' (fst encRE encRE) (snd encRE encRE)) h1 h2

private theorem poly_rawCompEdges :
    ComputableInPolyTime (fun p : List RawComponent × ℕ => rawCompEdges p.1 p.2)
      encCN (encList encRE) := by
  have h0 := pid encCN
  have hc := poly_getD_nat (pfst h0) (psnd h0) defaultRawComp
  have hsrcNodes := filterWith
    (pnot (poly_mem_list (pubin (snd encRawComponent encUnary))
      (pcomp poly_rawExits (fst encRawComponent encUnary))))
    hc (unary_range' (pcomp poly_rawNumNodes hc))
  have hnodeStep : ComputableInPolyTime
      (fun q : RawComponent × ℕ => let pr := lookupNodeRule q.1 q.2
        let e0 : RawEdge := ((0, (q.2, 0)), rawDestToVert pr.1)
        let e1 : RawEdge := ((0, (q.2, 0)), rawDestToVert pr.2)
        if e0 = e1 then [e0] else [e0, e1])
      (encPair encRawComponent encUnary) (encList encRE) := by
    have hq := pid (encPair encRawComponent encUnary)
    have hn := pubin (psnd hq)
    have hpr := pcomp poly_lookupNodeRule ((pfst hq).prod hn)
    have hu := poly_mkRV (cnat 0) hn (cnat 0)
    have he0 := hu.prod (pcomp poly_rawDestToVert (pfst hpr))
    have he1 := hu.prod (pcomp poly_rawDestToVert (psnd hpr))
    exact pcomp poly_pairOrSingle (he0.prod he1)
  have hnodeE := flatMapWith hnodeStep hc hsrcNodes
  have hblen := plen encNat (pcomp poly_rawBoxLabels hc)
  have hretInner : ComputableInPolyTime
      (fun r : (RawComponent × ℕ) × ℕ => let pr := lookupRetRule r.1.1 r.1.2 r.2
        let e0 : RawEdge := ((2, (r.1.2, r.2)), rawDestToVert pr.1)
        let e1 : RawEdge := ((2, (r.1.2, r.2)), rawDestToVert pr.2)
        if e0 = e1 then [e0] else [e0, e1])
      (encPair (encPair encRawComponent encNat) encNat) (encList encRE) := by
    have hr := pid (encPair (encPair encRawComponent encNat) encNat)
    have hc' := pfst (pfst hr)
    have hb' := psnd (pfst hr)
    have hd' := psnd hr
    have hpr := pcomp poly_lookupRetRule (hc'.prod (hb'.prod hd'))
    have hu := poly_mkRV (cnat 2) hb' hd'
    have he0 := hu.prod (pcomp poly_rawDestToVert (pfst hpr))
    have he1 := hu.prod (pcomp poly_rawDestToVert (psnd hpr))
    exact pcomp poly_pairOrSingle (he0.prod he1)
  have hretOuter : ComputableInPolyTime
      (fun q : (List RawComponent × ℕ) × ℕ => (rawCalleeExits q.1.1 q.1.2 q.2).flatMap fun d =>
          let pr := lookupRetRule (q.1.1.getD q.1.2 defaultRawComp) q.2 d
          let e0 : RawEdge := ((2, (q.2, d)), rawDestToVert pr.1)
          let e1 : RawEdge := ((2, (q.2, d)), rawDestToVert pr.2)
          if e0 = e1 then [e0] else [e0, e1]) (encPair encCN encUnary) (encList encRE) := by
    have hq := pid (encPair encCN encUnary)
    have hb := pubin (psnd hq)
    have hcq := poly_getD_nat (pfst (pfst hq)) (psnd (pfst hq)) defaultRawComp
    exact flatMapWith hretInner (hcq.prod hb) (pcomp poly_rawCalleeExits ((pfst hq).prod hb))
  have hretE := flatMapWith hretOuter h0 (unary_range' hblen)
  have hq0 := pid (encPair encCN encUnary)
  have hboxE := flatMapWith
    (pcomp poly_rawBoxEdgeList ((pfst hq0).prod (pubin (psnd hq0))))
    h0 (unary_range' hblen)
  exact poly_congr
    (pcomp (listAppend encRE) ((pcomp (listAppend encRE) (hnodeE.prod hretE)).prod hboxE))
    fun _ => rfl

private theorem poly_rawAllEdges :
    ComputableInPolyTime rawAllEdges encComps (encList encRGE) := by
  have hstep : ComputableInPolyTime
      (fun p : List RawComponent × ℕ => (rawCompEdges p.1 p.2).map fun e => (p.2, e))
      (encPair encComps encUnary) (encList encRGE) := by
    have hl := pubin (snd encComps encUnary)
    exact mapWith ((fst encNat encRE).prod (snd encNat encRE)) hl
      (pcomp poly_rawCompEdges ((fst encComps encUnary).prod hl))
  exact flatMapWith hstep (pid encComps) (unary_range' (length_list encRawComponent))

private theorem poly_rawMaxVerts : ComputableInPolyTime rawMaxVerts encComps encUnary := by
  let allV (comps : List RawComponent) : List RawVert :=
    (List.range comps.length).flatMap fun l => rawVertList comps l
  have hallV : ComputableInPolyTime allV encComps (encList encRV) :=
    flatMapWith (pcomp poly_rawVertList ((fst encComps encUnary).prod
      (pubin (snd encComps encUnary))))
      (pid encComps) (unary_range' (length_list encRawComponent))
  have hbd : ComputableInPolyTime (fun comps => (allV comps).length) encComps encUnary :=
    plen encRV hallV
  have hq := pid (encPair (encPair encComps encUnary) encUnary)
  have hstep : ComputableInPolyTime
      (fun q : (List RawComponent × ℕ) × ℕ => max q.1.2 (rawVertList q.1.1 q.2).length)
      (encPair (encPair encComps encUnary) encUnary) encUnary :=
    pcomp unary_max ((psnd (pfst hq)).prod
      (plen encRV (poly_rawVertList.comp
        ((pfst (pfst hq)).prod (pubin (psnd hq))))))
  refine foldlWith (step := fun comps a l => max a (rawVertList comps l).length)
    (pid encComps) (unary_range' (length_list encRawComponent))
    (cunary 0) hstep hbd.polyBounded
    fun comps i _ => ?_
  simp only [encUnary_apply, List.length_replicate]
  have hle_each : ∀ l ∈ (List.range comps.length).take i,
      (rawVertList comps l).length ≤ (allV comps).length := by
    intro l hl
    have hlr : l ∈ List.range comps.length := List.mem_of_mem_take hl
    simp only [allV, List.length_flatMap]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨l, hlr, rfl⟩)
  have hfold : ∀ (xs : List ℕ) (acc : ℕ), acc ≤ (allV comps).length →
      (∀ l ∈ xs, (rawVertList comps l).length ≤ (allV comps).length) →
      xs.foldl (fun a l => max a (rawVertList comps l).length) acc ≤ (allV comps).length := by
    intro xs; induction xs with
    | nil => intro acc ha _; exact ha
    | cons x xs ih =>
      intro acc ha hx
      exact ih _ (Nat.max_le.mpr ⟨ha, hx x List.mem_cons_self⟩)
        fun l hl => hx l (List.mem_cons_of_mem x hl)
  exact hfold _ 0 (Nat.zero_le _) hle_each

private theorem poly_rawCoordBits : ComputableInPolyTime rawCoordBits encComps encUnary :=
  unary_add' (poly_umul (cunary 2) poly_rawMaxVerts) (cunary 2)

private theorem poly_rawFlowBitWidth : ComputableInPolyTime rawFlowBitWidth encComps encUnary :=
  poly_umul (plen encRGE poly_rawAllEdges) poly_rawCoordBits

private theorem poly_rawMaxFlowBound : ComputableInPolyTime rawMaxFlowBound encComps encNat :=
  binary_add' (pcomp binary_two_pow (poly_umul (cunary 2) poly_rawMaxVerts)) (cnat 1)

private theorem poly_rawCompOverflowBound :
    ComputableInPolyTime (fun p : List RawComponent × ℕ => rawCompOverflowBound p.1 p.2)
      encCN encNat := pcomp binary_two_pow (poly_umul (cunary 2) (plen encRV poly_rawVertList))

/-! ### 3. Polynomial-Time Flow Evaluators and Component Switching-Flow Checkers -/

private theorem poly_rawEdgeFlow :
    ComputableInPolyTime (fun p : ((RawCW) × ℕ) × RawEdge =>
        rawEdgeFlow p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair encCWN encRE) encNat := by
  have h0 := pid (encPair encCWN encRE)
  have hcomps := pfst (pfst (pfst h0))
  have hw := psnd (pfst (pfst h0))
  have hge := (psnd (pfst h0)).prod (psnd h0)
  have hzip := pcomp (zipIdx encRGE) (pcomp poly_rawAllEdges hcomps)
  have ht := pid (encPair encRGE (encPair encRGE encUnary))
  have hf := findWith (decide_eq' (pfst (psnd ht)) (pfst ht)) hge hzip
  have hb := pid (encPair (encPair encCWN encRE) (encPair encRGE encUnary))
  exact poly_congr
    (optionElimWithInput (body := fun p pr => readFlowSlice (rawCoordBits p.1.1.1) p.1.1.2 pr.2)
      hf (cnat 0)
      (poly_readFlowSlice (pcomp poly_rawCoordBits (pcomp hcomps (pfst hb)))
        (pcomp hw (pfst hb)) (psnd (psnd hb))))
    fun p => by
      simp only [rawEdgeFlow_apply]
      cases (rawAllEdges p.1.1.1).zipIdx.find? _ <;> rfl

private theorem poly_rawCheckValidFlow :
    ComputableInPolyTime (fun p : RawCW => rawCheckValidFlow p.1 p.2) encCW encBool := by
  have h0 := pid encCW
  have hlenOk := decide_eq' (pcomp length_bits (psnd h0)) (pcomp poly_rawFlowBitWidth (pfst h0))
  have ht := pid encCWU
  have htest := poly_binary_le
    (poly_readFlowSlice (pcomp poly_rawCoordBits (pfst (pfst ht))) (psnd (pfst ht)) (psnd ht))
    (pcomp poly_rawMaxFlowBound (pfst (pfst ht)))
  have hallOk := allWith htest h0
    (unary_range' (plen encRGE (pcomp poly_rawAllEdges (pfst h0))))
  exact poly_congr (bool_and' hlenOk hallOk) fun _ => rfl

private theorem poly_rawCheckCompZero :
    ComputableInPolyTime (fun p : (RawCW) × ℕ => rawCheckCompZero p.1.1 p.1.2 p.2)
      encCWN encBool := by
  have h0 := pid encCWN
  exact poly_congr
    (allWith (decide_eq' poly_rawEdgeFlow (cnat 0)) h0
      (pcomp poly_rawCompEdges ((pfst (pfst h0)).prod (psnd h0)))) fun _ => rfl

private theorem poly_rawCheckAllZero :
    ComputableInPolyTime (fun p : RawCW => rawCheckAllZero p.1 p.2) encCW encBool := by
  have ht := pid encCWU
  exact poly_congr
    (allWith
      (decide_eq' (poly_readFlowSlice (pcomp poly_rawCoordBits (pfst (pfst ht)))
        (psnd (pfst ht)) (psnd ht)) (cnat 0))
      (pid encCW)
      (unary_range' (plen encRGE (pcomp poly_rawAllEdges (fst encComps encBits))))) fun _ => rfl

private theorem poly_rawValFlow :
    ComputableInPolyTime (fun p : RawCW => rawValFlow p.1 p.2) encCW encNat := by
  have ht := pid encCWU
  exact poly_congr
    (ite' poly_rawCheckValidFlow
      (pcomp binary_sum (mapWith
        (poly_readFlowSlice (pcomp poly_rawCoordBits (pfst (pfst ht)))
          (psnd (pfst ht)) (psnd ht))
        (pid encCW)
        (unary_range' (plen encRGE (pcomp poly_rawAllEdges (fst encComps encBits))))))
      (cnat 0)) fun _ => rfl

private theorem poly_rawInFlow :
    ComputableInPolyTime (fun p : ((RawCW) × ℕ) × RawVert => rawInFlow p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair encCWN encRV) encNat := by
  have h0 := pid (encPair encCWN encRV)
  have hcl := (pfst (pfst (pfst h0))).prod (psnd (pfst h0))
  have ht := pid (encPair encRV encRE)
  have hfilt := filterWith (decide_eq' (psnd (psnd ht)) (pfst ht))
    (psnd h0) (pcomp poly_rawCompEdges hcl)
  exact poly_congr (pcomp binary_sum (mapWith poly_rawEdgeFlow (pfst h0) hfilt)) fun _ => rfl

private theorem poly_rawOutFlow :
    ComputableInPolyTime (fun p : ((RawCW) × ℕ) × RawVert => rawOutFlow p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair encCWN encRV) encNat := by
  have h0 := pid (encPair encCWN encRV)
  have hcl := (pfst (pfst (pfst h0))).prod (psnd (pfst h0))
  have ht := pid (encPair encRV encRE)
  have hfilt := filterWith (decide_eq' (pfst (psnd ht)) (pfst ht))
    (psnd h0) (pcomp poly_rawCompEdges hcl)
  exact poly_congr (pcomp binary_sum (mapWith poly_rawEdgeFlow (pfst h0) hfilt)) fun _ => rfl

private theorem poly_rawEntryVert :
    ComputableInPolyTime (fun p : List RawComponent × ℕ => rawEntryVert p.1 p.2) encCN encRV :=
  poly_mkRV (cnat 0)
    (pcomp poly_rawEntry (poly_getD_nat (fst encComps encNat) (snd encComps encNat) defaultRawComp))
    (cnat 0)

private theorem poly_rawCurrVert :
    ComputableInPolyTime (fun p : (RawCW) × ℕ => rawCurrVert p.1.1 p.1.2 p.2)
      encCWN encRV := by
  have h0 := pid encCWN
  have hcl := (pfst (pfst h0)).prod (psnd h0)
  have ho := pcomp poly_rawEntryVert hcl
  have hio := pcomp poly_rawInFlow (h0.prod ho)
  have hoo := pcomp poly_rawOutFlow (h0.prod ho)
  have hf := findWith
    (decide_eq' poly_rawInFlow (binary_add' poly_rawOutFlow (cnat 1)))
    h0 (pcomp poly_rawVertList hcl)
  exact poly_congr (ite' (decide_eq' hio hoo) ho (pcomp (optionGetD encRV) (hf.prod ho)))
    fun _ => rfl

private theorem poly_rawConsTest :
    ComputableInPolyTime (fun q : ((RawCW × ℕ) × (RawVert × RawVert)) × RawVert =>
        decide (rawInFlow q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2 + (if q.2 = q.1.2.1 then 1 else 0) =
          rawOutFlow q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2 + (if q.2 = q.1.2.2 then 1 else 0)))
      (encPair (encPair encCWN (encPair encRV encRV)) encRV) encBool := by
  have hq := pid (encPair (encPair encCWN (encPair encRV encRV)) encRV)
  have hpv := (pfst (pfst hq)).prod (psnd hq)
  have hod := psnd (pfst hq)
  have h1 := poly_ite_prop (decide_eq' (psnd hq) (pfst hod)) (cnat 1) (cnat 0)
  have h2 := poly_ite_prop (decide_eq' (psnd hq) (psnd hod)) (cnat 1) (cnat 0)
  exact poly_congr
    (decide_eq' (binary_add' (poly_rawInFlow.comp hpv) h1)
      (binary_add' (poly_rawOutFlow.comp hpv) h2))
    fun _ => by dsimp only [Function.comp_apply]

private theorem poly_rawParCheck :
    ComputableInPolyTime (fun q : ((RawCW × ℕ) × RawVert) × (RawDest × RawDest) =>
        let v0 := rawDestToVert q.2.1
        let v1 := rawDestToVert q.2.2
        let x0 := rawEdgeFlow q.1.1.1.1 q.1.1.1.2 q.1.1.2 (q.1.2, v0)
        let x1 := rawEdgeFlow q.1.1.1.1 q.1.1.1.2 q.1.1.2 (q.1.2, v1)
        decide (v0 = v1) || decide (x1 = x0) || decide (x0 = x1 + 1))
      (encPair (encPair encCWN encRV) (encPair encRawDest encRawDest)) encBool := by
  have hq := pid (encPair (encPair encCWN encRV) (encPair encRawDest encRawDest))
  have hp := pfst (pfst hq)
  have hu := psnd (pfst hq)
  have hv0 := poly_rawDestToVert.comp (pfst (psnd hq))
  have hv1 := poly_rawDestToVert.comp (psnd (psnd hq))
  have hx0 := poly_rawEdgeFlow.comp (hp.prod (hu.prod hv0))
  have hx1 := poly_rawEdgeFlow.comp (hp.prod (hu.prod hv1))
  exact poly_congr
    (bool_or' (bool_or' (decide_eq' hv0 hv1) (decide_eq' hx1 hx0))
      (decide_eq' hx0 (binary_add' hx1 (cnat 1))))
    fun _ => by dsimp only [Function.comp_apply]

private theorem poly_rawNodeParTest :
    ComputableInPolyTime (fun q : ((RawCW × ℕ) × RawComponent) × ℕ =>
        let pr := lookupNodeRule q.1.2 q.2
        let v0 := rawDestToVert pr.1
        let v1 := rawDestToVert pr.2
        let x0 := rawEdgeFlow q.1.1.1.1 q.1.1.1.2 q.1.1.2 ((0, (q.2, 0)), v0)
        let x1 := rawEdgeFlow q.1.1.1.1 q.1.1.1.2 q.1.1.2 ((0, (q.2, 0)), v1)
        decide (v0 = v1) || decide (x1 = x0) || decide (x0 = x1 + 1))
      (encPair (encPair encCWN encRawComponent) encUnary) encBool := by
  have hq := pid (encPair (encPair encCWN encRawComponent) encUnary)
  have hn := pubin (psnd hq)
  have hpr := poly_lookupNodeRule.comp ((psnd (pfst hq)).prod hn)
  exact poly_congr
    (poly_rawParCheck.comp (((pfst (pfst hq)).prod (poly_mkRV (cnat 0) hn (cnat 0))).prod hpr))
    fun _ => by dsimp only [Function.comp_apply]

private theorem poly_rawRetParInner :
    ComputableInPolyTime (fun r : (((RawCW × ℕ) × RawComponent) × ℕ) × ℕ =>
        let pr := lookupRetRule r.1.1.2 r.1.2 r.2
        let v0 := rawDestToVert pr.1
        let v1 := rawDestToVert pr.2
        let x0 := rawEdgeFlow r.1.1.1.1.1 r.1.1.1.1.2 r.1.1.1.2 ((2, (r.1.2, r.2)), v0)
        let x1 := rawEdgeFlow r.1.1.1.1.1 r.1.1.1.1.2 r.1.1.1.2 ((2, (r.1.2, r.2)), v1)
        decide (v0 = v1) || decide (x1 = x0) || decide (x0 = x1 + 1))
      (encPair (encPair (encPair encCWN encRawComponent) encNat) encNat) encBool := by
  have hr := pid (encPair (encPair (encPair encCWN encRawComponent) encNat) encNat)
  have hb := psnd (pfst hr)
  have hdx := psnd hr
  have hpr := poly_lookupRetRule.comp ((psnd (pfst (pfst hr))).prod (hb.prod hdx))
  exact poly_congr
    (poly_rawParCheck.comp (((pfst (pfst (pfst hr))).prod (poly_mkRV (cnat 2) hb hdx)).prod hpr))
    fun _ => by dsimp only [Function.comp_apply]

private theorem poly_rawRetParOuter :
    ComputableInPolyTime (fun q : ((RawCW × ℕ) × RawComponent) × ℕ =>
        (rawCalleeExits q.1.1.1.1 q.1.1.2 q.2).all fun dx =>
          let pr := lookupRetRule q.1.2 q.2 dx
          let v0 := rawDestToVert pr.1
          let v1 := rawDestToVert pr.2
          let x0 := rawEdgeFlow q.1.1.1.1 q.1.1.1.2 q.1.1.2 ((2, (q.2, dx)), v0)
          let x1 := rawEdgeFlow q.1.1.1.1 q.1.1.1.2 q.1.1.2 ((2, (q.2, dx)), v1)
          decide (v0 = v1) || decide (x1 = x0) || decide (x0 = x1 + 1))
      (encPair (encPair encCWN encRawComponent) encUnary) encBool := by
  have hq := pid (encPair (encPair encCWN encRawComponent) encUnary)
  have hb := pubin (psnd hq)
  have hp := pfst (pfst hq)
  exact poly_congr
    (allWith poly_rawRetParInner ((pfst hq).prod hb)
      (poly_rawCalleeExits.comp (((pfst (pfst hp)).prod (psnd hp)).prod hb)))
    fun _ => by dsimp only [Function.comp_apply]

private theorem poly_rawCompBoxTest :
    ComputableInPolyTime (fun q : (RawCW × ℕ) × ℕ =>
        decide (((rawBoxEdgeList q.1.1.1 q.1.2 q.2).filter fun e =>
          decide (0 < rawEdgeFlow q.1.1.1 q.1.1.2 q.1.2 e)).length ≤ 1))
      (encPair encCWN encUnary) encBool := by
  have hq := pid (encPair encCWN encUnary)
  have hp := pfst hq
  have hfilt := filterWith (binary_pos.comp poly_rawEdgeFlow) hp
    (poly_rawBoxEdgeList.comp (((pfst (pfst hp)).prod (psnd hp)).prod (pubin (psnd hq))))
  exact poly_congr (unary_le' (plen encRE hfilt) (cunary 1))
    fun _ => by dsimp only [Function.comp_apply]

private theorem poly_rawCheckCompSF :
    ComputableInPolyTime (fun p : RawCW × ℕ => rawCheckCompSF p.1.1 p.1.2 p.2) encCWN encBool := by
  have h0 := pid encCWN
  have hcl := (pfst (pfst h0)).prod (psnd h0)
  have hc := poly_getD_nat (pfst (pfst h0)) (psnd h0) defaultRawComp
  have ho := poly_rawEntryVert.comp hcl
  have hconsOk := allWith poly_rawConsTest (h0.prod (ho.prod poly_rawCurrVert))
    (poly_rawVertList.comp hcl)
  have hsrcNodes := filterWith
    (pnot (poly_mem_list (pubin (snd encRawComponent encUnary))
      (poly_rawExits.comp (fst encRawComponent encUnary))))
    hc (unary_range' (poly_rawNumNodes.comp hc))
  have hnodeParOk := allWith poly_rawNodeParTest (h0.prod hc) hsrcNodes
  have hblen := unary_range' (plen encNat (poly_rawBoxLabels.comp hc))
  have hretParOk := allWith poly_rawRetParOuter (h0.prod hc) hblen
  have hboxOk := allWith poly_rawCompBoxTest h0 hblen
  have hentryOk := bool_or' (pnot (decide_eq' poly_rawCurrVert ho)) poly_rawCheckCompZero
  exact poly_congr
    (bool_and' (bool_and' (bool_and' (bool_and' hconsOk hnodeParOk) hretParOk) hboxOk) hentryOk)
    fun _ => by simp only [rawCheckCompSF_apply]; dsimp only [Function.comp_apply]; rfl

private theorem poly_rawRecBoxInner :
    ComputableInPolyTime (fun r : ((RawCW × ℕ) × (ℕ × ℕ)) × ℕ =>
        decide (rawEdgeFlow r.1.1.1.1 r.1.1.1.2 r.1.1.2 ((1, (r.1.2.1, 0)), (2, (r.1.2.1, r.2))) =
            0) ||
          decide (rawCurrVert r.1.1.1.1 r.1.1.1.2 r.1.2.2 = (0, (r.2, 0))))
      (encPair (encPair encCWN (encPair encNat encNat)) encNat) encBool := by
  have hr := pid (encPair (encPair encCWN (encPair encNat encNat)) encNat)
  have hp := pfst (pfst hr)
  have hb := pfst (psnd (pfst hr))
  have hcal := psnd (psnd (pfst hr))
  have hd := psnd hr
  have he := (poly_mkRV (cnat 1) hb (cnat 0)).prod (poly_mkRV (cnat 2) hb hd)
  exact poly_congr
    (bool_or' (decide_eq' (poly_rawEdgeFlow.comp (hp.prod he)) (cnat 0))
      (decide_eq' (poly_rawCurrVert.comp ((pfst hp).prod hcal))
        (poly_mkRV (cnat 0) hd (cnat 0)))) fun _ => rfl

private theorem poly_rawRecBoxMid :
    ComputableInPolyTime (fun q : (RawCW × ℕ) × ℕ =>
        let c := q.1.1.1.getD q.1.2 defaultRawComp
        let cal := (rawBoxLabels c).getD q.2 0
        (rawCalleeExits q.1.1.1 q.1.2 q.2).all fun d =>
          decide (rawEdgeFlow q.1.1.1 q.1.1.2 q.1.2 ((1, (q.2, 0)), (2, (q.2, d))) = 0) ||
          decide (rawCurrVert q.1.1.1 q.1.1.2 cal = (0, (d, 0))))
      (encPair encCWN encUnary) encBool := by
  have hq := pid (encPair encCWN encUnary)
  have hp := pfst hq
  have hb := pubin (psnd hq)
  have hcl := (pfst (pfst hp)).prod (psnd hp)
  have hc := poly_getD_nat (pfst (pfst hp)) (psnd hp) defaultRawComp
  have hcal := poly_getD_nat (poly_rawBoxLabels.comp hc) hb 0
  exact poly_congr
    (allWith poly_rawRecBoxInner (hp.prod (hb.prod hcal)) (poly_rawCalleeExits.comp (hcl.prod hb)))
    fun _ => rfl

private theorem poly_rawRecBoxTop :
    ComputableInPolyTime (fun p : RawCW × ℕ =>
        let c := p.1.1.getD p.2 defaultRawComp
        (List.range (rawBoxLabels c).length).all fun b =>
          let cal := (rawBoxLabels c).getD b 0
          (rawCalleeExits p.1.1 p.2 b).all fun d =>
            decide (rawEdgeFlow p.1.1 p.1.2 p.2 ((1, (b, 0)), (2, (b, d))) = 0) ||
            decide (rawCurrVert p.1.1 p.1.2 cal = (0, (d, 0))))
      encCWU encBool := by
  have ht0 := pid encCWU
  have hl := pubin (psnd ht0)
  have hc := poly_getD_nat (pfst (pfst ht0)) hl defaultRawComp
  exact poly_congr
    (allWith poly_rawRecBoxMid ((pfst ht0).prod hl)
      (unary_range' (plen encNat (poly_rawBoxLabels.comp hc))))
    fun _ => rfl

private theorem poly_rawCheckRecSF :
    ComputableInPolyTime (fun p : RawCW => rawCheckRecSF p.1 p.2) encCW encBool := by
  have hk := plen encRawComponent (fst encComps encBits)
  have ht0 := pid encCWU
  have h1 := allWith (poly_rawCheckCompSF.comp ((pfst ht0).prod (pubin (psnd ht0))))
    (pid encCW) (unary_range' hk)
  exact poly_congr (bool_and' h1 (allWith poly_rawRecBoxTop (pid encCW) (unary_range' hk)))
    fun _ => rfl

/-! ### 4. Polynomial-Time Last-Used-Edge and Run-Like Switching-Flow Checkers -/

private theorem poly_rawSourceSuccs :
    ComputableInPolyTime (fun p : (List RawComponent × ℕ) × RawVert =>
        rawSourceSuccs p.1.1 p.1.2 p.2)
      (encPair encCN encRV) (encOption (encPair encRV encRV)) := by
  have h0 := pid (encPair encCN encRV)
  have hc := poly_getD_nat (pfst (pfst h0)) (psnd (pfst h0)) defaultRawComp
  have hu := psnd h0
  have htag := pfst hu
  have ha := pfst (psnd hu)
  have hb := psnd (psnd hu)
  have hnone : ComputableInPolyTime (fun _ => (none : Option (RawVert × RawVert)))
      (encPair encCN encRV) (encOption (encPair encRV encRV)) := const none
  have hpr0 := pcomp poly_lookupNodeRule (hc.prod ha)
  have hsome0 := (optionSome (encPair encRV encRV)).comp
    ((pcomp poly_rawDestToVert (pfst hpr0)).prod (pcomp poly_rawDestToVert (psnd hpr0)))
  have hpr2 := pcomp poly_lookupRetRule (hc.prod (ha.prod hb))
  have hsome2 := (optionSome (encPair encRV encRV)).comp
    ((pcomp poly_rawDestToVert (pfst hpr2)).prod (pcomp poly_rawDestToVert (psnd hpr2)))
  have hbr0 := ite'
    (bool_and' (binary_lt' ha (pubin (pcomp poly_rawNumNodes hc)))
      (pnot (poly_mem_list ha (pcomp poly_rawExits hc))))
    hsome0 hnone
  have hbr2 := ite'
    (bool_and' (binary_lt' ha (unary_to_binary.comp
        (plen encNat (pcomp poly_rawBoxLabels hc))))
      (poly_mem_list hb (pcomp poly_rawCalleeExits ((pfst h0).prod ha))))
    hsome2 hnone
  exact poly_congr
    (poly_ite_prop (decide_eq' htag (cnat 0)) hbr0
      (poly_ite_prop (decide_eq' htag (cnat 2)) hbr2 hnone))
    fun p => by simp only [rawSourceSuccs_apply]; simp only [Bool.decide_and]; rfl

private theorem poly_rawCompLueBody :
    ComputableInPolyTime (fun q : ((RawCW × ℕ) × RawVert) × (RawVert × RawVert) =>
        let x0 := rawEdgeFlow q.1.1.1.1 q.1.1.1.2 q.1.1.2 (q.1.2, q.2.1)
        let x1 := rawEdgeFlow q.1.1.1.1 q.1.1.1.2 q.1.1.2 (q.1.2, q.2.2)
        if decide (x0 ≠ x1) then some q.2.1
        else if decide (0 < x0) then some q.2.2
        else none) (encPair (encPair encCWN encRV) (encPair encRV encRV)) (encOption encRV) := by
  have hq := pid (encPair (encPair encCWN encRV) (encPair encRV encRV))
  have hp' := pfst (pfst hq)
  have hv' := psnd (pfst hq)
  have hv0 := pfst (psnd hq)
  have hv1 := psnd (psnd hq)
  have hx0 := poly_rawEdgeFlow.comp (hp'.prod (hv'.prod hv0))
  have hx1 := poly_rawEdgeFlow.comp (hp'.prod (hv'.prod hv1))
  exact poly_congr
    (ite' (pnot (decide_eq' hx0 hx1)) ((optionSome encRV).comp hv0)
      (ite' (binary_pos.comp hx0) ((optionSome encRV).comp hv1) (const none)))
    fun q => by
      dsimp only [Function.comp_apply]
      by_cases h : rawEdgeFlow q.1.1.1.1 q.1.1.1.2 q.1.1.2 (q.1.2, q.2.1) =
        rawEdgeFlow q.1.1.1.1 q.1.1.1.2 q.1.1.2 (q.1.2, q.2.2) <;> simp [h]

private theorem poly_rawCompLueFallback :
    ComputableInPolyTime (fun p : (RawCW × ℕ) × RawVert =>
        if decide (p.2.1 = 1) &&
            decide (p.2.2.1 < (rawBoxLabels (p.1.1.1.getD p.1.2 defaultRawComp)).length) &&
            decide (p.2.2.2 = 0) then
          ((rawBoxEdgeList p.1.1.1 p.1.2 p.2.2.1).find? fun e =>
            decide (0 < rawEdgeFlow p.1.1.1 p.1.1.2 p.1.2 e)).map Prod.snd
        else none) (encPair encCWN encRV) (encOption encRV) := by
  have h0 := pid (encPair encCWN encRV)
  have hp := pfst h0
  have hv := psnd h0
  have hc := poly_getD_nat (pfst (pfst hp)) (psnd hp) defaultRawComp
  have ha := pfst (psnd hv)
  have hcallCond := bool_and' (bool_and' (decide_eq' (pfst hv) (cnat 1))
    (binary_lt' ha (pubin (plen encNat (poly_rawBoxLabels.comp hc)))))
    (decide_eq' (psnd (psnd hv)) (cnat 0))
  have hboxFind := findWith (binary_pos.comp poly_rawEdgeFlow) hp
    (poly_rawBoxEdgeList.comp (((pfst (pfst hp)).prod (psnd hp)).prod ha))
  have hmb := pid (encPair (encPair encCWN encRV) encRE)
  exact poly_congr
    (ite' hcallCond (optionMapWithInput (f := fun _ e => e.2) hboxFind (psnd (psnd hmb)))
      (const none))
    fun _ => by dsimp only [Function.comp_apply]

private theorem poly_rawCompLueNext :
    ComputableInPolyTime (fun p : (RawCW × ℕ) × RawVert =>
        rawCompLueNext p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair encCWN encRV) (encOption encRV) := by
  have h0 := pid (encPair encCWN encRV)
  have hp := pfst h0
  have hss := poly_rawSourceSuccs.comp (((pfst (pfst hp)).prod (psnd hp)).prod (psnd h0))
  exact poly_congr
    (poly_optElim (encPair encCWN encRV) (encPair encRV encRV) (encOption encRV)
      (fun p pr =>
        let x0 := rawEdgeFlow p.1.1.1 p.1.1.2 p.1.2 (p.2, pr.1)
        let x1 := rawEdgeFlow p.1.1.1 p.1.1.2 p.1.2 (p.2, pr.2)
        if decide (x0 ≠ x1) then some pr.1
        else if decide (0 < x0) then some pr.2
        else none)
      hss poly_rawCompLueFallback poly_rawCompLueBody)
    fun p => by
      simp only [rawCompLueNext_apply]; dsimp only [Function.comp_apply]
      cases rawSourceSuccs p.1.1.1 p.1.2 p.2 with
      | some _ => rfl
      | none => simp only [Option.elim_none, Bool.decide_and, Bool.and_assoc]

private theorem poly_rawVertIdx :
    ComputableInPolyTime (fun p : (List RawComponent × ℕ) × Option RawVert =>
        rawVertIdx p.1.1 p.1.2 p.2) (encPair encCN (encOption encRV)) encUnary := by
  have h0 := pid (encPair encCN (encOption encRV))
  have hvs := pcomp poly_rawVertList (pfst h0)
  have hvlen := plen encRV hvs
  have hbody : ComputableInPolyTime
      (fun q : ((List RawComponent × ℕ) × Option RawVert) × RawVert =>
        match (rawVertList q.1.1.1 q.1.1.2).zipIdx.find? (fun r => decide (r.1 = q.2)) with
        | some r => r.2
        | none => (rawVertList q.1.1.1 q.1.1.2).length)
      (encPair (encPair encCN (encOption encRV)) encRV) encUnary := by
    have hq := pid (encPair (encPair encCN (encOption encRV)) encRV)
    have hvs' := pcomp hvs (pfst hq)
    have ht := pid (encPair encRV (encPair encRV encUnary))
    have hf := findWith (decide_eq' (pfst (psnd ht)) (pfst ht)) (psnd hq)
      (pcomp (zipIdx encRV) hvs')
    have hb := pid (encPair (encPair (encPair encCN (encOption encRV)) encRV)
      (encPair encRV encUnary))
    exact poly_congr
      (optionElimWithInput (body := fun _ r => r.2) hf
        (pcomp hvlen (pfst hq)) (psnd (psnd hb)))
      fun q => by
        dsimp only [Function.comp_apply]
        cases (rawVertList q.1.1.1 q.1.1.2).zipIdx.find? _ <;> rfl
  exact poly_congr
    (optionElimWithInput (body := fun p v =>
        match (rawVertList p.1.1 p.1.2).zipIdx.find? (fun r => decide (r.1 = v)) with
        | some r => r.2
        | none => (rawVertList p.1.1 p.1.2).length)
      (psnd h0) hvlen hbody)
    fun p => by simp only [rawVertIdx_apply]; cases p.2 <;> rfl

private theorem rawVertIdx_le (comps : List RawComponent) (l : ℕ) (ov : Option RawVert) :
    rawVertIdx comps l ov ≤ (rawVertList comps l).length := by
  simp only [rawVertIdx_apply]
  cases ov with
  | none => exact Nat.le_refl _
  | some v =>
    dsimp only
    cases hf : (rawVertList comps l).zipIdx.find? (fun r => decide (r.1 = v)) with
    | none => exact Nat.le_refl _
    | some r =>
      have hgen : ∀ (ys : List RawVert) (m : ℕ) (pr : RawVert × ℕ),
          (ys.zipIdx m).find? (fun q => decide (q.1 = v)) = some pr → pr.2 ≤ ys.length + m := by
        intro ys; induction ys with
        | nil => intro _ _ h; cases h
        | cons a ys ih =>
          intro m pr h; simp only [List.zipIdx_cons, List.find?_cons] at h
          cases hd : decide (a = v) <;> rw [hd] at h
          · have := ih (m + 1) pr h; simp only [List.length_cons]; omega
          · cases Option.some_injective _ h; simp only [List.length_cons]; omega
      simpa only [Nat.add_zero] using hgen (rawVertList comps l) 0 r hf

private theorem rawCompLueStepIdx_le (comps : List RawComponent) (w : List Bool) (l vi : ℕ) :
    rawCompLueStepIdx comps w l vi ≤ (rawVertList comps l).length := by
  simp only [rawCompLueStepIdx_apply]
  cases decide (vi < (rawVertList comps l).length) <;>
    [exact Nat.le_refl _; exact rawVertIdx_le comps l _]

private theorem poly_rawCompLueStepIdx :
    ComputableInPolyTime (fun p : ((RawCW) × ℕ) × ℕ =>
        rawCompLueStepIdx p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair encCWN encUnary) encUnary := by
  have h0 := pid (encPair encCWN encUnary)
  have hp := pfst h0
  have hcl := (pfst (pfst hp)).prod (psnd hp)
  have hvs := pcomp poly_rawVertList hcl
  have hvlen := plen encRV hvs
  have hvi := psnd h0
  have hv := listGetDWithInput hvs hvi defaultRawVert
  exact poly_congr
    (ite' (unary_lt' hvi hvlen)
      (pcomp poly_rawVertIdx (hcl.prod (pcomp poly_rawCompLueNext (hp.prod hv)))) hvlen)
    fun _ => rfl

private theorem poly_iter_rawCompLueStepIdx :
    ComputableInPolyTime (fun p : ((RawCW × ℕ) × ℕ) × ℕ =>
        (rawCompLueStepIdx p.1.1.1.1 p.1.1.1.2 p.1.1.2)^[p.2] p.1.2)
      (encPair (encPair encCWN encUnary) encUnary) encUnary := by
  have h0 := pid (encPair (encPair encCWN encUnary) encUnary)
  have hp := pfst (pfst h0)
  have hvi := psnd (pfst h0)
  have hcl := (pfst (pfst hp)).prod (psnd hp)
  have hbd := unary_max.comp (hvi.prod (plen encRV (poly_rawVertList.comp hcl)))
  exact poly_congr
    (poly_iter_unary (encPair (encPair encCWN encUnary) encUnary) encCWN
      (fun q vi => rawCompLueStepIdx q.1.1 q.1.2 q.2 vi)
      hp (psnd h0) hvi poly_rawCompLueStepIdx hbd
      fun _ _ => ⟨le_max_left _ _, (rawCompLueStepIdx_le _ _ _ _).trans (le_max_right _ _)⟩)
    fun _ => by dsimp only [Function.comp_apply]

private theorem poly_rawLueOnCycleIdx :
    ComputableInPolyTime (fun p : ((RawCW) × ℕ) × ℕ => rawLueOnCycleIdx p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair encCWN encUnary) encBool := by
  have h0 := pid (encPair encCWN encUnary)
  have hp := pfst h0
  have hvi := psnd h0
  have hcl := (pfst (pfst hp)).prod (psnd hp)
  have hV := plen encRV (pcomp poly_rawVertList hcl)
  have ht := pid (encPair (encPair encCWN encUnary) encUnary)
  have hany := anyWith
    (decide_eq' (poly_iter_rawCompLueStepIdx.comp
      ((pfst ht).prod (unary_add' (psnd ht) (cunary 1))))
      (psnd (pfst ht)))
    h0 (unary_range' hV)
  exact poly_congr (bool_and' (unary_lt' hvi hV) hany) fun _ => rfl

private theorem poly_rawLueReachTest :
    ComputableInPolyTime (fun q : (((RawCW × ℕ) × ℕ) × ℕ) × ℕ =>
        !(rawLueOnCycleIdx q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2) ||
        (List.range (q.1.2 + 1)).any fun s =>
          decide ((rawCompLueStepIdx q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2)^[s] q.1.1.2 = q.2))
      (encPair (encPair (encPair encCWN encUnary) encUnary) encUnary) encBool := by
  have hq := pid (encPair (encPair (encPair encCWN encUnary) encUnary) encUnary)
  have hpd := pfst (pfst hq)
  have hvi := psnd hq
  have hnc := pnot (poly_rawLueOnCycleIdx.comp ((pfst hpd).prod hvi))
  have ht := pid (encPair (encPair (encPair encCWN encUnary) encUnary) encUnary)
  have hany := anyWith
    (decide_eq' (poly_iter_rawCompLueStepIdx.comp ((pfst (pfst ht)).prod (psnd ht)))
      (psnd (pfst ht)))
    (hpd.prod hvi) (unary_range' (unary_add' (psnd (pfst hq)) (cunary 1)))
  exact poly_congr (bool_or' hnc hany) fun _ => rfl

private theorem poly_rawCheckCompLueValid :
    ComputableInPolyTime (fun p : (RawCW) × ℕ => rawCheckCompLueValid p.1.1 p.1.2 p.2)
      encCWN encBool := by
  have h0 := pid encCWN
  have hcl := (pfst (pfst h0)).prod (psnd h0)
  have hV := plen encRV (poly_rawVertList.comp hcl)
  have hdIdx := poly_rawVertIdx.comp (hcl.prod ((optionSome encRV).comp poly_rawCurrVert))
  have hisAc := allWith (pnot poly_rawLueOnCycleIdx) h0 (unary_range' hV)
  have huniq := bool_and' (poly_rawLueOnCycleIdx.comp (h0.prod hdIdx))
    (allWith poly_rawLueReachTest ((h0.prod hdIdx).prod hV) (unary_range' hV))
  exact poly_congr (bool_or' hisAc huniq) fun _ => rfl

private theorem poly_rawIsCompComplete :
    ComputableInPolyTime (fun p : (RawCW) × ℕ => rawIsCompComplete p.1.1 p.1.2 p.2)
      encCWN encBool := by
  have h0 := pid encCWN
  have hd := poly_rawCurrVert
  have hc := poly_getD_nat (pfst (pfst h0)) (psnd h0) defaultRawComp
  exact poly_congr
    (bool_and' (bool_and' (decide_eq' (pfst hd) (cnat 0))
        (decide_eq' (psnd (psnd hd)) (cnat 0)))
      (poly_mem_list (pfst (psnd hd)) (pcomp poly_rawExits hc)))
    fun _ => by simp only [rawIsCompComplete_apply]; simp only [Bool.decide_and, Bool.and_assoc]

private theorem poly_rawIsCompPending :
    ComputableInPolyTime (fun p : (RawCW) × ℕ => rawIsCompPending p.1.1 p.1.2 p.2)
      encCWN encBool := by
  have h0 := pid encCWN
  have hd := poly_rawCurrVert
  have hc := poly_getD_nat (pfst (pfst h0)) (psnd h0) defaultRawComp
  exact poly_congr
    (bool_and' (bool_and' (decide_eq' (pfst hd) (cnat 1))
        (decide_eq' (psnd (psnd hd)) (cnat 0)))
      (binary_lt' (pfst (psnd hd))
        (pubin (plen encNat (pcomp poly_rawBoxLabels hc)))))
    fun _ => by simp only [rawIsCompPending_apply]; simp only [Bool.decide_and, Bool.and_assoc]

private theorem poly_rawPendingStepIdx :
    ComputableInPolyTime (fun p : (RawCW) × ℕ => rawPendingStepIdx p.1.1 p.1.2 p.2)
      encCWU encUnary := by
  have h0 := pid encCWU
  have hcomps := pfst (pfst h0)
  have hk := plen encRawComponent hcomps
  have hlu := psnd h0
  have hln := pubin hlu
  have hp := (pfst h0).prod hln
  have hc := poly_getD_nat hcomps hln defaultRawComp
  have hb := pfst (psnd (pcomp poly_rawCurrVert hp))
  have hlbl := poly_getD_nat_bin_dyn (pcomp poly_rawBoxLabels hc) hb (pubin hk) 0
  exact poly_congr
    (ite' (bool_and' (unary_lt' hlu hk) (pcomp poly_rawIsCompPending hp))
      (binary_min_unary' hk hlbl) hk) fun _ => rfl

private theorem rawPendingStepIdx_le (comps : List RawComponent) (w : List Bool) (l : ℕ) :
    rawPendingStepIdx comps w l ≤ comps.length := by
  simp only [rawPendingStepIdx_apply]
  cases (decide (l < comps.length) && rawIsCompPending comps w l) <;>
    [exact Nat.le_refl _; exact Nat.min_le_left _ _]

private theorem poly_iter_rawPendingStepIdx :
    ComputableInPolyTime (fun p : RawCW × ℕ => (rawPendingStepIdx p.1.1 p.1.2)^[p.2] 0)
      encCWU encUnary := by
  have h0 := pid encCWU
  exact poly_congr
    (poly_iter_unary encCWU encCW (fun cw l => rawPendingStepIdx cw.1 cw.2 l)
      (pfst h0) (psnd h0) (cunary 0) poly_rawPendingStepIdx (plen encRawComponent (pfst (pfst h0)))
      fun _ _ => ⟨Nat.zero_le _, rawPendingStepIdx_le _ _ _⟩)
    fun _ => by dsimp only [Function.comp_apply]

private theorem poly_rawPendingList :
    ComputableInPolyTime (fun p : RawCW => rawPendingList p.1 p.2) encCW (encList encUnary) := by
  have ht := pid encCWU
  exact poly_congr
    (filterWith (pcomp poly_rawIsCompPending ((pfst ht).prod (pubin (psnd ht))))
      (pid encCW) (unary_range' (plen encRawComponent (fst encComps encBits)))) fun _ => rfl

private theorem poly_rawActiveComp :
    ComputableInPolyTime (fun p : RawCW => rawActiveComp p.1 p.2) encCW encUnary :=
  poly_congr
    (poly_iter_rawPendingStepIdx.comp
      ((pid encCW).prod (plen encUnary poly_rawPendingList))) fun _ => rfl

private theorem poly_rawPrevPendingComp :
    ComputableInPolyTime (fun p : RawCW => rawPrevPendingComp p.1 p.2) encCW encUnary :=
  poly_congr
    (pcomp poly_iter_rawPendingStepIdx ((pid encCW).prod
      (unary_sub' (plen encUnary poly_rawPendingList) (cunary 1)))) fun _ => rfl

private theorem poly_rawCheckPendingChain :
    ComputableInPolyTime (fun p : RawCW => rawCheckPendingChain p.1 p.2) encCW encBool := by
  have h0 := pid encCW
  have hk := plen encRawComponent (pfst h0)
  have hJ := poly_rawPendingList
  have hr := plen encUnary hJ
  have ht := pid encCWU
  have h1 := allWith
    (bool_and' (unary_lt' poly_iter_rawPendingStepIdx
        (plen encRawComponent (pfst (pfst ht))))
      (pcomp poly_rawIsCompPending ((pfst ht).prod (pubin poly_iter_rawPendingStepIdx))))
    h0 (unary_range' hr)
  have h2 := unary_lt' (pcomp poly_iter_rawPendingStepIdx (h0.prod hr)) hk
  have hq := pid (encPair encCWU encUnary)
  have h3 := allWith
    (anyWith (decide_eq'
        (pcomp poly_iter_rawPendingStepIdx ((pfst (pfst hq)).prod (psnd hq)))
        (psnd (pfst hq)))
      ((pfst (pfst hq)).prod (psnd hq))
      (unary_range' (psnd (pfst hq))))
    (h0.prod hr) hJ
  exact poly_congr (bool_and' (bool_and' h1 h2) h3) fun _ => rfl

private theorem poly_rawCheckCompStatus :
    ComputableInPolyTime (fun p : RawCW => rawCheckCompStatus p.1 p.2) encCW encBool := by
  have hk := plen encRawComponent (fst encComps encBits)
  have htest : ComputableInPolyTime
      (fun q : ((RawCW) × ℕ) × ℕ =>
        rawIsCompPending q.1.1.1 q.1.1.2 q.2 || rawIsCompComplete q.1.1.1 q.1.1.2 q.2 ||
        rawCheckCompZero q.1.1.1 q.1.1.2 q.2 || decide (q.2 = q.1.2))
      (encPair encCWU encUnary) encBool := by
    have hq := pid (encPair encCWU encUnary)
    have hcw := pfst (pfst hq)
    have hact := psnd (pfst hq)
    have hln := pubin (psnd hq)
    exact poly_congr (bool_or' (bool_or' (bool_or'
      (poly_rawIsCompPending.comp (hcw.prod hln))
      (poly_rawIsCompComplete.comp (hcw.prod hln)))
      (poly_rawCheckCompZero.comp (hcw.prod hln)))
      (decide_eq' (psnd hq) hact)) fun _ => rfl
  exact poly_congr (allWith htest ((pid encCW).prod poly_rawActiveComp) (unary_range' hk))
    fun _ => rfl

private theorem poly_rawCompletedAdj :
    ComputableInPolyTime (fun p : ((RawCW) × ℕ) × ℕ => rawCompletedAdj p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair encCWU encUnary) encBool := by
  have h0 := pid (encPair encCWU encUnary)
  have hcw := pfst (pfst h0)
  have hcomps := pfst hcw
  have hk := pubin (plen encRawComponent hcomps)
  have hin := pubin (psnd (pfst h0))
  have hjn := pubin (psnd h0)
  have hc := poly_getD_nat hcomps hin defaultRawComp
  have htest : ComputableInPolyTime
      (fun q : (((RawCW) × ℕ) × (RawComponent × (ℕ × ℕ))) × ℕ =>
        decide ((rawBoxLabels q.1.2.1).getD q.2 q.1.2.2.1 = q.1.2.2.2) &&
        (rawBoxEdgeList q.1.1.1.1 q.1.1.2 q.2).any fun e =>
          decide (0 < rawEdgeFlow q.1.1.1.1 q.1.1.1.2 q.1.1.2 e)) (encPair (encPair encCWN
        (encPair encRawComponent (encPair encNat encNat))) encUnary) encBool := by
    have hq := pid (encPair (encPair encCWN
      (encPair encRawComponent (encPair encNat encNat))) encUnary)
    have hp := pfst (pfst hq)
    have hmeta := psnd (pfst hq)
    have hb := pubin (psnd hq)
    have hcl := (pfst (pfst hp)).prod (psnd hp)
    have hlbl' := poly_getD_nat_dyn (pcomp poly_rawBoxLabels (pfst hmeta))
      (psnd hq) (pfst (psnd hmeta)) 0
    exact bool_and' (decide_eq' hlbl' (psnd (psnd hmeta)))
      (anyWith (pcomp binary_pos poly_rawEdgeFlow) hp (pcomp poly_rawBoxEdgeList (hcl.prod hb)))
  exact poly_congr
    (anyWith htest ((hcw.prod hin).prod (hc.prod (hk.prod hjn)))
      (unary_range' (plen encNat (pcomp poly_rawBoxLabels hc)))) fun _ => rfl

private theorem poly_rawCallDepAdj :
    ComputableInPolyTime (fun p : ((RawCW) × ℕ) × ℕ => rawCallDepAdj p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair encCWU encUnary) encBool := by
  have h0 := pid (encPair encCWU encUnary)
  have hpi := pfst h0
  have hin := pubin (psnd hpi)
  exact poly_congr
    (bool_or'
      (bool_and' (pcomp poly_rawIsCompPending ((pfst hpi).prod hin))
        (decide_eq' (pcomp poly_rawPendingStepIdx hpi) (psnd h0)))
      poly_rawCompletedAdj) fun _ => rfl

private theorem poly_rawReachIter {adj : List RawComponent → List Bool → ℕ → ℕ → Bool}
    (hadj : ComputableInPolyTime (fun p : ((RawCW) × ℕ) × ℕ => adj p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair encCWU encUnary) encBool)
    {γ : Type} {encIn : γ ↪ List Bool}
    {cw : γ → RawCW} {init : γ → List Bool}
    (hcw : ComputableInPolyTime cw encIn encCW)
    (hinit : ComputableInPolyTime init encIn encBits)
    (hlen : ∀ x, (init x).length = (cw x).1.length) :
    ComputableInPolyTime (fun x =>
        (rawReachStep (cw x).1.length (adj (cw x).1 (cw x).2))^[(cw x).1.length] (init x))
      encIn encBits := by
  have hk := plen encRawComponent (pfst hcw)
  have hstep : ComputableInPolyTime
      (fun p : (RawCW) × List Bool => rawReachStep p.1.1.length (adj p.1.1 p.1.2) p.2)
      (encPair encCW encBits) encBits := by
    have hp := pid (encPair encCW encBits); have hk' := plen encRawComponent (pfst (pfst hp))
    have hcell : ComputableInPolyTime
        (fun q : ((RawCW) × List Bool) × ℕ =>
          q.1.2.getD q.2 false || (List.range q.1.1.1.length).any fun u =>
            q.1.2.getD u false && adj q.1.1.1 q.1.1.2 u q.2)
        (encPair (encPair encCW encBits) encUnary) encBool := by
      have hq := pid (encPair (encPair encCW encBits) encUnary)
      have hm := psnd (pfst hq); have hv := psnd hq
      have hk'' := plen encRawComponent (pfst (pfst (pfst hq)))
      have ht := pid (encPair (encPair (encPair encCW encBits) encUnary) encUnary)
      have hany := anyWith
        (bool_and' (bitsGetDWithInput (psnd (pfst (pfst ht))) (psnd ht) false)
          (pcomp hadj (((pfst (pfst (pfst ht))).prod (psnd ht)).prod (psnd (pfst ht)))))
        hq (unary_range' hk'')
      exact bool_or' (bitsGetDWithInput hm hv false) hany
    exact poly_congr (pcomp (bits_encList_polyTime encBool).2 (mapWith hcell hp (unary_range' hk')))
      fun _ => rfl
  refine iterateWith (step := fun p m => rawReachStep p.1.length (adj p.1 p.2) m)
    hcw hk hinit hstep hk.polyBounded fun x i _ => ?_
  simp only [encBits_apply, length_iter_rawReachStep _ i _ (hlen x), le_refl]

private theorem poly_rawCheckCompletedAcyclic :
    ComputableInPolyTime (fun p : RawCW => rawCheckCompletedAcyclic p.1 p.2) encCW encBool := by
  have hk := plen encRawComponent (fst encComps encBits)
  have hinit : ComputableInPolyTime
      (fun q : (RawCW) × ℕ =>
        (List.range q.1.1.length).map fun v => rawCompletedAdj q.1.1 q.1.2 q.2 v)
      encCWU encBits := poly_congr
      (pcomp (bits_encList_polyTime encBool).2 (mapWith poly_rawCompletedAdj
        (pid encCWU) (unary_range' (pcomp hk (fst encCW encUnary))))) fun _ => rfl
  have hfin := poly_rawReachIter poly_rawCompletedAdj (fst encCW encUnary) hinit fun _ => by simp
  exact poly_congr
    (allWith (pnot (bitsGetDWithInput hfin (snd encCW encUnary) false))
      (pid encCW) (unary_range' hk)) fun _ => rfl

private theorem poly_rawCheckCallDepReachable :
    ComputableInPolyTime (fun p : RawCW => rawCheckCallDepReachable p.1 p.2) encCW encBool := by
  have h0 := pid encCW; have hk := plen encRawComponent (pfst h0)
  have hinit : ComputableInPolyTime
      (fun p : RawCW => (List.range p.1.length).map fun v => decide (v = 0)) encCW encBits :=
    poly_congr
      (pcomp (bits_encList_polyTime encBool).2
        (mapWith (decide_eq' (snd encBool encUnary) (cunary 0))
        (cbool false) (unary_range' hk))) fun _ => rfl
  have hfin := poly_rawReachIter poly_rawCallDepAdj h0 hinit fun _ => by simp
  have ht := pid (encPair (encPair encCW encBits) encUnary)
  exact poly_congr
    (allWith
      (bool_or' (pcomp poly_rawCheckCompZero ((pfst (pfst ht)).prod (pubin (psnd ht))))
        (bitsGetDWithInput (psnd (pfst ht)) (psnd ht) false))
      (h0.prod hfin) (unary_range' hk)) fun _ => rfl

private theorem poly_rawCheckRunLike :
    ComputableInPolyTime (fun p : RawCW => rawCheckRunLike p.1 p.2) encCW encBool := by
  have hk := plen encRawComponent (fst encComps encBits); have ht := pid encCWU
  have hlue := allWith
    (pcomp poly_rawCheckCompLueValid ((pfst ht).prod (pubin (psnd ht))))
    (pid encCW) (unary_range' hk)
  exact poly_congr
    (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
      poly_rawCheckRecSF hlue) poly_rawCheckPendingChain) poly_rawCheckCompStatus)
      poly_rawCheckCompletedAcyclic) poly_rawCheckCallDepReachable) fun _ => rfl

/-! ### 5. Polynomial-Time Finished-Flow Checkers and `Adv` / `Prev` / `Val` -/

private theorem poly_rawCheckComplete :
    ComputableInPolyTime (fun p : RawCW => rawCheckComplete p.1 p.2) encCW encBool :=
  poly_congr (pcomp poly_rawIsCompComplete ((pid encCW).prod (cnat 0))) fun _ => rfl

private theorem poly_rawCheckLassoed :
    ComputableInPolyTime (fun p : RawCW => rawCheckLassoed p.1 p.2) encCW encBool :=
  poly_congr
    (pcomp poly_rawIsCompPending ((pid encCW).prod (pubin poly_rawActiveComp))) fun _ => rfl

private theorem poly_rawCheckOverflowing :
    ComputableInPolyTime (fun p : RawCW => rawCheckOverflowing p.1 p.2) encCW encBool := by
  have hk := plen encRawComponent (fst encComps encBits)
  have houter : ComputableInPolyTime
      (fun q : (RawCW) × ℕ => let B := rawCompOverflowBound q.1.1 q.2
        (rawCompEdges q.1.1 q.2).any fun e => decide (B + 1 ≤ rawEdgeFlow q.1.1 q.1.2 q.2 e))
      encCWU encBool := by
    have hq := pid encCWU; have hln := pubin (psnd hq)
    have hp := (pfst hq).prod hln; have hcl := (pfst (pfst hq)).prod hln
    have hB1 := binary_add' (pcomp poly_rawCompOverflowBound hcl) (cnat 1)
    have ht := pid (encPair (encPair encCWN encNat) encRE)
    exact poly_congr (anyWith
      (poly_binary_le (psnd (pfst ht)) (poly_rawEdgeFlow.comp ((pfst (pfst ht)).prod (psnd ht))))
      (hp.prod hB1) (poly_rawCompEdges.comp hcl)) fun _ => rfl
  exact poly_congr (anyWith houter (pid encCW) (unary_range' hk)) fun _ => rfl

private theorem poly_rawCheckCCZero :
    ComputableInPolyTime (fun p : (RawCW) × ℕ => rawCheckCCZero p.1.1 p.1.2 p.2)
      encCWU encBool := by
  have h0 := pid encCWU; have hk := plen encRawComponent (pfst (pfst h0))
  have ht := pid (encPair encCWU encUnary)
  exact poly_congr
    (allWith
      (pnot (poly_rawCompletedAdj.comp
        (((pfst (pfst ht)).prod (psnd ht)).prod (psnd (pfst ht)))))
      h0 (unary_range' hk)) fun _ => rfl

private theorem poly_rawIncBody :
    ComputableInPolyTime (fun q : RawCW × (RawVert × RawVert) =>
        let c := rawActiveComp q.1.1 q.1.2
        let vc := rawCurrVert q.1.1 q.1.2 c
        let x0 := rawEdgeFlow q.1.1 q.1.2 c (vc, q.2.1)
        let x1 := rawEdgeFlow q.1.1 q.1.2 c (vc, q.2.2)
        (c, (vc, if decide (x0 = x1) then q.2.1 else q.2.2)))
      (encPair encCW (encPair encRV encRV)) encRGE := by
  have hq := pid (encPair encCW (encPair encRV encRV))
  have hcn' := pubin (poly_rawActiveComp.comp (pfst hq)); have hpc' := (pfst hq).prod hcn'
  have hvc' := poly_rawCurrVert.comp hpc'
  have hv0 := pfst (psnd hq); have hv1 := psnd (psnd hq)
  have hx0 := poly_rawEdgeFlow.comp (hpc'.prod (hvc'.prod hv0))
  have hx1 := poly_rawEdgeFlow.comp (hpc'.prod (hvc'.prod hv1))
  exact poly_congr (hcn'.prod (hvc'.prod (ite' (decide_eq' hx0 hx1) hv0 hv1))) fun _ => rfl

private theorem poly_rawIncFallback :
    ComputableInPolyTime (fun p : RawCW =>
        let c := rawActiveComp p.1 p.2
        let i := rawPrevPendingComp p.1 p.2
        let b := (rawCurrVert p.1 p.2 i).2.1
        let d := (rawCurrVert p.1 p.2 c).2.1
        (i, ((1, (b, 0)), (2, (b, d))))) encCW encRGE := by
  have h0 := pid encCW; have hcn := pubin poly_rawActiveComp
  have hin := pubin poly_rawPrevPendingComp
  have hb := pfst (psnd (poly_rawCurrVert.comp (h0.prod hin)))
  have hd := pfst (psnd (poly_rawCurrVert.comp (h0.prod hcn)))
  exact poly_congr
    (hin.prod ((poly_mkRV (cnat 1) hb (cnat 0)).prod (poly_mkRV (cnat 2) hb hd)))
    fun _ => by dsimp only [Function.comp_apply]

private theorem poly_rawComputeIncEdge :
    ComputableInPolyTime (fun p : RawCW => rawComputeIncEdge p.1 p.2) encCW encRGE := by
  have h0 := pid encCW; have hcn := pubin poly_rawActiveComp
  have hss := poly_rawSourceSuccs.comp
    (((pfst h0).prod hcn).prod (poly_rawCurrVert.comp (h0.prod hcn)))
  exact poly_congr
    (poly_optElim encCW (encPair encRV encRV) encRGE
      (fun p pr => let c := rawActiveComp p.1 p.2
        let vc := rawCurrVert p.1 p.2 c
        let x0 := rawEdgeFlow p.1 p.2 c (vc, pr.1)
        let x1 := rawEdgeFlow p.1 p.2 c (vc, pr.2)
        (c, (vc, if decide (x0 = x1) then pr.1 else pr.2)))
      hss poly_rawIncFallback poly_rawIncBody)
    fun p => by
      simp only [rawComputeIncEdge_apply]; dsimp only [Function.comp_apply]
      cases rawSourceSuccs _ _ _ <;> rfl

private theorem poly_rawDecTest :
    ComputableInPolyTime (fun q : (((RawCW × ℕ) × ℕ) × Bool) × ℕ =>
        decide (rawCompLueStepIdx q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2 = q.1.1.2) &&
        (!(q.1.2) || rawLueOnCycleIdx q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2))
      (encPair (encPair (encPair encCWN encUnary) encBool) encUnary) encBool := by
  have hq := pid (encPair (encPair (encPair encCWN encUnary) encBool) encUnary)
  have hpiu := (pfst (pfst (pfst hq))).prod (psnd hq)
  exact poly_congr
    (bool_and' (decide_eq' (poly_rawCompLueStepIdx.comp hpiu) (psnd (pfst (pfst hq))))
      (bool_or' (pnot (psnd (pfst hq))) (poly_rawLueOnCycleIdx.comp hpiu)))
    fun _ => rfl

private theorem poly_rawComputeDecEdge :
    ComputableInPolyTime (fun p : RawCW => rawComputeDecEdge p.1 p.2) encCW encRGE := by
  have h0 := pid encCW; have hcu := poly_rawActiveComp; have hpc := h0.prod (pubin hcu)
  have hcond := bool_and' (bool_and' (pnot (poly_rawIsCompPending.comp hpc))
    (pnot (poly_rawCheckCompZero.comp hpc))) (poly_rawCheckCCZero.comp (h0.prod hcu))
  have hin := pubin (ite' hcond hcu poly_rawPrevPendingComp)
  have hpi := h0.prod hin; have hcli := (pfst h0).prod hin
  have hvs := poly_rawVertList.comp hcli; have hwt := poly_rawCurrVert.comp hpi
  have hwIdx := poly_rawVertIdx.comp (hcli.prod ((optionSome encRV).comp hwt))
  have hwCyc := poly_rawLueOnCycleIdx.comp (hpi.prod hwIdx)
  have hf := findWith poly_rawDecTest ((hpi.prod hwIdx).prod hwCyc)
    (unary_range' (plen encRV hvs))
  have huIdx := (optionGetD encUnary).comp (hf.prod (cunary 0))
  exact poly_congr (hin.prod ((listGetDWithInput hvs huIdx defaultRawVert).prod hwt))
    fun _ => by simp only [rawComputeDecEdge_apply]; dsimp only [Function.comp_apply]

private theorem poly_rawApplyDelta (isAdd : Bool) :
    ComputableInPolyTime (fun p : (RawCW) × RawGlobalEdge => rawApplyDelta p.1.1 p.1.2 p.2 isAdd)
      (encPair encCW encRGE) encBits := by
  have h0 := pid (encPair encCW encRGE); have hcomps := pfst (pfst h0)
  have hW := pcomp poly_rawCoordBits hcomps; have hes := pcomp poly_rawAllEdges hcomps
  have hstep : ComputableInPolyTime
      (fun q : (((RawCW) × RawGlobalEdge) ×
          (ℕ × List RawGlobalEdge)) × ℕ => let v := readFlowSlice q.1.2.1 q.1.1.1.2 q.2
        let v' := if decide (q.1.2.2.getD q.2 defaultRawGlobalEdge = q.1.1.2) then
            if isAdd then v + 1 else v - 1
          else v
        natToFixedBits q.1.2.1 v')
      (encPair (encPair (encPair encCW encRGE) (encPair encUnary (encList encRGE))) encUnary)
      (encList encBool) := by
    have hq :=
      pid (encPair (encPair (encPair encCW encRGE) (encPair encUnary (encList encRGE))) encUnary)
    have hpt := pfst (pfst hq); have hwe := psnd (pfst hq)
    have hW' := pfst hwe; have hes' := psnd hwe; have hidx := psnd hq
    have hv := poly_readFlowSlice hW' (psnd (pfst hpt)) hidx
    have hmod' : ComputableInPolyTime
        (fun q : (((RawCW) × RawGlobalEdge) ×
            (ℕ × List RawGlobalEdge)) × ℕ => if isAdd then readFlowSlice q.1.2.1 q.1.1.1.2 q.2 + 1
          else readFlowSlice q.1.2.1 q.1.1.1.2 q.2 - 1)
        (encPair (encPair (encPair encCW encRGE) (encPair encUnary (encList encRGE))) encUnary)
        encNat := by
      cases isAdd <;> [exact binary_sub' hv (cnat 1); exact binary_add' hv (cnat 1)]
    have hv' := ite' (decide_eq' (listGetDWithInput hes' hidx defaultRawGlobalEdge) (psnd hpt))
      hmod' hv
    exact poly_natToFixedBits_list hW' hv'
  exact poly_congr
    ((bits_encList_polyTime encBool).2.comp
      (flatMapWith hstep (h0.prod (hW.prod hes)) (unary_range' (plen encRGE hes)))) fun _ => rfl

private theorem poly_rawCheckJustOverflowing :
    ComputableInPolyTime (fun p : RawCW => rawCheckJustOverflowing p.1 p.2) encCW encBool := by
  have hdec := (poly_rawApplyDelta false).comp ((pid encCW).prod poly_rawComputeDecEdge)
  exact poly_congr
    (bool_and' (bool_and' (bool_and'
      (pnot poly_rawCheckComplete) poly_rawCheckOverflowing)
      (pnot poly_rawCheckAllZero))
      (pnot (pcomp poly_rawCheckOverflowing ((fst encComps encBits).prod hdec)))) fun _ => rfl

private theorem poly_rawCheckPostOverflowing :
    ComputableInPolyTime (fun p : RawCW => rawCheckPostOverflowing p.1 p.2) encCW encBool :=
  poly_congr
    (bool_and' (bool_and' (pnot poly_rawCheckComplete) poly_rawCheckOverflowing)
      (pnot poly_rawCheckJustOverflowing)) fun _ => rfl

private theorem poly_rawCheckFinished :
    ComputableInPolyTime (fun p : RawCW => rawCheckFinished p.1 p.2) encCW encBool :=
  poly_congr (bool_or' (bool_or' poly_rawCheckComplete poly_rawCheckLassoed)
    poly_rawCheckJustOverflowing) fun _ => rfl

/-! ### 6. Public Instance-Level Polynomial-Time Certificates -/

private theorem poly_graphComps :
    ComputableInPolyTime RecArrivalGraphInstance.raw encRecArrivalGraph encComps :=
  of_eq (f := RecArrivalGraphInstance.raw)
    (encIn := encRecArrivalGraph) (encOut := encComps) fun _ => rfl
private theorem poly_graphToCW :
    ComputableInPolyTime (fun p : RecArrivalGraphInstance × List Bool => (p.1.raw, p.2))
      (encPair encRecArrivalGraph encBits) encCW :=
  (pcomp poly_graphComps (fst encRecArrivalGraph encBits)).prod (snd encRecArrivalGraph encBits)
/-- Polynomial-time projection of the raw component list from a `RecursiveArrivalInstance`. -/
theorem poly_instComps :
    ComputableInPolyTime (fun I : RecursiveArrivalInstance => I.raw.1)
      encRecursiveArrival encComps := pfst (of_eq (f := RecursiveArrivalInstance.raw)
    (encIn := encRecursiveArrival) (encOut := encRawRecInstance) fun _ => rfl)
private theorem poly_instTarget :
    ComputableInPolyTime (fun I : RecursiveArrivalInstance => I.raw.2)
      encRecursiveArrival encNat := psnd (of_eq (f := RecursiveArrivalInstance.raw)
    (encIn := encRecursiveArrival) (encOut := encRawRecInstance) fun _ => rfl)
private theorem poly_toCW :
    ComputableInPolyTime (fun p : RecursiveArrivalInstance × List Bool => (p.1.raw.1, p.2))
      (encPair encRecursiveArrival encBits) encCW :=
  (pcomp poly_instComps (fst encRecursiveArrival encBits)).prod (snd encRecursiveArrival encBits)

/-- Polynomial-time verifier for `SearchRecursiveArrival` (`RecArrivalGraphInstance`). -/
theorem computableInPolyTime_graphFinishedWitness :
    ComputableInPolyTime
      (fun p : RecArrivalGraphInstance × List Bool => rawCheckFinishedWitness p.1.raw p.2)
      (encPair encRecArrivalGraph encBits) encBool := poly_congr
    ((bool_and' (bool_and' poly_rawCheckValidFlow poly_rawCheckRunLike) poly_rawCheckFinished).comp
      poly_graphToCW) fun _ => rfl
/-- Polynomial-time verifier for `SearchRecursiveArrival` on `RecursiveArrivalInstance`. -/
theorem computableInPolyTime_isFinishedWitness :
    ComputableInPolyTime
      (fun p : RecursiveArrivalInstance × List Bool => rawCheckFinishedWitness p.1.raw.1 p.2)
      (encPair encRecursiveArrival encBits) encBool := poly_congr
    ((bool_and' (bool_and' poly_rawCheckValidFlow poly_rawCheckRunLike) poly_rawCheckFinished).comp
      poly_toCW) fun _ => rfl
/-- Polynomial-time computability of the target-exit acceptance predicate `d^1_X = d ∈ Ex_1`. -/
theorem computableInPolyTime_acceptTarget :
    ComputableInPolyTime
      (fun p : RecursiveArrivalInstance × List Bool => rawCheckAcceptTarget p.1.raw p.2)
      (encPair encRecursiveArrival encBits) encBool := poly_congr
    (bool_and' (pcomp poly_rawCheckComplete poly_toCW)
      (decide_eq' (pcomp poly_rawCurrVert (poly_toCW.prod (cnat 0)))
        (poly_mkRV (cnat 0) (pcomp poly_instTarget (fst encRecursiveArrival encBits)) (cnat 0))))
    fun _ => rfl
/-- Polynomial-time computability (in unary) of `RecArrivalGraphInstance.flowBitWidth`. -/
theorem computableInPolyTime_graphFlowBitWidth :
    ComputableInPolyTime RecArrivalGraphInstance.flowBitWidth encRecArrivalGraph encUnary :=
  poly_congr (pcomp poly_rawFlowBitWidth poly_graphComps) fun _ => rfl
/-- Polynomial-time computability (in unary) of the packed flow bit-width `flowBitWidth`. -/
theorem computableInPolyTime_flowBitWidth :
    ComputableInPolyTime RecursiveArrivalInstance.flowBitWidth encRecursiveArrival encUnary :=
  poly_congr (pcomp poly_rawFlowBitWidth poly_instComps) fun _ => rfl

private theorem poly_rawAdvFlow :
    ComputableInPolyTime (fun p : RawCW => rawAdvFlow p.1 p.2) encCW encBits := by
  have hcond := bool_and' (bool_and' (bool_and' (bool_and'
    poly_rawCheckValidFlow poly_rawCheckRunLike) (pnot poly_rawCheckComplete))
    (pnot poly_rawCheckLassoed)) (pnot poly_rawCheckOverflowing)
  have hact := (poly_rawApplyDelta true).comp ((pid encCW).prod poly_rawComputeIncEdge)
  exact poly_congr (ite' hcond hact (snd encComps encBits)) fun _ => rfl
private theorem poly_rawPrevFlow :
    ComputableInPolyTime (fun p : RawCW => rawPrevFlow p.1 p.2) encCW encBits := by
  have hcond := bool_and' (bool_and' (bool_and'
    poly_rawCheckValidFlow poly_rawCheckRunLike) (pnot poly_rawCheckPostOverflowing))
    (pnot poly_rawCheckAllZero)
  have hact := (poly_rawApplyDelta false).comp ((pid encCW).prod poly_rawComputeDecEdge)
  exact poly_congr (ite' hcond hact (snd encComps encBits)) fun _ => rfl

/-- Polynomial-time local-search successor `Adv` on packed flow bitstrings (`RecArrivalGraph`). -/
theorem computableInPolyTime_graphAdvFlowBits :
    ComputableInPolyTime
      (fun p : RecArrivalGraphInstance × List Bool => rawAdvFlow p.1.raw p.2)
      (encPair encRecArrivalGraph encBits) encBits :=
  poly_congr (poly_rawAdvFlow.comp poly_graphToCW) fun _ => rfl
/-- Polynomial-time computability of local-search successor `Adv` on packed flow bitstrings. -/
theorem computableInPolyTime_advFlowBits :
    ComputableInPolyTime
      (fun p : RecursiveArrivalInstance × List Bool => rawAdvFlow p.1.raw.1 p.2)
      (encPair encRecursiveArrival encBits) encBits :=
  poly_congr (poly_rawAdvFlow.comp poly_toCW) fun _ => rfl
/-- Polynomial-time local-search predecessor `Prev` (`RecArrivalGraph`). -/
theorem computableInPolyTime_graphPrevFlowBits :
    ComputableInPolyTime
      (fun p : RecArrivalGraphInstance × List Bool => rawPrevFlow p.1.raw p.2)
      (encPair encRecArrivalGraph encBits) encBits :=
  poly_congr (poly_rawPrevFlow.comp poly_graphToCW) fun _ => rfl
/-- Polynomial-time computability of local-search predecessor `Prev` on packed flow bitstrings. -/
theorem computableInPolyTime_prevFlowBits :
    ComputableInPolyTime
      (fun p : RecursiveArrivalInstance × List Bool => rawPrevFlow p.1.raw.1 p.2)
      (encPair encRecursiveArrival encBits) encBits :=
  poly_congr (poly_rawPrevFlow.comp poly_toCW) fun _ => rfl
/-- Polynomial-time potential `Val` on packed flow bitstrings (`RecArrivalGraph`). -/
theorem computableInPolyTime_graphValFlowBits :
    ComputableInPolyTime
      (fun p : RecArrivalGraphInstance × List Bool => rawValFlow p.1.raw p.2)
      (encPair encRecArrivalGraph encBits) encNat :=
  poly_congr (pcomp poly_rawValFlow poly_graphToCW) fun _ => rfl
/-- Polynomial-time computability of the potential `Val` on packed flow bitstrings. -/
theorem computableInPolyTime_valFlowBits :
    ComputableInPolyTime
      (fun p : RecursiveArrivalInstance × List Bool => rawValFlow p.1.raw.1 p.2)
      (encPair encRecursiveArrival encBits) encNat :=
  poly_congr (pcomp poly_rawValFlow poly_toCW) fun _ => rfl

end Papers.arxiv_2310_01004
