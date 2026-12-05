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

public import Papers.arxiv_2311_17010.PolyTimeLocalSolver
public import Papers.arxiv_2311_17010.PolyTimeMultiEdgeCover
public import Papers.arxiv_2311_17010.PolyTimeReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

/-!
# Polynomial-Time Certificates for Low-Degree Solver, End-to-End Algorithm, and Feasibility Checker

Implements and certifies under `Turing.MultiTapeTM.ComputableInPolyTime`:
* the table-level degree-`≤ 2` `4`-Obstruction Covering solver `solveLowDegree4ObstructionTable`
  (`Lemma~\ref{lem:degree12edgecover}`, `main.tex:243-246`);
* the end-to-end `3/2`-approximation algorithms `solve4ObstructionApproxTable` and
  `solveNodeConnAug4ApproxTable` (`Theorem~\ref{thm:3/2-apx}`, `main.tex:173-176`);
* the polynomial-time feasibility checker `checkFeasibleNodeConnAug4` certifying membership in `P`
  for the `(n - 4)`-Node-Connectivity Augmentation `NPOptimizationProblem`.

## Main definitions

* `Papers.arxiv_2311_17010.extLinksTable`, `activeCornersListTable`, `isCaseBCompTable`,
  `lgMapVertTable`, `lgVertShiftTable`, `compGadgetEdgesTable`, `lowDegEdgesTable`,
  `lowDegReqTable`, `solveLowDegree4ObstructionTable`.
* `Papers.arxiv_2311_17010.solve4ObstructionApproxTable`, `complAdjTable`,
  `solveNodeConnAug4ApproxTable`, `checkFeasibleNodeConnAug4`.

## Main results

* `Papers.arxiv_2311_17010.computableInPolyTime_solveLowDegree4ObstructionTable`,
  `Papers.arxiv_2311_17010.computableInPolyTime_solve4ObstructionApproxTable`,
  `Papers.arxiv_2311_17010.computableInPolyTime_solveNodeConnAug4ApproxTable`,
  `Papers.arxiv_2311_17010.computableInPolyTime_checkFeasibleNodeConnAug4`.
-/

public section

namespace Papers.arxiv_2311_17010

open Turing.MultiTapeTM ComputableInPolyTime

private lemma polyEq {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB :=
  (funext h) ▸ hf

private lemma anyPair {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {p : γ × α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hp : ComputableInPolyTime p (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).any fun a => p (x, a)) encIn encBool :=
  anyWithInput (test := fun x a => p (x, a)) hlist hp

private lemma allPair {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {p : γ × α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hp : ComputableInPolyTime p (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).all fun a => p (x, a)) encIn encBool :=
  allWithInput (test := fun x a => p (x, a)) hlist hp

private lemma filterPair {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {p : γ × α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hp : ComputableInPolyTime p (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).filter fun a => p (x, a)) encIn (encList encA) :=
  filterWithInput (test := fun x a => p (x, a)) hlist hp

private lemma mapPair {γ α β : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {list : γ → List α} {f : γ × α → β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime f (encPair encIn encA) encB) :
    ComputableInPolyTime (fun x => (list x).map fun a => f (x, a)) encIn (encList encB) :=
  mapWithInput (f := fun x a => f (x, a)) hlist hf

private lemma flatMapPair {γ α β : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {list : γ → List α} {f : γ × α → List β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime f (encPair encIn encA) (encList encB)) :
    ComputableInPolyTime (fun x => (list x).flatMap fun a => f (x, a)) encIn (encList encB) :=
  flatMapWithInput (f := fun x a => f (x, a)) hlist hf

private lemma findPair {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {p : γ × α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hp : ComputableInPolyTime p (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).find? fun a => p (x, a)) encIn (encOption encA) :=
  findWithInput (test := fun x a => p (x, a)) hlist hp

private lemma optionElimPair {γ α β : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {opt : γ → Option α} {fb : γ → β} {f : γ × α → β}
    (hopt : ComputableInPolyTime opt encIn (encOption encA))
    (hfb : ComputableInPolyTime fb encIn encB)
    (hf : ComputableInPolyTime f (encPair encIn encA) encB) :
    ComputableInPolyTime (fun x => (opt x).elim (fb x) fun a => f (x, a)) encIn encB :=
  optionElimWithInput (body := fun x a => f (x, a)) hopt hfb hf

private lemma optionMapPair {γ α β : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {opt : γ → Option α} {f : γ × α → β}
    (hopt : ComputableInPolyTime opt encIn (encOption encA))
    (hf : ComputableInPolyTime f (encPair encIn encA) encB) :
    ComputableInPolyTime (fun x => (opt x).map fun a => f (x, a)) encIn (encOption encB) :=
  computableInPolyTime_optionMapWithInput (f := fun x a => f (x, a)) hopt hf

private lemma optionBindPair {γ α β : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {opt : γ → Option α} {f : γ × α → Option β}
    (hopt : ComputableInPolyTime opt encIn (encOption encA))
    (hf : ComputableInPolyTime f (encPair encIn encA) (encOption encB)) :
    ComputableInPolyTime (fun x => (opt x).bind fun a => f (x, a)) encIn (encOption encB) :=
  computableInPolyTime_optionBindWithInput (f := fun x a => f (x, a)) hopt hf

/-! ### Table-Level Low-Degree Solver Definitions -/

/-- Canonical sorted list of external links `(u, v)` (`u < v < adj.length`) not internal to any
chain component of `adj`. -/
@[expose] def extLinksTable (adj links : List (List Bool)) : List (ℕ × ℕ) :=
  let n := adj.length
  let comps := (findChainDecompositionTable adj).1
  (List.range n).flatMap fun u =>
    ((List.range n).filter fun v =>
      decide (u < v) && tabLink adj links u v &&
      comps.all fun c =>
        let vs := tabCompVerts c
        !(vs.contains u && vs.contains v)).map fun v => (u, v)

/-- Canonical sorted list of active corners of chain component `c` (corners incident to an external
link in `extLinksTable adj links`). -/
@[expose] def activeCornersListTable (adj links : List (List Bool)) (c : TabComp) : List ℕ :=
  let ext := extLinksTable adj links
  (compCornersTable adj c).filter fun u => ext.any fun e => e.1 == u || e.2 == u

/-- Table-level Case-B classification matching `isCaseBComp`. -/
@[expose] def isCaseBCompTable (adj links : List (List Bool)) (cost : List (List ℕ))
    (c : TabComp) : Bool :=
  let ac := activeCornersListTable adj links c
  if ac.length == 2 then
    let c₁ := ac.getD 0 0
    let c₂ := ac.getD 1 0
    (optLocalCostTable adj links cost c [c₁, c₂]).elim false fun v12 =>
      (optLocalCostTable adj links cost c [c₁]).elim false fun v1 =>
        (optLocalCostTable adj links cost c [c₂]).elim false fun v2 =>
          (optLocalCostTable adj links cost c []).elim true fun v0 =>
            decide (v1 + v2 < v0 + v12)
  else false

/-- Table-level terminal mapping matching `(lgMapVert inst v).1`. -/
@[expose] def lgMapVertTable (adj links : List (List Bool)) (cost : List (List ℕ))
    (v : ℕ) : ℕ :=
  let comps := (findChainDecompositionTable adj).1
  (comps.find? fun c =>
    let ac := activeCornersListTable adj links c
    isCaseBCompTable adj links cost c && (ac.length == 2) && (v == ac.getD 1 0)).elim v
    fun c => (activeCornersListTable adj links c).getD 0 0

/-- Table-level external-link vertex cost shift matching `lgVertShift`. -/
@[expose] def lgVertShiftTable (adj links : List (List Bool)) (cost : List (List ℕ))
    (v : ℕ) : ℤ :=
  let comps := (findChainDecompositionTable adj).1
  (comps.find? fun c =>
    let ac := activeCornersListTable adj links c
    isCaseBCompTable adj links cost c && (ac.length == 2) &&
      (v == ac.getD 0 0 || v == ac.getD 1 0)).elim 0 fun c =>
    let ac := activeCornersListTable adj links c
    let c₁ := ac.getD 0 0
    let c₂ := ac.getD 1 0
    (optLocalCostTable adj links cost c [c₁, c₂]).elim 0 fun v12 =>
      (optLocalCostTable adj links cost c [c₁]).elim 0 fun v1 =>
        (optLocalCostTable adj links cost c [c₂]).elim 0 fun v2 =>
          if v == c₁ then v12 - v2 else if v == c₂ then v12 - v1 else 0

/-- Weighted multigraph gadget edges for component index `i` matching `compGadgetTaggedEdges`. -/
@[expose] def compGadgetEdgesTable (adj links : List (List Bool)) (cost : List (List ℕ))
    (i : ℕ) : List (ℕ × ℕ × ℤ) :=
  let comps := (findChainDecompositionTable adj).1
  let c := comps.getD i (false, [], [])
  let n := adj.length
  let d1 := n + 2 * i
  let d2 := n + 2 * i + 1
  let ac := activeCornersListTable adj links c
  if ac.length == 1 then
    let c₁ := ac.getD 0 0
    (optLocalCostTable adj links cost c [c₁]).elim [] fun v1 =>
      (optLocalCostTable adj links cost c []).elim [] fun v0 => [(c₁, d1, v0 - v1)]
  else if ac.length == 2 then
    let c₁ := ac.getD 0 0
    let c₂ := ac.getD 1 0
    if isCaseBCompTable adj links cost c then
      (optLocalCostTable adj links cost c [c₁, c₂]).elim [] fun v12 =>
        (optLocalCostTable adj links cost c [c₁]).elim [] fun v1 =>
          (optLocalCostTable adj links cost c [c₂]).elim [] fun v2 =>
            (optLocalCostTable adj links cost c []).elim [] fun v0 =>
              [(c₁, d1, v0 + v12 - v1 - v2)]
    else
      (optLocalCostTable adj links cost c [c₁, c₂]).elim [] fun v12 =>
        ((optLocalCostTable adj links cost c [c₂]).elim [] fun v2 => [(c₁, d1, v2 - v12)]) ++
        ((optLocalCostTable adj links cost c [c₁]).elim [] fun v1 => [(c₂, d2, v1 - v12)]) ++
        ((optLocalCostTable adj links cost c []).elim [] fun v0 => [(c₁, c₂, v0 - v12)])
  else []

/-- Full list of weighted multigraph edges for the low-degree reduction (external links followed by
component gadgets), matching `lowDegTaggedEdges`. -/
@[expose] def lowDegEdgesTable (adj links : List (List Bool)) (cost : List (List ℕ)) :
    List (ℕ × ℕ × ℤ) :=
  let comps := (findChainDecompositionTable adj).1
  let ext := extLinksTable adj links
  (ext.map fun p =>
    (lgMapVertTable adj links cost p.1, lgMapVertTable adj links cost p.2,
      (symNatCostAt cost p.1 p.2 : ℤ) + lgVertShiftTable adj links cost p.1 +
        lgVertShiftTable adj links cost p.2)) ++
  ((List.range comps.length).flatMap (compGadgetEdgesTable adj links cost))

/-- Boolean requirement vector of length `adj.length + 2 * comps.length` matching `lowDegReqVerts`.
-/
@[expose] def lowDegReqTable (adj links : List (List Bool)) (cost : List (List ℕ)) : List Bool :=
  let data := findChainDecompositionTable adj
  let comps := data.1
  let lonely := data.2
  (List.range (adj.length + 2 * comps.length)).map fun v =>
    (lonely.contains v && (tabDeg adj v == 3)) ||
    comps.any fun c =>
      let ac := activeCornersListTable adj links c
      if ac.length == 1 then v == ac.getD 0 0
      else if ac.length == 2 then
        if isCaseBCompTable adj links cost c then v == ac.getD 0 0
        else v == ac.getD 0 0 || v == ac.getD 1 0
      else false

/-- Polynomial-time exact solver for `4`-Obstruction Covering when every chain component has cut
degree at most `2` (`Lemma~\ref{lem:degree12edgecover}`, `main.tex:243-246`). -/
@[expose] def solveLowDegree4ObstructionTable (adj links : List (List Bool))
    (cost : List (List ℕ)) : Option (List (ℕ × ℕ)) :=
  let comps := (findChainDecompositionTable adj).1
  let n := adj.length
  if comps.all fun c =>
      (optLocalCoverTable adj links cost c (activeCornersListTable adj links c)).isSome then
    let ext := extLinksTable adj links
    let edges := lowDegEdgesTable adj links cost
    let req := lowDegReqTable adj links cost
    (solveMultiNEdgeCoverTable (n + 2 * comps.length) edges req).map fun idxs =>
      let fExt := (idxs.filter fun idx => decide (idx < ext.length)).map fun idx =>
        ext.getD idx (0, 0)
      let fLoc := comps.flatMap fun c =>
        let sC := (activeCornersListTable adj links c).filter fun u =>
          fExt.any fun e => e.1 == u || e.2 == u
        (optLocalCoverTable adj links cost c sC).getD []
      canonicalizeEdges n (fExt ++ fLoc)
  else none

/-- End-to-end table-level `3/2`-approximation algorithm for `4`-Obstruction Covering. -/
@[expose] def solve4ObstructionApproxTable (adj links : List (List Bool)) (cost : List (List ℕ)) :
    Option (List (ℕ × ℕ)) :=
  (computePartialCoverTable adj links cost).bind fun f1 =>
    let red := reducedInstanceTable adj links cost f1
    (solveLowDegree4ObstructionTable red.1 red.2.1 red.2.2).map fun f2 =>
      liftReducedCoverTable adj.length f1 f2

/-- Complement adjacency table matching `(tableSimpleGraph base)ᶜ`. -/
@[expose] def complAdjTable (base : List (List Bool)) : List (List Bool) :=
  let n := base.length
  (List.range n).map fun u => (List.range n).map fun v => decide (u ≠ v) && !(cAdj base u v)

/-- End-to-end table-level `3/2`-approximation algorithm for `(n - 4)`-Node-Connectivity
Augmentation (`Theorem~\ref{thm:3/2-apx}`, `main.tex:173-176`). -/
@[expose] def solveNodeConnAug4ApproxTable (base links : List (List Bool)) (cost : List (List ℕ)) :
    Option (List (ℕ × ℕ)) :=
  solve4ObstructionApproxTable (complAdjTable base) links cost

/-- Polynomial-time feasibility checker for `(n - 4)`-Node-Connectivity Augmentation: checks that
`E` is a duplicate-free list of undirected links in `links ∩ baseᶜ` hitting every degree-`3` vertex
and every `4`-cycle of `baseᶜ`. -/
@[expose] def checkFeasibleNodeConnAug4 (base links : List (List Bool)) (E : List (ℕ × ℕ)) : Bool :=
  let n := base.length
  let g := complAdjTable base
  (E.all fun e => decide (e.1 < n) && decide (e.2 < n) && tabLink g links e.1 e.2) &&
  ((List.range E.length).all fun i =>
    (List.range E.length).all fun j =>
      let e₁ := E.getD i (0, 0)
      let e₂ := E.getD j (0, 0)
      (i == j) ||
        !((e₁.1 == e₂.1 && e₁.2 == e₂.2) || (e₁.1 == e₂.2 && e₁.2 == e₂.1))) &&
  ((List.range n).all fun v =>
    if tabDeg g v == 3 then E.any fun e => e.1 == v || e.2 == v else true) &&
  ((List.range n).all fun a => (List.range n).all fun b =>
    (List.range n).all fun c => (List.range n).all fun d =>
      if decide (a ≠ b) && decide (a ≠ c) && decide (a ≠ d) &&
         decide (b ≠ c) && decide (b ≠ d) && decide (c ≠ d) &&
         cAdj g a b && cAdj g b c && cAdj g c d && cAdj g d a then
        edgeInListBool E a b || edgeInListBool E b c ||
          edgeInListBool E c d || edgeInListBool E d a
      else true)

/-! ### Polynomial-Time Certificates -/

private lemma computableInPolyTime_tabCompVerts :
    ComputableInPolyTime tabCompVerts encTabComp (encList encUnary) := by
  have huv := snd encBool (encPair (encList encUnary) (encList encUnary))
  have hres := listAppend'
    ((fst (encList encUnary) (encList encUnary)).comp huv)
    ((snd (encList encUnary) (encList encUnary)).comp huv)
  exact polyEq hres fun ⟨_, _, _⟩ => rfl

private lemma computableInPolyTime_extLinksTable :
    ComputableInPolyTime (fun p : List (List Bool) × List (List Bool) => extLinksTable p.1 p.2)
      (encPair encAdjTable encAdjTable) encEdgeList := by
  let encIn := encPair encAdjTable encAdjTable
  let encU := encPair encIn encUnary
  let encUV := encPair encU encUnary
  have hadj := fst encAdjTable encAdjTable
  have hlinks := snd encAdjTable encAdjTable
  have hn := (length_list (encList encBool)).comp hadj
  have hcomps := (fst (encList encTabComp) (encList encUnary)).comp
    (computableInPolyTime_findChainDecompositionTable.comp hadj)
  have hadj1 := hadj.comp (fst encIn encUnary)
  have hlinks1 := hlinks.comp (fst encIn encUnary)
  have hn1 := hn.comp (fst encIn encUnary)
  have hcomps1 := hcomps.comp (fst encIn encUnary)
  have hu1 := snd encIn encUnary
  have hadj2 := hadj1.comp (fst encU encUnary)
  have hlinks2 := hlinks1.comp (fst encU encUnary)
  have hcomps2 := hcomps1.comp (fst encU encUnary)
  have hu2 := hu1.comp (fst encU encUnary)
  have hv2 := snd encU encUnary
  have hvs3 := computableInPolyTime_tabCompVerts.comp (snd encUV encTabComp)
  have hall := allPair hcomps2
    (bool_not.comp (bool_and.comp
      ((computableInPolyTime_listContains hvs3 (hu2.comp (fst encUV encTabComp))).prod
       (computableInPolyTime_listContains hvs3 (hv2.comp (fst encUV encTabComp))))))
  have hfil := filterPair (unary_range' hn1)
    (bool_and.comp
      ((bool_and.comp ((unary_lt' hu2 hv2).prod
        (computableInPolyTime_tabLink hadj2 hlinks2 hu2 hv2))).prod hall))
  have hrow := mapPair hfil ((hu1.comp (fst encU encUnary)).prod (snd encU encUnary))
  have hres := flatMapPair (unary_range' hn) hrow
  exact polyEq hres fun ⟨adj, links⟩ => by simp only [extLinksTable, Function.comp_apply]

private lemma computableInPolyTime_activeCornersListTable :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × TabComp =>
        activeCornersListTable p.1.1 p.1.2 p.2)
      (encPair (encPair encAdjTable encAdjTable) encTabComp) (encList encUnary) := by
  let encAL := encPair encAdjTable encAdjTable
  let encIn := encPair encAL encTabComp
  let encU := encPair encIn encUnary
  have hal := fst encAL encTabComp
  have hadj := (fst encAdjTable encAdjTable).comp hal
  have hc := snd encAL encTabComp
  have hcorn := computableInPolyTime_compCornersTable.comp (hadj.prod hc)
  have hext := computableInPolyTime_extLinksTable.comp hal
  have hext1 := hext.comp (fst encIn encUnary)
  have hu1 := snd encIn encUnary
  have he1 := (fst encUnary encUnary).comp (snd encU encEdge)
  have he2 := (snd encUnary encUnary).comp (snd encU encEdge)
  have hu2 := hu1.comp (fst encU encEdge)
  have hany := anyPair hext1 (bool_or.comp ((unary_beq he1 hu2).prod (unary_beq he2 hu2)))
  have hres := filterPair hcorn hany
  exact polyEq hres fun ⟨⟨adj, links⟩, c⟩ => by
    simp only [activeCornersListTable, Function.comp_apply]

private lemma computableInPolyTime_isCaseBCompTable :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool) × List (List ℕ)) × TabComp =>
        isCaseBCompTable p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair encObs4Table encTabComp) encBool := by
  let encIn := encPair encObs4Table encTabComp
  let enc1 := encPair encIn encIntBin
  let enc2 := encPair enc1 encIntBin
  let enc3 := encPair enc2 encIntBin
  have hobs := fst encObs4Table encTabComp
  have hadj := (fst encAdjTable (encPair encAdjTable encNatTable)).comp hobs
  have hlinks := (fst encAdjTable encNatTable).comp
    ((snd encAdjTable (encPair encAdjTable encNatTable)).comp hobs)
  have hc := snd encObs4Table encTabComp
  have hac := computableInPolyTime_activeCornersListTable.comp ((hadj.prod hlinks).prod hc)
  have hc1 := listGetDWithInput hac (const 0) 0
  have hc2 := listGetDWithInput hac (const 1) 0
  have h12 := computableInPolyTime_optLocalCostTable.comp
    (hobs.prod (hc.prod (cons' hc1 (cons' hc2 (const [])))))
  have h1 := computableInPolyTime_optLocalCostTable.comp
    (hobs.prod (hc.prod (cons' hc1 (const []))))
  have h2 := computableInPolyTime_optLocalCostTable.comp
    (hobs.prod (hc.prod (cons' hc2 (const []))))
  have h0 := computableInPolyTime_optLocalCostTable.comp (hobs.prod (hc.prod (const [])))
  have hv12_4 := (snd encIn encIntBin).comp
    ((fst enc1 encIntBin).comp ((fst enc2 encIntBin).comp (fst enc3 encIntBin)))
  have hv1_4 := (snd enc1 encIntBin).comp ((fst enc2 encIntBin).comp (fst enc3 encIntBin))
  have hv2_4 := (snd enc2 encIntBin).comp (fst enc3 encIntBin)
  have hv0_4 := snd enc3 encIntBin
  have hcmp := intBin_lt' (intBin_add' hv1_4 hv2_4) (intBin_add' hv0_4 hv12_4)
  have he0 := optionElimPair
    (h0.comp ((fst encIn encIntBin).comp ((fst enc1 encIntBin).comp (fst enc2 encIntBin))))
    (const true) hcmp
  have he2 := optionElimPair (h2.comp ((fst encIn encIntBin).comp (fst enc1 encIntBin)))
    (const false) he0
  have he1 := optionElimPair (h1.comp (fst encIn encIntBin)) (const false) he2
  have he12 := optionElimPair h12 (const false) he1
  have hres := ComputableInPolyTime.ite (unary_beq ((length_list encUnary).comp hac) (const 2))
    he12 (const false)
  exact polyEq hres fun ⟨⟨adj, links, cost⟩, c⟩ => by
    simp only [isCaseBCompTable, Function.comp_apply]

private lemma computableInPolyTime_lgMapVertTable :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool) × List (List ℕ)) × ℕ =>
        lgMapVertTable p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair encObs4Table encUnary) encUnary := by
  let encIn := encPair encObs4Table encUnary
  have hobs := fst encObs4Table encUnary
  have hadj := (fst encAdjTable (encPair encAdjTable encNatTable)).comp hobs
  have hlinks := (fst encAdjTable encNatTable).comp
    ((snd encAdjTable (encPair encAdjTable encNatTable)).comp hobs)
  have hv := snd encObs4Table encUnary
  have hcomps := (fst (encList encTabComp) (encList encUnary)).comp
    (computableInPolyTime_findChainDecompositionTable.comp hadj)
  have hobs1 := hobs.comp (fst encIn encTabComp)
  have hadj1 := hadj.comp (fst encIn encTabComp)
  have hlinks1 := hlinks.comp (fst encIn encTabComp)
  have hv1 := hv.comp (fst encIn encTabComp)
  have hc1 := snd encIn encTabComp
  have hac1 := computableInPolyTime_activeCornersListTable.comp ((hadj1.prod hlinks1).prod hc1)
  have hpred := bool_and.comp
    ((bool_and.comp
      ((computableInPolyTime_isCaseBCompTable.comp (hobs1.prod hc1)).prod
       (unary_beq ((length_list encUnary).comp hac1) (const 2)))).prod
      (unary_beq hv1 (listGetDWithInput hac1 (const 1) 0)))
  have hres := optionElimPair (findPair hcomps hpred) hv (listGetDWithInput hac1 (const 0) 0)
  exact polyEq hres fun ⟨⟨adj, links, cost⟩, v⟩ => by
    simp only [lgMapVertTable, Function.comp_apply]

private lemma computableInPolyTime_lgVertShiftTable :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool) × List (List ℕ)) × ℕ =>
        lgVertShiftTable p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair encObs4Table encUnary) encIntBin := by
  let encIn := encPair encObs4Table encUnary
  let encC := encPair encIn encTabComp
  let enc1 := encPair encC encIntBin
  let enc2 := encPair enc1 encIntBin
  have hobs := fst encObs4Table encUnary
  have hadj := (fst encAdjTable (encPair encAdjTable encNatTable)).comp hobs
  have hlinks := (fst encAdjTable encNatTable).comp
    ((snd encAdjTable (encPair encAdjTable encNatTable)).comp hobs)
  have hv := snd encObs4Table encUnary
  have hcomps := (fst (encList encTabComp) (encList encUnary)).comp
    (computableInPolyTime_findChainDecompositionTable.comp hadj)
  have hobs1 := hobs.comp (fst encIn encTabComp)
  have hadj1 := hadj.comp (fst encIn encTabComp)
  have hlinks1 := hlinks.comp (fst encIn encTabComp)
  have hv1 := hv.comp (fst encIn encTabComp)
  have hc1 := snd encIn encTabComp
  have hac1 := computableInPolyTime_activeCornersListTable.comp ((hadj1.prod hlinks1).prod hc1)
  have hc1_0 := listGetDWithInput hac1 (const 0) 0
  have hc1_1 := listGetDWithInput hac1 (const 1) 0
  have hpred := bool_and.comp
    ((bool_and.comp
      ((computableInPolyTime_isCaseBCompTable.comp (hobs1.prod hc1)).prod
       (unary_beq ((length_list encUnary).comp hac1) (const 2)))).prod
      (bool_or.comp ((unary_beq hv1 hc1_0).prod (unary_beq hv1 hc1_1))))
  have h12 := computableInPolyTime_optLocalCostTable.comp
    (hobs1.prod (hc1.prod (cons' hc1_0 (cons' hc1_1 (const [])))))
  have h1 := computableInPolyTime_optLocalCostTable.comp
    (hobs1.prod (hc1.prod (cons' hc1_0 (const []))))
  have h2 := computableInPolyTime_optLocalCostTable.comp
    (hobs1.prod (hc1.prod (cons' hc1_1 (const []))))
  have hv_3 := hv1.comp ((fst encC encIntBin).comp ((fst enc1 encIntBin).comp (fst enc2 encIntBin)))
  have hc0_3 := hc1_0.comp
    ((fst encC encIntBin).comp ((fst enc1 encIntBin).comp (fst enc2 encIntBin)))
  have hc1_3 := hc1_1.comp
    ((fst encC encIntBin).comp ((fst enc1 encIntBin).comp (fst enc2 encIntBin)))
  have hv12_3 := (snd encC encIntBin).comp ((fst enc1 encIntBin).comp (fst enc2 encIntBin))
  have hv1_3 := (snd enc1 encIntBin).comp (fst enc2 encIntBin)
  have hv2_3 := snd enc2 encIntBin
  have hite := ComputableInPolyTime.ite (unary_beq hv_3 hc0_3) (intBin_sub' hv12_3 hv2_3)
    (ComputableInPolyTime.ite (unary_beq hv_3 hc1_3) (intBin_sub' hv12_3 hv1_3) (const (0 : ℤ)))
  have he2 := optionElimPair (h2.comp ((fst encC encIntBin).comp (fst enc1 encIntBin)))
    (const (0 : ℤ)) hite
  have he1 := optionElimPair (h1.comp (fst encC encIntBin)) (const (0 : ℤ)) he2
  have he12 := optionElimPair h12 (const (0 : ℤ)) he1
  have hres := optionElimPair (findPair hcomps hpred) (const (0 : ℤ)) he12
  exact polyEq hres fun ⟨⟨adj, links, cost⟩, v⟩ => by
    simp only [lgVertShiftTable, Function.comp_apply]

private lemma computableInPolyTime_compGadgetEdgesTable :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool) × List (List ℕ)) × ℕ =>
        compGadgetEdgesTable p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair encObs4Table encUnary) (encList encWeightedEdge) := by
  let encIn := encPair encObs4Table encUnary
  let enc1 := encPair encIn encIntBin
  let enc2 := encPair enc1 encIntBin
  let enc3 := encPair enc2 encIntBin
  have hobs := fst encObs4Table encUnary
  have hadj := (fst encAdjTable (encPair encAdjTable encNatTable)).comp hobs
  have hlinks := (fst encAdjTable encNatTable).comp
    ((snd encAdjTable (encPair encAdjTable encNatTable)).comp hobs)
  have hi := snd encObs4Table encUnary
  have hn := (length_list (encList encBool)).comp hadj
  have hcomps := (fst (encList encTabComp) (encList encUnary)).comp
    (computableInPolyTime_findChainDecompositionTable.comp hadj)
  have hc := listGetDWithInput hcomps hi (false, [], [])
  have hd1 := unary_add' hn (unary_mul' (const 2) hi)
  have hd2 := unary_add' hd1 (const 1)
  have hac := computableInPolyTime_activeCornersListTable.comp ((hadj.prod hlinks).prod hc)
  have hc1 := listGetDWithInput hac (const 0) 0
  have hc2 := listGetDWithInput hac (const 1) 0
  have h12 := computableInPolyTime_optLocalCostTable.comp
    (hobs.prod (hc.prod (cons' hc1 (cons' hc2 (const [])))))
  have h1 := computableInPolyTime_optLocalCostTable.comp
    (hobs.prod (hc.prod (cons' hc1 (const []))))
  have h2 := computableInPolyTime_optLocalCostTable.comp
    (hobs.prod (hc.prod (cons' hc2 (const []))))
  have h0 := computableInPolyTime_optLocalCostTable.comp (hobs.prod (hc.prod (const [])))
  have hisB := computableInPolyTime_isCaseBCompTable.comp (hobs.prod hc)
  -- Branch `ac.length == 1`:
  have hp2 := (fst encIn encIntBin).comp (fst enc1 encIntBin)
  have hv12_2 := (snd encIn encIntBin).comp (fst enc1 encIntBin)
  have hbr1_in := optionElimPair (h0.comp (fst encIn encIntBin)) (const [])
    (cons' ((hc1.comp hp2).prod ((hd1.comp hp2).prod (intBin_sub' (snd enc1 encIntBin) hv12_2)))
      (const []))
  have hbr1 := optionElimPair h1 (const []) hbr1_in
  -- Branch `ac.length == 2` and `isCaseBCompTable = true`:
  have hp4 := (fst encIn encIntBin).comp ((fst enc1 encIntBin).comp ((fst enc2 encIntBin).comp
    (fst enc3 encIntBin)))
  have hv12_4 := (snd encIn encIntBin).comp ((fst enc1 encIntBin).comp ((fst enc2 encIntBin).comp
    (fst enc3 encIntBin)))
  have hv1_4 := (snd enc1 encIntBin).comp ((fst enc2 encIntBin).comp (fst enc3 encIntBin))
  have hv2_4 := (snd enc2 encIntBin).comp (fst enc3 encIntBin)
  have hv0_4 := snd enc3 encIntBin
  have hbrB_0 := optionElimPair
    (h0.comp ((fst encIn encIntBin).comp ((fst enc1 encIntBin).comp (fst enc2 encIntBin))))
    (const [])
    (cons' ((hc1.comp hp4).prod ((hd1.comp hp4).prod
      (intBin_sub' (intBin_sub' (intBin_add' hv0_4 hv12_4) hv1_4) hv2_4))) (const []))
  have hbrB_2 := optionElimPair (h2.comp ((fst encIn encIntBin).comp (fst enc1 encIntBin)))
    (const []) hbrB_0
  have hbrB_1 := optionElimPair (h1.comp (fst encIn encIntBin)) (const []) hbrB_2
  have hbrB := optionElimPair h12 (const []) hbrB_1
  -- Branch `ac.length == 2` and `isCaseBCompTable = false`:
  have hA1 := optionElimPair (h2.comp (fst encIn encIntBin)) (const [])
    (cons' ((hc1.comp hp2).prod ((hd1.comp hp2).prod (intBin_sub' (snd enc1 encIntBin) hv12_2)))
      (const []))
  have hA2 := optionElimPair (h1.comp (fst encIn encIntBin)) (const [])
    (cons' ((hc2.comp hp2).prod ((hd2.comp hp2).prod (intBin_sub' (snd enc1 encIntBin) hv12_2)))
      (const []))
  have hA3 := optionElimPair (h0.comp (fst encIn encIntBin)) (const [])
    (cons' ((hc1.comp hp2).prod ((hc2.comp hp2).prod (intBin_sub' (snd enc1 encIntBin) hv12_2)))
      (const []))
  have hbrA := optionElimPair h12 (const []) (listAppend' (listAppend' hA1 hA2) hA3)
  have hres := ComputableInPolyTime.ite (unary_beq ((length_list encUnary).comp hac) (const 1)) hbr1
    (ComputableInPolyTime.ite (unary_beq ((length_list encUnary).comp hac) (const 2))
      (ComputableInPolyTime.ite hisB hbrB hbrA) (const []))
  exact polyEq hres fun ⟨⟨adj, links, cost⟩, i⟩ => by
    simp only [compGadgetEdgesTable, Function.comp_apply]

private lemma computableInPolyTime_lowDegEdgesTable :
    ComputableInPolyTime
      (fun p : List (List Bool) × List (List Bool) × List (List ℕ) =>
        lowDegEdgesTable p.1 p.2.1 p.2.2)
      encObs4Table (encList encWeightedEdge) := by
  let encIn := encObs4Table
  have hadj := fst encAdjTable (encPair encAdjTable encNatTable)
  have hlinks := (fst encAdjTable encNatTable).comp
    (snd encAdjTable (encPair encAdjTable encNatTable))
  have hcost := (snd encAdjTable encNatTable).comp
    (snd encAdjTable (encPair encAdjTable encNatTable))
  have hcomps := (fst (encList encTabComp) (encList encUnary)).comp
    (computableInPolyTime_findChainDecompositionTable.comp hadj)
  have hext := computableInPolyTime_extLinksTable.comp (hadj.prod hlinks)
  have hobs1 := fst encIn encEdge
  have hcost1 := hcost.comp hobs1
  have hp1 := (fst encUnary encUnary).comp (snd encIn encEdge)
  have hp2 := (snd encUnary encUnary).comp (snd encIn encEdge)
  have hm1 := computableInPolyTime_lgMapVertTable.comp (hobs1.prod hp1)
  have hm2 := computableInPolyTime_lgMapVertTable.comp (hobs1.prod hp2)
  have hw := intBin_add'
    (intBin_add' (intBin_natCast.comp (computableInPolyTime_symNatCostAt hcost1 hp1 hp2))
      (computableInPolyTime_lgVertShiftTable.comp (hobs1.prod hp1)))
    (computableInPolyTime_lgVertShiftTable.comp (hobs1.prod hp2))
  have hmap := mapPair hext (hm1.prod (hm2.prod hw))
  have hgad := flatMapPair (unary_range' ((length_list encTabComp).comp hcomps))
    computableInPolyTime_compGadgetEdgesTable
  exact polyEq (listAppend' hmap hgad) fun ⟨adj, links, cost⟩ => by
    simp only [lowDegEdgesTable, Function.comp_apply]

private lemma computableInPolyTime_lowDegReqTable :
    ComputableInPolyTime
      (fun p : List (List Bool) × List (List Bool) × List (List ℕ) =>
        lowDegReqTable p.1 p.2.1 p.2.2)
      encObs4Table (encList encBool) := by
  let encIn := encObs4Table
  let encV := encPair encIn encUnary
  have hadj := fst encAdjTable (encPair encAdjTable encNatTable)
  have hlinks := (fst encAdjTable encNatTable).comp
    (snd encAdjTable (encPair encAdjTable encNatTable))
  have hdata := computableInPolyTime_findChainDecompositionTable.comp hadj
  have hcomps := (fst (encList encTabComp) (encList encUnary)).comp hdata
  have hlonely := (snd (encList encTabComp) (encList encUnary)).comp hdata
  have hlen := unary_add' ((length_list (encList encBool)).comp hadj)
    (unary_mul' (const 2) ((length_list encTabComp).comp hcomps))
  have hobs1 := fst encIn encUnary
  have hadj1 := hadj.comp hobs1
  have hlinks1 := hlinks.comp hobs1
  have hcomps1 := hcomps.comp hobs1
  have hlonely1 := hlonely.comp hobs1
  have hv1 := snd encIn encUnary
  have hlon := bool_and.comp
    ((computableInPolyTime_listContains hlonely1 hv1).prod
     (unary_beq (computableInPolyTime_tabDeg.comp (hadj1.prod hv1)) (const 3)))
  have hobs2 := hobs1.comp (fst encV encTabComp)
  have hadj2 := hadj1.comp (fst encV encTabComp)
  have hlinks2 := hlinks1.comp (fst encV encTabComp)
  have hv2 := hv1.comp (fst encV encTabComp)
  have hc2 := snd encV encTabComp
  have hac2 := computableInPolyTime_activeCornersListTable.comp ((hadj2.prod hlinks2).prod hc2)
  have hc2_0 := listGetDWithInput hac2 (const 0) 0
  have hc2_1 := listGetDWithInput hac2 (const 1) 0
  have hccheck := ComputableInPolyTime.ite (unary_beq ((length_list encUnary).comp hac2) (const 1))
    (unary_beq hv2 hc2_0)
    (ComputableInPolyTime.ite (unary_beq ((length_list encUnary).comp hac2) (const 2))
      (ComputableInPolyTime.ite (computableInPolyTime_isCaseBCompTable.comp (hobs2.prod hc2))
        (unary_beq hv2 hc2_0) (bool_or.comp ((unary_beq hv2 hc2_0).prod (unary_beq hv2 hc2_1))))
      (const false))
  have hany := anyPair hcomps1 hccheck
  have hres := mapPair (unary_range' hlen) (bool_or.comp (hlon.prod hany))
  exact polyEq hres fun ⟨adj, links, cost⟩ => by simp only [lowDegReqTable, Function.comp_apply]

/-- `solveLowDegree4ObstructionTable` is computable in polynomial time. -/
theorem computableInPolyTime_solveLowDegree4ObstructionTable :
    ComputableInPolyTime
      (fun p : List (List Bool) × List (List Bool) × List (List ℕ) =>
        solveLowDegree4ObstructionTable p.1 p.2.1 p.2.2)
      encObs4Table (encOption encEdgeList) := by
  let encIn := encObs4Table
  let encI := encPair encIn (encList encUnary)
  let encIC := encPair encI encTabComp
  let encICU := encPair encIC encUnary
  have hadj := fst encAdjTable (encPair encAdjTable encNatTable)
  have hlinks := (fst encAdjTable encNatTable).comp
    (snd encAdjTable (encPair encAdjTable encNatTable))
  have hn := (length_list (encList encBool)).comp hadj
  have hcomps := (fst (encList encTabComp) (encList encUnary)).comp
    (computableInPolyTime_findChainDecompositionTable.comp hadj)
  have hall := allPair hcomps
    (optionIsSome (computableInPolyTime_optLocalCoverTable.comp
      ((fst encIn encTabComp).prod ((snd encIn encTabComp).prod
        (computableInPolyTime_activeCornersListTable.comp
          (((hadj.comp (fst encIn encTabComp)).prod (hlinks.comp (fst encIn encTabComp))).prod
            (snd encIn encTabComp)))))))
  have hsol := computableInPolyTime_solveMultiNEdgeCoverTable.comp
    ((unary_add' hn (unary_mul' (const 2) ((length_list encTabComp).comp hcomps))).prod
      (computableInPolyTime_lowDegEdgesTable.prod computableInPolyTime_lowDegReqTable))
  have hobsI := fst encIn (encList encUnary)
  have hadjI := hadj.comp hobsI
  have hlinksI := hlinks.comp hobsI
  have hnI := hn.comp hobsI
  have hcompsI := hcomps.comp hobsI
  have hextI := computableInPolyTime_extLinksTable.comp (hadjI.prod hlinksI)
  have hidxs := snd encIn (encList encUnary)
  have hfExtIdx := filterPair hidxs
    (unary_lt' (snd encI encUnary) (((length_list encEdge).comp hextI).comp (fst encI encUnary)))
  have hfExt := mapPair hfExtIdx
    (listGetDWithInput (hextI.comp (fst encI encUnary)) (snd encI encUnary) (0, 0))
  have hobsIC := hobsI.comp (fst encI encTabComp)
  have hadjIC := hadjI.comp (fst encI encTabComp)
  have hlinksIC := hlinksI.comp (fst encI encTabComp)
  have hfExtIC := hfExt.comp (fst encI encTabComp)
  have hcIC := snd encI encTabComp
  have hacIC := computableInPolyTime_activeCornersListTable.comp
    ((hadjIC.prod hlinksIC).prod hcIC)
  have he1 := (fst encUnary encUnary).comp (snd encICU encEdge)
  have he2 := (snd encUnary encUnary).comp (snd encICU encEdge)
  have huICU := (snd encIC encUnary).comp (fst encICU encEdge)
  have hsC := filterPair hacIC
    (anyPair (hfExtIC.comp (fst encIC encUnary))
      (bool_or.comp ((unary_beq he1 huICU).prod (unary_beq he2 huICU))))
  have hlocOne := computableInPolyTime_optionGetDWithInput
    (computableInPolyTime_optLocalCoverTable.comp (hobsIC.prod (hcIC.prod hsC))) (const [])
  have hfLoc := flatMapPair hcompsI hlocOne
  have hdec := computableInPolyTime_canonicalizeEdges.comp (hnI.prod (listAppend' hfExt hfLoc))
  have hmap := optionMapPair hsol hdec
  have hres := ComputableInPolyTime.ite hall hmap (const (encOut := encOption encEdgeList) none)
  exact polyEq hres fun ⟨adj, links, cost⟩ => by
    simp only [solveLowDegree4ObstructionTable, Function.comp_apply]

/-- `solve4ObstructionApproxTable` is computable in polynomial time. -/
theorem computableInPolyTime_solve4ObstructionApproxTable :
    ComputableInPolyTime
      (fun p : List (List Bool) × List (List Bool) × List (List ℕ) =>
        solve4ObstructionApproxTable p.1 p.2.1 p.2.2)
      encObs4Table (encOption encEdgeList) := by
  let encIn := encObs4Table
  let encF1 := encPair encIn encEdgeList
  have hsol2 := computableInPolyTime_solveLowDegree4ObstructionTable.comp
    computableInPolyTime_reducedInstanceTable
  have hn := ((length_list (encList encBool)).comp
    (fst encAdjTable (encPair encAdjTable encNatTable))).comp (fst encIn encEdgeList)
  have hlift := computableInPolyTime_liftReducedCoverTable.comp
    ((hn.comp (fst encF1 encEdgeList)).prod
      (((snd encIn encEdgeList).comp (fst encF1 encEdgeList)).prod (snd encF1 encEdgeList)))
  have hres := optionBindPair computableInPolyTime_computePartialCoverTable
    (optionMapPair hsol2 hlift)
  exact polyEq hres fun ⟨adj, links, cost⟩ => by
    simp only [solve4ObstructionApproxTable, Function.comp_apply]

/-- `complAdjTable` is computable in polynomial time. -/
theorem computableInPolyTime_complAdjTable :
    ComputableInPolyTime complAdjTable encAdjTable encAdjTable := by
  let encU := encPair encAdjTable encUnary
  have hn := length_list (encList encBool)
  have hb2 := (fst encAdjTable encUnary).comp (fst encU encUnary)
  have hu2 := (snd encAdjTable encUnary).comp (fst encU encUnary)
  have hv2 := snd encU encUnary
  have hentry := bool_and.comp
    ((bool_not.comp (unary_eq' hu2 hv2)).prod
      (bool_not.comp (computableInPolyTime_cAdj hb2 hu2 hv2)))
  have hrow := mapPair (unary_range' (hn.comp (fst encAdjTable encUnary))) hentry
  have hres := mapPair (unary_range' hn) hrow
  exact polyEq hres fun base => by
    simp only [complAdjTable, Function.comp_apply, decide_not]

/-- `solveNodeConnAug4ApproxTable` is computable in polynomial time. -/
theorem computableInPolyTime_solveNodeConnAug4ApproxTable :
    ComputableInPolyTime
      (fun p : List (List Bool) × List (List Bool) × List (List ℕ) =>
        solveNodeConnAug4ApproxTable p.1 p.2.1 p.2.2)
      encObs4Table (encOption encEdgeList) := by
  have hb := fst encAdjTable (encPair encAdjTable encNatTable)
  have hlc := snd encAdjTable (encPair encAdjTable encNatTable)
  have hres := computableInPolyTime_solve4ObstructionApproxTable.comp
    ((computableInPolyTime_complAdjTable.comp hb).prod hlc)
  exact polyEq hres fun ⟨base, links, cost⟩ => by
    simp only [solveNodeConnAug4ApproxTable, Function.comp_apply]

/-- `checkFeasibleNodeConnAug4` is computable in polynomial time. -/
theorem computableInPolyTime_checkFeasibleNodeConnAug4 :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × List (ℕ × ℕ) =>
        checkFeasibleNodeConnAug4 p.1.1 p.1.2 p.2)
      (encPair (encPair encAdjTable encAdjTable) encEdgeList) encBool := by
  let encBL := encPair encAdjTable encAdjTable
  let encIn := encPair encBL encEdgeList
  let encI := encPair encIn encUnary
  let encV := encPair encIn encUnary
  let encA := encPair encIn encUnary
  let encAB := encPair encA encUnary
  let encABC := encPair encAB encUnary
  let encABCD := encPair encABC encUnary
  have hbase := (fst encAdjTable encAdjTable).comp (fst encBL encEdgeList)
  have hlinks := (snd encAdjTable encAdjTable).comp (fst encBL encEdgeList)
  have hE := snd encBL encEdgeList
  have hn := (length_list (encList encBool)).comp hbase
  have hg := computableInPolyTime_complAdjTable.comp hbase
  -- Check 1: every edge of `E` is in `links ∩ baseᶜ` with endpoints `< n`:
  have he1 := (fst encUnary encUnary).comp (snd encIn encEdge)
  have he2 := (snd encUnary encUnary).comp (snd encIn encEdge)
  have hsub := allPair hE
    (bool_and.comp
      ((bool_and.comp ((unary_lt' he1 (hn.comp (fst encIn encEdge))).prod
        (unary_lt' he2 (hn.comp (fst encIn encEdge))))).prod
       (computableInPolyTime_tabLink (hg.comp (fst encIn encEdge))
         (hlinks.comp (fst encIn encEdge)) he1 he2)))
  -- Check 2: no duplicate undirected edges in `E`:
  have hElen := (length_list encEdge).comp hE
  have hEij := hE.comp ((fst encIn encUnary).comp (fst encI encUnary))
  have hi2 := (snd encIn encUnary).comp (fst encI encUnary)
  have hj2 := snd encI encUnary
  have he_i := listGetDWithInput hEij hi2 (0, 0)
  have he_j := listGetDWithInput hEij hj2 (0, 0)
  have hei1 := (fst encUnary encUnary).comp he_i
  have hei2 := (snd encUnary encUnary).comp he_i
  have hej1 := (fst encUnary encUnary).comp he_j
  have hej2 := (snd encUnary encUnary).comp he_j
  have hnd := allPair (unary_range' hElen)
    (allPair (unary_range' (hElen.comp (fst encIn encUnary)))
      (bool_or.comp ((unary_beq hi2 hj2).prod
        (bool_not.comp (bool_or.comp
          ((bool_and.comp ((unary_beq hei1 hej1).prod (unary_beq hei2 hej2))).prod
           (bool_and.comp ((unary_beq hei1 hej2).prod (unary_beq hei2 hej1)))))))))
  -- Check 3: every degree-`3` vertex of `baseᶜ` is incident to `E`:
  have hinc := anyPair (hE.comp (fst encIn encUnary))
    (bool_or.comp
      ((unary_beq ((fst encUnary encUnary).comp (snd encV encEdge))
        ((snd encIn encUnary).comp (fst encV encEdge))).prod
       (unary_beq ((snd encUnary encUnary).comp (snd encV encEdge))
        ((snd encIn encUnary).comp (fst encV encEdge)))))
  have hdeg3 := allPair (unary_range' hn)
    (ComputableInPolyTime.ite
      (unary_beq (computableInPolyTime_tabDeg.comp
        ((hg.comp (fst encIn encUnary)).prod (snd encIn encUnary))) (const 3))
      hinc (const true))
  -- Check 4: every `4`-cycle of `baseᶜ` contains an edge of `E`:
  have hp4 := (fst encIn encUnary).comp
    ((fst encA encUnary).comp ((fst encAB encUnary).comp (fst encABC encUnary)))
  have hg4 := hg.comp hp4
  have hE4 := hE.comp hp4
  have ha4 := (snd encIn encUnary).comp
    ((fst encA encUnary).comp ((fst encAB encUnary).comp (fst encABC encUnary)))
  have hb4 := (snd encA encUnary).comp ((fst encAB encUnary).comp (fst encABC encUnary))
  have hc4 := (snd encAB encUnary).comp (fst encABC encUnary)
  have hd4 := snd encABC encUnary
  have hneq := fun (x y : _ → ℕ) (hx : ComputableInPolyTime x encABCD encUnary)
      (hy : ComputableInPolyTime y encABCD encUnary) => bool_not.comp (unary_eq' hx hy)
  have hsqCond := bool_and.comp
    ((bool_and.comp
      ((bool_and.comp
        ((bool_and.comp
          ((bool_and.comp
            ((bool_and.comp
              ((bool_and.comp
                ((bool_and.comp
                  ((bool_and.comp ((hneq _ _ ha4 hb4).prod (hneq _ _ ha4 hc4))).prod
                    (hneq _ _ ha4 hd4))).prod (hneq _ _ hb4 hc4))).prod
                (hneq _ _ hb4 hd4))).prod (hneq _ _ hc4 hd4))).prod
            (computableInPolyTime_cAdj hg4 ha4 hb4))).prod
          (computableInPolyTime_cAdj hg4 hb4 hc4))).prod
        (computableInPolyTime_cAdj hg4 hc4 hd4))).prod
      (computableInPolyTime_cAdj hg4 hd4 ha4))
  have hhit := bool_or.comp
    ((bool_or.comp
      ((bool_or.comp
        ((computableInPolyTime_edgeInListBool.comp (hE4.prod (ha4.prod hb4))).prod
         (computableInPolyTime_edgeInListBool.comp (hE4.prod (hb4.prod hc4))))).prod
        (computableInPolyTime_edgeInListBool.comp (hE4.prod (hc4.prod hd4))))).prod
      (computableInPolyTime_edgeInListBool.comp (hE4.prod (hd4.prod ha4))))
  have hsq := allPair (unary_range' hn)
    (allPair (unary_range' (hn.comp (fst encIn encUnary)))
      (allPair (unary_range' (hn.comp ((fst encIn encUnary).comp (fst encA encUnary))))
        (allPair
          (unary_range'
            (hn.comp ((fst encIn encUnary).comp ((fst encA encUnary).comp (fst encAB encUnary)))))
          (ComputableInPolyTime.ite hsqCond hhit (const true)))))
  exact polyEq
    (bool_and.comp ((bool_and.comp ((bool_and.comp (hsub.prod hnd)).prod hdeg3)).prod hsq))
    fun ⟨⟨base, links⟩, E⟩ => by
      simp only [checkFeasibleNodeConnAug4, Function.comp_apply, decide_not]


/-! ### Semantic Characterization Lemmas -/

theorem extLinksTable_apply (adj links : List (List Bool)) :
    extLinksTable adj links =
    let n := adj.length
    let comps := (findChainDecompositionTable adj).1
    (List.range n).flatMap fun u =>
      ((List.range n).filter fun v =>
        decide (u < v) && tabLink adj links u v &&
        comps.all fun c =>
          let vs := tabCompVerts c
          !(vs.contains u && vs.contains v)).map fun v => (u, v)
 :=
  rfl

theorem activeCornersListTable_apply (adj links : List (List Bool)) (c : TabComp) :
    activeCornersListTable adj links c =
    let ext := extLinksTable adj links
    (compCornersTable adj c).filter fun u => ext.any fun e => e.1 == u || e.2 == u
 :=
  rfl

theorem isCaseBCompTable_apply (adj links : List (List Bool)) (cost : List (List ℕ))
    (c : TabComp) :
    isCaseBCompTable adj links cost c =
    let ac := activeCornersListTable adj links c
    if ac.length == 2 then
      let c₁ := ac.getD 0 0
      let c₂ := ac.getD 1 0
      (optLocalCostTable adj links cost c [c₁, c₂]).elim false fun v12 =>
        (optLocalCostTable adj links cost c [c₁]).elim false fun v1 =>
          (optLocalCostTable adj links cost c [c₂]).elim false fun v2 =>
            (optLocalCostTable adj links cost c []).elim true fun v0 =>
              decide (v1 + v2 < v0 + v12)
    else false
 :=
  rfl

theorem lgMapVertTable_apply (adj links : List (List Bool)) (cost : List (List ℕ))
    (v : ℕ) :
    lgMapVertTable adj links cost v =
    let comps := (findChainDecompositionTable adj).1
    (comps.find? fun c =>
      let ac := activeCornersListTable adj links c
      isCaseBCompTable adj links cost c && (ac.length == 2) && (v == ac.getD 1 0)).elim v
      fun c => (activeCornersListTable adj links c).getD 0 0
 :=
  rfl

theorem lgVertShiftTable_apply (adj links : List (List Bool)) (cost : List (List ℕ))
    (v : ℕ) :
    lgVertShiftTable adj links cost v =
    let comps := (findChainDecompositionTable adj).1
    (comps.find? fun c =>
      let ac := activeCornersListTable adj links c
      isCaseBCompTable adj links cost c && (ac.length == 2) &&
        (v == ac.getD 0 0 || v == ac.getD 1 0)).elim 0 fun c =>
      let ac := activeCornersListTable adj links c
      let c₁ := ac.getD 0 0
      let c₂ := ac.getD 1 0
      (optLocalCostTable adj links cost c [c₁, c₂]).elim 0 fun v12 =>
        (optLocalCostTable adj links cost c [c₁]).elim 0 fun v1 =>
          (optLocalCostTable adj links cost c [c₂]).elim 0 fun v2 =>
            if v == c₁ then v12 - v2 else if v == c₂ then v12 - v1 else 0
 :=
  rfl

theorem compGadgetEdgesTable_apply (adj links : List (List Bool)) (cost : List (List ℕ))
    (i : ℕ) :
    compGadgetEdgesTable adj links cost i =
    let comps := (findChainDecompositionTable adj).1
    let c := comps.getD i (false, [], [])
    let n := adj.length
    let d1 := n + 2 * i
    let d2 := n + 2 * i + 1
    let ac := activeCornersListTable adj links c
    if ac.length == 1 then
      let c₁ := ac.getD 0 0
      (optLocalCostTable adj links cost c [c₁]).elim [] fun v1 =>
        (optLocalCostTable adj links cost c []).elim [] fun v0 => [(c₁, d1, v0 - v1)]
    else if ac.length == 2 then
      let c₁ := ac.getD 0 0
      let c₂ := ac.getD 1 0
      if isCaseBCompTable adj links cost c then
        (optLocalCostTable adj links cost c [c₁, c₂]).elim [] fun v12 =>
          (optLocalCostTable adj links cost c [c₁]).elim [] fun v1 =>
            (optLocalCostTable adj links cost c [c₂]).elim [] fun v2 =>
              (optLocalCostTable adj links cost c []).elim [] fun v0 =>
                [(c₁, d1, v0 + v12 - v1 - v2)]
      else
        (optLocalCostTable adj links cost c [c₁, c₂]).elim [] fun v12 =>
          ((optLocalCostTable adj links cost c [c₂]).elim [] fun v2 => [(c₁, d1, v2 - v12)]) ++
          ((optLocalCostTable adj links cost c [c₁]).elim [] fun v1 => [(c₂, d2, v1 - v12)]) ++
          ((optLocalCostTable adj links cost c []).elim [] fun v0 => [(c₁, c₂, v0 - v12)])
    else []
 :=
  rfl

theorem lowDegEdgesTable_apply (adj links : List (List Bool)) (cost : List (List ℕ)) :
    lowDegEdgesTable adj links cost =
    let comps := (findChainDecompositionTable adj).1
    let ext := extLinksTable adj links
    (ext.map fun p =>
      (lgMapVertTable adj links cost p.1, lgMapVertTable adj links cost p.2,
        (symNatCostAt cost p.1 p.2 : ℤ) + lgVertShiftTable adj links cost p.1 +
          lgVertShiftTable adj links cost p.2)) ++
    ((List.range comps.length).flatMap (compGadgetEdgesTable adj links cost))
 :=
  rfl

theorem lowDegReqTable_apply (adj links : List (List Bool)) (cost : List (List ℕ)) :
    lowDegReqTable adj links cost =
    let data := findChainDecompositionTable adj
    let comps := data.1
    let lonely := data.2
    (List.range (adj.length + 2 * comps.length)).map fun v =>
      (lonely.contains v && (tabDeg adj v == 3)) ||
      comps.any fun c =>
        let ac := activeCornersListTable adj links c
        if ac.length == 1 then v == ac.getD 0 0
        else if ac.length == 2 then
          if isCaseBCompTable adj links cost c then v == ac.getD 0 0
          else v == ac.getD 0 0 || v == ac.getD 1 0
        else false
 :=
  rfl

theorem solveLowDegree4ObstructionTable_apply (adj links : List (List Bool))
    (cost : List (List ℕ)) :
    solveLowDegree4ObstructionTable adj links cost =
    let comps := (findChainDecompositionTable adj).1
    let n := adj.length
    if comps.all fun c =>
        (optLocalCoverTable adj links cost c (activeCornersListTable adj links c)).isSome then
      let ext := extLinksTable adj links
      let edges := lowDegEdgesTable adj links cost
      let req := lowDegReqTable adj links cost
      (solveMultiNEdgeCoverTable (n + 2 * comps.length) edges req).map fun idxs =>
        let fExt := (idxs.filter fun idx => decide (idx < ext.length)).map fun idx =>
          ext.getD idx (0, 0)
        let fLoc := comps.flatMap fun c =>
          let sC := (activeCornersListTable adj links c).filter fun u =>
            fExt.any fun e => e.1 == u || e.2 == u
          (optLocalCoverTable adj links cost c sC).getD []
        canonicalizeEdges n (fExt ++ fLoc)
    else none
 :=
  rfl

theorem solve4ObstructionApproxTable_apply (adj links : List (List Bool)) (cost : List (List ℕ)) :
    solve4ObstructionApproxTable adj links cost =
    (computePartialCoverTable adj links cost).bind fun f1 =>
      let red := reducedInstanceTable adj links cost f1
      (solveLowDegree4ObstructionTable red.1 red.2.1 red.2.2).map fun f2 =>
        liftReducedCoverTable adj.length f1 f2
 :=
  rfl

theorem complAdjTable_apply (base : List (List Bool)) :
    complAdjTable base =
    let n := base.length
    (List.range n).map fun u => (List.range n).map fun v => decide (u ≠ v) && !(cAdj base u v)
 :=
  rfl

theorem solveNodeConnAug4ApproxTable_apply (base links : List (List Bool)) (cost : List (List ℕ)) :
    solveNodeConnAug4ApproxTable base links cost =
    solve4ObstructionApproxTable (complAdjTable base) links cost
 :=
  rfl

theorem checkFeasibleNodeConnAug4_apply (base links : List (List Bool)) (E : List (ℕ × ℕ)) :
    checkFeasibleNodeConnAug4 base links E =
    let n := base.length
    let g := complAdjTable base
    (E.all fun e => decide (e.1 < n) && decide (e.2 < n) && tabLink g links e.1 e.2) &&
    ((List.range E.length).all fun i =>
      (List.range E.length).all fun j =>
        let e₁ := E.getD i (0, 0)
        let e₂ := E.getD j (0, 0)
        (i == j) ||
          !((e₁.1 == e₂.1 && e₁.2 == e₂.2) || (e₁.1 == e₂.2 && e₁.2 == e₂.1))) &&
    ((List.range n).all fun v =>
      if tabDeg g v == 3 then E.any fun e => e.1 == v || e.2 == v else true) &&
    ((List.range n).all fun a => (List.range n).all fun b =>
      (List.range n).all fun c => (List.range n).all fun d =>
        if decide (a ≠ b) && decide (a ≠ c) && decide (a ≠ d) &&
           decide (b ≠ c) && decide (b ≠ d) && decide (c ≠ d) &&
           cAdj g a b && cAdj g b c && cAdj g c d && cAdj g d a then
          edgeInListBool E a b || edgeInListBool E b c ||
            edgeInListBool E c d || edgeInListBool E d a
        else true)
 :=
  rfl

end Papers.arxiv_2311_17010
