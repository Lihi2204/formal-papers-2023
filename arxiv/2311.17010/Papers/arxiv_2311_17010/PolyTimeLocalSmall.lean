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

public import Papers.arxiv_2311_17010.PolyTimeReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Small-Component Local Solver and Helpers

Implements and certifies under `Turing.MultiTapeTM.ComputableInPolyTime` the table-level exact
local component solver `optLocalCoverTable` (combining `O(1)` 12-bit mask enumeration for hexagons
and ladders of length `≤ 4` with the `O(r)` `8`-state DP `optLocalCoverLadderTable` for ladders of
length `≥ 5`), along with `optLocalCostTable`.

## Main definitions

* `Papers.arxiv_2311_17010.tabDeg`, `internalLinksTable`, `edgeInListBool`,
  `isLocalCompCoverTable`, `coverListCostTable`, `betterOptCoverTable`.
* `Papers.arxiv_2311_17010.optLocalCoverSmallTable`, `optLocalCoverLadderTable`,
  `optLocalCoverTable`, `optLocalCostTable`.

## Main results

* `Papers.arxiv_2311_17010.computableInPolyTime_tabDeg`,
  `computableInPolyTime_edgeInListBool`, `computableInPolyTime_coverListCostTable`,
  `computableInPolyTime_optLocalCoverTable`, `computableInPolyTime_optLocalCostTable`.
-/

public section

namespace Papers.arxiv_2311_17010

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Local Solver Table Definitions -/

/-- Table-level degree of vertex `v` in adjacency table `adj`. -/
@[expose] def tabDeg (adj : List (List Bool)) (v : ℕ) : ℕ :=
  ((List.range adj.length).filter fun w => cAdj adj v w).length

/-- Canonical sorted list of internal links `(u, v)` (`u < v`) of chain component `c`. -/
@[expose] def internalLinksTable (adj links : List (List Bool)) (c : TabComp) : List (ℕ × ℕ) :=
  let vs := tabCompVerts c
  let n := adj.length
  (List.range n).flatMap fun u =>
    ((List.range n).filter fun v =>
      decide (u < v) && tabLink adj links u v && vs.contains u && vs.contains v).map fun v => (u, v)

/-- Undirected edge membership test in a list of vertex pairs. -/
@[expose] def edgeInListBool (E : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  E.any fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a)

/-- Table-level local feasibility check matching `IsLocalCompCover`. -/
@[expose] def isLocalCompCoverTable (adj links : List (List Bool)) (c : TabComp) (S : List ℕ)
    (F : List (ℕ × ℕ)) : Bool :=
  let vs := tabCompVerts c
  (F.all fun e => tabLink adj links e.1 e.2 && vs.contains e.1 && vs.contains e.2) &&
  (vs.all fun v =>
    if tabDeg adj v == 3 && !(S.contains v) then F.any fun e => e.1 == v || e.2 == v
    else true) &&
  (vs.all fun a => vs.all fun b => vs.all fun c' => vs.all fun d =>
    if decide (a ≠ b) && decide (a ≠ c') && decide (a ≠ d) &&
       decide (b ≠ c') && decide (b ≠ d) && decide (c' ≠ d) &&
       cAdj adj a b && cAdj adj b c' && cAdj adj c' d && cAdj adj d a then
      edgeInListBool F a b || edgeInListBool F b c' ||
        edgeInListBool F c' d || edgeInListBool F d a
    else true)

/-- Sum of `symNatCostAt` weights over an edge list. -/
@[expose] def coverListCostTable (cost : List (List ℕ)) (F : List (ℕ × ℕ)) : ℕ :=
  (F.map fun e => symNatCostAt cost e.1 e.2).sum

/-- Choose the cheaper of two optional edge-list covers. -/
@[expose] def betterOptCoverTable (cost : List (List ℕ)) (a b : Option (List (ℕ × ℕ))) :
    Option (List (ℕ × ℕ)) :=
  a.elim b fun f₁ => b.elim (some f₁) fun f₂ =>
    if !(coverListCostTable cost f₂ < coverListCostTable cost f₁) then some f₁ else some f₂

/-- Index-power pairs `(i, 2^i)` for `i < 12`. -/
@[expose] def bitPairs12 : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 4), (3, 8), (4, 16), (5, 32),
   (6, 64), (7, 128), (8, 256), (9, 512), (10, 1024), (11, 2048)]

/-- Subset of `L` (up to its first `12` elements) selected by bitmask `mask < 4096`. -/
@[expose] def subOfMask12 (L : List (ℕ × ℕ)) (mask : ℕ) : List (ℕ × ℕ) :=
  (bitPairs12.filter fun ip =>
    decide (ip.1 < L.length) && ((mask / ip.2) % 2 == 1)).map fun ip => L.getD ip.1 (0, 0)

/-- Exact `O(1)` subset-enumeration local solver for hexagons and ladders of length `≤ 4`. -/
@[expose] def optLocalCoverSmallTable (adj links : List (List Bool)) (cost : List (List ℕ))
    (c : TabComp) (S : List ℕ) : Option (List (ℕ × ℕ)) :=
  let L := internalLinksTable adj links c
  (List.range 4096).foldl (fun acc mask =>
    let F := subOfMask12 L mask
    if isLocalCompCoverTable adj links c S F then betterOptCoverTable cost acc (some F) else acc)
    none

/-- Index-power pairs `(i, 2^i)` for `i < 4`. -/
@[expose] def bitPairs4 : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 4), (3, 8)]

/-- Subset of `L` (up to its first `4` elements) selected by bitmask `mask < 16`. -/
@[expose] def subOfMask4 (L : List (ℕ × ℕ)) (mask : ℕ) : List (ℕ × ℕ) :=
  (bitPairs4.filter fun ip =>
    decide (ip.1 < L.length) && ((mask / ip.2) % 2 == 1)).map fun ip => L.getD ip.1 (0, 0)

/-- Constant list of all `4` Boolean pairs. -/
@[expose] def allBools2T : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

/-- Constant list of all `8` Boolean triples. -/
@[expose] def allBools3T : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

/-- Constant list of all `64` `(state, move)` DP transitions. -/
@[expose] def allTransT : List ((Bool × Bool × Bool) × (Bool × Bool × Bool)) :=
  allBools3T.flatMap fun st => allBools3T.map fun mv => (st, mv)

/-- Constant list of all `64` `(endMask, b0, blast)` ladder DP branches. -/
@[expose] def allLadderBranchesT : List (ℕ × Bool × Bool) :=
  (List.range 16).flatMap fun m => allBools2T.map fun p => (m, p.1, p.2)

/-- `8`-state integer index for `(covU, covV, hasRung)`. -/
@[expose] def stateIdxNat (covU covV hasRung : Bool) : ℕ :=
  (if covU then 4 else 0) + (if covV then 2 else 0) + (if hasRung then 1 else 0)

/-- Available end-to-end links between `{u0, v0}` and `{ur, vr}` of a ladder. -/
@[expose] def ladderEndLinksTable (adj links : List (List Bool)) (u v : List ℕ) : List (ℕ × ℕ) :=
  let u0 := u.getD 0 0; let v0 := v.getD 0 0
  let ur := u.getD (u.length - 1) 0; let vr := v.getD (v.length - 1) 0
  [(u0, ur), (u0, vr), (v0, ur), (v0, vr)].filter fun e => tabLink adj links e.1 e.2

/-! ### Polynomial-Time Certificates -/

private lemma polyEqLS {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encIn encOut :=
  (funext h) ▸ hf

private lemma filterWithInputPairLS {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l : γ → List α} {p : γ × α → Bool}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hp : ComputableInPolyTime p (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (l x).filter fun a => p (x, a)) encIn (encList encA) :=
  filterWithInput (test := fun x a => p (x, a)) hl hp

private lemma anyWithInputPairLS {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l : γ → List α} {p : γ × α → Bool}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hp : ComputableInPolyTime p (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (l x).any fun a => p (x, a)) encIn encBool :=
  anyWithInput (test := fun x a => p (x, a)) hl hp

private lemma mapWithInputPairLS {γ α β : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {l : γ → List α} {f : γ × α → β}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hf : ComputableInPolyTime f (encPair encIn encA) encB) :
    ComputableInPolyTime (fun x => (l x).map fun a => f (x, a)) encIn (encList encB) :=
  mapWithInput (f := fun x a => f (x, a)) hl hf

private lemma flatMapWithInputPairLS {γ α β : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {l : γ → List α} {f : γ × α → List β}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hf : ComputableInPolyTime f (encPair encIn encA) (encList encB)) :
    ComputableInPolyTime (fun x => (l x).flatMap fun a => f (x, a)) encIn (encList encB) :=
  flatMapWithInput (f := fun x a => f (x, a)) hl hf

/-- `List.all` with computed predicate is computable in polynomial time. -/
theorem computableInPolyTime_allWithInput {γ α : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool}
    {l : γ → List α} {p : γ × α → Bool}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hp : ComputableInPolyTime p (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (l x).all fun a => p (x, a)) encIn encBool :=
  polyEqLS (bool_not.comp (anyWithInputPairLS hl (bool_not.comp hp))) fun x => by
    simp [List.all_eq_not_any_not]

/-- `tabDeg` is computable in polynomial time. -/
theorem computableInPolyTime_tabDeg :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ => tabDeg p.1 p.2)
      (encPair encAdjTable encUnary) encUnary := by
  let encIn := encPair encAdjTable encUnary
  have hadj := fst encAdjTable encUnary
  have hv := snd encAdjTable encUnary
  have hn := (length_list (encList encBool)).comp hadj
  exact polyEqLS
    ((length_list encUnary).comp
      (filterWithInputPairLS (unary_range' hn)
        (computableInPolyTime_cAdj (hadj.comp (fst encIn encUnary))
          (hv.comp (fst encIn encUnary)) (snd encIn encUnary))))
    fun _ => rfl

private lemma computableInPolyTime_internalLinksTable :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × TabComp =>
        internalLinksTable p.1.1 p.1.2 p.2)
      (encPair (encPair encAdjTable encAdjTable) encTabComp) encEdgeList := by
  let encAL := encPair encAdjTable encAdjTable
  let encIn := encPair encAL encTabComp
  let encU := encPair encIn encUnary
  have hadj := (fst encAdjTable encAdjTable).comp (fst encAL encTabComp)
  have hlinks := (snd encAdjTable encAdjTable).comp (fst encAL encTabComp)
  have hc := snd encAL encTabComp
  have hvs : ComputableInPolyTime (fun p : (List (List Bool) × List (List Bool)) × TabComp =>
      tabCompVerts p.2) encIn (encList encUnary) :=
    polyEqLS
      (listAppend'
        ((fst (encList encUnary) (encList encUnary)).comp
          ((snd encBool (encPair (encList encUnary) (encList encUnary))).comp hc))
        ((snd (encList encUnary) (encList encUnary)).comp
          ((snd encBool (encPair (encList encUnary) (encList encUnary))).comp hc)))
      fun _ => rfl
  have hn := (length_list (encList encBool)).comp hadj
  have hadj1 := hadj.comp (fst encIn encUnary)
  have hlinks1 := hlinks.comp (fst encIn encUnary)
  have hvs1 := hvs.comp (fst encIn encUnary)
  have hn1 := hn.comp (fst encIn encUnary)
  have hu1 := snd encIn encUnary
  have hfil := filterWithInputPairLS (unary_range' hn1)
    (bool_and.comp
      ((bool_and.comp
        ((bool_and.comp
          ((unary_lt' (hu1.comp (fst encU encUnary)) (snd encU encUnary)).prod
           (computableInPolyTime_tabLink (hadj1.comp (fst encU encUnary))
             (hlinks1.comp (fst encU encUnary)) (hu1.comp (fst encU encUnary))
             (snd encU encUnary)))).prod
          (computableInPolyTime_listContains (hvs1.comp (fst encU encUnary))
            (hu1.comp (fst encU encUnary))))).prod
        (computableInPolyTime_listContains (hvs1.comp (fst encU encUnary))
          (snd encU encUnary))))
  have hrow := mapWithInputPairLS hfil ((hu1.comp (fst encU encUnary)).prod (snd encU encUnary))
  exact polyEqLS (flatMapWithInputPairLS (unary_range' hn) hrow) fun _ => rfl

/-- `edgeInListBool` is computable in polynomial time. -/
theorem computableInPolyTime_edgeInListBool :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => edgeInListBool p.1 p.2.1 p.2.2)
      (encPair encEdgeList encEdge) encBool := by
  let encIn := encPair encEdgeList encEdge
  have hE := fst encEdgeList encEdge
  have ha := (fst encUnary encUnary).comp (snd encEdgeList encEdge)
  have hb := (snd encUnary encUnary).comp (snd encEdgeList encEdge)
  refine anyWithInput hE ?_
  have he1 := (fst encUnary encUnary).comp (snd encIn encEdge)
  have he2 := (snd encUnary encUnary).comp (snd encIn encEdge)
  have ha1 := ha.comp (fst encIn encEdge)
  have hb1 := hb.comp (fst encIn encEdge)
  exact bool_or.comp
    ((bool_and.comp ((unary_beq he1 ha1).prod (unary_beq he2 hb1))).prod
     (bool_and.comp ((unary_beq he1 hb1).prod (unary_beq he2 ha1))))

/-- `coverListCostTable` is computable in polynomial time. -/
theorem computableInPolyTime_coverListCostTable :
    ComputableInPolyTime (fun p : List (List ℕ) × List (ℕ × ℕ) => coverListCostTable p.1 p.2)
      (encPair encNatTable encEdgeList) encNat := by
  let encIn := encPair encNatTable encEdgeList
  have hcost := fst encNatTable encEdgeList
  have hF := snd encNatTable encEdgeList
  exact binary_sum.comp
    (mapWithInput hF
      (computableInPolyTime_symNatCostAt (hcost.comp (fst encIn encEdge))
        ((fst encUnary encUnary).comp (snd encIn encEdge))
        ((snd encUnary encUnary).comp (snd encIn encEdge))))

/-- `betterOptCoverTable` is computable in polynomial time. -/
theorem computableInPolyTime_betterOptCoverTable :
    ComputableInPolyTime
      (fun p : List (List ℕ) × Option (List (ℕ × ℕ)) × Option (List (ℕ × ℕ)) =>
        betterOptCoverTable p.1 p.2.1 p.2.2)
      (encPair encNatTable (encPair (encOption encEdgeList) (encOption encEdgeList)))
      (encOption encEdgeList) := by
  let encOO := encPair (encOption encEdgeList) (encOption encEdgeList)
  let encIn := encPair encNatTable encOO
  let encA := encPair encIn encEdgeList
  let encAB := encPair encA encEdgeList
  have hcost := fst encNatTable encOO
  have ha := (fst (encOption encEdgeList) (encOption encEdgeList)).comp (snd encNatTable encOO)
  have hb := (snd (encOption encEdgeList) (encOption encEdgeList)).comp (snd encNatTable encOO)
  have hinner : ComputableInPolyTime
      (fun q : (List (List ℕ) × Option (List (ℕ × ℕ)) × Option (List (ℕ × ℕ))) × List (ℕ × ℕ) =>
        q.1.2.2.elim (some q.2) fun f₂ =>
          if !(coverListCostTable q.1.1 f₂ < coverListCostTable q.1.1 q.2) then some q.2
          else some f₂) encA (encOption encEdgeList) := by
    have hcostA := hcost.comp (fst encIn encEdgeList)
    have hbA := hb.comp (fst encIn encEdgeList)
    have hf1A := snd encIn encEdgeList
    have hcostAB := hcostA.comp (fst encA encEdgeList)
    have hf1AB := hf1A.comp (fst encA encEdgeList)
    have hf2AB := snd encA encEdgeList
    have hc1 := computableInPolyTime_coverListCostTable.comp (hcostAB.prod hf1AB)
    have hc2 := computableInPolyTime_coverListCostTable.comp (hcostAB.prod hf2AB)
    exact optionElimWithInput
      (body := fun (q : (List (List ℕ) × Option (List (ℕ × ℕ)) × Option (List (ℕ × ℕ))) ×
          List (ℕ × ℕ)) (f₂ : List (ℕ × ℕ)) =>
        if !(coverListCostTable q.1.1 f₂ < coverListCostTable q.1.1 q.2) then some q.2
        else some f₂)
      hbA ((optionSome encEdgeList).comp hf1A)
      (ComputableInPolyTime.ite (bool_not.comp (binary_lt' hc2 hc1))
        ((optionSome encEdgeList).comp hf1AB) ((optionSome encEdgeList).comp hf2AB))
  exact optionElimWithInput
    (body := fun (p : List (List ℕ) × Option (List (ℕ × ℕ)) × Option (List (ℕ × ℕ)))
        (f₁ : List (ℕ × ℕ)) =>
      p.2.2.elim (some f₁) fun f₂ =>
        if !(coverListCostTable p.1 f₂ < coverListCostTable p.1 f₁) then some f₁ else some f₂)
    ha hb hinner

private lemma computableInPolyTime_isLocalCompCoverTable :
    ComputableInPolyTime
      (fun p : ((List (List Bool) × List (List Bool)) × TabComp × List ℕ) × List (ℕ × ℕ) =>
        isLocalCompCoverTable p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encAdjTable encAdjTable) (encPair encTabComp (encList encUnary)))
        encEdgeList) encBool := by
  let encAL := encPair encAdjTable encAdjTable
  let encCS := encPair encTabComp (encList encUnary)
  let encP := encPair encAL encCS
  let encIn := encPair encP encEdgeList
  have hP := fst encP encEdgeList
  have hadj := (fst encAdjTable encAdjTable).comp ((fst encAL encCS).comp hP)
  have hlinks := (snd encAdjTable encAdjTable).comp ((fst encAL encCS).comp hP)
  have hc := (fst encTabComp (encList encUnary)).comp ((snd encAL encCS).comp hP)
  have hS := (snd encTabComp (encList encUnary)).comp ((snd encAL encCS).comp hP)
  have hF := snd encP encEdgeList
  have hvs : ComputableInPolyTime
      (fun p : ((List (List Bool) × List (List Bool)) × TabComp × List ℕ) × List (ℕ × ℕ) =>
        tabCompVerts p.1.2.1) encIn (encList encUnary) :=
    listAppend'
      ((fst (encList encUnary) (encList encUnary)).comp
        ((snd encBool (encPair (encList encUnary) (encList encUnary))).comp hc))
      ((snd (encList encUnary) (encList encUnary)).comp
        ((snd encBool (encPair (encList encUnary) (encList encUnary))).comp hc))
  -- Clause 1: every edge of `F` is an internal link of `c`:
  have hc1 : ComputableInPolyTime
      (fun p : ((List (List Bool) × List (List Bool)) × TabComp × List ℕ) × List (ℕ × ℕ) =>
        p.2.all fun e => tabLink p.1.1.1 p.1.1.2 e.1 e.2 &&
          (tabCompVerts p.1.2.1).contains e.1 && (tabCompVerts p.1.2.1).contains e.2)
      encIn encBool := by
    let encE := encPair encIn encEdge
    have he1 := (fst encUnary encUnary).comp (snd encIn encEdge)
    have he2 := (snd encUnary encUnary).comp (snd encIn encEdge)
    have hvsE := hvs.comp (fst encIn encEdge)
    exact computableInPolyTime_allWithInput hF
      (bool_and.comp
        ((bool_and.comp
          ((computableInPolyTime_tabLink (hadj.comp (fst encIn encEdge))
            (hlinks.comp (fst encIn encEdge)) he1 he2).prod
           (computableInPolyTime_listContains hvsE he1))).prod
          (computableInPolyTime_listContains hvsE he2)))
  -- Clause 2: every degree-3 vertex not in `S` is covered by `F`:
  have hc2 : ComputableInPolyTime
      (fun p : ((List (List Bool) × List (List Bool)) × TabComp × List ℕ) × List (ℕ × ℕ) =>
        (tabCompVerts p.1.2.1).all fun v =>
          if tabDeg p.1.1.1 v == 3 && !(p.1.2.2.contains v) then
            p.2.any fun e => e.1 == v || e.2 == v
          else true) encIn encBool := by
    let encV := encPair encIn encUnary
    have hadjV := hadj.comp (fst encIn encUnary)
    have hSV := hS.comp (fst encIn encUnary)
    have hFV := hF.comp (fst encIn encUnary)
    have hv := snd encIn encUnary
    have hcond := bool_and.comp
      ((unary_beq (computableInPolyTime_tabDeg.comp (hadjV.prod hv)) (const 3)).prod
       (bool_not.comp (computableInPolyTime_listContains hSV hv)))
    have hany := anyWithInputPairLS hFV
      (bool_or.comp
        ((unary_beq ((fst encUnary encUnary).comp (snd encV encEdge))
            (hv.comp (fst encV encEdge))).prod
         (unary_beq ((snd encUnary encUnary).comp (snd encV encEdge))
            (hv.comp (fst encV encEdge)))))
    exact polyEqLS
      (computableInPolyTime_allWithInput hvs (ComputableInPolyTime.ite hcond hany (const true)))
      fun _ => rfl
  -- Clause 3: every square inside `vs` is hit by `F`:
  have hc3 : ComputableInPolyTime
      (fun p : ((List (List Bool) × List (List Bool)) × TabComp × List ℕ) × List (ℕ × ℕ) =>
        (tabCompVerts p.1.2.1).all fun a =>
          (tabCompVerts p.1.2.1).all fun b =>
            (tabCompVerts p.1.2.1).all fun c' =>
              (tabCompVerts p.1.2.1).all fun d =>
                if decide (a ≠ b) && decide (a ≠ c') && decide (a ≠ d) &&
                   decide (b ≠ c') && decide (b ≠ d) && decide (c' ≠ d) &&
                   cAdj p.1.1.1 a b && cAdj p.1.1.1 b c' &&
                   cAdj p.1.1.1 c' d && cAdj p.1.1.1 d a then
                  edgeInListBool p.2 a b || edgeInListBool p.2 b c' ||
                    edgeInListBool p.2 c' d || edgeInListBool p.2 d a
                else true) encIn encBool := by
    let enc1 := encPair encIn encUnary
    let enc2 := encPair enc1 encUnary
    let enc3 := encPair enc2 encUnary
    let enc4 := encPair enc3 encUnary
    have hvs1 := hvs.comp (fst encIn encUnary)
    have hvs2 := hvs1.comp (fst enc1 encUnary)
    have hvs3 := hvs2.comp (fst enc2 encUnary)
    have hbase := ((fst encIn encUnary).comp (fst enc1 encUnary)).comp
      ((fst enc2 encUnary).comp (fst enc3 encUnary))
    have hadj4 := hadj.comp hbase
    have hF4 := hF.comp hbase
    have ha := ((snd encIn encUnary).comp (fst enc1 encUnary)).comp
      ((fst enc2 encUnary).comp (fst enc3 encUnary))
    have hb := (snd enc1 encUnary).comp ((fst enc2 encUnary).comp (fst enc3 encUnary))
    have hc' := (snd enc2 encUnary).comp (fst enc3 encUnary)
    have hd := snd enc3 encUnary
    have hne : ∀ {f g : _ → ℕ}, ComputableInPolyTime f enc4 encUnary →
        ComputableInPolyTime g enc4 encUnary →
        ComputableInPolyTime (fun x => decide (f x ≠ g x)) enc4 encBool := fun hf hg =>
      polyEqLS (bool_not.comp (unary_beq hf hg)) fun x => by
        rw [Function.comp_apply, Bool.eq_iff_iff]
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]
    have hcond :=
      bool_and.comp
        ((bool_and.comp
          ((bool_and.comp
            ((bool_and.comp
              ((bool_and.comp
                ((bool_and.comp
                  ((bool_and.comp
                    ((bool_and.comp
                      ((bool_and.comp ((hne ha hb).prod (hne ha hc'))).prod (hne ha hd))).prod
                      (hne hb hc'))).prod
                    (hne hb hd))).prod
                  (hne hc' hd))).prod
                (computableInPolyTime_cAdj hadj4 ha hb))).prod
              (computableInPolyTime_cAdj hadj4 hb hc'))).prod
            (computableInPolyTime_cAdj hadj4 hc' hd))).prod
          (computableInPolyTime_cAdj hadj4 hd ha))
    have hhit :=
      bool_or.comp
        ((bool_or.comp
          ((bool_or.comp
            ((computableInPolyTime_edgeInListBool.comp (hF4.prod (ha.prod hb))).prod
             (computableInPolyTime_edgeInListBool.comp (hF4.prod (hb.prod hc'))))).prod
            (computableInPolyTime_edgeInListBool.comp (hF4.prod (hc'.prod hd))))).prod
          (computableInPolyTime_edgeInListBool.comp (hF4.prod (hd.prod ha))))
    exact polyEqLS
      (computableInPolyTime_allWithInput hvs
        (computableInPolyTime_allWithInput hvs1
          (computableInPolyTime_allWithInput hvs2
            (computableInPolyTime_allWithInput hvs3
              (ComputableInPolyTime.ite hcond hhit (const true))))))
      fun _ => rfl
  exact bool_and.comp ((bool_and.comp (hc1.prod hc2)).prod hc3)

private lemma computableInPolyTime_subOfMask12 :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => subOfMask12 p.1 p.2)
      (encPair encEdgeList encUnary) encEdgeList := by
  let encIn := encPair encEdgeList encUnary
  have hL := fst encEdgeList encUnary
  have hm := snd encEdgeList encUnary
  have hbp : ComputableInPolyTime (fun _ : List (ℕ × ℕ) × ℕ => bitPairs12)
      encIn encEdgeList := const (encOut := encEdgeList) bitPairs12
  have hfil := filterWithInputPairLS hbp
    (bool_and.comp
      ((unary_lt' ((fst encUnary encUnary).comp (snd encIn encEdge))
          ((length_list encEdge).comp (hL.comp (fst encIn encEdge)))).prod
       (unary_beq
         (computableInPolyTime_unary_mod'
           (computableInPolyTime_unary_div' (hm.comp (fst encIn encEdge))
             ((snd encUnary encUnary).comp (snd encIn encEdge)))
           (const 2))
         (const 1))))
  exact polyEqLS
    (mapWithInputPairLS hfil
      (listGetDWithInput (hL.comp (fst encIn encEdge))
        ((fst encUnary encUnary).comp (snd encIn encEdge)) (0, 0)))
    fun _ => rfl

/-- `subOfMask4` is computable in polynomial time. -/
theorem computableInPolyTime_subOfMask4 :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => subOfMask4 p.1 p.2)
      (encPair encEdgeList encUnary) encEdgeList := by
  let encIn := encPair encEdgeList encUnary
  have hL := fst encEdgeList encUnary
  have hm := snd encEdgeList encUnary
  have hbp : ComputableInPolyTime (fun _ : List (ℕ × ℕ) × ℕ => bitPairs4)
      encIn encEdgeList := const (encOut := encEdgeList) bitPairs4
  have hfil := filterWithInputPairLS hbp
    (bool_and.comp
      ((unary_lt' ((fst encUnary encUnary).comp (snd encIn encEdge))
          ((length_list encEdge).comp (hL.comp (fst encIn encEdge)))).prod
       (unary_beq
         (computableInPolyTime_unary_mod'
           (computableInPolyTime_unary_div' (hm.comp (fst encIn encEdge))
             ((snd encUnary encUnary).comp (snd encIn encEdge)))
           (const 2))
         (const 1))))
  exact polyEqLS
    (mapWithInputPairLS hfil
      (listGetDWithInput (hL.comp (fst encIn encEdge))
        ((fst encUnary encUnary).comp (snd encIn encEdge)) (0, 0)))
    fun _ => rfl

private lemma subOfMask12_props (L : List (ℕ × ℕ)) (mask : ℕ) :
    (subOfMask12 L mask).length ≤ 12 ∧ ∀ e ∈ subOfMask12 L mask, e ∈ L := by
  unfold subOfMask12
  refine ⟨by rw [List.length_map]; exact (List.length_filter_le _ _).trans (by decide), ?_⟩
  intro e he
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨ip, ⟨_, hlt, _⟩, rfl⟩ := he
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact List.getElem_mem hlt

/-- Length and membership properties of `subOfMask4`. -/
theorem subOfMask4_props (L : List (ℕ × ℕ)) (mask : ℕ) :
    (subOfMask4 L mask).length ≤ 4 ∧ ∀ e ∈ subOfMask4 L mask, e ∈ L := by
  unfold subOfMask4
  refine ⟨by rw [List.length_map]; exact (List.length_filter_le _ _).trans (by decide), ?_⟩
  intro e he
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨ip, ⟨_, hlt, _⟩, rfl⟩ := he
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact List.getElem_mem hlt

/-- Encoding-length bound for `Option (List (ℕ × ℕ))`. -/
theorem length_encOption_edgeList_le (opt : Option (List (ℕ × ℕ))) (M B : ℕ)
    (hlen : ∀ F, opt = some F → F.length ≤ M)
    (hbd : ∀ F, opt = some F → ∀ e ∈ F, e.1 ≤ B ∧ e.2 ≤ B) :
    (encOption encEdgeList opt).length ≤ M * (2 * (3 * B + 1) + 1) + 2 := by
  cases opt with
  | none => simp [encOption_none]
  | some F =>
    rw [encOption_some, List.length_cons]
    have h1 := length_encEdgeList_le F M B (hlen F rfl) (hbd F rfl)
    omega

/-- `optLocalCoverSmallTable` is computable in polynomial time. -/
theorem computableInPolyTime_optLocalCoverSmallTable :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool) × List (List ℕ)) × TabComp × List ℕ =>
        optLocalCoverSmallTable p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair encObs4Table (encPair encTabComp (encList encUnary))) (encOption encEdgeList) := by
  let encCS := encPair encTabComp (encList encUnary)
  let encIn := encPair encObs4Table encCS
  let encPar := encPair encIn encEdgeList
  let encStepIn := encPair (encPair encPar (encOption encEdgeList)) encUnary
  have hadj := (fst encAdjTable (encPair encAdjTable encNatTable)).comp (fst encObs4Table encCS)
  have hlinks := (fst encAdjTable encNatTable).comp
    ((snd encAdjTable (encPair encAdjTable encNatTable)).comp (fst encObs4Table encCS))
  have hc := (fst encTabComp (encList encUnary)).comp (snd encObs4Table encCS)
  have hL : ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool) × List (List ℕ)) × TabComp × List ℕ =>
        internalLinksTable p.1.1 p.1.2.1 p.2.1) encIn encEdgeList :=
    polyEqLS (computableInPolyTime_internalLinksTable.comp ((hadj.prod hlinks).prod hc))
      fun _ => rfl
  have hparC : ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool) × List (List ℕ)) × TabComp × List ℕ =>
        (p, internalLinksTable p.1.1 p.1.2.1 p.2.1)) encIn encPar :=
    polyEqLS (id'.prod hL) fun _ => rfl
  have hstep : ComputableInPolyTime
      (fun q : ((((List (List Bool) × List (List Bool) × List (List ℕ)) × TabComp × List ℕ) ×
          List (ℕ × ℕ)) × Option (List (ℕ × ℕ))) × ℕ =>
        let F := subOfMask12 q.1.1.2 q.2
        if isLocalCompCoverTable q.1.1.1.1.1 q.1.1.1.1.2.1 q.1.1.1.2.1 q.1.1.1.2.2 F then
          betterOptCoverTable q.1.1.1.1.2.2 q.1.2 (some F)
        else q.1.2) encStepIn (encOption encEdgeList) := by
    have hpar := (fst encPar (encOption encEdgeList)).comp
      (fst (encPair encPar (encOption encEdgeList)) encUnary)
    have hacc := (snd encPar (encOption encEdgeList)).comp
      (fst (encPair encPar (encOption encEdgeList)) encUnary)
    have hmask := snd (encPair encPar (encOption encEdgeList)) encUnary
    have hbase := (fst encIn encEdgeList).comp hpar
    have hL' := (snd encIn encEdgeList).comp hpar
    have hF := computableInPolyTime_subOfMask12.comp (hL'.prod hmask)
    have hadj' := (fst encAdjTable (encPair encAdjTable encNatTable)).comp
      ((fst encObs4Table encCS).comp hbase)
    have hlinks' := (fst encAdjTable encNatTable).comp
      ((snd encAdjTable (encPair encAdjTable encNatTable)).comp
        ((fst encObs4Table encCS).comp hbase))
    have hcost' := (snd encAdjTable encNatTable).comp
      ((snd encAdjTable (encPair encAdjTable encNatTable)).comp
        ((fst encObs4Table encCS).comp hbase))
    have hCS' := (snd encObs4Table encCS).comp hbase
    have hok := computableInPolyTime_isLocalCompCoverTable.comp
      (((hadj'.prod hlinks').prod hCS').prod hF)
    have hbet := computableInPolyTime_betterOptCoverTable.comp
      (hcost'.prod (hacc.prod ((optionSome encEdgeList).comp hF)))
    exact polyEqLS (ComputableInPolyTime.ite hok hbet hacc) fun _ => rfl
  have hfold := (foldlWith_spec (encIn := encIn) (encP := encPar) (encA := encUnary)
    (encB := encOption encEdgeList) (encL := encList encUnary)
    (par := fun p => (p, internalLinksTable p.1.1 p.1.2.1 p.2.1))
    (list := fun _ => List.range 4096)
    (init := fun _ => none)
    (step := fun par acc mask =>
      let F := subOfMask12 par.2 mask
      if isLocalCompCoverTable par.1.1.1 par.1.1.2.1 par.1.2.1 par.1.2.2 F then
        betterOptCoverTable par.1.1.2.2 acc (some F)
      else acc)
    hparC (const (encOut := encList encUnary) (List.range 4096))
    (const (encOut := encOption encEdgeList) none) hstep
    (fun p _ st => ∀ F, st = some F →
      F.length ≤ 12 ∧ ∀ e ∈ F, e.1 ≤ (encIn p).length ∧ e.2 ≤ (encIn p).length)
    (fun _ _ h => by cases h)
    (fun p _ st mask _ hst => by
      have hnL : p.1.1.length ≤ (encIn p).length := by
        have h1 := SizedListEncoding.length_le (encA := encList encBool)
          (encL := encAdjTable) p.1.1
        simp only [encIn, encObs4Table_apply, length_encPair]; omega
      have hLdom : ∀ e ∈ internalLinksTable p.1.1 p.1.2.1 p.2.1,
          e.1 ≤ (encIn p).length ∧ e.2 ≤ (encIn p).length := by
        intro e he
        simp only [internalLinksTable, List.mem_flatMap, List.mem_range, List.mem_map,
          List.mem_filter] at he
        obtain ⟨u, hu, v, ⟨hv, _⟩, rfl⟩ := he
        exact ⟨by omega, by omega⟩
      have hsub := subOfMask12_props (internalLinksTable p.1.1 p.1.2.1 p.2.1) mask
      have hFok : (subOfMask12 (internalLinksTable p.1.1 p.1.2.1 p.2.1) mask).length ≤ 12 ∧
          ∀ e ∈ subOfMask12 (internalLinksTable p.1.1 p.1.2.1 p.2.1) mask,
            e.1 ≤ (encIn p).length ∧ e.2 ≤ (encIn p).length :=
        ⟨hsub.1, fun e he => hLdom e (hsub.2 e he)⟩
      dsimp only
      split_ifs
      · unfold betterOptCoverTable
        cases st with
        | none => intro F hF; cases Option.some.inj hF; exact hFok
        | some F1 =>
          simp only [Option.elim_some]
          split_ifs <;> intro F hF <;> cases Option.some.inj hF
          · exact hst F1 rfl
          · exact hFok
      · exact hst)
    (size := fun p => 12 * (2 * (3 * (encIn p).length + 1) + 1) + 2)
    (by
      refine PolyBounded.of_forall_le 100 1 fun p => ?_
      rw [pow_one]; omega)
    (fun p _ st _ hst =>
      length_encOption_edgeList_le st 12 (encIn p).length
        (fun F hF => (hst F hF).1) (fun F hF => (hst F hF).2))).1
  exact polyEqLS hfold fun _ => rfl

/-! ### Polynomial-Time Certificate for the `8`-State Ladder DP -/

/-- `stateIdxNat` is computable in polynomial time. -/
theorem computableInPolyTime_stateIdxNat {γ : Type} {encIn : γ ↪ List Bool}
    {a b c : γ → Bool}
    (ha : ComputableInPolyTime a encIn encBool)
    (hb : ComputableInPolyTime b encIn encBool)
    (hc : ComputableInPolyTime c encIn encBool) :
    ComputableInPolyTime (fun x => stateIdxNat (a x) (b x) (c x)) encIn encUnary :=
  unary_add'
    (unary_add' (ComputableInPolyTime.ite ha (const 4) (const 0))
      (ComputableInPolyTime.ite hb (const 2) (const 0)))
    (ComputableInPolyTime.ite hc (const 1) (const 0))

/-- `ladderEndLinksTable` is computable in polynomial time. -/
theorem computableInPolyTime_ladderEndLinksTable :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × (List ℕ × List ℕ) =>
        ladderEndLinksTable p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encAdjTable encAdjTable) (encPair (encList encUnary) (encList encUnary)))
      encEdgeList := by
  let encAL := encPair encAdjTable encAdjTable
  let encUV := encPair (encList encUnary) (encList encUnary)
  let encIn := encPair encAL encUV
  have hadj := (fst encAdjTable encAdjTable).comp (fst encAL encUV)
  have hlinks := (snd encAdjTable encAdjTable).comp (fst encAL encUV)
  have hu := (fst (encList encUnary) (encList encUnary)).comp (snd encAL encUV)
  have hv := (snd (encList encUnary) (encList encUnary)).comp (snd encAL encUV)
  have hu0 := listGetDWithInput hu (const 0) 0
  have hv0 := listGetDWithInput hv (const 0) 0
  have hur := listGetDWithInput hu (unary_sub' ((length_list encUnary).comp hu) (const 1)) 0
  have hvr := listGetDWithInput hv (unary_sub' ((length_list encUnary).comp hv) (const 1)) 0
  have hcands : ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × (List ℕ × List ℕ) =>
        let u0 := p.2.1.getD 0 0; let v0 := p.2.2.getD 0 0
        let ur := p.2.1.getD (p.2.1.length - 1) 0; let vr := p.2.2.getD (p.2.2.length - 1) 0
        [(u0, ur), (u0, vr), (v0, ur), (v0, vr)]) encIn encEdgeList :=
    polyEqLS
      ((cons encEdge).comp ((hu0.prod hur).prod
        ((cons encEdge).comp ((hu0.prod hvr).prod
          ((cons encEdge).comp ((hv0.prod hur).prod
            ((cons encEdge).comp ((hv0.prod hvr).prod (const (encOut := encEdgeList) [])))))))))
      fun _ => rfl
  exact polyEqLS
    (filterWithInputPairLS hcands
      (computableInPolyTime_tabLink (hadj.comp (fst encIn encEdge))
        (hlinks.comp (fst encIn encEdge))
        ((fst encUnary encUnary).comp (snd encIn encEdge))
        ((snd encUnary encUnary).comp (snd encIn encEdge))))
    fun _ => rfl



/-! ### Semantic Characterization Lemmas -/

theorem tabDeg_apply (adj : List (List Bool)) (v : ℕ) :
    tabDeg adj v =
    ((List.range adj.length).filter fun w => cAdj adj v w).length
 :=
  rfl

theorem internalLinksTable_apply (adj links : List (List Bool)) (c : TabComp) :
    internalLinksTable adj links c =
    let vs := tabCompVerts c
    let n := adj.length
    (List.range n).flatMap fun u =>
      ((List.range n).filter fun v =>
        decide (u < v) && tabLink adj links u v && vs.contains u && vs.contains v).map fun v => (u,
          v)
 :=
  rfl

theorem edgeInListBool_apply (E : List (ℕ × ℕ)) (a b : ℕ) :
    edgeInListBool E a b =
    E.any fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a)
 :=
  rfl

theorem isLocalCompCoverTable_apply (adj links : List (List Bool)) (c : TabComp) (S : List ℕ)
    (F : List (ℕ × ℕ)) :
    isLocalCompCoverTable adj links c S F =
    let vs := tabCompVerts c
    (F.all fun e => tabLink adj links e.1 e.2 && vs.contains e.1 && vs.contains e.2) &&
    (vs.all fun v =>
      if tabDeg adj v == 3 && !(S.contains v) then F.any fun e => e.1 == v || e.2 == v
      else true) &&
    (vs.all fun a => vs.all fun b => vs.all fun c' => vs.all fun d =>
      if decide (a ≠ b) && decide (a ≠ c') && decide (a ≠ d) &&
         decide (b ≠ c') && decide (b ≠ d) && decide (c' ≠ d) &&
         cAdj adj a b && cAdj adj b c' && cAdj adj c' d && cAdj adj d a then
        edgeInListBool F a b || edgeInListBool F b c' ||
          edgeInListBool F c' d || edgeInListBool F d a
      else true)
 :=
  rfl

theorem coverListCostTable_apply (cost : List (List ℕ)) (F : List (ℕ × ℕ)) :
    coverListCostTable cost F =
    (F.map fun e => symNatCostAt cost e.1 e.2).sum
 :=
  rfl

theorem betterOptCoverTable_apply (cost : List (List ℕ)) (a b : Option (List (ℕ × ℕ))) :
    betterOptCoverTable cost a b =
    a.elim b fun f₁ => b.elim (some f₁) fun f₂ =>
      if !(coverListCostTable cost f₂ < coverListCostTable cost f₁) then some f₁ else some f₂
 :=
  rfl

theorem bitPairs12_apply :
    bitPairs12 =
    [(0, 1), (1, 2), (2, 4), (3, 8), (4, 16), (5, 32),
     (6, 64), (7, 128), (8, 256), (9, 512), (10, 1024), (11, 2048)]
 :=
  rfl

theorem subOfMask12_apply (L : List (ℕ × ℕ)) (mask : ℕ) :
    subOfMask12 L mask =
    (bitPairs12.filter fun ip =>
      decide (ip.1 < L.length) && ((mask / ip.2) % 2 == 1)).map fun ip => L.getD ip.1 (0, 0)
 :=
  rfl

theorem bitPairs4_apply :
    bitPairs4 =
    [(0, 1), (1, 2), (2, 4), (3, 8)]
 :=
  rfl

theorem subOfMask4_apply (L : List (ℕ × ℕ)) (mask : ℕ) :
    subOfMask4 L mask =
    (bitPairs4.filter fun ip =>
      decide (ip.1 < L.length) && ((mask / ip.2) % 2 == 1)).map fun ip => L.getD ip.1 (0, 0)
 :=
  rfl

theorem ladderEndLinksTable_apply (adj links : List (List Bool)) (u v : List ℕ) :
    ladderEndLinksTable adj links u v =
    let u0 := u.getD 0 0; let v0 := v.getD 0 0
    let ur := u.getD (u.length - 1) 0; let vr := v.getD (v.length - 1) 0
    [(u0, ur), (u0, vr), (v0, ur), (v0, vr)].filter fun e => tabLink adj links e.1 e.2
 :=
  rfl

end Papers.arxiv_2311_17010
