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

public import Papers.arxiv_2311_17010.PolyTimeLocalSmall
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
# Polynomial-Time Local Chain-Component Solver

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

/-- Table-level transition feasibility check matching `ladderTransOk`. -/
@[expose] def ladderTransOkTable (adj links : List (List Bool)) (S u v : List ℕ) (blast : Bool)
    (i : ℕ) (covU covV hasRung pTop pBot pRung : Bool) : Bool :=
  let ui := u.getD i 0; let vi := v.getD i 0
  let ui1 := u.getD (i + 1) 0; let vi1 := v.getD (i + 1) 0
  let needU := (tabDeg adj ui == 3) && !(S.contains ui)
  let needV := (tabDeg adj vi == 3) && !(S.contains vi)
  let isLast := (i + 1 == u.length - 1)
  (!pTop || tabLink adj links ui ui1) && (!pBot || tabLink adj links vi vi1) &&
    (!pRung || tabLink adj links ui1 vi1) && (!isLast || (pRung == blast)) &&
    (!needU || covU || pTop) && (!needV || covV || pBot) &&
    (hasRung || pTop || pBot || pRung)

/-- Single transition update on the `8`-entry ladder DP table. -/
@[expose] def ladderDPStepOneTable (adj links : List (List Bool)) (cost : List (List ℕ))
    (S u v : List ℕ) (blast : Bool) (i : ℕ) (tbl acc : List (Option (List (ℕ × ℕ))))
    (tr : (Bool × Bool × Bool) × (Bool × Bool × Bool)) : List (Option (List (ℕ × ℕ))) :=
  let covU := tr.1.1; let covV := tr.1.2.1; let hasRung := tr.1.2.2
  let pTop := tr.2.1; let pBot := tr.2.2.1; let pRung := tr.2.2.2
  let ui := u.getD i 0; let vi := v.getD i 0
  let ui1 := u.getD (i + 1) 0; let vi1 := v.getD (i + 1) 0
  (tbl.getD (stateIdxNat covU covV hasRung) none).elim acc fun fPrev =>
    if ladderTransOkTable adj links S u v blast i covU covV hasRung pTop pBot pRung then
      let f1 := if pTop then (ui, ui1) :: fPrev else fPrev
      let f2 := if pBot then (vi, vi1) :: f1 else f1
      let f3 := if pRung then (ui1, vi1) :: f2 else f2
      let idx' := stateIdxNat (pTop || pRung) (pBot || pRung) pRung
      acc.set idx' (betterOptCoverTable cost (acc.getD idx' none) (some f3))
    else acc

/-- One rung update of the `8`-state ladder DP table. -/
@[expose] def ladderDPStepTable (adj links : List (List Bool)) (cost : List (List ℕ))
    (S u v : List ℕ) (blast : Bool) (tbl : List (Option (List (ℕ × ℕ)))) (i : ℕ) :
    List (Option (List (ℕ × ℕ))) :=
  allTransT.foldl (ladderDPStepOneTable adj links cost S u v blast i tbl) (List.replicate 8 none)

/-- Runs one `(endMask, b0, blast)` branch of the `8`-state ladder DP. -/
@[expose] def ladderDPBranchTable (adj links : List (List Bool)) (cost : List (List ℕ))
    (u v S : List ℕ) (endMask : ℕ) (b0 blast : Bool) : Option (List (ℕ × ℕ)) :=
  let u0 := u.getD 0 0; let v0 := v.getD 0 0
  let ur := u.getD (u.length - 1) 0; let vr := v.getD (v.length - 1) 0
  if (b0 && !(tabLink adj links u0 v0)) || (blast && !(tabLink adj links ur vr)) then none
  else
    let endList := subOfMask4 (ladderEndLinksTable adj links u v) endMask
    let fInit := if b0 then (u0, v0) :: endList else endList
    let fClose := if blast then (ur, vr) :: fInit else fInit
    let ends4 := [u0, v0, ur, vr]
    let closeOk := ends4.all fun a => ends4.all fun b => ends4.all fun c' => ends4.all fun d =>
      if decide (a ≠ b) && decide (a ≠ c') && decide (a ≠ d) &&
         decide (b ≠ c') && decide (b ≠ d) && decide (c' ≠ d) &&
         cAdj adj a b && cAdj adj b c' && cAdj adj c' d && cAdj adj d a then
        edgeInListBool fClose a b || edgeInListBool fClose b c' ||
          edgeInListBool fClose c' d || edgeInListBool fClose d a
      else true
    if !closeOk then none
    else
      let covU0 := b0 || endList.any fun e => e.1 == u0 || e.2 == u0
      let covV0 := b0 || endList.any fun e => e.1 == v0 || e.2 == v0
      let endCovU := blast || endList.any fun e => e.1 == ur || e.2 == ur
      let endCovV := blast || endList.any fun e => e.1 == vr || e.2 == vr
      let t0 := (List.replicate 8 none).set (stateIdxNat covU0 covV0 b0) (some fInit)
      let tFin := (List.range (u.length - 1)).foldl
        (ladderDPStepTable adj links cost S u v blast) t0
      let needUr := (tabDeg adj ur == 3) && !(S.contains ur)
      let needVr := (tabDeg adj vr == 3) && !(S.contains vr)
      allBools2T.foldl (fun acc st =>
        if (!needUr || st.1 || endCovU) && (!needVr || st.2 || endCovV) then
          betterOptCoverTable cost acc (tFin.getD (stateIdxNat st.1 st.2 blast) none)
        else acc) none

/-- Exact `O(r)` table-level DP solver for ladders of length `≥ 5`. -/
@[expose] def optLocalCoverLadderTable (adj links : List (List Bool)) (cost : List (List ℕ))
    (u v S : List ℕ) : Option (List (ℕ × ℕ)) :=
  allLadderBranchesT.foldl (fun acc br =>
    betterOptCoverTable cost acc
      (ladderDPBranchTable adj links cost u v S br.1 br.2.1 br.2.2)) none

/-- Unified polynomial-time exact local chain-component solver on table inputs. -/
@[expose] def optLocalCoverTable (adj links : List (List Bool)) (cost : List (List ℕ))
    (c : TabComp) (S : List ℕ) : Option (List (ℕ × ℕ)) :=
  if !c.1 && decide (5 ≤ c.2.1.length) && (c.2.2.length == c.2.1.length) then
    optLocalCoverLadderTable adj links cost c.2.1 c.2.2 S
  else
    optLocalCoverSmallTable adj links cost c S

/-- Optimal integer local cover cost on table inputs, or `none` if infeasible. -/
@[expose] def optLocalCostTable (adj links : List (List Bool)) (cost : List (List ℕ))
    (c : TabComp) (S : List ℕ) : Option ℤ :=
  (optLocalCoverTable adj links cost c S).map fun F => (coverListCostTable cost F : ℤ)

private abbrev encBool3 : (Bool × Bool × Bool) ↪ List Bool :=
  encPair encBool (encPair encBool encBool)

private abbrev encTrans : ((Bool × Bool × Bool) × (Bool × Bool × Bool)) ↪ List Bool :=
  encPair encBool3 encBool3

private abbrev encDPTbl : List (Option (List (ℕ × ℕ))) ↪ List Bool :=
  encList (encOption encEdgeList)

private lemma length_encDPTbl_le (tbl : List (Option (List (ℕ × ℕ)))) (M B : ℕ)
    (hlen : tbl.length ≤ 8)
    (hFlen : ∀ o ∈ tbl, ∀ F, o = some F → F.length ≤ M)
    (hFbd : ∀ o ∈ tbl, ∀ F, o = some F → ∀ e ∈ F, e.1 ≤ B ∧ e.2 ≤ B) :
    (encDPTbl tbl).length ≤ 8 * (2 * (M * (2 * (3 * B + 1) + 1) + 2) + 1) := by
  refine (length_encList_le (encOption encEdgeList) tbl
    (b := M * (2 * (3 * B + 1) + 1) + 2) fun o ho => ?_).trans
    (Nat.mul_le_mul_right _ hlen)
  exact length_encOption_edgeList_le o M B (hFlen o ho) (hFbd o ho)

private abbrev LadderDPPar : Type :=
  (List (List Bool) × List (List Bool) × List (List ℕ)) ×
    ((List ℕ × List ℕ) × List ℕ × Bool)

private abbrev encLadderDPPar : LadderDPPar ↪ List Bool :=
  encPair encObs4Table
    (encPair (encPair (encList encUnary) (encList encUnary))
      (encPair (encList encUnary) encBool))

private lemma polyEqLV {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encIn encOut :=
  (funext h) ▸ hf

private lemma anyWithInputPairLV {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l : γ → List α} {p : γ × α → Bool}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hp : ComputableInPolyTime p (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (l x).any fun a => p (x, a)) encIn encBool :=
  anyWithInput (test := fun x a => p (x, a)) hl hp

private lemma boolBeqLV {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → Bool}
    (ha : ComputableInPolyTime a encIn encBool) (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => a x == b x) encIn encBool :=
  polyEqLV
    (bool_or.comp ((bool_and.comp (ha.prod hb)).prod
      (bool_and.comp ((bool_not.comp ha).prod (bool_not.comp hb)))))
    fun x => by simp only [Function.comp_apply]; cases a x <;> cases b x <;> rfl

private lemma computableInPolyTime_ladderDPStepOneTable :
    ComputableInPolyTime
      (fun q : ((LadderDPPar × ℕ × List (Option (List (ℕ × ℕ)))) ×
          List (Option (List (ℕ × ℕ)))) × ((Bool × Bool × Bool) × (Bool × Bool × Bool)) =>
        ladderDPStepOneTable q.1.1.1.1.1 q.1.1.1.1.2.1 q.1.1.1.1.2.2
          q.1.1.1.2.2.1 q.1.1.1.2.1.1 q.1.1.1.2.1.2 q.1.1.1.2.2.2 q.1.1.2.1 q.1.1.2.2
          q.1.2 q.2)
      (encPair (encPair (encPair encLadderDPPar (encPair encUnary encDPTbl)) encDPTbl) encTrans)
      encDPTbl := by
  let encP := encPair encLadderDPPar (encPair encUnary encDPTbl)
  let encPA := encPair encP encDPTbl
  let encIn := encPair encPA encTrans
  have hP := (fst encP encDPTbl).comp (fst encPA encTrans)
  have hacc := (snd encP encDPTbl).comp (fst encPA encTrans)
  have htr := snd encPA encTrans
  have hLP := (fst encLadderDPPar (encPair encUnary encDPTbl)).comp hP
  have hit := (snd encLadderDPPar (encPair encUnary encDPTbl)).comp hP
  have hobs := (fst encObs4Table _).comp hLP
  have hadj := (fst encAdjTable (encPair encAdjTable encNatTable)).comp hobs
  have hlinks := (fst encAdjTable encNatTable).comp
    ((snd encAdjTable (encPair encAdjTable encNatTable)).comp hobs)
  have hcost := (snd encAdjTable encNatTable).comp
    ((snd encAdjTable (encPair encAdjTable encNatTable)).comp hobs)
  have hrest := (snd encObs4Table _).comp hLP
  have hu := (fst (encList encUnary) (encList encUnary)).comp ((fst _ _).comp hrest)
  have hv := (snd (encList encUnary) (encList encUnary)).comp ((fst _ _).comp hrest)
  have hS := (fst (encList encUnary) encBool).comp ((snd _ _).comp hrest)
  have hblast := (snd (encList encUnary) encBool).comp ((snd _ _).comp hrest)
  have hi := (fst encUnary encDPTbl).comp hit
  have htbl := (snd encUnary encDPTbl).comp hit
  have hst := (fst encBool3 encBool3).comp htr
  have hmv := (snd encBool3 encBool3).comp htr
  have hcovU := (fst encBool (encPair encBool encBool)).comp hst
  have hcovV := (fst encBool encBool).comp ((snd encBool (encPair encBool encBool)).comp hst)
  have hhasR := (snd encBool encBool).comp ((snd encBool (encPair encBool encBool)).comp hst)
  have hpTop := (fst encBool (encPair encBool encBool)).comp hmv
  have hpBot := (fst encBool encBool).comp ((snd encBool (encPair encBool encBool)).comp hmv)
  have hpRung := (snd encBool encBool).comp ((snd encBool (encPair encBool encBool)).comp hmv)
  have hui := listGetDWithInput hu hi 0
  have hvi := listGetDWithInput hv hi 0
  have hi1 := unary_add' hi (const 1)
  have hui1 := listGetDWithInput hu hi1 0
  have hvi1 := listGetDWithInput hv hi1 0
  have hneedU := bool_and.comp
    ((unary_beq (computableInPolyTime_tabDeg.comp (hadj.prod hui)) (const 3)).prod
     (bool_not.comp (computableInPolyTime_listContains hS hui)))
  have hneedV := bool_and.comp
    ((unary_beq (computableInPolyTime_tabDeg.comp (hadj.prod hvi)) (const 3)).prod
     (bool_not.comp (computableInPolyTime_listContains hS hvi)))
  have hisLast := unary_beq hi1 (unary_sub' ((length_list encUnary).comp hu) (const 1))
  have hok : ComputableInPolyTime
      (fun q : ((LadderDPPar × ℕ × List (Option (List (ℕ × ℕ)))) ×
          List (Option (List (ℕ × ℕ)))) × ((Bool × Bool × Bool) × (Bool × Bool × Bool)) =>
        ladderTransOkTable q.1.1.1.1.1 q.1.1.1.1.2.1 q.1.1.1.2.2.1 q.1.1.1.2.1.1 q.1.1.1.2.1.2
          q.1.1.1.2.2.2 q.1.1.2.1 q.2.1.1 q.2.1.2.1 q.2.1.2.2 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      encIn encBool :=
    bool_and.comp
      ((bool_and.comp
        ((bool_and.comp
          ((bool_and.comp
            ((bool_and.comp
              ((bool_and.comp
                ((bool_or.comp ((bool_not.comp hpTop).prod
                    (computableInPolyTime_tabLink hadj hlinks hui hui1))).prod
                 (bool_or.comp ((bool_not.comp hpBot).prod
                    (computableInPolyTime_tabLink hadj hlinks hvi hvi1))))).prod
                (bool_or.comp ((bool_not.comp hpRung).prod
                  (computableInPolyTime_tabLink hadj hlinks hui1 hvi1))))).prod
              (bool_or.comp ((bool_not.comp hisLast).prod
                (boolBeqLV hpRung hblast))))).prod
            (bool_or.comp ((bool_or.comp ((bool_not.comp hneedU).prod hcovU)).prod hpTop)))).prod
          (bool_or.comp ((bool_or.comp ((bool_not.comp hneedV).prod hcovV)).prod hpBot)))).prod
        (bool_or.comp ((bool_or.comp ((bool_or.comp (hhasR.prod hpTop)).prod hpBot)).prod hpRung)))
  have hprev := listGetDWithInput htbl (computableInPolyTime_stateIdxNat hcovU hcovV hhasR) none
  have hbody : ComputableInPolyTime
      (fun r : (((LadderDPPar × ℕ × List (Option (List (ℕ × ℕ)))) ×
          List (Option (List (ℕ × ℕ)))) × ((Bool × Bool × Bool) × (Bool × Bool × Bool))) ×
          List (ℕ × ℕ) =>
        let q := r.1; let fPrev := r.2
        if ladderTransOkTable q.1.1.1.1.1 q.1.1.1.1.2.1 q.1.1.1.2.2.1 q.1.1.1.2.1.1 q.1.1.1.2.1.2
            q.1.1.1.2.2.2 q.1.1.2.1 q.2.1.1 q.2.1.2.1 q.2.1.2.2 q.2.2.1 q.2.2.2.1 q.2.2.2.2 then
          let ui := q.1.1.1.2.1.1.getD q.1.1.2.1 0; let vi := q.1.1.1.2.1.2.getD q.1.1.2.1 0
          let ui1 := q.1.1.1.2.1.1.getD (q.1.1.2.1 + 1) 0
          let vi1 := q.1.1.1.2.1.2.getD (q.1.1.2.1 + 1) 0
          let f1 := if q.2.2.1 then (ui, ui1) :: fPrev else fPrev
          let f2 := if q.2.2.2.1 then (vi, vi1) :: f1 else f1
          let f3 := if q.2.2.2.2 then (ui1, vi1) :: f2 else f2
          let idx' := stateIdxNat (q.2.2.1 || q.2.2.2.2) (q.2.2.2.1 || q.2.2.2.2) q.2.2.2.2
          q.1.2.set idx' (betterOptCoverTable q.1.1.1.1.2.2 (q.1.2.getD idx' none) (some f3))
        else q.1.2) (encPair encIn encEdgeList) encDPTbl := by
    have hq := fst encIn encEdgeList
    have hfPrev := snd encIn encEdgeList
    have hpTop' := hpTop.comp hq; have hpBot' := hpBot.comp hq; have hpRung' := hpRung.comp hq
    have hf1 := ComputableInPolyTime.ite hpTop'
      ((cons encEdge).comp (((hui.comp hq).prod (hui1.comp hq)).prod hfPrev)) hfPrev
    have hf2 := ComputableInPolyTime.ite hpBot'
      ((cons encEdge).comp (((hvi.comp hq).prod (hvi1.comp hq)).prod hf1)) hf1
    have hf3 := ComputableInPolyTime.ite hpRung'
      ((cons encEdge).comp (((hui1.comp hq).prod (hvi1.comp hq)).prod hf2)) hf2
    have hidx' := computableInPolyTime_stateIdxNat
      (bool_or.comp (hpTop'.prod hpRung')) (bool_or.comp (hpBot'.prod hpRung')) hpRung'
    have hacc' := hacc.comp hq
    have hbet := computableInPolyTime_betterOptCoverTable.comp
      ((hcost.comp hq).prod
        ((listGetDWithInput hacc' hidx' none).prod ((optionSome encEdgeList).comp hf3)))
    exact ComputableInPolyTime.ite (hok.comp hq)
      (computableInPolyTime_listSet (encA := encOption encEdgeList) hacc' hidx' hbet) hacc'
  exact optionElimWithInput
    (body := fun (q : ((LadderDPPar × ℕ × List (Option (List (ℕ × ℕ)))) ×
        List (Option (List (ℕ × ℕ)))) × ((Bool × Bool × Bool) × (Bool × Bool × Bool)))
        (fPrev : List (ℕ × ℕ)) =>
      if ladderTransOkTable q.1.1.1.1.1 q.1.1.1.1.2.1 q.1.1.1.2.2.1 q.1.1.1.2.1.1 q.1.1.1.2.1.2
          q.1.1.1.2.2.2 q.1.1.2.1 q.2.1.1 q.2.1.2.1 q.2.1.2.2 q.2.2.1 q.2.2.2.1 q.2.2.2.2 then
        let ui := q.1.1.1.2.1.1.getD q.1.1.2.1 0; let vi := q.1.1.1.2.1.2.getD q.1.1.2.1 0
        let ui1 := q.1.1.1.2.1.1.getD (q.1.1.2.1 + 1) 0
        let vi1 := q.1.1.1.2.1.2.getD (q.1.1.2.1 + 1) 0
        let f1 := if q.2.2.1 then (ui, ui1) :: fPrev else fPrev
        let f2 := if q.2.2.2.1 then (vi, vi1) :: f1 else f1
        let f3 := if q.2.2.2.2 then (ui1, vi1) :: f2 else f2
        let idx' := stateIdxNat (q.2.2.1 || q.2.2.2.2) (q.2.2.2.1 || q.2.2.2.2) q.2.2.2.2
        q.1.2.set idx' (betterOptCoverTable q.1.1.1.1.2.2 (q.1.2.getD idx' none) (some f3))
      else q.1.2)
    hprev hacc hbody

private lemma ladderDPStepTable_bounds (adj links : List (List Bool)) (cost : List (List ℕ))
    (S u v : List ℕ) (blast : Bool) (i M B : ℕ)
    (huB : ∀ x ∈ u, x ≤ B) (hvB : ∀ x ∈ v, x ≤ B)
    (tbl : List (Option (List (ℕ × ℕ))))
    (hFlen : ∀ o ∈ tbl, ∀ F, o = some F → F.length ≤ M)
    (hFbd : ∀ o ∈ tbl, ∀ F, o = some F → ∀ e ∈ F, e.1 ≤ B ∧ e.2 ≤ B) :
    let res := ladderDPStepTable adj links cost S u v blast tbl i
    res.length = 8 ∧
    (∀ o ∈ res, ∀ F, o = some F → F.length ≤ M + 3) ∧
    (∀ o ∈ res, ∀ F, o = some F → ∀ e ∈ F, e.1 ≤ B ∧ e.2 ≤ B) := by
  have hgetU : ∀ k, u.getD k 0 ≤ B := fun k => by
    rcases getD_mem_or_default u k 0 with h | h
    · exact huB _ h
    · rw [h]; exact Nat.zero_le _
  have hgetV : ∀ k, v.getD k 0 ≤ B := fun k => by
    rcases getD_mem_or_default v k 0 with h | h
    · exact hvB _ h
    · rw [h]; exact Nat.zero_le _
  have hfold : ∀ (ts : List ((Bool × Bool × Bool) × (Bool × Bool × Bool)))
      (acc : List (Option (List (ℕ × ℕ)))),
      acc.length = 8 →
      (∀ o ∈ acc, ∀ F, o = some F → F.length ≤ M + 3) →
      (∀ o ∈ acc, ∀ F, o = some F → ∀ e ∈ F, e.1 ≤ B ∧ e.2 ≤ B) →
      let r := ts.foldl (ladderDPStepOneTable adj links cost S u v blast i tbl) acc
      r.length = 8 ∧
      (∀ o ∈ r, ∀ F, o = some F → F.length ≤ M + 3) ∧
      (∀ o ∈ r, ∀ F, o = some F → ∀ e ∈ F, e.1 ≤ B ∧ e.2 ≤ B) := by
    intro ts; induction ts with
    | nil => intro acc h1 h2 h3; exact ⟨h1, h2, h3⟩
    | cons tr rest ih =>
      intro acc h1 h2 h3
      simp only [List.foldl_cons]
      refine ih _ ?_ ?_ ?_
      all_goals
        unfold ladderDPStepOneTable; dsimp only
      · cases tbl.getD (stateIdxNat tr.1.1 tr.1.2.1 tr.1.2.2) none with
        | none => exact h1
        | some fPrev =>
          simp only [Option.elim_some]
          by_cases hok : ladderTransOkTable adj links S u v blast i tr.1.1 tr.1.2.1 tr.1.2.2
              tr.2.1 tr.2.2.1 tr.2.2.2 = true
          · simp only [hok, ↓reduceIte, List.length_set]; exact h1
          · simp only [hok, Bool.false_eq_true, ↓reduceIte]; exact h1
      · intro o ho F hF
        cases hprev : tbl.getD (stateIdxNat tr.1.1 tr.1.2.1 tr.1.2.2) none with
        | none => rw [hprev] at ho; exact h2 o ho F hF
        | some fPrev =>
          rw [hprev] at ho; simp only [Option.elim_some] at ho
          by_cases hok : ladderTransOkTable adj links S u v blast i tr.1.1 tr.1.2.1 tr.1.2.2
              tr.2.1 tr.2.2.1 tr.2.2.2 = true
          · simp only [hok, ↓reduceIte] at ho
            have hfp_len : fPrev.length ≤ M := by
              rcases getD_mem_or_default tbl (stateIdxNat tr.1.1 tr.1.2.1 tr.1.2.2) none
                with hm | hm
              · exact hFlen _ hm fPrev hprev
              · rw [hm] at hprev; cases hprev
            set f1 := if tr.2.1 then (u.getD i 0, u.getD (i + 1) 0) :: fPrev else fPrev
            set f2 := if tr.2.2.1 then (v.getD i 0, v.getD (i + 1) 0) :: f1 else f1
            set f3 := if tr.2.2.2 then (u.getD (i + 1) 0, v.getD (i + 1) 0) :: f2 else f2
            have hf3_len : f3.length ≤ M + 3 := by
              have h1 : f1.length ≤ fPrev.length + 1 := by simp only [f1]; split_ifs <;> simp
              have h2 : f2.length ≤ f1.length + 1 := by simp only [f2]; split_ifs <;> simp
              have h3 : f3.length ≤ f2.length + 1 := by simp only [f3]; split_ifs <;> simp
              omega
            rcases mem_set_or ho with ho1 | rfl
            · exact h2 o ho1 F hF
            · simp only [betterOptCoverTable_apply] at hF
              cases hcur : acc.getD _ none with
              | none =>
                rw [hcur] at hF; simp only [Option.elim_none] at hF
                have hEq := Option.some.inj hF; rw [← hEq]; exact hf3_len
              | some fOld =>
                rw [hcur] at hF; simp only [Option.elim_some] at hF
                by_cases hcmp : (!decide (coverListCostTable cost f3 <
                    coverListCostTable cost fOld)) = true
                · simp only [hcmp, ↓reduceIte] at hF
                  have hEq := Option.some.inj hF; rw [← hEq]
                  rcases getD_mem_or_default acc _ none with hm | hm
                  · exact h2 _ hm fOld hcur
                  · rw [hm] at hcur; cases hcur
                · simp only [hcmp, Bool.false_eq_true, ↓reduceIte] at hF
                  have hEq := Option.some.inj hF; rw [← hEq]; exact hf3_len
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at ho; exact h2 o ho F hF
      · intro o ho F hF e he
        cases hprev : tbl.getD (stateIdxNat tr.1.1 tr.1.2.1 tr.1.2.2) none with
        | none => rw [hprev] at ho; exact h3 o ho F hF e he
        | some fPrev =>
          rw [hprev] at ho; simp only [Option.elim_some] at ho
          by_cases hok : ladderTransOkTable adj links S u v blast i tr.1.1 tr.1.2.1 tr.1.2.2
              tr.2.1 tr.2.2.1 tr.2.2.2 = true
          · simp only [hok, ↓reduceIte] at ho
            have hfp_bd : ∀ e ∈ fPrev, e.1 ≤ B ∧ e.2 ≤ B := by
              rcases getD_mem_or_default tbl (stateIdxNat tr.1.1 tr.1.2.1 tr.1.2.2) none
                with hm | hm
              · exact hFbd _ hm fPrev hprev
              · rw [hm] at hprev; cases hprev
            set f1 := if tr.2.1 then (u.getD i 0, u.getD (i + 1) 0) :: fPrev else fPrev
            set f2 := if tr.2.2.1 then (v.getD i 0, v.getD (i + 1) 0) :: f1 else f1
            set f3 := if tr.2.2.2 then (u.getD (i + 1) 0, v.getD (i + 1) 0) :: f2 else f2
            have hf3_bd : ∀ e ∈ f3, e.1 ≤ B ∧ e.2 ≤ B := by
              have h1 : ∀ e' ∈ f1, e'.1 ≤ B ∧ e'.2 ≤ B := fun e' he' => by
                simp only [f1] at he'
                split_ifs at he'
                · rcases List.mem_cons.mp he' with rfl | hm
                  · exact ⟨hgetU _, hgetU _⟩
                  · exact hfp_bd _ hm
                · exact hfp_bd _ he'
              have h2 : ∀ e' ∈ f2, e'.1 ≤ B ∧ e'.2 ≤ B := fun e' he' => by
                simp only [f2] at he'
                split_ifs at he'
                · rcases List.mem_cons.mp he' with rfl | hm
                  · exact ⟨hgetV _, hgetV _⟩
                  · exact h1 _ hm
                · exact h1 _ he'
              intro e' he'; simp only [f3] at he'
              split_ifs at he'
              · rcases List.mem_cons.mp he' with rfl | hm
                · exact ⟨hgetU _, hgetV _⟩
                · exact h2 _ hm
              · exact h2 _ he'
            rcases mem_set_or ho with ho1 | rfl
            · exact h3 o ho1 F hF e he
            · simp only [betterOptCoverTable_apply] at hF
              cases hcur : acc.getD _ none with
              | none =>
                rw [hcur] at hF; simp only [Option.elim_none] at hF
                have hEq := Option.some.inj hF; rw [← hEq] at he; exact hf3_bd e he
              | some fOld =>
                rw [hcur] at hF; simp only [Option.elim_some] at hF
                by_cases hcmp : (!decide (coverListCostTable cost f3 <
                    coverListCostTable cost fOld)) = true
                · simp only [hcmp, ↓reduceIte] at hF
                  have hEq := Option.some.inj hF; rw [← hEq] at he
                  rcases getD_mem_or_default acc _ none with hm | hm
                  · exact h3 _ hm fOld hcur e he
                  · rw [hm] at hcur; cases hcur
                · simp only [hcmp, Bool.false_eq_true, ↓reduceIte] at hF
                  have hEq := Option.some.inj hF; rw [← hEq] at he; exact hf3_bd e he
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at ho; exact h3 o ho F hF e he
  exact hfold allTransT (List.replicate 8 none) (by simp)
    (fun o ho F hF => by rw [List.mem_replicate] at ho; rw [ho.2] at hF; cases hF)
    (fun o ho F hF => by rw [List.mem_replicate] at ho; rw [ho.2] at hF; cases hF)

private lemma computableInPolyTime_ladderDPStepTable :
    ComputableInPolyTime
      (fun p : (LadderDPPar × List (Option (List (ℕ × ℕ)))) × ℕ =>
        ladderDPStepTable p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2.2.1 p.1.1.2.1.1
          p.1.1.2.1.2 p.1.1.2.2.2 p.1.2 p.2)
      (encPair (encPair encLadderDPPar encDPTbl) encUnary) encDPTbl := by
  let encIn := encPair (encPair encLadderDPPar encDPTbl) encUnary
  let encP := encPair encLadderDPPar (encPair encUnary encDPTbl)
  have hpar : ComputableInPolyTime
      (fun p : (LadderDPPar × List (Option (List (ℕ × ℕ)))) × ℕ => (p.1.1, p.2, p.1.2))
      encIn encP :=
    ((fst encLadderDPPar encDPTbl).comp (fst (encPair encLadderDPPar encDPTbl) encUnary)).prod
      ((snd (encPair encLadderDPPar encDPTbl) encUnary).prod
        ((snd encLadderDPPar encDPTbl).comp (fst (encPair encLadderDPPar encDPTbl) encUnary)))
  exact (foldlWith_spec (encIn := encIn) (encP := encP) (encA := encTrans)
    (encB := encDPTbl) (encL := encList encTrans)
    (par := fun p => (p.1.1, p.2, p.1.2))
    (list := fun _ => allTransT)
    (init := fun _ => List.replicate 8 none)
    (step := fun q acc tr =>
      ladderDPStepOneTable q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.2.1 q.1.2.1.1 q.1.2.1.2
        q.1.2.2.2 q.2.1 q.2.2 acc tr)
    hpar (const (encOut := encList encTrans) allTransT)
    (const (encOut := encDPTbl) (List.replicate 8 none))
    computableInPolyTime_ladderDPStepOneTable
    (fun p _ acc => acc.length = 8 ∧
      (∀ o ∈ acc, ∀ F, o = some F → F.length ≤ (encIn p).length + 3) ∧
      (∀ o ∈ acc, ∀ F, o = some F → ∀ e ∈ F, e.1 ≤ (encIn p).length ∧ e.2 ≤ (encIn p).length))
    (fun _ => ⟨by simp,
      fun o ho F hF => (by rw [List.mem_replicate] at ho; rw [ho.2] at hF; cases hF),
      fun o ho F hF => (by rw [List.mem_replicate] at ho; rw [ho.2] at hF; cases hF)⟩)
    (fun p _ acc tr _ ⟨h1, h2, h3⟩ => by
      have hL : ∀ (l : List ℕ), (encList encUnary l).length ≤ (encIn p).length →
          ∀ x ∈ l, x ≤ (encIn p).length := fun l hl x hx => by
        have := SizedListEncoding.length_elem_le (encA := encUnary) (encL :=
          encList encUnary) l x hx
        simp only [encUnary_apply, List.length_replicate] at this; omega
      have huB : ∀ x ∈ p.1.1.2.1.1, x ≤ (encIn p).length :=
        hL _ (by simp only [encIn, encLadderDPPar, length_encPair]; omega)
      have hvB : ∀ x ∈ p.1.1.2.1.2, x ≤ (encIn p).length :=
        hL _ (by simp only [encIn, encLadderDPPar, length_encPair]; omega)
      have htbl_len : ∀ o ∈ p.1.2, ∀ F, o = some F → F.length ≤ (encIn p).length :=
        fun o ho F hF => by
        have h1' := SizedListEncoding.length_elem_le (encA := encOption encEdgeList)
          (encL := encDPTbl) p.1.2 o ho
        rw [hF, encOption_some, List.length_cons] at h1'
        have h2' := SizedListEncoding.length_le (encA := encEdge) (encL := encEdgeList) F
        have h3' : (encDPTbl p.1.2).length ≤ (encIn p).length := by
          simp only [encIn, length_encPair]; omega
        omega
      have htbl_bd : ∀ o ∈ p.1.2, ∀ F, o = some F →
          ∀ e ∈ F, e.1 ≤ (encIn p).length ∧ e.2 ≤ (encIn p).length := fun o ho F hF e he => by
        have h1' := SizedListEncoding.length_elem_le (encA := encOption encEdgeList)
          (encL := encDPTbl) p.1.2 o ho
        rw [hF, encOption_some, List.length_cons] at h1'
        have h2' := SizedListEncoding.length_elem_le (encA := encEdge) (encL := encEdgeList) F e he
        have h3' : (encDPTbl p.1.2).length ≤ (encIn p).length := by
          simp only [encIn, length_encPair]; omega
        simp only [encEdge_apply, length_encPair, encUnary_apply, List.length_replicate] at h2'
        omega
      have hgetU : ∀ k, p.1.1.2.1.1.getD k 0 ≤ (encIn p).length := fun k => by
        rcases getD_mem_or_default p.1.1.2.1.1 k 0 with hm | hm
        · exact huB _ hm
        · rw [hm]; exact Nat.zero_le _
      have hgetV : ∀ k, p.1.1.2.1.2.getD k 0 ≤ (encIn p).length := fun k => by
        rcases getD_mem_or_default p.1.1.2.1.2 k 0 with hm | hm
        · exact hvB _ hm
        · rw [hm]; exact Nat.zero_le _
      unfold ladderDPStepOneTable; dsimp only
      cases hpr : p.1.2.getD (stateIdxNat tr.1.1 tr.1.2.1 tr.1.2.2) none with
      | none => exact ⟨h1, h2, h3⟩
      | some fPrev =>
        simp only [Option.elim_some]
        by_cases hok : ladderTransOkTable p.1.1.1.1 p.1.1.1.2.1 p.1.1.2.2.1 p.1.1.2.1.1
            p.1.1.2.1.2 p.1.1.2.2.2 p.2 tr.1.1 tr.1.2.1 tr.1.2.2 tr.2.1 tr.2.2.1 tr.2.2.2 = true
        · simp only [hok, ↓reduceIte]
          have hfp_len : fPrev.length ≤ (encIn p).length := by
            rcases getD_mem_or_default p.1.2 _ none with hm | hm
            · exact htbl_len _ hm fPrev hpr
            · rw [hm] at hpr; cases hpr
          have hfp_bd : ∀ e ∈ fPrev, e.1 ≤ (encIn p).length ∧ e.2 ≤ (encIn p).length := by
            rcases getD_mem_or_default p.1.2 _ none with hm | hm
            · exact htbl_bd _ hm fPrev hpr
            · rw [hm] at hpr; cases hpr
          set f1 := if tr.2.1 then
            (p.1.1.2.1.1.getD p.2 0, p.1.1.2.1.1.getD (p.2 + 1) 0) :: fPrev else fPrev
          set f2 := if tr.2.2.1 then
            (p.1.1.2.1.2.getD p.2 0, p.1.1.2.1.2.getD (p.2 + 1) 0) :: f1 else f1
          set f3 := if tr.2.2.2 then
            (p.1.1.2.1.1.getD (p.2 + 1) 0, p.1.1.2.1.2.getD (p.2 + 1) 0) :: f2 else f2
          have hf3_len : f3.length ≤ (encIn p).length + 3 := by
            have h1' : f1.length ≤ fPrev.length + 1 := by simp only [f1]; split_ifs <;> simp
            have h2' : f2.length ≤ f1.length + 1 := by simp only [f2]; split_ifs <;> simp
            have h3' : f3.length ≤ f2.length + 1 := by simp only [f3]; split_ifs <;> simp
            omega
          refine ⟨by rw [List.length_set]; exact h1, fun o ho F hF => ?_, fun o ho F hF e he => ?_⟩
          · rcases mem_set_or ho with ho1 | rfl
            · exact h2 o ho1 F hF
            · simp only [betterOptCoverTable_apply] at hF
              cases hcur : acc.getD _ none with
              | none =>
                rw [hcur] at hF; simp only [Option.elim_none] at hF
                have hEq := Option.some.inj hF; rw [← hEq]; exact hf3_len
              | some fOld =>
                rw [hcur] at hF; simp only [Option.elim_some] at hF
                by_cases hcmp : (!decide (coverListCostTable p.1.1.1.2.2 f3 <
                    coverListCostTable p.1.1.1.2.2 fOld)) = true
                · simp only [hcmp, ↓reduceIte] at hF
                  have hEq := Option.some.inj hF; rw [← hEq]
                  rcases getD_mem_or_default acc _ none with hm | hm
                  · exact h2 _ hm fOld hcur
                  · rw [hm] at hcur; cases hcur
                · simp only [hcmp, Bool.false_eq_true, ↓reduceIte] at hF
                  have hEq := Option.some.inj hF; rw [← hEq]; exact hf3_len
          · rcases mem_set_or ho with ho1 | rfl
            · exact h3 o ho1 F hF e he
            · have hf3_bd : ∀ e' ∈ f3, e'.1 ≤ (encIn p).length ∧ e'.2 ≤ (encIn p).length := by
                have h1' : ∀ e' ∈ f1, e'.1 ≤ (encIn p).length ∧ e'.2 ≤ (encIn p).length :=
                  fun e' he' => by
                  simp only [f1] at he'
                  split_ifs at he'
                  · rcases List.mem_cons.mp he' with rfl | hm
                    · exact ⟨hgetU _, hgetU _⟩
                    · exact hfp_bd _ hm
                  · exact hfp_bd _ he'
                have h2' : ∀ e' ∈ f2, e'.1 ≤ (encIn p).length ∧ e'.2 ≤ (encIn p).length :=
                  fun e' he' => by
                  simp only [f2] at he'
                  split_ifs at he'
                  · rcases List.mem_cons.mp he' with rfl | hm
                    · exact ⟨hgetV _, hgetV _⟩
                    · exact h1' _ hm
                  · exact h1' _ he'
                intro e' he'; simp only [f3] at he'
                split_ifs at he'
                · rcases List.mem_cons.mp he' with rfl | hm
                  · exact ⟨hgetU _, hgetV _⟩
                  · exact h2' _ hm
                · exact h2' _ he'
              simp only [betterOptCoverTable_apply] at hF
              cases hcur : acc.getD _ none with
              | none =>
                rw [hcur] at hF; simp only [Option.elim_none] at hF
                have hEq := Option.some.inj hF; rw [← hEq] at he; exact hf3_bd e he
              | some fOld =>
                rw [hcur] at hF; simp only [Option.elim_some] at hF
                by_cases hcmp : (!decide (coverListCostTable p.1.1.1.2.2 f3 <
                    coverListCostTable p.1.1.1.2.2 fOld)) = true
                · simp only [hcmp, ↓reduceIte] at hF
                  have hEq := Option.some.inj hF; rw [← hEq] at he
                  rcases getD_mem_or_default acc _ none with hm | hm
                  · exact h3 _ hm fOld hcur e he
                  · rw [hm] at hcur; cases hcur
                · simp only [hcmp, Bool.false_eq_true, ↓reduceIte] at hF
                  have hEq := Option.some.inj hF; rw [← hEq] at he; exact hf3_bd e he
        · simp only [hok, Bool.false_eq_true, ↓reduceIte]; exact ⟨h1, h2, h3⟩)
    (size := fun p => 8 * (2 * (((encIn p).length + 3) * (2 * (3 * (encIn p).length + 1) + 1) + 2) +
      1))
    (by
      refine PolyBounded.of_forall_le 200 2 fun p => ?_
      set L := (encIn p).length
      have : (L + 1) ^ 2 = L ^ 2 + 2 * L + 1 := by ring
      have : 8 * (2 * ((L + 3) * (2 * (3 * L + 1) + 1) + 2) + 1) =
          96 * L ^ 2 + 336 * L + 184 := by ring
      nlinarith)
    (fun p _ acc _ ⟨h1, h2, h3⟩ =>
      length_encDPTbl_le acc ((encIn p).length + 3) (encIn p).length (le_of_eq h1) h2 h3)).1

private abbrev LadderBranchIn : Type :=
  (List (List Bool) × List (List Bool) × List (List ℕ)) ×
    ((List ℕ × List ℕ) × List ℕ) × (ℕ × Bool × Bool)

private abbrev encLadderBranchIn : LadderBranchIn ↪ List Bool :=
  encPair encObs4Table
    (encPair (encPair (encPair (encList encUnary) (encList encUnary)) (encList encUnary))
      (encPair encUnary (encPair encBool encBool)))

private lemma computableInPolyTime_ladderDPBranchTable :
    ComputableInPolyTime
      (fun p : LadderBranchIn =>
        ladderDPBranchTable p.1.1 p.1.2.1 p.1.2.2 p.2.1.1.1 p.2.1.1.2 p.2.1.2
          p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encLadderBranchIn (encOption encEdgeList) := by
  let encUV := encPair (encList encUnary) (encList encUnary)
  let encUVS := encPair encUV (encList encUnary)
  let encBr := encPair encUnary (encPair encBool encBool)
  let encRest := encPair encUVS encBr
  have hobs := fst encObs4Table encRest
  have hadj := (fst encAdjTable (encPair encAdjTable encNatTable)).comp hobs
  have hlinks := (fst encAdjTable encNatTable).comp
    ((snd encAdjTable (encPair encAdjTable encNatTable)).comp hobs)
  have hcost := (snd encAdjTable encNatTable).comp
    ((snd encAdjTable (encPair encAdjTable encNatTable)).comp hobs)
  have hrest := snd encObs4Table encRest
  have huvs := (fst encUVS encBr).comp hrest
  have hbr := (snd encUVS encBr).comp hrest
  have huv := (fst encUV (encList encUnary)).comp huvs
  have hu := (fst (encList encUnary) (encList encUnary)).comp huv
  have hv := (snd (encList encUnary) (encList encUnary)).comp huv
  have hS := (snd encUV (encList encUnary)).comp huvs
  have hmask := (fst encUnary (encPair encBool encBool)).comp hbr
  have hb0 := (fst encBool encBool).comp ((snd encUnary (encPair encBool encBool)).comp hbr)
  have hblast := (snd encBool encBool).comp ((snd encUnary (encPair encBool encBool)).comp hbr)
  have hu0 := listGetDWithInput hu (const 0) 0
  have hv0 := listGetDWithInput hv (const 0) 0
  have hur := listGetDWithInput hu (unary_sub' ((length_list encUnary).comp hu) (const 1)) 0
  have hvr := listGetDWithInput hv (unary_sub' ((length_list encUnary).comp hv) (const 1)) 0
  have hendList := computableInPolyTime_subOfMask4.comp
    ((computableInPolyTime_ladderEndLinksTable.comp ((hadj.prod hlinks).prod huv)).prod hmask)
  have hfInit := ComputableInPolyTime.ite hb0 ((cons encEdge).comp ((hu0.prod hv0).prod hendList))
    hendList
  have hfClose := ComputableInPolyTime.ite hblast
    ((cons encEdge).comp ((hur.prod hvr).prod hfInit)) hfInit
  have hends4 : ComputableInPolyTime (fun p : LadderBranchIn =>
      [p.2.1.1.1.getD 0 0, p.2.1.1.2.getD 0 0,
       p.2.1.1.1.getD (p.2.1.1.1.length - 1) 0, p.2.1.1.2.getD (p.2.1.1.2.length - 1) 0])
      encLadderBranchIn (encList encUnary) :=
    polyEqLV
      ((cons encUnary).comp (hu0.prod
        ((cons encUnary).comp (hv0.prod
          ((cons encUnary).comp (hur.prod
            ((cons encUnary).comp (hvr.prod (const (encOut := encList encUnary) [])))))))))
      fun _ => rfl
  have hcloseOk : ComputableInPolyTime (fun p : LadderBranchIn =>
      let u0 := p.2.1.1.1.getD 0 0; let v0 := p.2.1.1.2.getD 0 0
      let ur := p.2.1.1.1.getD (p.2.1.1.1.length - 1) 0
      let vr := p.2.1.1.2.getD (p.2.1.1.2.length - 1) 0
      let endList := subOfMask4 (ladderEndLinksTable p.1.1 p.1.2.1 p.2.1.1.1 p.2.1.1.2) p.2.2.1
      let fInit := if p.2.2.2.1 then (u0, v0) :: endList else endList
      let fClose := if p.2.2.2.2 then (ur, vr) :: fInit else fInit
      let ends4 := [u0, v0, ur, vr]
      ends4.all fun a => ends4.all fun b => ends4.all fun c' => ends4.all fun d =>
        if decide (a ≠ b) && decide (a ≠ c') && decide (a ≠ d) &&
           decide (b ≠ c') && decide (b ≠ d) && decide (c' ≠ d) &&
           cAdj p.1.1 a b && cAdj p.1.1 b c' && cAdj p.1.1 c' d && cAdj p.1.1 d a then
          edgeInListBool fClose a b || edgeInListBool fClose b c' ||
            edgeInListBool fClose c' d || edgeInListBool fClose d a
        else true) encLadderBranchIn encBool := by
    let enc1 := encPair encLadderBranchIn encUnary
    let enc2 := encPair enc1 encUnary
    let enc3 := encPair enc2 encUnary
    let enc4 := encPair enc3 encUnary
    have he1 := hends4.comp (fst encLadderBranchIn encUnary)
    have he2 := he1.comp (fst enc1 encUnary)
    have he3 := he2.comp (fst enc2 encUnary)
    have hbase := ((fst encLadderBranchIn encUnary).comp (fst enc1 encUnary)).comp
      ((fst enc2 encUnary).comp (fst enc3 encUnary))
    have hadj4 := hadj.comp hbase
    have hfc4 := hfClose.comp hbase
    have ha := ((snd encLadderBranchIn encUnary).comp (fst enc1 encUnary)).comp
      ((fst enc2 encUnary).comp (fst enc3 encUnary))
    have hb := (snd enc1 encUnary).comp ((fst enc2 encUnary).comp (fst enc3 encUnary))
    have hc' := (snd enc2 encUnary).comp (fst enc3 encUnary)
    have hd := snd enc3 encUnary
    have hne : ∀ {f g : _ → ℕ}, ComputableInPolyTime f enc4 encUnary →
        ComputableInPolyTime g enc4 encUnary →
        ComputableInPolyTime (fun x => decide (f x ≠ g x)) enc4 encBool := fun hf hg =>
      polyEqLV (bool_not.comp (unary_beq hf hg)) fun x => by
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
            ((computableInPolyTime_edgeInListBool.comp (hfc4.prod (ha.prod hb))).prod
             (computableInPolyTime_edgeInListBool.comp (hfc4.prod (hb.prod hc'))))).prod
            (computableInPolyTime_edgeInListBool.comp (hfc4.prod (hc'.prod hd))))).prod
          (computableInPolyTime_edgeInListBool.comp (hfc4.prod (hd.prod ha))))
    exact polyEqLV
      (computableInPolyTime_allWithInput hends4
        (computableInPolyTime_allWithInput he1
          (computableInPolyTime_allWithInput he2
            (computableInPolyTime_allWithInput he3
              (ComputableInPolyTime.ite hcond hhit (const true))))))
      fun _ => rfl
  have htouch : ∀ {v : LadderBranchIn → ℕ}, ComputableInPolyTime v encLadderBranchIn encUnary →
      ComputableInPolyTime (fun p =>
        (subOfMask4 (ladderEndLinksTable p.1.1 p.1.2.1 p.2.1.1.1 p.2.1.1.2) p.2.2.1).any
          fun e => e.1 == v p || e.2 == v p) encLadderBranchIn encBool := fun hv' =>
    polyEqLV
      (anyWithInputPairLV hendList
        (bool_or.comp
          ((unary_beq ((fst encUnary encUnary).comp (snd encLadderBranchIn encEdge))
              (hv'.comp (fst encLadderBranchIn encEdge))).prod
           (unary_beq ((snd encUnary encUnary).comp (snd encLadderBranchIn encEdge))
              (hv'.comp (fst encLadderBranchIn encEdge))))))
      fun _ => rfl
  have hcovU0 := bool_or.comp (hb0.prod (htouch hu0))
  have hcovV0 := bool_or.comp (hb0.prod (htouch hv0))
  have hendCovU := bool_or.comp (hblast.prod (htouch hur))
  have hendCovV := bool_or.comp (hblast.prod (htouch hvr))
  have ht0 : ComputableInPolyTime (fun p : LadderBranchIn =>
      let u0 := p.2.1.1.1.getD 0 0; let v0 := p.2.1.1.2.getD 0 0
      let endList := subOfMask4 (ladderEndLinksTable p.1.1 p.1.2.1 p.2.1.1.1 p.2.1.1.2) p.2.2.1
      let fInit := if p.2.2.2.1 then (u0, v0) :: endList else endList
      let covU0 := p.2.2.2.1 || endList.any fun e => e.1 == u0 || e.2 == u0
      let covV0 := p.2.2.2.1 || endList.any fun e => e.1 == v0 || e.2 == v0
      (List.replicate 8 none).set (stateIdxNat covU0 covV0 p.2.2.2.1) (some fInit))
      encLadderBranchIn encDPTbl :=
    computableInPolyTime_listSet (encA := encOption encEdgeList)
      (const (encOut := encDPTbl) (List.replicate 8 none))
      (computableInPolyTime_stateIdxNat hcovU0 hcovV0 hb0)
      ((optionSome encEdgeList).comp hfInit)
  have htFin : ComputableInPolyTime (fun p : LadderBranchIn =>
      let u0 := p.2.1.1.1.getD 0 0; let v0 := p.2.1.1.2.getD 0 0
      let endList := subOfMask4 (ladderEndLinksTable p.1.1 p.1.2.1 p.2.1.1.1 p.2.1.1.2) p.2.2.1
      let fInit := if p.2.2.2.1 then (u0, v0) :: endList else endList
      let covU0 := p.2.2.2.1 || endList.any fun e => e.1 == u0 || e.2 == u0
      let covV0 := p.2.2.2.1 || endList.any fun e => e.1 == v0 || e.2 == v0
      let t0 := (List.replicate 8 none).set (stateIdxNat covU0 covV0 p.2.2.2.1) (some fInit)
      (List.range (p.2.1.1.1.length - 1)).foldl
        (ladderDPStepTable p.1.1 p.1.2.1 p.1.2.2 p.2.1.2 p.2.1.1.1 p.2.1.1.2 p.2.2.2.2) t0)
      encLadderBranchIn encDPTbl := by
    have hpar : ComputableInPolyTime (fun p : LadderBranchIn =>
        (p.1, (p.2.1.1, p.2.1.2, p.2.2.2.2))) encLadderBranchIn encLadderDPPar :=
      hobs.prod (huv.prod (hS.prod hblast))
    exact (foldlWith_spec (encIn := encLadderBranchIn) (encP := encLadderDPPar)
      (encA := encUnary) (encB := encDPTbl) (encL := encList encUnary)
      (par := fun p => (p.1, (p.2.1.1, p.2.1.2, p.2.2.2.2)))
      (list := fun p => List.range (p.2.1.1.1.length - 1))
      (init := fun p =>
        let u0 := p.2.1.1.1.getD 0 0; let v0 := p.2.1.1.2.getD 0 0
        let endList := subOfMask4 (ladderEndLinksTable p.1.1 p.1.2.1 p.2.1.1.1 p.2.1.1.2) p.2.2.1
        let fInit := if p.2.2.2.1 then (u0, v0) :: endList else endList
        let covU0 := p.2.2.2.1 || endList.any fun e => e.1 == u0 || e.2 == u0
        let covV0 := p.2.2.2.1 || endList.any fun e => e.1 == v0 || e.2 == v0
        (List.replicate 8 none).set (stateIdxNat covU0 covV0 p.2.2.2.1) (some fInit))
      (step := fun par tbl i =>
        ladderDPStepTable par.1.1 par.1.2.1 par.1.2.2 par.2.2.1 par.2.1.1 par.2.1.2
          par.2.2.2 tbl i)
      hpar (unary_range' (unary_sub' ((length_list encUnary).comp hu) (const 1))) ht0
      computableInPolyTime_ladderDPStepTable
      (fun p pref tbl => tbl.length = 8 ∧
        (∀ o ∈ tbl, ∀ F, o = some F → F.length ≤ 5 + 3 * pref.length) ∧
        (∀ o ∈ tbl, ∀ F, o = some F →
          ∀ e ∈ F, e.1 ≤ (encLadderBranchIn p).length ∧ e.2 ≤ (encLadderBranchIn p).length))
      (fun p => by
        have hL : ∀ (l : List ℕ), (encList encUnary l).length ≤ (encLadderBranchIn p).length →
            ∀ x ∈ l, x ≤ (encLadderBranchIn p).length := fun l hl x hx => by
          have := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
            l x hx
          simp only [encUnary_apply, List.length_replicate] at this; omega
        have huB : ∀ x ∈ p.2.1.1.1, x ≤ (encLadderBranchIn p).length :=
          hL _ (by simp only [encLadderBranchIn, length_encPair]; omega)
        have hvB : ∀ x ∈ p.2.1.1.2, x ≤ (encLadderBranchIn p).length :=
          hL _ (by simp only [encLadderBranchIn, length_encPair]; omega)
        have hgetU : ∀ k, p.2.1.1.1.getD k 0 ≤ (encLadderBranchIn p).length := fun k => by
          rcases getD_mem_or_default p.2.1.1.1 k 0 with hm | hm
          · exact huB _ hm
          · rw [hm]; exact Nat.zero_le _
        have hgetV : ∀ k, p.2.1.1.2.getD k 0 ≤ (encLadderBranchIn p).length := fun k => by
          rcases getD_mem_or_default p.2.1.1.2 k 0 with hm | hm
          · exact hvB _ hm
          · rw [hm]; exact Nat.zero_le _
        have hsub := subOfMask4_props
          (ladderEndLinksTable p.1.1 p.1.2.1 p.2.1.1.1 p.2.1.1.2) p.2.2.1
        refine ⟨by simp, fun o ho F hF => ?_, fun o ho F hF e he => ?_⟩
        · rcases mem_set_or ho with hm | rfl
          · rw [List.mem_replicate] at hm; rw [hm.2] at hF; cases hF
          · cases Option.some.inj hF; split_ifs <;> simp <;> omega
        · rcases mem_set_or ho with hm | rfl
          · rw [List.mem_replicate] at hm; rw [hm.2] at hF; cases hF
          · cases Option.some.inj hF
            have hendB : ∀ e' ∈ subOfMask4 (ladderEndLinksTable p.1.1 p.1.2.1 p.2.1.1.1 p.2.1.1.2)
                p.2.2.1, e'.1 ≤ (encLadderBranchIn p).length ∧
                e'.2 ≤ (encLadderBranchIn p).length := fun e' he' => by
              have hcand := (List.mem_filter.mp (hsub.2 e' he')).1
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hcand
              rcases hcand with rfl | rfl | rfl | rfl <;>
                first | exact ⟨hgetU _, hgetU _⟩ | exact ⟨hgetU _, hgetV _⟩ |
                  exact ⟨hgetV _, hgetU _⟩ | exact ⟨hgetV _, hgetV _⟩
            split_ifs at he
            · rcases List.mem_cons.mp he with rfl | hm
              · exact ⟨hgetU _, hgetV _⟩
              · exact hendB e hm
            · exact hendB e he)
      (fun p pref tbl i _ ⟨_, h2, h3⟩ => by
        have hL : ∀ (l : List ℕ), (encList encUnary l).length ≤ (encLadderBranchIn p).length →
            ∀ x ∈ l, x ≤ (encLadderBranchIn p).length := fun l hl x hx => by
          have := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
            l x hx
          simp only [encUnary_apply, List.length_replicate] at this; omega
        have huB : ∀ x ∈ p.2.1.1.1, x ≤ (encLadderBranchIn p).length :=
          hL _ (by simp only [encLadderBranchIn, length_encPair]; omega)
        have hvB : ∀ x ∈ p.2.1.1.2, x ≤ (encLadderBranchIn p).length :=
          hL _ (by simp only [encLadderBranchIn, length_encPair]; omega)
        have hbd := ladderDPStepTable_bounds p.1.1 p.1.2.1 p.1.2.2 p.2.1.2 p.2.1.1.1 p.2.1.1.2
          p.2.2.2.2 i (5 + 3 * pref.length) (encLadderBranchIn p).length huB hvB tbl h2 h3
        refine ⟨hbd.1, fun o ho F hF => ?_, hbd.2.2⟩
        have := hbd.2.1 o ho F hF
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega)
      (size := fun p =>
        let L := (encLadderBranchIn p).length
        8 * (2 * ((5 + 3 * L) * (2 * (3 * L + 1) + 1) + 2) + 1))
      (by
        refine PolyBounded.of_forall_le 400 2 fun p => ?_
        set L := (encLadderBranchIn p).length
        have : (L + 1) ^ 2 = L ^ 2 + 2 * L + 1 := by ring
        have : 8 * (2 * ((5 + 3 * L) * (2 * (3 * L + 1) + 1) + 2) + 1) =
            288 * L ^ 2 + 624 * L + 280 := by ring
        nlinarith)
      (fun p pref tbl hpref ⟨h1, h2, h3⟩ => by
        have hulen : p.2.1.1.1.length ≤ (encLadderBranchIn p).length := by
          have h1' := SizedListEncoding.length_le (encA := encUnary)
            (encL := encList encUnary) p.2.1.1.1
          simp only [encLadderBranchIn, length_encPair]; omega
        have hplen : pref.length ≤ (encLadderBranchIn p).length := by
          have hle := hpref.length_le
          rw [List.length_range] at hle; omega
        exact length_encDPTbl_le tbl (5 + 3 * (encLadderBranchIn p).length)
          (encLadderBranchIn p).length (le_of_eq h1)
          (fun o ho F hF => (h2 o ho F hF).trans (by omega)) h3)).1
  -- Final fold over constant 4-element `allBools2T`:
  let encFinPar := encPair encLadderBranchIn encDPTbl
  have hneedUr := bool_and.comp
    ((unary_beq (computableInPolyTime_tabDeg.comp (hadj.prod hur)) (const 3)).prod
     (bool_not.comp (computableInPolyTime_listContains hS hur)))
  have hneedVr := bool_and.comp
    ((unary_beq (computableInPolyTime_tabDeg.comp (hadj.prod hvr)) (const 3)).prod
     (bool_not.comp (computableInPolyTime_listContains hS hvr)))
  have hfinStep : ComputableInPolyTime
      (fun q : ((LadderBranchIn × List (Option (List (ℕ × ℕ)))) × Option (List (ℕ × ℕ))) ×
          (Bool × Bool) =>
        let p := q.1.1.1; let tFin := q.1.1.2; let acc := q.1.2; let st := q.2
        let ur := p.2.1.1.1.getD (p.2.1.1.1.length - 1) 0
        let vr := p.2.1.1.2.getD (p.2.1.1.2.length - 1) 0
        let endList := subOfMask4 (ladderEndLinksTable p.1.1 p.1.2.1 p.2.1.1.1 p.2.1.1.2) p.2.2.1
        let endCovU := p.2.2.2.2 || endList.any fun e => e.1 == ur || e.2 == ur
        let endCovV := p.2.2.2.2 || endList.any fun e => e.1 == vr || e.2 == vr
        let needUr := (tabDeg p.1.1 ur == 3) && !(p.2.1.2.contains ur)
        let needVr := (tabDeg p.1.1 vr == 3) && !(p.2.1.2.contains vr)
        if (!needUr || st.1 || endCovU) && (!needVr || st.2 || endCovV) then
          betterOptCoverTable p.1.2.2 acc (tFin.getD (stateIdxNat st.1 st.2 p.2.2.2.2) none)
        else acc)
      (encPair (encPair encFinPar (encOption encEdgeList)) (encPair encBool encBool))
      (encOption encEdgeList) := by
    let encQ := encPair (encPair encFinPar (encOption encEdgeList)) (encPair encBool encBool)
    have hFP := (fst encFinPar (encOption encEdgeList)).comp
      (fst (encPair encFinPar (encOption encEdgeList)) (encPair encBool encBool))
    have hacc := (snd encFinPar (encOption encEdgeList)).comp
      (fst (encPair encFinPar (encOption encEdgeList)) (encPair encBool encBool))
    have hst := snd (encPair encFinPar (encOption encEdgeList)) (encPair encBool encBool)
    have hp := (fst encLadderBranchIn encDPTbl).comp hFP
    have htF := (snd encLadderBranchIn encDPTbl).comp hFP
    have hs1 := (fst encBool encBool).comp hst
    have hs2 := (snd encBool encBool).comp hst
    have hcond := bool_and.comp
      ((bool_or.comp ((bool_or.comp ((bool_not.comp (hneedUr.comp hp)).prod hs1)).prod
          (hendCovU.comp hp))).prod
       (bool_or.comp ((bool_or.comp ((bool_not.comp (hneedVr.comp hp)).prod hs2)).prod
          (hendCovV.comp hp))))
    have hentry := listGetDWithInput htF
      (computableInPolyTime_stateIdxNat hs1 hs2 (hblast.comp hp)) none
    have hbet := computableInPolyTime_betterOptCoverTable.comp
      ((hcost.comp hp).prod (hacc.prod hentry))
    exact ComputableInPolyTime.ite hcond hbet hacc
  have hfinFold : ComputableInPolyTime (fun p : LadderBranchIn =>
      let u0 := p.2.1.1.1.getD 0 0; let v0 := p.2.1.1.2.getD 0 0
      let ur := p.2.1.1.1.getD (p.2.1.1.1.length - 1) 0
      let vr := p.2.1.1.2.getD (p.2.1.1.2.length - 1) 0
      let endList := subOfMask4 (ladderEndLinksTable p.1.1 p.1.2.1 p.2.1.1.1 p.2.1.1.2) p.2.2.1
      let fInit := if p.2.2.2.1 then (u0, v0) :: endList else endList
      let covU0 := p.2.2.2.1 || endList.any fun e => e.1 == u0 || e.2 == u0
      let covV0 := p.2.2.2.1 || endList.any fun e => e.1 == v0 || e.2 == v0
      let endCovU := p.2.2.2.2 || endList.any fun e => e.1 == ur || e.2 == ur
      let endCovV := p.2.2.2.2 || endList.any fun e => e.1 == vr || e.2 == vr
      let t0 := (List.replicate 8 none).set (stateIdxNat covU0 covV0 p.2.2.2.1) (some fInit)
      let tFin := (List.range (p.2.1.1.1.length - 1)).foldl
        (ladderDPStepTable p.1.1 p.1.2.1 p.1.2.2 p.2.1.2 p.2.1.1.1 p.2.1.1.2 p.2.2.2.2) t0
      let needUr := (tabDeg p.1.1 ur == 3) && !(p.2.1.2.contains ur)
      let needVr := (tabDeg p.1.1 vr == 3) && !(p.2.1.2.contains vr)
      allBools2T.foldl (fun acc st =>
        if (!needUr || st.1 || endCovU) && (!needVr || st.2 || endCovV) then
          betterOptCoverTable p.1.2.2 acc (tFin.getD (stateIdxNat st.1 st.2 p.2.2.2.2) none)
        else acc) none) encLadderBranchIn (encOption encEdgeList) :=
    (foldlWith_spec (encIn := encLadderBranchIn) (encP := encFinPar)
      (encA := encPair encBool encBool) (encB := encOption encEdgeList)
      (encL := encList (encPair encBool encBool))
      (par := fun p =>
        let u0 := p.2.1.1.1.getD 0 0; let v0 := p.2.1.1.2.getD 0 0
        let endList := subOfMask4 (ladderEndLinksTable p.1.1 p.1.2.1 p.2.1.1.1 p.2.1.1.2) p.2.2.1
        let fInit := if p.2.2.2.1 then (u0, v0) :: endList else endList
        let covU0 := p.2.2.2.1 || endList.any fun e => e.1 == u0 || e.2 == u0
        let covV0 := p.2.2.2.1 || endList.any fun e => e.1 == v0 || e.2 == v0
        let t0 := (List.replicate 8 none).set (stateIdxNat covU0 covV0 p.2.2.2.1) (some fInit)
        (p, (List.range (p.2.1.1.1.length - 1)).foldl
          (ladderDPStepTable p.1.1 p.1.2.1 p.1.2.2 p.2.1.2 p.2.1.1.1 p.2.1.1.2 p.2.2.2.2) t0))
      (list := fun _ => allBools2T)
      (init := fun _ => none)
      (step := fun fp acc st =>
        let p := fp.1; let tFin := fp.2
        let ur := p.2.1.1.1.getD (p.2.1.1.1.length - 1) 0
        let vr := p.2.1.1.2.getD (p.2.1.1.2.length - 1) 0
        let endList := subOfMask4 (ladderEndLinksTable p.1.1 p.1.2.1 p.2.1.1.1 p.2.1.1.2) p.2.2.1
        let endCovU := p.2.2.2.2 || endList.any fun e => e.1 == ur || e.2 == ur
        let endCovV := p.2.2.2.2 || endList.any fun e => e.1 == vr || e.2 == vr
        let needUr := (tabDeg p.1.1 ur == 3) && !(p.2.1.2.contains ur)
        let needVr := (tabDeg p.1.1 vr == 3) && !(p.2.1.2.contains vr)
        if (!needUr || st.1 || endCovU) && (!needVr || st.2 || endCovV) then
          betterOptCoverTable p.1.2.2 acc (tFin.getD (stateIdxNat st.1 st.2 p.2.2.2.2) none)
        else acc)
      (id'.prod htFin) (const (encOut := encList (encPair encBool encBool)) allBools2T)
      (const (encOut := encOption encEdgeList) none) hfinStep
      (fun p _ acc => ∀ F, acc = some F →
        F.length ≤ 5 + 3 * (encLadderBranchIn p).length ∧
        ∀ e ∈ F, e.1 ≤ (encLadderBranchIn p).length ∧ e.2 ≤ (encLadderBranchIn p).length)
      (fun _ _ h => by cases h)
      (fun p _ acc st _ hacc => by
        -- Every entry of `tFin` obeys the same length/bound invariant by
        -- `ladderDPStepTable_bounds`:
        have hL : ∀ (l : List ℕ), (encList encUnary l).length ≤ (encLadderBranchIn p).length →
            ∀ x ∈ l, x ≤ (encLadderBranchIn p).length := fun l hl x hx => by
          have := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
            l x hx
          simp only [encUnary_apply, List.length_replicate] at this; omega
        have huB : ∀ x ∈ p.2.1.1.1, x ≤ (encLadderBranchIn p).length :=
          hL _ (by simp only [encLadderBranchIn, length_encPair]; omega)
        have hvB : ∀ x ∈ p.2.1.1.2, x ≤ (encLadderBranchIn p).length :=
          hL _ (by simp only [encLadderBranchIn, length_encPair]; omega)
        have hgetU : ∀ k, p.2.1.1.1.getD k 0 ≤ (encLadderBranchIn p).length := fun k => by
          rcases getD_mem_or_default p.2.1.1.1 k 0 with hm | hm
          · exact huB _ hm
          · rw [hm]; exact Nat.zero_le _
        have hgetV : ∀ k, p.2.1.1.2.getD k 0 ≤ (encLadderBranchIn p).length := fun k => by
          rcases getD_mem_or_default p.2.1.1.2 k 0 with hm | hm
          · exact hvB _ hm
          · rw [hm]; exact Nat.zero_le _
        have htFin_inv : ∀ (ks : List ℕ) (tbl : List (Option (List (ℕ × ℕ)))) (M : ℕ),
            (∀ o ∈ tbl, ∀ F, o = some F → F.length ≤ M) →
            (∀ o ∈ tbl, ∀ F, o = some F →
              ∀ e ∈ F, e.1 ≤ (encLadderBranchIn p).length ∧ e.2 ≤ (encLadderBranchIn p).length) →
            let r := ks.foldl
              (ladderDPStepTable p.1.1 p.1.2.1 p.1.2.2 p.2.1.2 p.2.1.1.1 p.2.1.1.2 p.2.2.2.2) tbl
            (∀ o ∈ r, ∀ F, o = some F → F.length ≤ M + 3 * ks.length) ∧
            (∀ o ∈ r, ∀ F, o = some F →
              ∀ e ∈ F, e.1 ≤ (encLadderBranchIn p).length ∧
                e.2 ≤ (encLadderBranchIn p).length) := by
          intro ks; induction ks with
          | nil => intro tbl M h1 h2; exact ⟨by simpa using h1, h2⟩
          | cons k rks ih =>
            intro tbl M h1 h2; simp only [List.foldl_cons, List.length_cons]
            have hb := ladderDPStepTable_bounds p.1.1 p.1.2.1 p.1.2.2 p.2.1.2 p.2.1.1.1 p.2.1.1.2
              p.2.2.2.2 k M (encLadderBranchIn p).length huB hvB tbl h1 h2
            have hr := ih _ (M + 3) hb.2.1 hb.2.2
            exact ⟨fun o ho F hF => (hr.1 o ho F hF).trans (by omega), hr.2⟩
        have hsub := subOfMask4_props
          (ladderEndLinksTable p.1.1 p.1.2.1 p.2.1.1.1 p.2.1.1.2) p.2.2.1
        have hulen : p.2.1.1.1.length ≤ (encLadderBranchIn p).length := by
          have h1' := SizedListEncoding.length_le (encA := encUnary)
            (encL := encList encUnary) p.2.1.1.1
          simp only [encLadderBranchIn, length_encPair]; omega
        set t0P : List (Option (List (ℕ × ℕ))) :=
          let u0 := p.2.1.1.1.getD 0 0; let v0 := p.2.1.1.2.getD 0 0
          let endList := subOfMask4 (ladderEndLinksTable p.1.1 p.1.2.1 p.2.1.1.1 p.2.1.1.2) p.2.2.1
          let fInit := if p.2.2.2.1 then (u0, v0) :: endList else endList
          let covU0 := p.2.2.2.1 || endList.any fun e => e.1 == u0 || e.2 == u0
          let covV0 := p.2.2.2.1 || endList.any fun e => e.1 == v0 || e.2 == v0
          (List.replicate 8 none).set (stateIdxNat covU0 covV0 p.2.2.2.1) (some fInit)
        have ht0_ok := htFin_inv (List.range (p.2.1.1.1.length - 1)) t0P 5
          (fun o ho F hF => by
            rcases mem_set_or ho with hm | rfl
            · rw [List.mem_replicate] at hm; rw [hm.2] at hF; cases hF
            · have hEq := Option.some.inj hF; rw [← hEq]; split_ifs <;> simp <;> omega)
          (fun o ho F hF e he => by
            rcases mem_set_or ho with hm | rfl
            · rw [List.mem_replicate] at hm; rw [hm.2] at hF; cases hF
            · have hEq := Option.some.inj hF; rw [← hEq] at he
              have hendB : ∀ e' ∈ subOfMask4 (ladderEndLinksTable p.1.1 p.1.2.1 p.2.1.1.1 p.2.1.1.2)
                  p.2.2.1, e'.1 ≤ (encLadderBranchIn p).length ∧
                  e'.2 ≤ (encLadderBranchIn p).length := fun e' he' => by
                have hcand := (List.mem_filter.mp (hsub.2 e' he')).1
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hcand
                rcases hcand with rfl | rfl | rfl | rfl <;>
                  first | exact ⟨hgetU _, hgetU _⟩ | exact ⟨hgetU _, hgetV _⟩ |
                    exact ⟨hgetV _, hgetU _⟩ | exact ⟨hgetV _, hgetV _⟩
              split_ifs at he
              · rcases List.mem_cons.mp he with rfl | hm
                · exact ⟨hgetU _, hgetV _⟩
                · exact hendB e hm
              · exact hendB e he)
        set tFinP := (List.range (p.2.1.1.1.length - 1)).foldl
          (ladderDPStepTable p.1.1 p.1.2.1 p.1.2.2 p.2.1.2 p.2.1.1.1 p.2.1.1.2 p.2.2.2.2) t0P
        dsimp only
        by_cases hcond : ((!(tabDeg p.1.1 (p.2.1.1.1.getD (p.2.1.1.1.length - 1) 0) == 3 &&
              !(p.2.1.2.contains (p.2.1.1.1.getD (p.2.1.1.1.length - 1) 0))) || st.1 ||
            (p.2.2.2.2 || (subOfMask4 (ladderEndLinksTable p.1.1 p.1.2.1 p.2.1.1.1 p.2.1.1.2)
              p.2.2.1).any fun e =>
              e.1 == p.2.1.1.1.getD (p.2.1.1.1.length - 1) 0 ||
              e.2 == p.2.1.1.1.getD (p.2.1.1.1.length - 1) 0)) &&
            (!(tabDeg p.1.1 (p.2.1.1.2.getD (p.2.1.1.2.length - 1) 0) == 3 &&
              !(p.2.1.2.contains (p.2.1.1.2.getD (p.2.1.1.2.length - 1) 0))) || st.2 ||
            (p.2.2.2.2 || (subOfMask4 (ladderEndLinksTable p.1.1 p.1.2.1 p.2.1.1.1 p.2.1.1.2)
              p.2.2.1).any fun e =>
              e.1 == p.2.1.1.2.getD (p.2.1.1.2.length - 1) 0 ||
              e.2 == p.2.1.1.2.getD (p.2.1.1.2.length - 1) 0))) = true
        · simp only [hcond, ↓reduceIte]
          change ∀ F, betterOptCoverTable p.1.2.2 acc
            (tFinP.getD (stateIdxNat st.1 st.2 p.2.2.2.2) none) = some F → _
          simp only [betterOptCoverTable_apply]
          cases acc with
          | none =>
            intro F hF; simp only [Option.elim_none] at hF
            rcases getD_mem_or_default tFinP (stateIdxNat st.1 st.2 p.2.2.2.2) none with hm | hm
            · refine ⟨(ht0_ok.1 _ hm F hF).trans (by rw [List.length_range]; omega),
                ht0_ok.2 _ hm F hF⟩
            · rw [hm] at hF; cases hF
          | some F1 =>
            cases hcur : tFinP.getD (stateIdxNat st.1 st.2 p.2.2.2.2) none with
            | none =>
              intro F hF; simp only [Option.elim_some, Option.elim_none] at hF
              cases Option.some.inj hF; exact hacc F1 rfl
            | some F2 =>
              simp only [Option.elim_some]; split_ifs <;> intro F hF <;> cases Option.some.inj hF
              · exact hacc F1 rfl
              · rcases getD_mem_or_default tFinP (stateIdxNat st.1 st.2 p.2.2.2.2) none with hm | hm
                · refine ⟨(ht0_ok.1 _ hm F2 hcur).trans (by rw [List.length_range]; omega),
                    ht0_ok.2 _ hm F2 hcur⟩
                · rw [hm] at hcur; cases hcur
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact hacc)
      (size := fun p =>
        let L := (encLadderBranchIn p).length
        (5 + 3 * L) * (2 * (3 * L + 1) + 1) + 2)
      (by
        refine PolyBounded.of_forall_le 100 2 fun p => ?_
        set L := (encLadderBranchIn p).length
        have : (L + 1) ^ 2 = L ^ 2 + 2 * L + 1 := by ring
        have : (5 + 3 * L) * (2 * (3 * L + 1) + 1) + 2 = 18 * L ^ 2 + 39 * L + 17 := by ring
        nlinarith)
      (fun p _ acc _ hacc =>
        length_encOption_edgeList_le acc (5 + 3 * (encLadderBranchIn p).length)
          (encLadderBranchIn p).length
          (fun F hF => (hacc F hF).1) (fun F hF => (hacc F hF).2))).1
  have hbad := bool_or.comp
    ((bool_and.comp (hb0.prod
        (bool_not.comp (computableInPolyTime_tabLink hadj hlinks hu0 hv0)))).prod
     (bool_and.comp (hblast.prod
        (bool_not.comp (computableInPolyTime_tabLink hadj hlinks hur hvr)))))
  exact polyEqLV
    (ComputableInPolyTime.ite hbad (const (encOut := encOption encEdgeList) none)
      (ComputableInPolyTime.ite (bool_not.comp hcloseOk)
        (const (encOut := encOption encEdgeList) none) hfinFold))
    fun _ => rfl

private lemma ladderDPBranchTable_bounds (adj links : List (List Bool)) (cost : List (List ℕ))
    (u v S : List ℕ) (endMask : ℕ) (b0 blast : Bool) (B : ℕ)
    (huB : ∀ x ∈ u, x ≤ B) (hvB : ∀ x ∈ v, x ≤ B) :
    ∀ F, ladderDPBranchTable adj links cost u v S endMask b0 blast = some F →
      F.length ≤ 5 + 3 * u.length ∧ ∀ e ∈ F, e.1 ≤ B ∧ e.2 ≤ B := by
  intro F hF
  unfold ladderDPBranchTable at hF; dsimp only at hF
  by_cases hbad : ((b0 && !(tabLink adj links (u.getD 0 0) (v.getD 0 0))) ||
      (blast && !(tabLink adj links (u.getD (u.length - 1) 0) (v.getD (v.length - 1) 0)))) = true
  · simp only [hbad, ↓reduceIte] at hF; cases hF
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hF
    set fInit0 := if b0 then (u.getD 0 0, v.getD 0 0) ::
      subOfMask4 (ladderEndLinksTable adj links u v) endMask
      else subOfMask4 (ladderEndLinksTable adj links u v) endMask
    set fClose0 := if blast then (u.getD (u.length - 1) 0, v.getD (v.length - 1) 0) :: fInit0
      else fInit0
    set ends40 := [u.getD 0 0, v.getD 0 0, u.getD (u.length - 1) 0, v.getD (v.length - 1) 0]
    by_cases hcl : (!(ends40.all fun a => ends40.all fun b => ends40.all fun c' =>
        ends40.all fun d =>
          if decide (a ≠ b) && decide (a ≠ c') && decide (a ≠ d) &&
             decide (b ≠ c') && decide (b ≠ d) && decide (c' ≠ d) &&
             cAdj adj a b && cAdj adj b c' && cAdj adj c' d && cAdj adj d a then
            edgeInListBool fClose0 a b || edgeInListBool fClose0 b c' ||
              edgeInListBool fClose0 c' d || edgeInListBool fClose0 d a
          else true)) = true
    · simp only [hcl, ↓reduceIte] at hF; cases hF
    · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hF
      have hgetU : ∀ k, u.getD k 0 ≤ B := fun k => by
        rcases getD_mem_or_default u k 0 with hm | hm
        · exact huB _ hm
        · rw [hm]; exact Nat.zero_le _
      have hgetV : ∀ k, v.getD k 0 ≤ B := fun k => by
        rcases getD_mem_or_default v k 0 with hm | hm
        · exact hvB _ hm
        · rw [hm]; exact Nat.zero_le _
      have hsub := subOfMask4_props (ladderEndLinksTable adj links u v) endMask
      have htFin_inv : ∀ (ks : List ℕ) (tbl : List (Option (List (ℕ × ℕ)))) (M : ℕ),
          (∀ o ∈ tbl, ∀ G, o = some G → G.length ≤ M) →
          (∀ o ∈ tbl, ∀ G, o = some G → ∀ e ∈ G, e.1 ≤ B ∧ e.2 ≤ B) →
          let r := ks.foldl (ladderDPStepTable adj links cost S u v blast) tbl
          (∀ o ∈ r, ∀ G, o = some G → G.length ≤ M + 3 * ks.length) ∧
          (∀ o ∈ r, ∀ G, o = some G → ∀ e ∈ G, e.1 ≤ B ∧ e.2 ≤ B) := by
        intro ks; induction ks with
        | nil => intro tbl M h1 h2; exact ⟨by simpa using h1, h2⟩
        | cons k rks ih =>
          intro tbl M h1 h2; simp only [List.foldl_cons, List.length_cons]
          have hb := ladderDPStepTable_bounds adj links cost S u v blast k M B huB hvB tbl h1 h2
          have hr := ih _ (M + 3) hb.2.1 hb.2.2
          exact ⟨fun o ho G hG => (hr.1 o ho G hG).trans (by omega), hr.2⟩
      set t0B : List (Option (List (ℕ × ℕ))) :=
        let u0 := u.getD 0 0; let v0 := v.getD 0 0
        let endList := subOfMask4 (ladderEndLinksTable adj links u v) endMask
        let fInit := if b0 then (u0, v0) :: endList else endList
        let covU0 := b0 || endList.any fun e => e.1 == u0 || e.2 == u0
        let covV0 := b0 || endList.any fun e => e.1 == v0 || e.2 == v0
        (List.replicate 8 none).set (stateIdxNat covU0 covV0 b0) (some fInit)
      have htFin_ok := htFin_inv (List.range (u.length - 1)) t0B 5
        (fun o ho G hG => by
          rcases mem_set_or ho with hm | rfl
          · rw [List.mem_replicate] at hm; rw [hm.2] at hG; cases hG
          · have hEq := Option.some.inj hG; rw [← hEq]; split_ifs <;> simp <;> omega)
        (fun o ho G hG e he => by
          rcases mem_set_or ho with hm | rfl
          · rw [List.mem_replicate] at hm; rw [hm.2] at hG; cases hG
          · have hEq := Option.some.inj hG; rw [← hEq] at he
            have hendB : ∀ e' ∈ subOfMask4 (ladderEndLinksTable adj links u v) endMask,
                e'.1 ≤ B ∧ e'.2 ≤ B := fun e' he' => by
              have hcand := (List.mem_filter.mp (hsub.2 e' he')).1
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hcand
              rcases hcand with rfl | rfl | rfl | rfl <;>
                first | exact ⟨hgetU _, hgetU _⟩ | exact ⟨hgetU _, hgetV _⟩ |
                  exact ⟨hgetV _, hgetU _⟩ | exact ⟨hgetV _, hgetV _⟩
            split_ifs at he
            · rcases List.mem_cons.mp he with rfl | hm
              · exact ⟨hgetU _, hgetV _⟩
              · exact hendB e hm
            · exact hendB e he)
      set tFinB := (List.range (u.length - 1)).foldl
        (ladderDPStepTable adj links cost S u v blast) t0B
      have hfold_ok : ∀ (bs : List (Bool × Bool)) (acc : Option (List (ℕ × ℕ))),
          (∀ G, acc = some G → G.length ≤ 5 + 3 * u.length ∧ ∀ e ∈ G, e.1 ≤ B ∧ e.2 ≤ B) →
          ∀ G, bs.foldl (fun a st =>
            let ur := u.getD (u.length - 1) 0; let vr := v.getD (v.length - 1) 0
            let endList := subOfMask4 (ladderEndLinksTable adj links u v) endMask
            let endCovU := blast || endList.any fun e => e.1 == ur || e.2 == ur
            let endCovV := blast || endList.any fun e => e.1 == vr || e.2 == vr
            let needUr := (tabDeg adj ur == 3) && !(S.contains ur)
            let needVr := (tabDeg adj vr == 3) && !(S.contains vr)
            if (!needUr || st.1 || endCovU) && (!needVr || st.2 || endCovV) then
              betterOptCoverTable cost a (tFinB.getD (stateIdxNat st.1 st.2 blast) none)
            else a) acc = some G →
          G.length ≤ 5 + 3 * u.length ∧ ∀ e ∈ G, e.1 ≤ B ∧ e.2 ≤ B := by
        intro bs; induction bs with
        | nil => intro acc hacc G hG; exact hacc G hG
        | cons st rbs ih =>
          intro acc hacc G hG; simp only [List.foldl_cons] at hG
          refine ih _ (fun H hH => ?_) G hG
          by_cases hcond : ((!(tabDeg adj (u.getD (u.length - 1) 0) == 3 &&
                !(S.contains (u.getD (u.length - 1) 0))) || st.1 ||
              (blast || (subOfMask4 (ladderEndLinksTable adj links u v) endMask).any fun e =>
                e.1 == u.getD (u.length - 1) 0 || e.2 == u.getD (u.length - 1) 0)) &&
              (!(tabDeg adj (v.getD (v.length - 1) 0) == 3 &&
                !(S.contains (v.getD (v.length - 1) 0))) || st.2 ||
              (blast || (subOfMask4 (ladderEndLinksTable adj links u v) endMask).any fun e =>
                e.1 == v.getD (v.length - 1) 0 || e.2 == v.getD (v.length - 1) 0))) = true
          · simp only [hcond, ↓reduceIte] at hH
            simp only [betterOptCoverTable_apply] at hH
            cases acc with
            | none =>
              simp only [Option.elim_none] at hH
              rcases getD_mem_or_default tFinB (stateIdxNat st.1 st.2 blast) none with hm | hm
              · exact ⟨(htFin_ok.1 _ hm H hH).trans (by rw [List.length_range]; omega),
                  htFin_ok.2 _ hm H hH⟩
              · rw [hm] at hH; cases hH
            | some F1 =>
              cases hcur : tFinB.getD (stateIdxNat st.1 st.2 blast) none with
              | none =>
                rw [hcur] at hH; simp only [Option.elim_some, Option.elim_none] at hH
                have hEq := Option.some.inj hH; rw [← hEq]; exact hacc F1 rfl
              | some F2 =>
                rw [hcur] at hH; simp only [Option.elim_some] at hH
                split_ifs at hH
                · have hEq := Option.some.inj hH; rw [← hEq]; exact hacc F1 rfl
                · have hEq := Option.some.inj hH; rw [← hEq]
                  rcases getD_mem_or_default tFinB (stateIdxNat st.1 st.2 blast) none with hm | hm
                  · exact ⟨(htFin_ok.1 _ hm F2 hcur).trans (by rw [List.length_range]; omega),
                      htFin_ok.2 _ hm F2 hcur⟩
                  · rw [hm] at hcur; cases hcur
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hH; exact hacc H hH
      exact hfold_ok allBools2T none (fun _ h => by cases h) F hF

private lemma computableInPolyTime_optLocalCoverLadderTable :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool) × List (List ℕ)) ×
          ((List ℕ × List ℕ) × List ℕ) =>
        optLocalCoverLadderTable p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair encObs4Table
        (encPair (encPair (encList encUnary) (encList encUnary)) (encList encUnary)))
      (encOption encEdgeList) := by
  let encUVS := encPair (encPair (encList encUnary) (encList encUnary)) (encList encUnary)
  let encIn := encPair encObs4Table encUVS
  let encBr := encPair encUnary (encPair encBool encBool)
  have hstep : ComputableInPolyTime
      (fun q : (((List (List Bool) × List (List Bool) × List (List ℕ)) ×
          ((List ℕ × List ℕ) × List ℕ)) × Option (List (ℕ × ℕ))) × (ℕ × Bool × Bool) =>
        betterOptCoverTable q.1.1.1.2.2 q.1.2
          (ladderDPBranchTable q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2 q.1.1.2.1.1 q.1.1.2.1.2
            q.1.1.2.2 q.2.1 q.2.2.1 q.2.2.2))
      (encPair (encPair encIn (encOption encEdgeList)) encBr) (encOption encEdgeList) := by
    have hP := (fst encIn (encOption encEdgeList)).comp
      (fst (encPair encIn (encOption encEdgeList)) encBr)
    have hacc := (snd encIn (encOption encEdgeList)).comp
      (fst (encPair encIn (encOption encEdgeList)) encBr)
    have hbr := snd (encPair encIn (encOption encEdgeList)) encBr
    have hobs := (fst encObs4Table encUVS).comp hP
    have hcost := (snd encAdjTable encNatTable).comp
      ((snd encAdjTable (encPair encAdjTable encNatTable)).comp hobs)
    have huvs := (snd encObs4Table encUVS).comp hP
    have hval := computableInPolyTime_ladderDPBranchTable.comp (hobs.prod (huvs.prod hbr))
    exact computableInPolyTime_betterOptCoverTable.comp (hcost.prod (hacc.prod hval))
  exact (foldlWith_spec (encIn := encIn) (encP := encIn) (encA := encBr)
    (encB := encOption encEdgeList) (encL := encList encBr)
    (par := id) (list := fun _ => allLadderBranchesT) (init := fun _ => none)
    (step := fun p acc br =>
      betterOptCoverTable p.1.2.2 acc
        (ladderDPBranchTable p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2 br.1 br.2.1 br.2.2))
    id' (const (encOut := encList encBr) allLadderBranchesT)
    (const (encOut := encOption encEdgeList) none) hstep
    (fun p _ acc => ∀ F, acc = some F →
      F.length ≤ 5 + 3 * (encIn p).length ∧
      ∀ e ∈ F, e.1 ≤ (encIn p).length ∧ e.2 ≤ (encIn p).length)
    (fun _ _ h => by cases h)
    (fun p _ acc br _ hacc => by
      have hL : ∀ (l : List ℕ), (encList encUnary l).length ≤ (encIn p).length →
          ∀ x ∈ l, x ≤ (encIn p).length := fun l hl x hx => by
        have := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
          l x hx
        simp only [encUnary_apply, List.length_replicate] at this; omega
      have huB : ∀ x ∈ p.2.1.1, x ≤ (encIn p).length :=
        hL _ (by simp only [encIn, encUVS, length_encPair]; omega)
      have hvB : ∀ x ∈ p.2.1.2, x ≤ (encIn p).length :=
        hL _ (by simp only [encIn, encUVS, length_encPair]; omega)
      have hulen : p.2.1.1.length ≤ (encIn p).length := by
        have h1 := SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary)
          p.2.1.1
        simp only [encIn, encUVS, length_encPair]; omega
      simp only [betterOptCoverTable_apply]
      cases acc with
      | none =>
        intro F hF
        have hbd := ladderDPBranchTable_bounds p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2
          br.1 br.2.1 br.2.2 (encIn p).length huB hvB F hF
        exact ⟨hbd.1.trans (by omega), hbd.2⟩
      | some F1 =>
        dsimp only [id_eq]
        cases hcur : ladderDPBranchTable p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2
            br.1 br.2.1 br.2.2 with
        | none =>
          intro F hF; simp only [Option.elim_some, Option.elim_none] at hF
          have hEq := Option.some.inj hF; rw [← hEq]; exact hacc F1 rfl
        | some F2 =>
          simp only [Option.elim_some]; split_ifs <;> intro F hF
          · have hEq := Option.some.inj hF; rw [← hEq]; exact hacc F1 rfl
          · have hEq := Option.some.inj hF; rw [← hEq]
            have hbd := ladderDPBranchTable_bounds p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2
              br.1 br.2.1 br.2.2 (encIn p).length huB hvB F2 hcur
            exact ⟨hbd.1.trans (by omega), hbd.2⟩)
    (size := fun p =>
      let L := (encIn p).length
      (5 + 3 * L) * (2 * (3 * L + 1) + 1) + 2)
    (by
      refine PolyBounded.of_forall_le 100 2 fun p => ?_
      set L := (encIn p).length
      have : (L + 1) ^ 2 = L ^ 2 + 2 * L + 1 := by ring
      have : (5 + 3 * L) * (2 * (3 * L + 1) + 1) + 2 = 18 * L ^ 2 + 39 * L + 17 := by ring
      nlinarith)
    (fun p _ acc _ hacc =>
      length_encOption_edgeList_le acc (5 + 3 * (encIn p).length) (encIn p).length
        (fun F hF => (hacc F hF).1) (fun F hF => (hacc F hF).2))).1

/-- `optLocalCoverTable` is computable in polynomial time. -/
theorem computableInPolyTime_optLocalCoverTable :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool) × List (List ℕ)) × TabComp × List ℕ =>
        optLocalCoverTable p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair encObs4Table (encPair encTabComp (encList encUnary))) (encOption encEdgeList) := by
  let encCS := encPair encTabComp (encList encUnary)
  let encIn := encPair encObs4Table encCS
  have hobs := fst encObs4Table encCS
  have hc := (fst encTabComp (encList encUnary)).comp (snd encObs4Table encCS)
  have hS := (snd encTabComp (encList encUnary)).comp (snd encObs4Table encCS)
  have hisHex := (fst encBool (encPair (encList encUnary) (encList encUnary))).comp hc
  have huv := (snd encBool (encPair (encList encUnary) (encList encUnary))).comp hc
  have hu := (fst (encList encUnary) (encList encUnary)).comp huv
  have hv := (snd (encList encUnary) (encList encUnary)).comp huv
  have hcond := bool_and.comp
    ((bool_and.comp ((bool_not.comp hisHex).prod
        (unary_le' (const 5) ((length_list encUnary).comp hu)))).prod
      (unary_beq ((length_list encUnary).comp hv) ((length_list encUnary).comp hu)))
  have hlad := computableInPolyTime_optLocalCoverLadderTable.comp (hobs.prod (huv.prod hS))
  exact ComputableInPolyTime.ite hcond hlad computableInPolyTime_optLocalCoverSmallTable

/-- `optLocalCostTable` is computable in polynomial time. -/
theorem computableInPolyTime_optLocalCostTable :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool) × List (List ℕ)) × TabComp × List ℕ =>
        optLocalCostTable p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair encObs4Table (encPair encTabComp (encList encUnary))) (encOption encIntBin) := by
  let encCS := encPair encTabComp (encList encUnary)
  let encIn := encPair encObs4Table encCS
  have hcost := (snd encAdjTable encNatTable).comp
    ((snd encAdjTable (encPair encAdjTable encNatTable)).comp (fst encObs4Table encCS))
  have hbody := (optionSome encIntBin).comp
    (intBin_natCast.comp
      (computableInPolyTime_coverListCostTable.comp
        ((hcost.comp (fst encIn encEdgeList)).prod (snd encIn encEdgeList))))
  have hres := optionElimWithInput
    (body := fun (p : (List (List Bool) × List (List Bool) × List (List ℕ)) × TabComp × List ℕ)
        (F : List (ℕ × ℕ)) => some (coverListCostTable p.1.2.2 F : ℤ))
    computableInPolyTime_optLocalCoverTable
    (const (encOut := encOption encIntBin) none) hbody
  have hEq : (fun p : (List (List Bool) × List (List Bool) × List (List ℕ)) × TabComp × List ℕ =>
      (optLocalCoverTable p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2).elim none fun F =>
        some (coverListCostTable p.1.2.2 F : ℤ)) =
      fun p => optLocalCostTable p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2 := by
    funext p; unfold optLocalCostTable
    cases optLocalCoverTable p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2 <;> rfl
  exact Eq.subst
    (motive := fun f => ComputableInPolyTime f encIn (encOption encIntBin)) hEq hres


/-! ### Semantic Characterization Lemmas -/

theorem ladderTransOkTable_apply (adj links : List (List Bool)) (S u v : List ℕ) (blast : Bool)
    (i : ℕ) (covU covV hasRung pTop pBot pRung : Bool) :
    ladderTransOkTable adj links S u v blast i covU covV hasRung pTop pBot pRung =
    let ui := u.getD i 0; let vi := v.getD i 0
    let ui1 := u.getD (i + 1) 0; let vi1 := v.getD (i + 1) 0
    let needU := (tabDeg adj ui == 3) && !(S.contains ui)
    let needV := (tabDeg adj vi == 3) && !(S.contains vi)
    let isLast := (i + 1 == u.length - 1)
    (!pTop || tabLink adj links ui ui1) && (!pBot || tabLink adj links vi vi1) &&
      (!pRung || tabLink adj links ui1 vi1) && (!isLast || (pRung == blast)) &&
      (!needU || covU || pTop) && (!needV || covV || pBot) &&
      (hasRung || pTop || pBot || pRung)
 :=
  rfl

theorem ladderDPStepOneTable_apply (adj links : List (List Bool)) (cost : List (List ℕ))
    (S u v : List ℕ) (blast : Bool) (i : ℕ) (tbl acc : List (Option (List (ℕ × ℕ))))
    (tr : (Bool × Bool × Bool) × (Bool × Bool × Bool)) :
    ladderDPStepOneTable adj links cost S u v blast i tbl acc tr =
    let covU := tr.1.1; let covV := tr.1.2.1; let hasRung := tr.1.2.2
    let pTop := tr.2.1; let pBot := tr.2.2.1; let pRung := tr.2.2.2
    let ui := u.getD i 0; let vi := v.getD i 0
    let ui1 := u.getD (i + 1) 0; let vi1 := v.getD (i + 1) 0
    (tbl.getD (stateIdxNat covU covV hasRung) none).elim acc fun fPrev =>
      if ladderTransOkTable adj links S u v blast i covU covV hasRung pTop pBot pRung then
        let f1 := if pTop then (ui, ui1) :: fPrev else fPrev
        let f2 := if pBot then (vi, vi1) :: f1 else f1
        let f3 := if pRung then (ui1, vi1) :: f2 else f2
        let idx' := stateIdxNat (pTop || pRung) (pBot || pRung) pRung
        acc.set idx' (betterOptCoverTable cost (acc.getD idx' none) (some f3))
      else acc
 :=
  rfl

theorem ladderDPStepTable_apply (adj links : List (List Bool)) (cost : List (List ℕ))
    (S u v : List ℕ) (blast : Bool) (tbl : List (Option (List (ℕ × ℕ)))) (i : ℕ) :
    ladderDPStepTable adj links cost S u v blast tbl i =
    allTransT.foldl (ladderDPStepOneTable adj links cost S u v blast i tbl) (List.replicate 8 none)
 :=
  rfl

theorem ladderDPBranchTable_apply (adj links : List (List Bool)) (cost : List (List ℕ))
    (u v S : List ℕ) (endMask : ℕ) (b0 blast : Bool) :
    ladderDPBranchTable adj links cost u v S endMask b0 blast =
    let u0 := u.getD 0 0; let v0 := v.getD 0 0
    let ur := u.getD (u.length - 1) 0; let vr := v.getD (v.length - 1) 0
    if (b0 && !(tabLink adj links u0 v0)) || (blast && !(tabLink adj links ur vr)) then none
    else
      let endList := subOfMask4 (ladderEndLinksTable adj links u v) endMask
      let fInit := if b0 then (u0, v0) :: endList else endList
      let fClose := if blast then (ur, vr) :: fInit else fInit
      let ends4 := [u0, v0, ur, vr]
      let closeOk := ends4.all fun a => ends4.all fun b => ends4.all fun c' => ends4.all fun d =>
        if decide (a ≠ b) && decide (a ≠ c') && decide (a ≠ d) &&
           decide (b ≠ c') && decide (b ≠ d) && decide (c' ≠ d) &&
           cAdj adj a b && cAdj adj b c' && cAdj adj c' d && cAdj adj d a then
          edgeInListBool fClose a b || edgeInListBool fClose b c' ||
            edgeInListBool fClose c' d || edgeInListBool fClose d a
        else true
      if !closeOk then none
      else
        let covU0 := b0 || endList.any fun e => e.1 == u0 || e.2 == u0
        let covV0 := b0 || endList.any fun e => e.1 == v0 || e.2 == v0
        let endCovU := blast || endList.any fun e => e.1 == ur || e.2 == ur
        let endCovV := blast || endList.any fun e => e.1 == vr || e.2 == vr
        let t0 := (List.replicate 8 none).set (stateIdxNat covU0 covV0 b0) (some fInit)
        let tFin := (List.range (u.length - 1)).foldl
          (ladderDPStepTable adj links cost S u v blast) t0
        let needUr := (tabDeg adj ur == 3) && !(S.contains ur)
        let needVr := (tabDeg adj vr == 3) && !(S.contains vr)
        allBools2T.foldl (fun acc st =>
          if (!needUr || st.1 || endCovU) && (!needVr || st.2 || endCovV) then
            betterOptCoverTable cost acc (tFin.getD (stateIdxNat st.1 st.2 blast) none)
          else acc) none
 :=
  rfl

theorem optLocalCoverTable_apply (adj links : List (List Bool)) (cost : List (List ℕ))
    (c : TabComp) (S : List ℕ) :
    optLocalCoverTable adj links cost c S =
    if !c.1 && decide (5 ≤ c.2.1.length) && (c.2.2.length == c.2.1.length) then
      optLocalCoverLadderTable adj links cost c.2.1 c.2.2 S
    else
      optLocalCoverSmallTable adj links cost c S
 :=
  rfl

theorem optLocalCostTable_apply (adj links : List (List Bool)) (cost : List (List ℕ))
    (c : TabComp) (S : List ℕ) :
    optLocalCostTable adj links cost c S =
    (optLocalCoverTable adj links cost c S).map fun F => (coverListCostTable cost F : ℤ)
 :=
  rfl

end Papers.arxiv_2311_17010
