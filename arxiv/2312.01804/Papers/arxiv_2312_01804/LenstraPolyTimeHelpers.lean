module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01804.LenstraPolyTimeLLL
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Certificates for Lenstra Solver Subroutines

This module proves `ComputableInPolyTime` certificates for the Lenstra solver helper routines
(`checkIntPoint`, `checkRatPoint`, `incrTuplesClamped`, `solveRowSubset`, `enumVertices`,
`simplexMatList`, `findMaxSimplex`, `ratMatMulVec`, `clearRowDenClamped`, `commonDenClamped`,
`substituteSlice`, `solveOneVar`).
-/

namespace Papers.arxiv_2312_01804

public section

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Point Checkers and Tuple Enumeration -/

section PointCheckAndTuples

attribute [local irreducible] encRat encIntBin encNat encUnary encList encPair encOption encBool
  encIntLinearSystem

/-- `checkIntPoint` is computable in polynomial time. -/
theorem computableInPolyTime_checkIntPoint :
    ComputableInPolyTime (fun p : IntLinearSystem × List ℤ => checkIntPoint p.1 p.2)
      (encPair encIntLinearSystem (encList encIntBin)) encBool := by
  let encRow := encPair (encList encIntBin) encIntBin
  let encP := encPair encIntLinearSystem (encList encIntBin)
  let encQ := encPair encP encRow
  have hrowOk : ComputableInPolyTime
      (fun q : (IntLinearSystem × List ℤ) × (List ℤ × ℤ) =>
        decide ((List.range q.1.1.numVars).foldl (fun acc j =>
          acc + q.2.1.getD j 0 * q.1.2.getD j 0) 0 ≤ q.2.2))
      encQ encBool := by
    have hsum := computableInPolyTime_intSumRange
      (computableInPolyTime_intLinearSystem_numVars.comp
        ((fst encIntLinearSystem (encList encIntBin)).comp (fst encP encRow)))
      (intBin_mul'
        (listGetDWithInput
          ((fst (encList encIntBin) encIntBin).comp ((snd encP encRow).comp (fst encQ encUnary)))
          (snd encQ encUnary) 0)
        (listGetDWithInput
          ((snd encIntLinearSystem (encList encIntBin)).comp
            ((fst encP encRow).comp (fst encQ encUnary)))
          (snd encQ encUnary) 0))
    exact intBin_le' hsum ((snd (encList encIntBin) encIntBin).comp (snd encP encRow))
  exact (allWith hrowOk id'
    (computableInPolyTime_intLinearSystem_rows.comp (fst encIntLinearSystem _))).of_enc_eq fun p =>
    congrArg encBool rfl

/-- `checkRatPoint` is computable in polynomial time. -/
theorem computableInPolyTime_checkRatPoint :
    ComputableInPolyTime (fun p : IntLinearSystem × List ℚ => checkRatPoint p.1 p.2)
      (encPair encIntLinearSystem (encList encRat)) encBool := by
  let encRow := encPair (encList encIntBin) encIntBin
  let encP := encPair encIntLinearSystem (encList encRat)
  let encQ := encPair encP encRow
  have hrowOk : ComputableInPolyTime
      (fun q : (IntLinearSystem × List ℚ) × (List ℤ × ℤ) =>
        decide ((List.range q.1.1.numVars).foldl (fun acc j =>
          acc + (q.2.1.getD j 0 : ℚ) * q.1.2.getD j 0) 0 ≤ (q.2.2 : ℚ)))
      encQ encBool := by
    have hsum := computableInPolyTime_ratSumRange
      (computableInPolyTime_intLinearSystem_numVars.comp
        ((fst encIntLinearSystem (encList encRat)).comp (fst encP encRow)))
      (rat_mul'
        (rat_intCast.comp (listGetDWithInput
          ((fst (encList encIntBin) encIntBin).comp ((snd encP encRow).comp (fst encQ encUnary)))
          (snd encQ encUnary) 0))
        (listGetDWithInput
          ((snd encIntLinearSystem (encList encRat)).comp
            ((fst encP encRow).comp (fst encQ encUnary)))
          (snd encQ encUnary) 0))
    exact rat_le' hsum (rat_intCast.comp
      ((snd (encList encIntBin) encIntBin).comp (snd encP encRow)))
  exact (allWith hrowOk id'
    (computableInPolyTime_intLinearSystem_rows.comp (fst encIntLinearSystem _))).of_enc_eq fun p =>
    congrArg encBool rfl

/-- `incrTuplesStep` is computable in polynomial time. -/
theorem computableInPolyTime_incrTuplesStep :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List ℕ)) × ℕ => incrTuplesStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encList (encList encUnary))) encUnary)
      (encList (encList encUnary)) := by
  let encL := encList encUnary
  let encLL := encList encL
  let encP := encPair (encPair (encPair encUnary encUnary) encLL) encUnary
  have hcap : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (List ℕ)) × ℕ => p.1.1.1)
      encP encUnary := (fst encUnary encUnary).comp ((fst _ encLL).comp (fst _ encUnary))
  have hm : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (List ℕ)) × ℕ => p.1.1.2)
      encP encUnary := (snd encUnary encUnary).comp ((fst _ encLL).comp (fst _ encUnary))
  have hacc : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (List ℕ)) × ℕ => p.1.2)
      encP encLL := (snd _ encLL).comp (fst _ encUnary)
  have hext : ComputableInPolyTime
      (fun q : ℕ × List ℕ =>
        let lo := match q.2.getLast? with
          | none => 0
          | some last => last + 1
        ((List.range q.1).filter fun x => decide (lo ≤ x)).map fun x => q.2 ++ [x])
      (encPair encUnary encL) encLL := by
    let encQ := encPair encUnary encL
    have hlast : ComputableInPolyTime (fun q : ℕ × List ℕ => q.2.getLast?)
        encQ (encOption encUnary) :=
      ((head? encUnary).comp ((listReverse encUnary).comp (snd encUnary encL))).of_enc_eq fun q =>
        congrArg (encOption encUnary) (by simp [List.head?_reverse])
    have hlo : ComputableInPolyTime
        (fun q : ℕ × List ℕ => match q.2.getLast? with | none => 0 | some last => last + 1)
        encQ encUnary :=
      (optionElimWith hlast (const 0) (unary_add' (snd encQ encUnary) (const 1))).of_enc_eq fun q =>
        congrArg encUnary (by cases q.2.getLast? <;> rfl)
    have hfilt := filterWith (unary_le' (fst encUnary encUnary) (snd encUnary encUnary))
      hlo (range.comp (fst encUnary encL))
    exact mapWith
      ((listAppend encUnary).comp ((fst encL encUnary).prod
        ((cons encUnary).comp ((snd encL encUnary).prod (const [])))))
      (snd encUnary encL) hfilt
  exact (listTakeWithInput (flatMapWith hext hm hacc) hcap).of_enc_eq fun p =>
    congrArg encLL rfl

end PointCheckAndTuples

/-- `incrTuplesClamped` is computable in polynomial time. -/
theorem computableInPolyTime_incrTuplesClamped :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => incrTuplesClamped p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList (encList encUnary)) := by
  let encP := encPair (encPair encUnary encUnary) encUnary
  have hcap : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encP encUnary :=
    (fst encUnary encUnary).comp (fst _ encUnary)
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encP encUnary :=
    (snd encUnary encUnary).comp (fst _ encUnary)
  have hp : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encP encUnary := snd _ encUnary
  let sz (p : (ℕ × ℕ) × ℕ) : ℕ :=
    (p.1.1 + 1) * (2 * (p.2 * (2 * p.1.2 + 1)) + 1)
  have hsz_pb : PolyBounded (fun p => (encP p).length) sz := by
    have h : ComputableInPolyTime sz encP encUnary :=
      unary_mul' (unary_add' hcap (const 1))
        (unary_add' (unary_mul' (const 2)
          (unary_mul' hp (unary_add' (unary_mul' (const 2) hm) (const 1)))) (const 1))
    exact h.polyBounded
  refine ((foldlWith_spec (encA := encUnary) (encB := encList (encList encUnary))
    (encL := encList encUnary) (encP := encPair encUnary encUnary)
    (par := Prod.fst) (list := fun p => List.range p.2) (init := fun _ => [[]])
    (step := fun par acc idx => incrTuplesStep par.1 par.2 acc idx)
    (fst _ encUnary) (range.comp hp) (const [[]]) computableInPolyTime_incrTuplesStep
    (fun p consumed acc =>
      acc.length ≤ p.1.1 + 1 ∧
      ∀ s ∈ acc, s.length ≤ consumed.length ∧ ∀ x ∈ s, x < p.1.2)
    (fun _ => ⟨by simp, fun s hs => by simp only [List.mem_singleton] at hs; subst hs; simp⟩)
    (fun p consumed acc _ _ ⟨_, hs⟩ => by
      rw [incrTuplesStep_eq]; dsimp only
      refine ⟨le_trans (List.length_take_le _ _) (by omega), fun s hsm => ?_⟩
      have hfm := List.mem_of_mem_take hsm
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at hfm
      obtain ⟨s0, hs0, x, ⟨hx, _⟩, rfl⟩ := hfm
      obtain ⟨hl0, hx0⟩ := hs s0 hs0
      refine ⟨by simp; omega, fun y hy => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy1 | rfl
      · exact hx0 y hy1
      · exact hx)
    hsz_pb
    (fun p consumed acc hpre ⟨hlen, hs⟩ => by
      have hcl : consumed.length ≤ p.2 := by
        simpa [List.length_range] using hpre.length_le
      have hall : ∀ s ∈ acc, (encList encUnary s).length ≤ p.2 * (2 * p.1.2 + 1) := fun s hsm => by
        obtain ⟨hsl, hsx⟩ := hs s hsm
        have he : ∀ x ∈ s, (encUnary x).length ≤ p.1.2 := fun x hx => by
          rw [encUnary_apply, List.length_replicate]; exact le_of_lt (hsx x hx)
        exact le_trans (length_encList_le encUnary s he) (Nat.mul_le_mul_right _ (by omega))
      exact le_trans (length_encList_le (encList encUnary) acc hall)
        (Nat.mul_le_mul_right _ hlen))).1).of_enc_eq fun p =>
    congrArg (encList (encList encUnary)) rfl

section VerticesAndSimplexStep

attribute [local irreducible] encRat encIntBin encNat encUnary encList encPair encOption encBool
  encIntLinearSystem

/-- `solveRowSubset` is computable in polynomial time. -/
theorem computableInPolyTime_solveRowSubset :
    ComputableInPolyTime
      (fun p : (ℕ × IntLinearSystem) × List ℕ => solveRowSubset p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encIntLinearSystem) (encList encUnary))
      (encOption (encList encRat)) := by
  let encP := encPair (encPair encUnary encIntLinearSystem) (encList encUnary)
  let encQ := encPair encP encUnary
  have hB : ComputableInPolyTime (fun p : (ℕ × IntLinearSystem) × List ℕ => p.1.1) encP encUnary :=
    (fst encUnary encIntLinearSystem).comp (fst _ (encList encUnary))
  have hsys : ComputableInPolyTime (fun p : (ℕ × IntLinearSystem) × List ℕ => p.1.2)
      encP encIntLinearSystem := (snd encUnary encIntLinearSystem).comp (fst _ (encList encUnary))
  have hidxs : ComputableInPolyTime (fun p : (ℕ × IntLinearSystem) × List ℕ => p.2)
      encP (encList encUnary) := snd _ (encList encUnary)
  have hp := computableInPolyTime_intLinearSystem_numVars.comp hsys
  have hrows := computableInPolyTime_intLinearSystem_rows.comp hsys
  have hARow : ComputableInPolyTime
      (fun q : ((ℕ × IntLinearSystem) × List ℕ) × ℕ =>
        let row := (q.1.1.2.rows.getD (q.1.2.getD q.2 0) ([], 0)).1
        (List.range q.1.1.2.numVars).map fun c => (row.getD c 0 : ℚ))
      encQ (encList encRat) := by
    have hrow := (fst (encList encIntBin) encIntBin).comp
      (listGetDWithInput (hrows.comp (fst encP encUnary))
        (listGetDWithInput (hidxs.comp (fst encP encUnary)) (snd encP encUnary) 0) ([], 0))
    exact mapWith
      (rat_intCast.comp (listGetDWithInput (fst (encList encIntBin) encUnary)
        (snd (encList encIntBin) encUnary) 0))
      hrow (range.comp (hp.comp (fst encP encUnary)))
  have hA := mapWith hARow id' (range.comp hp)
  have hb := mapWith
    (rat_intCast.comp ((snd (encList encIntBin) encIntBin).comp
      (listGetDWithInput (hrows.comp (fst encP encUnary))
        (listGetDWithInput (hidxs.comp (fst encP encUnary)) (snd encP encUnary) 0) ([], 0))))
    id' (range.comp hp)
  exact (computableInPolyTime_ratSolve.comp (((hB.prod hp).prod hA).prod hb)).of_enc_eq fun p =>
    congrArg (encOption (encList encRat)) rfl

/-- `enumVertices` is computable in polynomial time. -/
theorem computableInPolyTime_enumVertices :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × IntLinearSystem => enumVertices p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encIntLinearSystem)
      (encList (encList encRat)) := by
  let encP := encPair (encPair encUnary encUnary) encIntLinearSystem
  let encQ := encPair encP (encList encUnary)
  have hB : ComputableInPolyTime (fun p : (ℕ × ℕ) × IntLinearSystem => p.1.1) encP encUnary :=
    (fst encUnary encUnary).comp (fst _ encIntLinearSystem)
  have hcap : ComputableInPolyTime (fun p : (ℕ × ℕ) × IntLinearSystem => p.1.2) encP encUnary :=
    (snd encUnary encUnary).comp (fst _ encIntLinearSystem)
  have hsys : ComputableInPolyTime (fun p : (ℕ × ℕ) × IntLinearSystem => p.2)
      encP encIntLinearSystem := snd _ encIntLinearSystem
  have htups := computableInPolyTime_incrTuplesClamped.comp
    ((hcap.prod ((length_list _).comp (computableInPolyTime_intLinearSystem_rows.comp hsys))).prod
      (computableInPolyTime_intLinearSystem_numVars.comp hsys))
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × IntLinearSystem) × List ℕ =>
        (match solveRowSubset q.1.1.1 q.1.2 q.2 with
          | none => none
          | some v => if checkRatPoint q.1.2 v then some v else none).toList)
      encQ (encList (encList encRat)) := by
    have hsol := computableInPolyTime_solveRowSubset.comp
      (((hB.comp (fst encP _)).prod (hsys.comp (fst encP _))).prod (snd encP _))
    have hbody := optionElimWith hsol (const ([] : List (List ℚ)))
      ((computableInPolyTime_checkRatPoint.comp
          ((hsys.comp ((fst encP _).comp (fst encQ _))).prod (snd encQ _))).ite
        ((cons (encList encRat)).comp ((snd encQ _).prod (const [])))
        (const ([] : List (List ℚ))))
    refine hbody.of_enc_eq fun q => congrArg (encList (encList encRat)) ?_
    dsimp only [Function.comp_apply]
    cases solveRowSubset q.1.1.1 q.1.2 q.2 with
    | none => rfl
    | some v => by_cases hc : checkRatPoint q.1.2 v = true <;> simp [hc]
  have hfm := flatMapWith hstep id' htups
  refine (listTakeWithInput hfm hcap).of_enc_eq fun p => congrArg (encList (encList encRat)) ?_
  rw [enumVertices_eq]
  rw [List.filterMap_eq_flatMap_toList]
  rfl

/-- `simplexMatList` is computable in polynomial time. -/
theorem computableInPolyTime_simplexMatList :
    ComputableInPolyTime (fun p : ℕ × List (List ℚ) => simplexMatList p.1 p.2)
      (encPair encUnary (encList (encList encRat))) (encList (encList encRat)) := by
  let encMat := encList (encList encRat)
  let encP := encPair encUnary encMat
  let encQ := encPair encP encUnary
  have hp : ComputableInPolyTime (fun p : ℕ × List (List ℚ) => p.1) encP encUnary :=
    fst encUnary encMat
  have hvs : ComputableInPolyTime (fun p : ℕ × List (List ℚ) => p.2) encP encMat :=
    snd encUnary encMat
  have hrow : ComputableInPolyTime
      (fun q : (ℕ × List (List ℚ)) × ℕ =>
        (List.range q.1.1).map fun c =>
          (q.1.2.getD (c + 1) []).getD q.2 0 - (q.1.2.getD 0 []).getD q.2 0)
      encQ (encList encRat) :=
    mapWith
      (rat_sub'
        (listGetDWithInput
          (listGetDWithInput (hvs.comp ((fst encP encUnary).comp (fst encQ encUnary)))
            (unary_add' (snd encQ encUnary) (const 1)) [])
          ((snd encP encUnary).comp (fst encQ encUnary)) 0)
        (listGetDWithInput
          (listGetDWithInput (hvs.comp ((fst encP encUnary).comp (fst encQ encUnary))) (const 0) [])
          ((snd encP encUnary).comp (fst encQ encUnary)) 0))
      id' (range.comp (hp.comp (fst encP encUnary)))
  exact (mapWith hrow id' (range.comp hp)).of_enc_eq fun p =>
    congrArg encMat rfl

/-- `findMaxSimplexStep` is computable in polynomial time. -/
theorem computableInPolyTime_findMaxSimplexStep :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℚ)) × Option (ℚ × List (List ℚ))) × List ℕ =>
        findMaxSimplexStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) (encList (encList encRat)))
        (encOption (encPair encRat (encList (encList encRat))))) (encList encUnary))
      (encOption (encPair encRat (encList (encList encRat)))) := by
  let encMat := encList (encList encRat)
  let encBest := encOption (encPair encRat encMat)
  let encP := encPair (encPair (encPair (encPair encUnary encUnary) encMat) encBest)
    (encList encUnary)
  have hB : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℚ)) × Option (ℚ × List (List ℚ))) × List ℕ => p.1.1.1.1)
      encP encUnary := (fst encUnary encUnary).comp ((fst _ encMat).comp ((fst _ encBest).comp
        (fst _ (encList encUnary))))
  have hp : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℚ)) × Option (ℚ × List (List ℚ))) × List ℕ => p.1.1.1.2)
      encP encUnary := (snd encUnary encUnary).comp ((fst _ encMat).comp ((fst _ encBest).comp
        (fst _ (encList encUnary))))
  have hverts : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℚ)) × Option (ℚ × List (List ℚ))) × List ℕ => p.1.1.2)
      encP encMat := (snd _ encMat).comp ((fst _ encBest).comp (fst _ (encList encUnary)))
  have hbest : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℚ)) × Option (ℚ × List (List ℚ))) × List ℕ => p.1.2)
      encP encBest := (snd _ encBest).comp (fst _ (encList encUnary))
  have hidxs : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℚ)) × Option (ℚ × List (List ℚ))) × List ℕ => p.2)
      encP (encList encUnary) := snd _ (encList encUnary)
  have hvs := mapWith (listGetDWithInput (fst encMat encUnary) (snd encMat encUnary) [])
    hverts hidxs
  have hraw := computableInPolyTime_ratDet.comp
    ((hB.prod hp).prod (computableInPolyTime_simplexMatList.comp (hp.prod hvs)))
  have hd := (rat_lt' hraw (const (0 : ℚ))).ite (rat_neg' hraw) hraw
  have hsomeNew := (optionSome (encPair encRat encMat)).comp (hd.prod hvs)
  have helim := optionElimWith hbest hsomeNew
    ((rat_lt' ((fst encRat encMat).comp (snd encP _)) (hd.comp (fst encP _))).ite
      (hsomeNew.comp (fst encP _)) (hbest.comp (fst encP _)))
  have hres := (rat_lt' (const (0 : ℚ)) hd).ite helim hbest
  exact hres.of_enc_eq fun p => congrArg encBest (by
    rw [findMaxSimplexStep_eq]
    dsimp only [Function.comp_apply]
    simp only [decide_eq_true_eq]
    by_cases hpos : 0 < (if ratDet p.1.1.1.1 p.1.1.1.2
        (simplexMatList p.1.1.1.2 (p.2.map fun idx => p.1.1.2.getD idx [])) < 0
      then -ratDet p.1.1.1.1 p.1.1.1.2
        (simplexMatList p.1.1.1.2 (p.2.map fun idx => p.1.1.2.getD idx []))
      else ratDet p.1.1.1.1 p.1.1.1.2
        (simplexMatList p.1.1.1.2 (p.2.map fun idx => p.1.1.2.getD idx [])))
    · simp only [hpos, ↓reduceIte]
      cases p.1.2 with
      | none => rfl
      | some bd => rfl
    · simp only [hpos, ↓reduceIte])

end VerticesAndSimplexStep

/-- `findMaxSimplex` is computable in polynomial time. -/
theorem computableInPolyTime_findMaxSimplex :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List (List ℚ) => findMaxSimplex p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encList (encList encRat)))
      (encOption (encList (encList encRat))) := by
  let encMat := encList (encList encRat)
  let encP := encPair (encPair (encPair encUnary encUnary) encUnary) encMat
  have hB : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (List ℚ) => p.1.1.1) encP encUnary :=
    (fst encUnary encUnary).comp ((fst _ encUnary).comp (fst _ encMat))
  have hcap : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (List ℚ) => p.1.1.2)
      encP encUnary := (snd encUnary encUnary).comp ((fst _ encUnary).comp (fst _ encMat))
  have hp : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (List ℚ) => p.1.2) encP encUnary :=
    (snd _ encUnary).comp (fst _ encMat)
  have hverts : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (List ℚ) => p.2) encP encMat :=
    snd _ encMat
  have htups := computableInPolyTime_incrTuplesClamped.comp
    ((hcap.prod ((length_list (encList encRat)).comp hverts)).prod (unary_add' hp (const 1)))
  obtain ⟨cS, dS, hS_le⟩ := computableInPolyTime_simplexMatList.polyBounded_length.exists_le
  obtain ⟨cD, dD, hD_le⟩ := computableInPolyTime_ratDet.polyBounded_length.exists_le
  let vsLenBound (p : ((ℕ × ℕ) × ℕ) × List (List ℚ)) : ℕ :=
    (p.1.2 + 1) * (2 * (encList (encList encRat) p.2).length + 1)
  let simpInBound (p : ((ℕ × ℕ) × ℕ) × List (List ℚ)) : ℕ :=
    2 * p.1.2 + 1 + vsLenBound p
  let detInBound (p : ((ℕ × ℕ) × ℕ) × List (List ℚ)) : ℕ :=
    2 * (2 * p.1.1.1 + 1 + p.1.2) + 1 + cS * (simpInBound p + 1) ^ dS
  let sz (p : ((ℕ × ℕ) × ℕ) × List (List ℚ)) : ℕ :=
    1 + 2 * (cD * (detInBound p + 1) ^ dD) + 1 + vsLenBound p
  have hsz_pb : PolyBounded (fun p => (encP p).length) sz := by
    have hV : PolyBounded (fun p => (encP p).length)
        (fun p : ((ℕ × ℕ) × ℕ) × List (List ℚ) => (encList (encList encRat) p.2).length) :=
      ((encoding_length encMat).comp hverts).polyBounded
    have hvsB : PolyBounded (fun p => (encP p).length) vsLenBound :=
      (hp.polyBounded.add (.const 1)).mul (((PolyBounded.const 2).mul hV).add (.const 1))
    have hsiB : PolyBounded (fun p => (encP p).length) simpInBound :=
      (((PolyBounded.const 2).mul hp.polyBounded).add (.const 1)).add hvsB
    have hdiB : PolyBounded (fun p => (encP p).length) detInBound :=
      (((PolyBounded.const 2).mul
          ((((PolyBounded.const 2).mul hB.polyBounded).add (.const 1)).add hp.polyBounded)).add
        (.const 1)).add
        ((PolyBounded.const cS).mul ((hsiB.add (.const 1)).pow dS))
    exact (((PolyBounded.const 1).add
      ((PolyBounded.const 2).mul ((PolyBounded.const cD).mul ((hdiB.add (.const 1)).pow dD)))).add
      (.const 1)).add hvsB
  have htups_len : ∀ (cap m k : ℕ) (s : List ℕ), s ∈ incrTuplesClamped cap m k → s.length = k := by
    intro cap m k
    rw [incrTuplesClamped_eq]
    induction k with
    | zero =>
      intro s hs
      simp only [List.range_zero, List.foldl_nil, List.mem_singleton] at hs
      subst hs; rfl
    | succ k ih =>
      intro s hs
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hs
      rw [incrTuplesStep_eq] at hs; dsimp only at hs
      have hfm := List.mem_of_mem_take hs
      simp only [List.mem_flatMap, List.mem_map] at hfm
      obtain ⟨s0, hs0, x, _, rfl⟩ := hfm
      simp [ih s0 hs0]
  have hfold := (foldlWith_spec (encA := encList encUnary)
    (encB := encOption (encPair encRat encMat))
    (encL := encList (encList encUnary))
    (encP := encPair (encPair encUnary encUnary) encMat)
    (par := fun p : ((ℕ × ℕ) × ℕ) × List (List ℚ) => ((p.1.1.1, p.1.2), p.2))
    (list := fun p => incrTuplesClamped p.1.1.2 p.2.length (p.1.2 + 1))
    (init := fun _ => none)
    (step := fun par best idxs => findMaxSimplexStep par.1.1 par.1.2 par.2 best idxs)
    ((hB.prod hp).prod hverts) htups (const none) computableInPolyTime_findMaxSimplexStep
    (fun p _ best =>
      best = none ∨ ∃ d vs, best = some (d, vs) ∧
        vs.length = p.1.2 + 1 ∧ (∀ v ∈ vs, v = [] ∨ v ∈ p.2) ∧
        (d = ratDet p.1.1.1 p.1.2 (simplexMatList p.1.2 vs) ∨
          d = -(ratDet p.1.1.1 p.1.2 (simplexMatList p.1.2 vs))))
    (fun _ => Or.inl rfl)
    (fun p _ best idxs hpre hinv => by
      have hidxs_mem : idxs ∈ incrTuplesClamped p.1.1.2 p.2.length (p.1.2 + 1) :=
        hpre.subset (by simp)
      have hidxs_len := htups_len p.1.1.2 p.2.length (p.1.2 + 1) idxs hidxs_mem
      let vs := idxs.map fun idx => p.2.getD idx []
      have hvs_len : vs.length = p.1.2 + 1 := by simp [vs, hidxs_len]
      have hvs_mem : ∀ v ∈ vs, v = [] ∨ v ∈ p.2 := fun v hv => by
        simp only [vs, List.mem_map] at hv
        obtain ⟨idx, _, rfl⟩ := hv
        by_cases hi : idx < p.2.length
        · rw [List.getD_eq_getElem _ _ hi]; exact Or.inr (List.getElem_mem hi)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; exact Or.inl rfl
      rw [findMaxSimplexStep_eq]; dsimp only
      set d := if ratDet p.1.1.1 p.1.2 (simplexMatList p.1.2 vs) < 0
        then -ratDet p.1.1.1 p.1.2 (simplexMatList p.1.2 vs)
        else ratDet p.1.1.1 p.1.2 (simplexMatList p.1.2 vs)
      have hnew : ∃ d' vs', some (d, vs) = some (d', vs') ∧
          vs'.length = p.1.2 + 1 ∧ (∀ v ∈ vs', v = [] ∨ v ∈ p.2) ∧
          (d' = ratDet p.1.1.1 p.1.2 (simplexMatList p.1.2 vs') ∨
            d' = -(ratDet p.1.1.1 p.1.2 (simplexMatList p.1.2 vs'))) := by
        refine ⟨d, vs, rfl, hvs_len, hvs_mem, ?_⟩
        dsimp only [d]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      by_cases hpos : 0 < d
      · simp only [hpos, ↓reduceIte]
        cases best with
        | none => exact Or.inr hnew
        | some bd =>
          by_cases hlt : bd.1 < d
          · simp only [hlt, ↓reduceIte]; exact Or.inr hnew
          · simp only [hlt, ↓reduceIte]; exact hinv
      · simp only [hpos, ↓reduceIte]; exact hinv)
    hsz_pb
    (fun p _ best _ hinv => by
      rcases hinv with rfl | ⟨d, vs, rfl, hvs_l, hvs_m, hd_eq⟩
      · simp
      · have hvs_enc : (encList (encList encRat) vs).length ≤ vsLenBound p := by
          have hall : ∀ v ∈ vs, (encList encRat v).length ≤ (encList (encList encRat) p.2).length :=
            fun v hv => by
              rcases hvs_m v hv with rfl | hmem
              · simp
              · exact SizedListEncoding.length_elem_le (encA := encList encRat)
                  (encL := encList (encList encRat)) p.2 v hmem
          exact le_trans (length_encList_le (encList encRat) vs hall)
            (Nat.mul_le_mul_right _ (le_of_eq hvs_l))
        have hsimp_enc : (encList (encList encRat) (simplexMatList p.1.2 vs)).length ≤
            cS * (simpInBound p + 1) ^ dS := by
          refine le_trans (hS_le (p.1.2, vs)) (Nat.mul_le_mul_left cS
            (Nat.pow_le_pow_left (Nat.add_le_add_right ?_ 1) dS))
          rw [length_encPair, encUnary_apply, List.length_replicate]
          dsimp only [simpInBound]; omega
        have hd_enc : (encRat d).length ≤ cD * (detInBound p + 1) ^ dD := by
          have hraw_le : (encRat (ratDet p.1.1.1 p.1.2 (simplexMatList p.1.2 vs))).length ≤
              cD * (detInBound p + 1) ^ dD := by
            refine le_trans (hD_le ((p.1.1.1, p.1.2), simplexMatList p.1.2 vs))
              (Nat.mul_le_mul_left cD (Nat.pow_le_pow_left (Nat.add_le_add_right ?_ 1) dD))
            rw [length_encPair, length_encPair, encUnary_apply, encUnary_apply,
              List.length_replicate, List.length_replicate]
            dsimp only [detInBound]; omega
          rcases hd_eq with rfl | rfl
          · exact hraw_le
          · rwa [length_encRat_neg]
        simp only [encOption_some, List.length_cons, length_encPair]
        dsimp only [sz, encMat]; omega)).1
  exact (optionElimWith hfold (const none)
    ((optionSome encMat).comp ((snd encRat encMat).comp (snd encP _)))).of_enc_eq fun p =>
    congrArg (encOption encMat) (by
      rw [findMaxSimplex_eq]
      cases (incrTuplesClamped p.1.1.2 p.2.length (p.1.2 + 1)).foldl
        (findMaxSimplexStep p.1.1.1 p.1.2 p.2) none <;> rfl)

/-! ### Matrix-Vector Product, Clamped Denominators, Slicing, and 1D Solver -/

section MatVecAndSlice

attribute [local irreducible] encRat encIntBin encNat encUnary encList encPair encOption encBool
  encIntLinearSystem

/-- `ratMatMulVec` is computable in polynomial time. -/
theorem computableInPolyTime_ratMatMulVec :
    ComputableInPolyTime (fun p : (ℕ × List (List ℚ)) × List ℚ => ratMatMulVec p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encList encRat))) (encList encRat))
      (encList encRat) := by
  let encMat := encList (encList encRat)
  let encP := encPair (encPair encUnary encMat) (encList encRat)
  let encQ := encPair encP encUnary
  have hp : ComputableInPolyTime (fun p : (ℕ × List (List ℚ)) × List ℚ => p.1.1) encP encUnary :=
    (fst encUnary encMat).comp (fst _ (encList encRat))
  have hM : ComputableInPolyTime (fun p : (ℕ × List (List ℚ)) × List ℚ => p.1.2) encP encMat :=
    (snd encUnary encMat).comp (fst _ (encList encRat))
  have hv : ComputableInPolyTime (fun p : (ℕ × List (List ℚ)) × List ℚ => p.2)
      encP (encList encRat) := snd _ (encList encRat)
  have hrow : ComputableInPolyTime
      (fun q : ((ℕ × List (List ℚ)) × List ℚ) × ℕ =>
        (List.range q.1.1.1).foldl
          (fun acc c => acc + (q.1.1.2.getD q.2 []).getD c 0 * q.1.2.getD c 0) 0)
      encQ encRat :=
    computableInPolyTime_ratSumRange (hp.comp (fst encP encUnary))
      (rat_mul'
        (listGetDWithInput
          (listGetDWithInput (hM.comp ((fst encP encUnary).comp (fst encQ encUnary)))
            ((snd encP encUnary).comp (fst encQ encUnary)) [])
          (snd encQ encUnary) 0)
        (listGetDWithInput (hv.comp ((fst encP encUnary).comp (fst encQ encUnary)))
          (snd encQ encUnary) 0))
  exact (mapWith hrow id' (range.comp hp)).of_enc_eq fun p =>
    congrArg (encList encRat) rfl

/-- `substituteSlice` is computable in polynomial time. -/
theorem computableInPolyTime_substituteSlice :
    ComputableInPolyTime
      (fun p : (IntLinearSystem × List (List ℤ)) × ℤ => substituteSlice p.1.1 p.1.2 p.2)
      (encPair (encPair encIntLinearSystem (encList (encList encIntBin))) encIntBin)
      encIntLinearSystem := by
  let encMat := encList (encList encIntBin)
  let encRow := encPair (encList encIntBin) encIntBin
  let encP := encPair (encPair encIntLinearSystem encMat) encIntBin
  let encQ := encPair encP encRow
  have hsys : ComputableInPolyTime (fun p : (IntLinearSystem × List (List ℤ)) × ℤ => p.1.1)
      encP encIntLinearSystem := (fst encIntLinearSystem encMat).comp (fst _ encIntBin)
  have hU : ComputableInPolyTime (fun p : (IntLinearSystem × List (List ℤ)) × ℤ => p.1.2)
      encP encMat := (snd encIntLinearSystem encMat).comp (fst _ encIntBin)
  have hz : ComputableInPolyTime (fun p : (IntLinearSystem × List (List ℤ)) × ℤ => p.2)
      encP encIntBin := snd _ encIntBin
  have hp := computableInPolyTime_intLinearSystem_numVars.comp hsys
  have hp' := unary_sub' hp (const 1)
  have hrows := computableInPolyTime_intLinearSystem_rows.comp hsys
  have hmapRow : ComputableInPolyTime
      (fun q : ((IntLinearSystem × List (List ℤ)) × ℤ) × (List ℤ × ℤ) =>
        let n := q.1.1.1.numVars
        let n' := n - 1
        let aU := (List.range n).map fun j =>
          (List.range n).foldl (fun acc i => acc + q.2.1.getD i 0 * (q.1.1.2.getD i []).getD j 0) 0
        ((List.range n').map fun j => aU.getD j 0, q.2.2 - aU.getD n' 0 * q.1.2))
      encQ encRow := by
    let encR := encPair encQ encUnary
    have haUEntry : ComputableInPolyTime
        (fun r : (((IntLinearSystem × List (List ℤ)) × ℤ) × (List ℤ × ℤ)) × ℕ =>
          (List.range r.1.1.1.1.numVars).foldl (fun acc i =>
            acc + r.1.2.1.getD i 0 * (r.1.1.1.2.getD i []).getD r.2 0) 0)
        encR encIntBin :=
      computableInPolyTime_intSumRange (hp.comp ((fst encP encRow).comp (fst encQ encUnary)))
        (intBin_mul'
          (listGetDWithInput
            ((fst (encList encIntBin) encIntBin).comp
              ((snd encP encRow).comp ((fst encQ encUnary).comp (fst encR encUnary))))
            (snd encR encUnary) 0)
          (listGetDWithInput
            (listGetDWithInput
              (hU.comp ((fst encP encRow).comp ((fst encQ encUnary).comp (fst encR encUnary))))
              (snd encR encUnary) [])
            ((snd encQ encUnary).comp (fst encR encUnary)) 0))
    have haU := mapWith haUEntry id' (range.comp (hp.comp (fst encP encRow)))
    have hcoeffs := mapWith
      (listGetDWithInput (fst (encList encIntBin) encUnary) (snd (encList encIntBin) encUnary) 0)
      haU (range.comp (hp'.comp (fst encP encRow)))
    have hrhs := intBin_sub' ((snd (encList encIntBin) encIntBin).comp (snd encP encRow))
      (intBin_mul' (listGetDWithInput haU (hp'.comp (fst encP encRow)) 0)
        (hz.comp (fst encP encRow)))
    exact hcoeffs.prod hrhs
  have hnewRows := mapWith hmapRow id' hrows
  exact (computableInPolyTime_intLinearSystem_mk.comp (hp'.prod hnewRows)).of_enc_eq fun p =>
    congrArg encIntLinearSystem rfl

/-- `solveOneVarStep` is computable in polynomial time. -/
theorem computableInPolyTime_solveOneVarStep :
    ComputableInPolyTime
      (fun p : (Bool × Option ℤ × Option ℤ) × (List ℤ × ℤ) => solveOneVarStep p.1 p.2)
      (encPair (encPair encBool (encPair (encOption encIntBin) (encOption encIntBin)))
        (encPair (encList encIntBin) encIntBin))
      (encPair encBool (encPair (encOption encIntBin) (encOption encIntBin))) := by
  let encRow := encPair (encList encIntBin) encIntBin
  let encS := encPair encBool (encPair (encOption encIntBin) (encOption encIntBin))
  let encP := encPair encS encRow
  have hok : ComputableInPolyTime
      (fun p : (Bool × Option ℤ × Option ℤ) × (List ℤ × ℤ) => p.1.1) encP encBool :=
    (fst encBool _).comp (fst encS encRow)
  have hlo : ComputableInPolyTime
      (fun p : (Bool × Option ℤ × Option ℤ) × (List ℤ × ℤ) => p.1.2.1) encP (encOption encIntBin) :=
    (fst (encOption encIntBin) _).comp ((snd encBool _).comp (fst encS encRow))
  have hhi : ComputableInPolyTime
      (fun p : (Bool × Option ℤ × Option ℤ) × (List ℤ × ℤ) => p.1.2.2) encP (encOption encIntBin) :=
    (snd (encOption encIntBin) _).comp ((snd encBool _).comp (fst encS encRow))
  have ha := listGetDWithInput ((fst (encList encIntBin) encIntBin).comp (snd encS encRow))
    (const 0) (0 : ℤ)
  have hb : ComputableInPolyTime
      (fun p : (Bool × Option ℤ × Option ℤ) × (List ℤ × ℤ) => p.2.2) encP encIntBin :=
    (snd (encList encIntBin) encIntBin).comp (snd encS encRow)
  have hub := intBin_div' hb ha
  have hlb := intBin_neg.comp (intBin_div' hb (intBin_neg.comp ha))
  have hhi' := optionElimWith hhi ((optionSome encIntBin).comp hub)
    ((optionSome encIntBin).comp
      ((intBin_le' (snd encP encIntBin) (hub.comp (fst encP encIntBin))).ite
        (snd encP encIntBin) (hub.comp (fst encP encIntBin))))
  have hlo' := optionElimWith hlo ((optionSome encIntBin).comp hlb)
    ((optionSome encIntBin).comp
      ((intBin_le' (snd encP encIntBin) (hlb.comp (fst encP encIntBin))).ite
        (hlb.comp (fst encP encIntBin)) (snd encP encIntBin)))
  have hres :=
    (bool_not.comp hok).ite ((const false).prod (hlo.prod hhi))
      ((intBin_isZero.comp ha).ite ((intBin_le' (const 0) hb).prod (hlo.prod hhi))
        ((intBin_lt' (const 0) ha).ite ((const true).prod (hlo.prod hhi'))
          ((const true).prod (hlo'.prod hhi))))
  exact hres.of_enc_eq fun p => congrArg encS (by
    rcases p with ⟨⟨ok, lo, hi⟩, a, b⟩
    rw [solveOneVarStep_eq]
    dsimp only [Function.comp_apply]
    simp only [decide_eq_true_eq, beq_iff_eq]
    cases ok
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases ha0 : a.getD 0 0 = 0
      · simp only [ha0, ↓reduceIte]
      · simp only [ha0, ↓reduceIte]
        by_cases hpos : 0 < a.getD 0 0
        · simp only [hpos, ↓reduceIte]
          cases hi with
          | none => rfl
          | some c =>
            dsimp only [Option.elim]
            by_cases hle : c ≤ b / a.getD 0 0
            · simp only [hle, ↓reduceIte, min_eq_left hle]
            · simp only [hle, ↓reduceIte, min_eq_right (le_of_not_ge hle)]
        · simp only [hpos, ↓reduceIte]
          cases lo with
          | none => rfl
          | some c =>
            dsimp only [Option.elim]
            by_cases hle : c ≤ -(b / -a.getD 0 0)
            · simp only [hle, ↓reduceIte, max_eq_right hle]
            · simp only [hle, ↓reduceIte, max_eq_left (le_of_not_ge hle)])

end MatVecAndSlice

/-- Clamped denominator-product fold step on `(maxBits, acc, q)`. -/
private theorem computableInPolyTime_denClampFold :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℚ =>
        p.2.foldl (fun (acc : ℕ) q =>
          if (acc * q.den).size ≤ p.1.1 then acc * q.den else acc) p.1.2)
      (encPair (encPair encUnary encNat) (encList encRat)) encNat := by
  have hstep : ComputableInPolyTime
      (fun r : (ℕ × ℕ) × ℚ =>
        if (r.1.2 * r.2.den).size ≤ r.1.1 then r.1.2 * r.2.den else r.1.2)
      (encPair (encPair encUnary encNat) encRat) encNat := by
    have hprod := binary_mul' ((snd encUnary encNat).comp (fst _ encRat))
      (rat_den.comp (snd _ encRat))
    refine ((unary_le' (binary_size.comp hprod) ((fst encUnary encNat).comp (fst _ encRat))).ite
      hprod ((snd encUnary encNat).comp (fst _ encRat))).of_enc_eq fun r => congrArg encNat ?_
    dsimp only [Function.comp_apply]
    by_cases h : (r.1.2 * r.2.den).size ≤ r.1.1 <;> simp [h]
  refine (foldlWith_spec (encA := encRat) (encB := encNat) (encL := encList encRat)
    (encP := encUnary)
    (par := fun p : (ℕ × ℕ) × List ℚ => p.1.1)
    (list := Prod.snd) (init := fun p => p.1.2)
    (step := fun B acc q => if (acc * q.den).size ≤ B then acc * q.den else acc)
    ((fst encUnary encNat).comp (fst _ _)) (snd _ _) ((snd encUnary encNat).comp (fst _ _)) hstep
    (fun p _ acc => acc.size ≤ max p.1.1 p.1.2.size)
    (fun _ => le_max_right _ _)
    (fun p _ acc q _ hinv => by
      split_ifs with h
      · exact le_trans h (le_max_left _ _)
      · exact hinv)
    (size := fun p => p.1.1 + p.1.2.size)
    (((fst encUnary encNat).comp (fst _ _)).polyBounded.add
      ((binary_size.comp ((snd encUnary encNat).comp (fst _ _))).polyBounded))
    (fun p _ acc _ hinv => by
      rw [encNat_apply, Nat.size_eq_bits_len]; omega)).1

/-- `clearRowDenClamped` is computable in polynomial time. -/
theorem computableInPolyTime_clearRowDenClamped :
    ComputableInPolyTime (fun p : ℕ × List ℚ => clearRowDenClamped p.1 p.2)
      (encPair encUnary (encList encRat)) (encList encRat) := by
  have hd := computableInPolyTime_denClampFold.comp
    (((fst encUnary (encList encRat)).prod (const 1)).prod (snd encUnary (encList encRat)))
  exact (mapWith (rat_mul' (fst encRat encRat) (snd encRat encRat))
    (rat_natCast.comp hd) (snd encUnary (encList encRat))).of_enc_eq fun p =>
    congrArg (encList encRat) rfl

/-- `commonDenClamped` is computable in polynomial time (output in binary `encNat`). -/
theorem computableInPolyTime_commonDenClamped :
    ComputableInPolyTime
      (fun p : (ℕ × List (List ℚ)) × List ℚ => commonDenClamped p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encList encRat))) (encList encRat)) encNat := by
  let encMat := encList (encList encRat)
  let encP := encPair (encPair encUnary encMat) (encList encRat)
  have hB : ComputableInPolyTime (fun p : (ℕ × List (List ℚ)) × List ℚ => p.1.1) encP encUnary :=
    (fst encUnary encMat).comp (fst _ (encList encRat))
  have hM : ComputableInPolyTime (fun p : (ℕ × List (List ℚ)) × List ℚ => p.1.2) encP encMat :=
    (snd encUnary encMat).comp (fst _ (encList encRat))
  have hv : ComputableInPolyTime (fun p : (ℕ × List (List ℚ)) × List ℚ => p.2)
      encP (encList encRat) := snd _ (encList encRat)
  have hflat := flatMapWith (snd encBool (encList encRat)) (const true) hM
  have hall := (listAppend encRat).comp (hv.prod hflat)
  have hres := computableInPolyTime_denClampFold.comp ((hB.prod (const 1)).prod hall)
  refine hres.of_enc_eq fun p => congrArg encNat ?_
  rw [commonDenClamped_eq]
  dsimp only [Function.comp_apply]
  rw [List.foldl_append, List.foldl_flatMap]

/-- `solveOneVar` is computable in polynomial time. -/
theorem computableInPolyTime_solveOneVar :
    ComputableInPolyTime solveOneVar encIntLinearSystem encBool := by
  let encRow := encPair (encList encIntBin) encIntBin
  let encS := encPair encBool (encPair (encOption encIntBin) (encOption encIntBin))
  have hfold : ComputableInPolyTime
      (fun sys : IntLinearSystem => sys.rows.foldl solveOneVarStep (true, none, none))
      encIntLinearSystem encS := by
    refine (foldl_spec (encA := encRow) (encB := encS) (encL := encList encRow)
      (list := IntLinearSystem.rows) (init := fun _ => (true, none, none))
      (step := solveOneVarStep)
      computableInPolyTime_intLinearSystem_rows (const (true, none, none))
      computableInPolyTime_solveOneVarStep
      (fun sys _ st =>
        (∀ l, st.2.1 = some l → (encIntBin l).length ≤ (encIntLinearSystem sys).length) ∧
        (∀ u, st.2.2 = some u → (encIntBin u).length ≤ (encIntLinearSystem sys).length))
      (fun _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩)
      (fun sys _ st r hpre ⟨hlo, hhi⟩ => by
        have hr_mem : r ∈ sys.rows := hpre.subset (by simp)
        have hb_len : (encIntBin r.2).length ≤ (encIntLinearSystem sys).length := by
          have h1 := length_le_encPair_right (encList encIntBin) encIntBin r
          have h2 := SizedListEncoding.length_elem_le (encA := encRow) (encL := encList encRow)
            sys.rows r hr_mem
          have h3 := length_le_encPair_right encUnary (encList encRow) (sys.numVars, sys.rows)
          exact le_trans h1 (le_trans h2 h3)
        rcases st with ⟨ok, lo, hi⟩
        rw [solveOneVarStep_eq]; dsimp only
        split_ifs
        · exact ⟨hlo, hhi⟩
        · exact ⟨hlo, hhi⟩
        · refine ⟨hlo, fun u hu => ?_⟩
          have hub_len : (encIntBin (r.2 / r.1.getD 0 0)).length ≤
              (encIntLinearSystem sys).length :=
            le_trans (length_encIntBin_ediv_le r.2 (r.1.getD 0 0)) hb_len
          cases hi with
          | none => simp only [Option.some.injEq] at hu; subst hu; exact hub_len
          | some c =>
            simp only [Option.some.injEq] at hu; subst hu
            rcases min_choice c (r.2 / r.1.getD 0 0) with hm | hm <;> rw [hm]
            · exact hhi c rfl
            · exact hub_len
        · refine ⟨fun l hl => ?_, hhi⟩
          have hlb_len : (encIntBin (-(r.2 / -r.1.getD 0 0))).length ≤
              (encIntLinearSystem sys).length := by
            have hneg : (encIntBin (-(r.2 / -r.1.getD 0 0))).length =
                (encIntBin (r.2 / -r.1.getD 0 0)).length := by
              simp
            rw [hneg]
            exact le_trans (length_encIntBin_ediv_le r.2 (-r.1.getD 0 0)) hb_len
          cases lo with
          | none => simp only [Option.some.injEq] at hl; subst hl; exact hlb_len
          | some c =>
            simp only [Option.some.injEq] at hl; subst hl
            rcases max_choice c (-(r.2 / -r.1.getD 0 0)) with hm | hm <;> rw [hm]
            · exact hlo c rfl
            · exact hlb_len)
      (size := fun sys => 3 * (encIntLinearSystem sys).length + 10)
      (((PolyBounded.const 3).mul .self).add (.const 10))
      (fun sys _ st _ ⟨hlo, hhi⟩ => by
        rcases st with ⟨ok, lo, hi⟩
        dsimp only [encS]
        rw [length_encPair, length_encPair, encBool_apply, List.length_singleton]
        dsimp only
        have h1 : (encOption encIntBin lo).length ≤ (encIntLinearSystem sys).length + 1 := by
          cases lo with
          | none => simp
          | some l => simp only [encOption_some, List.length_cons]; have := hlo l rfl; omega
        have h2 : (encOption encIntBin hi).length ≤ (encIntLinearSystem sys).length + 1 := by
          cases hi with
          | none => simp
          | some u => simp only [encOption_some, List.length_cons]; have := hhi u rfl; omega
        omega)).1
  have hok := (fst encBool _).comp hfold
  have hlo := (fst (encOption encIntBin) _).comp ((snd encBool _).comp hfold)
  have hhi := (snd (encOption encIntBin) _).comp ((snd encBool _).comp hfold)
  have hchk := optionElimWith hlo (const true)
    (optionElimWith (hhi.comp (fst encIntLinearSystem encIntBin)) (const true)
      (intBin_le' ((snd encIntLinearSystem encIntBin).comp (fst _ encIntBin)) (snd _ encIntBin)))
  have hres := (bool_not.comp hok).ite (const false) hchk
  exact hres.of_enc_eq fun sys => congrArg encBool (by
    rw [solveOneVar_eq]
    dsimp only [Function.comp_apply]
    split_ifs
    · rfl
    · cases (sys.rows.foldl solveOneVarStep (true, none, none)).2.1 <;>
        cases (sys.rows.foldl solveOneVarStep (true, none, none)).2.2 <;> rfl)

end

end Papers.arxiv_2312_01804
