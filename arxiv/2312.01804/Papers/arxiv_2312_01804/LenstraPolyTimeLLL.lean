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

public import Papers.arxiv_2312_01804.LenstraPolyTimeCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Certificates for Clamped LLL and Babai Nearest-Plane Subroutines

This module proves `ComputableInPolyTime` certificates for the clamped exact Gram-Schmidt,
`3/4`-LLL basis reduction, Babai nearest-plane rounding, squared-norm sum, and LLL swap budget
subroutines (`listGSRowsClamped`, `listLLLClamped`, `listNearestPlaneClamped`, `listSqNormSum`,
`lllSwapBudget`) used by `lenstraDecider`.
-/

namespace Papers.arxiv_2312_01804

public section

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Rational Dot Product, Gram-Schmidt Steps, and Row Operations -/

section LLLSteps

attribute [local irreducible] encRat encIntBin encNat encUnary encList encPair encBool

/-- `ratRound` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_ratRound :
    ComputableInPolyTime ratRound encRat encIntBin :=
  (rat_floor' (rat_add' id' (const (1 / 2 : ℚ)))).of_enc_eq fun _ => rfl

/-- `ratDot` is computable in polynomial time. -/
theorem computableInPolyTime_ratDot :
    ComputableInPolyTime (fun p : (ℕ × List ℚ) × List ℚ => ratDot p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encRat)) (encList encRat)) encRat := by
  let encP := encPair (encPair encUnary (encList encRat)) (encList encRat)
  have hp : ComputableInPolyTime (fun p : (ℕ × List ℚ) × List ℚ => p.1.1) encP encUnary :=
    (fst encUnary (encList encRat)).comp (fst _ (encList encRat))
  have hu : ComputableInPolyTime (fun p : (ℕ × List ℚ) × List ℚ => p.1.2) encP (encList encRat) :=
    (snd encUnary (encList encRat)).comp (fst _ (encList encRat))
  have hv : ComputableInPolyTime (fun p : (ℕ × List ℚ) × List ℚ => p.2) encP (encList encRat) :=
    snd _ (encList encRat)
  exact (computableInPolyTime_ratSumRange hp
    (rat_mul'
      (listGetDWithInput (hu.comp (fst encP encUnary)) (snd encP encUnary) 0)
      (listGetDWithInput (hv.comp (fst encP encUnary)) (snd encP encUnary) 0))).of_enc_eq fun p =>
    congrArg encRat rfl

/-- `listProjCoeff` is computable in polynomial time. -/
theorem computableInPolyTime_listProjCoeff :
    ComputableInPolyTime (fun p : (ℕ × List ℚ) × List ℚ => listProjCoeff p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encRat)) (encList encRat)) encRat := by
  let encP := encPair (encPair encUnary (encList encRat)) (encList encRat)
  have h1 := computableInPolyTime_ratDot
  have h2 := computableInPolyTime_ratDot.comp
    ((fst _ (encList encRat)).prod ((snd encUnary (encList encRat)).comp (fst _ (encList encRat))))
  exact (rat_div' h1 h2).of_enc_eq fun _ => rfl

/-- `listGSRowsStep` is computable in polynomial time. -/
theorem computableInPolyTime_listGSRowsStep :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List ℚ)) × List (List ℚ)) × ℕ =>
        listGSRowsStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList (encList encRat)))
        (encList (encList encRat))) encUnary)
      (encList (encList encRat)) := by
  let encMat := encList (encList encRat)
  let encP := encPair (encPair (encPair encUnary encMat) encMat) encUnary
  have hp : ComputableInPolyTime (fun p : ((ℕ × List (List ℚ)) × List (List ℚ)) × ℕ => p.1.1.1)
      encP encUnary := (fst encUnary encMat).comp ((fst _ encMat).comp (fst _ encUnary))
  have hbq : ComputableInPolyTime (fun p : ((ℕ × List (List ℚ)) × List (List ℚ)) × ℕ => p.1.1.2)
      encP encMat := (snd encUnary encMat).comp ((fst _ encMat).comp (fst _ encUnary))
  have hG : ComputableInPolyTime (fun p : ((ℕ × List (List ℚ)) × List (List ℚ)) × ℕ => p.1.2)
      encP encMat := (snd _ encMat).comp (fst _ encUnary)
  have ht : ComputableInPolyTime (fun p : ((ℕ × List (List ℚ)) × List (List ℚ)) × ℕ => p.2)
      encP encUnary := snd _ encUnary
  have hbt := listGetDWithInput hbq ht []
  have hcoeffs := mapWith
    (computableInPolyTime_listProjCoeff.comp
      (((hp.comp (fst encP encUnary)).prod
          (listGetDWithInput (hG.comp (fst encP encUnary)) (snd encP encUnary) [])).prod
        (hbt.comp (fst encP encUnary))))
    id' (range.comp ht)
  let encQ := encPair encP encUnary
  have hnewEntry := rat_sub'
    (listGetDWithInput (hbt.comp (fst encP encUnary)) (snd encP encUnary) 0)
    (computableInPolyTime_ratSumRange (ht.comp (fst encP encUnary))
      (rat_mul'
        (listGetDWithInput (hcoeffs.comp ((fst encP encUnary).comp (fst encQ encUnary)))
          (snd encQ encUnary) 0)
        (listGetDWithInput
          (listGetDWithInput (hG.comp ((fst encP encUnary).comp (fst encQ encUnary)))
            (snd encQ encUnary) [])
          ((snd encP encUnary).comp (fst encQ encUnary)) 0)))
  have hnewRow := mapWith hnewEntry id' (range.comp hp)
  have hres := mapWith
    ((unary_beq (snd encP encUnary) (ht.comp (fst encP encUnary))).ite
      (hnewRow.comp (fst encP encUnary))
      (listGetDWithInput (hG.comp (fst encP encUnary)) (snd encP encUnary) []))
    id' (range.comp hp)
  exact hres.of_enc_eq fun p => congrArg encMat (by
    rw [listGSRowsStep_eq]; dsimp only [Function.comp_apply])

/-- `listGSRowsStepClamped` is computable in polynomial time. -/
theorem computableInPolyTime_listGSRowsStepClamped :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℚ)) × List (List ℚ)) × ℕ =>
        listGSRowsStepClamped p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) (encList (encList encRat)))
        (encList (encList encRat))) encUnary)
      (encList (encList encRat)) := by
  let encMat := encList (encList encRat)
  let encP := encPair (encPair (encPair (encPair encUnary encUnary) encMat) encMat) encUnary
  have hB : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℚ)) × List (List ℚ)) × ℕ => p.1.1.1.1) encP encUnary :=
    (fst encUnary encUnary).comp ((fst _ encMat).comp ((fst _ encMat).comp (fst _ encUnary)))
  have hp : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℚ)) × List (List ℚ)) × ℕ => p.1.1.1.2) encP encUnary :=
    (snd encUnary encUnary).comp ((fst _ encMat).comp ((fst _ encMat).comp (fst _ encUnary)))
  have hbq : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℚ)) × List (List ℚ)) × ℕ => p.1.1.2) encP encMat :=
    (snd _ encMat).comp ((fst _ encMat).comp (fst _ encUnary))
  have hG : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℚ)) × List (List ℚ)) × ℕ => p.1.2) encP encMat :=
    (snd _ encMat).comp (fst _ encUnary)
  have hG' := computableInPolyTime_listGSRowsStep.comp
    (((hp.prod hbq).prod hG).prod (snd _ encUnary))
  exact ((computableInPolyTime_matRatSizeOk.comp (hB.prod hG)).ite
    ((computableInPolyTime_matRatSizeOk.comp (hB.prod hG')).ite hG' hG) hG).of_enc_eq fun p =>
    congrArg encMat rfl

end LLLSteps

/-- `listGSRowsClamped` is computable in polynomial time. -/
theorem computableInPolyTime_listGSRowsClamped :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℤ) => listGSRowsClamped p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encList encIntBin)))
      (encList (encList encRat)) := by
  let encMatZ := encList (encList encIntBin)
  let encMatQ := encList (encList encRat)
  let encP := encPair (encPair encUnary encUnary) encMatZ
  have hB : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℤ) => p.1.1) encP encUnary :=
    (fst encUnary encUnary).comp (fst _ encMatZ)
  have hp : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℤ) => p.1.2) encP encUnary :=
    (snd encUnary encUnary).comp (fst _ encMatZ)
  have hM : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℤ) => p.2) encP encMatZ :=
    snd _ encMatZ
  have hbqRow : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List ℤ)) × ℕ =>
        (List.range q.1.1.2).map fun j => ((q.1.2.getD q.2 []).getD j 0 : ℚ))
      (encPair encP encUnary) (encList encRat) :=
    mapWith
      (rat_intCast.comp
        (listGetDWithInput (fst (encList encIntBin) encUnary) (snd (encList encIntBin) encUnary) 0))
      (listGetDWithInput (hM.comp (fst encP encUnary)) (snd encP encUnary) [])
      (range.comp (hp.comp (fst encP encUnary)))
  have hbq := mapWith hbqRow id' (range.comp hp)
  let sz (p : (ℕ × ℕ) × List (List ℤ)) : ℕ :=
    let bq := (List.range p.1.2).map fun i =>
      (List.range p.1.2).map fun j => ((p.2.getD i []).getD j 0 : ℚ)
    (encList (encList encRat) bq).length +
      p.1.2 * (2 * (p.1.2 * (2 * (3 * p.1.1 + 3) + 1)) + 1)
  have hsz_pb : PolyBounded (fun p => (encP p).length) sz := by
    have h1 := ((encoding_length encMatQ).comp hbq).polyBounded
    have h2 : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List (List ℤ) =>
          p.1.2 * (2 * (p.1.2 * (2 * (3 * p.1.1 + 3) + 1)) + 1)) encP encUnary :=
      unary_mul' hp (unary_add' (unary_mul' (const 2)
        (unary_mul' hp (unary_add' (unary_mul' (const 2)
          (unary_add' (unary_mul' (const 3) hB) (const 3))) (const 1)))) (const 1))
    exact h1.add h2.polyBounded
  refine ((foldlWith_spec (encA := encUnary) (encB := encMatQ) (encL := encList encUnary)
    (encP := encPair (encPair encUnary encUnary) encMatQ)
    (par := fun p : (ℕ × ℕ) × List (List ℤ) =>
      ((p.1.1, p.1.2), (List.range p.1.2).map fun i =>
        (List.range p.1.2).map fun j => ((p.2.getD i []).getD j 0 : ℚ)))
    (list := fun p => List.range p.1.2)
    (init := fun p => (List.range p.1.2).map fun i =>
      (List.range p.1.2).map fun j => ((p.2.getD i []).getD j 0 : ℚ))
    (step := fun par G t => listGSRowsStepClamped par.1.1 par.1.2 par.2 G t)
    ((hB.prod hp).prod hbq) (range.comp hp) hbq
    computableInPolyTime_listGSRowsStepClamped
    (fun p _ G =>
      G.length = p.1.2 ∧ (∀ row ∈ G, row.length = p.1.2) ∧
        (G = ((List.range p.1.2).map fun i =>
          (List.range p.1.2).map fun j => ((p.2.getD i []).getD j 0 : ℚ)) ∨
          matRatSizeOk p.1.1 G = true))
    (fun p => ⟨by simp, fun row hr => by
        simp only [List.mem_map, List.mem_range] at hr
        obtain ⟨_, _, rfl⟩ := hr; simp,
      Or.inl rfl⟩)
    (fun p _ G t _ ⟨hGl, hGr, hGs⟩ => by
      rw [listGSRowsStepClamped_eq]; dsimp only
      split_ifs with h1 h2
      · refine ⟨by simp [listGSRowsStep_eq], fun row hr => ?_, Or.inr h2⟩
        simp only [listGSRowsStep_eq, List.mem_map, List.mem_range] at hr
        obtain ⟨i, hi, rfl⟩ := hr
        split_ifs
        · simp
        · rw [List.getD_eq_getElem _ _ (by omega)]
          exact hGr _ (List.getElem_mem (by omega))
      · exact ⟨hGl, hGr, hGs⟩
      · exact ⟨hGl, hGr, hGs⟩)
    hsz_pb
    (fun p _ G _ ⟨hGl, hGr, hGs⟩ => by
      dsimp only [sz, encMatQ]
      rcases hGs with rfl | hok
      · omega
      · have h := length_encList_rat_of_matRatSizeOk (le_of_eq hGl)
          (fun row hr => le_of_eq (hGr row hr)) hok
        omega)).1).of_enc_eq fun _ => rfl

section LLLOps

attribute [local irreducible] encRat encIntBin encNat encUnary encList encPair encBool

/-- `listSubRow` is computable in polynomial time. -/
theorem computableInPolyTime_listSubRow :
    ComputableInPolyTime
      (fun p : (((ℕ × List (List ℤ)) × ℕ) × ℕ) × ℤ =>
        listSubRow p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary (encList (encList encIntBin))) encUnary)
        encUnary) encIntBin)
      (encList (encList encIntBin)) := by
  let encMat := encList (encList encIntBin)
  let encP := encPair (encPair (encPair (encPair encUnary encMat) encUnary) encUnary) encIntBin
  have hp : ComputableInPolyTime (fun p : (((ℕ × List (List ℤ)) × ℕ) × ℕ) × ℤ => p.1.1.1.1)
      encP encUnary := (fst encUnary encMat).comp ((fst _ encUnary).comp ((fst _ encUnary).comp
        (fst _ encIntBin)))
  have hB : ComputableInPolyTime (fun p : (((ℕ × List (List ℤ)) × ℕ) × ℕ) × ℤ => p.1.1.1.2)
      encP encMat := (snd encUnary encMat).comp ((fst _ encUnary).comp ((fst _ encUnary).comp
        (fst _ encIntBin)))
  have hi : ComputableInPolyTime (fun p : (((ℕ × List (List ℤ)) × ℕ) × ℕ) × ℤ => p.1.1.2)
      encP encUnary := (snd _ encUnary).comp ((fst _ encUnary).comp (fst _ encIntBin))
  have hj : ComputableInPolyTime (fun p : (((ℕ × List (List ℤ)) × ℕ) × ℕ) × ℤ => p.1.2)
      encP encUnary := (snd _ encUnary).comp (fst _ encIntBin)
  have hr : ComputableInPolyTime (fun p : (((ℕ × List (List ℤ)) × ℕ) × ℕ) × ℤ => p.2)
      encP encIntBin := snd _ encIntBin
  have hrowI := listGetDWithInput hB hi []
  have hrowJ := listGetDWithInput hB hj []
  have hnew := mapWith
    (intBin_sub'
      (listGetDWithInput (hrowI.comp (fst encP encUnary)) (snd encP encUnary) 0)
      (intBin_mul' (hr.comp (fst encP encUnary))
        (listGetDWithInput (hrowJ.comp (fst encP encUnary)) (snd encP encUnary) 0)))
    id' (range.comp hp)
  have hres := mapWith
    ((unary_beq (snd encP encUnary) (hi.comp (fst encP encUnary))).ite
      (hnew.comp (fst encP encUnary))
      (listGetDWithInput (hB.comp (fst encP encUnary)) (snd encP encUnary) []))
    id' (range.comp hp)
  exact hres.of_enc_eq fun _ => rfl

/-- `listSwapRows` is computable in polynomial time. -/
theorem computableInPolyTime_listSwapRows :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × ℕ) × ℕ => listSwapRows p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList (encList encIntBin))) encUnary) encUnary)
      (encList (encList encIntBin)) := by
  let encMat := encList (encList encIntBin)
  let encP := encPair (encPair (encPair encUnary encMat) encUnary) encUnary
  have hp : ComputableInPolyTime (fun p : ((ℕ × List (List ℤ)) × ℕ) × ℕ => p.1.1.1) encP encUnary :=
    (fst encUnary encMat).comp ((fst _ encUnary).comp (fst _ encUnary))
  have hB : ComputableInPolyTime (fun p : ((ℕ × List (List ℤ)) × ℕ) × ℕ => p.1.1.2) encP encMat :=
    (snd encUnary encMat).comp ((fst _ encUnary).comp (fst _ encUnary))
  have hi : ComputableInPolyTime (fun p : ((ℕ × List (List ℤ)) × ℕ) × ℕ => p.1.2) encP encUnary :=
    (snd _ encUnary).comp (fst _ encUnary)
  have hj : ComputableInPolyTime (fun p : ((ℕ × List (List ℤ)) × ℕ) × ℕ => p.2) encP encUnary :=
    snd _ encUnary
  have hres := mapWith
    ((unary_beq (snd encP encUnary) (hi.comp (fst encP encUnary))).ite
      (listGetDWithInput (hB.comp (fst encP encUnary)) (hj.comp (fst encP encUnary)) [])
      ((unary_beq (snd encP encUnary) (hj.comp (fst encP encUnary))).ite
        (listGetDWithInput (hB.comp (fst encP encUnary)) (hi.comp (fst encP encUnary)) [])
        (listGetDWithInput (hB.comp (fst encP encUnary)) (snd encP encUnary) [])))
    id' (range.comp hp)
  exact hres.of_enc_eq fun _ => rfl

/-- `listReduceStep` is computable in polynomial time. -/
theorem computableInPolyTime_listReduceStep :
    ComputableInPolyTime
      (fun p : (((ℕ × List (List ℚ)) × List (List ℤ)) × ℕ) × ℕ =>
        listReduceStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary (encList (encList encRat)))
        (encList (encList encIntBin))) encUnary) encUnary)
      (encList (encList encIntBin)) := by
  let encMatQ := encList (encList encRat)
  let encMatZ := encList (encList encIntBin)
  let encP := encPair (encPair (encPair (encPair encUnary encMatQ) encMatZ) encUnary) encUnary
  have hp : ComputableInPolyTime
      (fun p : (((ℕ × List (List ℚ)) × List (List ℤ)) × ℕ) × ℕ => p.1.1.1.1) encP encUnary :=
    (fst encUnary encMatQ).comp ((fst _ encMatZ).comp ((fst _ encUnary).comp (fst _ encUnary)))
  have hG : ComputableInPolyTime
      (fun p : (((ℕ × List (List ℚ)) × List (List ℤ)) × ℕ) × ℕ => p.1.1.1.2) encP encMatQ :=
    (snd encUnary encMatQ).comp ((fst _ encMatZ).comp ((fst _ encUnary).comp (fst _ encUnary)))
  have hB : ComputableInPolyTime
      (fun p : (((ℕ × List (List ℚ)) × List (List ℤ)) × ℕ) × ℕ => p.1.1.2) encP encMatZ :=
    (snd _ encMatZ).comp ((fst _ encUnary).comp (fst _ encUnary))
  have hi : ComputableInPolyTime
      (fun p : (((ℕ × List (List ℚ)) × List (List ℤ)) × ℕ) × ℕ => p.1.2) encP encUnary :=
    (snd _ encUnary).comp (fst _ encUnary)
  have hj : ComputableInPolyTime
      (fun p : (((ℕ × List (List ℚ)) × List (List ℤ)) × ℕ) × ℕ => p.2) encP encUnary :=
    snd _ encUnary
  have hbiQ := mapWith
    (rat_intCast.comp
      (listGetDWithInput (fst (encList encIntBin) encUnary) (snd (encList encIntBin) encUnary) 0))
    (listGetDWithInput hB hi []) (range.comp hp)
  have hr := computableInPolyTime_ratRound.comp
    (computableInPolyTime_listProjCoeff.comp ((hp.prod (listGetDWithInput hG hj [])).prod hbiQ))
  exact (computableInPolyTime_listSubRow.comp
    ((((hp.prod hB).prod hi).prod hj).prod hr)).of_enc_eq fun p =>
      congrArg encMatZ rfl

/-- `listReduceRowStepClamped` is computable in polynomial time. -/
theorem computableInPolyTime_listReduceRowStepClamped :
    ComputableInPolyTime
      (fun p : (((((ℕ × ℕ) × List (List ℚ)) × ℕ) × ℕ) × List (List ℤ)) × ℕ =>
        listReduceRowStepClamped p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2
          p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair (encPair encUnary encUnary)
        (encList (encList encRat))) encUnary) encUnary) (encList (encList encIntBin))) encUnary)
      (encList (encList encIntBin)) := by
  let encMatQ := encList (encList encRat)
  let encMatZ := encList (encList encIntBin)
  let encP := encPair (encPair (encPair (encPair (encPair (encPair encUnary encUnary)
    encMatQ) encUnary) encUnary) encMatZ) encUnary
  have hM : ComputableInPolyTime
      (fun p : (((((ℕ × ℕ) × List (List ℚ)) × ℕ) × ℕ) × List (List ℤ)) × ℕ => p.1.1.1.1.1.1)
      encP encUnary := (fst encUnary encUnary).comp ((fst _ encMatQ).comp ((fst _ encUnary).comp
        ((fst _ encUnary).comp ((fst _ encMatZ).comp (fst _ encUnary)))))
  have hp : ComputableInPolyTime
      (fun p : (((((ℕ × ℕ) × List (List ℚ)) × ℕ) × ℕ) × List (List ℤ)) × ℕ => p.1.1.1.1.1.2)
      encP encUnary := (snd encUnary encUnary).comp ((fst _ encMatQ).comp ((fst _ encUnary).comp
        ((fst _ encUnary).comp ((fst _ encMatZ).comp (fst _ encUnary)))))
  have hG : ComputableInPolyTime
      (fun p : (((((ℕ × ℕ) × List (List ℚ)) × ℕ) × ℕ) × List (List ℤ)) × ℕ => p.1.1.1.1.2)
      encP encMatQ := (snd _ encMatQ).comp ((fst _ encUnary).comp ((fst _ encUnary).comp
        ((fst _ encMatZ).comp (fst _ encUnary))))
  have hi : ComputableInPolyTime
      (fun p : (((((ℕ × ℕ) × List (List ℚ)) × ℕ) × ℕ) × List (List ℤ)) × ℕ => p.1.1.1.2)
      encP encUnary := (snd _ encUnary).comp ((fst _ encUnary).comp ((fst _ encMatZ).comp
        (fst _ encUnary)))
  have ht : ComputableInPolyTime
      (fun p : (((((ℕ × ℕ) × List (List ℚ)) × ℕ) × ℕ) × List (List ℤ)) × ℕ => p.1.1.2)
      encP encUnary := (snd _ encUnary).comp ((fst _ encMatZ).comp (fst _ encUnary))
  have hB : ComputableInPolyTime
      (fun p : (((((ℕ × ℕ) × List (List ℚ)) × ℕ) × ℕ) × List (List ℤ)) × ℕ => p.1.2)
      encP encMatZ := (snd _ encMatZ).comp (fst _ encUnary)
  have hs : ComputableInPolyTime
      (fun p : (((((ℕ × ℕ) × List (List ℚ)) × ℕ) × ℕ) × List (List ℤ)) × ℕ => p.2)
      encP encUnary := snd _ encUnary
  have hB' := computableInPolyTime_listReduceStep.comp
    ((((hp.prod hG).prod hB).prod hi).prod (unary_sub' (unary_sub' ht (const 1)) hs))
  exact ((computableInPolyTime_matIntSizeOk.comp (hM.prod hB)).ite
    ((computableInPolyTime_matIntSizeOk.comp (hM.prod hB')).ite hB' hB) hB).of_enc_eq fun p =>
    congrArg encMatZ rfl

end LLLOps

/-- `listReduceRowClamped` is computable in polynomial time. -/
theorem computableInPolyTime_listReduceRowClamped :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List ℚ)) × ℕ) × ℕ) × List (List ℤ) =>
        listReduceRowClamped p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair encUnary encUnary)
        (encList (encList encRat))) encUnary) encUnary) (encList (encList encIntBin)))
      (encList (encList encIntBin)) := by
  let encMatQ := encList (encList encRat)
  let encMatZ := encList (encList encIntBin)
  let encPar := encPair (encPair (encPair (encPair encUnary encUnary) encMatQ) encUnary) encUnary
  let encP := encPair encPar encMatZ
  have hM : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List ℚ)) × ℕ) × ℕ) × List (List ℤ) => p.1.1.1.1.1)
      encP encUnary := (fst encUnary encUnary).comp ((fst _ encMatQ).comp ((fst _ encUnary).comp
        ((fst _ encUnary).comp (fst encPar encMatZ))))
  have hp : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List ℚ)) × ℕ) × ℕ) × List (List ℤ) => p.1.1.1.1.2)
      encP encUnary := (snd encUnary encUnary).comp ((fst _ encMatQ).comp ((fst _ encUnary).comp
        ((fst _ encUnary).comp (fst encPar encMatZ))))
  have ht : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List ℚ)) × ℕ) × ℕ) × List (List ℤ) => p.1.2) encP encUnary :=
    (snd _ encUnary).comp (fst encPar encMatZ)
  have hB : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List ℚ)) × ℕ) × ℕ) × List (List ℤ) => p.2) encP encMatZ :=
    snd encPar encMatZ
  let sz (p : ((((ℕ × ℕ) × List (List ℚ)) × ℕ) × ℕ) × List (List ℤ)) : ℕ :=
    let W := (encList (encList encIntBin) p.2).length
    W + p.1.1.1.1.2 * (2 * ((p.1.1.1.1.2 + W) * (2 * (p.1.1.1.1.1 + 1) + 1)) + 1)
  have hsz_pb : PolyBounded (fun p => (encP p).length) sz := by
    have hW := (encoding_length encMatZ).comp hB
    have h2 : ComputableInPolyTime
        (fun p : ((((ℕ × ℕ) × List (List ℚ)) × ℕ) × ℕ) × List (List ℤ) =>
          p.1.1.1.1.2 * (2 * ((p.1.1.1.1.2 + (encList (encList encIntBin) p.2).length) *
            (2 * (p.1.1.1.1.1 + 1) + 1)) + 1)) encP encUnary :=
      unary_mul' hp (unary_add' (unary_mul' (const 2)
        (unary_mul' (unary_add' hp hW) (unary_add' (unary_mul' (const 2)
          (unary_add' hM (const 1))) (const 1)))) (const 1))
    exact hW.polyBounded.add h2.polyBounded
  refine ((foldlWith_spec (encA := encUnary) (encB := encMatZ) (encL := encList encUnary)
    (encP := encPar)
    (par := Prod.fst) (list := fun p => List.range p.1.2) (init := Prod.snd)
    (step := fun par B s => listReduceRowStepClamped par.1.1.1.1 par.1.1.1.2 par.1.1.2 par.1.2
      par.2 B s)
    (fst encPar encMatZ) (range.comp ht) hB computableInPolyTime_listReduceRowStepClamped
    (fun p _ B =>
      B = p.2 ∨ (B.length = p.1.1.1.1.2 ∧
        (∀ row ∈ B, row.length ≤ p.1.1.1.1.2 + (encList (encList encIntBin) p.2).length) ∧
        matIntSizeOk p.1.1.1.1.1 B = true))
    (fun _ => Or.inl rfl)
    (fun p _ B s _ hinv => by
      rw [listReduceRowStepClamped_eq]; dsimp only
      split_ifs with h1 h2
      · right
        refine ⟨by simp [listReduceStep_eq, listSubRow_eq], fun row hr => ?_, h2⟩
        simp only [listReduceStep_eq, listSubRow_eq, List.mem_map, List.mem_range] at hr
        obtain ⟨idx, _, rfl⟩ := hr
        split_ifs
        · simp
        · by_cases hidx : idx < B.length
          · rw [List.getD_eq_getElem _ _ hidx]
            rcases hinv with rfl | ⟨_, hrl, _⟩
            · have h1 := SizedListEncoding.length_elem_le (encA := encList encIntBin)
                (encL := encList (encList encIntBin)) p.2 _ (List.getElem_mem hidx)
              have h2 := SizedListEncoding.length_le (encA := encIntBin)
                (encL := encList encIntBin) p.2[idx]
              omega
            · exact hrl _ (List.getElem_mem hidx)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hidx)]; simp
      · exact hinv
      · exact hinv)
    hsz_pb
    (fun p _ B _ hinv => by
      dsimp only [sz, encMatZ]
      rcases hinv with rfl | ⟨hBl, hBr, hBok⟩
      · omega
      · have h := length_encList_int_of_matIntSizeOk (le_of_eq hBl) hBr hBok
        omega)).1).of_enc_eq fun _ => rfl

section ExchangeAndLLLStep

attribute [local irreducible] encRat encIntBin encNat encUnary encList encPair encBool

/-- `listExchangeCond` is computable in polynomial time. -/
theorem computableInPolyTime_listExchangeCond :
    ComputableInPolyTime
      (fun p : (((ℕ × List (List ℚ)) × List (List ℤ)) × ℕ) × ℕ =>
        listExchangeCond p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary (encList (encList encRat)))
        (encList (encList encIntBin))) encUnary) encUnary)
      encBool := by
  let encMatQ := encList (encList encRat)
  let encMatZ := encList (encList encIntBin)
  let encP := encPair (encPair (encPair (encPair encUnary encMatQ) encMatZ) encUnary) encUnary
  have hp : ComputableInPolyTime
      (fun p : (((ℕ × List (List ℚ)) × List (List ℤ)) × ℕ) × ℕ => p.1.1.1.1) encP encUnary :=
    (fst encUnary encMatQ).comp ((fst _ encMatZ).comp ((fst _ encUnary).comp (fst _ encUnary)))
  have hG : ComputableInPolyTime
      (fun p : (((ℕ × List (List ℚ)) × List (List ℤ)) × ℕ) × ℕ => p.1.1.1.2) encP encMatQ :=
    (snd encUnary encMatQ).comp ((fst _ encMatZ).comp ((fst _ encUnary).comp (fst _ encUnary)))
  have hB : ComputableInPolyTime
      (fun p : (((ℕ × List (List ℚ)) × List (List ℤ)) × ℕ) × ℕ => p.1.1.2) encP encMatZ :=
    (snd _ encMatZ).comp ((fst _ encUnary).comp (fst _ encUnary))
  have hi : ComputableInPolyTime
      (fun p : (((ℕ × List (List ℚ)) × List (List ℤ)) × ℕ) × ℕ => p.1.2) encP encUnary :=
    (snd _ encUnary).comp (fst _ encUnary)
  have hj : ComputableInPolyTime
      (fun p : (((ℕ × List (List ℚ)) × List (List ℤ)) × ℕ) × ℕ => p.2) encP encUnary :=
    snd _ encUnary
  have hGi := listGetDWithInput hG hi []
  have hGj := listGetDWithInput hG hj []
  have hgi := computableInPolyTime_ratDot.comp ((hp.prod hGi).prod hGi)
  have hgj := computableInPolyTime_ratDot.comp ((hp.prod hGj).prod hGj)
  have hbjQ := mapWith
    (rat_intCast.comp
      (listGetDWithInput (fst (encList encIntBin) encUnary) (snd (encList encIntBin) encUnary) 0))
    (listGetDWithInput hB hj []) (range.comp hp)
  have hmu := computableInPolyTime_listProjCoeff.comp ((hp.prod hGi).prod hbjQ)
  exact (rat_le' (rat_mul' (const (3 / 4 : ℚ)) hgi)
    (rat_add' hgj (rat_mul' (rat_mul' hmu hmu) hgi))).of_enc_eq fun p =>
      congrArg encBool rfl

/-- `listLLLStepClamped` is computable in polynomial time. -/
theorem computableInPolyTime_listLLLStepClamped :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (List (List ℤ) × ℕ)) × ℕ =>
        listLLLStepClamped p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary)
        (encPair (encList (encList encIntBin)) encUnary)) encUnary)
      (encPair (encList (encList encIntBin)) encUnary) := by
  let encMatZ := encList (encList encIntBin)
  let encSt := encPair encMatZ encUnary
  let encP := encPair (encPair (encPair encUnary encUnary) encSt) encUnary
  have hM : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (List (List ℤ) × ℕ)) × ℕ => p.1.1.1)
      encP encUnary := (fst encUnary encUnary).comp ((fst _ encSt).comp (fst _ encUnary))
  have hp : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (List (List ℤ) × ℕ)) × ℕ => p.1.1.2)
      encP encUnary := (snd encUnary encUnary).comp ((fst _ encSt).comp (fst _ encUnary))
  have hst : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (List (List ℤ) × ℕ)) × ℕ => p.1.2)
      encP encSt := (snd _ encSt).comp (fst _ encUnary)
  have hB := (fst encMatZ encUnary).comp hst
  have hk := (snd encMatZ encUnary).comp hst
  have hkm1 := unary_sub' hk (const 1)
  have hkp1 := unary_add' hk (const 1)
  have hG := computableInPolyTime_listGSRowsClamped.comp ((hM.prod hp).prod hB)
  have hB1 := computableInPolyTime_listReduceStep.comp ((((hp.prod hG).prod hB).prod hk).prod hkm1)
  have hBred := computableInPolyTime_listReduceRowClamped.comp
    (((((hM.prod hp).prod hG).prod hk).prod hkm1).prod hB1)
  have hBsw := computableInPolyTime_listSwapRows.comp (((hp.prod hB1).prod hkm1).prod hk)
  have hEx := computableInPolyTime_listExchangeCond.comp
    ((((hp.prod hG).prod hB1).prod hkm1).prod hk)
  have hres :=
    (unary_lt' hk hp).ite
      ((unary_beq hk (const 0)).ite (hB.prod (const 1))
        ((bool_not.comp (computableInPolyTime_matIntSizeOk.comp (hM.prod hB))).ite hst
          ((bool_not.comp (computableInPolyTime_matIntSizeOk.comp (hM.prod hB1))).ite hst
            (hEx.ite
              ((computableInPolyTime_matIntSizeOk.comp (hM.prod hBred)).ite (hBred.prod hkp1) hst)
              ((computableInPolyTime_matIntSizeOk.comp (hM.prod hBsw)).ite (hBsw.prod hkm1) hst)))))
      hst
  exact hres.of_enc_eq fun p => congrArg encSt (by
    rcases p with ⟨⟨⟨M, n⟩, B, k⟩, idx⟩
    rw [listLLLStepClamped_eq]
    dsimp only [Function.comp_apply]
    by_cases hlt : k < n
    · simp only [hlt, decide_true, ↓reduceIte]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte])

end ExchangeAndLLLStep

/-- `listLLLClamped` is computable in polynomial time. -/
theorem computableInPolyTime_listLLLClamped :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List (List ℤ) => listLLLClamped p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encList (encList encIntBin)))
      (encList (encList encIntBin)) := by
  let encMatZ := encList (encList encIntBin)
  let encP := encPair (encPair (encPair encUnary encUnary) encUnary) encMatZ
  have hM : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (List ℤ) => p.1.1.1)
      encP encUnary := (fst encUnary encUnary).comp ((fst _ encUnary).comp (fst _ encMatZ))
  have hp : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (List ℤ) => p.1.1.2)
      encP encUnary := (snd encUnary encUnary).comp ((fst _ encUnary).comp (fst _ encMatZ))
  have hfuel : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (List ℤ) => p.1.2)
      encP encUnary := (snd _ encUnary).comp (fst _ encMatZ)
  have hB : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (List ℤ) => p.2) encP encMatZ :=
    snd _ encMatZ
  have hB0Row : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × List (List ℤ)) × ℕ =>
        (List.range q.1.1.1.2).map fun j => (q.1.2.getD q.2 []).getD j 0)
      (encPair encP encUnary) (encList encIntBin) :=
    mapWith
      (listGetDWithInput (fst (encList encIntBin) encUnary) (snd (encList encIntBin) encUnary) 0)
      (listGetDWithInput (hB.comp (fst encP encUnary)) (snd encP encUnary) [])
      (range.comp (hp.comp (fst encP encUnary)))
  have hB0 := mapWith hB0Row id' (range.comp hp)
  let sz (p : ((ℕ × ℕ) × ℕ) × List (List ℤ)) : ℕ :=
    let B0 := (List.range p.1.1.2).map fun i =>
      (List.range p.1.1.2).map fun j => (p.2.getD i []).getD j 0
    2 * ((encList (encList encIntBin) B0).length +
      p.1.1.2 * (2 * (p.1.1.2 * (2 * (p.1.1.1 + 1) + 1)) + 1)) + 1 + p.1.1.2
  have hsz_pb : PolyBounded (fun p => (encP p).length) sz := by
    have h1 := ((encoding_length encMatZ).comp hB0).polyBounded
    have h2 : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × ℕ) × List (List ℤ) =>
          p.1.1.2 * (2 * (p.1.1.2 * (2 * (p.1.1.1 + 1) + 1)) + 1)) encP encUnary :=
      unary_mul' hp (unary_add' (unary_mul' (const 2)
        (unary_mul' hp (unary_add' (unary_mul' (const 2)
          (unary_add' hM (const 1))) (const 1)))) (const 1))
    exact (((PolyBounded.const 2).mul (h1.add h2.polyBounded)).add (.const 1)).add hp.polyBounded
  have hfold := (foldlWith_spec (encA := encUnary) (encB := encPair encMatZ encUnary)
    (encL := encList encUnary) (encP := encPair encUnary encUnary)
    (par := fun p : ((ℕ × ℕ) × ℕ) × List (List ℤ) => (p.1.1.1, p.1.1.2))
    (list := fun p => List.range p.1.2)
    (init := fun p =>
      ((List.range p.1.1.2).map fun i =>
        (List.range p.1.1.2).map fun j => (p.2.getD i []).getD j 0, 0))
    (step := fun par st idx => listLLLStepClamped par.1 par.2 st idx)
    (hM.prod hp) (range.comp hfuel) (hB0.prod (const 0))
    computableInPolyTime_listLLLStepClamped
    (fun p _ st =>
      st.2 ≤ p.1.1.2 ∧ st.1.length = p.1.1.2 ∧ (∀ row ∈ st.1, row.length = p.1.1.2) ∧
        (st.1 = ((List.range p.1.1.2).map fun i =>
          (List.range p.1.1.2).map fun j => (p.2.getD i []).getD j 0) ∨
          matIntSizeOk p.1.1.1 st.1 = true))
    (fun p => ⟨Nat.zero_le _, by simp, fun row hr => by
        simp only [List.mem_map, List.mem_range] at hr
        obtain ⟨_, _, rfl⟩ := hr; simp,
      Or.inl rfl⟩)
    (fun p _ st _ _ ⟨hk_le, hBl, hBr, hBs⟩ => by
      rcases st with ⟨B, k⟩
      rw [listLLLStepClamped_eq]; dsimp only
      have hsub_rect : ∀ (M : List (List ℤ)) (i j : ℕ) (r : ℤ),
          M.length = p.1.1.2 → (∀ row ∈ M, row.length = p.1.1.2) →
          (listSubRow p.1.1.2 M i j r).length = p.1.1.2 ∧
            ∀ row ∈ listSubRow p.1.1.2 M i j r, row.length = p.1.1.2 := fun M i j r hMl hMr => by
        refine ⟨by simp [listSubRow_eq], fun row hr => ?_⟩
        simp only [listSubRow_eq, List.mem_map, List.mem_range] at hr
        obtain ⟨idx, hidx, rfl⟩ := hr
        split_ifs
        · simp
        · rw [List.getD_eq_getElem _ _ (by omega)]; exact hMr _ (List.getElem_mem (by omega))
      have hred_step_rect : ∀ (G : List (List ℚ)) (M : List (List ℤ)) (i j : ℕ),
          M.length = p.1.1.2 → (∀ row ∈ M, row.length = p.1.1.2) →
          (listReduceStep p.1.1.2 G M i j).length = p.1.1.2 ∧
            ∀ row ∈ listReduceStep p.1.1.2 G M i j, row.length = p.1.1.2 :=
        fun G M i j hMl hMr => hsub_rect M i j _ hMl hMr
      have hswap_rect : ∀ (M : List (List ℤ)) (i j : ℕ),
          i < p.1.1.2 → j < p.1.1.2 →
          M.length = p.1.1.2 → (∀ row ∈ M, row.length = p.1.1.2) →
          (listSwapRows p.1.1.2 M i j).length = p.1.1.2 ∧
            ∀ row ∈ listSwapRows p.1.1.2 M i j, row.length = p.1.1.2 :=
        fun M i j hi hj hMl hMr => by
          refine ⟨by simp [listSwapRows_eq], fun row hr => ?_⟩
          simp only [listSwapRows_eq, List.mem_map, List.mem_range] at hr
          obtain ⟨idx, hidx, rfl⟩ := hr
          split_ifs
          · rw [List.getD_eq_getElem _ _ (by omega)]; exact hMr _ (List.getElem_mem (by omega))
          · rw [List.getD_eq_getElem _ _ (by omega)]; exact hMr _ (List.getElem_mem (by omega))
          · rw [List.getD_eq_getElem _ _ (by omega)]; exact hMr _ (List.getElem_mem (by omega))
      have hred_rect : ∀ (G : List (List ℚ)) (i t : ℕ) (M : List (List ℤ)),
          M.length = p.1.1.2 → (∀ row ∈ M, row.length = p.1.1.2) →
          (listReduceRowClamped p.1.1.1 p.1.1.2 G i t M).length = p.1.1.2 ∧
            ∀ row ∈ listReduceRowClamped p.1.1.1 p.1.1.2 G i t M, row.length = p.1.1.2 := by
        intro G i t M hMl hMr
        rw [listReduceRowClamped_eq]
        have hgo : ∀ (L : List ℕ) (acc : List (List ℤ)),
            acc.length = p.1.1.2 → (∀ row ∈ acc, row.length = p.1.1.2) →
            (L.foldl (listReduceRowStepClamped p.1.1.1 p.1.1.2 G i t) acc).length = p.1.1.2 ∧
            ∀ row ∈ L.foldl (listReduceRowStepClamped p.1.1.1 p.1.1.2 G i t) acc,
              row.length = p.1.1.2 := by
          intro L; induction L with
          | nil => intro acc h1 h2; exact ⟨h1, h2⟩
          | cons x tl ih =>
            intro acc h1 h2
            refine ih _ ?_ ?_
            · rw [listReduceRowStepClamped_eq]; dsimp only
              split_ifs
              · exact (hred_step_rect G acc i (t - 1 - x) h1 h2).1
              · exact h1
              · exact h1
            · rw [listReduceRowStepClamped_eq]; dsimp only
              split_ifs
              · exact (hred_step_rect G acc i (t - 1 - x) h1 h2).2
              · exact h2
              · exact h2
        exact hgo _ M hMl hMr
      split_ifs with hlt hk0 hok hok1 hex hok2 hok3
      · exact ⟨by omega, hBl, hBr, hBs⟩
      · exact ⟨hk_le, hBl, hBr, hBs⟩
      · exact ⟨hk_le, hBl, hBr, hBs⟩
      · have h1 := hred_step_rect (listGSRowsClamped p.1.1.1 p.1.1.2 B) B k (k - 1) hBl hBr
        have h3 := hred_rect (listGSRowsClamped p.1.1.1 p.1.1.2 B) k (k - 1) _ h1.1 h1.2
        exact ⟨by omega, h3.1, h3.2, Or.inr hok2⟩
      · exact ⟨hk_le, hBl, hBr, hBs⟩
      · have h1 := hred_step_rect (listGSRowsClamped p.1.1.1 p.1.1.2 B) B k (k - 1) hBl hBr
        have h3 := hswap_rect _ (k - 1) k (by omega) hlt h1.1 h1.2
        exact ⟨by omega, h3.1, h3.2, Or.inr hok3⟩
      · exact ⟨hk_le, hBl, hBr, hBs⟩
      · exact ⟨hk_le, hBl, hBr, hBs⟩)
    hsz_pb
    (fun p _ st _ ⟨hk_le, hBl, hBr, hBs⟩ => by
      dsimp only [sz, encMatZ]
      rw [length_encPair, encUnary_apply, List.length_replicate]
      rcases hBs with heq | hok
      · rw [heq]; omega
      · have h := length_encList_int_of_matIntSizeOk (le_of_eq hBl)
          (fun row hr => le_of_eq (hBr row hr)) hok
        omega)).1
  exact ((fst encMatZ encUnary).comp hfold).of_enc_eq fun p =>
    congrArg encMatZ rfl

/-! ### Babai Nearest-Plane, Squared-Norm Sum, and LLL Swap Budget -/

section NearestPlaneStep

attribute [local irreducible] encRat encIntBin encNat encUnary encList encPair encBool

/-- `listNearestPlaneStepClamped` is computable in polynomial time. -/
theorem computableInPolyTime_listNearestPlaneStepClamped :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List ℚ)) × List (List ℤ)) × List ℤ) × ℕ =>
        listNearestPlaneStepClamped p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair encUnary encUnary) (encList (encList encRat)))
        (encList (encList encIntBin))) (encList encIntBin)) encUnary)
      (encList encIntBin) := by
  let encMatQ := encList (encList encRat)
  let encMatZ := encList (encList encIntBin)
  let encP := encPair (encPair (encPair (encPair (encPair encUnary encUnary)
    encMatQ) encMatZ) (encList encIntBin)) encUnary
  have hM : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List ℚ)) × List (List ℤ)) × List ℤ) × ℕ => p.1.1.1.1.1)
      encP encUnary := (fst encUnary encUnary).comp ((fst _ encMatQ).comp ((fst _ encMatZ).comp
        ((fst _ (encList encIntBin)).comp (fst _ encUnary))))
  have hp : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List ℚ)) × List (List ℤ)) × List ℤ) × ℕ => p.1.1.1.1.2)
      encP encUnary := (snd encUnary encUnary).comp ((fst _ encMatQ).comp ((fst _ encMatZ).comp
        ((fst _ (encList encIntBin)).comp (fst _ encUnary))))
  have hG : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List ℚ)) × List (List ℤ)) × List ℤ) × ℕ => p.1.1.1.2)
      encP encMatQ := (snd _ encMatQ).comp ((fst _ encMatZ).comp ((fst _ (encList encIntBin)).comp
        (fst _ encUnary)))
  have hB : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List ℚ)) × List (List ℤ)) × List ℤ) × ℕ => p.1.1.2)
      encP encMatZ := (snd _ encMatZ).comp ((fst _ (encList encIntBin)).comp (fst _ encUnary))
  have hr : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List ℚ)) × List (List ℤ)) × List ℤ) × ℕ => p.1.2)
      encP (encList encIntBin) := (snd _ (encList encIntBin)).comp (fst _ encUnary)
  have hs : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List ℚ)) × List (List ℤ)) × List ℤ) × ℕ => p.2)
      encP encUnary := snd _ encUnary
  have hk := unary_sub' (unary_sub' hp (const 1)) hs
  have hrQ := mapWith
    (rat_intCast.comp
      (listGetDWithInput (fst (encList encIntBin) encUnary) (snd (encList encIntBin) encUnary) 0))
    hr (range.comp hp)
  have hc := computableInPolyTime_ratRound.comp
    (computableInPolyTime_listProjCoeff.comp ((hp.prod (listGetDWithInput hG hk [])).prod hrQ))
  have hbk := listGetDWithInput hB hk []
  have hr' := mapWith
    (intBin_sub'
      (listGetDWithInput (hr.comp (fst encP encUnary)) (snd encP encUnary) 0)
      (intBin_mul' (hc.comp (fst encP encUnary))
        (listGetDWithInput (hbk.comp (fst encP encUnary)) (snd encP encUnary) 0)))
    id' (range.comp hp)
  exact ((computableInPolyTime_vecIntSizeOk.comp (hM.prod hr)).ite
    ((computableInPolyTime_vecIntSizeOk.comp (hM.prod hr')).ite hr' hr) hr).of_enc_eq fun p =>
    congrArg (encList encIntBin) rfl

end NearestPlaneStep

/-- `listNearestPlaneClamped` is computable in polynomial time. -/
theorem computableInPolyTime_listNearestPlaneClamped :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List ℤ)) × List ℤ =>
        listNearestPlaneClamped p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encList (encList encIntBin)))
        (encList encIntBin))
      (encList encIntBin) := by
  let encMatQ := encList (encList encRat)
  let encMatZ := encList (encList encIntBin)
  let encP := encPair (encPair (encPair encUnary encUnary) encMatZ) (encList encIntBin)
  have hM : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (List ℤ)) × List ℤ => p.1.1.1)
      encP encUnary :=
    (fst encUnary encUnary).comp ((fst _ encMatZ).comp (fst _ (encList encIntBin)))
  have hp : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (List ℤ)) × List ℤ => p.1.1.2)
      encP encUnary :=
    (snd encUnary encUnary).comp ((fst _ encMatZ).comp (fst _ (encList encIntBin)))
  have hB : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (List ℤ)) × List ℤ => p.1.2)
      encP encMatZ := (snd _ encMatZ).comp (fst _ (encList encIntBin))
  have ht : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (List ℤ)) × List ℤ => p.2)
      encP (encList encIntBin) := snd _ (encList encIntBin)
  have hG := computableInPolyTime_listGSRowsClamped.comp ((hM.prod hp).prod hB)
  have hr0 := mapWith
    (listGetDWithInput (fst (encList encIntBin) encUnary) (snd (encList encIntBin) encUnary) 0)
    ht (range.comp hp)
  let sz (p : ((ℕ × ℕ) × List (List ℤ)) × List ℤ) : ℕ :=
    let r0 := (List.range p.1.1.2).map fun l => p.2.getD l 0
    (encList encIntBin r0).length + p.1.1.2 * (2 * (p.1.1.1 + 1) + 1)
  have hsz_pb : PolyBounded (fun p => (encP p).length) sz := by
    have h1 := ((encoding_length (encList encIntBin)).comp hr0).polyBounded
    have h2 : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List (List ℤ)) × List ℤ => p.1.1.2 * (2 * (p.1.1.1 + 1) + 1))
        encP encUnary :=
      unary_mul' hp (unary_add' (unary_mul' (const 2) (unary_add' hM (const 1))) (const 1))
    exact h1.add h2.polyBounded
  have hr := (foldlWith_spec (encA := encUnary) (encB := encList encIntBin)
    (encL := encList encUnary)
    (encP := encPair (encPair (encPair encUnary encUnary) encMatQ) encMatZ)
    (par := fun p : ((ℕ × ℕ) × List (List ℤ)) × List ℤ =>
      (((p.1.1.1, p.1.1.2), listGSRowsClamped p.1.1.1 p.1.1.2 p.1.2), p.1.2))
    (list := fun p => List.range p.1.1.2)
    (init := fun p => (List.range p.1.1.2).map fun l => p.2.getD l 0)
    (step := fun par r s => listNearestPlaneStepClamped par.1.1.1 par.1.1.2 par.1.2 par.2 r s)
    (((hM.prod hp).prod hG).prod hB) (range.comp hp) hr0
    computableInPolyTime_listNearestPlaneStepClamped
    (fun p _ r =>
      r.length = p.1.1.2 ∧
        (r = ((List.range p.1.1.2).map fun l => p.2.getD l 0) ∨ vecIntSizeOk p.1.1.1 r = true))
    (fun _ => ⟨by simp, Or.inl rfl⟩)
    (fun p _ r _ _ ⟨hrl, hrs⟩ => by
      rw [listNearestPlaneStepClamped_eq]; dsimp only
      split_ifs with h1 h2
      · exact ⟨by simp, Or.inr h2⟩
      · exact ⟨hrl, hrs⟩
      · exact ⟨hrl, hrs⟩)
    hsz_pb
    (fun p _ r _ ⟨hrl, hrs⟩ => by
      dsimp only [sz]
      rcases hrs with rfl | hok
      · omega
      · have h := length_encList_int_of_vecIntSizeOk (le_of_eq hrl) hok
        omega)).1
  have hres := mapWith
    (intBin_sub'
      (listGetDWithInput (ht.comp (fst encP encUnary)) (snd encP encUnary) 0)
      (listGetDWithInput (hr.comp (fst encP encUnary)) (snd encP encUnary) 0))
    id' (range.comp hp)
  exact hres.of_enc_eq fun p => congrArg (encList encIntBin) (by
    rfl)

section SqNormAndBudget

attribute [local irreducible] encIntBin encNat encUnary encList encPair

/-- `listSqNormSum` is computable in polynomial time (output in binary `encNat`). -/
theorem computableInPolyTime_listSqNormSum :
    ComputableInPolyTime (fun p : ℕ × List (List ℤ) => listSqNormSum p.1 p.2)
      (encPair encUnary (encList (encList encIntBin))) encNat := by
  let encMatZ := encList (encList encIntBin)
  let encP := encPair encUnary encMatZ
  let encQ := encPair encP encUnary
  have hp : ComputableInPolyTime (fun p : ℕ × List (List ℤ) => p.1) encP encUnary :=
    fst encUnary encMatZ
  have hB : ComputableInPolyTime (fun p : ℕ × List (List ℤ) => p.2) encP encMatZ :=
    snd encUnary encMatZ
  have hinner : ComputableInPolyTime
      (fun q : (ℕ × List (List ℤ)) × ℕ =>
        (List.range q.1.1).foldl (fun s j =>
          let z := (q.1.2.getD q.2 []).getD j 0
          s + z * z) (0 : ℤ))
      encQ encIntBin := by
    have hz := listGetDWithInput
      (listGetDWithInput (hB.comp ((fst encP encUnary).comp (fst encQ encUnary)))
        ((snd encP encUnary).comp (fst encQ encUnary)) [])
      (snd encQ encUnary) 0
    exact computableInPolyTime_intSumRange (hp.comp (fst encP encUnary)) (intBin_mul' hz hz)
  exact (intBin_toNat.comp (computableInPolyTime_intSumRange hp hinner)).of_enc_eq fun _ => rfl

/-- `lllSwapBudget` is computable in polynomial time (with unary `p`, binary `S`, unary output). -/
theorem computableInPolyTime_lllSwapBudget :
    ComputableInPolyTime (fun p : ℕ × ℕ => lllSwapBudget p.1 p.2)
      (encPair encUnary encNat) encUnary :=
  (unary_mul'
    (unary_mul' (const 3) (unary_add' (binary_size.comp (snd encUnary encNat)) (const 1)))
    (unary_div' (unary_mul' (fst encUnary encNat) (unary_sub' (fst encUnary encNat) (const 1)))
      (const 2))).of_enc_eq fun _ => rfl

end SqNormAndBudget

end

end Papers.arxiv_2312_01804
