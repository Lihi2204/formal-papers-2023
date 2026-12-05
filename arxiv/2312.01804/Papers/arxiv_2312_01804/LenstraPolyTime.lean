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

public import Papers.arxiv_2312_01804.LenstraPolyTimeHelpers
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
# Polynomial-Time Computability of the Clamped Lenstra ILP Decider

This module proves `computableInPolyTime_lenstraDecider`: the budgeted fixed-dimension ILP decider
`lenstraDecider : IntLinearSystem × ℕ → Bool` is computable in polynomial time under
`encPair encIntLinearSystem encUnary` and `encBool`.
-/

namespace Papers.arxiv_2312_01804

public section

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Polynomial-Time Node Expansion, Worklist Step, and `lenstraDecider` -/

section ExpandAndWorklistStep

attribute [local irreducible] encRat encIntBin encNat encUnary encList encPair encOption encBool
  encIntLinearSystem

private theorem pt_expand_B :
    ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × IntLinearSystem => p.1.1.1.1)
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encIntLinearSystem)
      encUnary :=
  (fst encUnary encUnary).comp ((fst _ encUnary).comp ((fst _ encUnary).comp (fst _ _)))

private theorem pt_expand_bud :
    ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × IntLinearSystem => p.1.1.1.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encIntLinearSystem)
      encUnary :=
  (snd encUnary encUnary).comp ((fst _ encUnary).comp ((fst _ encUnary).comp (fst _ _)))

private theorem pt_expand_R :
    ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × IntLinearSystem => p.1.1.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encIntLinearSystem)
      encUnary :=
  (snd _ encUnary).comp ((fst _ encUnary).comp (fst _ _))

private theorem pt_expand_V :
    ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × IntLinearSystem => p.1.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encIntLinearSystem)
      encUnary :=
  (snd _ encUnary).comp (fst _ _)

private theorem pt_expand_cur :
    ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × IntLinearSystem => p.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encIntLinearSystem)
      encIntLinearSystem :=
  snd _ _

private theorem computableInPolyTime_lenstraExpandCase2a :
    ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × IntLinearSystem) × List ℤ =>
        let n := q.1.2.numVars
        let v0 := (enumVertices q.1.1.1.1.1 q.1.1.1.1.2 q.1.2).headD []
        let (U, _Uinv, g) := euclidUnimodular n q.2
        if g == 0 then (false, [])
        else
          let rhsQ := (List.range n).foldl (fun acc j =>
            acc + (q.2.getD j 0 : ℚ) * v0.getD j 0) 0
          if rhsQ.den == 1 && rhsQ.num % g == 0 then
            let z := rhsQ.num / g
            let child := substituteSlice q.1.2 U z
            if sysSizeOk q.1.1.1.1.1 q.1.1.1.2 q.1.1.2 child then (false, [child])
            else (false, [])
          else (false, []))
      (encPair (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
        encIntLinearSystem) (encList encIntBin))
      (encPair encBool (encList encIntLinearSystem)) := by
  let encMatZ := encList (encList encIntBin)
  let encPar := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  let encP := encPair encPar encIntLinearSystem
  let encQ := encPair encP (encList encIntBin)
  let encOut := encPair encBool (encList encIntLinearSystem)
  have hB := pt_expand_B
  have hbud := pt_expand_bud
  have hR := pt_expand_R
  have hV := pt_expand_V
  have hcur := pt_expand_cur
  have hp := computableInPolyTime_intLinearSystem_numVars.comp hcur
  have hverts := computableInPolyTime_enumVertices.comp ((hB.prod hbud).prod hcur)
  have hv0 := listHeadDWithInput hverts (const (encOut := encList encRat) ([] : List ℚ))
  have heuc := computableInPolyTime_euclidUnimodular.comp
    ((hp.comp (fst encP _)).prod (snd encP _))
  have hU := (fst encMatZ _).comp heuc
  have hg := (snd encMatZ encIntBin).comp ((snd encMatZ _).comp heuc)
  have hrhsQ := computableInPolyTime_ratSumRange (hp.comp (fst encP _))
    (rat_mul'
      (rat_intCast.comp (listGetDWithInput ((snd encP _).comp (fst encQ encUnary))
        (snd encQ encUnary) 0))
      (listGetDWithInput (hv0.comp ((fst encP _).comp (fst encQ encUnary)))
        (snd encQ encUnary) 0))
  have hden1 : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × IntLinearSystem) × List ℤ =>
        ((List.range q.1.2.numVars).foldl (fun acc j =>
          acc + (q.2.getD j 0 : ℚ) *
            ((enumVertices q.1.1.1.1.1 q.1.1.1.1.2 q.1.2).headD []).getD j 0) 0).den == 1)
      encQ encBool :=
    (binary_le' (rat_den.comp hrhsQ) (const (encOut := encNat) 1)).of_enc_eq fun q =>
      congrArg encBool (by
        dsimp only [Function.comp_apply]
        set x : ℚ := (List.range q.1.2.numVars).foldl (fun acc j =>
          acc + (q.2.getD j 0 : ℚ) *
            ((enumVertices q.1.1.1.1.1 q.1.1.1.1.2 q.1.2).headD []).getD j 0) 0
        change (x.den == 1) = decide (x.den ≤ 1)
        have hpos := x.pos
        by_cases h1 : x.den = 1
        · simp [h1]
        · have hgt : 1 < x.den := by omega
          simp [beq_false_of_ne h1, not_le_of_gt hgt])
  have hmod0 := intBin_isZero.comp (intBin_mod' (rat_num.comp hrhsQ) hg)
  have hz := intBin_div' (rat_num.comp hrhsQ) hg
  have hchild := computableInPolyTime_substituteSlice.comp
    (((hcur.comp (fst encP _)).prod hU).prod hz)
  have hchOk := computableInPolyTime_sysSizeOk.comp
    ((((hB.comp (fst encP _)).prod (hR.comp (fst encP _))).prod (hV.comp (fst encP _))).prod
      hchild)
  have hres :=
    (intBin_isZero.comp hg).ite (const (encOut := encOut) (false, ([] : List IntLinearSystem)))
      ((bool_and' hden1 hmod0).ite
        (hchOk.ite
          ((const (encOut := encBool) false).prod
            ((cons encIntLinearSystem).comp
              (hchild.prod (const (encOut := encList encIntLinearSystem) []))))
          (const (encOut := encOut) (false, ([] : List IntLinearSystem))))
        (const (encOut := encOut) (false, ([] : List IntLinearSystem))))
  exact hres.of_enc_eq fun q => congrArg encOut (by
    dsimp only [Function.comp_apply]
    have h1 : ∀ z : ℤ, decide (z = 0) = (z == 0) := fun z => by apply Bool.eq_iff_iff.mpr; simp
    simp only [h1])

private def case2bBary (n : ℕ) (vs : List (List ℚ)) : List ℚ :=
  (List.range n).map fun r =>
    ((List.range (n + 1)).foldl (fun acc k => acc + (vs.getD k []).getD r 0) 0) /
      ((n + 1 : ℕ) : ℚ)

private theorem computableInPolyTime_case2bBary :
    ComputableInPolyTime (fun p : ℕ × List (List ℚ) => case2bBary p.1 p.2)
      (encPair encUnary (encList (encList encRat))) (encList encRat) := by
  let encMatQ := encList (encList encRat)
  let encU := encPair (encPair encUnary encMatQ) encUnary
  have u1 : ComputableInPolyTime (fun u : (ℕ × List (List ℚ)) × ℕ => u.1.1) encU encUnary :=
    (fst encUnary encMatQ).comp (fst _ encUnary)
  have u2 : ComputableInPolyTime (fun u : (ℕ × List (List ℚ)) × ℕ => u.1.2) encU encMatQ :=
    (snd encUnary encMatQ).comp (fst _ encUnary)
  have u3 : ComputableInPolyTime (fun u : (ℕ × List (List ℚ)) × ℕ => u.2) encU encUnary :=
    snd (encPair encUnary encMatQ) encUnary
  have hbaryEntry := rat_div'
    (computableInPolyTime_ratSumRange (unary_add' u1 (const 1))
      (listGetDWithInput
        (listGetDWithInput (u2.comp (fst encU encUnary)) (snd encU encUnary) [])
        (u3.comp (fst encU encUnary)) 0))
    (rat_natCast.comp (unary_to_binary.comp (unary_add' u1 (const 1))))
  exact (mapWith hbaryEntry id' (range.comp (fst encUnary encMatQ))).of_enc_eq fun _ => rfl

private def case2bLRows (n D_L : ℕ) (B_mat : List (List ℚ)) : List (List ℤ) :=
  (List.range n).map fun j =>
    (List.range n).map fun r => ((D_L : ℚ) * (B_mat.getD r []).getD j 0).num

private theorem computableInPolyTime_case2bLRows :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℚ) => case2bLRows p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) (encList (encList encRat)))
      (encList (encList encIntBin)) := by
  let encMatQ := encList (encList encRat)
  let encP := encPair (encPair encUnary encNat) encMatQ
  let encU := encPair encP encUnary
  have up : ComputableInPolyTime (fun u : ((ℕ × ℕ) × List (List ℚ)) × ℕ => u.1.1.1)
      encU encUnary := (fst encUnary encNat).comp ((fst _ encMatQ).comp (fst _ encUnary))
  have uD : ComputableInPolyTime (fun u : ((ℕ × ℕ) × List (List ℚ)) × ℕ => (u.1.1.2 : ℚ))
      encU encRat := rat_natCast.comp ((snd encUnary encNat).comp ((fst _ encMatQ).comp
        (fst _ encUnary)))
  have uB : ComputableInPolyTime (fun u : ((ℕ × ℕ) × List (List ℚ)) × ℕ => u.1.2)
      encU encMatQ := (snd (encPair encUnary encNat) encMatQ).comp (fst _ encUnary)
  have uj : ComputableInPolyTime (fun u : ((ℕ × ℕ) × List (List ℚ)) × ℕ => u.2)
      encU encUnary := snd encP encUnary
  have hLrow := mapWith
    (rat_num.comp (rat_mul' (uD.comp (fst encU encUnary))
      (listGetDWithInput
        (listGetDWithInput (uB.comp (fst encU encUnary)) (snd encU encUnary) [])
        (uj.comp (fst encU encUnary)) 0)))
    id' (range.comp up)
  exact (mapWith hLrow id' (range.comp ((fst encUnary encNat).comp (fst _ encMatQ)))).of_enc_eq
    fun _ => rfl

private def case2bBRed (maxBits n D_L : ℕ) (B_mat : List (List ℚ)) : List (List ℤ) :=
  let L_rows := case2bLRows n D_L B_mat
  let lllFuelCap := n + 2 * (3 * (maxBits + 1) * (n * (n - 1) / 2) + 1)
  let lllFuel := min lllFuelCap (n + 2 * (lllSwapBudget n (listSqNormSum n L_rows) + 1))
  listLLLClamped maxBits n lllFuel L_rows

private theorem computableInPolyTime_case2bBRed :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (List ℚ) =>
        case2bBRed p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encNat) (encList (encList encRat)))
      (encList (encList encIntBin)) := by
  let encMatQ := encList (encList encRat)
  let encP := encPair (encPair (encPair encUnary encUnary) encNat) encMatQ
  have hB : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (List ℚ) => p.1.1.1)
      encP encUnary := (fst encUnary encUnary).comp ((fst _ encNat).comp (fst _ encMatQ))
  have hp : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (List ℚ) => p.1.1.2)
      encP encUnary := (snd encUnary encUnary).comp ((fst _ encNat).comp (fst _ encMatQ))
  have hD : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (List ℚ) => p.1.2)
      encP encNat := (snd (encPair encUnary encUnary) encNat).comp (fst _ encMatQ)
  have hBm : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (List ℚ) => p.2)
      encP encMatQ := snd _ encMatQ
  have hLrows := computableInPolyTime_case2bLRows.comp ((hp.prod hD).prod hBm)
  have hfuelCap := unary_add' hp
    (unary_mul' (const 2) (unary_add'
      (unary_mul' (unary_mul' (const 3) (unary_add' hB (const 1)))
        (unary_div' (unary_mul' hp (unary_sub' hp (const 1))) (const 2))) (const 1)))
  have hfuel := unary_min' hfuelCap
    (unary_add' hp (unary_mul' (const 2)
      (unary_add'
        (computableInPolyTime_lllSwapBudget.comp
          (hp.prod (computableInPolyTime_listSqNormSum.comp (hp.prod hLrows))))
        (const 1))))
  exact (computableInPolyTime_listLLLClamped.comp (((hB.prod hp).prod hfuel).prod hLrows)).of_enc_eq
    fun _ => rfl

private def case2bUQ (n D_L : ℕ) (A_simp : List (List ℚ)) (B_red : List (List ℤ)) :
    List (List ℚ) :=
  let U_cols_Q := (List.range n).map fun k =>
    (ratMatMulVec n A_simp ((List.range n).map fun r =>
      ((B_red.getD k []).getD r 0 : ℚ))).map fun q => q / (D_L : ℚ)
  (List.range n).map fun r => (List.range n).map fun k => (U_cols_Q.getD k []).getD r 0

private theorem computableInPolyTime_case2bUQ :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (List ℚ)) × List (List ℤ) =>
        case2bUQ p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encNat) (encList (encList encRat)))
        (encList (encList encIntBin)))
      (encList (encList encRat)) := by
  let encMatQ := encList (encList encRat)
  let encMatZ := encList (encList encIntBin)
  let encP := encPair (encPair (encPair encUnary encNat) encMatQ) encMatZ
  have hp : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (List ℚ)) × List (List ℤ) => p.1.1.1)
      encP encUnary := (fst encUnary encNat).comp ((fst _ encMatQ).comp (fst _ encMatZ))
  have hDq : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (List ℚ)) × List (List ℤ) =>
      (p.1.1.2 : ℚ)) encP encRat :=
    rat_natCast.comp ((snd encUnary encNat).comp ((fst _ encMatQ).comp (fst _ encMatZ)))
  have hA : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (List ℚ)) × List (List ℤ) => p.1.2)
      encP encMatQ := (snd (encPair encUnary encNat) encMatQ).comp (fst _ encMatZ)
  have hBr : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (List ℚ)) × List (List ℤ) => p.2)
      encP encMatZ := snd _ encMatZ
  have hvec := mapWith
    (rat_intCast.comp (listGetDWithInput (fst (encList encIntBin) encUnary)
      (snd (encList encIntBin) encUnary) 0))
    (listGetDWithInput (hBr.comp (fst encP encUnary)) (snd encP encUnary) [])
    (range.comp (hp.comp (fst encP encUnary)))
  have hUcol := mapWith (rat_div' (snd encRat encRat) (fst encRat encRat))
    (hDq.comp (fst encP encUnary))
    (computableInPolyTime_ratMatMulVec.comp
      (((hp.comp (fst encP encUnary)).prod (hA.comp (fst encP encUnary))).prod hvec))
  have hUcolsQ := mapWith hUcol id' (range.comp hp)
  let encV := encPair (encPair encUnary encMatQ) encUnary
  have hUrow := mapWith
    (listGetDWithInput
      (listGetDWithInput (((snd encUnary encMatQ).comp (fst _ encUnary)).comp
        (fst encV encUnary)) (snd encV encUnary) [])
      ((snd (encPair encUnary encMatQ) encUnary).comp (fst encV encUnary)) 0)
    id' (range.comp ((fst encUnary encMatQ).comp (fst _ encUnary)))
  exact (mapWith hUrow (hp.prod hUcolsQ) (range.comp hp)).of_enc_eq fun _ => rfl

private def case2bSlices (maxBits budget maxRows maxVars : ℕ) (cur : IntLinearSystem)
    (bary : List ℚ) (U_Z : List (List ℤ)) (Uinv_Q : List (List ℚ)) :
    Bool × List IntLinearSystem :=
  let n := cur.numVars
  let ct_last := (List.range n).foldl (fun acc j =>
    acc + (Uinv_Q.getD (n - 1) []).getD j 0 * bary.getD j 0) 0
  let expCap := min n (budget.size + 1)
  let W := min budget (n * n * (n + 1) * 2 ^ expCap)
  let lo : ℤ := ⌊ct_last⌋ - (W : ℤ)
  let numSlices := 2 * W + 2
  let children := ((List.range numSlices).map fun s =>
    substituteSlice cur U_Z (lo + (s : ℤ))).filter (sysSizeOk maxBits maxRows maxVars)
  (false, children)

private theorem computableInPolyTime_case2bSlices :
    ComputableInPolyTime
      (fun s : ((((((ℕ × ℕ) × ℕ) × ℕ) × IntLinearSystem) × List ℚ) × List (List ℤ)) ×
          List (List ℚ) =>
        case2bSlices s.1.1.1.1.1.1.1 s.1.1.1.1.1.1.2 s.1.1.1.1.1.2 s.1.1.1.1.2 s.1.1.1.2
          s.1.1.2 s.1.2 s.2)
      (encPair (encPair (encPair (encPair (encPair (encPair (encPair encUnary encUnary) encUnary)
        encUnary) encIntLinearSystem) (encList encRat)) (encList (encList encIntBin)))
        (encList (encList encRat)))
      (encPair encBool (encList encIntLinearSystem)) := by
  let encMatQ := encList (encList encRat)
  let encMatZ := encList (encList encIntBin)
  let encPar := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  let encP := encPair encPar encIntLinearSystem
  let encS1 := encPair encP (encList encRat)
  let encS2 := encPair encS1 encMatZ
  let encS := encPair encS2 encMatQ
  have hP : ComputableInPolyTime (fun s : _ => s.1.1.1) encS encP :=
    (fst encP (encList encRat)).comp ((fst encS1 encMatZ).comp (fst encS2 encMatQ))
  have hB : ComputableInPolyTime (fun s : _ => s.1.1.1.1.1.1.1) encS encUnary :=
    (fst encUnary encUnary).comp ((fst _ encUnary).comp ((fst _ encUnary).comp
      ((fst encPar encIntLinearSystem).comp hP)))
  have hbud : ComputableInPolyTime (fun s : _ => s.1.1.1.1.1.1.2) encS encUnary :=
    (snd encUnary encUnary).comp ((fst _ encUnary).comp ((fst _ encUnary).comp
      ((fst encPar encIntLinearSystem).comp hP)))
  have hR : ComputableInPolyTime (fun s : _ => s.1.1.1.1.1.2) encS encUnary :=
    (snd (encPair encUnary encUnary) encUnary).comp ((fst _ encUnary).comp
      ((fst encPar encIntLinearSystem).comp hP))
  have hV : ComputableInPolyTime (fun s : _ => s.1.1.1.1.2) encS encUnary :=
    (snd (encPair (encPair encUnary encUnary) encUnary) encUnary).comp
      ((fst encPar encIntLinearSystem).comp hP)
  have hcur : ComputableInPolyTime (fun s : _ => s.1.1.1.2) encS encIntLinearSystem :=
    (snd encPar encIntLinearSystem).comp hP
  have hp := computableInPolyTime_intLinearSystem_numVars.comp hcur
  have hbary : ComputableInPolyTime (fun s : _ => s.1.1.2) encS (encList encRat) :=
    (snd encP (encList encRat)).comp ((fst encS1 encMatZ).comp (fst encS2 encMatQ))
  have hUZ : ComputableInPolyTime (fun s : _ => s.1.2) encS encMatZ :=
    (snd encS1 encMatZ).comp (fst encS2 encMatQ)
  have hUinv : ComputableInPolyTime (fun s : _ => s.2) encS encMatQ := snd encS2 encMatQ
  have hct := computableInPolyTime_ratSumRange hp
    (rat_mul'
      (listGetDWithInput
        (listGetDWithInput (hUinv.comp (fst encS encUnary))
          (unary_sub' (hp.comp (fst encS encUnary)) (const 1)) [])
        (snd encS encUnary) 0)
      (listGetDWithInput (hbary.comp (fst encS encUnary)) (snd encS encUnary) 0))
  have hexpCap := unary_min' hp
    (unary_add' (binary_size.comp (unary_to_binary.comp hbud)) (const 1))
  have hW := binary_min_unary' hbud
    (binary_mul'
      (unary_to_binary.comp
        (unary_mul' (unary_mul' hp hp) (unary_add' hp (const 1))))
      (binary_two_pow.comp hexpCap))
  have hlo := intBin_sub' (rat_floor' hct) (intBin_natCast_unary.comp hW)
  have hnum := unary_add' (unary_mul' (const 2) hW) (const 2)
  have hrawCh := mapWith
    (computableInPolyTime_substituteSlice.comp
      (((hcur.comp (fst encS encUnary)).prod (hUZ.comp (fst encS encUnary))).prod
        (intBin_add' (hlo.comp (fst encS encUnary))
          (intBin_natCast_unary.comp (snd encS encUnary)))))
    id' (range.comp hnum)
  have hch := filterWith computableInPolyTime_sysSizeOk ((hB.prod hR).prod hV) hrawCh
  refine ((const (encOut := encBool) false).prod hch).of_enc_eq fun s =>
    congrArg (encPair encBool (encList encIntLinearSystem)) ?_
  have hlift : ∀ (l : List ℕ) (f : ℤ → IntLinearSystem),
      List.map f (do let a ← l; pure (a : ℤ)) = l.map (fun idx : ℕ => f (idx : ℤ)) := by
    intro l f
    induction l with
    | nil => rfl
    | cons x xs ih =>
      change f (x : ℤ) :: List.map f (do let a ← xs; pure (a : ℤ)) = _
      rw [ih]; rfl
  dsimp only [Function.comp_apply, case2bSlices]
  congr 1; congr 1
  exact hlift _ _

private theorem computableInPolyTime_lenstraCase2bBody :
    ComputableInPolyTime
      (fun r : (((((ℕ × ℕ) × ℕ) × ℕ) × IntLinearSystem) × List (List ℚ)) × List (List ℚ) =>
        let p := r.1.1
        let vs := r.1.2
        let B_mat := r.2
        let n := p.2.numVars
        let A_simp := simplexMatList n vs
        let bary := case2bBary n vs
        let t_Q := ratMatMulVec n B_mat bary
        let D_L := commonDenClamped p.1.1.1.1 B_mat t_Q
        let t_Z := (List.range n).map fun row => ((D_L : ℚ) * t_Q.getD row 0).num
        let B_red := case2bBRed p.1.1.1.1 n D_L B_mat
        let y_Z := listNearestPlaneClamped p.1.1.1.1 n B_red t_Z
        let y_Q := (List.range n).map fun row => (y_Z.getD row 0 : ℚ)
        let x0_Q := (ratMatMulVec n A_simp y_Q).map fun x => x / (D_L : ℚ)
        let x0_Z := x0_Q.map Rat.num
        if x0_Q.all (fun x => x.den == 1) && checkIntPoint p.2 x0_Z then (true, [])
        else
          let U_Q := case2bUQ n D_L A_simp B_red
          let U_Z := U_Q.map fun row => row.map Rat.num
          match ratInv p.1.1.1.1 n U_Q with
          | none => (false, [])
          | some Uinv_Q => case2bSlices p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 bary U_Z Uinv_Q)
      (encPair (encPair (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
        encIntLinearSystem) (encList (encList encRat))) (encList (encList encRat)))
      (encPair encBool (encList encIntLinearSystem)) := by
  let encMatQ := encList (encList encRat)
  let encPar := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  let encP := encPair encPar encIntLinearSystem
  let encQ := encPair encP encMatQ
  let encR := encPair encQ encMatQ
  let encOut := encPair encBool (encList encIntLinearSystem)
  have hP : ComputableInPolyTime (fun r : _ => r.1.1) encR encP :=
    (fst encP encMatQ).comp (fst encQ encMatQ)
  have hB : ComputableInPolyTime (fun r : _ => r.1.1.1.1.1.1) encR encUnary :=
    (fst encUnary encUnary).comp ((fst _ encUnary).comp ((fst _ encUnary).comp
      ((fst encPar encIntLinearSystem).comp hP)))
  have hcur : ComputableInPolyTime (fun r : _ => r.1.1.2) encR encIntLinearSystem :=
    (snd encPar encIntLinearSystem).comp hP
  have hp := computableInPolyTime_intLinearSystem_numVars.comp hcur
  have hvs : ComputableInPolyTime (fun r : _ => r.1.2) encR encMatQ :=
    (snd encP encMatQ).comp (fst encQ encMatQ)
  have hBmat : ComputableInPolyTime (fun r : _ => r.2) encR encMatQ := snd encQ encMatQ
  have hAsimp := computableInPolyTime_simplexMatList.comp (hp.prod hvs)
  have hbary := computableInPolyTime_case2bBary.comp (hp.prod hvs)
  have htQ := computableInPolyTime_ratMatMulVec.comp ((hp.prod hBmat).prod hbary)
  have hDL := computableInPolyTime_commonDenClamped.comp ((hB.prod hBmat).prod htQ)
  have hDLq := rat_natCast.comp hDL
  have htZ := mapWith
    (rat_num.comp (rat_mul' ((fst encRat (encList encRat)).comp (fst _ encUnary))
      (listGetDWithInput ((snd encRat (encList encRat)).comp (fst _ encUnary))
        (snd (encPair encRat (encList encRat)) encUnary) 0)))
    (hDLq.prod htQ) (range.comp hp)
  have hBred := computableInPolyTime_case2bBRed.comp (((hB.prod hp).prod hDL).prod hBmat)
  have hyZ := computableInPolyTime_listNearestPlaneClamped.comp (((hB.prod hp).prod hBred).prod htZ)
  have hyQ := mapWith
    (rat_intCast.comp (listGetDWithInput (fst (encList encIntBin) encUnary)
      (snd (encList encIntBin) encUnary) 0))
    hyZ (range.comp hp)
  have hx0Q := mapWith (rat_div' (snd encRat encRat) (fst encRat encRat)) hDLq
    (computableInPolyTime_ratMatMulVec.comp ((hp.prod hAsimp).prod hyQ))
  have hx0Z := mapWith (rat_num.comp (snd encBool encRat)) (const true) hx0Q
  have hdenTest : ComputableInPolyTime (fun x : Bool × ℚ => x.2.den == 1)
      (encPair encBool encRat) encBool :=
    (binary_le' (rat_den.comp (snd encBool encRat)) (const 1)).of_enc_eq fun x =>
      congrArg encBool (by
        have hpos := x.2.pos
        by_cases h1 : x.2.den = 1
        · simp [h1]
        · have hgt : 1 < x.2.den := by omega
          simp [beq_false_of_ne h1, not_le_of_gt hgt])
  have hx0Den1 := allWith hdenTest (const true) hx0Q
  have hx0Chk := computableInPolyTime_checkIntPoint.comp (hcur.prod hx0Z)
  have hUQ := computableInPolyTime_case2bUQ.comp (((hp.prod hDL).prod hAsimp).prod hBred)
  have hUZ := mapWith
    (mapWith (rat_num.comp (snd encBool encRat)) (const true) (snd encBool (encList encRat)))
    (const true) hUQ
  have hinvU := computableInPolyTime_ratInv.comp ((hB.prod hp).prod hUQ)
  have hfar := optionElimWith hinvU
    (const (encOut := encOut) (false, ([] : List IntLinearSystem)))
    (computableInPolyTime_case2bSlices.comp
      ((((hP.comp (fst encR encMatQ)).prod (hbary.comp (fst encR encMatQ))).prod
        (hUZ.comp (fst encR encMatQ))).prod (snd encR encMatQ)))
  have hcomb := (bool_and' hx0Den1 hx0Chk).ite
    (const (encOut := encOut) (true, ([] : List IntLinearSystem))) hfar
  refine hcomb.of_enc_eq fun r => congrArg encOut ?_
  dsimp only [Function.comp_apply]
  split_ifs
  · rfl
  · cases ratInv r.1.1.1.1.1.1 r.1.1.2.numVars _ <;> rfl

private theorem computableInPolyTime_lenstraExpandCase2b :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × IntLinearSystem =>
        let verts := enumVertices p.1.1.1.1 p.1.1.1.2 p.2
        match findMaxSimplex p.1.1.1.1 p.1.1.1.2 p.2.numVars verts with
        | none => (false, [])
        | some vs =>
          let n := p.2.numVars
          let A_simp := simplexMatList n vs
          match ratInv p.1.1.1.1 n A_simp with
          | none => (false, [])
          | some B_mat =>
            let bary := (List.range n).map fun r =>
              ((List.range (n + 1)).foldl (fun acc k =>
                acc + (vs.getD k []).getD r 0) 0) / ((n + 1 : ℕ) : ℚ)
            let t_Q := ratMatMulVec n B_mat bary
            let D_L := commonDenClamped p.1.1.1.1 B_mat t_Q
            let L_rows := (List.range n).map fun j =>
              (List.range n).map fun r => ((D_L : ℚ) * (B_mat.getD r []).getD j 0).num
            let t_Z := (List.range n).map fun r => ((D_L : ℚ) * t_Q.getD r 0).num
            let lllFuelCap := n + 2 * (3 * (p.1.1.1.1 + 1) * (n * (n - 1) / 2) + 1)
            let lllFuel := min lllFuelCap (n + 2 * (lllSwapBudget n (listSqNormSum n L_rows) + 1))
            let B_red := listLLLClamped p.1.1.1.1 n lllFuel L_rows
            let y_Z := listNearestPlaneClamped p.1.1.1.1 n B_red t_Z
            let y_Q := (List.range n).map fun r => (y_Z.getD r 0 : ℚ)
            let x0_Q := (ratMatMulVec n A_simp y_Q).map fun q => q / (D_L : ℚ)
            let x0_Z := x0_Q.map Rat.num
            if x0_Q.all (fun q => q.den == 1) && checkIntPoint p.2 x0_Z then (true, [])
            else
              let U_cols_Q := (List.range n).map fun k =>
                (ratMatMulVec n A_simp ((List.range n).map fun r =>
                  ((B_red.getD k []).getD r 0 : ℚ))).map fun q => q / (D_L : ℚ)
              let U_Q := (List.range n).map fun r =>
                (List.range n).map fun k => (U_cols_Q.getD k []).getD r 0
              let U_Z := U_Q.map fun row => row.map Rat.num
              match ratInv p.1.1.1.1 n U_Q with
              | none => (false, [])
              | some Uinv_Q =>
                let ct_last := (List.range n).foldl (fun acc j =>
                  acc + (Uinv_Q.getD (n - 1) []).getD j 0 * bary.getD j 0) 0
                let expCap := min n (p.1.1.1.2.size + 1)
                let W := min p.1.1.1.2 (n * n * (n + 1) * 2 ^ expCap)
                let lo : ℤ := ⌊ct_last⌋ - (W : ℤ)
                let numSlices := 2 * W + 2
                let children := ((List.range numSlices).map fun s =>
                  substituteSlice p.2 U_Z (lo + (s : ℤ))).filter
                    (sysSizeOk p.1.1.1.1 p.1.1.2 p.1.2)
                (false, children))
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encIntLinearSystem)
      (encPair encBool (encList encIntLinearSystem)) := by
  let encMatQ := encList (encList encRat)
  let encPar := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  let encP := encPair encPar encIntLinearSystem
  let encOut := encPair encBool (encList encIntLinearSystem)
  have hB := pt_expand_B
  have hbud := pt_expand_bud
  have hcur := pt_expand_cur
  have hp := computableInPolyTime_intLinearSystem_numVars.comp hcur
  have hverts := computableInPolyTime_enumVertices.comp ((hB.prod hbud).prod hcur)
  have hsimp := computableInPolyTime_findMaxSimplex.comp (((hB.prod hbud).prod hp).prod hverts)
  have hinvA := computableInPolyTime_ratInv.comp
    (((hB.comp (fst encP encMatQ)).prod (hp.comp (fst encP encMatQ))).prod
      (computableInPolyTime_simplexMatList.comp ((hp.comp (fst encP encMatQ)).prod
        (snd encP encMatQ))))
  have hwithVs := optionElimWith hinvA
    (const (encOut := encOut) (false, ([] : List IntLinearSystem)))
    computableInPolyTime_lenstraCase2bBody
  have h := optionElimWith hsimp
    (const (encOut := encOut) (false, ([] : List IntLinearSystem))) hwithVs
  refine h.of_enc_eq fun p => congrArg encOut ?_
  dsimp only [Function.comp_apply]
  cases findMaxSimplex p.1.1.1.1 p.1.1.1.2 p.2.numVars
      (enumVertices p.1.1.1.1 p.1.1.1.2 p.2) with
  | none => rfl
  | some vs =>
    dsimp only [Option.elim]
    cases ratInv p.1.1.1.1 p.2.numVars (simplexMatList p.2.numVars vs) <;> rfl

/-- `lenstraExpandNode` is computable in polynomial time. -/
theorem computableInPolyTime_lenstraExpandNode :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × IntLinearSystem =>
        lenstraExpandNode p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encIntLinearSystem)
      (encPair encBool (encList encIntLinearSystem)) := by
  let encPar := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  let encP := encPair encPar encIntLinearSystem
  let encOut := encPair encBool (encList encIntLinearSystem)
  have hB := pt_expand_B
  have hbud := pt_expand_bud
  have hR := pt_expand_R
  have hV := pt_expand_V
  have hcur := pt_expand_cur
  have hp := computableInPolyTime_intLinearSystem_numVars.comp hcur
  have hrows := computableInPolyTime_intLinearSystem_rows.comp hcur
  have hszOk := computableInPolyTime_sysSizeOk.comp (((hB.prod hR).prod hV).prod hcur)
  have h0res := (allWith (intBin_le' (const (encOut := encIntBin) (0 : ℤ))
      ((snd (encList encIntBin) encIntBin).comp (snd encBool _))) (const true) hrows).prod
    (const (encOut := encList encIntLinearSystem) ([] : List IntLinearSystem))
  have h1res := (computableInPolyTime_solveOneVar.comp hcur).prod
    (const (encOut := encList encIntLinearSystem) ([] : List IntLinearSystem))
  have hverts := computableInPolyTime_enumVertices.comp ((hB.prod hbud).prod hcur)
  have hv0 := listHeadDWithInput hverts (const (encOut := encList encRat) ([] : List ℚ))
  have hdiffRow : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List ℚ) × List ℚ =>
        clearRowDenClamped q.1.1.1
          ((List.range q.1.1.2).map fun j => q.2.getD j 0 - q.1.2.getD j 0))
      (encPair (encPair (encPair encUnary encUnary) (encList encRat)) (encList encRat))
      (encList encRat) := by
    let encQ := encPair (encPair (encPair encUnary encUnary) (encList encRat)) (encList encRat)
    have qB : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℚ) × List ℚ => q.1.1.1) encQ encUnary :=
      (fst encUnary encUnary).comp ((fst _ (encList encRat)).comp (fst _ (encList encRat)))
    have qp : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℚ) × List ℚ => q.1.1.2) encQ encUnary :=
      (snd encUnary encUnary).comp ((fst _ (encList encRat)).comp (fst _ (encList encRat)))
    have qv0 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℚ) × List ℚ => q.1.2)
        encQ (encList encRat) := (snd _ (encList encRat)).comp (fst _ (encList encRat))
    have qv : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℚ) × List ℚ => q.2)
        encQ (encList encRat) := snd _ (encList encRat)
    have hsub := mapWith
      (rat_sub'
        (listGetDWithInput (qv.comp (fst encQ encUnary)) (snd encQ encUnary) 0)
        (listGetDWithInput (qv0.comp (fst encQ encUnary)) (snd encQ encUnary) 0))
      id' (range.comp qp)
    exact computableInPolyTime_clearRowDenClamped.comp (qB.prod hsub)
  have hdiffMat := mapWith hdiffRow ((hB.prod hp).prod hv0) hverts
  have hnull := computableInPolyTime_ratNullVec.comp ((hB.prod hp).prod hdiffMat)
  have hnullBranch := optionElimWith hnull computableInPolyTime_lenstraExpandCase2b
    computableInPolyTime_lenstraExpandCase2a
  have hcomb :=
    (bool_not.comp hszOk).ite (const (encOut := encOut) (false, ([] : List IntLinearSystem)))
      ((unary_beq hp (const (encOut := encUnary) 0)).ite h0res
        ((unary_beq hp (const (encOut := encUnary) 1)).ite h1res
          (((listIsEmpty' (encList encRat)).comp hverts).ite
            (const (encOut := encOut) (false, ([] : List IntLinearSystem)))
            hnullBranch)))
  refine hcomb.of_enc_eq fun p => congrArg encOut ?_
  rw [lenstraExpandNode_eq]
  dsimp only [Function.comp_apply]
  by_cases h1 : (!sysSizeOk p.1.1.1.1 p.1.1.2 p.1.2 p.2) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (p.2.numVars == 0) = true
    · simp only [h2, ↓reduceIte]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (p.2.numVars == 1) = true
      · simp only [h3, ↓reduceIte]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (enumVertices p.1.1.1.1 p.1.1.1.2 p.2).isEmpty = true
        · simp only [h4, ↓reduceIte]
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          cases ratNullVec p.1.1.1.1 p.2.numVars _ <;> rfl

/-- `lenstraWorklistStep` is computable in polynomial time. -/
theorem computableInPolyTime_lenstraWorklistStep :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × (Bool × List IntLinearSystem)) × ℕ =>
        lenstraWorklistStep p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
        (encPair encBool (encList encIntLinearSystem))) encUnary)
      (encPair encBool (encList encIntLinearSystem)) := by
  let encPar := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  let encS := encPair encBool (encList encIntLinearSystem)
  let encP := encPair (encPair encPar encS) encUnary
  have hpar : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × (Bool × List IntLinearSystem)) × ℕ => p.1.1)
      encP encPar := (fst encPar encS).comp (fst _ encUnary)
  have hbud : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × (Bool × List IntLinearSystem)) × ℕ => p.1.1.1.1.2)
      encP encUnary := (snd encUnary encUnary).comp ((fst _ encUnary).comp ((fst _ encUnary).comp
        hpar))
  have hst : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × (Bool × List IntLinearSystem)) × ℕ => p.1.2)
      encP encS := (snd encPar encS).comp (fst _ encUnary)
  have hfnd := (fst encBool (encList encIntLinearSystem)).comp hst
  have hstk := (snd encBool (encList encIntLinearSystem)).comp hst
  have hcur := listHeadDWithInput hstk (const (⟨0, []⟩ : IntLinearSystem))
  have hrest := (listTail encIntLinearSystem).comp hstk
  have hexp := computableInPolyTime_lenstraExpandNode.comp (hpar.prod hcur)
  have hnonempty := ((fst encBool (encList encIntLinearSystem)).comp hexp).ite
    (const (encOut := encS) (true, ([] : List IntLinearSystem)))
    ((const (encOut := encBool) false).prod (listTakeWithInput
      ((listAppend encIntLinearSystem).comp
        (((snd encBool (encList encIntLinearSystem)).comp hexp).prod hrest)) hbud))
  have hres := hfnd.ite (const (encOut := encS) (true, ([] : List IntLinearSystem)))
    (((listIsEmpty' encIntLinearSystem).comp hstk).ite
      (const (encOut := encS) (false, ([] : List IntLinearSystem))) hnonempty)
  exact hres.of_enc_eq fun p => congrArg encS (by
    rcases p with ⟨⟨⟨⟨⟨B, bud⟩, R⟩, V⟩, fnd, stk⟩, idx⟩
    rw [lenstraWorklistStep_eq]
    cases fnd
    · cases stk with
      | nil => rfl
      | cons cur rest =>
        dsimp only [Function.comp_apply, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.headD_cons, List.tail_cons]
        rfl
    · rfl)

end ExpandAndWorklistStep

/-- Every child system returned by `lenstraExpandNode` passes `sysSizeOk`. -/
private theorem lenstraExpandNode_children_sizeOk {maxBits budget maxRows maxVars : ℕ}
    {cur : IntLinearSystem} :
    ∀ c ∈ (lenstraExpandNode maxBits budget maxRows maxVars cur).2,
      sysSizeOk maxBits maxRows maxVars c = true := by
  intro c hc
  rw [lenstraExpandNode_eq] at hc
  split_ifs at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · by_cases hve : (enumVertices maxBits budget cur).isEmpty = true
    · simp only [hve, ↓reduceIte] at hc; simp at hc
    · simp only [hve, Bool.false_eq_true, ↓reduceIte] at hc
      cases hnull : ratNullVec maxBits cur.numVars _ with
      | some h =>
        rw [hnull] at hc
        dsimp only at hc
        rcases euclidUnimodular cur.numVars h with ⟨U, Uinv, g⟩
        split_ifs at hc with h1 h2 h3
        · simp at hc
        · simp only [List.mem_singleton] at hc; subst hc; exact h3
        · simp at hc
        · simp at hc
      | none =>
        rw [hnull] at hc
        dsimp only at hc
        cases hsimp : findMaxSimplex maxBits budget cur.numVars _ with
        | none => rw [hsimp] at hc; simp at hc
        | some vs =>
          rw [hsimp] at hc
          dsimp only at hc
          cases hinvA : ratInv maxBits cur.numVars _ with
          | none => rw [hinvA] at hc; simp at hc
          | some B_mat =>
            rw [hinvA] at hc
            dsimp only at hc
            split_ifs at hc
            · simp at hc
            · cases hinvU : ratInv maxBits cur.numVars _ with
              | none => rw [hinvU] at hc; simp at hc
              | some Uinv_Q =>
                rw [hinvU] at hc
                dsimp only at hc
                exact (List.mem_filter.mp hc).2

section LenstraDeciderMain

attribute [local irreducible] encIntBin encUnary encList encPair encBool encIntLinearSystem

/-- **Polynomial-Time Computability of Clamped Lenstra's Fixed-Dimension ILP Decider**:
`lenstraDecider : IntLinearSystem × ℕ → Bool` is computable in polynomial time when `budget` is
supplied in unary (`encUnary`). -/
theorem computableInPolyTime_lenstraDecider :
    ComputableInPolyTime lenstraDecider (encPair encIntLinearSystem encUnary) encBool := by
  let encRow := encPair (encList encIntBin) encIntBin
  let encP := encPair encIntLinearSystem encUnary
  let encS := encPair encBool (encList encIntLinearSystem)
  have hsys : ComputableInPolyTime (fun p : IntLinearSystem × ℕ => p.1) encP encIntLinearSystem :=
    fst encIntLinearSystem encUnary
  have hbud : ComputableInPolyTime (fun p : IntLinearSystem × ℕ => p.2) encP encUnary :=
    snd encIntLinearSystem encUnary
  have hmaxBits := unary_mul' hbud
    (unary_add' (computableInPolyTime_maxSysBits.comp hsys) (const (encOut := encUnary) 1))
  have hmaxRows := (length_list encRow).comp (computableInPolyTime_intLinearSystem_rows.comp hsys)
  have hmaxVars := computableInPolyTime_intLinearSystem_numVars.comp hsys
  have hnormRow : ComputableInPolyTime
      (fun q : ℕ × (List ℤ × ℤ) => ((List.range q.1).map fun j => q.2.1.getD j 0, q.2.2))
      (encPair encUnary encRow) encRow :=
    (mapWith
      (listGetDWithInput (fst (encList encIntBin) encUnary) (snd (encList encIntBin) encUnary) 0)
      ((fst (encList encIntBin) encIntBin).comp (snd encUnary encRow))
      (range.comp (fst encUnary encRow))).prod
      ((snd (encList encIntBin) encIntBin).comp (snd encUnary encRow))
  have hinitSys : ComputableInPolyTime
      (fun p : IntLinearSystem × ℕ =>
        IntLinearSystem.mk p.1.numVars (p.1.rows.map fun r =>
          ((List.range p.1.numVars).map fun j => r.1.getD j 0, r.2)))
      encP encIntLinearSystem :=
    computableInPolyTime_intLinearSystem_mk.comp
      (hmaxVars.prod
        (mapWith hnormRow hmaxVars (computableInPolyTime_intLinearSystem_rows.comp hsys)))
  let sysBound (p : IntLinearSystem × ℕ) : ℕ :=
    let B := p.2 * (maxSysBits p.1 + 1)
    let R := p.1.rows.length
    let V := p.1.numVars
    2 * V + 1 + R * (2 * (2 * (V * (2 * (B + 1) + 1)) + 1 + (B + 1)) + 1) +
      (encIntLinearSystem ⟨p.1.numVars, p.1.rows.map fun r =>
        ((List.range p.1.numVars).map fun j => r.1.getD j 0, r.2)⟩).length
  let sz (p : IntLinearSystem × ℕ) : ℕ :=
    3 + (p.2 + 1) * (2 * sysBound p + 1)
  have hsz_pb : PolyBounded (fun p => (encP p).length) sz := by
    have hinitLen := ((encoding_length encIntLinearSystem).comp hinitSys).polyBounded
    have hB_pb := hmaxBits.polyBounded
    have hR_pb := hmaxRows.polyBounded
    have hV_pb := hmaxVars.polyBounded
    have hsysB : PolyBounded (fun p => (encP p).length) sysBound := by
      have hinner : PolyBounded (fun p => (encP p).length)
          (fun p => 2 * (p.1.numVars * (2 * (p.2 * (maxSysBits p.1 + 1) + 1) + 1)) + 1 +
            (p.2 * (maxSysBits p.1 + 1) + 1)) :=
        (((PolyBounded.const 2).mul (hV_pb.mul (((PolyBounded.const 2).mul
          (hB_pb.add (.const 1))).add (.const 1)))).add (.const 1)).add (hB_pb.add (.const 1))
      exact ((((PolyBounded.const 2).mul hV_pb).add (.const 1)).add
        (hR_pb.mul (((PolyBounded.const 2).mul hinner).add (.const 1)))).add hinitLen
    exact (PolyBounded.const 3).add
      ((hbud.polyBounded.add (.const 1)).mul (((PolyBounded.const 2).mul hsysB).add (.const 1)))
  have hfold := (foldlWith_spec (encA := encUnary) (encB := encS) (encL := encList encUnary)
    (encP := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
    (par := fun p : IntLinearSystem × ℕ =>
      (((p.2 * (maxSysBits p.1 + 1), p.2), p.1.rows.length), p.1.numVars))
    (list := fun p => List.range p.2)
    (init := fun p =>
      (false, [⟨p.1.numVars, p.1.rows.map fun r =>
        ((List.range p.1.numVars).map fun j => r.1.getD j 0, r.2)⟩]))
    (step := fun par st idx => lenstraWorklistStep par.1.1.1 par.1.1.2 par.1.2 par.2 st idx)
    (((hmaxBits.prod hbud).prod hmaxRows).prod hmaxVars)
    (range.comp hbud)
    ((const (encOut := encBool) false).prod
      (((cons encIntLinearSystem).comp
        (hinitSys.prod (const (encOut := encList encIntLinearSystem) []))).of_enc_eq
        fun _ => congrArg (encList encIntLinearSystem) rfl))
    computableInPolyTime_lenstraWorklistStep
    (fun p _ st =>
      st.2.length ≤ p.2 + 1 ∧
      ∀ c ∈ st.2,
        c = ⟨p.1.numVars, p.1.rows.map fun r =>
          ((List.range p.1.numVars).map fun j => r.1.getD j 0, r.2)⟩ ∨
        sysSizeOk (p.2 * (maxSysBits p.1 + 1)) p.1.rows.length p.1.numVars c = true)
    (fun _ => ⟨by simp, fun c hc => by simp only [List.mem_singleton] at hc; exact Or.inl hc⟩)
    (fun p _ st _ _ ⟨_, hall⟩ => by
      rcases st with ⟨fnd, stk⟩
      rw [lenstraWorklistStep_eq]; dsimp only
      cases fnd
      · cases stk with
        | nil => exact ⟨by simp, fun _ h => by simp at h⟩
        | cons cur rest =>
          dsimp only
          rcases hres : lenstraExpandNode (p.2 * (maxSysBits p.1 + 1)) p.2
              p.1.rows.length p.1.numVars cur with ⟨f, ch⟩
          cases f
          · dsimp only
            refine ⟨le_trans (List.length_take_le _ _) (by omega), fun c hc => ?_⟩
            have hmem := List.mem_of_mem_take hc
            rcases List.mem_append.mp hmem with hch | hrest
            · right
              have hch' : c ∈ (lenstraExpandNode (p.2 * (maxSysBits p.1 + 1)) p.2
                  p.1.rows.length p.1.numVars cur).2 := by rw [hres]; exact hch
              exact lenstraExpandNode_children_sizeOk c hch'
            · exact hall c (List.mem_cons_of_mem cur hrest)
          · exact ⟨by simp, fun _ h => by simp at h⟩
      · exact ⟨by simp, fun _ h => by simp at h⟩)
    hsz_pb
    (fun p _ st _ ⟨hlen, hall⟩ => by
      dsimp only [encS, sz]
      rw [length_encPair, encBool_apply, List.length_singleton]
      have hel : ∀ c ∈ st.2, (encIntLinearSystem c).length ≤ sysBound p := fun c hc => by
        dsimp only [sysBound]
        rcases hall c hc with rfl | hok
        · omega
        · have h := length_encIntLinearSystem_of_sysSizeOk hok
          omega
      have hl := le_trans (length_encList_le encIntLinearSystem st.2 hel)
        (Nat.mul_le_mul_right _ hlen)
      omega)).1
  exact ((fst encBool (encList encIntLinearSystem)).comp hfold).of_enc_eq fun p =>
    congrArg encBool rfl

end LenstraDeciderMain

end

end Papers.arxiv_2312_01804
