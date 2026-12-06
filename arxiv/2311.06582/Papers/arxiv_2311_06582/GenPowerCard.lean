module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Raya, "Combinatory Array Logic with
   Sums", arXiv:2311.06582, https://arxiv.org/abs/2311.06582. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import Papers.arxiv_2311_06582.ArrayTheory
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_06582.IntegerBounds
import Papers.arxiv_2311_06582.Papadimitriou

/-!
# NP Membership of Generalised Powers with Cardinalities (`main.tex:169-171`)

This module proves polynomial-time computability of `checkRegionSig` and `checkGenPowerCard`,
completeness with polynomial witness-size bounds via `caratheodoryBound` and
`papadimitriou_small_solution`, and NP membership (`genPowerCard_mem_NP`) for the existential
theory of the generalised power `P((ℕ, LIA), ℕ)` with finite cardinalities, corresponding to the
second Theorem of Section 3 (`main.tex:169-171`) in Rodrigo Raya, *Combinatory Array Logic with
Sums* (`arXiv:2311.06582`).

## Main results

* `computableInPolyTime_checkRegionSig`: polynomial-time computability of Venn region checking.
* `computableInPolyTime_checkGenPowerCard`: polynomial-time computability of `checkGenPowerCard`.
* `genPowerCard_mem_NP`: **Theorem (`main.tex:169-171`)** — `GenPowerCardSat ∈ NP encGenPowerCard`.
* `genPowerCardSat_nondegenerate_witness`: unconditional non-degenerate satisfiable witness.
-/

open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open Finset Matrix

namespace Papers.arxiv_2311_06582

public section

private def decGenPowerCardWitness : Decoder encGenPowerCardWitness :=
  .pair
    (.pair (.list .nat) (.list .nat))
    (.pair (.pair .bits (.list .nat))
      (.list (.pair .bits (.pair .nat (.list .nat)))))

/-! #### Polynomial-time computability of `checkGenPowerCard` -/

theorem computableInPolyTime_checkRegionSig :
    ComputableInPolyTime
      (fun q : ((ℕ × List QFLIAFormula) × List ℕ) × (List Bool × List ℕ) =>
        checkRegionSig q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encPair encUnary (encList encQFLIA)) (encList encNat))
        (encPair encBits (encList encNat)))
      encBool := by
  let encQ := encPair (encPair (encPair encUnary (encList encQFLIA)) (encList encNat))
    (encPair encBits (encList encNat))
  have hnA : ComputableInPolyTime
      (fun q : ((ℕ × List QFLIAFormula) × List ℕ) × (List Bool × List ℕ) => q.1.1.1)
      encQ encUnary := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hSI : ComputableInPolyTime
      (fun q : ((ℕ × List QFLIAFormula) × List ℕ) × (List Bool × List ℕ) => q.1.1.2)
      encQ (encList encQFLIA) := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hparams : ComputableInPolyTime
      (fun q : ((ℕ × List QFLIAFormula) × List ℕ) × (List Bool × List ℕ) => q.1.2)
      encQ (encList encNat) := (snd _ _).comp (fst _ _)
  have hβ : ComputableInPolyTime
      (fun q : ((ℕ × List QFLIAFormula) × List ℕ) × (List Bool × List ℕ) => q.2.1)
      encQ encBits := (fst _ _).comp (snd _ _)
  have hvec : ComputableInPolyTime
      (fun q : ((ℕ × List QFLIAFormula) × List ℕ) × (List Bool × List ℕ) => q.2.2)
      encQ (encList encNat) := (snd _ _).comp (snd _ _)
  have h1 : ComputableInPolyTime
      (fun q : ((ℕ × List QFLIAFormula) × List ℕ) × (List Bool × List ℕ) =>
        decide (q.2.1.length = q.1.1.2.length))
      encQ encBool := unary_eq' (length_bits.comp hβ) ((length_list encQFLIA).comp hSI)
  have h2 : ComputableInPolyTime
      (fun q : ((ℕ × List QFLIAFormula) × List ℕ) × (List Bool × List ℕ) =>
        decide (q.2.2.length = q.1.1.1))
      encQ encBool := unary_eq' ((length_list encNat).comp hvec) hnA
  have hzip : ComputableInPolyTime
      (fun q : ((ℕ × List QFLIAFormula) × List ℕ) × (List Bool × List ℕ) => q.1.1.2.zipIdx)
      encQ (encList (encPair encQFLIA encUnary)) := (zipIdx encQFLIA).comp hSI
  have h3 : ComputableInPolyTime
      (fun q : ((ℕ × List QFLIAFormula) × List ℕ) × (List Bool × List ℕ) =>
        q.1.1.2.zipIdx.all fun θr => θr.1.eval (q.2.2 ++ q.1.2) == q.2.1.getD θr.2 false)
      encQ encBool := by
    apply allWithInput hzip
    let encQX := encPair encQ (encPair encQFLIA encUnary)
    have hvp : ComputableInPolyTime
        (fun x : (((ℕ × List QFLIAFormula) × List ℕ) × (List Bool × List ℕ)) ×
            (QFLIAFormula × ℕ) => x.1.2.2 ++ x.1.1.2)
        encQX (encList encNat) :=
      (listAppend encNat).comp ((hvec.comp (fst _ _)).prod (hparams.comp (fst _ _)))
    have hev : ComputableInPolyTime
        (fun x : (((ℕ × List QFLIAFormula) × List ℕ) × (List Bool × List ℕ)) ×
            (QFLIAFormula × ℕ) => x.2.1.eval (x.1.2.2 ++ x.1.1.2))
        encQX encBool :=
      computableInPolyTime_evalQFLIA.comp (((fst _ _).comp (snd _ _)).prod hvp)
    have hget : ComputableInPolyTime
        (fun x : (((ℕ × List QFLIAFormula) × List ℕ) × (List Bool × List ℕ)) ×
            (QFLIAFormula × ℕ) => x.1.2.1.getD x.2.2 false)
        encQX encBool :=
      bitsGetDWithInput (hβ.comp (fst _ _)) ((snd _ _).comp (snd _ _)) false
    exact (decide_eq' hev hget).of_enc_eq fun x => congrArg encBool (by
      cases (x.2.1.eval (x.1.2.2 ++ x.1.1.2)) <;> cases (x.1.2.1.getD x.2.2 false) <;> rfl)
  exact bool_and' (bool_and' h1 h2) h3

theorem computableInPolyTime_checkGenPowerCard :
    ComputableInPolyTime checkGenPowerCard
      (encPair encGenPowerCard encGenPowerCardWitness) encBool := by
  let encX := encPair encGenPowerCard encGenPowerCardWitness
  have hP : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness =>
        (((x.1.numArrays, x.1.numParams), (x.1.extraVars, x.1.setInterps)),
          ((x.1.cardExprs, x.1.inclusions), x.1.baFormula)))
      encX
      (encPair
        (encPair (encPair encUnary encUnary) (encPair encUnary (encList encQFLIA)))
        (encPair (encPair (encList encSetExpr) (encList (encPair encSetExpr encSetExpr))) encQFLIA))
          :=
    (of_eq fun _ => rfl).comp (fst _ _)
  have hnA : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness => x.1.numArrays)
      encX encUnary := (fst _ _).comp ((fst _ _).comp ((fst _ _).comp hP))
  have hnP : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness => x.1.numParams)
      encX encUnary := (snd _ _).comp ((fst _ _).comp ((fst _ _).comp hP))
  have hnE : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness => x.1.extraVars)
      encX encUnary := (fst _ _).comp ((snd _ _).comp ((fst _ _).comp hP))
  have hSI : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness => x.1.setInterps)
      encX (encList encQFLIA) := (snd _ _).comp ((snd _ _).comp ((fst _ _).comp hP))
  have hCE : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness => x.1.cardExprs)
      encX (encList encSetExpr) := (fst _ _).comp ((fst _ _).comp ((snd _ _).comp hP))
  have hInc : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness => x.1.inclusions)
      encX (encList (encPair encSetExpr encSetExpr)) :=
        (snd _ _).comp ((fst _ _).comp ((snd _ _).comp hP))
  have hBA : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness => x.1.baFormula)
      encX encQFLIA := (snd _ _).comp ((snd _ _).comp hP)
  have hparams : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness => x.2.1.1)
      encX (encList encNat) := (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hextra : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness => x.2.1.2)
      encX (encList encNat) := (snd _ _).comp ((fst _ _).comp (snd _ _))
  have hinfSig : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness => x.2.2.1.1)
      encX encBits := (fst _ _).comp ((fst _ _).comp ((snd _ _).comp (snd _ _)))
  have hinfVec : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness => x.2.2.1.2)
      encX (encList encNat) := (snd _ _).comp ((fst _ _).comp ((snd _ _).comp (snd _ _)))
  have hfinRegs : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness => x.2.2.2)
      encX (encList (encPair encBits (encPair encNat (encList encNat)))) :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hc1 : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness => decide (x.2.1.1.length =
        x.1.numParams))
      encX encBool := unary_eq' ((length_list encNat).comp hparams) hnP
  have hc2 : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness => decide (x.2.1.2.length =
        x.1.extraVars))
      encX encBool := unary_eq' ((length_list encNat).comp hextra) hnE
  have hc3 : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness =>
        checkRegionSig x.1.numArrays x.1.setInterps x.2.1.1 x.2.2.1.1 x.2.2.1.2)
      encX encBool :=
    computableInPolyTime_checkRegionSig.comp
      (((hnA.prod hSI).prod hparams).prod (hinfSig.prod hinfVec))
  have hc4 : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness =>
        x.2.2.2.all fun reg => checkRegionSig x.1.numArrays x.1.setInterps x.2.1.1 reg.1 reg.2.2)
      encX encBool := by
    apply allWithInput hfinRegs
    exact computableInPolyTime_checkRegionSig.comp
      ((((hnA.comp (fst _ _)).prod (hSI.comp (fst _ _))).prod (hparams.comp (fst _ _))).prod
        (((fst _ _).comp (snd _ _)).prod ((snd _ _).comp ((snd _ _).comp (snd _ _)))))
  have hc5 : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness =>
        x.1.cardExprs.all fun T => !(T.evalBool x.2.2.1.1))
      encX encBool := by
    apply allWithInput hCE
    exact bool_not.comp (computableInPolyTime_evalSetExprBool.comp
      ((snd _ _).prod (hinfSig.comp (fst _ _))))
  have hcardVals : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness =>
        x.1.cardExprs.map fun T =>
          (x.2.2.2.map fun reg => if T.evalBool reg.1 then reg.2.1 else 0).sum)
      encX (encList encNat) := by
    apply mapWithInput hCE
    apply binary_sum.comp
    apply mapWithInput (hfinRegs.comp (fst _ _))
    let encY := encPair (encPair encX encSetExpr)
      (encPair encBits (encPair encNat (encList encNat)))
    have hcond : ComputableInPolyTime
        (fun y : ((GenPowerCardInstance × GenPowerCardWitness) × SetExpr) ×
            (List Bool × ℕ × List ℕ) => y.1.2.evalBool y.2.1)
        encY encBool :=
      computableInPolyTime_evalSetExprBool.comp
        (((snd _ _).comp (fst _ _)).prod ((fst _ _).comp (snd _ _)))
    have hcnt : ComputableInPolyTime
        (fun y : ((GenPowerCardInstance × GenPowerCardWitness) × SetExpr) ×
            (List Bool × ℕ × List ℕ) => y.2.2.1)
        encY encNat := (fst _ _).comp ((snd _ _).comp (snd _ _))
    exact ite' hcond hcnt (const 0)
  have hincVals : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness =>
        x.1.inclusions.map fun ef =>
          if (ef.1.evalBool x.2.2.1.1 && !(ef.2.evalBool x.2.2.1.1)) ||
              x.2.2.2.any (fun reg =>
                decide (0 < reg.2.1) && ef.1.evalBool reg.1 && !(ef.2.evalBool reg.1))
          then 0 else 1)
      encX (encList encNat) := by
    apply mapWithInput hInc
    let encZ := encPair encX (encPair encSetExpr encSetExpr)
    have hinf_bad : ComputableInPolyTime
        (fun z : (GenPowerCardInstance × GenPowerCardWitness) × (SetExpr × SetExpr) =>
          z.2.1.evalBool z.1.2.2.1.1 && !(z.2.2.evalBool z.1.2.2.1.1))
        encZ encBool :=
      bool_and'
        (computableInPolyTime_evalSetExprBool.comp
          (((fst _ _).comp (snd _ _)).prod (hinfSig.comp (fst _ _))))
        (bool_not.comp (computableInPolyTime_evalSetExprBool.comp
          (((snd _ _).comp (snd _ _)).prod (hinfSig.comp (fst _ _)))))
    have hfin_bad : ComputableInPolyTime
        (fun z : (GenPowerCardInstance × GenPowerCardWitness) × (SetExpr × SetExpr) =>
          z.1.2.2.2.any fun reg =>
            decide (0 < reg.2.1) && z.2.1.evalBool reg.1 && !(z.2.2.evalBool reg.1))
        encZ encBool := by
      apply anyWithInput (hfinRegs.comp (fst _ _))
      let encW := encPair encZ (encPair encBits (encPair encNat (encList encNat)))
      have hpos : ComputableInPolyTime
          (fun w : ((GenPowerCardInstance × GenPowerCardWitness) × (SetExpr × SetExpr)) ×
              (List Bool × ℕ × List ℕ) => decide (0 < w.2.2.1))
          encW encBool :=
        binary_lt' (const 0) ((fst _ _).comp ((snd _ _).comp (snd _ _)))
      have he1 : ComputableInPolyTime
          (fun w : ((GenPowerCardInstance × GenPowerCardWitness) × (SetExpr × SetExpr)) ×
              (List Bool × ℕ × List ℕ) => w.1.2.1.evalBool w.2.1)
          encW encBool :=
        computableInPolyTime_evalSetExprBool.comp
          (((fst _ _).comp ((snd _ _).comp (fst _ _))).prod ((fst _ _).comp (snd _ _)))
      have he2 : ComputableInPolyTime
          (fun w : ((GenPowerCardInstance × GenPowerCardWitness) × (SetExpr × SetExpr)) ×
              (List Bool × ℕ × List ℕ) => !(w.1.2.2.evalBool w.2.1))
          encW encBool :=
        bool_not.comp (computableInPolyTime_evalSetExprBool.comp
          (((snd _ _).comp ((snd _ _).comp (fst _ _))).prod ((fst _ _).comp (snd _ _))))
      exact bool_and' (bool_and' hpos he1) he2
    exact ite' (bool_or' hinf_bad hfin_bad) (const 0) (const 1)
  have hallVals : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness =>
        (x.1.cardExprs.map fun T =>
          (x.2.2.2.map fun reg => if T.evalBool reg.1 then reg.2.1 else 0).sum) ++
        (x.1.inclusions.map fun ef =>
          if (ef.1.evalBool x.2.2.1.1 && !(ef.2.evalBool x.2.2.1.1)) ||
              x.2.2.2.any (fun reg =>
                decide (0 < reg.2.1) && ef.1.evalBool reg.1 && !(ef.2.evalBool reg.1))
          then 0 else 1) ++
        x.2.1.1 ++ x.2.1.2)
      encX (encList encNat) :=
    (listAppend encNat).comp
      (((listAppend encNat).comp
        (((listAppend encNat).comp (hcardVals.prod hincVals)).prod hparams)).prod hextra)
  have hc6 : ComputableInPolyTime
      (fun x : GenPowerCardInstance × GenPowerCardWitness =>
        x.1.baFormula.eval
          ((x.1.cardExprs.map fun T =>
              (x.2.2.2.map fun reg => if T.evalBool reg.1 then reg.2.1 else 0).sum) ++
            (x.1.inclusions.map fun ef =>
              if (ef.1.evalBool x.2.2.1.1 && !(ef.2.evalBool x.2.2.1.1)) ||
                  x.2.2.2.any (fun reg =>
                    decide (0 < reg.2.1) && ef.1.evalBool reg.1 && !(ef.2.evalBool reg.1))
              then 0 else 1) ++
            x.2.1.1 ++ x.2.1.2))
      encX encBool :=
    computableInPolyTime_evalQFLIA.comp (hBA.prod hallVals)
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' hc1 hc2) hc3) hc4) hc5) hc6

/-! #### Completeness of `checkGenPowerCard` via Eisenbrand–Shmonin + Papadimitriou -/

private lemma encGenPowerCard_bounds (P : GenPowerCardInstance) :
    P.numArrays ≤ (encGenPowerCard P).length ∧
    P.numParams ≤ (encGenPowerCard P).length ∧
    P.extraVars ≤ (encGenPowerCard P).length ∧
    P.setInterps.length ≤ (encGenPowerCard P).length ∧
    P.cardExprs.length ≤ (encGenPowerCard P).length ∧
    P.inclusions.length ≤ (encGenPowerCard P).length ∧
    (encQFLIA P.baFormula).length ≤ (encGenPowerCard P).length ∧
    ∀ θ ∈ P.setInterps, (encQFLIA θ).length ≤ (encGenPowerCard P).length := by
  let e11 := encPair encUnary encUnary
  let e12 := encPair encUnary (encList encQFLIA)
  let e1 := encPair e11 e12
  let e21 := encPair (encList encSetExpr) (encList (encPair encSetExpr encSetExpr))
  let e2 := encPair e21 encQFLIA
  have h1 := length_le_encPair_left e1 e2
    (((P.numArrays, P.numParams), (P.extraVars, P.setInterps)),
      ((P.cardExprs, P.inclusions), P.baFormula))
  have h2 := length_le_encPair_right e1 e2
    (((P.numArrays, P.numParams), (P.extraVars, P.setInterps)),
      ((P.cardExprs, P.inclusions), P.baFormula))
  have h11 := (length_le_encPair_left e11 e12
    ((P.numArrays, P.numParams), (P.extraVars, P.setInterps))).trans h1
  have h12 := (length_le_encPair_right e11 e12
    ((P.numArrays, P.numParams), (P.extraVars, P.setInterps))).trans h1
  have h21 := (length_le_encPair_left e21 encQFLIA
    ((P.cardExprs, P.inclusions), P.baFormula)).trans h2
  have hSI := (length_le_encPair_right encUnary (encList encQFLIA)
    (P.extraVars, P.setInterps)).trans h12
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun θ hθ => ?_⟩
  · exact (show P.numArrays = (encUnary P.numArrays).length by simp).le.trans
      ((length_le_encPair_left encUnary encUnary (P.numArrays, P.numParams)).trans h11)
  · exact (show P.numParams = (encUnary P.numParams).length by simp).le.trans
      ((length_le_encPair_right encUnary encUnary (P.numArrays, P.numParams)).trans h11)
  · exact (show P.extraVars = (encUnary P.extraVars).length by simp).le.trans
      ((length_le_encPair_left encUnary (encList encQFLIA) (P.extraVars, P.setInterps)).trans h12)
  · exact (length_le_length_encList encQFLIA P.setInterps).trans hSI
  · exact (length_le_length_encList encSetExpr P.cardExprs).trans
      ((length_le_encPair_left (encList encSetExpr) (encList (encPair encSetExpr encSetExpr))
        (P.cardExprs, P.inclusions)).trans h21)
  · exact (length_le_length_encList (encPair encSetExpr encSetExpr) P.inclusions).trans
      ((length_le_encPair_right (encList encSetExpr) (encList (encPair encSetExpr encSetExpr))
        (P.cardExprs, P.inclusions)).trans h21)
  · exact (length_le_encPair_right e21 encQFLIA ((P.cardExprs, P.inclusions), P.baFormula)).trans h2
  · exact (length_le_encList_of_mem encQFLIA hθ).trans hSI

/-- Explicit polynomial witness length bound for `GenPowerCardSat`. -/
private noncomputable def genPowerCardWitnessPoly : Polynomial ℕ :=
  let L := Polynomial.X
  let Tmax := 2 * L * (8 * L + 4) + L
  let Mrows := (Tmax + 1) * L * L + 2 * L + 1
  let Ncols := 3 * L + Tmax + (Tmax + 1) * L + Mrows + 1
  let abits := L + Tmax + 5
  let Mbits := Ncols + (2 * Mrows + 1) * (Mrows + abits + 1) + 4
  let listNLen := L * (2 * Mbits + 1)
  let pairLen := 2 * listNLen + 1 + listNLen
  let infLen := 2 * L + 1 + listNLen
  let regLen := 2 * L + 1 + (2 * Mbits + 1 + listNLen)
  let regsLen := Tmax * (2 * regLen + 1)
  2 * pairLen + 1 + (2 * infLen + 1 + regsLen)

private lemma ncard_biUnion_fibers {α : Type*} (sig : ℕ → α)
    (s : Finset α) (hfin : ∀ β ∈ s, ({i : ℕ | sig i = β}).Finite) :
    (⋃ β ∈ s, {i : ℕ | sig i = β}).ncard = ∑ β ∈ s, ({i : ℕ | sig i = β}).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert β t hβt ih =>
    have hfin_β : ({i : ℕ | sig i = β}).Finite := hfin β (Finset.mem_insert_self β t)
    have hfin_t : (⋃ γ ∈ t, {i : ℕ | sig i = γ}).Finite :=
      t.finite_toSet.biUnion fun γ hγ => hfin γ (Finset.mem_insert_of_mem hγ)
    have hdisj : Disjoint {i : ℕ | sig i = β} (⋃ γ ∈ t, {i : ℕ | sig i = γ}) := by
      rw [Set.disjoint_left]
      intro i hi1 hi2
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hi1 hi2
      obtain ⟨γ, hγt, hiγ⟩ := hi2
      rw [hi1] at hiγ
      exact hβt (hiγ ▸ hγt)
    rw [Finset.set_biUnion_insert, Set.ncard_union_eq hdisj hfin_β hfin_t, Finset.sum_insert hβt,
      ih fun γ hγ => hfin γ (Finset.mem_insert_of_mem hγ)]

/-- Assemble the flat input vector `(cardVals ++ incVals ++ params ++ extra)` for `P.baFormula`. -/
private def fullBaVec (P : GenPowerCardInstance) (cd : Fin P.cardExprs.length → ℕ)
    (incBool : Fin P.inclusions.length → Bool) (fv : Fin P.numParams → ℕ)
    (ev : Fin P.extraVars → ℕ) :
    Fin (P.cardExprs.length + P.inclusions.length + P.numParams + P.extraVars) → ℕ :=
  fun idx =>
    if h1 : idx.1 < P.cardExprs.length then cd ⟨idx.1, h1⟩
    else if h2 : idx.1 < P.cardExprs.length + P.inclusions.length then
      if incBool ⟨idx.1 - P.cardExprs.length, by omega⟩ then 1 else 0
    else if h3 : idx.1 < P.cardExprs.length + P.inclusions.length + P.numParams then
      fv ⟨idx.1 - (P.cardExprs.length + P.inclusions.length), by omega⟩
    else ev ⟨idx.1 - (P.cardExprs.length + P.inclusions.length + P.numParams), by omega⟩

private lemma ofFn_fullBaVec (P : GenPowerCardInstance) (cd : Fin P.cardExprs.length → ℕ)
    (incBool : Fin P.inclusions.length → Bool) (fv : Fin P.numParams → ℕ)
    (ev : Fin P.extraVars → ℕ) :
    List.ofFn (fullBaVec P cd incBool fv ev) =
      List.ofFn cd ++ List.ofFn (fun m : Fin P.inclusions.length => if incBool m then 1 else 0) ++
        List.ofFn fv ++ List.ofFn ev := by
  apply List.ext_getElem (by simp; omega)
  intro i hi _
  simp only [List.getElem_ofFn, fullBaVec]
  by_cases h1 : i < P.cardExprs.length
  · simp [h1, List.getElem_append_left]
  · by_cases h2 : i < P.cardExprs.length + P.inclusions.length
    · simp only [h1, h2, ↓reduceDIte]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega)]
      simp
    · by_cases h3 : i < P.cardExprs.length + P.inclusions.length + P.numParams
      · simp only [h1, h2, h3, ↓reduceDIte]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp
      · simp only [h1, h2, h3, ↓reduceDIte]
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_ofFn, List.getElem_ofFn]

private lemma sum_appendFin {m n : ℕ} (c : List ℤ) (u : Fin m → ℕ) (v : Fin n → ℕ) :
    (∑ idx : Fin (m + n), c.getD idx.1 0 * ((appendFin u v idx : ℕ) : ℤ)) =
      (∑ j : Fin m, c.getD j.1 0 * (u j : ℤ)) +
      (∑ j : Fin n, c.getD (m + j.1) 0 * (v j : ℤ)) := by
  rw [Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl; intro j _; simp [appendFin_of_lt, j.2]
  · apply Finset.sum_congr rfl; intro j _
    have hnot : ¬ (m + j.1 < m) := by omega
    simp [appendFin_of_ge, hnot]

private lemma sum_fullBaVec (P : GenPowerCardInstance) (c : List ℤ)
    (cd : Fin P.cardExprs.length → ℕ) (incBool : Fin P.inclusions.length → Bool)
    (fv : Fin P.numParams → ℕ) (ev : Fin P.extraVars → ℕ) :
    (∑ idx : Fin (P.cardExprs.length + P.inclusions.length + P.numParams + P.extraVars),
        c.getD idx.1 0 * (fullBaVec P cd incBool fv ev idx : ℤ)) =
      (∑ j : Fin P.cardExprs.length, c.getD j.1 0 * (cd j : ℤ)) +
      (∑ m : Fin P.inclusions.length, c.getD (P.cardExprs.length + m.1) 0 *
        ((if incBool m then 1 else 0 : ℕ) : ℤ)) +
      (∑ j : Fin P.numParams, c.getD (P.cardExprs.length + P.inclusions.length + j.1) 0 *
        (fv j : ℤ)) +
      (∑ j : Fin P.extraVars,
        c.getD (P.cardExprs.length + P.inclusions.length + P.numParams + j.1) 0 * (ev j : ℤ)) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
  congr 1
  · congr 1
    · congr 1
      · apply Finset.sum_congr rfl; intro j _; simp [fullBaVec, j.2]
      · apply Finset.sum_congr rfl; intro m _
        have h1 : ¬ (P.cardExprs.length + m.1 < P.cardExprs.length) := by omega
        have h2 : P.cardExprs.length + m.1 < P.cardExprs.length + P.inclusions.length := by omega
        simp [fullBaVec, h1, h2]
    · apply Finset.sum_congr rfl; intro j _
      have h1 : ¬ (P.cardExprs.length + P.inclusions.length + j.1 < P.cardExprs.length) := by omega
      have h2 : ¬ (P.cardExprs.length + P.inclusions.length + j.1 <
        P.cardExprs.length + P.inclusions.length) := by omega
      have h3 : P.cardExprs.length + P.inclusions.length + j.1 <
        P.cardExprs.length + P.inclusions.length + P.numParams := by omega
      simp [fullBaVec, h1, h2, h3]
  · apply Finset.sum_congr rfl; intro j _
    have h1 : ¬ (P.cardExprs.length + P.inclusions.length + P.numParams + j.1 <
      P.cardExprs.length) := by omega
    have h2 : ¬ (P.cardExprs.length + P.inclusions.length + P.numParams + j.1 <
      P.cardExprs.length + P.inclusions.length) := by omega
    have h3 : ¬ (P.cardExprs.length + P.inclusions.length + P.numParams + j.1 <
      P.cardExprs.length + P.inclusions.length + P.numParams) := by omega
    simp [fullBaVec, h1, h2, h3]

private lemma dnfAux_entry_bounds {L : ℕ} (pol : Bool) (φ : QFLIAFormula)
    (hφ : (encQFLIA φ).length ≤ L) (C : List LinearIneq) (hC : C ∈ φ.dnfAux pol)
    (ineq : LinearIneq) (hineq : ineq ∈ C) :
    (∀ c ∈ ineq.coeffs, |c| ≤ ((2 ^ L + 1 : ℕ) : ℤ)) ∧ |ineq.rhs| ≤ ((2 ^ L + 1 : ℕ) : ℤ) := by
  obtain ⟨a₀, ha₀, heq⟩ := dnfAux_atoms_from_toPN pol φ C hC ineq hineq
  have htok_len : (encQFLIAToken (.atom a₀)).length ≤ L :=
    (length_le_encList_of_mem encQFLIAToken (List.mem_reverse.mpr ha₀)).trans hφ
  have hineq_len : (encLinearIneq a₀).length ≤ L :=
    (length_le_encPair_right encUnary encLinearIneq (5, a₀)).trans htok_len
  have hc_len : ∀ c ∈ a₀.coeffs, (encIntBin c).length ≤ L := fun c hc =>
    (length_le_encList_of_mem encIntBin hc).trans
      ((length_le_encPair_left (encList encIntBin) encIntBin (a₀.coeffs, a₀.rhs)).trans hineq_len)
  have hr_len : (encIntBin a₀.rhs).length ≤ L :=
    (length_le_encPair_right (encList encIntBin) encIntBin (a₀.coeffs, a₀.rhs)).trans hineq_len
  have habs_of : ∀ z : ℤ, (encIntBin z).length ≤ L → |z| ≤ (2 ^ L : ℕ) := fun z hz => by
    rw [length_encIntBin] at hz
    rw [Int.abs_eq_natAbs]
    exact_mod_cast ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))).le
  rcases heq with rfl | rfl
  · exact ⟨fun c hc => (habs_of c (hc_len c hc)).trans (by omega),
      (habs_of _ hr_len).trans (by omega)⟩
  · refine ⟨fun c hc => ?_, ?_⟩
    · simp only [LinearIneq.neg_coeffs, List.mem_map] at hc
      obtain ⟨c₀, hc₀, rfl⟩ := hc
      rw [abs_neg]; exact (habs_of c₀ (hc_len c₀ hc₀)).trans (by omega)
    · simp only [LinearIneq.neg_rhs]
      have h1 := habs_of a₀.rhs hr_len
      have h2 := abs_sub (-a₀.rhs) 1
      rw [abs_neg] at h2; norm_num at h2; push_cast at h1 ⊢; omega

private lemma sum_ite_eq_single {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (f : ι → ℤ) :
    ∑ x : ι, (if a = x then (1 : ℤ) else 0) * f x = f a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Step 1 of completeness: extract polynomially many active Venn regions (via infinite pigeonhole
and Eisenbrand–Shmonin integer Carathéodory) together with initial realizing element tuples. -/
private lemma active_regions_of_sat {P : GenPowerCardInstance} (hP : P ∈ GenPowerCardSat) :
    ∃ (β_inf : Fin P.setInterps.length → Bool) (t : ℕ)
      (activeSig : Fin t → Fin P.setInterps.length → Bool)
      (initCnt : Fin t → ℕ) (incBool : Fin P.inclusions.length → Bool)
      (f₀ : Fin P.numParams → ℕ) (ex₀ : Fin P.extraVars → ℕ)
      (x₀_inf : Fin P.numArrays → ℕ) (x₀_reg : Fin t → Fin P.numArrays → ℕ),
      t ≤ 2 * (encGenPowerCard P).length * (8 * (encGenPowerCard P).length + 4) +
        (encGenPowerCard P).length ∧
      (∀ ℓ, 1 ≤ initCnt ℓ) ∧
      (∀ T ∈ P.cardExprs, T.evalBool (List.ofFn β_inf) = false) ∧
      (∀ idx : Fin P.inclusions.length,
        (((P.inclusions[idx.1]).1.evalBool (List.ofFn β_inf) &&
            !((P.inclusions[idx.1]).2.evalBool (List.ofFn β_inf))) ||
          (List.finRange t).any (fun ℓ =>
            (P.inclusions[idx.1]).1.evalBool (List.ofFn (activeSig ℓ)) &&
            !((P.inclusions[idx.1]).2.evalBool (List.ofFn (activeSig ℓ))))) = !incBool idx) ∧
      (∀ r : Fin P.setInterps.length,
        (P.setInterps[r.1]).Holds (appendFin x₀_inf f₀) ↔ β_inf r = true) ∧
      (∀ (ℓ : Fin t) (r : Fin P.setInterps.length),
        (P.setInterps[r.1]).Holds (appendFin (x₀_reg ℓ) f₀) ↔ activeSig ℓ r = true) ∧
      P.baFormula.Holds (fullBaVec P
        (fun j => ∑ ℓ : Fin t, initCnt ℓ *
          if (P.cardExprs[j.1]).evalBool (List.ofFn (activeSig ℓ)) then 1 else 0)
        incBool f₀ ex₀) := by
  classical
  set L := (encGenPowerCard P).length
  obtain ⟨_, _, _, _, hq_le, hm_le, _, _⟩ := encGenPowerCard_bounds P
  obtain ⟨a₀, f₀, ex₀, hfin_cards, hba_eval⟩ := hP
  let k := P.setInterps.length
  let q := P.cardExprs.length
  let S : ℕ → Set ℕ := fun r =>
    if hr : r < k then {i : ℕ | (P.setInterps[r]).Holds (appendFin (fun j => a₀ j i) f₀)} else ∅
  let sig : ℕ → (Fin k → Bool) := fun i r =>
    decide ((P.setInterps[r.1]).Holds (appendFin (fun j => a₀ j i) f₀))
  have hmem_T : ∀ (e : SetExpr) (i : ℕ), i ∈ e.evalSet S ↔
    e.evalBool (List.ofFn (sig i)) = true := by
    intro e i
    apply SetExpr.mem_evalSet_iff S e i (List.ofFn (sig i))
    intro r
    by_cases hr : r < k
    · rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_ofFn]
      simp [S, hr, sig]
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      simp [S, hr]
  obtain ⟨β_inf, hβ_inf⟩ := Finite.exists_infinite_fiber sig
  obtain ⟨i_inf, hi_inf⟩ := hβ_inf.nonempty
  have hinf_card_false : ∀ β : Fin k → Bool, ({i : ℕ | sig i = β}).Infinite →
      ∀ T ∈ P.cardExprs, T.evalBool (List.ofFn β) = false := by
    intro β hinf T hT
    by_contra hne
    have htrue : T.evalBool (List.ofFn β) = true := Bool.eq_true_of_not_eq_false hne
    have hsub : {i : ℕ | sig i = β} ⊆ T.evalSet S := by
      intro i hi; rw [hmem_T T i, hi]; exact htrue
    exact hinf ((hfin_cards T hT).subset hsub)
  have hcard_inf_false : ∀ T ∈ P.cardExprs, T.evalBool (List.ofFn β_inf) = false :=
    hinf_card_false β_inf (Set.infinite_coe_iff.mp hβ_inf)
  let badIncs : Finset (Fin P.inclusions.length) :=
    Finset.univ.filter fun idx =>
      ¬ ((P.inclusions[idx.1]).1.evalSet S ⊆ (P.inclusions[idx.1]).2.evalSet S) ∧
      !((P.inclusions[idx.1]).1.evalBool (List.ofFn β_inf) &&
        !((P.inclusions[idx.1]).2.evalBool (List.ofFn β_inf))) = true
  have hbad_wit : ∀ idx ∈ badIncs,
      ∃ i : ℕ, (P.inclusions[idx.1]).1.evalBool (List.ofFn (sig i)) = true ∧
        (P.inclusions[idx.1]).2.evalBool (List.ofFn (sig i)) = false := by
    intro idx hidx
    have hns := (Finset.mem_filter.mp hidx).2.1
    rw [Set.not_subset] at hns
    obtain ⟨i, hi1, hi2⟩ := hns
    rw [hmem_T] at hi1 hi2
    exact ⟨i, hi1, Bool.eq_false_iff.mpr hi2⟩
  let witIdx (idx : Fin P.inclusions.length) : ℕ :=
    if h : idx ∈ badIncs then (hbad_wit idx h).choose else i_inf
  have hwit_spec : ∀ idx ∈ badIncs,
      (P.inclusions[idx.1]).1.evalBool (List.ofFn (sig (witIdx idx))) = true ∧
      (P.inclusions[idx.1]).2.evalBool (List.ofFn (sig (witIdx idx))) = false := by
    intro idx hidx
    simp only [witIdx, hidx, ↓reduceDIte]
    exact (hbad_wit idx hidx).choose_spec
  let finFibers : Finset (Fin k → Bool) :=
    Finset.univ.filter fun β => ({i : ℕ | sig i = β}).Finite ∧ ({i : ℕ | sig i = β}).Nonempty
  let witSigs : Finset (Fin k → Bool) := badIncs.image fun idx => sig (witIdx idx)
  let reserved : Finset (Fin k → Bool) := witSigs.filter fun β => β ∈ finFibers
  let fibCount (β : Fin k → Bool) : ℕ := ({i : ℕ | sig i = β}).ncard
  have hfibCount_pos : ∀ β ∈ finFibers, 1 ≤ fibCount β := by
    intro β hβ
    obtain ⟨hfin, hne⟩ := (Finset.mem_filter.mp hβ).2
    exact Nat.pos_of_ne_zero ((Set.ncard_pos hfin).mpr hne).ne'
  let remCount (β : Fin k → Bool) : ℕ :=
    if β ∈ reserved then fibCount β - 1 else fibCount β
  let gCard (β : Fin k → Bool) (j : Fin q) : ℕ :=
    if (P.cardExprs[j.1]).evalBool (List.ofFn β) then 1 else 0
  have hcard_decomp : ∀ j : Fin q,
      ((P.cardExprs[j.1]).evalSet S).ncard =
        (∑ β ∈ reserved, gCard β j) + ∑ β ∈ finFibers, remCount β * gCard β j := by
    intro j
    set T := P.cardExprs[j.1]
    have hT_mem : T ∈ P.cardExprs := List.getElem_mem j.2
    have hfinT : (T.evalSet S).Finite := hfin_cards T hT_mem
    let goodSigs : Finset (Fin k → Bool) :=
      finFibers.filter fun β => T.evalBool (List.ofFn β) = true
    have hEq_biUnion : T.evalSet S = ⋃ β ∈ goodSigs, {i : ℕ | sig i = β} := by
      ext i
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, goodSigs, Finset.mem_filter, finFibers,
        Finset.mem_univ, true_and, hmem_T T i]
      constructor
      · intro hTi
        refine ⟨sig i, ⟨⟨?_, ⟨i, rfl⟩⟩, hTi⟩, rfl⟩
        exact hfinT.subset fun i' hi' => by rw [hmem_T T i', hi']; exact hTi
      · rintro ⟨β, ⟨_, hTβ⟩, rfl⟩; exact hTβ
    rw [hEq_biUnion, ncard_biUnion_fibers sig goodSigs
      fun β hβ => (Finset.mem_filter.mp (Finset.mem_filter.mp hβ).1).2.1]
    have hsum_good : ∑ β ∈ goodSigs, fibCount β = ∑ β ∈ finFibers, fibCount β * gCard β j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [gCard]
      cases T.evalBool (List.ofFn β) <;> simp
    rw [hsum_good]
    have hsplit : ∀ β ∈ finFibers,
        fibCount β * gCard β j =
          (if β ∈ reserved then gCard β j else 0) + remCount β * gCard β j := by
      intro β hβ
      by_cases hres : β ∈ reserved
      · have hpos := hfibCount_pos β hβ
        simp only [hres, ↓reduceIte, remCount]
        have : fibCount β = 1 + (fibCount β - 1) := by omega
        conv_lhs => rw [this]
        ring
      · simp [remCount, hres]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (fun β hβ => (Finset.mem_filter.mp hβ).2)]
  obtain ⟨carSigs, carCount, hcar_sub, hcar_card, hcar_sum⟩ :=
    integer_caratheodory (M := 1) finFibers gCard
      (fun _ _ _ => by simp only [gCard]; split_ifs <;> omega) remCount
  let rawCount (β : Fin k → Bool) : ℕ :=
    (if β ∈ carSigs then carCount β else 0) + (if β ∈ witSigs then 1 else 0)
  let activeSigs : Finset (Fin k → Bool) := (carSigs ∪ witSigs).filter fun β => 0 < rawCount β
  have hactive_nonempty : ∀ β ∈ activeSigs, ∃ i : ℕ, sig i = β := by
    intro β hβ
    have hu := (Finset.mem_filter.mp hβ).1
    rcases Finset.mem_union.mp hu with hcar | hwit
    · exact (Finset.mem_filter.mp (hcar_sub hcar)).2.2
    · obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hwit
      exact ⟨witIdx idx, rfl⟩
  let eAct : activeSigs ≃ Fin activeSigs.card := activeSigs.equivFin
  set t := activeSigs.card
  let activeSig : Fin t → Fin k → Bool := fun ℓ => (eAct.symm ℓ).1
  have hactive_mem : ∀ ℓ : Fin t, activeSig ℓ ∈ activeSigs := fun ℓ => (eAct.symm ℓ).2
  have ht_le : t ≤ 2 * L * (8 * L + 4) + L := by
    have hcar_bd : carSigs.card ≤ 2 * L * (8 * L + 4) := by
      have h1 : caratheodoryBound q 1 ≤ 2 * L * (8 * L + 4) := by
        rw [caratheodoryBound_eq]
        have hsz : (4 * q * (1 + 1)).size ≤ 8 * L + 4 :=
          (Nat.size_le_self _).trans (by omega)
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hq_le) hsz
      exact hcar_card.trans h1
    have hwit_bd : witSigs.card ≤ L :=
      (Finset.card_image_le).trans ((Finset.card_le_univ _).trans (by simpa using hm_le))
    calc t ≤ (carSigs ∪ witSigs).card := Finset.card_filter_le _ _
      _ ≤ carSigs.card + witSigs.card := Finset.card_union_le _ _
      _ ≤ 2 * L * (8 * L + 4) + L := by omega
  have hinit_pos : ∀ ℓ : Fin t, 1 ≤ rawCount (activeSig ℓ) := fun ℓ =>
    (Finset.mem_filter.mp (hactive_mem ℓ)).2
  have hactive_card_sum : ∀ j : Fin q,
      ((P.cardExprs[j.1]).evalSet S).ncard =
        ∑ ℓ : Fin t, rawCount (activeSig ℓ) * gCard (activeSig ℓ) j := by
    intro j
    rw [hcard_decomp j, ← hcar_sum j]
    have hsum_active : ∑ ℓ : Fin t, rawCount (activeSig ℓ) * gCard (activeSig ℓ) j =
        ∑ β ∈ activeSigs, rawCount β * gCard β j := by
      rw [← Finset.sum_coe_sort activeSigs (fun β => rawCount β * gCard β j)]
      exact eAct.symm.sum_comp fun x : activeSigs => rawCount x.1 * gCard x.1 j
    rw [hsum_active]
    have hsum_union : ∑ β ∈ activeSigs, rawCount β * gCard β j =
        ∑ β ∈ carSigs ∪ witSigs, rawCount β * gCard β j := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro β hβ hnot
      have h0 : rawCount β = 0 := by
        simp only [Finset.mem_filter, hβ, true_and] at hnot; omega
      simp [h0]
    rw [hsum_union]
    simp only [rawCount, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr Finset.subset_union_left,
      Finset.inter_eq_right.mpr Finset.subset_union_right]
    rw [add_comm]
    congr 1
    dsimp only [reserved]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro β hβ hnot
    have hnot_fin : β ∉ finFibers := by
      simp only [Finset.mem_filter, hβ, true_and] at hnot; exact hnot
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hβ
    have hinf : ({i : ℕ | sig i = sig (witIdx idx)}).Infinite := by
      intro hfin
      exact hnot_fin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfin, ⟨witIdx idx, rfl⟩⟩)
    have hf := hinf_card_false _ hinf _ (List.getElem_mem j.2)
    simp [gCard, hf]
  let incBool : Fin P.inclusions.length → Bool := fun idx =>
    decide ((P.inclusions[idx.1]).1.evalSet S ⊆ (P.inclusions[idx.1]).2.evalSet S)
  let x₀_inf : Fin P.numArrays → ℕ := fun j => a₀ j i_inf
  have hreg_ex : ∀ ℓ : Fin t, ∃ i : ℕ, sig i = activeSig ℓ := fun ℓ =>
    hactive_nonempty (activeSig ℓ) (hactive_mem ℓ)
  choose witReg hwitReg using hreg_ex
  let x₀_reg (ℓ : Fin t) : Fin P.numArrays → ℕ := fun j => a₀ j (witReg ℓ)
  refine ⟨β_inf, t, activeSig, fun ℓ => rawCount (activeSig ℓ), incBool,
    f₀, ex₀, x₀_inf, x₀_reg, ht_le, hinit_pos, hcard_inf_false, ?_, ?_, ?_, ?_⟩
  · intro idx
    set ef := P.inclusions[idx.1]
    by_cases hsub : ef.1.evalSet S ⊆ ef.2.evalSet S
    · have h1 :
          (ef.1.evalBool (List.ofFn β_inf) && !(ef.2.evalBool (List.ofFn β_inf))) = false := by
        cases he1 : ef.1.evalBool (List.ofFn β_inf)
        · rfl
        · have hi1 : i_inf ∈ ef.1.evalSet S := (hmem_T ef.1 i_inf).mpr (by rw [hi_inf]; exact he1)
          have hi2 : ef.2.evalBool (List.ofFn β_inf) = true := by
            rw [← hi_inf]; exact (hmem_T ef.2 i_inf).mp (hsub hi1)
          simp [hi2]
      have h2 : (List.finRange t).any (fun ℓ =>
          ef.1.evalBool (List.ofFn (activeSig ℓ)) &&
            !(ef.2.evalBool (List.ofFn (activeSig ℓ)))) = false := by
        rw [List.any_eq_false]
        intro ℓ _
        cases he1 : ef.1.evalBool (List.ofFn (activeSig ℓ))
        · simp
        · have hi1 : witReg ℓ ∈ ef.1.evalSet S :=
            (hmem_T ef.1 (witReg ℓ)).mpr (by rw [hwitReg ℓ]; exact he1)
          have hi2 : ef.2.evalBool (List.ofFn (activeSig ℓ)) = true := by
            rw [← hwitReg ℓ]; exact (hmem_T ef.2 (witReg ℓ)).mp (hsub hi1)
          simp [hi2]
      simp [incBool, ef, hsub, h1, h2]
    · have htrue : ((ef.1.evalBool (List.ofFn β_inf) && !(ef.2.evalBool (List.ofFn β_inf))) ||
          (List.finRange t).any (fun ℓ =>
            ef.1.evalBool (List.ofFn (activeSig ℓ)) &&
              !(ef.2.evalBool (List.ofFn (activeSig ℓ))))) = true := by
        by_cases hinf_w :
            (ef.1.evalBool (List.ofFn β_inf) && !(ef.2.evalBool (List.ofFn β_inf))) = true
        · simp [hinf_w]
        · simp only [Bool.or_eq_true]
          right
          rw [List.any_eq_true]
          have hbad : idx ∈ badIncs := by
            simp only [badIncs, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hsub, by simp [ef, Bool.eq_false_iff.mpr hinf_w]⟩
          have hsig_mem : sig (witIdx idx) ∈ activeSigs := by
            simp only [activeSigs, Finset.mem_filter, Finset.mem_union]
            have hw : sig (witIdx idx) ∈ witSigs := Finset.mem_image_of_mem _ hbad
            refine ⟨Or.inr hw, ?_⟩
            simp only [rawCount, hw, ↓reduceIte]; omega
          refine ⟨eAct ⟨sig (witIdx idx), hsig_mem⟩, List.mem_finRange _, ?_⟩
          have ⟨hw1, hw2⟩ := hwit_spec idx hbad
          have hact : activeSig (eAct ⟨sig (witIdx idx), hsig_mem⟩) = sig (witIdx idx) := by
            dsimp only [activeSig]; rw [Equiv.symm_apply_apply]
          rw [hact]
          simp [ef, hw1, hw2]
      simp [incBool, ef, hsub, htrue]
  · intro r
    have h1 : decide ((P.setInterps[r.1]).Holds (appendFin x₀_inf f₀)) = β_inf r :=
      congrFun hi_inf r
    rw [← h1, decide_eq_true_eq]
  · intro ℓ r
    have h1 : decide ((P.setInterps[r.1]).Holds (appendFin (x₀_reg ℓ) f₀)) = activeSig ℓ r :=
      congrFun (hwitReg ℓ) r
    rw [← h1, decide_eq_true_eq]
  · have hlist_eq : List.ofFn (fullBaVec P
        (fun j => ∑ ℓ : Fin t, rawCount (activeSig ℓ) * gCard (activeSig ℓ) j)
        incBool f₀ ex₀) =
        (P.cardExprs.map fun T => (T.evalSet S).ncard) ++
        (P.inclusions.map fun ef =>
          by classical exact if ef.1.evalSet S ⊆ ef.2.evalSet S then 1 else 0) ++
        List.ofFn f₀ ++ List.ofFn ex₀ := by
      rw [ofFn_fullBaVec]
      congr 1; congr 1; congr 1
      · apply List.ext_getElem (by simp)
        intro j hj _
        simp only [List.getElem_ofFn, List.getElem_map]
        exact (hactive_card_sum ⟨j, by simpa [q] using hj⟩).symm
      · apply List.ext_getElem (by simp)
        intro idx hidx _
        simp only [List.getElem_ofFn, List.getElem_map, incBool, decide_eq_true_eq]
    exact (P.baFormula.eval_ofFn_iff _).mp (by rw [hlist_eq]; exact hba_eval)

/-- Step 3 of completeness: polynomial encoding-length bound for the assembled certificate. -/
private lemma witness_enc_length_bound {P : GenPowerCardInstance} {t Msol : ℕ}
    (β_inf : Fin P.setInterps.length → Bool)
    (activeSig : Fin t → Fin P.setInterps.length → Bool)
    (fStar : Fin P.numParams → ℕ) (exStar : Fin P.extraVars → ℕ)
    (xInfStar : Fin P.numArrays → ℕ) (cntStar : Fin t → ℕ)
    (xRegStar : Fin t → Fin P.numArrays → ℕ)
    (ht_le : t ≤ 2 * (encGenPowerCard P).length * (8 * (encGenPowerCard P).length + 4) +
      (encGenPowerCard P).length)
    (hMsol_size : (1 + Msol).size ≤
      let L := (encGenPowerCard P).length
      let Tmax := 2 * L * (8 * L + 4) + L
      let Mrows := (Tmax + 1) * L * L + 2 * L + 1
      let Ncols := 3 * L + Tmax + (Tmax + 1) * L + Mrows + 1
      let abits := L + Tmax + 5
      Ncols + (2 * Mrows + 1) * (Mrows + abits + 1) + 4)
    (hf_bd : ∀ j, fStar j ≤ 1 + Msol) (hex_bd : ∀ j, exStar j ≤ 1 + Msol)
    (hxinf_bd : ∀ j, xInfStar j ≤ 1 + Msol) (hcnt_bd : ∀ ℓ, cntStar ℓ ≤ 1 + Msol)
    (hxreg_bd : ∀ ℓ j, xRegStar ℓ j ≤ 1 + Msol) :
    let finRegsStar : List (List Bool × ℕ × List ℕ) :=
      List.ofFn fun ℓ : Fin t => (List.ofFn (activeSig ℓ), cntStar ℓ, List.ofFn (xRegStar ℓ))
    let cert : GenPowerCardWitness :=
      ((List.ofFn fStar, List.ofFn exStar),
        ((List.ofFn β_inf, List.ofFn xInfStar), finRegsStar))
    (encGenPowerCardWitness cert).length ≤
      genPowerCardWitnessPoly.eval (encGenPowerCard P).length := by
  intro finRegsStar cert
  set L := (encGenPowerCard P).length
  obtain ⟨hnA_le, hnP_le, hnE_le, hk_le, _, _, _, _⟩ := encGenPowerCard_bounds P
  set Tmax := 2 * L * (8 * L + 4) + L
  set Mrows := (Tmax + 1) * L * L + 2 * L + 1
  set Ncols := 3 * L + Tmax + (Tmax + 1) * L + Mrows + 1
  set abits := L + Tmax + 5
  set Mbits := Ncols + (2 * Mrows + 1) * (Mrows + abits + 1) + 4
  have hlen_of : ∀ v : ℕ, v ≤ 1 + Msol → (encNat v).length ≤ Mbits := fun v hv => by
    simpa [encNat_apply, Nat.size_eq_bits_len] using (Nat.size_le_size hv).trans hMsol_size
  have hlist_bd : ∀ {n : ℕ} (v : Fin n → ℕ), n ≤ L → (∀ j, v j ≤ 1 + Msol) →
      (encList encNat (List.ofFn v)).length ≤ L * (2 * Mbits + 1) := by
    intro n v hn hv
    have h1 := length_encList_le encNat (List.ofFn v) fun x hx => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact hlen_of _ (hv j)
    simp only [List.length_ofFn] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hn)
  have hf_len := hlist_bd fStar hnP_le hf_bd
  have hex_len := hlist_bd exStar hnE_le hex_bd
  have hxinf_len := hlist_bd xInfStar hnA_le hxinf_bd
  have hreg_entry : ∀ reg ∈ finRegsStar,
      (encPair encBits (encPair encNat (encList encNat)) reg).length ≤
        2 * L + 1 + (2 * Mbits + 1 + L * (2 * Mbits + 1)) := by
    intro reg hreg
    simp only [finRegsStar, List.mem_ofFn] at hreg
    obtain ⟨ℓ, rfl⟩ := hreg
    rw [length_encPair, length_encPair, encBits_apply, List.length_ofFn]
    dsimp only
    have hcnt : (encNat (cntStar ℓ)).length ≤ Mbits := hlen_of _ (hcnt_bd ℓ)
    have hxreg := hlist_bd (xRegStar ℓ) hnA_le (hxreg_bd ℓ)
    omega
  have hregs_len :
      (encList (encPair encBits (encPair encNat (encList encNat))) finRegsStar).length ≤
      Tmax * (2 * (2 * L + 1 + (2 * Mbits + 1 + L * (2 * Mbits + 1))) + 1) := by
    have h1 := length_encList_le _ finRegsStar hreg_entry
    simp only [finRegsStar, List.length_ofFn] at h1
    exact h1.trans (Nat.mul_le_mul_right _ ht_le)
  have htotal : (encGenPowerCardWitness cert).length =
      2 * (2 * (encList encNat (List.ofFn fStar)).length + 1 +
          (encList encNat (List.ofFn exStar)).length) + 1 +
        (2 * (2 * (List.ofFn β_inf).length + 1 +
            (encList encNat (List.ofFn xInfStar)).length) + 1 +
          (encList (encPair encBits (encPair encNat (encList encNat))) finRegsStar).length) := by
    simp [cert, encGenPowerCardWitness_apply]
  have heval_poly : genPowerCardWitnessPoly.eval L =
      2 * (2 * (L * (2 * Mbits + 1)) + 1 + L * (2 * Mbits + 1)) + 1 +
        (2 * (2 * L + 1 + L * (2 * Mbits + 1)) + 1 +
          Tmax * (2 * (2 * L + 1 + (2 * Mbits + 1 + L * (2 * Mbits + 1))) + 1)) := by
    simp only [genPowerCardWitnessPoly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    simp only [Mbits, abits, Ncols, Mrows, Tmax]
  change (encGenPowerCardWitness cert).length ≤ genPowerCardWitnessPoly.eval L
  rw [htotal, heval_poly, List.length_ofFn]
  omega

private lemma size_amax_le (L T : ℕ) (hL : L ≤ T) :
    ((L + 1) * (2 ^ L + 1) + T + 1).size ≤ L + T + 5 := by
  have h1 : 2 ^ L + 1 ≤ 2 ^ (L + 1) := by
    rw [pow_succ, mul_two]; exact Nat.add_le_add_left Nat.one_le_two_pow _
  have h2 : L + 1 ≤ 2 ^ (T + 1) := (Nat.add_le_add_right hL 1).trans Nat.lt_two_pow_self.le
  have h3 : (L + 1) * (2 ^ L + 1) ≤ 2 ^ (L + T + 2) := by
    refine (Nat.mul_le_mul h2 h1).trans_eq ?_
    rw [← pow_add, show T + 1 + (L + 1) = L + T + 2 by omega]
  have h4 : T + 1 < 2 ^ (L + T + 2) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have h5 : 2 ^ (L + T + 2) + 2 ^ (L + T + 2) ≤ 2 ^ (L + T + 5) :=
    calc 2 ^ (L + T + 2) + 2 ^ (L + T + 2) = 2 ^ (L + T + 2) * 2 := by ring
      _ ≤ 2 ^ (L + T + 2) * 2 ^ 3 := Nat.mul_le_mul_left _ (by decide)
      _ = 2 ^ (L + T + 5) := by rw [← pow_add]
  exact Nat.size_le.mpr (by omega)

private lemma card_papadimitriou_size_bound {P : GenPowerCardInstance} {t nIneqRow nRow nCol : ℕ}
    {β_inf : Fin P.setInterps.length → Bool}
    {activeSig : Fin t → Fin P.setInterps.length → Bool}
    {C_ba : List LinearIneq}
    {C_inf : Fin P.setInterps.length → List LinearIneq}
    {C_reg : Fin t → Fin P.setInterps.length → List LinearIneq}
    (ht_le : t ≤ 2 * (encGenPowerCard P).length * (8 * (encGenPowerCard P).length + 4) +
      (encGenPowerCard P).length)
    (hC_ba_mem : C_ba ∈ P.baFormula.dnfBranches)
    (hC_inf_mem : ∀ r, C_inf r ∈ (P.setInterps[r.1]).dnfAux (β_inf r))
    (hC_reg_mem : ∀ ℓ r, C_reg ℓ r ∈ (P.setInterps[r.1]).dnfAux (activeSig ℓ r))
    (hnIneq : nIneqRow = C_ba.length + (∑ r : Fin P.setInterps.length, (C_inf r).length) +
      ∑ ℓ : Fin t, ∑ r : Fin P.setInterps.length, (C_reg ℓ r).length)
    (hnRow : nRow = nIneqRow + P.cardExprs.length)
    (hnCol : nCol = P.cardExprs.length + P.numParams + P.extraVars + t + P.numArrays +
      t * P.numArrays + nIneqRow) :
    let L := (encGenPowerCard P).length
    let Tmax := 2 * L * (8 * L + 4) + L
    let amax := (L + 1) * (2 ^ L + 1) + Tmax + 1
    let Mrows := (Tmax + 1) * L * L + 2 * L + 1
    let Ncols := 3 * L + Tmax + (Tmax + 1) * L + Mrows + 1
    let abits := L + Tmax + 5
    let Mbits := Ncols + (2 * Mrows + 1) * (Mrows + abits + 1) + 4
    (1 + nCol * (nRow * amax) ^ (2 * nRow + 1)).size ≤ Mbits := by
  intro L Tmax amax Mrows Ncols abits Mbits
  obtain ⟨hnA_le, hnP_le, hnE_le, hk_le, hq_le, _, hba_le, hθ_le⟩ := encGenPowerCard_bounds P
  change t ≤ Tmax at ht_le; change P.numArrays ≤ L at hnA_le; change P.numParams ≤ L at hnP_le
  change P.extraVars ≤ L at hnE_le; change P.setInterps.length ≤ L at hk_le
  change P.cardExprs.length ≤ L at hq_le
  have hcard_ineqRow : nIneqRow ≤ (Tmax + 1) * L * L + L := by
    have hC_ba_le : C_ba.length ≤ L :=
      (P.baFormula.dnfBranches_length_le C_ba hC_ba_mem).trans hba_le
    have hinf_le : ∑ r : Fin P.setInterps.length, (C_inf r).length ≤ L * L :=
      (Finset.sum_le_sum fun r _ => ((dnfAux_length_le _ _ _ (hC_inf_mem r)).trans
        (P.setInterps[r.1]).atomCount_le_enc_length).trans
        (hθ_le _ (List.getElem_mem r.2))).trans
        (by simpa using Nat.mul_le_mul_right L hk_le)
    have hreg_le : ∑ ℓ : Fin t, ∑ r : Fin P.setInterps.length, (C_reg ℓ r).length ≤
        Tmax * (L * L) :=
      (Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun r _ =>
        ((dnfAux_length_le _ _ _ (hC_reg_mem ℓ r)).trans
          (P.setInterps[r.1]).atomCount_le_enc_length).trans
          (hθ_le _ (List.getElem_mem r.2))).trans
        (by simpa using Nat.mul_le_mul ht_le (Nat.mul_le_mul_right L hk_le))
    nlinarith only [hnIneq, hC_ba_le, hinf_le, hreg_le]
  have hcardRow : nRow ≤ Mrows := by dsimp only [Mrows]; omega
  have hcardCol : nCol ≤ Ncols := by
    have h1 : t * P.numArrays ≤ Tmax * L := Nat.mul_le_mul ht_le hnA_le
    dsimp only [Ncols, Mrows]
    nlinarith only [hnCol, h1, hq_le, hnP_le, hnE_le, ht_le, hnA_le, hcard_ineqRow]
  have hamax_size : amax.size ≤ abits := size_amax_le L Tmax (Nat.le_add_left L _)
  change (1 + nCol * (nRow * amax) ^ (2 * nRow + 1)).size ≤
    Ncols + (2 * Mrows + 1) * (Mrows + abits + 1) + 4
  nlinarith only [Nat.size_add_le 1 (nCol * (nRow * amax) ^ (2 * nRow + 1)),
    Nat.size_mul_le nCol ((nRow * amax) ^ (2 * nRow + 1)),
    Nat.size_pow_le (nRow * amax) (2 * nRow + 1), Nat.size_mul_le nRow amax,
    (Nat.size_le_self nCol).trans hcardCol, (Nat.size_le_self nRow).trans hcardRow,
    show (1 : ℕ).size = 1 from Nat.size_one, hcardRow, hamax_size]

private lemma eq_of_ba_slack {a inc b c S r sl : ℤ} (hsp : S = a + inc + b + c)
    (hsl : sl = r - S) : a + (b + (c + sl)) = r - inc := by linarith
private lemma eq_of_inf_slack {x f S r sl : ℤ} (hsp : S = x + f) (hsl : sl = r - S) :
    f + (x + sl) = r := by linarith
private lemma le_of_ba_slack {a inc b c sl r : ℤ} (h : a + (b + (c + sl)) = r - inc)
    (hs : 0 ≤ sl) : a + inc + b + c ≤ r := by linarith
private lemma le_of_inf_slack {x f sl r : ℤ} (h : f + (x + sl) = r) (hs : 0 ≤ sl) :
    x + f ≤ r := by linarith
private lemma eq_of_add_neg_int {a b c : ℤ} (h : a + -b = c) : a = c + b := by linarith

private lemma papadimitriou_small_solution_fintype {R C : Type} [Fintype R] [Fintype C]
    {a : ℕ} (A : Matrix R C ℤ) (b : R → ℤ)
    (hA : ∀ r c, -(a : ℤ) ≤ A r c ∧ A r c ≤ (a : ℤ))
    (hb : ∀ r, -(a : ℤ) ≤ b r ∧ b r ≤ (a : ℤ))
    (hsol : ∃ z : C → ℕ, A *ᵥ (fun c => (z c : ℤ)) = b) :
    ∃ z : C → ℕ, A *ᵥ (fun c => (z c : ℤ)) = b ∧
      ∀ c, z c ≤ Fintype.card C * (Fintype.card R * a) ^ (2 * Fintype.card R + 1) := by
  classical
  let eR := Fintype.equivFin R; let eC := Fintype.equivFin C
  obtain ⟨z₀, hz₀⟩ := hsol
  have hsolFin :
      (A.submatrix eR.symm eC.symm) *ᵥ (fun c => (z₀ (eC.symm c) : ℤ)) = b ∘ eR.symm := by
    ext i; change ∑ j, A (eR.symm i) (eC.symm j) * (z₀ (eC.symm j) : ℤ) = b (eR.symm i)
    rw [eC.symm.sum_comp (fun c => A (eR.symm i) c * (z₀ c : ℤ))]; exact congrFun hz₀ (eR.symm i)
  obtain ⟨zFin, hzFin_eq, hzFin_bd⟩ :=
    (papadimitriou_small_solution (A.submatrix eR.symm eC.symm) (b ∘ eR.symm)
      (fun i j => hA _ _) (fun i => hb _)).mp ⟨fun c => z₀ (eC.symm c), hsolFin⟩
  refine ⟨fun c => zFin (eC c), ?_, fun c => hzFin_bd (eC c)⟩
  ext r; have hi := congrFun hzFin_eq (eR r)
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
    Equiv.symm_apply_apply] at hi
  change ∑ c, A r c * (zFin (eC c) : ℤ) = b r
  rw [← eC.symm.sum_comp (fun c => A r c * (zFin (eC c) : ℤ))]
  simp only [Equiv.apply_symm_apply]; exact hi

private lemma papadimitriou_shrink_card {P : GenPowerCardInstance} {t : ℕ}
    (β_inf : Fin P.setInterps.length → Bool)
    (activeSig : Fin t → Fin P.setInterps.length → Bool)
    (initCnt : Fin t → ℕ) (incBool : Fin P.inclusions.length → Bool)
    (f₀ : Fin P.numParams → ℕ) (ex₀ : Fin P.extraVars → ℕ)
    (x₀_inf : Fin P.numArrays → ℕ) (x₀_reg : Fin t → Fin P.numArrays → ℕ)
    (C_ba : List LinearIneq)
    (C_inf : Fin P.setInterps.length → List LinearIneq)
    (C_reg : Fin t → Fin P.setInterps.length → List LinearIneq)
    (ht_le : t ≤ 2 * (encGenPowerCard P).length * (8 * (encGenPowerCard P).length + 4) +
      (encGenPowerCard P).length)
    (hinit_pos : ∀ ℓ, 1 ≤ initCnt ℓ)
    (hC_ba_mem : C_ba ∈ P.baFormula.dnfBranches)
    (hC_ba_holds : ∀ ineq ∈ C_ba, ineq.Holds (fullBaVec P (fun j : Fin P.cardExprs.length =>
      ∑ ℓ : Fin t, initCnt ℓ *
        if (P.cardExprs[j.1]).evalBool (List.ofFn (activeSig ℓ)) then 1 else 0)
      incBool f₀ ex₀))
    (hC_inf_mem : ∀ r, C_inf r ∈ (P.setInterps[r.1]).dnfAux (β_inf r))
    (hC_inf_holds : ∀ r, ∀ ineq ∈ C_inf r, ineq.Holds (appendFin x₀_inf f₀))
    (hC_reg_mem : ∀ ℓ r, C_reg ℓ r ∈ (P.setInterps[r.1]).dnfAux (activeSig ℓ r))
    (hC_reg_holds : ∀ ℓ r, ∀ ineq ∈ C_reg ℓ r, ineq.Holds (appendFin (x₀_reg ℓ) f₀)) :
    ∃ (cardStar : Fin P.cardExprs.length → ℕ) (fStar : Fin P.numParams → ℕ)
      (exStar : Fin P.extraVars → ℕ) (xInfStar : Fin P.numArrays → ℕ)
      (cntStar : Fin t → ℕ) (xRegStar : Fin t → Fin P.numArrays → ℕ),
      (∀ ℓ, 1 ≤ cntStar ℓ) ∧
      (∀ ineq ∈ C_ba, ineq.Holds (fullBaVec P cardStar incBool fStar exStar)) ∧
      (∀ r, ∀ ineq ∈ C_inf r, ineq.Holds (appendFin xInfStar fStar)) ∧
      (∀ ℓ r, ∀ ineq ∈ C_reg ℓ r, ineq.Holds (appendFin (xRegStar ℓ) fStar)) ∧
      (∀ j : Fin P.cardExprs.length, cardStar j = ∑ ℓ : Fin t,
        if (P.cardExprs[j.1]).evalBool (List.ofFn (activeSig ℓ)) then cntStar ℓ else 0) ∧
      (encGenPowerCardWitness ((List.ofFn fStar, List.ofFn exStar),
        ((List.ofFn β_inf, List.ofFn xInfStar), List.ofFn fun ℓ : Fin t =>
          (List.ofFn (activeSig ℓ), cntStar ℓ, List.ofFn (xRegStar ℓ))))).length ≤
        genPowerCardWitnessPoly.eval (encGenPowerCard P).length := by
  classical
  set L := (encGenPowerCard P).length
  obtain ⟨_, _, _, _, _, hm_le, hba_le, hθ_le⟩ := encGenPowerCard_bounds P
  let k := P.setInterps.length
  let q := P.cardExprs.length
  set Tmax := 2 * L * (8 * L + 4) + L
  let gCard (ℓ : Fin t) (j : Fin q) : ℕ :=
    if (P.cardExprs[j.1]).evalBool (List.ofFn (activeSig ℓ)) then 1 else 0
  let card₀ : Fin q → ℕ := fun j => ∑ ℓ : Fin t, initCnt ℓ * gCard ℓ j
  let IneqRow :=
    Fin C_ba.length ⊕
    (Σ r : Fin k, Fin (C_inf r).length) ⊕
    (Σ ℓ : Fin t, Σ r : Fin k, Fin (C_reg ℓ r).length)
  let Row := IneqRow ⊕ Fin q
  let Col :=
    ((Fin q ⊕ Fin P.numParams) ⊕ (Fin P.extraVars ⊕ Fin t)) ⊕
    ((Fin P.numArrays ⊕ (Fin t × Fin P.numArrays)) ⊕ IneqRow)
  let A : Matrix Row Col ℤ := fun row col =>
    match row with
    | .inl (.inl s) => match col with
      | .inl (.inl (.inl j)) => (C_ba[s.1]).coeffs.getD j.1 0
      | .inl (.inl (.inr j)) => (C_ba[s.1]).coeffs.getD (q + P.inclusions.length + j.1) 0
      | .inl (.inr (.inl j)) =>
          (C_ba[s.1]).coeffs.getD (q + P.inclusions.length + P.numParams + j.1) 0
      | .inr (.inr (.inl s')) => if s = s' then 1 else 0
      | _ => 0
    | .inl (.inr (.inl ⟨r, s⟩)) => match col with
      | .inl (.inl (.inr j)) => ((C_inf r)[s.1]).coeffs.getD (P.numArrays + j.1) 0
      | .inr (.inl (.inl j)) => ((C_inf r)[s.1]).coeffs.getD j.1 0
      | .inr (.inr (.inr (.inl p))) =>
          if (⟨r, s⟩ : Σ r : Fin k, Fin (C_inf r).length) = p then 1 else 0
      | _ => 0
    | .inl (.inr (.inr ⟨ℓ, r, s⟩)) => match col with
      | .inl (.inl (.inr j)) => ((C_reg ℓ r)[s.1]).coeffs.getD (P.numArrays + j.1) 0
      | .inr (.inl (.inr (ℓ', j))) => if ℓ = ℓ' then ((C_reg ℓ r)[s.1]).coeffs.getD j.1 0 else 0
      | .inr (.inr (.inr (.inr p))) =>
          if (⟨ℓ, r, s⟩ : Σ ℓ : Fin t, Σ r : Fin k, Fin (C_reg ℓ r).length) = p then 1 else 0
      | _ => 0
    | .inr j => match col with
      | .inl (.inl (.inl j')) => if j = j' then 1 else 0
      | .inl (.inr (.inr ℓ)) => -(gCard ℓ j : ℤ)
      | _ => 0
  let incOffset (s : Fin C_ba.length) : ℤ :=
    ∑ m : Fin P.inclusions.length,
      (C_ba[s.1]).coeffs.getD (q + m.1) 0 * ((if incBool m then 1 else 0 : ℕ) : ℤ)
  let rhs : Row → ℤ := fun row =>
    match row with
    | .inl (.inl s) => (C_ba[s.1]).rhs - incOffset s
    | .inl (.inr (.inl ⟨r, s⟩)) => ((C_inf r)[s.1]).rhs
    | .inl (.inr (.inr ⟨ℓ, r, s⟩)) => ((C_reg ℓ r)[s.1]).rhs
    | .inr j => ((∑ ℓ : Fin t, gCard ℓ j : ℕ) : ℤ)
  let z₀ : Col → ℕ := fun col =>
    match col with
    | .inl (.inl (.inl j)) => card₀ j
    | .inl (.inl (.inr j)) => f₀ j
    | .inl (.inr (.inl j)) => ex₀ j
    | .inl (.inr (.inr ℓ)) => initCnt ℓ - 1
    | .inr (.inl (.inl j)) => x₀_inf j
    | .inr (.inl (.inr (ℓ, j))) => x₀_reg ℓ j
    | .inr (.inr (.inl s)) =>
        ((C_ba[s.1]).rhs - ∑ idx : Fin (q + P.inclusions.length + P.numParams + P.extraVars),
          (C_ba[s.1]).coeffs.getD idx.1 0 * (fullBaVec P card₀ incBool f₀ ex₀ idx : ℤ)).toNat
    | .inr (.inr (.inr (.inl ⟨r, s⟩))) =>
        (((C_inf r)[s.1]).rhs - ∑ idx : Fin (P.numArrays + P.numParams),
          ((C_inf r)[s.1]).coeffs.getD idx.1 0 * ((appendFin x₀_inf f₀ idx : ℕ) : ℤ)).toNat
    | .inr (.inr (.inr (.inr ⟨ℓ, r, s⟩))) =>
        (((C_reg ℓ r)[s.1]).rhs - ∑ idx : Fin (P.numArrays + P.numParams),
          ((C_reg ℓ r)[s.1]).coeffs.getD idx.1 0 *
            ((appendFin (x₀_reg ℓ) f₀ idx : ℕ) : ℤ)).toNat
  have hsum_col : ∀ f : Col → ℤ, ∑ c : Col, f c =
      (∑ j, f (.inl (.inl (.inl j)))) + ((∑ j, f (.inl (.inl (.inr j)))) +
      ((∑ j, f (.inl (.inr (.inl j)))) + ((∑ ℓ, f (.inl (.inr (.inr ℓ)))) +
      ((∑ j, f (.inr (.inl (.inl j)))) + ((∑ p, f (.inr (.inl (.inr p)))) +
      ((∑ s, f (.inr (.inr (.inl s)))) + ((∑ p, f (.inr (.inr (.inr (.inl p))))) +
      (∑ p, f (.inr (.inr (.inr (.inr p)))))))))))) := fun f => by
    simp only [Col, IneqRow, Fintype.sum_sum_type, add_assoc]
  have hA_ba : ∀ (z : Col → ℕ) (s : Fin C_ba.length),
      (A *ᵥ fun c => (z c : ℤ)) (.inl (.inl s)) =
        (∑ j : Fin q, (C_ba[s.1]).coeffs.getD j.1 0 * (z (.inl (.inl (.inl j))) : ℤ)) +
        ((∑ j : Fin P.numParams,
          (C_ba[s.1]).coeffs.getD (q + P.inclusions.length + j.1) 0 *
            (z (.inl (.inl (.inr j))) : ℤ)) +
        ((∑ j : Fin P.extraVars,
          (C_ba[s.1]).coeffs.getD (q + P.inclusions.length + P.numParams + j.1) 0 *
            (z (.inl (.inr (.inl j))) : ℤ)) +
        (z (.inr (.inr (.inl s))) : ℤ))) := by
    intro z s; rw [Matrix.mulVec, dotProduct, hsum_col]; dsimp only [A]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [sum_ite_eq_single s (fun s' => (z (.inr (.inr (.inl s'))) : ℤ))]
  have hA_inf : ∀ (z : Col → ℕ) (r : Fin k) (s : Fin (C_inf r).length),
      (A *ᵥ fun c => (z c : ℤ)) (.inl (.inr (.inl ⟨r, s⟩))) =
        (∑ j : Fin P.numParams,
          ((C_inf r)[s.1]).coeffs.getD (P.numArrays + j.1) 0 * (z (.inl (.inl (.inr j))) : ℤ)) +
        ((∑ j : Fin P.numArrays,
          ((C_inf r)[s.1]).coeffs.getD j.1 0 * (z (.inr (.inl (.inl j))) : ℤ)) +
        (z (.inr (.inr (.inr (.inl ⟨r, s⟩)))) : ℤ)) := by
    intro z r s; rw [Matrix.mulVec, dotProduct, hsum_col]; dsimp only [A]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [sum_ite_eq_single (⟨r, s⟩ : Σ r' : Fin k, Fin (C_inf r').length)
      (fun p => (z (.inr (.inr (.inr (.inl p)))) : ℤ))]
  have hA_reg : ∀ (z : Col → ℕ) (ℓ : Fin t) (r : Fin k) (s : Fin (C_reg ℓ r).length),
      (A *ᵥ fun c => (z c : ℤ)) (.inl (.inr (.inr ⟨ℓ, r, s⟩))) =
        (∑ j : Fin P.numParams,
          ((C_reg ℓ r)[s.1]).coeffs.getD (P.numArrays + j.1) 0 * (z (.inl (.inl (.inr j))) : ℤ)) +
        ((∑ j : Fin P.numArrays,
          ((C_reg ℓ r)[s.1]).coeffs.getD j.1 0 * (z (.inr (.inl (.inr (ℓ, j)))) : ℤ)) +
        (z (.inr (.inr (.inr (.inr ⟨ℓ, r, s⟩)))) : ℤ)) := by
    intro z ℓ r s; rw [Matrix.mulVec, dotProduct, hsum_col]; dsimp only [A]
    simp only [zero_mul, Finset.sum_const_zero, zero_add]
    rw [sum_ite_eq_single (⟨ℓ, r, s⟩ : Σ ℓ' : Fin t, Σ r' : Fin k, Fin (C_reg ℓ' r').length)
      (fun p => (z (.inr (.inr (.inr (.inr p)))) : ℤ))]
    congr 1; congr 1
    rw [Fintype.sum_prod_type, Finset.sum_eq_single ℓ]
    · simp
    · intro ℓ' _ hne; apply Finset.sum_eq_zero; intro j _
      have : ℓ ≠ ℓ' := hne.symm; simp [this]
    · intro h; exact absurd (Finset.mem_univ ℓ) h
  have hA_card : ∀ (z : Col → ℕ) (j : Fin q),
      (A *ᵥ fun c => (z c : ℤ)) (.inr j) =
        (z (.inl (.inl (.inl j))) : ℤ) +
          -(∑ ℓ : Fin t, (gCard ℓ j : ℤ) * (z (.inl (.inr (.inr ℓ))) : ℤ)) := by
    intro z j; rw [Matrix.mulVec, dotProduct, hsum_col]; dsimp only [A]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add, neg_mul, Finset.sum_neg_distrib]
    rw [sum_ite_eq_single j (fun j' => (z (.inl (.inl (.inl j'))) : ℤ))]
  have hAz₀ : A *ᵥ (fun c => (z₀ c : ℤ)) = rhs := by
    ext row
    rcases row with (s | ⟨r, s⟩ | ⟨ℓ, r, s⟩) | j
    · rw [hA_ba]
      have hhs := hC_ba_holds C_ba[s.1] (List.getElem_mem s.2)
      have hsl := Int.toNat_of_nonneg (sub_nonneg.mpr hhs)
      have hsp := sum_fullBaVec P (C_ba[s.1]).coeffs card₀ incBool f₀ ex₀
      exact eq_of_ba_slack hsp hsl
    · rw [hA_inf]
      have hhs := hC_inf_holds r (C_inf r)[s.1] (List.getElem_mem s.2)
      have hsl := Int.toNat_of_nonneg (sub_nonneg.mpr hhs)
      have hsp := sum_appendFin ((C_inf r)[s.1]).coeffs x₀_inf f₀
      exact eq_of_inf_slack hsp hsl
    · rw [hA_reg]
      have hhs := hC_reg_holds ℓ r (C_reg ℓ r)[s.1] (List.getElem_mem s.2)
      have hsl := Int.toNat_of_nonneg (sub_nonneg.mpr hhs)
      have hsp := sum_appendFin ((C_reg ℓ r)[s.1]).coeffs (x₀_reg ℓ) f₀
      exact eq_of_inf_slack hsp hsl
    · rw [hA_card]
      have hshift : ∀ ℓ : Fin t, (initCnt ℓ : ℤ) * (gCard ℓ j : ℤ) =
          (gCard ℓ j : ℤ) + ((initCnt ℓ - 1 : ℕ) : ℤ) * (gCard ℓ j : ℤ) := fun ℓ => by
        have hp := hinit_pos ℓ
        conv_lhs => rw [show initCnt ℓ = 1 + (initCnt ℓ - 1) by omega]
        push_cast; ring
      have hZ : (card₀ j : ℤ) = (∑ ℓ : Fin t, (gCard ℓ j : ℤ)) +
          ∑ ℓ : Fin t, ((initCnt ℓ - 1 : ℕ) : ℤ) * (gCard ℓ j : ℤ) := by
        rw [show (card₀ j : ℤ) = ∑ ℓ : Fin t, (initCnt ℓ : ℤ) * (gCard ℓ j : ℤ) by
          dsimp only [card₀]; push_cast; rfl,
          Finset.sum_congr rfl fun ℓ _ => hshift ℓ, Finset.sum_add_distrib]
      have hcomm : ∑ ℓ : Fin t, (gCard ℓ j : ℤ) * ((initCnt ℓ - 1 : ℕ) : ℤ) =
          ∑ ℓ : Fin t, ((initCnt ℓ - 1 : ℕ) : ℤ) * (gCard ℓ j : ℤ) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      dsimp only [z₀, rhs]; rw [hZ, ← hcomm, Nat.cast_sum]; ring
  set amax : ℕ := (L + 1) * (2 ^ L + 1) + Tmax + 1
  have h2L_le : ((2 ^ L + 1 : ℕ) : ℤ) ≤ (amax : ℤ) :=
    Int.ofNat_le.mpr ((Nat.le_mul_of_pos_left (2 ^ L + 1) (Nat.succ_pos L)).trans
      (Nat.le_succ_of_le (Nat.le_add_right _ Tmax)))
  have h0_le_amax : (0 : ℤ) ≤ (amax : ℤ) := Nat.cast_nonneg amax
  have h0_abs : |(0 : ℤ)| ≤ (amax : ℤ) := by rw [abs_zero]; exact h0_le_amax
  have h1_le_amaxZ : (1 : ℤ) ≤ (amax : ℤ) := Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le _))
  have hite01 : ∀ (p : Prop) [Decidable p], |(if p then (1 : ℤ) else 0)| ≤ (amax : ℤ) :=
    fun p _ => by split_ifs <;> simp [h0_le_amax, h1_le_amaxZ]
  have hcoeff_bd : ∀ {pol : Bool} {φ : QFLIAFormula}, (encQFLIA φ).length ≤ L →
      ∀ {C : List LinearIneq}, C ∈ φ.dnfAux pol → ∀ {ineq : LinearIneq}, ineq ∈ C →
      ∀ idx : ℕ, |ineq.coeffs.getD idx 0| ≤ (amax : ℤ) := by
    intro pol φ hφ C hC ineq hineq idx
    by_cases hlt : idx < ineq.coeffs.length
    · rw [List.getD_eq_getElem _ _ hlt]
      exact ((dnfAux_entry_bounds _ _ hφ _ hC _ hineq).1 _ (List.getElem_mem hlt)).trans h2L_le
    · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hlt)]; exact h0_abs
  have hA_bd : ∀ row col, -(amax : ℤ) ≤ A row col ∧ A row col ≤ (amax : ℤ) := by
    intro row col; apply abs_le.mp
    rcases row with (s | ⟨r, s⟩ | ⟨ℓ, r, s⟩) | j
    · rcases col with ((_ | _) | (_ | _)) | (_ | (_ | _))
      · exact hcoeff_bd hba_le hC_ba_mem (List.getElem_mem s.2) _
      · exact hcoeff_bd hba_le hC_ba_mem (List.getElem_mem s.2) _
      · exact hcoeff_bd hba_le hC_ba_mem (List.getElem_mem s.2) _
      · exact h0_abs
      · exact h0_abs
      · exact hite01 _
      · exact h0_abs
    · rcases col with ((_ | _) | _) | ((_ | _) | (_ | (_ | _)))
      · exact h0_abs
      · exact hcoeff_bd (hθ_le _ (List.getElem_mem r.2)) (hC_inf_mem r) (List.getElem_mem s.2) _
      · exact h0_abs
      · exact hcoeff_bd (hθ_le _ (List.getElem_mem r.2)) (hC_inf_mem r) (List.getElem_mem s.2) _
      · exact h0_abs
      · exact h0_abs
      · exact hite01 _
      · exact h0_abs
    · rcases col with ((_ | _) | _) | ((_ | ⟨_, _⟩) | (_ | (_ | _)))
      · exact h0_abs
      · exact hcoeff_bd (hθ_le _ (List.getElem_mem r.2)) (hC_reg_mem ℓ r) (List.getElem_mem s.2) _
      · exact h0_abs
      · exact h0_abs
      · dsimp only [A]; split_ifs
        · exact hcoeff_bd (hθ_le _ (List.getElem_mem r.2)) (hC_reg_mem ℓ r) (List.getElem_mem s.2) _
        · exact h0_abs
      · exact h0_abs
      · exact h0_abs
      · exact hite01 _
    · rcases col with ((_ | _) | (_ | _)) | _
      · exact hite01 _
      · exact h0_abs
      · exact h0_abs
      · dsimp only [A, gCard]; rw [abs_neg]; split_ifs <;> simp [h0_le_amax, h1_le_amaxZ]
      · exact h0_abs
  have hrhs_bd : ∀ row, -(amax : ℤ) ≤ rhs row ∧ rhs row ≤ (amax : ℤ) := by
    intro row; apply abs_le.mp
    rcases row with (s | ⟨r, s⟩ | ⟨ℓ, r, s⟩) | j
    · dsimp only [rhs]
      have hr : |(C_ba[s.1]).rhs| ≤ ((2 ^ L + 1 : ℕ) : ℤ) :=
        (dnfAux_entry_bounds true P.baFormula hba_le C_ba hC_ba_mem _ (List.getElem_mem s.2)).2
      have hoff : |incOffset s| ≤ (L : ℤ) * ((2 ^ L + 1 : ℕ) : ℤ) := by
        calc |incOffset s| ≤ ∑ m : Fin P.inclusions.length,
              |(C_ba[s.1]).coeffs.getD (q + m.1) 0 * ((if incBool m then 1 else 0 : ℕ) : ℤ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m : Fin P.inclusions.length, ((2 ^ L + 1 : ℕ) : ℤ) := by
              apply Finset.sum_le_sum; intro m _
              rw [abs_mul]
              have h1 : |(C_ba[s.1]).coeffs.getD (q + m.1) 0| ≤ ((2 ^ L + 1 : ℕ) : ℤ) := by
                by_cases hlt : q + m.1 < (C_ba[s.1]).coeffs.length
                · rw [List.getD_eq_getElem _ _ hlt]
                  exact (dnfAux_entry_bounds true P.baFormula hba_le C_ba hC_ba_mem _
                    (List.getElem_mem s.2)).1 _ (List.getElem_mem hlt)
                · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hlt), abs_zero]; positivity
              have h2 : |((if incBool m then 1 else 0 : ℕ) : ℤ)| ≤ 1 := by split_ifs <;> simp
              exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans (by rw [mul_one]; exact h1)
          _ = (P.inclusions.length : ℤ) * ((2 ^ L + 1 : ℕ) : ℤ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (L : ℤ) * ((2 ^ L + 1 : ℕ) : ℤ) :=
              mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hm_le) (Nat.cast_nonneg _)
      calc |(C_ba[s.1]).rhs - incOffset s|
          ≤ |(C_ba[s.1]).rhs| + |incOffset s| := abs_sub _ _
        _ ≤ ((2 ^ L + 1 : ℕ) : ℤ) + (L : ℤ) * ((2 ^ L + 1 : ℕ) : ℤ) := add_le_add hr hoff
        _ = (((L + 1) * (2 ^ L + 1) : ℕ) : ℤ) := by push_cast; ring
        _ ≤ (amax : ℤ) := Int.ofNat_le.mpr (Nat.le_succ_of_le (Nat.le_add_right _ Tmax))
    · exact ((dnfAux_entry_bounds _ _ (hθ_le _ (List.getElem_mem r.2)) _ (hC_inf_mem r) _
        (List.getElem_mem s.2)).2).trans h2L_le
    · exact ((dnfAux_entry_bounds _ _ (hθ_le _ (List.getElem_mem r.2)) _ (hC_reg_mem ℓ r) _
        (List.getElem_mem s.2)).2).trans h2L_le
    · dsimp only [rhs]; rw [abs_of_nonneg (Nat.cast_nonneg _)]
      have h1 : ∑ ℓ : Fin t, gCard ℓ j ≤ t :=
        (Finset.sum_le_sum (g := fun _ => 1) fun ℓ _ => by
          dsimp only [gCard]; split_ifs <;> decide).trans
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one])
      exact Int.ofNat_le.mpr (h1.trans (ht_le.trans (Nat.le_succ_of_le (Nat.le_add_left Tmax _))))
  obtain ⟨zStar, hAzStar, hzStar_bd⟩ :=
    papadimitriou_small_solution_fintype A rhs hA_bd hrhs_bd ⟨z₀, hAz₀⟩
  let cardStar : Fin q → ℕ := fun j => zStar (.inl (.inl (.inl j)))
  let fStar : Fin P.numParams → ℕ := fun j => zStar (.inl (.inl (.inr j)))
  let exStar : Fin P.extraVars → ℕ := fun j => zStar (.inl (.inr (.inl j)))
  let xInfStar : Fin P.numArrays → ℕ := fun j => zStar (.inr (.inl (.inl j)))
  let xRegStar (ℓ : Fin t) : Fin P.numArrays → ℕ := fun j => zStar (.inr (.inl (.inr (ℓ, j))))
  let cntStar (ℓ : Fin t) : ℕ := 1 + zStar (.inl (.inr (.inr ℓ)))
  refine ⟨cardStar, fStar, exStar, xInfStar, cntStar, xRegStar, fun _ => Nat.le_add_right 1 _,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro ineq hineq
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hineq
    have hrow := congrFun hAzStar (.inl (.inl ⟨s, hs⟩)); rw [hA_ba] at hrow
    rw [LinearIneq.holds_iff_sum_le, sum_fullBaVec]
    exact le_of_ba_slack hrow (Nat.cast_nonneg _)
  · intro r ineq hineq
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hineq
    have hrow := congrFun hAzStar (.inl (.inr (.inl ⟨r, ⟨s, hs⟩⟩))); rw [hA_inf] at hrow
    rw [LinearIneq.holds_iff_sum_le, sum_appendFin]
    exact le_of_inf_slack hrow (Nat.cast_nonneg _)
  · intro ℓ r ineq hineq
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hineq
    have hrow := congrFun hAzStar (.inl (.inr (.inr ⟨ℓ, r, ⟨s, hs⟩⟩))); rw [hA_reg] at hrow
    rw [LinearIneq.holds_iff_sum_le, sum_appendFin]
    exact le_of_inf_slack hrow (Nat.cast_nonneg _)
  · intro j
    have hrow := congrFun hAzStar (.inr j); rw [hA_card] at hrow
    dsimp only [rhs] at hrow; rw [Nat.cast_sum] at hrow
    apply Int.ofNat_inj.mp; rw [Nat.cast_sum]
    have hterm : ∀ ℓ : Fin t,
        ((if (P.cardExprs[j.1]'j.2).evalBool (List.ofFn (activeSig ℓ)) then cntStar ℓ else 0 : ℕ)
          : ℤ) = (gCard ℓ j : ℤ) + (gCard ℓ j : ℤ) * (zStar (.inl (.inr (.inr ℓ))) : ℤ) := by
      intro ℓ; dsimp only [gCard, cntStar]
      split_ifs <;> simp [Nat.cast_add]
    rw [Finset.sum_congr rfl fun ℓ _ => hterm ℓ, Finset.sum_add_distrib]
    exact eq_of_add_neg_int hrow
  · have hMsol_size := card_papadimitriou_size_bound (nIneqRow := Fintype.card IneqRow)
      (nRow := Fintype.card Row) (nCol := Fintype.card Col)
      ht_le hC_ba_mem hC_inf_mem hC_reg_mem
      (by simp only [IneqRow, k, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]; ring)
      (by simp only [Row, q, Fintype.card_sum, Fintype.card_fin])
      (by simp only [Col, q, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]; ring)
    exact witness_enc_length_bound β_inf activeSig fStar exStar xInfStar cntStar xRegStar
      ht_le hMsol_size
      (fun j => (hzStar_bd _).trans (Nat.le_add_left _ 1))
      (fun j => (hzStar_bd _).trans (Nat.le_add_left _ 1))
      (fun j => (hzStar_bd _).trans (Nat.le_add_left _ 1))
      (fun ℓ => Nat.add_le_add_left (hzStar_bd _) 1)
      (fun ℓ j => (hzStar_bd _).trans (Nat.le_add_left _ 1))

private theorem exists_checkGenPowerCard {P : GenPowerCardInstance} (hP : P ∈ GenPowerCardSat) :
    ∃ cert : GenPowerCardWitness, checkGenPowerCard (P, cert) = true ∧
      (encGenPowerCardWitness cert).length ≤
        genPowerCardWitnessPoly.eval (encGenPowerCard P).length := by
  classical
  obtain ⟨β_inf, t, activeSig, initCnt, incBool, f₀, ex₀, x₀_inf, x₀_reg,
    ht_le, hinit_pos, hcard_inf_false, hinc_spec, hx₀_inf_sig, hx₀_reg_sig, hba₀_holds⟩ :=
    active_regions_of_sat hP
  let k := P.setInterps.length
  let q := P.cardExprs.length
  let card₀ : Fin q → ℕ := fun j => ∑ ℓ : Fin t, initCnt ℓ *
    if (P.cardExprs[j.1]).evalBool (List.ofFn (activeSig ℓ)) then 1 else 0
  obtain ⟨C_ba, hC_ba_mem, hC_ba_holds⟩ :=
    (P.baFormula.holds_iff_exists_dnfBranch (fullBaVec P card₀ incBool f₀ ex₀)).mp hba₀_holds
  have hbr_ex : ∀ (β : Fin k → Bool) (xvec : Fin P.numArrays → ℕ),
      (∀ r : Fin k, (P.setInterps[r.1]).Holds (appendFin xvec f₀) ↔ β r = true) →
      ∀ r : Fin k, ∃ C ∈ (P.setInterps[r.1]).dnfAux (β r),
        ∀ ineq ∈ C, ineq.Holds (appendFin xvec f₀) := fun β xvec hβ r => by
    rw [dnfAux_holds_iff]; cases hbr : β r
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact fun h => by simp [hβ r, hbr] at h
    · simp only [↓reduceIte]; exact (hβ r).mpr hbr
  have hC_inf_ex := hbr_ex β_inf x₀_inf hx₀_inf_sig
  have hC_reg_ex := fun ℓ => hbr_ex (activeSig ℓ) (x₀_reg ℓ) (hx₀_reg_sig ℓ)
  let C_inf (r : Fin k) : List LinearIneq := (hC_inf_ex r).choose
  let C_reg (ℓ : Fin t) (r : Fin k) : List LinearIneq := (hC_reg_ex ℓ r).choose
  obtain ⟨cardStar, fStar, exStar, xInfStar, cntStar, xRegStar, hcnt_pos, hC_ba_star,
    hC_inf_star, hC_reg_star, hcard_eq, hlen_bd⟩ :=
    papadimitriou_shrink_card β_inf activeSig initCnt incBool f₀ ex₀ x₀_inf x₀_reg
      C_ba C_inf C_reg ht_le hinit_pos hC_ba_mem hC_ba_holds
      (fun r => (hC_inf_ex r).choose_spec.1) (fun r => (hC_inf_ex r).choose_spec.2)
      (fun ℓ r => (hC_reg_ex ℓ r).choose_spec.1) (fun ℓ r => (hC_reg_ex ℓ r).choose_spec.2)
  let finRegsStar : List (List Bool × ℕ × List ℕ) :=
    List.ofFn fun ℓ : Fin t => (List.ofFn (activeSig ℓ), cntStar ℓ, List.ofFn (xRegStar ℓ))
  let cert : GenPowerCardWitness :=
    ((List.ofFn fStar, List.ofFn exStar),
      ((List.ofFn β_inf, List.ofFn xInfStar), finRegsStar))
  refine ⟨cert, ?_, hlen_bd⟩
  have hreg_ok : ∀ (β : Fin k → Bool) (xvec : Fin P.numArrays → ℕ),
      (∀ r : Fin k, (P.setInterps[r.1]).Holds (appendFin xvec fStar) ↔ β r = true) →
      checkRegionSig P.numArrays P.setInterps (List.ofFn fStar) (List.ofFn β) (List.ofFn xvec) =
        true := by
    intro β xvec hβ
    rw [checkRegionSig_eq_true_iff]
    refine ⟨⟨by simp [k], by simp⟩, fun θr hθr => ?_⟩
    obtain ⟨r, hr, heq⟩ := List.getElem_of_mem hθr
    have hr' : r < k := by simp only [List.length_zipIdx] at hr; exact hr
    have hθ1 : θr.1 = P.setInterps[r] := by
      have := congrArg Prod.fst heq; simpa [List.getElem_zipIdx] using this.symm
    have hθ2 : θr.2 = r := by
      have := congrArg Prod.snd heq; simpa [List.getElem_zipIdx] using this.symm
    rw [hθ1, hθ2, ← ofFn_appendFin, List.getD_eq_getElem _ _ (by simp [hr']), List.getElem_ofFn]
    have hiff := ((P.setInterps[r]).eval_ofFn_iff (appendFin xvec fStar)).trans (hβ ⟨r, hr'⟩)
    cases hbr : β ⟨r, hr'⟩ <;> simp_all
  have hinf_ok : ∀ r : Fin k, (P.setInterps[r.1]).Holds (appendFin xInfStar fStar) ↔
      β_inf r = true := fun r => by
    have hd := (dnfAux_holds_iff (β_inf r) (P.setInterps[r.1]) (appendFin xInfStar fStar)).mp
      ⟨C_inf r, (hC_inf_ex r).choose_spec.1, hC_inf_star r⟩
    cases h : β_inf r <;> simp_all
  have hfin_ok : ∀ (ℓ : Fin t) (r : Fin k),
      (P.setInterps[r.1]).Holds (appendFin (xRegStar ℓ) fStar) ↔ activeSig ℓ r = true :=
    fun ℓ r => by
      have hd := (dnfAux_holds_iff (activeSig ℓ r) (P.setInterps[r.1])
        (appendFin (xRegStar ℓ) fStar)).mp
        ⟨C_reg ℓ r, (hC_reg_ex ℓ r).choose_spec.1, hC_reg_star ℓ r⟩
      cases h : activeSig ℓ r <;> simp_all
  rw [checkGenPowerCard_eq_true_iff]
  dsimp only [cert]
  refine ⟨by simp, by simp, hreg_ok β_inf xInfStar hinf_ok, ?_, ?_, ?_⟩
  · intro reg hreg
    simp only [finRegsStar, List.mem_ofFn] at hreg
    obtain ⟨ℓ, rfl⟩ := hreg
    exact hreg_ok (activeSig ℓ) (xRegStar ℓ) (hfin_ok ℓ)
  · exact hcard_inf_false
  · have hcardVals_eq : (P.cardExprs.map fun T =>
          (finRegsStar.map fun reg => if T.evalBool reg.1 then reg.2.1 else 0).sum) =
        List.ofFn cardStar := by
      apply List.ext_getElem (by simp)
      intro j hj _
      have hj' : j < q := by simpa [q] using hj
      simp only [List.getElem_map, List.getElem_ofFn, finRegsStar, List.map_ofFn,
        Function.comp_def, List.sum_ofFn]
      exact (hcard_eq ⟨j, hj'⟩).symm
    have hincVals_eq : (P.inclusions.map fun ef =>
          if (ef.1.evalBool (List.ofFn β_inf) && !(ef.2.evalBool (List.ofFn β_inf))) ||
              finRegsStar.any (fun reg =>
                decide (0 < reg.2.1) && ef.1.evalBool reg.1 && !(ef.2.evalBool reg.1))
          then 0 else 1) =
        List.ofFn fun m : Fin P.inclusions.length => if incBool m then 1 else 0 := by
      apply List.ext_getElem (by simp)
      intro idx hidx _
      have hidx' : idx < P.inclusions.length := by simpa using hidx
      simp only [List.getElem_map, List.getElem_ofFn]
      have hany : finRegsStar.any (fun reg =>
          decide (0 < reg.2.1) && (P.inclusions[idx]).1.evalBool reg.1 &&
            !((P.inclusions[idx]).2.evalBool reg.1)) =
          (List.finRange t).any (fun ℓ =>
            (P.inclusions[idx]).1.evalBool (List.ofFn (activeSig ℓ)) &&
              !((P.inclusions[idx]).2.evalBool (List.ofFn (activeSig ℓ)))) := by
        simp only [finRegsStar, List.ofFn_eq_map, List.any_map, Function.comp_def]
        congr 1; funext ℓ; have hp := hcnt_pos ℓ
        simp [show 0 < cntStar ℓ by omega]
      rw [hany, hinc_spec ⟨idx, hidx'⟩]
      cases incBool ⟨idx, hidx'⟩ <;> rfl
    rw [hcardVals_eq, hincVals_eq, ← ofFn_fullBaVec, P.baFormula.eval_ofFn_iff,
      P.baFormula.holds_iff_exists_dnfBranch]
    exact ⟨C_ba, hC_ba_mem, hC_ba_star⟩

/-- **Theorem (`main.tex:169-171`, Raya–Kunčak VMCAI 2022)**:
The existential theory `Th_{∃*}(P(A, ℕ))` of the generalised power structure over linear
integer arithmetic is in `NP` even when the algebra of indices `P(ℕ)` includes a cardinality
operator and linear arithmetic constraints on cardinalities. -/
theorem genPowerCard_mem_NP : GenPowerCardSat ∈ NP encGenPowerCard :=
  mem_NP_of_check decGenPowerCardWitness computableInPolyTime_checkGenPowerCard
    (fun _ _ h => checkGenPowerCard_sound h) (fun _ h => exists_checkGenPowerCard h)

/-- Non-degenerate intended-domain witness for `GenPowerCardSat`: two arrays `a₀, a₁ : ℕ → ℕ`
with `|{i | a₀ i = 1}| = 2` and `{i | a₀ i = 1} ⊆ {i | a₁ i = 2}`. -/
theorem genPowerCardSat_nondegenerate_witness :
    ({ numArrays := 2, numParams := 0, extraVars := 0,
       setInterps := [.and (.atom ⟨[1, 0], 1⟩) (.atom ⟨[-1, 0], -1⟩),
         .and (.atom ⟨[0, 1], 2⟩) (.atom ⟨[0, -1], -2⟩)],
       cardExprs := [.var 0], inclusions := [(.var 0, .var 1)],
       baFormula := .and (.and (.atom ⟨[1, 0], 2⟩) (.atom ⟨[-1, 0], -2⟩))
         (.atom ⟨[0, -1], -1⟩) } : GenPowerCardInstance) ∈ GenPowerCardSat := by
  classical
  let a : Fin 2 → ℕ → ℕ := fun j i =>
    if j.1 = 0 then (if i < 2 then 1 else 0) else (if i < 2 then 2 else 0)
  let sets : ℕ → Set ℕ := fun r =>
    if hr : r < 2 then {i : ℕ | ([QFLIAFormula.and (.atom ⟨[1, 0], 1⟩) (.atom ⟨[-1, 0], -1⟩),
      .and (.atom ⟨[0, 1], 2⟩) (.atom ⟨[0, -1], -2⟩)][r]).Holds
        (appendFin (fun j : Fin 2 => a j i) Fin.elim0)} else ∅
  have hS : ∀ r < 2, (SetExpr.var r).evalSet sets = Set.Iio 2 := by
    intro r hr; ext i
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
    · simp only [SetExpr.evalSet_var, sets, hr, ↓reduceDIte, List.getElem_cons_succ,
        List.getElem_cons_zero, Set.mem_ofPred_eq, QFLIAFormula.holds_and,
        QFLIAFormula.holds_atom, LinearIneq.holds_iff_sum_le, Nat.add_zero, Fin.sum_univ_two,
        Fin.isValue, Fin.val_zero, Fin.val_one, List.getD_cons_zero, List.getD_cons_succ,
        Set.mem_Iio]
      rw [appendFin_of_lt _ _ (0 : Fin (2 + 0)) (by decide),
        appendFin_of_lt _ _ (1 : Fin (2 + 0)) (by decide)]
      dsimp only [a]; simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
      split_ifs <;> omega
  have hS0 := hS 0 (by decide)
  have hS1 := hS 1 (by decide)
  refine ⟨a, Fin.elim0, Fin.elim0, ?_, ?_⟩
  · intro T hT
    simp only [List.mem_singleton] at hT; subst hT
    simp only [List.length_cons, List.length_nil, Nat.zero_add]
    change (SetExpr.var 0).evalSet sets |>.Finite
    rw [hS0]; exact Set.finite_Iio 2
  · have hcard2 : (Set.Iio 2).ncard = 2 := by
      rw [show Set.Iio 2 = (Finset.range 2 : Set ℕ) by ext x; simp,
        Set.ncard_coe_finset, Finset.card_range]
    dsimp only
    simp only [List.length_cons, List.length_nil, Nat.zero_add, List.map_cons, List.map_nil]
    change QFLIAFormula.eval _ ([((SetExpr.var 0).evalSet sets).ncard] ++
      [if (SetExpr.var 0).evalSet sets ⊆ (SetExpr.var 1).evalSet sets then 1 else 0] ++
      List.ofFn (Fin.elim0 : Fin 0 → ℕ) ++ List.ofFn (Fin.elim0 : Fin 0 → ℕ)) = true
    simp only [hS0, hS1, subset_rfl, ↓reduceIte, hcard2, List.ofFn_zero, List.append_nil]
    have hof : ([2] ++ [1] : List ℕ) = List.ofFn ![2, 1] := rfl
    rw [hof, QFLIAFormula.eval_ofFn_iff]
    simp only [QFLIAFormula.holds_and, QFLIAFormula.holds_atom, LinearIneq.holds_iff_sum_le,
      Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, List.getD_cons_zero,
      List.getD_cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega

end

end Papers.arxiv_2311_06582
