module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02524.PerfMatchZWSpec

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# Appendix C (Part 1b): Polynomial-Time Bounds for `xsatToPerfMatchGraph`

This module proves polynomial-time computability of the ZW-calculus graph reduction
`xsatToPerfMatchGraph` and recovery function `xsatToPerfMatchPost` (`Theorem 8`,
`qpl_paper.tex:769–811`).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity Turing.MultiTapeTM

private lemma computableInPolyTime_zwEqZeroB :
    ComputableInPolyTime (fun n : ℕ ↦ n == 0) encNat encBool :=
  (ComputableInPolyTime.binary_lt' ComputableInPolyTime.id'
    (ComputableInPolyTime.const 1)).of_enc_eq fun n ↦ by rcases n with _ | _ <;> rfl

private lemma computableInPolyTime_zwIsEmptyU :
    ComputableInPolyTime (fun l : List ℕ ↦ l.isEmpty) (encList encUnary) encBool :=
  (computableInPolyTime_zwEqZeroB.comp (ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.length_list encUnary))).of_enc_eq fun l ↦ by cases l <;> rfl

private lemma computableInPolyTime_zwFilterIdx :
    ComputableInPolyTime (fun q : List ℕ × ℕ ↦ zwFilterIdx q.1 q.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  have hfilt : ComputableInPolyTime
      (fun q : List ℕ × ℕ ↦ q.1.filter fun e' ↦ decide (e' < q.2))
      (encPair (encList encUnary) encUnary) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.fst _ _) ?_
    have he' := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd (encPair (encList encUnary) encUnary) encUnary)
    have he := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd (encList encUnary) encUnary).comp
        (ComputableInPolyTime.fst (encPair (encList encUnary) encUnary) encUnary))
    exact ComputableInPolyTime.binary_lt' he' he
  exact (ComputableInPolyTime.length_list encUnary).comp hfilt

private lemma computableInPolyTime_zwFlatLits :
    ComputableInPolyTime zwFlatLits encCNF (encClause encNat) := by
  have hm : ComputableInPolyTime (fun Cs : CNF ℕ ↦ Cs.length) encCNF encUnary :=
    CNF.computableInPolyTime_length ComputableInPolyTime.id'
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hm) ?_
  exact ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.fst _ _)
    (ComputableInPolyTime.snd _ _) []

private lemma computableInPolyTime_zwFlatLitsLen :
    ComputableInPolyTime (fun Cs : CNF ℕ ↦ (zwFlatLits Cs).length) encCNF encUnary :=
  (ComputableInPolyTime.length_list (encPair encNat encBool)).comp computableInPolyTime_zwFlatLits

private lemma computableInPolyTime_zwPrevOccs :
    ComputableInPolyTime (fun q : CNF ℕ × ℕ ↦ zwPrevOccs (zwFlatLits q.1) q.2)
      (encPair encCNF encUnary) (encList encUnary) := by
  have hqCs := ComputableInPolyTime.fst encCNF encUnary
  have hqe := ComputableInPolyTime.snd encCNF encUnary
  have hlits_q := computableInPolyTime_zwFlatLits.comp hqCs
  have hcur_v := (ComputableInPolyTime.fst encNat encBool).comp
    (ComputableInPolyTime.listGetDWithInput hlits_q hqe (0, false))
  have hs1 := ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary
  have he' := ComputableInPolyTime.snd (encPair encCNF encUnary) encUnary
  have he'_v := (ComputableInPolyTime.fst encNat encBool).comp
    (ComputableInPolyTime.listGetDWithInput (hlits_q.comp hs1) he' (0, false))
  have heqv := ComputableInPolyTime.decide_eq' he'_v (hcur_v.comp hs1)
  exact (ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hqe) heqv).of_enc_eq
    fun _ ↦ rfl

private lemma computableInPolyTime_zwNextOccs :
    ComputableInPolyTime (fun q : CNF ℕ × ℕ ↦ zwNextOccs (zwFlatLits q.1) q.2)
      (encPair encCNF encUnary) (encList encUnary) := by
  have hqCs := ComputableInPolyTime.fst encCNF encUnary
  have hqe := ComputableInPolyTime.snd encCNF encUnary
  have hlits_q := computableInPolyTime_zwFlatLits.comp hqCs
  have hcur_v := (ComputableInPolyTime.fst encNat encBool).comp
    (ComputableInPolyTime.listGetDWithInput hlits_q hqe (0, false))
  have hs1 := ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary
  have he' := ComputableInPolyTime.snd (encPair encCNF encUnary) encUnary
  have he'_v := (ComputableInPolyTime.fst encNat encBool).comp
    (ComputableInPolyTime.listGetDWithInput (hlits_q.comp hs1) he' (0, false))
  have heqv := ComputableInPolyTime.decide_eq' he'_v (hcur_v.comp hs1)
  have hlt := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.unary_to_binary.comp (hqe.comp hs1))
    (ComputableInPolyTime.unary_to_binary.comp he')
  have hand := (ComputableInPolyTime.of_finite (encOut := encBool)
    (fun r : Bool × Bool ↦ r.1 && r.2)).comp (hlt.prod heqv)
  exact (ComputableInPolyTime.filterWithInput
    (test := fun (q : CNF ℕ × ℕ) (e' : ℕ) ↦
      decide (q.2 < e' ∧ ((zwFlatLits q.1).getD e' (0, false)).1 =
        ((zwFlatLits q.1).getD q.2 (0, false)).1))
    (ComputableInPolyTime.range.comp (computableInPolyTime_zwFlatLitsLen.comp hqCs))
    (hand.of_enc_eq fun _ ↦ by simp)).of_enc_eq fun _ ↦ rfl

private lemma computableInPolyTime_zwOneOccs :
    ComputableInPolyTime (fun Cs : CNF ℕ ↦ zwOneOccs (zwFlatLits Cs))
      encCNF (encList encUnary) := by
  have hpEmp := computableInPolyTime_zwIsEmptyU.comp computableInPolyTime_zwPrevOccs
  have hnEmp := computableInPolyTime_zwIsEmptyU.comp computableInPolyTime_zwNextOccs
  have hband := (ComputableInPolyTime.of_finite (encOut := encBool)
    (fun r : Bool × Bool ↦ r.1 && r.2)).comp (hpEmp.prod hnEmp)
  exact ComputableInPolyTime.filterWithInput
    (ComputableInPolyTime.range.comp computableInPolyTime_zwFlatLitsLen) hband

private lemma computableInPolyTime_zwNonFirstOccs :
    ComputableInPolyTime (fun Cs : CNF ℕ ↦ zwNonFirstOccs (zwFlatLits Cs))
      encCNF (encList encUnary) := by
  have hnot := (ComputableInPolyTime.of_finite (encOut := encBool) Bool.not).comp
    (computableInPolyTime_zwIsEmptyU.comp computableInPolyTime_zwPrevOccs)
  exact ComputableInPolyTime.filterWithInput
    (ComputableInPolyTime.range.comp computableInPolyTime_zwFlatLitsLen) hnot

private lemma computableInPolyTime_zwTwoPlusOccs :
    ComputableInPolyTime (fun Cs : CNF ℕ ↦ zwTwoPlusOccs (zwFlatLits Cs))
      encCNF (encList encUnary) := by
  have hlenP := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_zwPrevOccs)
  have hge2 := (ComputableInPolyTime.of_finite (encOut := encBool) Bool.not).comp
    (ComputableInPolyTime.binary_lt' hlenP (ComputableInPolyTime.const 2))
  exact ComputableInPolyTime.filterWithInput
    (test := fun (Cs : CNF ℕ) (e : ℕ) ↦ decide (2 ≤ (zwPrevOccs (zwFlatLits Cs) e).length))
    (ComputableInPolyTime.range.comp computableInPolyTime_zwFlatLitsLen)
    (hge2.of_enc_eq fun _ ↦ congrArg encBool (by rw [Bool.eq_iff_iff]; simp; omega))

private lemma computableInPolyTime_zwLastMultiOccs :
    ComputableInPolyTime (fun Cs : CNF ℕ ↦ zwLastMultiOccs (zwFlatLits Cs))
      encCNF (encList encUnary) := by
  have hpN := (ComputableInPolyTime.of_finite (encOut := encBool) Bool.not).comp
    (computableInPolyTime_zwIsEmptyU.comp computableInPolyTime_zwPrevOccs)
  have hnE := computableInPolyTime_zwIsEmptyU.comp computableInPolyTime_zwNextOccs
  have hband := (ComputableInPolyTime.of_finite (encOut := encBool)
    (fun r : Bool × Bool ↦ r.1 && r.2)).comp (hpN.prod hnE)
  exact ComputableInPolyTime.filterWithInput
    (ComputableInPolyTime.range.comp computableInPolyTime_zwFlatLitsLen) hband

private lemma computableInPolyTime_zwNegOccs :
    ComputableInPolyTime (fun Cs : CNF ℕ ↦ zwNegOccs (zwFlatLits Cs))
      encCNF (encList encUnary) := by
  have hlits_q := computableInPolyTime_zwFlatLits.comp (ComputableInPolyTime.fst encCNF encUnary)
  have hpol := (ComputableInPolyTime.snd encNat encBool).comp
    (ComputableInPolyTime.listGetDWithInput hlits_q (ComputableInPolyTime.snd encCNF encUnary)
      (0, false))
  have hnot := (ComputableInPolyTime.of_finite (encOut := encBool) Bool.not).comp hpol
  exact ComputableInPolyTime.filterWithInput
    (ComputableInPolyTime.range.comp computableInPolyTime_zwFlatLitsLen) hnot

private lemma computableInPolyTime_zwBaseNeg :
    ComputableInPolyTime zwBaseNeg encCNF encUnary :=
  CNF.computableInPolyTime_length (V := ℕ) (encV := encNat) ComputableInPolyTime.id'

private lemma computableInPolyTime_zwBaseZ3 :
    ComputableInPolyTime zwBaseZ3 encCNF encUnary :=
  ComputableInPolyTime.unary_add' computableInPolyTime_zwBaseNeg
    ((ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_zwNegOccs)

private lemma computableInPolyTime_zwBaseDiag :
    ComputableInPolyTime zwBaseDiag encCNF encUnary :=
  ComputableInPolyTime.unary_add' computableInPolyTime_zwBaseZ3
    (computableInPolyTime_unary_mul (ComputableInPolyTime.const 8)
      ((ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_zwNonFirstOccs))

private lemma computableInPolyTime_zwNumZ2 :
    ComputableInPolyTime (fun Cs : CNF ℕ ↦ zwNumZ2 (zwFlatLits Cs)) encCNF encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_zwOneOccs)
      (computableInPolyTime_unary_mul (ComputableInPolyTime.const 2)
        ((ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_zwNonFirstOccs)))
    ((ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_zwTwoPlusOccs)

private lemma computableInPolyTime_zwBaseMerge :
    ComputableInPolyTime zwBaseMerge encCNF encUnary :=
  ComputableInPolyTime.unary_add' computableInPolyTime_zwBaseDiag
    (computableInPolyTime_unary_mul
      (computableInPolyTime_unary_mul (ComputableInPolyTime.const 6)
        (ComputableInPolyTime.unary_add' computableInPolyTime_zwFlatLitsLen
          (ComputableInPolyTime.const 1)))
      computableInPolyTime_zwNumZ2)

private lemma computableInPolyTime_zwVpre :
    ComputableInPolyTime zwVpre encCNF encUnary :=
  ComputableInPolyTime.unary_add' computableInPolyTime_zwBaseMerge
    (computableInPolyTime_unary_mul (ComputableInPolyTime.const 4)
      (ComputableInPolyTime.unary_sub' computableInPolyTime_zwFlatLitsLen
        (ComputableInPolyTime.const 1)))

private lemma computableInPolyTime_zwZ3V (r : ℕ) :
    ComputableInPolyTime (fun q : CNF ℕ × ℕ ↦ zwZ3V q.1 q.2 r)
      (encPair encCNF encUnary) encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (computableInPolyTime_zwBaseZ3.comp (ComputableInPolyTime.fst encCNF encUnary))
      (computableInPolyTime_unary_mul (ComputableInPolyTime.const 8)
        (ComputableInPolyTime.snd encCNF encUnary)))
    (ComputableInPolyTime.const r)

private lemma zwZ3V_poly (r : ℕ) {α : Type} {encA : α ↪ List Bool}
    {fCs : α → CNF ℕ} {fk : α → ℕ}
    (hfCs : ComputableInPolyTime fCs encA encCNF)
    (hfk : ComputableInPolyTime fk encA encUnary) :
    ComputableInPolyTime (fun a ↦ zwZ3V (fCs a) (fk a) r) encA encUnary :=
  ((computableInPolyTime_zwZ3V r).comp (hfCs.prod hfk)).of_enc_eq fun _ ↦ rfl

private lemma computableInPolyTime_zwDiagV (r : ℕ) :
    ComputableInPolyTime (fun q : CNF ℕ × (ℕ × ℕ) ↦ zwDiagV q.1 q.2.1 q.2.2 r)
      (encPair encCNF (encPair encUnary encUnary)) encUnary := by
  have hCs := ComputableInPolyTime.fst encCNF (encPair encUnary encUnary)
  have hds := ComputableInPolyTime.snd encCNF (encPair encUnary encUnary)
  have hd := (ComputableInPolyTime.fst encUnary encUnary).comp hds
  have hs := (ComputableInPolyTime.snd encUnary encUnary).comp hds
  have hL1 := ComputableInPolyTime.unary_add' (computableInPolyTime_zwFlatLitsLen.comp hCs)
    (ComputableInPolyTime.const 1)
  have hdT := computableInPolyTime_unary_mul
    (computableInPolyTime_unary_mul (ComputableInPolyTime.const 6) hL1) hd
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (computableInPolyTime_zwBaseDiag.comp hCs) hdT)
      (computableInPolyTime_unary_mul (ComputableInPolyTime.const 6) hs))
    (ComputableInPolyTime.const r)

private lemma zwDiagV_poly (r : ℕ) {α : Type} {encA : α ↪ List Bool}
    {fCs : α → CNF ℕ} {fd fs : α → ℕ}
    (hfCs : ComputableInPolyTime fCs encA encCNF)
    (hfd : ComputableInPolyTime fd encA encUnary)
    (hfs : ComputableInPolyTime fs encA encUnary) :
    ComputableInPolyTime (fun a ↦ zwDiagV (fCs a) (fd a) (fs a) r) encA encUnary :=
  ((computableInPolyTime_zwDiagV r).comp (hfCs.prod (hfd.prod hfs))).of_enc_eq fun _ ↦ rfl

private lemma computableInPolyTime_zwMergeV (r : ℕ) :
    ComputableInPolyTime (fun q : CNF ℕ × ℕ ↦ zwMergeV q.1 q.2 r)
      (encPair encCNF encUnary) encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (computableInPolyTime_zwBaseMerge.comp (ComputableInPolyTime.fst encCNF encUnary))
      (computableInPolyTime_unary_mul (ComputableInPolyTime.const 4)
        (ComputableInPolyTime.snd encCNF encUnary)))
    (ComputableInPolyTime.const r)

private lemma zwMergeV_poly (r : ℕ) {α : Type} {encA : α ↪ List Bool}
    {fCs : α → CNF ℕ} {fj : α → ℕ}
    (hfCs : ComputableInPolyTime fCs encA encCNF)
    (hfj : ComputableInPolyTime fj encA encUnary) :
    ComputableInPolyTime (fun a ↦ zwMergeV (fCs a) (fj a) r) encA encUnary :=
  ((computableInPolyTime_zwMergeV r).comp (hfCs.prod hfj)).of_enc_eq fun _ ↦ rfl

private lemma computableInPolyTime_zwLitPrefixLen :
    ComputableInPolyTime (fun q : CNF ℕ × ℕ ↦ zwLitPrefixLen q.1 q.2)
      (encPair encCNF encUnary) encUnary := by
  refine (ComputableInPolyTime.length_list (encPair encNat encBool)).comp
    (ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encCNF encUnary)) ?_)
  exact ComputableInPolyTime.listGetDWithInput
    ((ComputableInPolyTime.fst encCNF encUnary).comp
      (ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary))
    (ComputableInPolyTime.snd (encPair encCNF encUnary) encUnary) []

private lemma computableInPolyTime_zwClauseOf :
    ComputableInPolyTime (fun q : CNF ℕ × ℕ ↦ zwClauseOf q.1 q.2)
      (encPair encCNF encUnary) encUnary := by
  have hm := CNF.computableInPolyTime_length (V := ℕ) (encV := encNat) ComputableInPolyTime.id'
  have hrng := ComputableInPolyTime.range.comp
    (hm.comp (ComputableInPolyTime.fst encCNF encUnary))
  refine (ComputableInPolyTime.length_list encUnary).comp
    (ComputableInPolyTime.filterWithInput hrng ?_)
  have hs1 := ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encPair encCNF encUnary) encUnary
  have hplen := ComputableInPolyTime.unary_to_binary.comp
    (computableInPolyTime_zwLitPrefixLen.comp
      (((ComputableInPolyTime.fst encCNF encUnary).comp hs1).prod
        (ComputableInPolyTime.unary_add' hj (ComputableInPolyTime.const 1))))
  have heB := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.snd encCNF encUnary).comp hs1)
  exact ((ComputableInPolyTime.of_finite (encOut := encBool) Bool.not).comp
    (ComputableInPolyTime.binary_lt' heB hplen)).of_enc_eq fun q ↦ by
      by_cases h : zwLitPrefixLen q.1.1 (q.2 + 1) ≤ q.1.2 <;> simp [h]; omega

private lemma computableInPolyTime_zwVarPort :
    ComputableInPolyTime (fun q : CNF ℕ × ℕ ↦ zwVarPort q.1 q.2)
      (encPair encCNF encUnary) encUnary := by
  have hCs := ComputableInPolyTime.fst encCNF encUnary
  have he := ComputableInPolyTime.snd encCNF encUnary
  have hpE := computableInPolyTime_zwIsEmptyU.comp computableInPolyTime_zwPrevOccs
  have hnE := computableInPolyTime_zwIsEmptyU.comp computableInPolyTime_zwNextOccs
  have he1 := ComputableInPolyTime.listGetDWithInput computableInPolyTime_zwNextOccs
    (ComputableInPolyTime.const 0) 0
  have hb1 := zwDiagV_poly 0 hCs
    (computableInPolyTime_zwFilterIdx.comp ((computableInPolyTime_zwOneOccs.comp hCs).prod he))
    (ComputableInPolyTime.const 0)
  have hb2 := zwZ3V_poly 0 hCs
    (computableInPolyTime_zwFilterIdx.comp
      ((computableInPolyTime_zwNonFirstOccs.comp hCs).prod he1))
  have hb3 := zwZ3V_poly 2 hCs
    (computableInPolyTime_zwFilterIdx.comp
      ((computableInPolyTime_zwNonFirstOccs.comp hCs).prod he))
  exact (hpE.ite (hnE.ite hb1 hb2) hb3).of_enc_eq fun q ↦ by rw [zwVarPort_def]; simp

private lemma computableInPolyTime_zwZ1Ports :
    ComputableInPolyTime zwZ1Ports encCNF (encList encUnary) := by
  have hCs := ComputableInPolyTime.fst encCNF encUnary
  have hidx := ComputableInPolyTime.snd encCNF encUnary
  have hp1 : ComputableInPolyTime (fun Cs : CNF ℕ ↦
      (List.range (zwOneOccs (zwFlatLits Cs)).length).map fun idx ↦
        zwDiagV Cs idx (zwFlatLits Cs).length 1) encCNF (encList encUnary) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_zwOneOccs))
      (zwDiagV_poly 1 hCs hidx (computableInPolyTime_zwFlatLitsLen.comp hCs))
  have hp2 : ComputableInPolyTime (fun Cs : CNF ℕ ↦
      (List.range (zwLastMultiOccs (zwFlatLits Cs)).length).map fun idx ↦
        zwZ3V Cs (zwFilterIdx (zwNonFirstOccs (zwFlatLits Cs))
          ((zwLastMultiOccs (zwFlatLits Cs)).getD idx 0)) 1) encCNF (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_zwLastMultiOccs)) ?_
    have he := ComputableInPolyTime.listGetDWithInput
      (computableInPolyTime_zwLastMultiOccs.comp hCs) hidx 0
    exact zwZ3V_poly 1 hCs (computableInPolyTime_zwFilterIdx.comp
      ((computableInPolyTime_zwNonFirstOccs.comp hCs).prod he))
  have hp3 : ComputableInPolyTime (fun Cs : CNF ℕ ↦
      (List.range (zwNonFirstOccs (zwFlatLits Cs)).length).map fun k ↦
        zwZ3V Cs k 3) encCNF (encList encUnary) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_zwNonFirstOccs))
      (zwZ3V_poly 3 hCs hidx)
  exact ((ComputableInPolyTime.listAppend encUnary).comp
    (((ComputableInPolyTime.listAppend encUnary).comp (hp1.prod hp2)).prod hp3)).of_enc_eq
    fun _ ↦ rfl

private lemma computableInPolyTime_zwFinalZVert :
    ComputableInPolyTime zwFinalZVert encCNF encUnary := by
  have hle1 := (ComputableInPolyTime.of_finite (encOut := encBool) Bool.not).comp
    (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_zwFlatLitsLen))
  have hbr0 := ComputableInPolyTime.listGetDWithInput computableInPolyTime_zwZ1Ports
    (ComputableInPolyTime.const 0) 0
  have hbr1 := zwMergeV_poly 3 ComputableInPolyTime.id'
    (ComputableInPolyTime.unary_sub' computableInPolyTime_zwFlatLitsLen
      (ComputableInPolyTime.const 2))
  exact (hle1.ite hbr0 hbr1).of_enc_eq fun Cs ↦ by
    rw [zwFinalZVert_def]; congr 1; simp

private lemma zwConsE {α : Type} {encA : α ↪ List Bool} {f : α → ℕ × ℕ} {g : α → List (ℕ × ℕ)}
    (hf : ComputableInPolyTime f encA (encPair encNat encNat))
    (hg : ComputableInPolyTime g encA (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun a ↦ f a :: g a) encA (encList (encPair encNat encNat)) := by
  let hc : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℕ × ℕ) ↦ p.1 :: p.2)
      (encPair (encPair encNat encNat) (encList (encPair encNat encNat)))
      (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.cons (encPair encNat encNat)
  exact (ComputableInPolyTime.comp hc (hf.prod hg)).of_enc_eq fun _ ↦ rfl

private lemma zwMkE {α : Type} {encA : α ↪ List Bool} {u v : α → ℕ}
    (hu : ComputableInPolyTime u encA encUnary) (hv : ComputableInPolyTime v encA encUnary) :
    ComputableInPolyTime (fun a ↦ (u a, v a)) encA (encPair encNat encNat) :=
  (ComputableInPolyTime.unary_to_binary.comp hu).prod
    (ComputableInPolyTime.unary_to_binary.comp hv)

private lemma computableInPolyTime_zwEdges1 :
    ComputableInPolyTime (fun Cs : CNF ℕ ↦
      (List.range (zwFlatLits Cs).length).map fun e ↦
        (zwClauseOf Cs e, if ((zwFlatLits Cs).getD e (0, false)).2 then zwVarPort Cs e
          else zwBaseNeg Cs + zwFilterIdx (zwNegOccs (zwFlatLits Cs)) e))
      encCNF (encList (encPair encNat encNat)) := by
  have hqCs := ComputableInPolyTime.fst encCNF encUnary
  have hqe := ComputableInPolyTime.snd encCNF encUnary
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp computableInPolyTime_zwFlatLitsLen) ?_
  have hpol := (ComputableInPolyTime.snd encNat encBool).comp
    (ComputableInPolyTime.listGetDWithInput (computableInPolyTime_zwFlatLits.comp hqCs) hqe
      (0, false))
  have hnegV := ComputableInPolyTime.unary_add' (computableInPolyTime_zwBaseNeg.comp hqCs)
    (computableInPolyTime_zwFilterIdx.comp ((computableInPolyTime_zwNegOccs.comp hqCs).prod hqe))
  exact zwMkE computableInPolyTime_zwClauseOf (hpol.ite computableInPolyTime_zwVarPort hnegV)

private lemma computableInPolyTime_zwEdges2 :
    ComputableInPolyTime (fun Cs : CNF ℕ ↦
      (List.range (zwNegOccs (zwFlatLits Cs)).length).map fun idx ↦
        (zwBaseNeg Cs + idx,
          zwVarPort Cs ((zwNegOccs (zwFlatLits Cs)).getD idx 0)))
      encCNF (encList (encPair encNat encNat)) := by
  have hqCs := ComputableInPolyTime.fst encCNF encUnary
  have hqe := ComputableInPolyTime.snd encCNF encUnary
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_zwNegOccs)) ?_
  have he := ComputableInPolyTime.listGetDWithInput (computableInPolyTime_zwNegOccs.comp hqCs) hqe 0
  exact zwMkE (ComputableInPolyTime.unary_add' (computableInPolyTime_zwBaseNeg.comp hqCs) hqe)
    (computableInPolyTime_zwVarPort.comp (hqCs.prod he))

private lemma computableInPolyTime_zwEdges3 :
    ComputableInPolyTime (fun Cs : CNF ℕ ↦
      (List.range (zwNonFirstOccs (zwFlatLits Cs)).length).flatMap fun k ↦
        [(zwZ3V Cs k 0, zwZ3V Cs k 5), (zwZ3V Cs k 1, zwZ3V Cs k 4),
         (zwZ3V Cs k 2, zwZ3V Cs k 7), (zwZ3V Cs k 3, zwZ3V Cs k 6),
         (zwZ3V Cs k 4, zwZ3V Cs k 6), (zwZ3V Cs k 4, zwZ3V Cs k 7),
         (zwZ3V Cs k 5, zwZ3V Cs k 6), (zwZ3V Cs k 5, zwZ3V Cs k 7)])
      encCNF (encList (encPair encNat encNat)) := by
  have hCs := ComputableInPolyTime.fst encCNF encUnary
  have hk := ComputableInPolyTime.snd encCNF encUnary
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_zwNonFirstOccs)) ?_
  have z (r : ℕ) := zwZ3V_poly r hCs hk
  exact zwConsE (zwMkE (z 0) (z 5)) (zwConsE (zwMkE (z 1) (z 4))
    (zwConsE (zwMkE (z 2) (z 7)) (zwConsE (zwMkE (z 3) (z 6))
    (zwConsE (zwMkE (z 4) (z 6)) (zwConsE (zwMkE (z 4) (z 7))
    (zwConsE (zwMkE (z 5) (z 6)) (zwConsE (zwMkE (z 5) (z 7))
      (ComputableInPolyTime.const []))))))))

private lemma computableInPolyTime_zwEdges4 :
    ComputableInPolyTime (fun Cs : CNF ℕ ↦
      (List.range (zwNumZ2 (zwFlatLits Cs))).flatMap fun d ↦
        (List.range ((zwFlatLits Cs).length + 1)).flatMap fun s ↦
          [(zwDiagV Cs d s 0, zwDiagV Cs d s 2), (zwDiagV Cs d s 1, zwDiagV Cs d s 3),
           (zwDiagV Cs d s 2, zwDiagV Cs d s 3), (zwDiagV Cs d s 2, zwDiagV Cs d s 5),
           (zwDiagV Cs d s 3, zwDiagV Cs d s 4), (zwDiagV Cs d s 4, zwDiagV Cs d s 5)])
      encCNF (encList (encPair encNat encNat)) := by
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp computableInPolyTime_zwNumZ2) ?_
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add'
        (computableInPolyTime_zwFlatLitsLen.comp (ComputableInPolyTime.fst encCNF encUnary))
        (ComputableInPolyTime.const 1))) ?_
  have hs1 := ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary
  have hCs := (ComputableInPolyTime.fst encCNF encUnary).comp hs1
  have hd := (ComputableInPolyTime.snd encCNF encUnary).comp hs1
  have hs := ComputableInPolyTime.snd (encPair encCNF encUnary) encUnary
  have dv (r : ℕ) := zwDiagV_poly r hCs hd hs
  exact zwConsE (zwMkE (dv 0) (dv 2)) (zwConsE (zwMkE (dv 1) (dv 3))
    (zwConsE (zwMkE (dv 2) (dv 3)) (zwConsE (zwMkE (dv 2) (dv 5))
    (zwConsE (zwMkE (dv 3) (dv 4)) (zwConsE (zwMkE (dv 4) (dv 5))
      (ComputableInPolyTime.const []))))))

private lemma computableInPolyTime_zwEdges5 :
    ComputableInPolyTime (fun Cs : CNF ℕ ↦
      (List.range (zwNumZ2 (zwFlatLits Cs))).flatMap fun d ↦
        (List.range (zwFlatLits Cs).length).map fun s ↦
          (zwDiagV Cs d s 1, zwDiagV Cs d (s + 1) 0))
      encCNF (encList (encPair encNat encNat)) := by
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp computableInPolyTime_zwNumZ2) ?_
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp
      (computableInPolyTime_zwFlatLitsLen.comp (ComputableInPolyTime.fst encCNF encUnary))) ?_
  have hs1 := ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary
  have hs := ComputableInPolyTime.snd (encPair encCNF encUnary) encUnary
  have hCs := (ComputableInPolyTime.fst encCNF encUnary).comp hs1
  have hd := (ComputableInPolyTime.snd encCNF encUnary).comp hs1
  exact zwMkE (zwDiagV_poly 1 hCs hd hs)
    (zwDiagV_poly 0 hCs hd (ComputableInPolyTime.unary_add' hs (ComputableInPolyTime.const 1)))

private lemma computableInPolyTime_zwEdges6 :
    ComputableInPolyTime (fun Cs : CNF ℕ ↦
      (List.range (zwNonFirstOccs (zwFlatLits Cs)).length).flatMap fun k ↦
        [(zwZ3V Cs k 2, zwDiagV Cs ((zwOneOccs (zwFlatLits Cs)).length + 2 * k) 0 0),
         (zwZ3V Cs k 6,
           zwDiagV Cs ((zwOneOccs (zwFlatLits Cs)).length + 2 * k) (zwFlatLits Cs).length 1),
         (zwZ3V Cs k 3, zwDiagV Cs ((zwOneOccs (zwFlatLits Cs)).length + 2 * k + 1) 0 0),
         (zwZ3V Cs k 7,
           zwDiagV Cs ((zwOneOccs (zwFlatLits Cs)).length + 2 * k + 1)
             (zwFlatLits Cs).length 1)])
      encCNF (encList (encPair encNat encNat)) := by
  have hqCs := ComputableInPolyTime.fst encCNF encUnary
  have hqe := ComputableInPolyTime.snd encCNF encUnary
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_zwNonFirstOccs)) ?_
  have honeL := ((ComputableInPolyTime.length_list encUnary).comp
    computableInPolyTime_zwOneOccs).comp hqCs
  have hd0 := ComputableInPolyTime.unary_add' honeL
    (computableInPolyTime_unary_mul (ComputableInPolyTime.const 2) hqe)
  have hd1 := ComputableInPolyTime.unary_add' hd0 (ComputableInPolyTime.const 1)
  have hLC := computableInPolyTime_zwFlatLitsLen.comp hqCs
  have z (r : ℕ) := zwZ3V_poly r hqCs hqe
  exact zwConsE
    (zwMkE (z 2) (zwDiagV_poly 0 hqCs hd0 (ComputableInPolyTime.const 0)))
    (zwConsE (zwMkE (z 6) (zwDiagV_poly 1 hqCs hd0 hLC))
    (zwConsE (zwMkE (z 3) (zwDiagV_poly 0 hqCs hd1 (ComputableInPolyTime.const 0)))
    (zwConsE (zwMkE (z 7) (zwDiagV_poly 1 hqCs hd1 hLC))
      (ComputableInPolyTime.const []))))

private lemma computableInPolyTime_zwEdges7 :
    ComputableInPolyTime (fun Cs : CNF ℕ ↦
      (List.range (zwTwoPlusOccs (zwFlatLits Cs)).length).flatMap fun f ↦
        let e := (zwTwoPlusOccs (zwFlatLits Cs)).getD f 0
        let ePrev := (zwPrevOccs (zwFlatLits Cs) e).reverse.getD 0 0
        let dF := (zwOneOccs (zwFlatLits Cs)).length +
          2 * (zwNonFirstOccs (zwFlatLits Cs)).length + f
        [(zwZ3V Cs (zwFilterIdx (zwNonFirstOccs (zwFlatLits Cs)) ePrev) 1, zwDiagV Cs dF 0 0),
         (zwZ3V Cs (zwFilterIdx (zwNonFirstOccs (zwFlatLits Cs)) e) 0,
           zwDiagV Cs dF (zwFlatLits Cs).length 1)])
      encCNF (encList (encPair encNat encNat)) := by
  have hqCs := ComputableInPolyTime.fst encCNF encUnary
  have hqe := ComputableInPolyTime.snd encCNF encUnary
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_zwTwoPlusOccs)) ?_
  have he := ComputableInPolyTime.listGetDWithInput
    (computableInPolyTime_zwTwoPlusOccs.comp hqCs) hqe 0
  have hep := ComputableInPolyTime.listGetDWithInput
    ((ComputableInPolyTime.listReverse encUnary).comp
      (computableInPolyTime_zwPrevOccs.comp (hqCs.prod he)))
    (ComputableInPolyTime.const 0) 0
  have honeL := ((ComputableInPolyTime.length_list encUnary).comp
    computableInPolyTime_zwOneOccs).comp hqCs
  have hnfL := ((ComputableInPolyTime.length_list encUnary).comp
    computableInPolyTime_zwNonFirstOccs).comp hqCs
  have hdf := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' honeL
      (computableInPolyTime_unary_mul (ComputableInPolyTime.const 2) hnfL)) hqe
  have hnf := computableInPolyTime_zwNonFirstOccs.comp hqCs
  have hkP := computableInPolyTime_zwFilterIdx.comp (hnf.prod hep)
  have hkE := computableInPolyTime_zwFilterIdx.comp (hnf.prod he)
  exact zwConsE
    (zwMkE (zwZ3V_poly 1 hqCs hkP) (zwDiagV_poly 0 hqCs hdf (ComputableInPolyTime.const 0)))
    (zwConsE
      (zwMkE (zwZ3V_poly 0 hqCs hkE)
        (zwDiagV_poly 1 hqCs hdf (computableInPolyTime_zwFlatLitsLen.comp hqCs)))
      (ComputableInPolyTime.const []))

private lemma computableInPolyTime_zwEdges8 :
    ComputableInPolyTime (fun Cs : CNF ℕ ↦
      (List.range ((zwFlatLits Cs).length - 1)).flatMap fun j ↦
        [(zwMergeV Cs j 0, zwMergeV Cs j 2), (zwMergeV Cs j 0, zwMergeV Cs j 3),
         (zwMergeV Cs j 2, zwMergeV Cs j 3), (zwMergeV Cs j 1, zwMergeV Cs j 2)])
      encCNF (encList (encPair encNat encNat)) := by
  have hCs := ComputableInPolyTime.fst encCNF encUnary
  have hj := ComputableInPolyTime.snd encCNF encUnary
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_sub' computableInPolyTime_zwFlatLitsLen
        (ComputableInPolyTime.const 1))) ?_
  have m (r : ℕ) := zwMergeV_poly r hCs hj
  exact zwConsE (zwMkE (m 0) (m 2)) (zwConsE (zwMkE (m 0) (m 3))
    (zwConsE (zwMkE (m 2) (m 3)) (zwConsE (zwMkE (m 1) (m 2))
      (ComputableInPolyTime.const []))))

private lemma computableInPolyTime_zwEdges9 :
    ComputableInPolyTime (fun Cs : CNF ℕ ↦
      (List.range ((zwFlatLits Cs).length - 1)).flatMap fun j ↦
        [((if j = 0 then (zwZ1Ports Cs).getD 0 0 else zwMergeV Cs (j - 1) 3), zwMergeV Cs j 0),
         ((zwZ1Ports Cs).getD (j + 1) 0, zwMergeV Cs j 1)])
      encCNF (encList (encPair encNat encNat)) := by
  have hqCs := ComputableInPolyTime.fst encCNF encUnary
  have hqe := ComputableInPolyTime.snd encCNF encUnary
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_sub' computableInPolyTime_zwFlatLitsLen
        (ComputableInPolyTime.const 1))) ?_
  have hj0 := computableInPolyTime_zwEqZeroB.comp (ComputableInPolyTime.unary_to_binary.comp hqe)
  have hz0 := ComputableInPolyTime.listGetDWithInput (computableInPolyTime_zwZ1Ports.comp hqCs)
    (ComputableInPolyTime.const 0) 0
  have hmprev := zwMergeV_poly 3 hqCs
    (ComputableInPolyTime.unary_sub' hqe (ComputableInPolyTime.const 1))
  have hleft : ComputableInPolyTime
      (fun q : CNF ℕ × ℕ ↦ if q.2 = 0 then (zwZ1Ports q.1).getD 0 0 else zwMergeV q.1 (q.2 - 1) 3)
      (encPair encCNF encUnary) encUnary :=
    (hj0.ite hz0 hmprev).of_enc_eq fun q ↦ by
      rcases q with ⟨Cs, j⟩
      rcases j with _ | j <;> simp
  have hzNext := ComputableInPolyTime.listGetDWithInput (computableInPolyTime_zwZ1Ports.comp hqCs)
    (ComputableInPolyTime.unary_add' hqe (ComputableInPolyTime.const 1)) 0
  exact zwConsE (zwMkE hleft (zwMergeV_poly 0 hqCs hqe))
    (zwConsE (zwMkE hzNext (zwMergeV_poly 1 hqCs hqe)) (ComputableInPolyTime.const []))

private lemma computableInPolyTime_zwEdges10 :
    ComputableInPolyTime (fun Cs : CNF ℕ ↦
      if zwVpre Cs % 2 == 0 then [(zwFinalZVert Cs, zwVpre Cs), (zwVpre Cs, zwVpre Cs + 1)]
      else [(zwFinalZVert Cs, zwVpre Cs)])
      encCNF (encList (encPair encNat encNat)) := by
  have hpar := computableInPolyTime_zwEqZeroB.comp
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_zwVpre)
      (ComputableInPolyTime.const 2))
  have e0 := zwMkE computableInPolyTime_zwFinalZVert computableInPolyTime_zwVpre
  have e1 := zwMkE computableInPolyTime_zwVpre
    (ComputableInPolyTime.unary_add' computableInPolyTime_zwVpre (ComputableInPolyTime.const 1))
  exact hpar.ite (zwConsE e0 (zwConsE e1 (ComputableInPolyTime.const [])))
    (zwConsE e0 (ComputableInPolyTime.const []))

private lemma computableInPolyTime_zwCoreEdges :
    ComputableInPolyTime zwCoreEdges encCNF (encList (encPair encNat encNat)) := by
  let encL := encList (encPair encNat encNat)
  have happ {f g : CNF ℕ → List (ℕ × ℕ)}
      (hf : ComputableInPolyTime f encCNF encL) (hg : ComputableInPolyTime g encCNF encL) :
      ComputableInPolyTime (fun Cs ↦ f Cs ++ g Cs) encCNF encL :=
    (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (hf.prod hg)
  exact (happ computableInPolyTime_zwEdges1 (happ computableInPolyTime_zwEdges2
    (happ computableInPolyTime_zwEdges3 (happ computableInPolyTime_zwEdges4
    (happ computableInPolyTime_zwEdges5 (happ computableInPolyTime_zwEdges6
    (happ computableInPolyTime_zwEdges7 (happ computableInPolyTime_zwEdges8
    (happ computableInPolyTime_zwEdges9 computableInPolyTime_zwEdges10))))))))).of_enc_eq
    fun Cs ↦ congrArg encL (by
      rw [zwCoreEdges_def]
      simp only [List.append_assoc])

private lemma computableInPolyTime_zwGuards :
    ComputableInPolyTime
      (fun φ : DeclaredCNF ↦ !φ.wellFormed || φ.formula.any List.isEmpty)
      encUnaryDeclaredCNF encBool ∧
    ComputableInPolyTime (fun φ : DeclaredCNF ↦ φ.formula.isEmpty)
      encUnaryDeclaredCNF encBool := by
  have hm := CNF.computableInPolyTime_length computableInPolyTime_declaredFormula
  have hfEmp : ComputableInPolyTime (fun φ : DeclaredCNF ↦ φ.formula.isEmpty)
      encUnaryDeclaredCNF encBool :=
    (computableInPolyTime_zwEqZeroB.comp
      (ComputableInPolyTime.unary_to_binary.comp hm)).of_enc_eq fun φ ↦ by
        cases h : φ.formula <;> simp [h]
  have hclEmp : ComputableInPolyTime (List.isEmpty : Clause ℕ → Bool)
      (encClause encNat) encBool :=
    (computableInPolyTime_zwEqZeroB.comp (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.length_list (encPair encNat encBool)))).of_enc_eq fun c ↦ by
        cases c <;> rfl
  have hfiltE : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦ φ.formula.filter List.isEmpty) encUnaryDeclaredCNF encCNF :=
    ComputableInPolyTime.filterWithInput computableInPolyTime_declaredFormula
      (hclEmp.comp (ComputableInPolyTime.snd _ _))
  have hnotAny : ComputableInPolyTime (fun φ : DeclaredCNF ↦ !(φ.formula.any List.isEmpty))
      encUnaryDeclaredCNF encBool :=
    (computableInPolyTime_zwEqZeroB.comp (ComputableInPolyTime.unary_to_binary.comp
      (CNF.computableInPolyTime_length hfiltE))).of_enc_eq fun φ ↦ by
        congr 1
        by_cases h : φ.formula.any List.isEmpty = true
        · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
          have hpos := List.length_pos_of_ne_nil (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hc, he⟩))
          simp [h, Nat.ne_of_gt hpos]
        · have hemp := List.filter_eq_nil_iff.mpr fun c hc he ↦
            h (List.any_eq_true.mpr ⟨c, hc, he⟩)
          simp [Bool.eq_false_iff.mpr h, hemp]
  have hbad : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦ !φ.wellFormed || φ.formula.any List.isEmpty)
      encUnaryDeclaredCNF encBool :=
    ((ComputableInPolyTime.of_finite (encOut := encBool) (fun q : Bool × Bool ↦ !q.1 || !q.2)).comp
      (computableInPolyTime_declaredWellFormed.prod hnotAny)).of_enc_eq fun φ ↦ by
        simp
  exact ⟨hbad, hfEmp⟩

/-- `xsatToPerfMatchGraph` is computable in polynomial time (`encUnaryDeclaredCNF → encGraph`). -/
@[fun_prop]
theorem computableInPolyTime_xsatToPerfMatchGraph :
    ComputableInPolyTime xsatToPerfMatchGraph encUnaryDeclaredCNF encGraph := by
  obtain ⟨hbad, hfEmp⟩ := computableInPolyTime_zwGuards
  have hvpreF := computableInPolyTime_zwVpre.comp computableInPolyTime_declaredFormula
  have hpar := computableInPolyTime_zwEqZeroB.comp
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.unary_to_binary.comp hvpreF)
      (ComputableInPolyTime.const 2))
  have hvtot := ComputableInPolyTime.unary_add' hvpreF
    (hpar.ite (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1))
  have hverts : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦ List.range (zwCoreGraph φ.formula).vertices.length)
      encUnaryDeclaredCNF (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp hvtot)).of_enc_eq fun φ ↦ by
        rw [zwCoreGraph_def]; simp
  have hedges := computableInPolyTime_zwCoreEdges.comp computableInPolyTime_declaredFormula
  have hcore : ComputableInPolyTime (fun φ : DeclaredCNF ↦ zwCoreGraph φ.formula)
      encUnaryDeclaredCNF encGraph :=
    (encGraph_mk_polyTime hverts hedges).of_enc_eq fun φ ↦ by
      rw [zwCoreGraph_def]; simp
  exact (hbad.ite (ComputableInPolyTime.const ⟨[0], []⟩)
    (hfEmp.ite (ComputableInPolyTime.const ⟨[], []⟩) hcore)).of_enc_eq fun _ ↦ rfl

/-- `xsatToPerfMatchPost` is computable in polynomial time
(`encPair encUnaryDeclaredCNF encNat → encNat`). -/
@[fun_prop]
theorem computableInPolyTime_xsatToPerfMatchPost :
    ComputableInPolyTime xsatToPerfMatchPost (encPair encUnaryDeclaredCNF encNat) encNat := by
  obtain ⟨hbad, hfEmp⟩ := computableInPolyTime_zwGuards
  have hpPhi := ComputableInPolyTime.fst encUnaryDeclaredCNF encNat
  have hpVal := ComputableInPolyTime.snd encUnaryDeclaredCNF encNat
  have hF := computableInPolyTime_declaredFormula.comp hpPhi
  have hn := computableInPolyTime_declaredNumVars.comp hpPhi
  have hbrEmp := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_two_pow.comp hn) hpVal
  have hL := computableInPolyTime_zwFlatLitsLen.comp hF
  have hnOne := ((ComputableInPolyTime.length_list encUnary).comp
    computableInPolyTime_zwOneOccs).comp hF
  have hnMulti := ((ComputableInPolyTime.length_list encUnary).comp
    computableInPolyTime_zwLastMultiOccs).comp hF
  have hnAct := ComputableInPolyTime.unary_add' hnOne hnMulti
  have hunused := ComputableInPolyTime.unary_sub' hn hnAct
  have hM := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_add' hL (ComputableInPolyTime.const 1)))
    (ComputableInPolyTime.const 1)
  have hpowAct := ComputableInPolyTime.binary_two_pow.comp
    (ComputableInPolyTime.unary_add' hnAct (ComputableInPolyTime.const 1))
  have hpar := computableInPolyTime_zwEqZeroB.comp
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_zwVpre.comp hF))
      (ComputableInPolyTime.const 2))
  have hcoeff := hpar.ite (ComputableInPolyTime.binary_sub' hM hpowAct) hpowAct
  have hmain := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_two_pow.comp hunused)
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hcoeff hpVal) hM)
  exact ((hbad.comp hpPhi).ite (ComputableInPolyTime.const 0)
    ((hfEmp.comp hpPhi).ite hbrEmp hmain)).of_enc_eq fun _ ↦ rfl

end Papers.arxiv_2304_02524

end
