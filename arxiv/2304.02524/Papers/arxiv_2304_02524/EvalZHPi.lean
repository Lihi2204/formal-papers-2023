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

public import Papers.arxiv_2304_02524.EvalZHPiSpec

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import Mathlib.Data.Nat.Size

/-!
# Section 3.1c: Polynomial-Time Compiler and Theorem 4 (`Eval-ZH_π ∈ FP^#P`)
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity Turing.MultiTapeTM

private abbrev encCNFUnary : CNF ℕ ↪ List Bool :=
  encList (encList (encPair encUnary encBool))

private lemma polyTime_eqTwoClauses :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ eqTwoClauses p.1 p.2)
      (encPair encUnary encUnary) encCNFUnary := by
  simp_rw [eqTwoClauses_eq_list]; fun_prop

private lemma polyTime_xorThreeClauses :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ xorThreeClauses p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encCNFUnary := by
  simp_rw [xorThreeClauses_eq_list]; fun_prop

private lemma polyTime_pinFalseClauses :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ pinFalseClauses p.1 p.2)
      (encPair encUnary encUnary) encCNFUnary := by
  simp_rw [pinFalseClauses_eq_map]; fun_prop

private lemma polyTime_parityChainClauses :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × Bool ↦ parityChainClauses p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) encBool) encCNFUnary := by
  have hget : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ ↦ q.1.2.getD q.2 0)
      (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary := by
    have hdr : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × ℕ ↦ q.1.2.drop q.2)
        (encPair (encPair encUnary (encList encUnary)) encUnary) (encList encUnary) := by fun_prop
    exact polyTime_congr ((ComputableInPolyTime.headD (0 : ℕ)).comp hdr)
      fun q ↦ headD_drop_eq_getD q.1.2 q.2 0
  have hperT : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ ↦
        xorThreeClauses (q.1.1 + q.2 + 1) (q.1.1 + q.2) (q.1.2.getD q.2 0))
      (encPair (encPair encUnary (encList encUnary)) encUnary) encCNFUnary := by
    have h1 : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ ↦ q.1.1 + q.2 + 1)
        (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary := by fun_prop
    have h2 : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ ↦ q.1.1 + q.2)
        (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary := by fun_prop
    exact polyTime_congr (polyTime_xorThreeClauses.comp ((h1.prod h2).prod hget)) fun _ ↦ rfl
  have hmid : ComputableInPolyTime
      (fun p : ℕ × List ℕ ↦
        (List.range p.2.length).flatMap fun t ↦
          xorThreeClauses (p.1 + t + 1) (p.1 + t) (p.2.getD t 0))
      (encPair encUnary (encList encUnary)) encCNFUnary := by
    have hrng : ComputableInPolyTime (fun p : ℕ × List ℕ ↦ List.range p.2.length)
        (encPair encUnary (encList encUnary)) (encList encUnary) := by fun_prop
    exact ComputableInPolyTime.flatMapWith hperT ComputableInPolyTime.id' hrng
  have hmid' := hmid.comp (ComputableInPolyTime.fst (encPair encUnary (encList encUnary)) encBool)
  have hhd : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × Bool ↦ [[(p.1.1, false)]])
      (encPair (encPair encUnary (encList encUnary)) encBool) encCNFUnary := by fun_prop
  have htl : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × Bool ↦ [[(p.1.1 + p.1.2.length, p.2)]])
      (encPair (encPair encUnary (encList encUnary)) encBool) encCNFUnary := by fun_prop
  exact polyTime_congr
    ((polyTime_listAppend _).comp (hhd.prod ((polyTime_listAppend _).comp (hmid'.prod htl))))
    fun _ ↦ by simp [parityChainClauses_eq_cons]

private lemma polyTime_stepClausesRaw :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦
        stepClausesRaw q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encRawZHNode) encCNFUnary := by
  let encIn := encPair (encPair (encPair encUnary encUnary) encUnary) encRawZHNode
  have hW : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦ q.1.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))
  have hS : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦ q.1.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))
  have hidx : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦ q.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hrn : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦ q.2) encIn encRawZHNode :=
    ComputableInPolyTime.snd _ _
  have hbase : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦ q.1.1.1 + 1 + q.1.1.2 * q.1.2) encIn encUnary := by
    fun_prop
  have huIn : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦
        if decide (q.1.2 = 0) then q.1.1.1 else q.1.1.1 + 1 + q.1.1.2 * (q.1.2 - 1))
      encIn encUnary := by fun_prop
  have hvs : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦ q.2.2.1)
      encIn (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hrn)
  have hb1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦ q.2.1.1) encIn encBool :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hrn)
  have hb2 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦ q.2.1.2) encIn encBool :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hrn)
  have hfl : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦ q.2.2.2.2) encIn encBool :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hrn))
  have hm2 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦ decide (q.2.2.2.1.emod 2 = 0)) encIn encBool := by
    have hm : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦ q.2.2.2.1.emod 2)
        encIn encIntBin := by
      have h0 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦ q.2.2.2.1)
          encIn encIntBin :=
        (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp hrn))
      fun_prop
    exact ComputableInPolyTime.decide_eq' hm (ComputableInPolyTime.const 0)
  have hisEmp : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦ q.2.2.1.isEmpty) encIn encBool := by fun_prop
  have heqUOut := polyTime_eqTwoClauses.comp (huIn.prod hbase)
  have hpin1 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦
        pinFalseClauses (q.1.1.1 + 1 + q.1.1.2 * q.1.2 + 1) (q.1.1.2 - 1))
      encIn encCNFUnary :=
    polyTime_pinFalseClauses.comp ((by fun_prop : ComputableInPolyTime _ encIn encUnary).prod
      (by fun_prop))
  have hpin2 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦
        pinFalseClauses (q.1.1.1 + 1 + q.1.1.2 * q.1.2 + 2) (q.1.1.2 - 2))
      encIn encCNFUnary :=
    polyTime_pinFalseClauses.comp ((by fun_prop : ComputableInPolyTime _ encIn encUnary).prod
      (by fun_prop))
  have hemptyBranch := (polyTime_listAppend _).comp (heqUOut.prod hpin1)
  have hhTrue : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦
        let b := q.1.1.1 + 1 + q.1.1.2 * q.1.2 + 1
        (q.2.2.1.map fun w ↦ [(b, false), (w, true)]) ++
          [(b, true) :: (q.2.2.1.map fun w ↦ (w, false))] ++
          xorThreeClauses (q.1.1.1 + 1 + q.1.1.2 * q.1.2)
            (if decide (q.1.2 = 0) then q.1.1.1 else q.1.1.1 + 1 + q.1.1.2 * (q.1.2 - 1)) b ++
          pinFalseClauses (q.1.1.1 + 1 + q.1.1.2 * q.1.2 + 2) (q.1.1.2 - 2))
      encIn encCNFUnary := by
    have hbVar : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦ q.1.1.1 + 1 + q.1.1.2 * q.1.2 + 1)
        encIn encUnary := by fun_prop
    have hfwd : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦
          q.2.2.1.map fun w ↦ [(q.1.1.1 + 1 + q.1.1.2 * q.1.2 + 1, false), (w, true)])
        encIn encCNFUnary :=
      ComputableInPolyTime.mapWith
        (by fun_prop : ComputableInPolyTime (fun p : ℕ × ℕ ↦ [(p.1, false), (p.2, true)])
          (encPair encUnary encUnary) (encList (encPair encUnary encBool)))
        hbVar hvs
    have hbwd : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦
          [(q.1.1.1 + 1 + q.1.1.2 * q.1.2 + 1, true) :: (q.2.2.1.map fun w ↦ (w, false))])
        encIn encCNFUnary := by fun_prop
    have hx := polyTime_xorThreeClauses.comp ((hbase.prod huIn).prod hbVar)
    exact (polyTime_listAppend _).comp
      (((polyTime_listAppend _).comp (((polyTime_listAppend _).comp (hfwd.prod hbwd)).prod hx)).prod
        hpin2)
  have hhFalse : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦
        [q.2.2.1.map fun w ↦ (w, false)] ++
          eqTwoClauses
            (if decide (q.1.2 = 0) then q.1.1.1 else q.1.1.1 + 1 + q.1.1.2 * (q.1.2 - 1))
            (q.1.1.1 + 1 + q.1.1.2 * q.1.2) ++
          pinFalseClauses (q.1.1.1 + 1 + q.1.1.2 * q.1.2 + 1) (q.1.1.2 - 1))
      encIn encCNFUnary := by
    have hcl0 : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦ [q.2.2.1.map fun w ↦ (w, false)])
        encIn encCNFUnary := by fun_prop
    exact (polyTime_listAppend _).comp (((polyTime_listAppend _).comp (hcl0.prod heqUOut)).prod
      hpin1)
  have hhBranch := ComputableInPolyTime.ite hisEmp hemptyBranch
    (ComputableInPolyTime.ite hfl hhTrue hhFalse)
  have hxBranch : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦
        eqTwoClauses
          (if decide (q.1.2 = 0) then q.1.1.1 else q.1.1.1 + 1 + q.1.1.2 * (q.1.2 - 1))
          (q.1.1.1 + 1 + q.1.1.2 * q.1.2) ++
        parityChainClauses (q.1.1.1 + 1 + q.1.1.2 * q.1.2 + 1) q.2.2.1 q.2.2.2.2 ++
        pinFalseClauses (q.1.1.1 + 1 + q.1.1.2 * q.1.2 + 2 + q.2.2.1.length)
          (q.1.1.2 - (q.2.2.1.length + 2)))
      encIn encCNFUnary := by
    have hpB : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦ q.1.1.1 + 1 + q.1.1.2 * q.1.2 + 1)
        encIn encUnary := by fun_prop
    have hpar := polyTime_parityChainClauses.comp ((hpB.prod hvs).prod hfl)
    have hp1 : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦ q.1.1.1 + 1 + q.1.1.2 * q.1.2 + 2 + q.2.2.1.length)
        encIn encUnary := by
      have hvslen := (ComputableInPolyTime.length encUnary).comp hvs
      fun_prop
    have hp2 : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦ q.1.1.2 - (q.2.2.1.length + 2))
        encIn encUnary := by
      have hvslen := (ComputableInPolyTime.length encUnary).comp hvs
      fun_prop
    have hpinX := polyTime_congr (polyTime_pinFalseClauses.comp (hp1.prod hp2)) fun _ ↦ rfl
    exact (polyTime_listAppend _).comp (((polyTime_listAppend _).comp (heqUOut.prod hpar)).prod
      hpinX)
  have hzNonEmp : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦
        let w₀ := q.2.2.1.headD 0
        (q.2.2.1.tail.flatMap fun w ↦ eqTwoClauses w₀ w) ++
          (if decide (q.2.2.2.1.emod 2 = 0) then
            eqTwoClauses
              (if decide (q.1.2 = 0) then q.1.1.1 else q.1.1.1 + 1 + q.1.1.2 * (q.1.2 - 1))
              (q.1.1.1 + 1 + q.1.1.2 * q.1.2)
           else
            xorThreeClauses (q.1.1.1 + 1 + q.1.1.2 * q.1.2)
              (if decide (q.1.2 = 0) then q.1.1.1 else q.1.1.1 + 1 + q.1.1.2 * (q.1.2 - 1)) w₀) ++
          pinFalseClauses (q.1.1.1 + 1 + q.1.1.2 * q.1.2 + 1) (q.1.1.2 - 1))
      encIn encCNFUnary := by
    have hw0 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦ q.2.2.1.headD 0)
        encIn encUnary := (ComputableInPolyTime.headD (0 : ℕ)).comp hvs
    have htl : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × RawZHNode ↦ q.2.2.1.tail)
        encIn (encList encUnary) := by fun_prop
    have heqs := ComputableInPolyTime.flatMapWith polyTime_eqTwoClauses hw0 htl
    have hsgn := ComputableInPolyTime.ite hm2 heqUOut
      (polyTime_xorThreeClauses.comp ((hbase.prod huIn).prod hw0))
    exact (polyTime_listAppend _).comp (((polyTime_listAppend _).comp (heqs.prod hsgn)).prod hpin1)
  have hzBranch := ComputableInPolyTime.ite hisEmp hemptyBranch hzNonEmp
  have hall := ComputableInPolyTime.ite hb1 (ComputableInPolyTime.ite hb2 hhBranch hxBranch)
    hzBranch
  refine polyTime_congr hall fun ⟨⟨⟨W, S⟩, idx⟩, ⟨⟨b1, b2⟩, ⟨vs, ⟨m, fl⟩⟩⟩⟩ ↦ ?_
  cases b1 <;> cases b2 <;> rcases vs with _ | ⟨w₀, rest⟩ <;>
    cases fl <;> simp [stepClausesRaw_eq_ite]

private lemma computableInPolyTime_zhPiToSharpThreeSAT :
    ComputableInPolyTime zhPiToSharpThreeSAT (encZHFragDiagram 0)
      (encPair encIntBin (encPair encCNF encCNF)) := by
  suffices hraw : ComputableInPolyTime zhPiToSharpThreeSATRaw encRawZHDiagram
      (encPair encIntBin (encPair encCNF encCNF)) by
    exact hraw.comp (computableInPolyTime_rawOfZHFragDiagram 0)
  change ComputableInPolyTime (fun raw ↦ zhPiToSharpThreeSATRaw raw) _ _
  simp_rw [zhPiToSharpThreeSATRaw_eq_tuple]
  have hS : ComputableInPolyTime
      (fun raw : ℕ × List RawZHNode ↦ (raw.2.flatMap fun rn ↦ rn.2.1).length + 2)
      encRawZHDiagram encUnary := by
    have hfl : ComputableInPolyTime
        (fun raw : ℕ × List RawZHNode ↦ raw.2.flatMap fun rn ↦ rn.2.1)
        encRawZHDiagram (encList encUnary) := by fun_prop
    have hlen := (ComputableInPolyTime.length encUnary).comp hfl
    fun_prop
  have hc : ComputableInPolyTime
      (fun raw : ℕ × List RawZHNode ↦ (raw.2.map scalarFactorOfRaw).prod)
      encRawZHDiagram encIntBin := by
    have hsc : ComputableInPolyTime scalarFactorOfRaw encRawZHNode encIntBin := by
      have hm2 : ComputableInPolyTime (fun rn : RawZHNode ↦ decide (rn.2.2.1.emod 2 = 0))
          encRawZHNode encBool := by
        have hm : ComputableInPolyTime (fun rn : RawZHNode ↦ rn.2.2.1.emod 2)
             encRawZHNode encIntBin := by fun_prop
        exact ComputableInPolyTime.decide_eq' hm (ComputableInPolyTime.const 0)
      have hfn : ComputableInPolyTime
          (fun rn : RawZHNode ↦
            if rn.1.1 then
              if rn.1.2 then
                if rn.2.1.isEmpty then (if rn.2.2.2 then (-1 : ℤ) else 0) else 1
              else 1
            else
              if rn.2.1.isEmpty then (if decide (rn.2.2.1.emod 2 = 0) then 2 else 0) else 1)
          encRawZHNode encIntBin := by fun_prop
      exact polyTime_congr hfn fun rn ↦ by rw [scalarFactorOfRaw_eq_ite]; simp
    exact ComputableInPolyTime.intBin_prod.comp ((ComputableInPolyTime.map hsc).comp
      (ComputableInPolyTime.snd _ _))
  have hu2b : ComputableInPolyTime id encCNFUnary encCNF :=
    polyTime_congr
      (ComputableInPolyTime.map
        (ComputableInPolyTime.map
          ((ComputableInPolyTime.unary_to_binary.comp
              (ComputableInPolyTime.fst encUnary encBool)).prod
            (ComputableInPolyTime.snd encUnary encBool))))
      fun φ ↦ by simp
  have hstepU := polyTime_stepClausesRaw
  have hcoreU : ComputableInPolyTime
      (fun raw : ℕ × List RawZHNode ↦
        let W := raw.1
        let M := raw.2.length
        let S := (raw.2.flatMap fun rn ↦ rn.2.1).length + 2
        let totalVars := W + 1 + S * M
        let dummyRN : RawZHNode := ((false, false), ([], (0, false)))
        ([(W, false)] : Clause ℕ) ::
          ((List.range M).flatMap fun idx ↦ stepClausesRaw W S idx (raw.2.getD idx dummyRN)) ++
          tautClauses totalVars)
      encRawZHDiagram encCNFUnary := by
    simp_rw [tautClauses_eq_map]
    have hgetRN : ComputableInPolyTime
        (fun p : (ℕ × List RawZHNode) × ℕ ↦
          p.1.2.getD p.2 ((false, false), ([], (0, false))))
        (encPair encRawZHDiagram encUnary) encRawZHNode := by
      have hdrop : ComputableInPolyTime
          (fun p : (ℕ × List RawZHNode) × ℕ ↦ p.1.2.drop p.2)
          (encPair encRawZHDiagram encUnary) (encList encRawZHNode) := by fun_prop
      have hhd : ComputableInPolyTime
          (fun xs : List RawZHNode ↦ xs.headD ((false, false), ([], (0, false))))
          (encList encRawZHNode) encRawZHNode :=
        ComputableInPolyTime.headD _
      exact polyTime_congr (hhd.comp hdrop) fun p ↦ headD_drop_eq_getD p.1.2 p.2 _
    have hperIdx : ComputableInPolyTime
        (fun p : (ℕ × List RawZHNode) × ℕ ↦
          stepClausesRaw p.1.1 ((p.1.2.flatMap fun rn ↦ rn.2.1).length + 2) p.2
            (p.1.2.getD p.2 ((false, false), ([], (0, false)))))
        (encPair encRawZHDiagram encUnary) encCNFUnary := by
      let arg := (((((ComputableInPolyTime.fst encUnary (encList encRawZHNode)).comp
          (ComputableInPolyTime.fst encRawZHDiagram encUnary)).prod
        (hS.comp (ComputableInPolyTime.fst encRawZHDiagram encUnary))).prod
          (ComputableInPolyTime.snd encRawZHDiagram encUnary))).prod hgetRN
      exact polyTime_congr (hstepU.comp arg) fun _ ↦ rfl
    have hstepsAll : ComputableInPolyTime
        (fun raw : ℕ × List RawZHNode ↦
          (List.range raw.2.length).flatMap fun idx ↦
            stepClausesRaw raw.1 ((raw.2.flatMap fun rn ↦ rn.2.1).length + 2) idx
              (raw.2.getD idx ((false, false), ([], (0, false)))))
        encRawZHDiagram encCNFUnary := by
      have hrng : ComputableInPolyTime (fun raw : ℕ × List RawZHNode ↦ List.range raw.2.length)
          encRawZHDiagram (encList encUnary) := by fun_prop
      exact ComputableInPolyTime.flatMapWith hperIdx ComputableInPolyTime.id' hrng
    have htaut : ComputableInPolyTime
        (fun raw : ℕ × List RawZHNode ↦
          (List.range (raw.1 + 1 + ((raw.2.flatMap fun rn ↦ rn.2.1).length + 2) * raw.2.length)).map
            fun v ↦ [(v, true), (v, false)])
        encRawZHDiagram encCNFUnary := by fun_prop
    have hhead : ComputableInPolyTime
        (fun raw : ℕ × List RawZHNode ↦ [[(raw.1, false)]])
        encRawZHDiagram encCNFUnary := by fun_prop
    have happ := (polyTime_listAppend _).comp
      (hhead.prod ((polyTime_listAppend _).comp (hstepsAll.prod htaut)))
    exact polyTime_congr happ fun raw ↦ by simp
  have hgU : ∀ b : Bool, ComputableInPolyTime
      (fun raw : ℕ × List RawZHNode ↦
        let W := raw.1; let M := raw.2.length
        let S := (raw.2.flatMap fun rn ↦ rn.2.1).length + 2
        let totalVars := W + 1 + S * M
        let uFinal := if M = 0 then W else W + 1 + S * (M - 1)
        let dummyRN : RawZHNode := ((false, false), ([], (0, false)))
        (([(W, false)] : Clause ℕ) ::
          ((List.range M).flatMap fun idx ↦ stepClausesRaw W S idx (raw.2.getD idx dummyRN)) ++
          tautClauses totalVars) ++ [[(uFinal, b)]])
      encRawZHDiagram encCNFUnary := by
    intro b
    have htail : ComputableInPolyTime
        (fun raw : ℕ × List RawZHNode ↦
          [[(if decide (raw.2.length = 0) then raw.1
             else raw.1 + 1 + ((raw.2.flatMap fun rn ↦ rn.2.1).length + 2) *
               (raw.2.length - 1), b)]])
        encRawZHDiagram encCNFUnary := by fun_prop
    exact polyTime_congr ((polyTime_listAppend _).comp (hcoreU.prod htail)) fun raw ↦ by simp
  have hf1 := computableInPolyTime_toSharpThreeSAT.comp (hu2b.comp (hgU false))
  have hf2 := computableInPolyTime_toSharpThreeSAT.comp (hu2b.comp (hgU true))
  exact hc.prod (hf1.prod hf2)

/-- **Theorem 4, Part 1 (, `qpl_paper.tex:447–450`)**: there is a
polynomial-time functional Turing reduction from `Eval-ZH_π` (`evalZHFragCyclo 0`) to `#3SAT`
(`SharpThreeSAT`). -/
theorem evalZHPi_funcTuringReducible_sharpThreeSAT :
    PolyTimeFuncTuringReducible (encZHFragDiagram 0) (encCycloVec 0) encCNF encNat
      (evalZHFragCyclo 0) SharpThreeSAT := by
  let queries (D : ZHFragDiagram 0) : List (CNF ℕ) :=
    let (_, f₁, f₂) := zhPiToSharpThreeSAT D
    [f₁, f₂]
  let bound (D : ZHFragDiagram 0) : ℕ :=
    let (_, f₁, f₂) := zhPiToSharpThreeSAT D
    f₁.vars.length + f₂.vars.length + 2
  let combine (p : ZHFragDiagram 0 × List ℕ) : Fin (2 ^ 0) → ℤ :=
    let (c, _, _) := zhPiToSharpThreeSAT p.1
    fun _ ↦ c * ((p.2.getD 0 0 : ℤ) - (p.2.getD 1 0 : ℤ))
  have hcomp := computableInPolyTime_zhPiToSharpThreeSAT
  have hf1 : ComputableInPolyTime (fun D ↦ (zhPiToSharpThreeSAT D).2.1)
      (encZHFragDiagram 0) encCNF :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hcomp)
  have hf2 : ComputableInPolyTime (fun D ↦ (zhPiToSharpThreeSAT D).2.2)
      (encZHFragDiagram 0) encCNF :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hcomp)
  have hqueries : ComputableInPolyTime queries (encZHFragDiagram 0) (encList encCNF) := by
    dsimp [queries]; fun_prop
  have hbound : ComputableInPolyTime bound (encZHFragDiagram 0) encUnary := by
    dsimp [bound]
    have hl1 := (ComputableInPolyTime.length encNat).comp
      (SAT.computableInPolyTime_vars.comp hf1)
    have hl2 := (ComputableInPolyTime.length encNat).comp
      (SAT.computableInPolyTime_vars.comp hf2)
    fun_prop
  have hcombine : ComputableInPolyTime combine
      (encPair (encZHFragDiagram 0) (encList encNat)) (encCycloVec 0) := by
    have hc : ComputableInPolyTime (fun p : ZHFragDiagram 0 × List ℕ ↦ (zhPiToSharpThreeSAT p.1).1)
        (encPair (encZHFragDiagram 0) (encList encNat)) encIntBin :=
      ((ComputableInPolyTime.fst _ _).comp hcomp).comp (ComputableInPolyTime.fst _ _)
    have ha0 : ComputableInPolyTime (fun p : ZHFragDiagram 0 × List ℕ ↦ (p.2.getD 0 0 : ℤ))
        (encPair (encZHFragDiagram 0) (encList encNat)) encIntBin := by
      have h0 : ComputableInPolyTime (fun p : ZHFragDiagram 0 × List ℕ ↦ p.2.headD 0)
          (encPair (encZHFragDiagram 0) (encList encNat)) encNat :=
        (ComputableInPolyTime.headD 0).comp (ComputableInPolyTime.snd _ _)
      exact polyTime_congr (ComputableInPolyTime.intBin_natCast.comp h0)
        fun ⟨_, xs⟩ ↦ by cases xs <;> rfl
    have ha1 : ComputableInPolyTime (fun p : ZHFragDiagram 0 × List ℕ ↦ (p.2.getD 1 0 : ℤ))
        (encPair (encZHFragDiagram 0) (encList encNat)) encIntBin := by
      have h1 : ComputableInPolyTime (fun p : ZHFragDiagram 0 × List ℕ ↦ (p.2.drop 1).headD 0)
          (encPair (encZHFragDiagram 0) (encList encNat)) encNat := by
        have hdr : ComputableInPolyTime (fun p : ZHFragDiagram 0 × List ℕ ↦ p.2.drop 1)
            (encPair (encZHFragDiagram 0) (encList encNat)) (encList encNat) := by
          have hc1 : ComputableInPolyTime (fun _ : ZHFragDiagram 0 × List ℕ ↦ (1 : ℕ))
              (encPair (encZHFragDiagram 0) (encList encNat)) encUnary :=
            ComputableInPolyTime.const 1
          fun_prop
        exact (ComputableInPolyTime.headD 0).comp hdr
      exact polyTime_congr (ComputableInPolyTime.intBin_natCast.comp h1)
        fun p ↦ congrArg Nat.cast (headD_drop_eq_getD p.2 1 0)
    have hval : ComputableInPolyTime
        (fun p : ZHFragDiagram 0 × List ℕ ↦
          [(zhPiToSharpThreeSAT p.1).1 * ((p.2.getD 0 0 : ℤ) - (p.2.getD 1 0 : ℤ))])
        (encPair (encZHFragDiagram 0) (encList encNat)) (encList encIntBin) := by fun_prop
    refine hval.of_enc_eq fun p ↦ ?_
    rfl
  refine PolyTimeFuncTuringReducible.of_batchQueries Decoder.nat queries bound combine
    hqueries hbound hcombine ?_ ?_
  · intro D f hf
    have hsize : (SharpThreeSAT f).size ≤ f.vars.length + 1 := by
      unfold SharpThreeSAT
      split_ifs
      · have hle : SharpSAT f ≤ 2 ^ f.vars.length := by
          rw [← SharpDeclaredSAT_declaredOfCNF f]
          exact (SharpDeclaredSAT_le_two_pow _).trans
            (Nat.pow_le_pow_right (by decide) (List.toFinset_card_le f.vars))
        exact (Nat.size_le_size hle).trans (by rw [Nat.size_pow])
      · simp
    have hlen : (encNat (SharpThreeSAT f)).length = (SharpThreeSAT f).size :=
      Nat.size_eq_bits_len (SharpThreeSAT f)
    rw [hlen]
    simp only [queries, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> dsimp [bound] <;> omega
  · intro D
    rw [evalZHFragCyclo_eq_iff]
    have hspec := zhPiToSharpThreeSAT_spec D
    simp only [combine, queries, List.map_cons, List.map_nil, evalCyclo_eq_sum] at hspec ⊢
    simpa using hspec.symm

/-- **Theorem 4, Part 2 (, `qpl_paper.tex:447–450`)**:
`Eval-ZH_π` belongs to `FP^#P`. -/
theorem evalZHPi_mem_FPWithSharpPOracle :
    evalZHFragCyclo 0 ∈ FPWithSharpPOracle (encZHFragDiagram 0) (encCycloVec 0) :=
  FPWithSharpPOracle.of_funcTuringReducible (cycloVecDecoder 0) cnfDecoder
    evalZHPi_funcTuringReducible_sharpThreeSAT
    (SharpP_subset_FPWithSharpPOracle encCNF SharpThreeSAT_sharpPComplete.1)

end Papers.arxiv_2304_02524

end
