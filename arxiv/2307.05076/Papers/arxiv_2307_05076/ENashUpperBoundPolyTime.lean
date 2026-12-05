module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.ENashDecider
public import Papers.arxiv_2307_05076.ENashDeciderPolyTime
public import Papers.arxiv_2307_05076.Hardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# `2EXPTIME`-Completeness of Cost-Free NE Existence and E-Nash Implementation (Theorems 1 & 2)

Proves `ComputableInPolyTime` for the executable E-Nash decision procedure `decideENash` on
`((G, Υ), M)` (with unary budget `M`), combines it with the double-padding bridge
`setOf_mem_TwoEXP_of_computableInPolyTime_doublePad`, `decideENash_eq_true_iff`, and
`eNashProblem_iff_hasENashLasso` to obtain `2EXPTIME` membership for `E-Nash`, `NE(𝒢⁰) ≠ ∅`,
`E-Nash Implementation`, and static `E-Nash Implementation`, and pairs these upper bounds with
the `2EXPTIME`-hardness theorems from `Hardness.lean` to complete Theorems 1 and 2 of
Hyland–Gutierrez–Wooldridge (`main.tex:343-346, 398-406`).

## Main results

* `Papers.arxiv_2307_05076.computableInPolyTime_decideENash`: polynomial-time computability of
  `decideENash` in the game-formula encoding and unary budget `M`.
* `Papers.arxiv_2307_05076.eNashProblem_mem_TwoEXP`: `ENashProblem ∈ TwoEXP encFinGameGoal`.
* `Papers.arxiv_2307_05076.neExistence_mem_TwoEXP`: `NEExistenceProblem ∈ TwoEXP encFinGame`.
* `Papers.arxiv_2307_05076.neExistence_twoExpComplete`: **Theorem 1** (`thm:ne`,
  `main.tex:343-346`) — `NE(𝒢⁰) ≠ ∅` is `2EXPTIME`-complete.
* `Papers.arxiv_2307_05076.eNash_twoExpComplete`: `E-Nash` is `2EXPTIME`-complete.
* `Papers.arxiv_2307_05076.eNashImpl_twoExpComplete` and
  `Papers.arxiv_2307_05076.staticENashImpl_twoExpComplete`: **Theorem 2**
  (`thm:e-nashcomplexity`, `main.tex:398-406`) — `E-Nash Implementation` is `2EXPTIME`-complete,
  even restricted to static taxation schemes.
-/

namespace Papers.arxiv_2307_05076

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### Polynomial-Time Product-Graph Step and Safe-Action Checks -/

private theorem computableInPolyTime_rawProdStep :
    ComputableInPolyTime
      (fun p : ((FinGame × RawDPW × List RawDPW) × (List ℕ × ℕ)) × (ℕ × ℕ) =>
        rawProdStep p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair
        (encPair
          (encPair encFinGame (encPair encRawDPW (encList encRawDPW)))
          (encPair (encList encUnary) encUnary))
        (encPair encUnary encUnary))
      encUnary := by
  let e1a := encPair encFinGame (encPair encRawDPW (encList encRawDPW))
  let e1b := encPair (encList encUnary) encUnary
  let e1 := encPair e1a e1b
  let e2 := encPair encUnary encUnary
  have h1 := ComputableInPolyTime.fst e1 e2
  have h2 := ComputableInPolyTime.snd e1 e2
  have h1a := (ComputableInPolyTime.fst e1a e1b).comp h1
  have h1b := (ComputableInPolyTime.snd e1a e1b).comp h1
  have hG := (ComputableInPolyTime.fst encFinGame (encPair encRawDPW (encList encRawDPW))).comp h1a
  have hDs := (ComputableInPolyTime.snd encFinGame (encPair encRawDPW (encList encRawDPW))).comp h1a
  have hDΥ := (ComputableInPolyTime.fst encRawDPW (encList encRawDPW)).comp hDs
  have hAg := (ComputableInPolyTime.snd encRawDPW (encList encRawDPW)).comp hDs
  have hDims := (ComputableInPolyTime.fst (encList encUnary) encUnary).comp h1b
  have hM := (ComputableInPolyTime.snd (encList encUnary) encUnary).comp h1b
  have hU := (ComputableInPolyTime.fst encUnary encUnary).comp h2
  have hAlpha := (ComputableInPolyTime.snd encUnary encUnary).comp h2
  have hUDig := computableInPolyTime_rawUnpackMixed.comp (hDims.prod hU)
  have hS := ComputableInPolyTime.listGetDWithInput hUDig (ComputableInPolyTime.const 0) 0
  have hQΥ := ComputableInPolyTime.listGetDWithInput hUDig (ComputableInPolyTime.const 1) 0
  have hS' := computableInPolyTime_transRaw.comp (hG.prod (hS.prod hAlpha))
  have hDΥStepRow := ComputableInPolyTime.listGetDWithInput
    (computableInPolyTime_rawDPW_step.comp hDΥ) hQΥ ([] : List ℕ)
  have hQΥ' := ComputableInPolyTime.unary_mod'
    (ComputableInPolyTime.listGetDWithInput hDΥStepRow hS 0)
    (computableInPolyTime_rawDPW_numStates.comp hDΥ)
  have hN := (ComputableInPolyTime.length_list encUnary).comp
    (computableInPolyTime_finGame_actionCounts.comp hG)
  have hAgCell : ComputableInPolyTime
      (fun q : ((List RawDPW × List ℕ) × ℕ) × ℕ =>
        let D := q.1.1.1.getD q.2 defaultRawDPW
        ((D.step.getD (q.1.1.2.getD (q.2 + 2) 0) []).getD q.1.2 0) % D.numStates)
      (encPair (encPair (encPair (encList encRawDPW) (encList encUnary)) encUnary) encUnary)
      encUnary := by
    let eP0 := encPair (encList encRawDPW) (encList encUnary)
    let eP := encPair eP0 encUnary
    have hp := ComputableInPolyTime.fst eP encUnary
    have hi := ComputableInPolyTime.snd eP encUnary
    have hp0 := (ComputableInPolyTime.fst eP0 encUnary).comp hp
    have hs := (ComputableInPolyTime.snd eP0 encUnary).comp hp
    have hag := (ComputableInPolyTime.fst (encList encRawDPW) (encList encUnary)).comp hp0
    have hud := (ComputableInPolyTime.snd (encList encRawDPW) (encList encUnary)).comp hp0
    have hD := ComputableInPolyTime.listGetDWithInput hag hi defaultRawDPW
    have hQi := ComputableInPolyTime.listGetDWithInput hud
      (ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 2)) 0
    have hRow := ComputableInPolyTime.listGetDWithInput
      (computableInPolyTime_rawDPW_step.comp hD) hQi ([] : List ℕ)
    exact ComputableInPolyTime.unary_mod'
      (ComputableInPolyTime.listGetDWithInput hRow hs 0)
      (computableInPolyTime_rawDPW_numStates.comp hD)
  have hQAs' := ComputableInPolyTime.mapWith hAgCell ((hAg.prod hUDig).prod hS)
    (ComputableInPolyTime.range.comp hN)
  have hDigits := (ComputableInPolyTime.cons encUnary).comp
    (hS'.prod ((ComputableInPolyTime.cons encUnary).comp (hQΥ'.prod hQAs')))
  exact computableInPolyTime_congr
    (computableInPolyTime_rawPackMixed.comp ((hDims.prod hDigits).prod hM)) fun _ => rfl

private theorem computableInPolyTime_rawSafeAction :
    ComputableInPolyTime
      (fun p : ((FinGame × List RawDPW × List (List Bool)) × (List ℕ × ℕ)) ×
          (ℕ × ℕ × ℕ) =>
        rawSafeAction p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair
        (encPair
          (encPair encFinGame (encPair (encList encRawDPW) (encList encBits)))
          (encPair (encList encUnary) encUnary))
        (encPair encUnary (encPair encUnary encUnary)))
      encBool := by
  let e1a := encPair encFinGame (encPair (encList encRawDPW) (encList encBits))
  let e1b := encPair (encList encUnary) encUnary
  let e1 := encPair e1a e1b
  let e2 := encPair encUnary (encPair encUnary encUnary)
  have h1 := ComputableInPolyTime.fst e1 e2
  have h2 := ComputableInPolyTime.snd e1 e2
  have h1a := (ComputableInPolyTime.fst e1a e1b).comp h1
  have h1b := (ComputableInPolyTime.snd e1a e1b).comp h1
  have hG := (ComputableInPolyTime.fst encFinGame
    (encPair (encList encRawDPW) (encList encBits))).comp h1a
  have hAP := (ComputableInPolyTime.snd encFinGame
    (encPair (encList encRawDPW) (encList encBits))).comp h1a
  have hAg := (ComputableInPolyTime.fst (encList encRawDPW) (encList encBits)).comp hAP
  have hPun := (ComputableInPolyTime.snd (encList encRawDPW) (encList encBits)).comp hAP
  have hDims := (ComputableInPolyTime.fst (encList encUnary) encUnary).comp h1b
  have hM := (ComputableInPolyTime.snd (encList encUnary) encUnary).comp h1b
  have hWMask := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp h2
  have hUA := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp h2
  have hU := (ComputableInPolyTime.fst encUnary encUnary).comp hUA
  have hAlpha := (ComputableInPolyTime.snd encUnary encUnary).comp hUA
  have hUDig := computableInPolyTime_rawUnpackMixed.comp (hDims.prod hU)
  have hS := ComputableInPolyTime.listGetDWithInput hUDig (ComputableInPolyTime.const 0) 0
  have hN := (ComputableInPolyTime.length_list encUnary).comp
    (computableInPolyTime_finGame_actionCounts.comp hG)
  -- Inner check over `a < G.actionCounts.getD i 0 + 1`:
  let eIn1 := encPair encFinGame (encPair encBits (encPair encUnary encUnary))
  let eIn2 := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
  have hInnerPred : ComputableInPolyTime
      (fun r : ((FinGame × List Bool × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ =>
        let G := r.1.1.1
        let punI := r.1.1.2.1
        let Q := r.1.1.2.2.1
        let q' := r.1.1.2.2.2
        let s := r.1.2.1.1
        let α := r.1.2.1.2
        let i := r.1.2.2.1
        let M := r.1.2.2.2
        let a := r.2
        let s' := G.transRaw s (rawSetActionIdx G.actionCounts α i a M)
        !(punI.getD (s' * Q + q') false))
      (encPair (encPair eIn1 eIn2) encUnary) encBool := by
    have hr1 := ComputableInPolyTime.fst (encPair eIn1 eIn2) encUnary
    have ha := ComputableInPolyTime.snd (encPair eIn1 eIn2) encUnary
    have hL := (ComputableInPolyTime.fst eIn1 eIn2).comp hr1
    have hR := (ComputableInPolyTime.snd eIn1 eIn2).comp hr1
    have hg := (ComputableInPolyTime.fst encFinGame
      (encPair encBits (encPair encUnary encUnary))).comp hL
    have hL2 := (ComputableInPolyTime.snd encFinGame
      (encPair encBits (encPair encUnary encUnary))).comp hL
    have hpI := (ComputableInPolyTime.fst encBits (encPair encUnary encUnary)).comp hL2
    have hQQ := (ComputableInPolyTime.snd encBits (encPair encUnary encUnary)).comp hL2
    have hQ := (ComputableInPolyTime.fst encUnary encUnary).comp hQQ
    have hq' := (ComputableInPolyTime.snd encUnary encUnary).comp hQQ
    have hSA := (ComputableInPolyTime.fst (encPair encUnary encUnary)
      (encPair encUnary encUnary)).comp hR
    have hIM := (ComputableInPolyTime.snd (encPair encUnary encUnary)
      (encPair encUnary encUnary)).comp hR
    have hs := (ComputableInPolyTime.fst encUnary encUnary).comp hSA
    have hα := (ComputableInPolyTime.snd encUnary encUnary).comp hSA
    have hi := (ComputableInPolyTime.fst encUnary encUnary).comp hIM
    have hm := (ComputableInPolyTime.snd encUnary encUnary).comp hIM
    have hNewIdx := computableInPolyTime_rawSetActionIdx.comp
      ((((computableInPolyTime_finGame_actionCounts.comp hg).prod hα).prod
        (hi.prod ha)).prod hm)
    have hS' := computableInPolyTime_transRaw.comp (hg.prod (hs.prod hNewIdx))
    have hPos := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hS' hQ) hq'
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsGetDWithInput hpI hPos false)
  let eOut1 := encPair encFinGame (encPair (encList encRawDPW) (encList encBits))
  let eOut2 := encPair (encPair (encList encUnary) encUnary)
    (encPair encUnary (encPair encUnary encUnary))
  have hOuterPred : ComputableInPolyTime
      (fun q : ((FinGame × List RawDPW × List (List Bool)) ×
          ((List ℕ × ℕ) × (ℕ × ℕ × ℕ))) × ℕ =>
        let G := q.1.1.1
        let agentDPWs := q.1.1.2.1
        let punWin0 := q.1.1.2.2
        let uDigits := q.1.2.1.1
        let s := q.1.2.1.2
        let M := q.1.2.2.1
        let wMask := q.1.2.2.2.1
        let α := q.1.2.2.2.2
        let i := q.2
        bitAt wMask i ||
          (List.range (G.actionCounts.getD i 0 + 1)).all fun a =>
            let D := agentDPWs.getD i defaultRawDPW
            let s' := G.transRaw s (rawSetActionIdx G.actionCounts α i a M)
            let q' := ((D.step.getD (uDigits.getD (i + 2) 0) []).getD s 0) % D.numStates
            !((punWin0.getD i []).getD (s' * D.numStates + q') false))
      (encPair (encPair eOut1 eOut2) encUnary) encBool := by
    have hq1 := ComputableInPolyTime.fst (encPair eOut1 eOut2) encUnary
    have hi := ComputableInPolyTime.snd (encPair eOut1 eOut2) encUnary
    have hL := (ComputableInPolyTime.fst eOut1 eOut2).comp hq1
    have hR := (ComputableInPolyTime.snd eOut1 eOut2).comp hq1
    have hg := (ComputableInPolyTime.fst encFinGame
      (encPair (encList encRawDPW) (encList encBits))).comp hL
    have hap := (ComputableInPolyTime.snd encFinGame
      (encPair (encList encRawDPW) (encList encBits))).comp hL
    have hag := (ComputableInPolyTime.fst (encList encRawDPW) (encList encBits)).comp hap
    have hpun := (ComputableInPolyTime.snd (encList encRawDPW) (encList encBits)).comp hap
    have hR1 := (ComputableInPolyTime.fst (encPair (encList encUnary) encUnary)
      (encPair encUnary (encPair encUnary encUnary))).comp hR
    have hR2 := (ComputableInPolyTime.snd (encPair (encList encUnary) encUnary)
      (encPair encUnary (encPair encUnary encUnary))).comp hR
    have hud := (ComputableInPolyTime.fst (encList encUnary) encUnary).comp hR1
    have hs := (ComputableInPolyTime.snd (encList encUnary) encUnary).comp hR1
    have hm := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp hR2
    have hwa := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp hR2
    have hw := (ComputableInPolyTime.fst encUnary encUnary).comp hwa
    have hα := (ComputableInPolyTime.snd encUnary encUnary).comp hwa
    have hD := ComputableInPolyTime.listGetDWithInput hag hi defaultRawDPW
    have hQ := computableInPolyTime_rawDPW_numStates.comp hD
    have hQi := ComputableInPolyTime.listGetDWithInput hud
      (ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 2)) 0
    have hRow := ComputableInPolyTime.listGetDWithInput
      (computableInPolyTime_rawDPW_step.comp hD) hQi ([] : List ℕ)
    have hq' := ComputableInPolyTime.unary_mod'
      (ComputableInPolyTime.listGetDWithInput hRow hs 0) hQ
    have hpI := ComputableInPolyTime.listGetDWithInput hpun hi ([] : List Bool)
    have hAcLen := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.listGetDWithInput
        (computableInPolyTime_finGame_actionCounts.comp hg) hi 0)
      (ComputableInPolyTime.const 1)
    have hAllA := computableInPolyTime_allRange
      (pred := fun (p : (FinGame × List Bool × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) (a : ℕ) =>
        !(p.1.2.1.getD
          (p.1.1.transRaw p.2.1.1
            (rawSetActionIdx p.1.1.actionCounts p.2.1.2 p.2.2.1 a p.2.2.2) *
            p.1.2.2.1 + p.1.2.2.2) false))
      ((hg.prod (hpI.prod (hQ.prod hq'))).prod ((hs.prod hα).prod (hi.prod hm)))
      hAcLen hInnerPred
    exact ComputableInPolyTime.bool_or' (computableInPolyTime_bitAt.comp (hw.prod hi)) hAllA
  exact computableInPolyTime_congr
    (computableInPolyTime_allRange
      (pred := fun (p : (FinGame × List RawDPW × List (List Bool)) ×
          ((List ℕ × ℕ) × (ℕ × ℕ × ℕ))) (i : ℕ) =>
        bitAt p.2.2.2.1 i ||
          (List.range (p.1.1.actionCounts.getD i 0 + 1)).all fun a =>
            let D := p.1.2.1.getD i defaultRawDPW
            let s' := p.1.1.transRaw p.2.1.2
              (rawSetActionIdx p.1.1.actionCounts p.2.2.2.2 i a p.2.2.1)
            let q' := ((D.step.getD (p.2.1.1.getD (i + 2) 0) []).getD p.2.1.2 0) % D.numStates
            !((p.1.2.2.getD i []).getD (s' * D.numStates + q') false))
      ((hG.prod (hAg.prod hPun)).prod ((hUDig.prod hS).prod (hM.prod (hWMask.prod hAlpha))))
      hN hOuterPred)
    fun _ => rfl

/-! ### Polynomial-Time Threshold, Mask, and Full Decider Checks -/

private theorem computableInPolyTime_rawCheckThreshold :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (RawDPW × List RawDPW) × (List ℕ × List ℕ)) ×
          ((List (List Bool) × List Bool) × (ℕ × ℕ)) =>
        rawCheckThreshold p.1.1.1 p.1.1.2 p.1.2.1.1 p.1.2.1.2
          p.1.2.2.1 p.1.2.2.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair
        (encPair (encPair encUnary encUnary)
          (encPair (encPair encRawDPW (encList encRawDPW))
            (encPair (encList encUnary) (encList encUnary))))
        (encPair (encPair (encList encBits) encBits) (encPair encUnary encUnary)))
      encBool := by
  let e1a := encPair encUnary encUnary
  let e1b := encPair (encPair encRawDPW (encList encRawDPW))
    (encPair (encList encUnary) (encList encUnary))
  let e1 := encPair e1a e1b
  let e2a := encPair (encList encBits) encBits
  let e2b := encPair encUnary encUnary
  let e2 := encPair e2a e2b
  have h1 := ComputableInPolyTime.fst e1 e2
  have h2 := ComputableInPolyTime.snd e1 e2
  have h1a := (ComputableInPolyTime.fst e1a e1b).comp h1
  have h1b := (ComputableInPolyTime.snd e1a e1b).comp h1
  have hV := (ComputableInPolyTime.fst encUnary encUnary).comp h1a
  have hN := (ComputableInPolyTime.snd encUnary encUnary).comp h1a
  have hDs := (ComputableInPolyTime.fst (encPair encRawDPW (encList encRawDPW))
    (encPair (encList encUnary) (encList encUnary))).comp h1b
  have hDms := (ComputableInPolyTime.snd (encPair encRawDPW (encList encRawDPW))
    (encPair (encList encUnary) (encList encUnary))).comp h1b
  have hDΥ := (ComputableInPolyTime.fst encRawDPW (encList encRawDPW)).comp hDs
  have hAg := (ComputableInPolyTime.snd encRawDPW (encList encRawDPW)).comp hDs
  have hDims := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hDms
  have hThDims := (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hDms
  have h2a := (ComputableInPolyTime.fst e2a e2b).comp h2
  have h2b := (ComputableInPolyTime.snd e2a e2b).comp h2
  have hAdj := (ComputableInPolyTime.fst (encList encBits) encBits).comp h2a
  have hStem := (ComputableInPolyTime.snd (encList encBits) encBits).comp h2a
  have hWMask := (ComputableInPolyTime.fst encUnary encUnary).comp h2b
  have hThIdx := (ComputableInPolyTime.snd encUnary encUnary).comp h2b
  have hKs := computableInPolyTime_rawUnpackMixed.comp (hThDims.prod hThIdx)
  have hEGoal := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.listGetDWithInput hKs (ComputableInPolyTime.const 0) 0)
  -- `safeMask`:
  let eSm1 := encPair (encPair encUnary encUnary) (encPair encRawDPW (encList encRawDPW))
  let eSm2 := encPair (encPair (encList encUnary) (encList encUnary)) encUnary
  have hSafeCell : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (RawDPW × List RawDPW)) × ((List ℕ × List ℕ) × ℕ)) × ℕ =>
        let n := q.1.1.1.1
        let eGoal := q.1.1.1.2
        let DΥ := q.1.1.2.1
        let agentDPWs := q.1.1.2.2
        let dims := q.1.2.1.1
        let ks := q.1.2.1.2
        let wMask := q.1.2.2
        let u := q.2
        let uDigits := rawUnpackMixed dims u
        decide (eGoal ≤ DΥ.prio.getD (uDigits.getD 1 0) 0) &&
          (List.range n).all fun i =>
            !bitAt wMask i ||
              decide (2 * ks.getD (i + 1) 0 ≤
                (agentDPWs.getD i defaultRawDPW).prio.getD (uDigits.getD (i + 2) 0) 0))
      (encPair (encPair eSm1 eSm2) encUnary) encBool := by
    have hq1 := ComputableInPolyTime.fst (encPair eSm1 eSm2) encUnary
    have hu := ComputableInPolyTime.snd (encPair eSm1 eSm2) encUnary
    have hL := (ComputableInPolyTime.fst eSm1 eSm2).comp hq1
    have hR := (ComputableInPolyTime.snd eSm1 eSm2).comp hq1
    have hNE := (ComputableInPolyTime.fst (encPair encUnary encUnary)
      (encPair encRawDPW (encList encRawDPW))).comp hL
    have hD2 := (ComputableInPolyTime.snd (encPair encUnary encUnary)
      (encPair encRawDPW (encList encRawDPW))).comp hL
    have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hNE
    have heg := (ComputableInPolyTime.snd encUnary encUnary).comp hNE
    have hdΥ := (ComputableInPolyTime.fst encRawDPW (encList encRawDPW)).comp hD2
    have hag := (ComputableInPolyTime.snd encRawDPW (encList encRawDPW)).comp hD2
    have hDK := (ComputableInPolyTime.fst (encPair (encList encUnary) (encList encUnary))
      encUnary).comp hR
    have hw := (ComputableInPolyTime.snd (encPair (encList encUnary) (encList encUnary))
      encUnary).comp hR
    have hdm := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hDK
    have hks := (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hDK
    have hud := computableInPolyTime_rawUnpackMixed.comp (hdm.prod hu)
    have hGoalLe := ComputableInPolyTime.unary_le' heg
      (ComputableInPolyTime.listGetDWithInput (computableInPolyTime_rawDPW_prio.comp hdΥ)
        (ComputableInPolyTime.listGetDWithInput hud (ComputableInPolyTime.const 1) 0) 0)
    let eAgP := encPair (encPair (encList encRawDPW) (encList encUnary))
      (encPair (encList encUnary) encUnary)
    have hAgPred : ComputableInPolyTime
        (fun r : ((List RawDPW × List ℕ) × (List ℕ × ℕ)) × ℕ =>
          !bitAt r.1.2.2 r.2 ||
            decide (2 * r.1.2.1.getD (r.2 + 1) 0 ≤
              (r.1.1.1.getD r.2 defaultRawDPW).prio.getD (r.1.1.2.getD (r.2 + 2) 0) 0))
        (encPair eAgP encUnary) encBool := by
      have hr1 := ComputableInPolyTime.fst eAgP encUnary
      have hi := ComputableInPolyTime.snd eAgP encUnary
      have hrL := (ComputableInPolyTime.fst (encPair (encList encRawDPW) (encList encUnary))
        (encPair (encList encUnary) encUnary)).comp hr1
      have hrR := (ComputableInPolyTime.snd (encPair (encList encRawDPW) (encList encUnary))
        (encPair (encList encUnary) encUnary)).comp hr1
      have hag' := (ComputableInPolyTime.fst (encList encRawDPW) (encList encUnary)).comp hrL
      have hud' := (ComputableInPolyTime.snd (encList encRawDPW) (encList encUnary)).comp hrL
      have hks' := (ComputableInPolyTime.fst (encList encUnary) encUnary).comp hrR
      have hw' := (ComputableInPolyTime.snd (encList encUnary) encUnary).comp hrR
      have hDi := ComputableInPolyTime.listGetDWithInput hag' hi defaultRawDPW
      have hThI := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.listGetDWithInput hks'
          (ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1)) 0)
      have hPrI := ComputableInPolyTime.listGetDWithInput
        (computableInPolyTime_rawDPW_prio.comp hDi)
        (ComputableInPolyTime.listGetDWithInput hud'
          (ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 2)) 0) 0
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_not.comp (computableInPolyTime_bitAt.comp (hw'.prod hi)))
        (ComputableInPolyTime.unary_le' hThI hPrI)
    exact ComputableInPolyTime.bool_and' hGoalLe
      (computableInPolyTime_allRange
        (pred := fun (p : (List RawDPW × List ℕ) × (List ℕ × ℕ)) (i : ℕ) =>
          !bitAt p.2.2 i ||
            decide (2 * p.2.1.getD (i + 1) 0 ≤
              (p.1.1.getD i defaultRawDPW).prio.getD (p.1.2.getD (i + 2) 0) 0))
        ((hag.prod hud).prod (hks.prod hw)) hn hAgPred)
  have hSafeMask := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.mapWith hSafeCell
      (((hN.prod hEGoal).prod (hDΥ.prod hAg)).prod ((hDims.prod hKs).prod hWMask))
      (ComputableInPolyTime.range.comp hV))
  -- Predicate over `vStar < V`:
  let eVs1 := encPair (encPair encUnary encUnary)
    (encPair (encPair encRawDPW (encList encRawDPW))
      (encPair (encList encUnary) (encList encUnary)))
  let eVs2 := encPair (encPair (encList encBits) (encPair encBits encBits))
    (encPair encUnary encUnary)
  have hVsPred : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (RawDPW × List RawDPW) × (List ℕ × List ℕ)) ×
          ((List (List Bool) × List Bool × List Bool) × (ℕ × ℕ))) × ℕ =>
        let V := q.1.1.1.1
        let n := q.1.1.1.2
        let DΥ := q.1.1.2.1.1
        let agentDPWs := q.1.1.2.1.2
        let dims := q.1.1.2.2.1
        let ks := q.1.1.2.2.2
        let adj := q.1.2.1.1
        let stemReach := q.1.2.1.2.1
        let safeMask := q.1.2.1.2.2
        let wMask := q.1.2.2.1
        let eGoal := q.1.2.2.2
        let vStar := q.2
        stemReach.getD vStar false && safeMask.getD vStar false &&
          let fromStar := rawReachIn V adj safeMask vStar
          ((List.range V).any fun u =>
            safeMask.getD u false && (adj.getD vStar []).getD u false &&
              (rawReachIn V adj safeMask u).getD vStar false) &&
          ((List.range V).any fun w =>
            safeMask.getD w false &&
              (DΥ.prio.getD ((rawUnpackMixed dims w).getD 1 0) 0 == eGoal) &&
              fromStar.getD w false &&
              (rawReachIn V adj safeMask w).getD vStar false) &&
          ((List.range n).all fun i =>
            !bitAt wMask i ||
              (List.range V).any fun w =>
                safeMask.getD w false &&
                  ((agentDPWs.getD i defaultRawDPW).prio.getD
                    ((rawUnpackMixed dims w).getD (i + 2) 0) 0 == 2 * ks.getD (i + 1) 0) &&
                  fromStar.getD w false &&
                  (rawReachIn V adj safeMask w).getD vStar false))
      (encPair (encPair eVs1 eVs2) encUnary) encBool := by
    have hq1 := ComputableInPolyTime.fst (encPair eVs1 eVs2) encUnary
    have hvs := ComputableInPolyTime.snd (encPair eVs1 eVs2) encUnary
    have hL := (ComputableInPolyTime.fst eVs1 eVs2).comp hq1
    have hR := (ComputableInPolyTime.snd eVs1 eVs2).comp hq1
    have hVN := (ComputableInPolyTime.fst (encPair encUnary encUnary) _).comp hL
    have hL2 := (ComputableInPolyTime.snd (encPair encUnary encUnary) _).comp hL
    have hv := (ComputableInPolyTime.fst encUnary encUnary).comp hVN
    have hn := (ComputableInPolyTime.snd encUnary encUnary).comp hVN
    have hD2 := (ComputableInPolyTime.fst (encPair encRawDPW (encList encRawDPW)) _).comp hL2
    have hDK := (ComputableInPolyTime.snd (encPair encRawDPW (encList encRawDPW)) _).comp hL2
    have hdΥ := (ComputableInPolyTime.fst encRawDPW (encList encRawDPW)).comp hD2
    have hag := (ComputableInPolyTime.snd encRawDPW (encList encRawDPW)).comp hD2
    have hdm := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hDK
    have hks := (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hDK
    have hR1 := (ComputableInPolyTime.fst
      (encPair (encList encBits) (encPair encBits encBits)) (encPair encUnary encUnary)).comp hR
    have hR2 := (ComputableInPolyTime.snd
      (encPair (encList encBits) (encPair encBits encBits)) (encPair encUnary encUnary)).comp hR
    have hadj := (ComputableInPolyTime.fst (encList encBits) (encPair encBits encBits)).comp hR1
    have hSS := (ComputableInPolyTime.snd (encList encBits) (encPair encBits encBits)).comp hR1
    have hstem := (ComputableInPolyTime.fst encBits encBits).comp hSS
    have hsafe := (ComputableInPolyTime.snd encBits encBits).comp hSS
    have hw := (ComputableInPolyTime.fst encUnary encUnary).comp hR2
    have heg := (ComputableInPolyTime.snd encUnary encUnary).comp hR2
    have hStSm := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bitsGetDWithInput hstem hvs false)
      (ComputableInPolyTime.bitsGetDWithInput hsafe hvs false)
    have hFromStar := computableInPolyTime_rawReachIn.comp
      ((hv.prod (hadj.prod hsafe)).prod hvs)
    -- 1) Non-trivial cycle check (`∃ u < V`):
    let eUPar := encPair (encPair encUnary (encPair (encList encBits) encBits)) encUnary
    have hUPred : ComputableInPolyTime
        (fun r : ((ℕ × List (List Bool) × List Bool) × ℕ) × ℕ =>
          r.1.1.2.2.getD r.2 false && (r.1.1.2.1.getD r.1.2 []).getD r.2 false &&
            (rawReachIn r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.2).getD r.1.2 false)
        (encPair eUPar encUnary) encBool := by
      have hr1 := ComputableInPolyTime.fst eUPar encUnary
      have hu := ComputableInPolyTime.snd eUPar encUnary
      have hpar := (ComputableInPolyTime.fst
        (encPair encUnary (encPair (encList encBits) encBits)) encUnary).comp hr1
      have hvs' := (ComputableInPolyTime.snd
        (encPair encUnary (encPair (encList encBits) encBits)) encUnary).comp hr1
      have hab := (ComputableInPolyTime.snd encUnary (encPair (encList encBits) encBits)).comp hpar
      have hadj' := (ComputableInPolyTime.fst (encList encBits) encBits).comp hab
      have hsafe' := (ComputableInPolyTime.snd (encList encBits) encBits).comp hab
      have hreach := computableInPolyTime_rawReachIn.comp (hpar.prod hu)
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bitsGetDWithInput hsafe' hu false)
          (ComputableInPolyTime.bitsGetDWithInput
            (ComputableInPolyTime.listGetDWithInput hadj' hvs' ([] : List Bool)) hu false))
        (ComputableInPolyTime.bitsGetDWithInput hreach hvs' false)
    have hCyc := computableInPolyTime_anyRange
      (pred := fun (p : (ℕ × List (List Bool) × List Bool) × ℕ) (u : ℕ) =>
        p.1.2.2.getD u false && (p.1.2.1.getD p.2 []).getD u false &&
          (rawReachIn p.1.1 p.1.2.1 p.1.2.2 u).getD p.2 false)
      ((hv.prod (hadj.prod hsafe)).prod hvs) hv hUPred
    -- 2) Shared hit-priority-in-SCC check (`∃ w < V`, by `(prioList, coordIdx, target)`):
    let eW1 := encPair (encPair encUnary (encPair (encList encBits) encBits))
      (encPair encBits encUnary)
    let eW2 := encPair (encPair (encList encUnary) (encList encUnary)) (encPair encUnary encUnary)
    have hWPred : ComputableInPolyTime
        (fun r : ((((ℕ × List (List Bool) × List Bool) × (List Bool × ℕ)) ×
            ((List ℕ × List ℕ) × (ℕ × ℕ)))) × ℕ =>
          let V := r.1.1.1.1
          let adj := r.1.1.1.2.1
          let safeMask := r.1.1.1.2.2
          let fromStar := r.1.1.2.1
          let vStar := r.1.1.2.2
          let prioList := r.1.2.1.1
          let dims := r.1.2.1.2
          let coord := r.1.2.2.1
          let target := r.1.2.2.2
          let w := r.2
          safeMask.getD w false &&
            (prioList.getD ((rawUnpackMixed dims w).getD coord 0) 0 == target) &&
            fromStar.getD w false &&
            (rawReachIn V adj safeMask w).getD vStar false)
        (encPair (encPair eW1 eW2) encUnary) encBool := by
      have hr1 := ComputableInPolyTime.fst (encPair eW1 eW2) encUnary
      have hww := ComputableInPolyTime.snd (encPair eW1 eW2) encUnary
      have hL' := (ComputableInPolyTime.fst eW1 eW2).comp hr1
      have hR' := (ComputableInPolyTime.snd eW1 eW2).comp hr1
      have hpar := (ComputableInPolyTime.fst
        (encPair encUnary (encPair (encList encBits) encBits))
        (encPair encBits encUnary)).comp hL'
      have hfv := (ComputableInPolyTime.snd
        (encPair encUnary (encPair (encList encBits) encBits))
        (encPair encBits encUnary)).comp hL'
      have hsafe' := (ComputableInPolyTime.snd (encList encBits) encBits).comp
        ((ComputableInPolyTime.snd encUnary (encPair (encList encBits) encBits)).comp hpar)
      have hfs' := (ComputableInPolyTime.fst encBits encUnary).comp hfv
      have hvs' := (ComputableInPolyTime.snd encBits encUnary).comp hfv
      have hPD := (ComputableInPolyTime.fst (encPair (encList encUnary) (encList encUnary))
        (encPair encUnary encUnary)).comp hR'
      have hCT := (ComputableInPolyTime.snd (encPair (encList encUnary) (encList encUnary))
        (encPair encUnary encUnary)).comp hR'
      have hpr := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hPD
      have hdm' := (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hPD
      have hco := (ComputableInPolyTime.fst encUnary encUnary).comp hCT
      have htg := (ComputableInPolyTime.snd encUnary encUnary).comp hCT
      have hdig := computableInPolyTime_rawUnpackMixed.comp (hdm'.prod hww)
      have hPrVal := ComputableInPolyTime.listGetDWithInput hpr
        (ComputableInPolyTime.listGetDWithInput hdig hco 0) 0
      have hreach := computableInPolyTime_rawReachIn.comp (hpar.prod hww)
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bitsGetDWithInput hsafe' hww false)
            (ComputableInPolyTime.unary_beq hPrVal htg))
          (ComputableInPolyTime.bitsGetDWithInput hfs' hww false))
        (ComputableInPolyTime.bitsGetDWithInput hreach hvs' false)
    have hGoalHit := computableInPolyTime_anyRange
      (pred := fun (p : ((ℕ × List (List Bool) × List Bool) × (List Bool × ℕ)) ×
          ((List ℕ × List ℕ) × (ℕ × ℕ))) (w : ℕ) =>
        p.1.1.2.2.getD w false &&
          (p.2.1.1.getD ((rawUnpackMixed p.2.1.2 w).getD p.2.2.1 0) 0 == p.2.2.2) &&
          p.1.2.1.getD w false &&
          (rawReachIn p.1.1.1 p.1.1.2.1 p.1.1.2.2 w).getD p.1.2.2 false)
      (((hv.prod (hadj.prod hsafe)).prod (hFromStar.prod hvs)).prod
        (((computableInPolyTime_rawDPW_prio.comp hdΥ).prod hdm).prod
          ((ComputableInPolyTime.const 1).prod heg)))
      hv hWPred
    -- 3) Agent hit check (`∀ i < n`):
    let eAgH1 := eW1
    let eAgH2 := encPair (encPair (encList encRawDPW) (encList encUnary))
      (encPair (encList encUnary) encUnary)
    have hAgHitPred : ComputableInPolyTime
        (fun r : ((((ℕ × List (List Bool) × List Bool) × (List Bool × ℕ)) ×
            ((List RawDPW × List ℕ) × (List ℕ × ℕ)))) × ℕ =>
          let V := r.1.1.1.1
          let adj := r.1.1.1.2.1
          let safeMask := r.1.1.1.2.2
          let fromStar := r.1.1.2.1
          let vStar := r.1.1.2.2
          let agentDPWs := r.1.2.1.1
          let dims := r.1.2.1.2
          let ks := r.1.2.2.1
          let wMask := r.1.2.2.2
          let i := r.2
          !bitAt wMask i ||
            (List.range V).any fun w =>
              safeMask.getD w false &&
                ((agentDPWs.getD i defaultRawDPW).prio.getD
                  ((rawUnpackMixed dims w).getD (i + 2) 0) 0 == 2 * ks.getD (i + 1) 0) &&
                fromStar.getD w false &&
                (rawReachIn V adj safeMask w).getD vStar false)
        (encPair (encPair eAgH1 eAgH2) encUnary) encBool := by
      have hr1 := ComputableInPolyTime.fst (encPair eAgH1 eAgH2) encUnary
      have hi := ComputableInPolyTime.snd (encPair eAgH1 eAgH2) encUnary
      have hL' := (ComputableInPolyTime.fst eAgH1 eAgH2).comp hr1
      have hR' := (ComputableInPolyTime.snd eAgH1 eAgH2).comp hr1
      have hV' := (ComputableInPolyTime.fst encUnary (encPair (encList encBits) encBits)).comp
        ((ComputableInPolyTime.fst (encPair encUnary (encPair (encList encBits) encBits))
          (encPair encBits encUnary)).comp hL')
      have hAD := (ComputableInPolyTime.fst (encPair (encList encRawDPW) (encList encUnary))
        (encPair (encList encUnary) encUnary)).comp hR'
      have hKW := (ComputableInPolyTime.snd (encPair (encList encRawDPW) (encList encUnary))
        (encPair (encList encUnary) encUnary)).comp hR'
      have hag' := (ComputableInPolyTime.fst (encList encRawDPW) (encList encUnary)).comp hAD
      have hdm' := (ComputableInPolyTime.snd (encList encRawDPW) (encList encUnary)).comp hAD
      have hks' := (ComputableInPolyTime.fst (encList encUnary) encUnary).comp hKW
      have hw' := (ComputableInPolyTime.snd (encList encUnary) encUnary).comp hKW
      have hDi := ComputableInPolyTime.listGetDWithInput hag' hi defaultRawDPW
      have hPrI := computableInPolyTime_rawDPW_prio.comp hDi
      have hCoord := ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 2)
      have hTarget := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.listGetDWithInput hks'
          (ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1)) 0)
      have hAnyW := computableInPolyTime_anyRange
        (pred := fun (p : ((ℕ × List (List Bool) × List Bool) × (List Bool × ℕ)) ×
            ((List ℕ × List ℕ) × (ℕ × ℕ))) (w : ℕ) =>
          p.1.1.2.2.getD w false &&
            (p.2.1.1.getD ((rawUnpackMixed p.2.1.2 w).getD p.2.2.1 0) 0 == p.2.2.2) &&
            p.1.2.1.getD w false &&
            (rawReachIn p.1.1.1 p.1.1.2.1 p.1.1.2.2 w).getD p.1.2.2 false)
        (hL'.prod ((hPrI.prod hdm').prod (hCoord.prod hTarget))) hV' hWPred
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_not.comp (computableInPolyTime_bitAt.comp (hw'.prod hi)))
        hAnyW
    have hAgHit := computableInPolyTime_allRange
      (pred := fun (p : ((ℕ × List (List Bool) × List Bool) × (List Bool × ℕ)) ×
          ((List RawDPW × List ℕ) × (List ℕ × ℕ))) (i : ℕ) =>
        !bitAt p.2.2.2 i ||
          (List.range p.1.1.1).any fun w =>
            p.1.1.2.2.getD w false &&
              ((p.2.1.1.getD i defaultRawDPW).prio.getD
                ((rawUnpackMixed p.2.1.2 w).getD (i + 2) 0) 0 == 2 * p.2.2.1.getD (i + 1) 0) &&
              p.1.2.1.getD w false &&
              (rawReachIn p.1.1.1 p.1.1.2.1 p.1.1.2.2 w).getD p.1.2.2 false)
      (((hv.prod (hadj.prod hsafe)).prod (hFromStar.prod hvs)).prod
        ((hag.prod hdm).prod (hks.prod hw)))
      hn hAgHitPred
    exact ComputableInPolyTime.bool_and' hStSm
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hCyc hGoalHit) hAgHit)
  exact computableInPolyTime_congr
    (computableInPolyTime_anyRange
      (pred := fun (p : ((ℕ × ℕ) × (RawDPW × List RawDPW) × (List ℕ × List ℕ)) ×
          ((List (List Bool) × List Bool × List Bool) × (ℕ × ℕ))) (vStar : ℕ) =>
        p.2.1.2.1.getD vStar false && p.2.1.2.2.getD vStar false &&
          let fromStar := rawReachIn p.1.1.1 p.2.1.1 p.2.1.2.2 vStar
          ((List.range p.1.1.1).any fun u =>
            p.2.1.2.2.getD u false && (p.2.1.1.getD vStar []).getD u false &&
              (rawReachIn p.1.1.1 p.2.1.1 p.2.1.2.2 u).getD vStar false) &&
          ((List.range p.1.1.1).any fun w =>
            p.2.1.2.2.getD w false &&
              (p.1.2.1.1.prio.getD ((rawUnpackMixed p.1.2.2.1 w).getD 1 0) 0 == p.2.2.2) &&
              fromStar.getD w false &&
              (rawReachIn p.1.1.1 p.2.1.1 p.2.1.2.2 w).getD vStar false) &&
          ((List.range p.1.1.2).all fun i =>
            !bitAt p.2.2.1 i ||
              (List.range p.1.1.1).any fun w =>
                p.2.1.2.2.getD w false &&
                  ((p.1.2.1.2.getD i defaultRawDPW).prio.getD
                    ((rawUnpackMixed p.1.2.2.1 w).getD (i + 2) 0) 0 ==
                      2 * p.1.2.2.2.getD (i + 1) 0) &&
                  fromStar.getD w false &&
                  (rawReachIn p.1.1.1 p.2.1.1 p.2.1.2.2 w).getD vStar false))
      (((hV.prod hN).prod ((hDΥ.prod hAg).prod (hDims.prod hKs))).prod
        ((hAdj.prod (hStem.prod hSafeMask)).prod (hWMask.prod hEGoal)))
      hV hVsPred)
    fun _ => rfl

private theorem computableInPolyTime_rawCheckMask :
    ComputableInPolyTime
      (fun p : (((FinGame × RawDPW × List RawDPW) × (List (List Bool) × List ℕ × List ℕ)) ×
          ((ℕ × ℕ) × (ℕ × ℕ × ℕ))) × ℕ =>
        rawCheckMask p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2
          p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
      (encPair
        (encPair
          (encPair
            (encPair encFinGame (encPair encRawDPW (encList encRawDPW)))
            (encPair (encList encBits) (encPair (encList encUnary) (encList encUnary))))
          (encPair (encPair encUnary encUnary) (encPair encUnary (encPair encUnary encUnary))))
        encUnary)
      encBool := by
  let e1a := encPair encFinGame (encPair encRawDPW (encList encRawDPW))
  let e1b := encPair (encList encBits) (encPair (encList encUnary) (encList encUnary))
  let e1 := encPair e1a e1b
  let e2 := encPair (encPair encUnary encUnary) (encPair encUnary (encPair encUnary encUnary))
  let ePar := encPair e1 e2
  have hPar := ComputableInPolyTime.fst ePar encUnary
  have hWMask := ComputableInPolyTime.snd ePar encUnary
  have h1 := (ComputableInPolyTime.fst e1 e2).comp hPar
  have h2 := (ComputableInPolyTime.snd e1 e2).comp hPar
  have h1a := (ComputableInPolyTime.fst e1a e1b).comp h1
  have h1b := (ComputableInPolyTime.snd e1a e1b).comp h1
  have hG := (ComputableInPolyTime.fst encFinGame (encPair encRawDPW (encList encRawDPW))).comp h1a
  have hDs := (ComputableInPolyTime.snd encFinGame (encPair encRawDPW (encList encRawDPW))).comp h1a
  have hDΥ := (ComputableInPolyTime.fst encRawDPW (encList encRawDPW)).comp hDs
  have hAg := (ComputableInPolyTime.snd encRawDPW (encList encRawDPW)).comp hDs
  have hPun := (ComputableInPolyTime.fst (encList encBits)
    (encPair (encList encUnary) (encList encUnary))).comp h1b
  have hDms := (ComputableInPolyTime.snd (encList encBits)
    (encPair (encList encUnary) (encList encUnary))).comp h1b
  have hDims := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hDms
  have hThDims := (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hDms
  have hVP := (ComputableInPolyTime.fst (encPair encUnary encUnary)
    (encPair encUnary (encPair encUnary encUnary))).comp h2
  have hITM := (ComputableInPolyTime.snd (encPair encUnary encUnary)
    (encPair encUnary (encPair encUnary encUnary))).comp h2
  have hV := (ComputableInPolyTime.fst encUnary encUnary).comp hVP
  have hP := (ComputableInPolyTime.snd encUnary encUnary).comp hVP
  have hInit := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp hITM
  have hTM := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp hITM
  have hThCount := (ComputableInPolyTime.fst encUnary encUnary).comp hTM
  have hM := (ComputableInPolyTime.snd encUnary encUnary).comp hTM
  have hN := (ComputableInPolyTime.length_list encUnary).comp
    (computableInPolyTime_finGame_actionCounts.comp hG)
  -- Adjacency matrix `adj`:
  let eEdge1 := encPair (encPair encFinGame (encPair encRawDPW (encList encRawDPW)))
    (encPair (encList encBits) (encPair (encList encUnary) encUnary))
  let eEdge2 := encPair (encPair encUnary encUnary) encUnary
  have hEdgeCell : ComputableInPolyTime
      (fun q : ((((FinGame × RawDPW × List RawDPW) × (List (List Bool) × List ℕ × ℕ)) ×
          ((ℕ × ℕ) × ℕ))) × ℕ =>
        let G := q.1.1.1.1
        let DΥ := q.1.1.1.2.1
        let agentDPWs := q.1.1.1.2.2
        let punWin0 := q.1.1.2.1
        let dims := q.1.1.2.2.1
        let M := q.1.1.2.2.2
        let P := q.1.2.1.1
        let wMask := q.1.2.1.2
        let u := q.1.2.2
        let v := q.2
        (List.range P).any fun α =>
          rawSafeAction G agentDPWs punWin0 dims M wMask u α &&
            (rawProdStep G DΥ agentDPWs dims M u α == v))
      (encPair (encPair eEdge1 eEdge2) encUnary) encBool := by
    have hq1 := ComputableInPolyTime.fst (encPair eEdge1 eEdge2) encUnary
    have hv := ComputableInPolyTime.snd (encPair eEdge1 eEdge2) encUnary
    have hL := (ComputableInPolyTime.fst eEdge1 eEdge2).comp hq1
    have hR := (ComputableInPolyTime.snd eEdge1 eEdge2).comp hq1
    have hP' := (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp hR)
    have hW' := (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp hR)
    have hU' := (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp hR
    let eAP := encPair eEdge1 (encPair encUnary (encPair encUnary encUnary))
    have hAlphaPred : ComputableInPolyTime
        (fun r : (((FinGame × RawDPW × List RawDPW) × (List (List Bool) × List ℕ × ℕ)) ×
            (ℕ × ℕ × ℕ)) × ℕ =>
          rawSafeAction r.1.1.1.1 r.1.1.1.2.2 r.1.1.2.1 r.1.1.2.2.1 r.1.1.2.2.2
            r.1.2.1 r.1.2.2.1 r.2 &&
            (rawProdStep r.1.1.1.1 r.1.1.1.2.1 r.1.1.1.2.2 r.1.1.2.2.1 r.1.1.2.2.2
              r.1.2.2.1 r.2 == r.1.2.2.2))
        (encPair eAP encUnary) encBool := by
      have hr1 := ComputableInPolyTime.fst eAP encUnary
      have hα := ComputableInPolyTime.snd eAP encUnary
      have hrL := (ComputableInPolyTime.fst eEdge1
        (encPair encUnary (encPair encUnary encUnary))).comp hr1
      have hrR := (ComputableInPolyTime.snd eEdge1
        (encPair encUnary (encPair encUnary encUnary))).comp hr1
      have hrL1 := (ComputableInPolyTime.fst
        (encPair encFinGame (encPair encRawDPW (encList encRawDPW)))
        (encPair (encList encBits) (encPair (encList encUnary) encUnary))).comp hrL
      have hrL2 := (ComputableInPolyTime.snd
        (encPair encFinGame (encPair encRawDPW (encList encRawDPW)))
        (encPair (encList encBits) (encPair (encList encUnary) encUnary))).comp hrL
      have hg' := (ComputableInPolyTime.fst encFinGame
        (encPair encRawDPW (encList encRawDPW))).comp hrL1
      have hds' := (ComputableInPolyTime.snd encFinGame
        (encPair encRawDPW (encList encRawDPW))).comp hrL1
      have hag' := (ComputableInPolyTime.snd encRawDPW (encList encRawDPW)).comp hds'
      have hpun' := (ComputableInPolyTime.fst (encList encBits)
        (encPair (encList encUnary) encUnary)).comp hrL2
      have hdmM' := (ComputableInPolyTime.snd (encList encBits)
        (encPair (encList encUnary) encUnary)).comp hrL2
      have hw' := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp hrR
      have huv' := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp hrR
      have hu' := (ComputableInPolyTime.fst encUnary encUnary).comp huv'
      have hv' := (ComputableInPolyTime.snd encUnary encUnary).comp huv'
      have hSafe := computableInPolyTime_rawSafeAction.comp
        (((hg'.prod (hag'.prod hpun')).prod hdmM').prod (hw'.prod (hu'.prod hα)))
      have hStep := computableInPolyTime_rawProdStep.comp
        ((hrL1.prod hdmM').prod (hu'.prod hα))
      exact ComputableInPolyTime.bool_and' hSafe (ComputableInPolyTime.unary_beq hStep hv')
    exact computableInPolyTime_anyRange
      (pred := fun (p : ((FinGame × RawDPW × List RawDPW) × (List (List Bool) × List ℕ × ℕ)) ×
          (ℕ × ℕ × ℕ)) (α : ℕ) =>
        rawSafeAction p.1.1.1 p.1.1.2.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2.1 α &&
          (rawProdStep p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.2.1 p.1.2.2.2 p.2.2.1 α == p.2.2.2))
      (hL.prod (hW'.prod (hU'.prod hv))) hP' hAlphaPred
  let eRowPar := encPair eEdge1 (encPair encUnary (encPair encUnary encUnary))
  have hAdjRow : ComputableInPolyTime
      (fun q : (((FinGame × RawDPW × List RawDPW) × (List (List Bool) × List ℕ × ℕ)) ×
          (ℕ × ℕ × ℕ)) × ℕ =>
        (List.range q.1.2.1).map fun v =>
          (List.range q.1.2.2.1).any fun α =>
            rawSafeAction q.1.1.1.1 q.1.1.1.2.2 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2
              q.1.2.2.2 q.2 α &&
              (rawProdStep q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2 q.1.1.2.2.1 q.1.1.2.2.2
                q.2 α == v))
      (encPair eRowPar encUnary) encBits := by
    have hq1 := ComputableInPolyTime.fst eRowPar encUnary
    have hu := ComputableInPolyTime.snd eRowPar encUnary
    have hL := (ComputableInPolyTime.fst eEdge1
      (encPair encUnary (encPair encUnary encUnary))).comp hq1
    have hR := (ComputableInPolyTime.snd eEdge1
      (encPair encUnary (encPair encUnary encUnary))).comp hq1
    have hv' := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp hR
    have hpw := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp hR
    exact (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.mapWith hEdgeCell (hL.prod (hpw.prod hu))
        (ComputableInPolyTime.range.comp hv'))
  have hAdj := ComputableInPolyTime.mapWith hAdjRow
    ((h1a.prod (hPun.prod (hDims.prod hM))).prod (hV.prod (hP.prod hWMask)))
    (ComputableInPolyTime.range.comp hV)
  have hStem := computableInPolyTime_rawReachIn.comp
    ((hV.prod (hAdj.prod (computableInPolyTime_bvAll.comp hV))).prod hInit)
  let eThPar := encPair
    (encPair (encPair encUnary encUnary)
      (encPair (encPair encRawDPW (encList encRawDPW))
        (encPair (encList encUnary) (encList encUnary))))
    (encPair (encPair (encList encBits) encBits) encUnary)
  have hThPred : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (RawDPW × List RawDPW) × (List ℕ × List ℕ)) ×
          ((List (List Bool) × List Bool) × ℕ)) × ℕ =>
        rawCheckThreshold q.1.1.1.1 q.1.1.1.2 q.1.1.2.1.1 q.1.1.2.1.2
          q.1.1.2.2.1 q.1.1.2.2.2 q.1.2.1.1 q.1.2.1.2 q.1.2.2 q.2)
      (encPair eThPar encUnary) encBool := by
    have hq1 := ComputableInPolyTime.fst eThPar encUnary
    have hth := ComputableInPolyTime.snd eThPar encUnary
    have hL := (ComputableInPolyTime.fst
      (encPair (encPair encUnary encUnary)
        (encPair (encPair encRawDPW (encList encRawDPW))
          (encPair (encList encUnary) (encList encUnary))))
      (encPair (encPair (encList encBits) encBits) encUnary)).comp hq1
    have hR := (ComputableInPolyTime.snd
      (encPair (encPair encUnary encUnary)
        (encPair (encPair encRawDPW (encList encRawDPW))
          (encPair (encList encUnary) (encList encUnary))))
      (encPair (encPair (encList encBits) encBits) encUnary)).comp hq1
    have has := (ComputableInPolyTime.fst (encPair (encList encBits) encBits) encUnary).comp hR
    have hw' := (ComputableInPolyTime.snd (encPair (encList encBits) encBits) encUnary).comp hR
    exact computableInPolyTime_rawCheckThreshold.comp (hL.prod (has.prod (hw'.prod hth)))
  exact computableInPolyTime_congr
    (computableInPolyTime_anyRange
      (pred := fun (p : ((ℕ × ℕ) × (RawDPW × List RawDPW) × (List ℕ × List ℕ)) ×
          ((List (List Bool) × List Bool) × ℕ)) (thIdx : ℕ) =>
        rawCheckThreshold p.1.1.1 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2
          p.2.1.1 p.2.1.2 p.2.2 thIdx)
      (((hV.prod hN).prod ((hDΥ.prod hAg).prod (hDims.prod hThDims))).prod
        ((hAdj.prod hStem).prod hWMask))
      hThCount hThPred)
    fun _ => rfl

/-- Polynomial-time computability of the executable E-Nash decision procedure `decideENash` on
`((G, Υ), M)` with unary budget `M`. -/
theorem computableInPolyTime_decideENash :
    ComputableInPolyTime decideENash (encPair encFinGameGoal encUnary) encBool := by
  rw [encFinGameGoal_eq]
  have hInp := ComputableInPolyTime.fst (encPair encFinGame encLTLNat) encUnary
  have hM := ComputableInPolyTime.snd (encPair encFinGame encLTLNat) encUnary
  have hG := (ComputableInPolyTime.fst encFinGame encLTLNat).comp hInp
  have hΥ := (ComputableInPolyTime.snd encFinGame encLTLNat).comp hInp
  have hS := ComputableInPolyTime.unary_add'
    (computableInPolyTime_finGame_statesMinusOne.comp hG) (ComputableInPolyTime.const 1)
  have hPr := ComputableInPolyTime.unary_add'
    (computableInPolyTime_finGame_propsMinusOne.comp hG) (ComputableInPolyTime.const 1)
  have hAc := computableInPolyTime_finGame_actionCounts.comp hG
  have hN := (ComputableInPolyTime.length_list encUnary).comp hAc
  have hLab := computableInPolyTime_finGame_labelTable.comp hG
  have hGoals := computableInPolyTime_finGame_goals.comp hG
  have hP := computableInPolyTime_rawProfileCount.comp (hAc.prod hM)
  have hRΥ := computableInPolyTime_ltlToRawNBW.comp
    ((hS.prod (hPr.prod (hLab.prod hΥ))).prod hM)
  have hDΥ := computableInPolyTime_rawNBWToRawDPW.comp ((hS.prod hRΥ).prod hM)
  -- `agentNBWs`:
  let eAgN := encPair (encPair encUnary (encPair encUnary (encPair (encList encBits)
    (encList encLTLNat)))) encUnary
  have hAgNCell : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × List (List Bool) × List (LTL ℕ)) × ℕ) × ℕ =>
        ltlToRawNBW q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 (q.1.1.2.2.2.getD q.2 .top) q.1.2)
      (encPair eAgN encUnary) encRawNBW := by
    have hq1 := ComputableInPolyTime.fst eAgN encUnary
    have hi := ComputableInPolyTime.snd eAgN encUnary
    have hL := (ComputableInPolyTime.fst (encPair encUnary
      (encPair encUnary (encPair (encList encBits) (encList encLTLNat)))) encUnary).comp hq1
    have hm := (ComputableInPolyTime.snd (encPair encUnary
      (encPair encUnary (encPair (encList encBits) (encList encLTLNat)))) encUnary).comp hq1
    have hs := (ComputableInPolyTime.fst encUnary _).comp hL
    have hL2 := (ComputableInPolyTime.snd encUnary _).comp hL
    have hpr := (ComputableInPolyTime.fst encUnary _).comp hL2
    have hL3 := (ComputableInPolyTime.snd encUnary _).comp hL2
    have hlab := (ComputableInPolyTime.fst (encList encBits) (encList encLTLNat)).comp hL3
    have hgs := (ComputableInPolyTime.snd (encList encBits) (encList encLTLNat)).comp hL3
    have hphi := ComputableInPolyTime.listGetDWithInput hgs hi LTL.top
    exact computableInPolyTime_ltlToRawNBW.comp ((hs.prod (hpr.prod (hlab.prod hphi))).prod hm)
  have hAgentNBWs := ComputableInPolyTime.mapWith hAgNCell
    ((hS.prod (hPr.prod (hLab.prod hGoals))).prod hM) (ComputableInPolyTime.range.comp hN)
  -- `agentDPWs`:
  have hAgDCell : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × RawNBW => rawNBWToRawDPW q.1.1 q.2 q.1.2)
      (encPair (encPair encUnary encUnary) encRawNBW) encRawDPW := by
    have hsm := ComputableInPolyTime.fst (encPair encUnary encUnary) encRawNBW
    have hR := ComputableInPolyTime.snd (encPair encUnary encUnary) encRawNBW
    have hs := (ComputableInPolyTime.fst encUnary encUnary).comp hsm
    have hm := (ComputableInPolyTime.snd encUnary encUnary).comp hsm
    exact computableInPolyTime_rawNBWToRawDPW.comp ((hs.prod hR).prod hm)
  have hAgentDPWs := ComputableInPolyTime.mapWith hAgDCell (hS.prod hM) hAgentNBWs
  -- `punWin0`:
  let ePunP := encPair (encPair encFinGame (encList encRawDPW)) encUnary
  have hPunCell : ComputableInPolyTime
      (fun q : ((FinGame × List RawDPW) × ℕ) × ℕ =>
        solveParityGameRaw
          (buildRawPunGame q.1.1.1 (q.1.1.2.getD q.2 defaultRawDPW) q.2 q.1.2) q.1.2)
      (encPair ePunP encUnary) encBits := by
    have hq1 := ComputableInPolyTime.fst ePunP encUnary
    have hi := ComputableInPolyTime.snd ePunP encUnary
    have hGD := (ComputableInPolyTime.fst (encPair encFinGame (encList encRawDPW))
      encUnary).comp hq1
    have hm := (ComputableInPolyTime.snd (encPair encFinGame (encList encRawDPW))
      encUnary).comp hq1
    have hg := (ComputableInPolyTime.fst encFinGame (encList encRawDPW)).comp hGD
    have hag := (ComputableInPolyTime.snd encFinGame (encList encRawDPW)).comp hGD
    have hDi := ComputableInPolyTime.listGetDWithInput hag hi defaultRawDPW
    have hPG := computableInPolyTime_buildRawPunGame.comp (((hg.prod hDi).prod hi).prod hm)
    exact computableInPolyTime_solveParityGameRaw.comp (hPG.prod hm)
  have hPunWin0 := ComputableInPolyTime.mapWith hPunCell ((hG.prod hAgentDPWs).prod hM)
    (ComputableInPolyTime.range.comp hN)
  -- `dims`, `V`, `initIdx`, `thDims`, `thCount`:
  have hDims := (ComputableInPolyTime.cons encUnary).comp
    (hS.prod ((ComputableInPolyTime.cons encUnary).comp
      ((computableInPolyTime_rawDPW_numStates.comp hDΥ).prod
        ((ComputableInPolyTime.map computableInPolyTime_rawDPW_numStates).comp hAgentDPWs))))
  have hV := computableInPolyTime_rawProdList.comp (hDims.prod hM)
  have hInitDigits := (ComputableInPolyTime.cons encUnary).comp
    ((ComputableInPolyTime.const 0).prod ((ComputableInPolyTime.cons encUnary).comp
      ((computableInPolyTime_rawDPW_init.comp hDΥ).prod
        ((ComputableInPolyTime.map computableInPolyTime_rawDPW_init).comp hAgentDPWs))))
  have hInitIdx := computableInPolyTime_rawPackMixed.comp ((hDims.prod hInitDigits).prod hM)
  have hNBWNumSucc : ComputableInPolyTime (fun R : RawNBW => R.numStates + 1)
      encRawNBW encUnary :=
    ComputableInPolyTime.unary_add' computableInPolyTime_rawNBW_numStates
      (ComputableInPolyTime.const 1)
  have hThDims := (ComputableInPolyTime.cons encUnary).comp
    ((hNBWNumSucc.comp hRΥ).prod ((ComputableInPolyTime.map hNBWNumSucc).comp hAgentNBWs))
  have hThCount := computableInPolyTime_rawProdList.comp (hThDims.prod hM)
  have hPow2N := computableInPolyTime_pow2Bounded.comp (hN.prod hM)
  exact computableInPolyTime_congr
    (computableInPolyTime_anyRange
      (pred := fun (p : ((FinGame × RawDPW × List RawDPW) ×
          (List (List Bool) × List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ × ℕ))) (wMask : ℕ) =>
        rawCheckMask p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2
          p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2 wMask)
      (((hG.prod (hDΥ.prod hAgentDPWs)).prod (hPunWin0.prod (hDims.prod hThDims))).prod
        ((hV.prod hP).prod (hInitIdx.prod (hThCount.prod hM))))
      hPow2N computableInPolyTime_rawCheckMask)
    fun _ => rfl

/-! ### `2EXPTIME` Membership and `2EXPTIME`-Completeness (Theorems 1 & 2) -/

/-- `E-Nash` (`NE_Υ(𝒢⁰) ≠ ∅`) is decidable in `2EXPTIME`. -/
theorem eNashProblem_mem_TwoEXP : ENashProblem ∈ TwoEXP encFinGameGoal := by
  have hEq : ENashProblem =
      { p : FinGame × LTL ℕ |
        decideENash (p, 2 ^ (2 ^ enashDoubleLogBound p.1 p.2)) = true } := by
    ext ⟨G, Υ⟩
    change (G, Υ) ∈ ENashProblem ↔
      decideENash ((G, Υ), 2 ^ (2 ^ enashDoubleLogBound G Υ)) = true
    rw [decideENash_eq_true_iff, eNashProblem_iff_hasENashLasso]
  rw [hEq]
  exact setOf_mem_TwoEXP_of_computableInPolyTime_doublePad
    computableInPolyTime_enashDoubleLogBound computableInPolyTime_decideENash

/-- Cost-free Nash equilibrium existence (`NE(𝒢⁰) ≠ ∅`) is decidable in `2EXPTIME`. -/
theorem neExistence_mem_TwoEXP : NEExistenceProblem ∈ TwoEXP encFinGame :=
  polyTimeReducible_mem_TwoEXP polyTimeReducible_neExistence_eNash eNashProblem_mem_TwoEXP

/-- `E-Nash Implementation` (`ENI(𝒢, Υ) ≠ ∅`) is decidable in `2EXPTIME`. -/
theorem eNashImpl_mem_TwoEXP : ENashImplProblem ∈ TwoEXP encFinGameGoal := by
  rw [eNashImpl_eq_eNash]
  exact eNashProblem_mem_TwoEXP

/-- Static `E-Nash Implementation` (`StaticENI(𝒢, Υ) ≠ ∅`) is decidable in `2EXPTIME`. -/
theorem staticENashImpl_mem_TwoEXP : StaticENashImplProblem ∈ TwoEXP encFinGameGoal := by
  rw [staticENashImpl_eq_eNash]
  exact eNashProblem_mem_TwoEXP

/-- **Theorem 1** (`thm:ne`, `main.tex:343-346`): deciding whether `NE(𝒢⁰) ≠ ∅` for a finite
concurrent game `𝒢` with LTL goals is `2EXPTIME`-complete. -/
theorem neExistence_twoExpComplete :
    TwoEXPComplete encFinGame NEExistenceProblem :=
  twoEXPComplete_iff.mpr ⟨neExistence_mem_TwoEXP, neExistence_twoExpHard⟩

/-- Deciding the `E-Nash` problem (`NE_Υ(𝒢⁰) ≠ ∅`) is `2EXPTIME`-complete. -/
theorem eNash_twoExpComplete :
    TwoEXPComplete encFinGameGoal ENashProblem :=
  twoEXPComplete_iff.mpr ⟨eNashProblem_mem_TwoEXP, eNash_twoExpHard⟩

/-- **Theorem 2** (`thm:e-nashcomplexity`, `main.tex:398-406`): `E-Nash Implementation` is
`2EXPTIME`-complete. -/
theorem eNashImpl_twoExpComplete :
    TwoEXPComplete encFinGameGoal ENashImplProblem :=
  twoEXPComplete_iff.mpr ⟨eNashImpl_mem_TwoEXP, eNashImpl_twoExpHard⟩

/-- **Theorem 2 (static restriction)** (`thm:e-nashcomplexity`, `main.tex:398-406`):
`E-Nash Implementation` remains `2EXPTIME`-complete when restricted to static taxation schemes. -/
theorem staticENashImpl_twoExpComplete :
    TwoEXPComplete encFinGameGoal StaticENashImplProblem :=
  twoEXPComplete_iff.mpr ⟨staticENashImpl_mem_TwoEXP, staticENashImpl_twoExpHard⟩

end

end Papers.arxiv_2307_05076
