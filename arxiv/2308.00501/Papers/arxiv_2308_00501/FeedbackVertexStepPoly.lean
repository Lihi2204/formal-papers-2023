module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.FeedbackVertexStep

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Polynomial-Time Step Certificate for Algorithm 1 (`FeedbackVertexStepPoly`)

This module proves that `fvnBranchSetRList` and `fvnStep` from `FeedbackVertexStep.lean` are
computable in polynomial time (`ComputableInPolyTime`).

## Main definitions

* `Papers.«arxiv-2308.00501».encFVNParam`: binary/unary encoding of the Algorithm 1 step parameters.
* `Papers.«arxiv-2308.00501».encFVNState`: encoding of `FVNState`.

## Main results

* `Papers.«arxiv-2308.00501».computableInPolyTime_fvnBranchSetRList`: `fvnBranchSetRList` runs in
  polynomial time.
* `Papers.«arxiv-2308.00501».computableInPolyTime_fvnStep`: `fvnStep` runs in polynomial time.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-- Polynomial-time equality on `ℕ × ℕ` encoded with `encNat`. -/
private theorem computableInPolyTime_fvn_nat_beq :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 == p.2) (encPair encNat encNat) encBool :=
  ComputableInPolyTime.beq (fst encNat encNat) (snd encNat encNat)

/-- Polynomial-time membership test `q.1.any (· == q.2)` on `List ℕ × ℕ`. -/
private theorem computableInPolyTime_fvn_list_any_beq :
    ComputableInPolyTime (fun q : List ℕ × ℕ => q.1.any (· == q.2))
      (encPair (encList encNat) encNat) encBool :=
  (anyWith (encA := encNat) (encP := encNat)
    (ComputableInPolyTime.beq (snd encNat encNat) (fst encNat encNat))
    (snd (encList encNat) encNat) (fst (encList encNat) encNat)).of_enc_eq fun _ => rfl

/-- `fvnBranchSetRList` is computable in polynomial time. -/
theorem computableInPolyTime_fvnBranchSetRList :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => fvnBranchSetRList p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
  let encGL := encPair encGraph (encList encNat)
  let encIn := encPair encGL (encList encNat)
  have hG : ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => p.1.1) encIn encGraph :=
    (fst encGraph (encList encNat)).comp (fst encGL (encList encNat))
  have hdv : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × List ℕ => p.1.1.distinctVertices) encIn (encList encNat) :=
    ((by fun_prop : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat)).comp hG)
  have htest : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × List ℕ) × ℕ =>
        !q.1.1.2.any (· == q.2) &&
        decide (3 ≤ (q.1.1.1.distinctVertices.filter (fun u =>
          !q.1.1.2.any (· == u) && (u == q.2 || q.1.1.1.adjBool q.2 u) &&
          q.1.2.any (· == u))).length))
      (encPair encIn encNat) encBool := by
    let encQ := encPair encIn encNat
    have hqP := fst encIn encNat
    have hqG := hG.comp hqP
    have hqD := ((snd encGraph (encList encNat)).comp (fst encGL (encList encNat))).comp hqP
    have hqS := (snd encGL (encList encNat)).comp hqP
    have hqV := snd encIn encNat
    have hqDv := hdv.comp hqP
    have hnotDv := bool_not.comp (computableInPolyTime_fvn_list_any_beq.comp (hqD.prod hqV))
    have hinnerTest : ComputableInPolyTime
        (fun r : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
          !r.1.1.1.2.any (· == r.2) && (r.2 == r.1.2 || r.1.1.1.1.adjBool r.1.2 r.2) &&
          r.1.1.2.any (· == r.2))
        (encPair encQ encNat) encBool := by
      have hrQ := fst encQ encNat
      have hrG := hqG.comp hrQ
      have hrD := hqD.comp hrQ
      have hrS := hqS.comp hrQ
      have hrV := hqV.comp hrQ
      have hrU := snd encQ encNat
      have hnotDu := bool_not.comp (computableInPolyTime_fvn_list_any_beq.comp (hrD.prod hrU))
      have heqUV := computableInPolyTime_fvn_nat_beq.comp (hrU.prod hrV)
      have hadj := (by fun_prop :
        ComputableInPolyTime (fun t : Graph × ℕ × ℕ => t.1.adjBool t.2.1 t.2.2)
          (encPair encGraph (encPair encNat encNat)) encBool).comp (hrG.prod (hrV.prod hrU))
      have hinS := computableInPolyTime_fvn_list_any_beq.comp (hrS.prod hrU)
      exact (bool_and.comp ((bool_and.comp (hnotDu.prod (bool_or.comp (heqUV.prod hadj)))).prod
        hinS)).of_enc_eq fun _ => rfl
    have hinner := filterWith (encA := encNat) (encP := encQ) hinnerTest id' hqDv
    have hge3 := unary_le.comp
      ((const (encOut := encUnary) 3).prod ((length_list encNat).comp hinner))
    exact (bool_and.comp (hnotDv.prod hge3)).of_enc_eq fun _ => rfl
  exact (filterWith (encA := encNat) (encP := encIn) htest id' hdv).of_enc_eq fun p => by
    rw [fvnBranchSetRList_eq]

/-- Encoding for `((G, D, i, j), (k, pow3k, scanLim, vcLim))`. -/
abbrev encFVNParam :
    ((Graph × List ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ↪ List Bool :=
  encPair
    (encPair encGraph (encPair (encList encNat) (encPair encUnary encUnary)))
    (encPair encUnary (encPair encNat (encPair encNat encNat)))

/-- Encoding for `FVNState`. -/
abbrev encFVNState : FVNState ↪ List Bool :=
  encPair
    (encPair encNat (encPair encUnary encNat))
    (encPair
      (encPair (encPair encUnary (encPair encNat (encList encNat)))
        (encPair (encList encNat) encBool))
      (encPair (encList encNat)
        (encPair (encPair (encList encNat) (encPair encNat (encPair encBool encBool))) encBool)))

/-- Encoded length decomposition for `encFVNParam`. -/
theorem length_encFVNParam (p : (Graph × List ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) :
    (encFVNParam p).length =
      2 * (2 * (encGraph p.1.1).length + 1 +
          (2 * (encList encNat p.1.2.1).length + 1 +
            (2 * (encUnary p.1.2.2.1).length + 1 + (encUnary p.1.2.2.2).length))) + 1 +
      (2 * (encUnary p.2.1).length + 1 +
          (2 * (encNat p.2.2.1).length + 1 +
            (2 * (encNat p.2.2.2.1).length + 1 + (encNat p.2.2.2.2).length))) := by
  simp only [encFVNParam, length_encPair]

/-- Encoded length decomposition for `encFVNState`. -/
theorem length_encFVNState (st : FVNState) :
    (encFVNState st).length =
      2 * (2 * (encNat st.1.1).length + 1 +
          (2 * (encUnary st.1.2.1).length + 1 + (encNat st.1.2.2).length)) + 1 +
      (2 * (2 * (2 * (encUnary st.2.1.1.1).length + 1 +
            (2 * (encNat st.2.1.1.2.1).length + 1 + (encList encNat st.2.1.1.2.2).length)) + 1 +
          (2 * (encList encNat st.2.1.2.1).length + 1 + (encBool st.2.1.2.2).length)) + 1 +
        (2 * (encList encNat st.2.2.1).length + 1 +
          (2 * (2 * (encList encNat st.2.2.2.1.1).length + 1 +
            (2 * (encNat st.2.2.2.1.2.1).length + 1 +
              (2 * (encBool st.2.2.2.1.2.2.1).length + 1 +
                (encBool st.2.2.2.1.2.2.2).length))) + 1 +
            (encBool st.2.2.2.2).length))) := by
  simp only [encFVNState, length_encPair]

private abbrev FVNParam := (Graph × List ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)
private abbrev encFVNIn := encPair encFVNParam encFVNState
private abbrev encFVNScan := encPair encUnary (encPair encNat (encList encNat))
private abbrev encFVNVC := encPair (encList encNat) (encPair encNat (encPair encBool encBool))
private abbrev encP1 := encPair encGraph (encPair (encList encNat) (encPair encUnary encUnary))
private abbrev encP2 := encPair encUnary (encPair encNat (encPair encNat encNat))
private abbrev encS1 := encPair encNat (encPair encUnary encNat)
private abbrev encS21 := encPair encFVNScan (encPair (encList encNat) encBool)
private abbrev encS22 := encPair (encList encNat) (encPair encFVNVC encBool)

private abbrev FVNIn := ((Graph × List ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × FVNState

private def fvnInD' (p : FVNIn) : List ℕ :=
  subsetByMask p.1.1.2.1 (p.2.1.1 / p.1.2.2.1)

private def fvnInG1 (p : FVNIn) : Graph :=
  deleteVerts p.1.1.1 (fvnInD' p)

private def fvnInD1 (p : FVNIn) : List ℕ :=
  p.1.1.2.1.filter (fun v => !(fvnInD' p).any (· == v))

private def fvnInG2 (p : FVNIn) : Graph :=
  deleteVerts (fvnInG1 p) p.2.2.1.2.1

private def fvnInK2 (p : FVNIn) : ℕ :=
  p.1.2.1 - (fvnInD' p).length - p.2.2.1.2.1.length

private theorem computableInPolyTime_fvnInD' :
    ComputableInPolyTime fvnInD' encFVNIn (encList encNat) := by
  have hP := fst encFVNParam encFVNState
  have hS := snd encFVNParam encFVNState
  have hD := (fst (encList encNat) (encPair encUnary encUnary)).comp
    ((snd encGraph (encPair (encList encNat) (encPair encUnary encUnary))).comp
      ((fst encP1 encP2).comp hP))
  have hpow3k := (fst encNat (encPair encNat encNat)).comp
    ((snd encUnary (encPair encNat (encPair encNat encNat))).comp
      ((snd encP1 encP2).comp hP))
  have hpair := (fst encNat (encPair encUnary encNat)).comp
    ((fst encS1 (encPair encS21 encS22)).comp hS)
  exact (computableInPolyTime_subsetByMask.comp
    (hD.prod (binary_div.comp (hpair.prod hpow3k)))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_fvnInG1 :
    ComputableInPolyTime fvnInG1 encFVNIn encGraph := by
  have hG := (fst encGraph (encPair (encList encNat) (encPair encUnary encUnary))).comp
    ((fst encP1 encP2).comp (fst encFVNParam encFVNState))
  exact (computableInPolyTime_deleteVerts.comp (hG.prod computableInPolyTime_fvnInD')).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_fvnInD1 :
    ComputableInPolyTime fvnInD1 encFVNIn (encList encNat) := by
  have hD := (fst (encList encNat) (encPair encUnary encUnary)).comp
    ((snd encGraph (encPair (encList encNat) (encPair encUnary encUnary))).comp
      ((fst encP1 encP2).comp (fst encFVNParam encFVNState)))
  have hnotInL : ComputableInPolyTime (fun q : List ℕ × ℕ => !q.1.any (· == q.2))
      (encPair (encList encNat) encNat) encBool :=
    (bool_not.comp computableInPolyTime_fvn_list_any_beq).of_enc_eq fun _ => rfl
  exact (filterWith (encA := encNat) (encP := encList encNat)
    hnotInL computableInPolyTime_fvnInD' hD).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_fvnInG2 :
    ComputableInPolyTime fvnInG2 encFVNIn encGraph := by
  have hR' := (fst (encList encNat) encBool).comp
    ((snd encFVNScan (encPair (encList encNat) encBool)).comp
      ((fst encS21 encS22).comp
        ((snd encS1 (encPair encS21 encS22)).comp (snd encFVNParam encFVNState))))
  exact (computableInPolyTime_deleteVerts.comp (computableInPolyTime_fvnInG1.prod hR')).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_fvnInK2 :
    ComputableInPolyTime fvnInK2 encFVNIn encUnary := by
  have hk := (fst encUnary (encPair encNat (encPair encNat encNat))).comp
    ((snd encP1 encP2).comp (fst encFVNParam encFVNState))
  have hR' := (fst (encList encNat) encBool).comp
    ((snd encFVNScan (encPair (encList encNat) encBool)).comp
      ((fst encS21 encS22).comp
        ((snd encS1 (encPair encS21 encS22)).comp (snd encFVNParam encFVNState))))
  have hk₁ := unary_sub.comp (hk.prod ((length_list encNat).comp computableInPolyTime_fvnInD'))
  exact (unary_sub.comp (hk₁.prod ((length_list encNat).comp hR'))).of_enc_eq fun _ => rfl

private def fvnStepPhase0 (p : FVNIn) : FVNState :=
  let i := p.1.1.2.2.1; let j := p.1.1.2.2.2
  let k := p.1.2.1; let pow3k := p.1.2.2.1; let scanLim := p.1.2.2.2.1
  let st := p.2
  let pairIdx := st.1.1; let tick := st.1.2.2
  let sc := st.2.1.1; let R' := st.2.1.2.1; let active := st.2.1.2.2
  let vcX := st.2.2.1; let vcSt := st.2.2.2.1; let ans := st.2.2.2.2
  let D' := fvnInD' p; let G₁ := fvnInG1 p; let D₁ := fvnInD1 p
  if tick < scanLim then
    let sc' := if D'.length ≤ k then
      let ord₁ := degenOrder G₁
      paddedScanStep G₁ ord₁ (degenBound G₁ ord₁) (smallerSideUnionStep i j) sc
    else sc
    ((pairIdx, 0, tick + 1), (sc', (R', active)), (vcX, vcSt, ans))
  else
    if D'.length ≤ k then
      let k₁ := k - D'.length
      let R := fvnBranchSetRList G₁ D₁ sc.2.2
      let R'new := subsetByMask R (pairIdx % pow3k)
      if R.length ≤ 3 * k₁ && R'new.length ≤ k₁ then
        ((pairIdx, 1, 0), ((0, 0, []), (R'new, true)), (vcX, vcSt, ans))
      else
        ((pairIdx, 1, 0), ((0, 0, []), ([], false)), (vcX, vcSt, ans))
    else
      ((pairIdx, 1, 0), ((0, 0, []), ([], false)), (vcX, vcSt, ans))

private def fvnStepPhase1Tick (p : FVNIn) : FVNState :=
  let i := p.1.1.2.2.1; let j := p.1.1.2.2.2
  let st := p.2
  let pairIdx := st.1.1; let tick := st.1.2.2
  let sc := st.2.1.1; let R' := st.2.1.2.1; let active := st.2.1.2.2
  let vcX := st.2.2.1; let vcSt := st.2.2.2.1; let ans := st.2.2.2.2
  let sc' := if active then
    let G₂ := fvnInG2 p
    let ord₂ := degenOrder G₂
    paddedScanStep G₂ ord₂ (degenBound G₂ ord₂) (smallerSideUnionStep i j) sc
  else sc
  ((pairIdx, 1, tick + 1), (sc', (R', active)), (vcX, vcSt, ans))

private def fvnStepPhase1Done (p : FVNIn) : FVNState :=
  let st := p.2
  let pairIdx := st.1.1
  let sc := st.2.1.1; let R' := st.2.1.2.1; let active := st.2.1.2.2
  let ans := st.2.2.2.2
  let D₁ := fvnInD1 p
  if active then
    let G₂ := fvnInG2 p
    let k₂ := fvnInK2 p
    let Q₂ := G₂.distinctVertices.filter (fun v => !D₁.any (· == v) && sc.2.2.any (· == v))
    if Q₂.length ≤ 2 * k₂ then
      let X := D₁ ++ Q₂
      if X.length ≤ k₂ then
        ((pairIdx, 2, 0), ((0, 0, []), (R', active)), ([], ([], 0, true, false), true))
      else
        ((pairIdx, 2, 0), ((0, 0, []), (R', active)),
          (X, (List.replicate k₂ 0, 0, true, false), ans))
    else
      ((pairIdx, 2, 0), ((0, 0, []), (R', active)), ([], ([], 0, true, false), ans))
  else
    ((pairIdx, 2, 0), ((0, 0, []), (R', active)), ([], ([], 0, true, false), ans))

private def fvnStepPhase1 (p : FVNIn) : FVNState :=
  if p.2.1.2.2 < p.1.2.2.2.1 then fvnStepPhase1Tick p else fvnStepPhase1Done p

private def fvnStepPhase2Tick (p : FVNIn) : FVNState :=
  let i := p.1.1.2.2.1; let j := p.1.1.2.2.2
  let st := p.2
  let pairIdx := st.1.1; let tick := st.1.2.2
  let sc := st.2.1.1; let R' := st.2.1.2.1; let active := st.2.1.2.2
  let vcX := st.2.2.1; let vcSt := st.2.2.2.1; let ans := st.2.2.2.2
  let G₂ := fvnInG2 p
  let k₂ := fvnInK2 p
  let vcSt' := if k₂ < vcX.length then
    vcStep (restrictToVC G₂ vcX) vcX i j (1 + vcX.length + 2 ^ vcX.length) (2 ^ vcX.length) vcSt
  else vcSt
  ((pairIdx, 2, tick + 1), (sc, (R', active)), (vcX, vcSt', ans))

private def fvnStepPhase2Done (p : FVNIn) : FVNState :=
  let st := p.2
  ((st.1.1 + 1, 0, 0), ((0, 0, []), ([], false)),
    ([], ([], 0, true, false), st.2.2.2.2 || st.2.2.2.1.2.2.2))

private def fvnStepPhase2 (p : FVNIn) : FVNState :=
  if p.2.1.2.2 < p.1.2.2.2.2 then fvnStepPhase2Tick p else fvnStepPhase2Done p

/-- `paddedScanStep` specialized to `smallerSideUnionStep` is computable in polynomial time. -/
private theorem computableInPolyTime_paddedScanStep_smallerSideUnion :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (Graph × List ℕ × ℕ)) × (ℕ × ℕ × List ℕ) =>
        paddedScanStep q.1.2.1 q.1.2.2.1 q.1.2.2.2
          (smallerSideUnionStep q.1.1.1 q.1.1.2) q.2)
      (encPair (encPair (encPair encUnary encUnary)
        (encPair encGraph (encPair (encList encNat) encUnary))) encFVNScan)
      encFVNScan :=
  computableInPolyTime_paddedScanStep
    (f := fun q : ℕ × ℕ => smallerSideUnionStep q.1 q.2)
    computableInPolyTime_smallerSideUnionStep

/-- State projection helpers for `encFVNIn` phase transitions. -/
private lemma fvnIn_S1 :
    ComputableInPolyTime (fun p : FVNParam × FVNState => p.2.1) encFVNIn encS1 :=
  (fst encS1 (encPair encS21 encS22)).comp (snd encFVNParam encFVNState)

private lemma fvnIn_S21 :
    ComputableInPolyTime (fun p : FVNParam × FVNState => p.2.2.1) encFVNIn encS21 :=
  (fst encS21 encS22).comp
    ((snd encS1 (encPair encS21 encS22)).comp (snd encFVNParam encFVNState))

private lemma fvnIn_S22 :
    ComputableInPolyTime (fun p : FVNParam × FVNState => p.2.2.2) encFVNIn encS22 :=
  (snd encS21 encS22).comp
    ((snd encS1 (encPair encS21 encS22)).comp (snd encFVNParam encFVNState))

private lemma fvnIn_pair :
    ComputableInPolyTime (fun p : FVNParam × FVNState => p.2.1.1) encFVNIn encNat :=
  (fst encNat (encPair encUnary encNat)).comp fvnIn_S1

private lemma fvnIn_tick :
    ComputableInPolyTime (fun p : FVNParam × FVNState => p.2.1.2.2) encFVNIn encNat :=
  (snd encUnary encNat).comp ((snd encNat (encPair encUnary encNat)).comp fvnIn_S1)

private lemma fvnIn_sc :
    ComputableInPolyTime (fun p : FVNParam × FVNState => p.2.2.1.1) encFVNIn encFVNScan :=
  (fst encFVNScan (encPair (encList encNat) encBool)).comp fvnIn_S21

private lemma fvnIn_R' :
    ComputableInPolyTime (fun p : FVNParam × FVNState => p.2.2.1.2.1) encFVNIn (encList encNat) :=
  (fst (encList encNat) encBool).comp
    ((snd encFVNScan (encPair (encList encNat) encBool)).comp fvnIn_S21)

private lemma fvnIn_act :
    ComputableInPolyTime (fun p : FVNParam × FVNState => p.2.2.1.2.2) encFVNIn encBool :=
  (snd (encList encNat) encBool).comp
    ((snd encFVNScan (encPair (encList encNat) encBool)).comp fvnIn_S21)

private lemma fvnIn_vcX :
    ComputableInPolyTime (fun p : FVNParam × FVNState => p.2.2.2.1) encFVNIn (encList encNat) :=
  (fst (encList encNat) (encPair encFVNVC encBool)).comp fvnIn_S22

private lemma fvnIn_vcSt :
    ComputableInPolyTime (fun p : FVNParam × FVNState => p.2.2.2.2.1) encFVNIn encFVNVC :=
  (fst encFVNVC encBool).comp ((snd (encList encNat) (encPair encFVNVC encBool)).comp fvnIn_S22)

private lemma fvnIn_ans :
    ComputableInPolyTime (fun p : FVNParam × FVNState => p.2.2.2.2.2) encFVNIn encBool :=
  (snd encFVNVC encBool).comp ((snd (encList encNat) (encPair encFVNVC encBool)).comp fvnIn_S22)

/-- Phase 0 transition of `fvnStep` is computable in polynomial time. -/
private theorem computableInPolyTime_fvnStep_phase0 :
    ComputableInPolyTime fvnStepPhase0 encFVNIn encFVNState := by
  have hP := fst encFVNParam encFVNState
  have hP1 := (fst encP1 encP2).comp hP
  have hP2 := (snd encP1 encP2).comp hP
  have hi := (fst encUnary encUnary).comp ((snd (encList encNat) (encPair encUnary encUnary)).comp
    ((snd encGraph (encPair (encList encNat) (encPair encUnary encUnary))).comp hP1))
  have hj := (snd encUnary encUnary).comp ((snd (encList encNat) (encPair encUnary encUnary)).comp
    ((snd encGraph (encPair (encList encNat) (encPair encUnary encUnary))).comp hP1))
  have hk := (fst encUnary (encPair encNat (encPair encNat encNat))).comp hP2
  have hpow3k := (fst encNat (encPair encNat encNat)).comp
    ((snd encUnary (encPair encNat (encPair encNat encNat))).comp hP2)
  have hscanLim := (fst encNat encNat).comp ((snd encNat (encPair encNat encNat)).comp
    ((snd encUnary (encPair encNat (encPair encNat encNat))).comp hP2))
  have hmaskR := binary_mod.comp (fvnIn_pair.prod hpow3k)
  have hD' := computableInPolyTime_fvnInD'
  have hG₁ := computableInPolyTime_fvnInG1
  have hD₁ := computableInPolyTime_fvnInD1
  have hD'len := (length_list encNat).comp hD'
  have hD'le := unary_le.comp (hD'len.prod hk)
  have hk₁ := unary_sub.comp (hk.prod hD'len)
  have hsc0 := const (encIn := encFVNIn) (encOut := encFVNScan) (0, 0, [])
  have htick1 := binary_add.comp (fvnIn_tick.prod (const (encOut := encNat) 1))
  have hord₁ := computableInPolyTime_degenOrder.comp hG₁
  have hd₁ := computableInPolyTime_degenBound.comp (hG₁.prod hord₁)
  have hsc₁ := computableInPolyTime_paddedScanStep_smallerSideUnion.comp
    (((hi.prod hj).prod (hG₁.prod (hord₁.prod hd₁))).prod fvnIn_sc)
  have hsc₁' := ComputableInPolyTime.ite hD'le hsc₁ fvnIn_sc
  have hp0a := (fvnIn_pair.prod ((const (encOut := encUnary) 0).prod htick1)).prod
    ((hsc₁'.prod (fvnIn_R'.prod fvnIn_act)).prod (fvnIn_vcX.prod (fvnIn_vcSt.prod fvnIn_ans)))
  have hscAcc := (snd encNat (encList encNat)).comp
    ((snd encUnary (encPair encNat (encList encNat))).comp fvnIn_sc)
  have hR := computableInPolyTime_fvnBranchSetRList.comp ((hG₁.prod hD₁).prod hscAcc)
  have hRnew := computableInPolyTime_subsetByMask.comp (hR.prod hmaskR)
  have hRcond := bool_and.comp
    ((unary_le.comp (((length_list encNat).comp hR).prod
      (unary_mul.comp ((const (encOut := encUnary) 3).prod hk₁)))).prod
     (unary_le.comp (((length_list encNat).comp hRnew).prod hk₁)))
  have hp0b_yes :=
    (fvnIn_pair.prod ((const (encOut := encUnary) 1).prod (const (encOut := encNat) 0))).prod
      ((hsc0.prod (hRnew.prod (const (encOut := encBool) true))).prod
        (fvnIn_vcX.prod (fvnIn_vcSt.prod fvnIn_ans)))
  have hp0b_no :=
    (fvnIn_pair.prod ((const (encOut := encUnary) 1).prod (const (encOut := encNat) 0))).prod
      ((hsc0.prod ((const (encOut := encList encNat) []).prod
        (const (encOut := encBool) false))).prod
        (fvnIn_vcX.prod (fvnIn_vcSt.prod fvnIn_ans)))
  have hp0b := ComputableInPolyTime.ite hD'le
    (ComputableInPolyTime.ite hRcond hp0b_yes hp0b_no) hp0b_no
  exact (ComputableInPolyTime.ite (binary_lt.comp (fvnIn_tick.prod hscanLim)) hp0a hp0b).of_enc_eq
    fun p => by
      dsimp only [Function.comp_apply, fvnStepPhase0, fvnInD', fvnInG1, fvnInD1]
      simp only [decide_eq_true_eq]
      rfl

/-- Phase 1 tick sub-transition of `fvnStep` is computable in polynomial time. -/
private theorem computableInPolyTime_fvnStep_phase1Tick :
    ComputableInPolyTime fvnStepPhase1Tick encFVNIn encFVNState := by
  have hP1 := (fst encP1 encP2).comp (fst encFVNParam encFVNState)
  have hi := (fst encUnary encUnary).comp ((snd (encList encNat) (encPair encUnary encUnary)).comp
    ((snd encGraph (encPair (encList encNat) (encPair encUnary encUnary))).comp hP1))
  have hj := (snd encUnary encUnary).comp ((snd (encList encNat) (encPair encUnary encUnary)).comp
    ((snd encGraph (encPair (encList encNat) (encPair encUnary encUnary))).comp hP1))
  have hG₂ := computableInPolyTime_fvnInG2
  have hord₂ := computableInPolyTime_degenOrder.comp hG₂
  have hd₂ := computableInPolyTime_degenBound.comp (hG₂.prod hord₂)
  have hsc₂ := computableInPolyTime_paddedScanStep_smallerSideUnion.comp
    (((hi.prod hj).prod (hG₂.prod (hord₂.prod hd₂))).prod fvnIn_sc)
  have hsc₂' := ComputableInPolyTime.ite fvnIn_act hsc₂ fvnIn_sc
  have htick1 := binary_add.comp (fvnIn_tick.prod (const (encOut := encNat) 1))
  exact ((fvnIn_pair.prod ((const (encOut := encUnary) 1).prod htick1)).prod
    ((hsc₂'.prod (fvnIn_R'.prod fvnIn_act)).prod
      (fvnIn_vcX.prod (fvnIn_vcSt.prod fvnIn_ans)))).of_enc_eq fun _ => rfl

/-- Phase 1 completion sub-transition of `fvnStep` is computable in polynomial time. -/
private theorem computableInPolyTime_fvnStep_phase1Done :
    ComputableInPolyTime fvnStepPhase1Done encFVNIn encFVNState := by
  have hD₁ := computableInPolyTime_fvnInD1
  have hG₂ := computableInPolyTime_fvnInG2
  have hk₂ := computableInPolyTime_fvnInK2
  have hsc0 := const (encIn := encFVNIn) (encOut := encFVNScan) (0, 0, [])
  have hvc0 := const (encIn := encFVNIn) (encOut := encFVNVC) ([], 0, true, false)
  have hscAcc := (snd encNat (encList encNat)).comp
    ((snd encUnary (encPair encNat (encList encNat))).comp fvnIn_sc)
  have hdv₂ := ((by fun_prop :
    ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat)).comp hG₂)
  have hQtest : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ℕ => !q.1.1.any (· == q.2) && q.1.2.any (· == q.2))
      (encPair (encPair (encList encNat) (encList encNat)) encNat) encBool := by
    let encLL := encPair (encList encNat) (encList encNat)
    have hqD := (fst (encList encNat) (encList encNat)).comp (fst encLL encNat)
    have hqS := (snd (encList encNat) (encList encNat)).comp (fst encLL encNat)
    have hqV := snd encLL encNat
    have h1 := bool_not.comp (computableInPolyTime_fvn_list_any_beq.comp (hqD.prod hqV))
    have h2 := computableInPolyTime_fvn_list_any_beq.comp (hqS.prod hqV)
    exact (bool_and.comp (h1.prod h2)).of_enc_eq fun _ => rfl
  have hQ₂ := filterWith (encA := encNat) (encP := encPair (encList encNat) (encList encNat))
    hQtest (hD₁.prod hscAcc) hdv₂
  have hQok := unary_le.comp (((length_list encNat).comp hQ₂).prod
    (unary_mul.comp ((const (encOut := encUnary) 2).prod hk₂)))
  have hX := (listAppend encNat).comp (hD₁.prod hQ₂)
  have hXle := unary_le.comp (((length_list encNat).comp hX).prod hk₂)
  have hp1b_triv :=
    (fvnIn_pair.prod ((const (encOut := encUnary) 2).prod (const (encOut := encNat) 0))).prod
      ((hsc0.prod (fvnIn_R'.prod fvnIn_act)).prod
        ((const (encOut := encList encNat) []).prod
          (hvc0.prod (const (encOut := encBool) true))))
  have hvcInit := (ComputableInPolyTime.replicate hk₂
      (const (encIn := encFVNIn) (encOut := encNat) 0)).prod
    ((const (encIn := encFVNIn) (encOut := encNat) 0).prod
      ((const (encIn := encFVNIn) (encOut := encBool) true).prod
        (const (encIn := encFVNIn) (encOut := encBool) false)))
  have hp1b_go :=
    (fvnIn_pair.prod ((const (encOut := encUnary) 2).prod (const (encOut := encNat) 0))).prod
      ((hsc0.prod (fvnIn_R'.prod fvnIn_act)).prod (hX.prod (hvcInit.prod fvnIn_ans)))
  have hp1b_skip :=
    (fvnIn_pair.prod ((const (encOut := encUnary) 2).prod (const (encOut := encNat) 0))).prod
      ((hsc0.prod (fvnIn_R'.prod fvnIn_act)).prod
        ((const (encOut := encList encNat) []).prod (hvc0.prod fvnIn_ans)))
  exact (ComputableInPolyTime.ite fvnIn_act
    (ComputableInPolyTime.ite hQok (ComputableInPolyTime.ite hXle hp1b_triv hp1b_go) hp1b_skip)
    hp1b_skip).of_enc_eq fun p => by
      dsimp only [Function.comp_apply, fvnStepPhase1Done]
      simp only [decide_eq_true_eq]

/-- Phase 1 transition of `fvnStep` is computable in polynomial time. -/
private theorem computableInPolyTime_fvnStep_phase1 :
    ComputableInPolyTime fvnStepPhase1 encFVNIn encFVNState := by
  have hscanLim := (fst encNat encNat).comp ((snd encNat (encPair encNat encNat)).comp
    ((snd encUnary (encPair encNat (encPair encNat encNat))).comp
      ((snd encP1 encP2).comp (fst encFVNParam encFVNState))))
  have htick := (snd encUnary encNat).comp ((snd encNat (encPair encUnary encNat)).comp
    ((fst encS1 (encPair encS21 encS22)).comp (snd encFVNParam encFVNState)))
  exact (ComputableInPolyTime.ite (binary_lt.comp (htick.prod hscanLim))
    computableInPolyTime_fvnStep_phase1Tick computableInPolyTime_fvnStep_phase1Done).of_enc_eq
    fun p => by
      dsimp only [Function.comp_apply, fvnStepPhase1]
      simp only [decide_eq_true_eq]

private def fvnInVCStep (p : FVNIn) : List ℕ × ℕ × Bool × Bool :=
  let vcX := p.2.2.2.1
  if fvnInK2 p < vcX.length then
    vcStep (restrictToVC (fvnInG2 p) vcX) vcX p.1.1.2.2.1 p.1.1.2.2.2
      (1 + vcX.length + 2 ^ vcX.length) (2 ^ vcX.length) p.2.2.2.2.1
  else p.2.2.2.2.1

private theorem computableInPolyTime_fvnInVCStep :
    ComputableInPolyTime fvnInVCStep encFVNIn encFVNVC := by
  have hP1 := (fst encP1 encP2).comp (fst encFVNParam encFVNState)
  have hS := snd encFVNParam encFVNState
  have hi := (fst encUnary encUnary).comp ((snd (encList encNat) (encPair encUnary encUnary)).comp
    ((snd encGraph (encPair (encList encNat) (encPair encUnary encUnary))).comp hP1))
  have hj := (snd encUnary encUnary).comp ((snd (encList encNat) (encPair encUnary encUnary)).comp
    ((snd encGraph (encPair (encList encNat) (encPair encUnary encUnary))).comp hP1))
  have hS22 := (snd encS21 encS22).comp ((snd encS1 (encPair encS21 encS22)).comp hS)
  have hvcX := (fst (encList encNat) (encPair encFVNVC encBool)).comp hS22
  have hvcSt := (fst encFVNVC encBool).comp
    ((snd (encList encNat) (encPair encFVNVC encBool)).comp hS22)
  have hvcXlen_u := (length_list encNat).comp hvcX
  have hvcXlen_b := unary_to_binary.comp hvcXlen_u
  have hpowX := binary_two_pow.comp hvcXlen_u
  have hbaseX := binary_add.comp
    ((binary_add.comp ((const (encOut := encNat) 1).prod hvcXlen_b)).prod hpowX)
  have hi_b := unary_to_binary.comp hi
  have hj_b := unary_to_binary.comp hj
  have hRG₂ := computableInPolyTime_restrictToVC.comp (computableInPolyTime_fvnInG2.prod hvcX)
  have hvcNext := computableInPolyTime_vcStep.comp
    (((hRG₂.prod hvcX).prod (hi_b.prod (hj_b.prod (hbaseX.prod hpowX)))).prod hvcSt)
  exact (ComputableInPolyTime.ite
    (unary_lt.comp (computableInPolyTime_fvnInK2.prod hvcXlen_u)) hvcNext hvcSt).of_enc_eq
    fun p => by
      dsimp only [Function.comp_apply, fvnInVCStep]
      simp only [decide_eq_true_eq]

/-- Phase 2 tick sub-transition of `fvnStep` is computable in polynomial time. -/
private theorem computableInPolyTime_fvnStep_phase2Tick :
    ComputableInPolyTime fvnStepPhase2Tick encFVNIn encFVNState := by
  have htick1 := binary_add.comp (fvnIn_tick.prod (const (encOut := encNat) 1))
  exact ((fvnIn_pair.prod ((const (encOut := encUnary) 2).prod htick1)).prod
    ((fvnIn_sc.prod (fvnIn_R'.prod fvnIn_act)).prod
      (fvnIn_vcX.prod (computableInPolyTime_fvnInVCStep.prod fvnIn_ans)))).of_enc_eq fun p => by
    dsimp only [Function.comp_apply, fvnStepPhase2Tick, fvnInVCStep]

/-- Phase 2 completion sub-transition of `fvnStep` is computable in polynomial time. -/
private theorem computableInPolyTime_fvnStep_phase2Done :
    ComputableInPolyTime fvnStepPhase2Done encFVNIn encFVNState := by
  have hS := snd encFVNParam encFVNState
  have hS1 := (fst encS1 (encPair encS21 encS22)).comp hS
  have hS22 := (snd encS21 encS22).comp ((snd encS1 (encPair encS21 encS22)).comp hS)
  have hpair := (fst encNat (encPair encUnary encNat)).comp hS1
  have hvcSt := (fst encFVNVC encBool).comp
    ((snd (encList encNat) (encPair encFVNVC encBool)).comp hS22)
  have hans := (snd encFVNVC encBool).comp
    ((snd (encList encNat) (encPair encFVNVC encBool)).comp hS22)
  have hsc0 := const (encIn := encFVNIn) (encOut := encFVNScan) (0, 0, [])
  have hvc0 := const (encIn := encFVNIn) (encOut := encFVNVC) ([], 0, true, false)
  have hpair1 := binary_add.comp (hpair.prod (const (encOut := encNat) 1))
  have hvcFound := (snd encBool encBool).comp
    ((snd encNat (encPair encBool encBool)).comp
      ((snd (encList encNat) (encPair encNat (encPair encBool encBool))).comp hvcSt))
  exact ((hpair1.prod ((const (encOut := encUnary) 0).prod (const (encOut := encNat) 0))).prod
    ((hsc0.prod ((const (encOut := encList encNat) []).prod
      (const (encOut := encBool) false))).prod
      ((const (encOut := encList encNat) []).prod
        (hvc0.prod (bool_or.comp (hans.prod hvcFound)))))).of_enc_eq fun _ => rfl

/-- Phase 2 transition of `fvnStep` is computable in polynomial time. -/
private theorem computableInPolyTime_fvnStep_phase2 :
    ComputableInPolyTime fvnStepPhase2 encFVNIn encFVNState := by
  have hvcLim := (snd encNat encNat).comp ((snd encNat (encPair encNat encNat)).comp
    ((snd encUnary (encPair encNat (encPair encNat encNat))).comp
      ((snd encP1 encP2).comp (fst encFVNParam encFVNState))))
  have htick := (snd encUnary encNat).comp ((snd encNat (encPair encUnary encNat)).comp
    ((fst encS1 (encPair encS21 encS22)).comp (snd encFVNParam encFVNState)))
  exact (ComputableInPolyTime.ite (binary_lt.comp (htick.prod hvcLim))
    computableInPolyTime_fvnStep_phase2Tick computableInPolyTime_fvnStep_phase2Done).of_enc_eq
    fun p => by
      dsimp only [Function.comp_apply, fvnStepPhase2]
      simp only [decide_eq_true_eq]

/-- `fvnStep` is computable in polynomial time. -/
theorem computableInPolyTime_fvnStep :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × FVNState =>
        fvnStep p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2
          p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
      (encPair encFVNParam encFVNState) encFVNState := by
  have hS := snd encFVNParam encFVNState
  have hS1 := (fst encS1 (encPair encS21 encS22)).comp hS
  have hph := (fst encUnary encNat).comp ((snd encNat (encPair encUnary encNat)).comp hS1)
  have hph0 := ComputableInPolyTime.unary_beq hph (const (encOut := encUnary) 0)
  have hph1 := ComputableInPolyTime.unary_beq hph (const (encOut := encUnary) 1)
  exact (ComputableInPolyTime.ite hph0 computableInPolyTime_fvnStep_phase0
    (ComputableInPolyTime.ite hph1 computableInPolyTime_fvnStep_phase1
      computableInPolyTime_fvnStep_phase2)).of_enc_eq fun p => by
    rw [fvnStep_eq]
    dsimp only [Function.comp_apply]
    by_cases h0 : p.2.1.2.1 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]; rfl
    · have h0b : (p.2.1.2.1 == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : p.2.1.2.1 = 1
      · simp only [h1, beq_self_eq_true, ↓reduceIte, fvnStepPhase1, fvnStepPhase1Tick,
          fvnStepPhase1Done, fvnInD', fvnInG1, fvnInD1, fvnInG2, fvnInK2]; rfl
      · have h1b : (p.2.1.2.1 == 1) = false := beq_false_of_ne h1
        simp only [h1b, Bool.false_eq_true, ↓reduceIte, fvnStepPhase2, fvnStepPhase2Tick,
          fvnStepPhase2Done, fvnInD', fvnInG1, fvnInG2, fvnInK2]; rfl

end Papers.arxiv_2308_00501
