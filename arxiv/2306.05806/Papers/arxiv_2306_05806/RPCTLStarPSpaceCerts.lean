module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Papers.arxiv_2306_05806.RPCTLStarPSpaceOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time and Polynomial-Space Certificates for Vardi–Wolper SCC Oracles

This module establishes `ComputableInPolyTime` and `ComputableInPolySpace` certificates for all
DAG validity, DTMC scaling, Savitch reachability, and Perron-root-`1` SCC classification oracles
defined in `Papers.arxiv_2306_05806.RPCTLStarPSpaceOracle`.
-/

public section

namespace Papers.arxiv_2306_05806

open Turing.MultiTapeTM ComputableInPolyTime Cslib
open scoped Papers.arxiv_2306_05806

/-! ### Polynomial-Time and Polynomial-Space Certificates -/

section ComplexityCerts

@[local fun_prop]
private theorem starDAGNode_toFields_poly' :
    ComputableInPolyTime StarDAGNode.toFields encStarDAGNode encStarDAGNodeFields :=
  of_eq fun _ => rfl

attribute [local irreducible] encRat encIntBin encNat encUnary encRatDTMC
  encStarDAGNode encPCTLStarDAG encPCTLStarMCInstance encRPCTLStarMCInstance encVWParam

private theorem binary_eq_poly {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => decide (f x = g x)) encIn encBool :=
  (bool_and' (binary_le' hf hg) (binary_le' hg hf)).of_enc_eq fun x => congrArg encBool (by
    by_cases h : f x = g x
    · simp [h]
    · simp [h]; omega)

@[local fun_prop]
theorem starDAGNode_isState_poly :
    ComputableInPolyTime StarDAGNode.isState encStarDAGNode encBool := by
  let br : StarDAGNodeKind → Bool := fun k =>
    match k with
    | .stateAtom | .stateNeg | .stateAnd | .stateOr | .stateImp | .stateProb => true
    | _ => false
  have h : ComputableInPolyTime (fun nd : StarDAGNode => br nd.toFields.1) encStarDAGNode encBool :=
    finite_cases (input := encStarDAGNode) (output := encBool)
      (tag := fun nd : StarDAGNode => nd.toFields.1) (branch := fun k _ => br k)
      ((fst _ _).comp starDAGNode_toFields_poly') fun k => by cases k <;> exact const _
  exact h.of_enc_eq fun nd => congrArg encBool (by cases nd <;> rfl)

private theorem checkValidStarDAGNode_poly :
    ComputableInPolyTime
      (fun p : (List StarDAGNode × ℕ × ℕ) × StarDAGNode =>
        checkValidStarDAGNode p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encList encStarDAGNode) (encPair encUnary encUnary)) encStarDAGNode)
      encBool := by
  let encIn := encPair (encPair (encList encStarDAGNode) (encPair encUnary encUnary)) encStarDAGNode
  have hnodes : ComputableInPolyTime
      (fun p : (List StarDAGNode × ℕ × ℕ) × StarDAGNode => p.1.1) encIn (encList encStarDAGNode) :=
    (fst _ _).comp (fst _ _)
  have hnumAP : ComputableInPolyTime
      (fun p : (List StarDAGNode × ℕ × ℕ) × StarDAGNode => p.1.2.1) encIn encUnary :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hidx : ComputableInPolyTime
      (fun p : (List StarDAGNode × ℕ × ℕ) × StarDAGNode => p.1.2.2) encIn encUnary :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hnd : ComputableInPolyTime (fun p : (List StarDAGNode × ℕ × ℕ) × StarDAGNode => p.2)
      encIn encStarDAGNode := snd _ _
  have hf := starDAGNode_toFields_poly'.comp hnd
  have hkind := (fst _ _).comp hf
  have hi := (fst _ _).comp ((snd _ _).comp hf)
  have hj := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hf))
  have hlam := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hf)))
  have hsi : ComputableInPolyTime
      (fun p : (List StarDAGNode × ℕ × ℕ) × StarDAGNode =>
        (p.1.1.getD p.2.toFields.2.1 (.stateAtom 0)).isState) encIn encBool :=
    starDAGNode_isState_poly.comp (listGetDWithInput hnodes hi (.stateAtom 0))
  have hsj : ComputableInPolyTime
      (fun p : (List StarDAGNode × ℕ × ℕ) × StarDAGNode =>
        (p.1.1.getD p.2.toFields.2.2.1 (.stateAtom 0)).isState) encIn encBool :=
    starDAGNode_isState_poly.comp (listGetDWithInput hnodes hj (.stateAtom 0))
  let br : StarDAGNodeKind → (List StarDAGNode × ℕ × ℕ) × StarDAGNode → Bool := fun k p =>
    let f := p.2.toFields
    match k with
    | .stateAtom => decide (f.2.1 < p.1.2.1)
    | .stateNeg | .pathOfState =>
        decide (f.2.1 < p.1.2.2) && (p.1.1.getD f.2.1 (.stateAtom 0)).isState
    | .stateAnd | .stateOr | .stateImp =>
        decide (f.2.1 < p.1.2.2) && decide (f.2.2.1 < p.1.2.2) &&
        (p.1.1.getD f.2.1 (.stateAtom 0)).isState && (p.1.1.getD f.2.2.1 (.stateAtom 0)).isState
    | .stateProb =>
        decide ((0 : ℚ) ≤ f.2.2.2.2) && decide (f.2.2.2.2 ≤ 1) &&
        decide (f.2.1 < p.1.2.2) && !(p.1.1.getD f.2.1 (.stateAtom 0)).isState
    | .pathNeg | .pathNext | .pathEventually | .pathAlways =>
        decide (f.2.1 < p.1.2.2) && !(p.1.1.getD f.2.1 (.stateAtom 0)).isState
    | .pathAnd | .pathOr | .pathImp =>
        decide (f.2.1 < p.1.2.2) && decide (f.2.2.1 < p.1.2.2) &&
        !(p.1.1.getD f.2.1 (.stateAtom 0)).isState && !(p.1.1.getD f.2.2.1 (.stateAtom 0)).isState
  have h : ComputableInPolyTime (fun p => br p.2.toFields.1 p) encIn encBool := by
    refine finite_cases (input := encIn) (output := encBool)
      (tag := fun p => p.2.toFields.1) (branch := br) hkind fun k => ?_
    cases k <;> dsimp only [br]
    · exact unary_lt' hi hnumAP
    · exact bool_and' (unary_lt' hi hidx) hsi
    · exact bool_and' (bool_and' (bool_and' (unary_lt' hi hidx) (unary_lt' hj hidx)) hsi) hsj
    · exact bool_and' (bool_and' (bool_and' (unary_lt' hi hidx) (unary_lt' hj hidx)) hsi) hsj
    · exact bool_and' (bool_and' (bool_and' (unary_lt' hi hidx) (unary_lt' hj hidx)) hsi) hsj
    · exact bool_and' (bool_and' (bool_and' (rat_le' (.const 0) hlam) (rat_le' hlam (.const 1)))
        (unary_lt' hi hidx)) (bool_not.comp hsi)
    · exact bool_and' (unary_lt' hi hidx) hsi
    · exact bool_and' (unary_lt' hi hidx) (bool_not.comp hsi)
    · exact bool_and' (bool_and' (bool_and' (unary_lt' hi hidx) (unary_lt' hj hidx))
        (bool_not.comp hsi)) (bool_not.comp hsj)
    · exact bool_and' (bool_and' (bool_and' (unary_lt' hi hidx) (unary_lt' hj hidx))
        (bool_not.comp hsi)) (bool_not.comp hsj)
    · exact bool_and' (bool_and' (bool_and' (unary_lt' hi hidx) (unary_lt' hj hidx))
        (bool_not.comp hsi)) (bool_not.comp hsj)
    · exact bool_and' (unary_lt' hi hidx) (bool_not.comp hsi)
    · exact bool_and' (unary_lt' hi hidx) (bool_not.comp hsi)
    · exact bool_and' (unary_lt' hi hidx) (bool_not.comp hsi)
  exact h.of_enc_eq fun p => congrArg encBool (by
    rcases p with ⟨⟨nodes, numAP, idx⟩, nd⟩
    cases nd <;> rfl)

/-- `checkValidStarDAG` is computable in polynomial time. -/
theorem checkValidStarDAG_poly :
    ComputableInPolyTime (fun p : ℕ × PCTLStarDAG => checkValidStarDAG p.1 p.2)
      (encPair encUnary encPCTLStarDAG) encBool := by
  let encIn := encPair encUnary encPCTLStarDAG
  have hnumAP : ComputableInPolyTime (fun p : ℕ × PCTLStarDAG => p.1) encIn encUnary := fst _ _
  have hD : ComputableInPolyTime (fun p : ℕ × PCTLStarDAG => p.2) encIn encPCTLStarDAG := snd _ _
  have hnodes := encPCTLStarDAG_nodes_polyTime hD
  have hroot := encPCTLStarDAG_root_polyTime hD
  have hlen : ComputableInPolyTime (fun p : ℕ × PCTLStarDAG => p.2.nodes.length) encIn encUnary :=
    (ComputableInPolyTime.length encStarDAGNode).comp hnodes
  have h1 := unary_lt' hroot hlen
  have h2 := starDAGNode_isState_poly.comp (listGetDWithInput hnodes hroot (.stateAtom 0))
  have h3 : ComputableInPolyTime
      (fun p : ℕ × PCTLStarDAG =>
        (List.range p.2.nodes.length).all fun k =>
          checkValidStarDAGNode p.2.nodes p.1 k (p.2.nodes.getD k (.stateAtom 0)))
      encIn encBool := by
    refine allWithInput (unary_range' hlen) ?_
    let encP := encPair encIn encUnary
    have hp : ComputableInPolyTime (fun q : (ℕ × PCTLStarDAG) × ℕ => q.1) encP encIn := fst _ _
    have hk : ComputableInPolyTime (fun q : (ℕ × PCTLStarDAG) × ℕ => q.2) encP encUnary := snd _ _
    have hnd := listGetDWithInput (hnodes.comp hp) hk (.stateAtom 0)
    exact checkValidStarDAGNode_poly.comp
      (((hnodes.comp hp).prod ((hnumAP.comp hp).prod hk)).prod hnd)
  exact bool_and' (bool_and' h1 h2) h3

private theorem size_foldl_mul_le (l : List ℕ) (init : ℕ) :
    (l.foldl (fun acc d => acc * d) init).size ≤ init.size + (l.map Nat.size).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have h1 := ih (init * a)
    have h2 : (init * a).size ≤ init.size + a.size := Nat.size_mul_le init a
    omega

private theorem sum_size_le_length_encList_encNat (l : List ℕ) :
    (l.map Nat.size).sum ≤ (encList encNat l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hcons : (encList encNat (a :: l)).length =
        (encNat a).length * 2 + 1 + (encList encNat l).length := by
      change (Turing.MultiTapeTM.frame (encNat a) ++ encList encNat l).length = _
      rw [List.length_append, length_frame]
      omega
    have ha : a.size = (encNat a).length := by
      rw [encNat_apply, Nat.size_eq_bits_len]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- `dtmcDenom` is computable in polynomial time (in binary `encNat`). -/
theorem dtmcDenom_poly :
    ComputableInPolyTime dtmcDenom encRatDTMC encNat := by
  have hdens : ComputableInPolyTime
      (fun M : RatDTMC => M.trans.flatten.map Rat.den) encRatDTMC (encList encNat) :=
    (map rat_den).comp ((flatten encRat).comp (encRatDTMC_trans_polyTime id'))
  have hfold : ComputableInPolyTime
      (fun l : List ℕ => l.foldl (fun acc d => acc * d) 1) (encList encNat) encNat := by
    refine foldlWith (encP := encList encNat) (encA := encNat) (encL := encList encNat)
      (par := id) (list := id) (step := fun _ acc d => acc * d)
      id' id' (const 1) (binary_mul.comp (((snd _ _).comp (fst _ _)).prod (snd _ _)))
      (B := fun l => (encList encNat l).length + 1)
      (PolyBounded.self.add (PolyBounded.const 1)) ?_
    intro l i _
    have hle := size_foldl_mul_le (l.take i) 1
    have h1 : (1 : ℕ).size = 1 := by decide
    have hsum_le : ((l.take i).map Nat.size).sum ≤ (l.map Nat.size).sum := by
      have hpre := List.take_append_drop i l
      have hmap : l.map Nat.size = (l.take i).map Nat.size ++ (l.drop i).map Nat.size := by
        rw [← List.map_append, hpre]
      rw [hmap, List.sum_append]
      exact Nat.le_add_right _ _
    have hlen_nat : (encNat ((l.take i).foldl (fun acc d => acc * d) 1)).length =
        ((l.take i).foldl (fun acc d => acc * d) 1).size := by
      rw [encNat_apply, Nat.size_eq_bits_len]
    dsimp only [id]
    rw [hlen_nat]
    have := sum_size_le_length_encList_encNat l
    omega
  exact hfold.comp hdens

/-- `dtmcScaledTrans` is computable in polynomial time (in binary `encNat`). -/
theorem dtmcScaledTrans_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatDTMC} {D i j : α → ℕ}
    (hM : ComputableInPolyTime M encIn encRatDTMC)
    (hD : ComputableInPolyTime D encIn encNat)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => dtmcScaledTrans (M a) (D a) (i a) (j a)) encIn encNat := by
  have hq := transEntry_poly hM hi hj
  have hnum : ComputableInPolyTime (fun a => ((M a).transEntry (i a) (j a)).num.natAbs)
      encIn encNat := intBin_natAbs.comp (rat_num.comp hq)
  have hden : ComputableInPolyTime (fun a => ((M a).transEntry (i a) (j a)).den)
      encIn encNat := rat_den.comp hq
  exact binary_mul.comp (hnum.prod (binary_div.comp (hD.prod hden)))

/-- `vwProdSize` is computable in polynomial time (in binary `encNat`). -/
theorem vwProdSize_poly :
    ComputableInPolyTime vwProdSize encVWParam encNat := by
  have hn := unary_to_binary.comp (encRatDTMC_numStates_polyTime (encVWParam_dtmc_polyTime id'))
  have h2k := binary_two_pow.comp (encVWParam_k_polyTime id')
  exact binary_mul.comp (hn.prod h2k)

/-- `vwBitWidth` is computable in polynomial time (in unary `encUnary`). -/
theorem vwBitWidth_poly :
    ComputableInPolyTime vwBitWidth encVWParam encUnary := by
  have hn := unary_to_binary.comp (encRatDTMC_numStates_polyTime (encVWParam_dtmc_polyTime id'))
  have hns : ComputableInPolyTime (fun P : VWParam => P.dtmc.numStates.size) encVWParam encUnary :=
    binary_size.comp hn
  exact unary_add' hns (encVWParam_k_polyTime id')

private theorem vwStateIdx_poly {α : Type} {encIn : α ↪ List Bool}
    {P : α → VWParam} {u : α → ℕ}
    (hP : ComputableInPolyTime P encIn encVWParam)
    (hu : ComputableInPolyTime u encIn encNat) :
    ComputableInPolyTime (fun a => vwStateIdx (P a) (u a)) encIn encUnary := by
  have hn := encRatDTMC_numStates_polyTime (encVWParam_dtmc_polyTime hP)
  have h2k := binary_two_pow.comp (encVWParam_k_polyTime hP)
  exact binary_min_unary' hn (binary_div.comp (hu.prod h2k))

private theorem vwTableVal_poly {α : Type} {encIn : α ↪ List Bool}
    {T : α → List (List Bool)} {i s : α → ℕ}
    (hT : ComputableInPolyTime T encIn (encList (encList encBool)))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun a => vwTableVal (T a) (i a) (s a)) encIn encBool :=
  listGetDWithInput (listGetDWithInput hT hi []) hs false

private theorem vwIsAtomAtNat_poly :
    ComputableInPolyTime (fun q : (VWParam × ℕ) × ℕ => vwIsAtomAtNat q.1.1 q.1.2 q.2)
      (encPair (encPair encVWParam encNat) encUnary) encBool := by
  let encIn := encPair (encPair encVWParam encNat) encUnary
  have hP : ComputableInPolyTime (fun q : (VWParam × ℕ) × ℕ => q.1.1) encIn encVWParam :=
    (fst _ _).comp (fst _ _)
  have hu : ComputableInPolyTime (fun q : (VWParam × ℕ) × ℕ => q.1.2) encIn encNat :=
    (snd _ _).comp (fst _ _)
  have hj : ComputableInPolyTime (fun q : (VWParam × ℕ) × ℕ => q.2) encIn encUnary := snd _ _
  have hs := vwStateIdx_poly hP hu
  have hk := encVWParam_k_polyTime hP
  have hnodes := encVWParam_nodes_polyTime hP
  have htab := encVWParam_table_polyTime hP
  have hnd := listGetDWithInput hnodes hj (.stateAtom 0)
  have hf := starDAGNode_toFields_poly'.comp hnd
  have hkind := (fst _ _).comp hf
  have hi₁ := (fst _ _).comp ((snd _ _).comp hf)
  have hi₂ := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hf))
  have hbj : ComputableInPolyTime (fun q : (VWParam × ℕ) × ℕ => Nat.testBit q.1.2 q.2)
      encIn encBool := binary_testBit hu hj
  have hbi1 : ComputableInPolyTime
      (fun q : (VWParam × ℕ) × ℕ =>
        Nat.testBit q.1.2 ((q.1.1.nodes.getD q.2 (.stateAtom 0)).toFields.2.1))
      encIn encBool := binary_testBit hu hi₁
  have hbi2 : ComputableInPolyTime
      (fun q : (VWParam × ℕ) × ℕ =>
        Nat.testBit q.1.2 ((q.1.1.nodes.getD q.2 (.stateAtom 0)).toFields.2.2.1))
      encIn encBool := binary_testBit hu hi₂
  have htval := vwTableVal_poly htab hi₁ hs
  let br : StarDAGNodeKind → (VWParam × ℕ) × ℕ → Bool := fun kd q =>
    let f := (q.1.1.nodes.getD q.2 (.stateAtom 0)).toFields
    let b := fun r => Nat.testBit q.1.2 r
    match kd with
    | .stateAtom | .stateNeg | .stateAnd | .stateOr | .stateImp | .stateProb => !(b q.2)
    | .pathOfState => b q.2 == vwTableVal q.1.1.table f.2.1 (vwStateIdx q.1.1 q.1.2)
    | .pathNeg => if f.2.1 < q.1.1.k then b q.2 == !(b f.2.1) else !(b q.2)
    | .pathAnd =>
        if f.2.1 < q.1.1.k && f.2.2.1 < q.1.1.k then b q.2 == (b f.2.1 && b f.2.2.1) else !(b q.2)
    | .pathOr =>
        if f.2.1 < q.1.1.k && f.2.2.1 < q.1.1.k then b q.2 == (b f.2.1 || b f.2.2.1) else !(b q.2)
    | .pathImp =>
        if f.2.1 < q.1.1.k && f.2.2.1 < q.1.1.k then b q.2 == (!(b f.2.1) || b f.2.2.1)
        else !(b q.2)
    | .pathNext | .pathEventually | .pathAlways => true
  have boolEq_poly {f g : ((VWParam × ℕ) × ℕ) → Bool}
      (hf : ComputableInPolyTime f encIn encBool)
      (hg : ComputableInPolyTime g encIn encBool) :
      ComputableInPolyTime (fun x => f x == g x) encIn encBool :=
    (hf.ite hg (bool_not.comp hg)).of_enc_eq fun x => congrArg encBool (by
      dsimp only [Function.comp_apply]; cases f x <;> cases g x <;> rfl)
  have h : ComputableInPolyTime
      (fun q => br (q.1.1.nodes.getD q.2 (.stateAtom 0)).toFields.1 q) encIn encBool := by
    refine finite_cases (input := encIn) (output := encBool)
      (tag := fun q => (q.1.1.nodes.getD q.2 (.stateAtom 0)).toFields.1)
      (branch := br) hkind fun kd => ?_
    cases kd <;> dsimp only [br]
    · exact bool_not.comp hbj
    · exact bool_not.comp hbj
    · exact bool_not.comp hbj
    · exact bool_not.comp hbj
    · exact bool_not.comp hbj
    · exact bool_not.comp hbj
    · exact boolEq_poly hbj htval
    · exact ((unary_lt' hi₁ hk).ite (boolEq_poly hbj (bool_not.comp hbi1))
        (bool_not.comp hbj)).of_enc_eq fun _ => congrArg encBool (by simp)
    · exact ((bool_and' (unary_lt' hi₁ hk) (unary_lt' hi₂ hk)).ite
        (boolEq_poly hbj (bool_and' hbi1 hbi2))
        (bool_not.comp hbj)).of_enc_eq fun _ => congrArg encBool (by simp)
    · exact ((bool_and' (unary_lt' hi₁ hk) (unary_lt' hi₂ hk)).ite
        (boolEq_poly hbj (bool_or' hbi1 hbi2))
        (bool_not.comp hbj)).of_enc_eq fun _ => congrArg encBool (by simp)
    · exact ((bool_and' (unary_lt' hi₁ hk) (unary_lt' hi₂ hk)).ite
        (boolEq_poly hbj (bool_or' (bool_not.comp hbi1) hbi2))
        (bool_not.comp hbj)).of_enc_eq fun _ => congrArg encBool (by simp)
    · exact const true
    · exact const true
    · exact const true
  exact h.of_enc_eq fun q => congrArg encBool (by
    dsimp only [br]
    change vwIsAtomAtNatOfNode q.1.1 q.1.2 q.2 (q.1.1.nodes.getD q.2 (.stateAtom 0)) = _
    cases q.1.1.nodes.getD q.2 (.stateAtom 0) <;> rfl)

private theorem vwIsAtomNat_poly :
    ComputableInPolyTime (fun p : VWParam × ℕ => vwIsAtomNat p.1 p.2)
      (encPair encVWParam encNat) encBool :=
  allWithInput (unary_range' (encVWParam_k_polyTime (fst _ _))) vwIsAtomAtNat_poly

private theorem vwIsStepAtNat_poly :
    ComputableInPolyTime (fun q : (VWParam × ℕ × ℕ) × ℕ => vwIsStepAtNat q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair encVWParam (encPair encNat encNat)) encUnary) encBool := by
  let encIn := encPair (encPair encVWParam (encPair encNat encNat)) encUnary
  have hP : ComputableInPolyTime (fun q : (VWParam × ℕ × ℕ) × ℕ => q.1.1) encIn encVWParam :=
    (fst _ _).comp (fst _ _)
  have hu : ComputableInPolyTime (fun q : (VWParam × ℕ × ℕ) × ℕ => q.1.2.1) encIn encNat :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hv : ComputableInPolyTime (fun q : (VWParam × ℕ × ℕ) × ℕ => q.1.2.2) encIn encNat :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hj : ComputableInPolyTime (fun q : (VWParam × ℕ × ℕ) × ℕ => q.2) encIn encUnary := snd _ _
  have hk := encVWParam_k_polyTime hP
  have hnd := listGetDWithInput (encVWParam_nodes_polyTime hP) hj (.stateAtom 0)
  have hf := starDAGNode_toFields_poly'.comp hnd
  have hkind := (fst _ _).comp hf
  have hi := (fst _ _).comp ((snd _ _).comp hf)
  have hbuj : ComputableInPolyTime (fun q : (VWParam × ℕ × ℕ) × ℕ => Nat.testBit q.1.2.1 q.2)
      encIn encBool := binary_testBit hu hj
  have hbvj : ComputableInPolyTime (fun q : (VWParam × ℕ × ℕ) × ℕ => Nat.testBit q.1.2.2 q.2)
      encIn encBool := binary_testBit hv hj
  have hbui : ComputableInPolyTime
      (fun q : (VWParam × ℕ × ℕ) × ℕ =>
        Nat.testBit q.1.2.1 ((q.1.1.nodes.getD q.2 (.stateAtom 0)).toFields.2.1))
      encIn encBool := binary_testBit hu hi
  have hbvi : ComputableInPolyTime
      (fun q : (VWParam × ℕ × ℕ) × ℕ =>
        Nat.testBit q.1.2.2 ((q.1.1.nodes.getD q.2 (.stateAtom 0)).toFields.2.1))
      encIn encBool := binary_testBit hv hi
  have boolEq_poly {f g : ((VWParam × ℕ × ℕ) × ℕ) → Bool}
      (hf : ComputableInPolyTime f encIn encBool)
      (hg : ComputableInPolyTime g encIn encBool) :
      ComputableInPolyTime (fun x => f x == g x) encIn encBool :=
    (hf.ite hg (bool_not.comp hg)).of_enc_eq fun x => congrArg encBool (by
      dsimp only [Function.comp_apply]; cases f x <;> cases g x <;> rfl)
  let br : StarDAGNodeKind → (VWParam × ℕ × ℕ) × ℕ → Bool := fun kd q =>
    let f := (q.1.1.nodes.getD q.2 (.stateAtom 0)).toFields
    let bu := fun r => Nat.testBit q.1.2.1 r
    let bv := fun r => Nat.testBit q.1.2.2 r
    match kd with
    | .pathNext => if f.2.1 < q.1.1.k then bu q.2 == bv f.2.1 else !(bu q.2)
    | .pathEventually => if f.2.1 < q.1.1.k then bu q.2 == (bu f.2.1 || bv q.2) else !(bu q.2)
    | .pathAlways => if f.2.1 < q.1.1.k then bu q.2 == (bu f.2.1 && bv q.2) else !(bu q.2)
    | _ => true
  have h : ComputableInPolyTime
      (fun q => br (q.1.1.nodes.getD q.2 (.stateAtom 0)).toFields.1 q) encIn encBool := by
    refine finite_cases (input := encIn) (output := encBool)
      (tag := fun q => (q.1.1.nodes.getD q.2 (.stateAtom 0)).toFields.1)
      (branch := br) hkind fun kd => ?_
    cases kd <;> dsimp only [br]
    · exact const true
    · exact const true
    · exact const true
    · exact const true
    · exact const true
    · exact const true
    · exact const true
    · exact const true
    · exact const true
    · exact const true
    · exact const true
    · exact ((unary_lt' hi hk).ite (boolEq_poly hbuj hbvi)
        (bool_not.comp hbuj)).of_enc_eq fun _ => congrArg encBool (by simp)
    · exact ((unary_lt' hi hk).ite (boolEq_poly hbuj (bool_or' hbui hbvj))
        (bool_not.comp hbuj)).of_enc_eq fun _ => congrArg encBool (by simp)
    · exact ((unary_lt' hi hk).ite (boolEq_poly hbuj (bool_and' hbui hbvj))
        (bool_not.comp hbuj)).of_enc_eq fun _ => congrArg encBool (by simp)
  exact h.of_enc_eq fun q => congrArg encBool (by
    dsimp only [br]
    change vwIsStepAtNatOfNode q.1.1 q.1.2.1 q.1.2.2 q.2 (q.1.1.nodes.getD q.2 (.stateAtom 0)) = _
    cases q.1.1.nodes.getD q.2 (.stateAtom 0) <;> rfl)

private theorem vwIsStepNat_poly :
    ComputableInPolyTime (fun p : VWParam × ℕ × ℕ => vwIsStepNat p.1 p.2.1 p.2.2)
      (encPair encVWParam (encPair encNat encNat)) encBool :=
  allWithInput (unary_range' (encVWParam_k_polyTime (fst _ _))) vwIsStepAtNat_poly

private theorem vwAccAtNat_poly :
    ComputableInPolyTime (fun q : (VWParam × ℕ) × ℕ => vwAccAtNat q.1.1 q.1.2 q.2)
      (encPair (encPair encVWParam encUnary) encNat) encBool := by
  let encIn := encPair (encPair encVWParam encUnary) encNat
  have hP : ComputableInPolyTime (fun q : (VWParam × ℕ) × ℕ => q.1.1) encIn encVWParam :=
    (fst _ _).comp (fst _ _)
  have hj : ComputableInPolyTime (fun q : (VWParam × ℕ) × ℕ => q.1.2) encIn encUnary :=
    (snd _ _).comp (fst _ _)
  have hu : ComputableInPolyTime (fun q : (VWParam × ℕ) × ℕ => q.2) encIn encNat := snd _ _
  have hk := encVWParam_k_polyTime hP
  have hnd := listGetDWithInput (encVWParam_nodes_polyTime hP) hj (.stateAtom 0)
  have hf := starDAGNode_toFields_poly'.comp hnd
  have hkind := (fst _ _).comp hf
  have hi := (fst _ _).comp ((snd _ _).comp hf)
  have hbuj : ComputableInPolyTime (fun q : (VWParam × ℕ) × ℕ => Nat.testBit q.2 q.1.2)
      encIn encBool := binary_testBit hu hj
  have hbui : ComputableInPolyTime
      (fun q : (VWParam × ℕ) × ℕ =>
        Nat.testBit q.2 ((q.1.1.nodes.getD q.1.2 (.stateAtom 0)).toFields.2.1))
      encIn encBool := binary_testBit hu hi
  let br : StarDAGNodeKind → (VWParam × ℕ) × ℕ → Bool := fun kd q =>
    let f := (q.1.1.nodes.getD q.1.2 (.stateAtom 0)).toFields
    let bu := fun r => Nat.testBit q.2 r
    match kd with
    | .pathEventually => if f.2.1 < q.1.1.k then !(bu q.1.2) || bu f.2.1 else false
    | .pathAlways => if f.2.1 < q.1.1.k then !(bu f.2.1) || bu q.1.2 else false
    | _ => true
  have h : ComputableInPolyTime
      (fun q => br (q.1.1.nodes.getD q.1.2 (.stateAtom 0)).toFields.1 q) encIn encBool := by
    refine finite_cases (input := encIn) (output := encBool)
      (tag := fun q => (q.1.1.nodes.getD q.1.2 (.stateAtom 0)).toFields.1)
      (branch := br) hkind fun kd => ?_
    cases kd <;> dsimp only [br]
    · exact const true
    · exact const true
    · exact const true
    · exact const true
    · exact const true
    · exact const true
    · exact const true
    · exact const true
    · exact const true
    · exact const true
    · exact const true
    · exact const true
    · exact ((unary_lt' hi hk).ite (bool_or' (bool_not.comp hbuj) hbui)
        (const false)).of_enc_eq fun _ => congrArg encBool (by simp)
    · exact ((unary_lt' hi hk).ite (bool_or' (bool_not.comp hbui) hbuj)
        (const false)).of_enc_eq fun _ => congrArg encBool (by simp)
  exact h.of_enc_eq fun q => congrArg encBool (by
    dsimp only [br]
    change vwAccAtNatOfNode q.1.1 q.1.2 q.2 (q.1.1.nodes.getD q.1.2 (.stateAtom 0)) = _
    cases q.1.1.nodes.getD q.1.2 (.stateAtom 0) <;> rfl)

private abbrev encVWUV := encPair encVWParam (encPair encNat encNat)

private theorem vwUV_fst_poly :
    ComputableInPolyTime (fun p : VWParam × ℕ × ℕ => p.1) encVWUV encVWParam := fst _ _

private theorem vwUV_u_poly :
    ComputableInPolyTime (fun p : VWParam × ℕ × ℕ => p.2.1) encVWUV encNat :=
  (fst _ _).comp (snd _ _)

private theorem vwUV_v_poly :
    ComputableInPolyTime (fun p : VWParam × ℕ × ℕ => p.2.2) encVWUV encNat :=
  (snd _ _).comp (snd _ _)

/-- `vwScaledEntryNat` is computable in polynomial time. -/
theorem vwScaledEntryNat_poly :
    ComputableInPolyTime (fun p : VWParam × ℕ × ℕ => vwScaledEntryNat p.1 p.2.1 p.2.2)
      (encPair encVWParam (encPair encNat encNat)) encNat := by
  have hP := vwUV_fst_poly
  have hu := vwUV_u_poly
  have hv := vwUV_v_poly
  have hN := vwProdSize_poly.comp hP
  have hcond : ComputableInPolyTime
      (fun p : VWParam × ℕ × ℕ =>
        decide (p.2.1 < vwProdSize p.1) && decide (p.2.2 < vwProdSize p.1) &&
          vwIsAtomNat p.1 p.2.1 && vwIsAtomNat p.1 p.2.2 && vwIsStepNat p.1 p.2.1 p.2.2)
      encVWUV encBool :=
    bool_and' (bool_and' (bool_and' (bool_and' (binary_lt' hu hN) (binary_lt' hv hN))
      (vwIsAtomNat_poly.comp (hP.prod hu)))
      (vwIsAtomNat_poly.comp (hP.prod hv)))
      vwIsStepNat_poly
  have hval := dtmcScaledTrans_poly (encVWParam_dtmc_polyTime hP) (encVWParam_denom_polyTime hP)
    (vwStateIdx_poly hP hu) (vwStateIdx_poly hP hv)
  exact (hcond.ite hval (const 0)).of_enc_eq fun p =>
    congrArg encNat (vwScaledEntryNat_eq p.1 p.2.1 p.2.2).symm

attribute [local irreducible] vwScaledEntryNat

private theorem vwEdgeBits_poly :
    ComputableInPolyTime (fun q : VWParam × List Bool × List Bool => vwEdgeBits q.1 q.2.1 q.2.2)
      (Cslib.Reachability.encEdgeArgs encVWParam) encBool := by
  let encIn := Cslib.Reachability.encEdgeArgs encVWParam
  have hP : ComputableInPolyTime (fun q : VWParam × List Bool × List Bool => q.1)
      encIn encVWParam := fst _ _
  have hbu : ComputableInPolyTime (fun q : VWParam × List Bool × List Bool => q.2.1)
      encIn encBits := (fst _ _).comp (snd _ _)
  have hbv : ComputableInPolyTime (fun q : VWParam × List Bool × List Bool => q.2.2)
      encIn encBits := (snd _ _).comp (snd _ _)
  have hu : ComputableInPolyTime (fun q : VWParam × List Bool × List Bool => ofBits q.2.1)
      encIn encNat := bitsToNat.comp hbu
  have hv : ComputableInPolyTime (fun q : VWParam × List Bool × List Bool => ofBits q.2.2)
      encIn encNat := bitsToNat.comp hbv
  exact binary_lt' (const 0) (vwScaledEntryNat_poly.comp (hP.prod (hu.prod hv)))

/-- **Savitch Reachability in `PolySpace`**: `vwReachBool` is `ComputableInPolySpace`. -/
theorem vwReachBool_polySpace :
    ComputableInPolySpace (fun p : VWParam × ℕ × ℕ => vwReachBool p.1 p.2.1 p.2.2)
      (encPair encVWParam (encPair encNat encNat)) encBool := by
  have hP := vwUV_fst_poly
  have hu := vwUV_u_poly
  have hv := vwUV_v_poly
  have hw := vwBitWidth_poly.comp hP
  have hsrc := bitsLow hw hu
  have hdst := bitsLow hw hv
  have hin : ComputableInPolyTime
      (fun p : VWParam × ℕ × ℕ =>
        (p.1, vwBitWidth p.1, vwBitWidth p.1,
          Cslib.BitString.lowBits (vwBitWidth p.1) p.2.1,
          Cslib.BitString.lowBits (vwBitWidth p.1) p.2.2))
      encVWUV (Cslib.Reachability.encArgs encVWParam) :=
    hP.prod (hw.prod (hw.prod (hsrc.prod hdst)))
  obtain ⟨t, s, hs, hts⟩ := Cslib.Reachability.exists_polyBounded_space_savitch
    (encP := encVWParam) vwEdgeBits_poly hin
    (fun p => Cslib.BitString.length_lowBits _ _)
    (fun p => Cslib.BitString.length_lowBits _ _)
  exact ComputableInPolySpace.of_inSpace hs
    ⟨t, 1, hts.mono (fun _ => le_rfl) fun _ => by omega, fun _ => by simp⟩

attribute [local irreducible] vwReachBool

/-- `vwSameSCCBool` is computable in `PolySpace`. -/
theorem vwSameSCCBool_polySpace :
    ComputableInPolySpace (fun p : VWParam × ℕ × ℕ => vwSameSCCBool p.1 p.2.1 p.2.2)
      (encPair encVWParam (encPair encNat encNat)) encBool := by
  have h1 := vwReachBool_polySpace
  have h2 := vwReachBool_polySpace.comp
    (ComputableInPolySpace.of_polyTime (vwUV_fst_poly.prod (vwUV_v_poly.prod vwUV_u_poly)))
  exact (ComputableInPolySpace.of_polyTime bool_and).comp (h1.prod h2)

attribute [local irreducible] vwSameSCCBool

private theorem vwPadEntryMod_polySpace :
    ComputableInPolySpace
      (fun q : ((VWParam × ℕ) × ℕ) × ℕ × ℕ =>
        vwPadEntryMod q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encPair encVWParam encNat) encNat) (encPair encNat encNat)) encNat := by
  let encA := encPair (encPair encVWParam encNat) encNat
  let encIn := encPair encA (encPair encNat encNat)
  have hP : ComputableInPolyTime (fun q : ((VWParam × ℕ) × ℕ) × ℕ × ℕ => q.1.1.1)
      encIn encVWParam := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hu : ComputableInPolyTime (fun q : ((VWParam × ℕ) × ℕ) × ℕ × ℕ => q.1.1.2)
      encIn encNat := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hp : ComputableInPolyTime (fun q : ((VWParam × ℕ) × ℕ) × ℕ × ℕ => q.1.2)
      encIn encNat := (snd _ _).comp (fst _ _)
  have hi : ComputableInPolyTime (fun q : ((VWParam × ℕ) × ℕ) × ℕ × ℕ => q.2.1)
      encIn encNat := (fst _ _).comp (snd _ _)
  have hj : ComputableInPolyTime (fun q : ((VWParam × ℕ) × ℕ) × ℕ × ℕ => q.2.2)
      encIn encNat := (snd _ _).comp (snd _ _)
  have hD := encVWParam_denom_polyTime hP
  have hA := vwScaledEntryNat_poly.comp (hP.prod (hi.prod hj))
  have hsi := vwSameSCCBool_polySpace.comp
    (ComputableInPolySpace.of_polyTime (hP.prod (hu.prod hi)))
  have hsj := vwSameSCCBool_polySpace.comp
    (ComputableInPolySpace.of_polyTime (hP.prod (hu.prod hj)))
  have hdiag : ComputableInPolyTime
      (fun q : ((VWParam × ℕ) × ℕ) × ℕ × ℕ =>
        (q.1.1.1.denom % q.1.2 + q.1.2 - vwScaledEntryNat q.1.1.1 q.2.1 q.2.2 % q.1.2) % q.1.2)
      encIn encNat :=
    binary_mod.comp ((binary_sub' (binary_add' (binary_mod.comp (hD.prod hp)) hp)
      (binary_mod.comp (hA.prod hp))).prod hp)
  have hoff : ComputableInPolyTime
      (fun q : ((VWParam × ℕ) × ℕ) × ℕ × ℕ =>
        (q.1.2 - vwScaledEntryNat q.1.1.1 q.2.1 q.2.2 % q.1.2) % q.1.2)
      encIn encNat :=
    binary_mod.comp ((binary_sub' hp (binary_mod.comp (hA.prod hp))).prod hp)
  have hone : ComputableInPolyTime (fun q : ((VWParam × ℕ) × ℕ) × ℕ × ℕ => 1 % q.1.2)
      encIn encNat := binary_mod.comp ((const 1).prod hp)
  have hp0 : ComputableInPolyTime (fun q : ((VWParam × ℕ) × ℕ) × ℕ × ℕ => decide (q.1.2 = 0))
      encIn encBool := binary_eq_poly hp (const 0)
  have hij : ComputableInPolyTime (fun q : ((VWParam × ℕ) × ℕ) × ℕ × ℕ => decide (q.2.1 = q.2.2))
      encIn encBool := binary_eq_poly hi hj
  have hboth := (ComputableInPolySpace.of_polyTime bool_and).comp (hsi.prod hsj)
  have hbranch := (ComputableInPolySpace.of_polyTime hij).ite
    (hsi.ite (ComputableInPolySpace.of_polyTime hdiag) (ComputableInPolySpace.of_polyTime hone))
    (hboth.ite (ComputableInPolySpace.of_polyTime hoff)
      (ComputableInPolySpace.of_polyTime (const 0)))
  exact ((ComputableInPolySpace.of_polyTime hp0).ite
    (ComputableInPolySpace.of_polyTime (const 0)) hbranch).congr fun q =>
    (vwPadEntryMod_eq q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2).symm

private theorem vwSccBoundBits_poly :
    ComputableInPolyTime vwSccBoundBits encVWParam encNat := by
  have hN := vwProdSize_poly
  have hNs := unary_to_binary.comp (binary_size.comp hN)
  have hDs := unary_to_binary.comp (binary_size.comp (encVWParam_denom_polyTime id'))
  exact binary_add'
    (binary_mul.comp (hN.prod (binary_add' (binary_add' hNs hDs) (const 1)))) (const 2)

/-- `vwIsSingularBool` is computable in `PolySpace`. -/
theorem vwIsSingularBool_polySpace :
    ComputableInPolySpace (fun p : VWParam × ℕ => vwIsSingularBool p.1 p.2)
      (encPair encVWParam encNat) encBool := by
  let encW := encPair encVWParam encNat
  have hP : ComputableInPolyTime (fun w : VWParam × ℕ => w.1) encW encVWParam := fst _ _
  have hdet := detModPrime_polySpace
    (dim := fun q : (VWParam × ℕ) × ℕ => vwProdSize q.1.1)
    (modP := fun q : (VWParam × ℕ) × ℕ => q.2)
    (vwProdSize_poly.comp ((fst _ _).comp (fst _ _))) (snd _ _) vwPadEntryMod_polySpace
  have hsign := polySpaceSign_polySpace
    (m := fun w : VWParam × ℕ => vwSccBoundBits w.1)
    (L := fun w : VWParam × ℕ => vwProdSize w.1 + 1)
    (vwSccBoundBits_poly.comp hP)
    (binary_add' (vwProdSize_poly.comp hP) (const 1))
    hdet
  have heq0 : ComputableInPolyTime (fun x : ℕ => decide (x = 0)) encNat encBool :=
    binary_eq_poly id' (const 0)
  exact ((ComputableInPolySpace.of_polyTime heq0).comp hsign).congr fun w =>
    (vwIsSingularBool_eq_decide w.1 w.2).symm

attribute [local irreducible] vwIsSingularBool

/-- `vwAccSCCBool` is computable in `PolySpace`. -/
theorem vwAccSCCBool_polySpace :
    ComputableInPolySpace (fun p : VWParam × ℕ => vwAccSCCBool p.1 p.2)
      (encPair encVWParam encNat) encBool := by
  let encPJ := encPair (encPair encVWParam encNat) encUnary
  let encInner := encPair encPJ (encPair encNat encBool)
  have hstepInner : ComputableInPolySpace
      (fun r : ((VWParam × ℕ) × ℕ) × ℕ × Bool =>
        r.2.2 || (vwSameSCCBool r.1.1.1 r.1.1.2 r.2.1 && vwAccAtNat r.1.1.1 r.1.2 r.2.1))
      encInner encBool := by
    have hP : ComputableInPolyTime (fun r : ((VWParam × ℕ) × ℕ) × ℕ × Bool => r.1.1.1)
        encInner encVWParam := (fst _ _).comp ((fst _ _).comp (fst _ _))
    have hu : ComputableInPolyTime (fun r : ((VWParam × ℕ) × ℕ) × ℕ × Bool => r.1.1.2)
        encInner encNat := (snd _ _).comp ((fst _ _).comp (fst _ _))
    have hj : ComputableInPolyTime (fun r : ((VWParam × ℕ) × ℕ) × ℕ × Bool => r.1.2)
        encInner encUnary := (snd _ _).comp (fst _ _)
    have hv : ComputableInPolyTime (fun r : ((VWParam × ℕ) × ℕ) × ℕ × Bool => r.2.1)
        encInner encNat := (fst _ _).comp (snd _ _)
    have hacc : ComputableInPolyTime (fun r : ((VWParam × ℕ) × ℕ) × ℕ × Bool => r.2.2)
        encInner encBool := (snd _ _).comp (snd _ _)
    have hscc := vwSameSCCBool_polySpace.comp
      (ComputableInPolySpace.of_polyTime (hP.prod (hu.prod hv)))
    have haccAt := ComputableInPolySpace.of_polyTime
      (vwAccAtNat_poly.comp ((hP.prod hj).prod hv))
    have hand := (ComputableInPolySpace.of_polyTime bool_and).comp (hscc.prod haccAt)
    exact (ComputableInPolySpace.of_polyTime bool_or).comp
      ((ComputableInPolySpace.of_polyTime hacc).prod hand)
  have hinner := (ComputableInPolySpace.natFold_spec
    (step := fun (q : (VWParam × ℕ) × ℕ) v acc =>
      acc || (vwSameSCCBool q.1.1 q.1.2 v && vwAccAtNat q.1.1 q.2 v))
    (init := fun _ => false) (count := fun q => vwProdSize q.1.1) (bound := fun _ => 1)
    (vwProdSize_poly.comp ((fst _ _).comp (fst _ _)))
    (ComputableInPolySpace.of_polyTime (const false)) hstepInner
    (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (PolyBounded.const 1) (fun _ _ b _ _ => by cases b <;> simp)).1
  let encOuter := encPair (encPair encVWParam encNat) (encPair encNat encBool)
  have hstepOuter : ComputableInPolySpace
      (fun r : (VWParam × ℕ) × ℕ × Bool =>
        let j := min r.1.1.k r.2.1
        r.2.2 && (vwProdSize r.1.1).fold
          (fun v _ acc => acc || (vwSameSCCBool r.1.1 r.1.2 v && vwAccAtNat r.1.1 j v)) false)
      encOuter encBool := by
    have hq : ComputableInPolyTime (fun r : (VWParam × ℕ) × ℕ × Bool => r.1)
        encOuter (encPair encVWParam encNat) := fst _ _
    have hj_bin : ComputableInPolyTime (fun r : (VWParam × ℕ) × ℕ × Bool => r.2.1)
        encOuter encNat := (fst _ _).comp (snd _ _)
    have hacc : ComputableInPolyTime (fun r : (VWParam × ℕ) × ℕ × Bool => r.2.2)
        encOuter encBool := (snd _ _).comp (snd _ _)
    have hj := binary_min_unary' (encVWParam_k_polyTime ((fst _ _).comp hq)) hj_bin
    have hval := hinner.comp (ComputableInPolySpace.of_polyTime (hq.prod hj))
    exact (ComputableInPolySpace.of_polyTime bool_and).comp
      ((ComputableInPolySpace.of_polyTime hacc).prod hval)
  have houter := (ComputableInPolySpace.natFold_spec
    (step := fun (q : VWParam × ℕ) j acc =>
      acc && (vwProdSize q.1).fold
        (fun v _ acc => acc || (vwSameSCCBool q.1 q.2 v && vwAccAtNat q.1 (min q.1.k j) v)) false)
    (init := fun _ => true) (count := fun q => q.1.k) (bound := fun _ => 1)
    (unary_to_binary.comp (encVWParam_k_polyTime (fst _ _)))
    (ComputableInPolySpace.of_polyTime (const true)) hstepOuter
    (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (PolyBounded.const 1) (fun _ _ b _ _ => by cases b <;> simp)).1
  have hfold_and : ∀ (n : ℕ) (f : ℕ → Bool),
      n.fold (fun v _ acc => acc && f v) true = true ↔ ∀ v < n, f v = true := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.fold_succ, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h1, h2⟩ v hv
        by_cases hvn : v < n
        · exact h1 v hvn
        · have hve : v = n := by omega
          subst hve; exact h2
      · intro h
        exact ⟨fun v hv => h v (by omega), h n (Nat.lt_succ_self n)⟩
  exact houter.congr fun q => by
    apply Bool.eq_iff_iff.mpr
    rw [hfold_and, vwAccSCCBool_eq_true_iff_forall]
    refine forall_congr' fun j => imp_congr_right fun hj => ?_
    simp [Nat.min_eq_right hj.le]

attribute [local irreducible] vwAccSCCBool

/-- `vwVRecBool` is computable in `PolySpace`. -/
theorem vwVRecBool_polySpace :
    ComputableInPolySpace (fun p : VWParam × ℕ => vwVRecBool p.1 p.2)
      (encPair encVWParam encNat) encBool :=
  (ComputableInPolySpace.of_polyTime bool_and).comp
    (vwIsSingularBool_polySpace.prod vwAccSCCBool_polySpace)

attribute [local irreducible] vwVRecBool

/-- `vwReachesVRecBool` is computable in `PolySpace`. -/
theorem vwReachesVRecBool_polySpace :
    ComputableInPolySpace (fun p : VWParam × ℕ => vwReachesVRecBool p.1 p.2)
      (encPair encVWParam encNat) encBool := by
  let encIn := encPair (encPair encVWParam encNat) (encPair encNat encBool)
  have hstep : ComputableInPolySpace
      (fun r : (VWParam × ℕ) × ℕ × Bool =>
        r.2.2 || (vwReachBool r.1.1 r.1.2 r.2.1 && vwVRecBool r.1.1 r.2.1))
      encIn encBool := by
    have hP : ComputableInPolyTime (fun r : (VWParam × ℕ) × ℕ × Bool => r.1.1)
        encIn encVWParam := (fst _ _).comp (fst _ _)
    have hu : ComputableInPolyTime (fun r : (VWParam × ℕ) × ℕ × Bool => r.1.2)
        encIn encNat := (snd _ _).comp (fst _ _)
    have hv : ComputableInPolyTime (fun r : (VWParam × ℕ) × ℕ × Bool => r.2.1)
        encIn encNat := (fst _ _).comp (snd _ _)
    have hacc : ComputableInPolyTime (fun r : (VWParam × ℕ) × ℕ × Bool => r.2.2)
        encIn encBool := (snd _ _).comp (snd _ _)
    have hr := vwReachBool_polySpace.comp
      (ComputableInPolySpace.of_polyTime (hP.prod (hu.prod hv)))
    have hrec := vwVRecBool_polySpace.comp
      (ComputableInPolySpace.of_polyTime (hP.prod hv))
    exact (ComputableInPolySpace.of_polyTime bool_or).comp
      ((ComputableInPolySpace.of_polyTime hacc).prod
        ((ComputableInPolySpace.of_polyTime bool_and).comp (hr.prod hrec)))
  exact (ComputableInPolySpace.natFold_spec
    (step := fun (q : VWParam × ℕ) v acc =>
      acc || (vwReachBool q.1 q.2 v && vwVRecBool q.1 v))
    (init := fun _ => false) (count := fun q => vwProdSize q.1) (bound := fun _ => 1)
    (vwProdSize_poly.comp (fst _ _))
    (ComputableInPolySpace.of_polyTime (const false)) hstep
    (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (PolyBounded.const 1) (fun _ _ b _ _ => by cases b <;> simp)).1

attribute [local irreducible] vwReachesVRecBool

/-- `vwVZeroBool` is computable in `PolySpace`. -/
theorem vwVZeroBool_polySpace :
    ComputableInPolySpace (fun p : VWParam × ℕ => vwVZeroBool p.1 p.2)
      (encPair encVWParam encNat) encBool :=
  (ComputableInPolySpace.of_polyTime bool_and).comp
    (((ComputableInPolySpace.of_polyTime bool_not).comp vwVRecBool_polySpace).prod
      ((ComputableInPolySpace.of_polyTime bool_or).comp
        (vwIsSingularBool_polySpace.prod
          ((ComputableInPolySpace.of_polyTime bool_not).comp vwReachesVRecBool_polySpace))))

attribute [local irreducible] vwVZeroBool

/-- `vwIsSCCMinBool` is computable in `PolySpace`. -/
theorem vwIsSCCMinBool_polySpace :
    ComputableInPolySpace (fun p : VWParam × ℕ => vwIsSCCMinBool p.1 p.2)
      (encPair encVWParam encNat) encBool := by
  let encIn := encPair (encPair encVWParam encNat) (encPair encNat encBool)
  have hstep : ComputableInPolySpace
      (fun r : (VWParam × ℕ) × ℕ × Bool =>
        r.2.2 && !(vwSameSCCBool r.1.1 r.1.2 r.2.1))
      encIn encBool := by
    have hP : ComputableInPolyTime (fun r : (VWParam × ℕ) × ℕ × Bool => r.1.1)
        encIn encVWParam := (fst _ _).comp (fst _ _)
    have hu : ComputableInPolyTime (fun r : (VWParam × ℕ) × ℕ × Bool => r.1.2)
        encIn encNat := (snd _ _).comp (fst _ _)
    have hv : ComputableInPolyTime (fun r : (VWParam × ℕ) × ℕ × Bool => r.2.1)
        encIn encNat := (fst _ _).comp (snd _ _)
    have hacc : ComputableInPolyTime (fun r : (VWParam × ℕ) × ℕ × Bool => r.2.2)
        encIn encBool := (snd _ _).comp (snd _ _)
    have hscc := vwSameSCCBool_polySpace.comp
      (ComputableInPolySpace.of_polyTime (hP.prod (hu.prod hv)))
    exact (ComputableInPolySpace.of_polyTime bool_and).comp
      ((ComputableInPolySpace.of_polyTime hacc).prod
        ((ComputableInPolySpace.of_polyTime bool_not).comp hscc))
  exact (ComputableInPolySpace.natFold_spec
    (step := fun (q : VWParam × ℕ) v acc => acc && !(vwSameSCCBool q.1 q.2 v))
    (init := fun _ => true) (count := fun q => q.2) (bound := fun _ => 1)
    (snd _ _) (ComputableInPolySpace.of_polyTime (const true)) hstep
    (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (PolyBounded.const 1) (fun _ _ b _ _ => by cases b <;> simp)).1

end ComplexityCerts

end Papers.arxiv_2306_05806
