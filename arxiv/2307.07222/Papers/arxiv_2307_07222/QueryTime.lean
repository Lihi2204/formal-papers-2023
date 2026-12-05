module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiri Chechik, Shay Mozes, Oren Weimann,
   "Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs", arXiv:2307.07222,
   https://arxiv.org/abs/2307.07222. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07222.LabelEncoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.WordRAM.OfTuring.Space

import Papers.arxiv_2307_07222.QueryTimeAux
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Universal Query Decoder and Word RAM Simulation

This module proves that the universal bitstring decoder `fullDecode` of `LabelEncoding.lean` is
computable in polynomial time in the total bit-length of its three input labels on a deterministic
multi-tape Turing machine (`fullDecode_polyTime`), hence in polylogarithmic time in `|V|` on valid
planar vertex labels, and transfers this bound to a single fixed Word RAM program over
`Basis.additive` at logarithmic word size (`fullDecode_wordRAM_polylogTime`).

## Main results

* `Papers.arxiv_2307_07222.fullDecode_polyTime`: multi-tape TM polynomial-time complexity.
* `Papers.arxiv_2307_07222.fullDecode_wordRAM_polylogTime`: uniform Word RAM complexity.

## References

* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

open Turing.MultiTapeTM
open ComputableInPolyTime

private lemma checkSecPair_polyTime {α : Type} {enc : α ↪ List Bool}
    {fi : α → ℕ} {lfSec : α → SecondaryVertexLabel}
    {bCand : α → Option (ℕ × SecondaryVertexLabel)} {eCand : α → Option ℕ}
    (hfi : ComputableInPolyTime fi enc encNat)
    (hlf : ComputableInPolyTime lfSec enc encSec)
    (hb : ComputableInPolyTime bCand enc (encOption (encPair encNat encSec)))
    (he : ComputableInPolyTime eCand enc (encOption encNat)) :
    ComputableInPolyTime (fun x ↦ checkSecPair (fi x) (lfSec x) (bCand x) (eCand x))
      enc encBool := by
  have h := optionElimWithInput' hb (const (encOut := encBool) false)
    (optionElimWithInput' (he.comp (fst enc (encPair encNat encSec)))
      (const (encOut := encBool) false)
      (optLeBool_polyTime
        (secondaryQuery_polyTime.comp
          ((((snd enc (encPair encNat encSec)).snd'.comp (fst _ _)).prod
            ((hlf.comp (fst enc (encPair encNat encSec))).comp (fst _ _))).prod
            (binary_lt' ((hfi.comp (fst enc (encPair encNat encSec))).comp (fst _ _)) (snd _ _))))
        ((optionSome encNat).comp (snd _ _))))
  convert h using 1
  funext x
  dsimp only [Function.comp_apply]
  cases bCand x with
  | none => rfl
  | some b => cases eCand x <;> rfl

private lemma interiorThorupQuery_polyTime {α : Type} {enc : α ↪ List Bool}
    {ls lt : α → SingleSliceDirLabel} {p : α → PieceId}
    (hls : ComputableInPolyTime ls enc encDirLabel)
    (hlt : ComputableInPolyTime lt enc encDirLabel)
    (hp : ComputableInPolyTime p enc encBits) :
    ComputableInPolyTime (fun x ↦ interiorThorupQuery (ls x) (lt x) (p x)) enc encBool := by
  have hls_ith := (equivDir_polyTime.comp hls).snd'.fst'.fst'
  have hlt_ith := (equivDir_polyTime.comp hlt).snd'.fst'.fst'
  have hf1 := findWithInput' hls_ith
    (polyTime_beq (snd enc (encPair encBits encThorup)).fst' (hp.comp (fst _ _)))
  have hf2 := findWithInput' hlt_ith
    (polyTime_beq (snd enc (encPair encBits encThorup)).fst' (hp.comp (fst _ _)))
  have h := optionElimWithInput' hf1 (const (encOut := encBool) false)
    (optionElimWithInput' (hf2.comp (fst _ _)) (const (encOut := encBool) false)
      (thorupQuery_polyTime.comp
        (((snd _ _).snd'.comp (fst _ _)).prod (snd _ _).snd')))
  convert h using 1
  funext x
  have he : ∀ l : SingleSliceDirLabel, (equivDirLabel l).2.1.1 = l.interiorThorup := fun _ ↦ rfl
  have hq : interiorThorupQuery (ls x) (lt x) (p x) =
      match (ls x).interiorThorup.find? (fun e ↦ e.1 == p x),
            (lt x).interiorThorup.find? (fun e ↦ e.1 == p x) with
      | some (_, ts), some (_, tt) => thorupQuery ts tt
      | _, _ => false := rfl
  rw [hq]
  simp only [Function.comp_apply, he]
  cases (ls x).interiorThorup.find? (fun e ↦ e.1 == p x) with
  | none => rfl
  | some _ => cases (lt x).interiorThorup.find? (fun e ↦ e.1 == p x) <;> rfl

private lemma singleSliceDirQuery_polyTime :
    ComputableInPolyTime (fun p : SingleSliceDirLabel × SingleSliceDirLabel × SingleSliceDirLabel ↦
        singleSliceDirQuery p.1 p.2.1 p.2.2)
      (encPair encDirLabel (encPair encDirLabel encDirLabel)) encBool := by
  let encIn := encPair encDirLabel (encPair encDirLabel encDirLabel)
  have hls_raw := fst encDirLabel (encPair encDirLabel encDirLabel)
  have hlt_raw := (fst encDirLabel encDirLabel).comp (snd encDirLabel _)
  have hlf_raw := (snd encDirLabel encDirLabel).comp (snd encDirLabel _)
  have hls := equivDir_polyTime.comp hls_raw
  have hlt := equivDir_polyTime.comp hlt_raw
  have hlf := equivDir_polyTime.comp hlf_raw
  have hls_v := hls.fst'.fst'; have hls_h := hls.fst'.snd'.fst'
  have hlt_v := hlt.fst'.fst'; have hlt_h := hlt.fst'.snd'.fst'
  have hlf_v := hlf.fst'.fst'; have hlf_h := hlf.fst'.snd'.fst'
  have hlf_leaf := hlf.fst'.snd'.snd'.fst'; have hlf_lft := hlf.fst'.snd'.snd'.snd'
  have hlt_bdry := hlt.snd'.fst'.snd'
  have hls_c41F := hls.snd'.snd'.fst'.fst'; have hlt_c41R := hlt.snd'.snd'.fst'.snd'.snd'.fst'
  have hlf_c41FF := hlf.snd'.snd'.fst'.snd'.fst'
  have hlf_c41RF := hlf.snd'.snd'.fst'.snd'.snd'.snd'
  have hlf_blen := hlf.snd'.snd'.snd'.fst'.fst'
  have hlf_slen := hlf.snd'.snd'.snd'.fst'.snd'.fst'
  have hls_sidx := hls.snd'.snd'.snd'.fst'.snd'.snd'.fst'
  have hls_spos := hls.snd'.snd'.snd'.fst'.snd'.snd'.snd'.fst'
  have hls_sec := hls.snd'.snd'.snd'.fst'.snd'.snd'.snd'.snd'
  have hlt_sidx := hlt.snd'.snd'.snd'.fst'.snd'.snd'.fst'
  have hlt_spos := hlt.snd'.snd'.snd'.fst'.snd'.snd'.snd'.fst'
  have hlf_sidx := hlf.snd'.snd'.snd'.fst'.snd'.snd'.fst'
  have hlf_spos := hlf.snd'.snd'.snd'.fst'.snd'.snd'.snd'.fst'
  have hlf_sec := hlf.snd'.snd'.snd'.fst'.snd'.snd'.snd'.snd'
  have hls_eFS := hls.snd'.snd'.snd'.snd'.fst'
  have hlt_eRS := hlt.snd'.snd'.snd'.snd'.snd'.snd'.fst'
  have hlf_eFF := hlf.snd'.snd'.snd'.snd'.snd'.fst'
  have hlf_eRF := hlf.snd'.snd'.snd'.snd'.snd'.snd'.snd'
  have hhtf := commonPrefix_polyTime.comp (hlt_h.prod hlf_h)
  have hleafBranch := optionGetDWithInput
    (optionMapWithInput'
      (findWithInput' hlf_lft
        (polyTime_bool_and (polyTime_beq (snd _ _).fst' (hls_v.comp (fst _ _)))
          (polyTime_beq (snd _ _).snd'.fst' (hlt_v.comp (fst _ _)))))
      (snd _ _).snd'.snd')
    (const (encOut := encBool) false)
  have hbf := bitsGetDWithInput hlf_h (length_bits.comp hhtf) false
  have hH := bitsAppend hhtf (bitsCons (polyTime_bool_not hbf) (const (encOut := encBits) []))
  have hsec31 : ComputableInPolyTime (fun p : SingleSliceDirLabel × SingleSliceDirLabel ×
      SingleSliceDirLabel ↦
      let htf := commonPrefix p.2.1.homeId p.2.2.homeId
      let H := htf ++ [!p.2.2.homeId.getD htf.length false]
      if interiorThorupQuery p.1 p.2.1 H then true
      else match p.2.1.bdryLastInPiece.find? fun e ↦ e.1 == H with
        | none => false
        | some (_, lasts) => lasts.any fun jl ↦
            optLeBool (cor41Query p.1.cor41FwdS p.2.2.cor41FwdF (.bdry H jl.1)) jl.2)
      encIn encBool := by
    have hfindH := findWithInput' hlt_bdry (polyTime_beq (snd _ _).fst' (hH.comp (fst _ _)))
    have hmatch := optionElimWithInput' hfindH (const (encOut := encBool) false)
      (anyWithInput' (snd _ _).snd'
        (optLeBool_polyTime
          (cor41Query_polyTime.comp
            ((((hls_c41F.comp (fst _ _)).comp (fst _ _)).prod
              ((hlf_c41FF.comp (fst _ _)).comp (fst _ _))).prod
              (equivPathIdSymm_polyTime.comp
                ((const (encOut := encBool) true).prod
                  (((hH.comp (fst _ _)).comp (fst _ _)).prod (snd _ _).fst')))))
          (snd _ _).snd'))
    have h := ite' (interiorThorupQuery_polyTime hls_raw hlt_raw hH)
      (const (encOut := encBool) true) hmatch
    convert h using 1
    funext ⟨ls, lt, lf⟩
    have h1 : ∀ l : SingleSliceDirLabel, (equivDirLabel l).1.2.1 = l.homeId := fun _ ↦ rfl
    have h2 : ∀ l : SingleSliceDirLabel, (equivDirLabel l).2.1.2 = l.bdryLastInPiece :=
      fun _ ↦ rfl
    have h3 : ∀ l : SingleSliceDirLabel, (equivDirLabel l).2.2.1.1 = l.cor41FwdS := fun _ ↦ rfl
    have h4 : ∀ l : SingleSliceDirLabel, (equivDirLabel l).2.2.1.2.1 = l.cor41FwdF := fun _ ↦ rfl
    have hp : ∀ a b, equivPathId.symm (true, a, b) = PathId.bdry a b := fun _ _ ↦ rfl
    simp only [Function.comp_apply, h1, h2, h3, h4, hp]
    by_cases hint : interiorThorupQuery ls lt
        (commonPrefix lt.homeId lf.homeId ++
          [!lf.homeId.getD (commonPrefix lt.homeId lf.homeId).length false]) = true
    · simp only [hint, ↓reduceIte]
    · simp only [hint, Bool.false_eq_true, ↓reduceIte]
      cases lt.bdryLastInPiece.find? (fun e ↦ e.1 == commonPrefix lt.homeId lf.homeId ++
        [!lf.homeId.getD (commonPrefix lt.homeId lf.homeId).length false]) with
      | none => rfl
      | some _ => rfl
  have hpidBdry : ∀ {γ : Type} {encG : γ ↪ List Bool} {p : γ → PieceId} {k : γ → ℕ},
      ComputableInPolyTime p encG encBits → ComputableInPolyTime k encG encNat →
      ComputableInPolyTime (fun x ↦ PathId.bdry (p x) (k x)) encG encPathId := fun hp hk ↦
    equivPathIdSymm_polyTime.comp ((const (encOut := encBool) true).prod (hp.prod hk))
  have hpidSep : ∀ {γ : Type} {encG : γ ↪ List Bool} {p : γ → PieceId} {k : γ → ℕ},
      ComputableInPolyTime p encG encBits → ComputableInPolyTime k encG encNat →
      ComputableInPolyTime (fun x ↦ PathId.sep (p x) (k x)) encG encPathId := fun hp hk ↦
    equivPathIdSymm_polyTime.comp ((const (encOut := encBool) false).prod (hp.prod hk))
  have hcBdry := anyWithInput' hlf_blen
    (optRevLeBool_polyTime
      (cor41Query_polyTime.comp
        (((hls_c41F.comp (fst _ _)).prod (hlf_c41FF.comp (fst _ _))).prod
          (hpidBdry (hhtf.comp (fst _ _)) (snd _ _).fst')))
      (cor41Query_polyTime.comp
        (((hlt_c41R.comp (fst _ _)).prod (hlf_c41RF.comp (fst _ _))).prod
          (hpidBdry (hhtf.comp (fst _ _)) (snd _ _).fst')))
      (snd _ _).snd')
  have hcSep := anyWithInput' hlf_slen
    (polyTime_bool_and
      (polyTime_bne (snd _ _).fst' (hlf_sidx.comp (fst _ _)))
      (optRevLeBool_polyTime
        (cor41Query_polyTime.comp
          (((hls_c41F.comp (fst _ _)).prod (hlf_c41FF.comp (fst _ _))).prod
            (hpidSep (hhtf.comp (fst _ _)) (snd _ _).fst')))
        (cor41Query_polyTime.comp
          (((hlt_c41R.comp (fst _ _)).prod (hlf_c41RF.comp (fst _ _))).prod
            (hpidSep (hhtf.comp (fst _ _)) (snd _ _).fst')))
        (snd _ _).snd'))
  have hcChild := polyTime_bool_or
    (interiorThorupQuery_polyTime hls_raw hlt_raw
      (bitsAppend hhtf (const (encOut := encBits) [true])))
    (interiorThorupQuery_polyTime hls_raw hlt_raw
      (bitsAppend hhtf (const (encOut := encBits) [false])))
  have hbCands := ite' (polyTime_beq hls_h hhtf)
    (ite' (polyTime_beq hls_sidx hlf_sidx)
      (((optionSome (encPair encNat encSec)).comp (hls_spos.prod hls_sec)).prod
        (const (encOut := encOption (encPair encNat encSec)) none))
      ((const (encOut := encOption (encPair encNat encSec)) none).prod
        (const (encOut := encOption (encPair encNat encSec)) none)))
    (ite_prop' (unary_lt' (length_bits.comp hhtf) (length_bits.comp hls_h))
      ((entryQuery_polyTime encSec).comp
        ((hls_eFS.prod hlf_eFF).prod (bitsGetDWithInput hls_h (length_bits.comp hhtf) false)))
      ((const (encOut := encOption (encPair encNat encSec)) none).prod
        (const (encOut := encOption (encPair encNat encSec)) none)))
  have hLlen := optionGetDWithInput
    (optionMapWithInput'
      (findWithInput' hlf_slen (polyTime_beq (snd _ _).fst' (hlf_sidx.comp (fst _ _))))
      (snd _ _).snd')
    (const (encOut := encNat) 0)
  have hrevR := (entryQuery_polyTime encUnit).comp
    ((hlt_eRS.prod hlf_eRF).prod (bitsGetDWithInput hlt_h (length_bits.comp hhtf) false))
  have heCands := ite' (polyTime_beq hlt_h hhtf)
    (ite' (polyTime_beq hlt_sidx hlf_sidx)
      (((optionSome encNat).comp hlt_spos).prod (const (encOut := encOption encNat) none))
      ((const (encOut := encOption encNat) none).prod (const (encOut := encOption encNat) none)))
    (ite_prop' (unary_lt' (length_bits.comp hhtf) (length_bits.comp hlt_h))
      ((optionMapWithInput' hrevR.snd'
          (binary_sub' (binary_sub' (hLlen.comp (fst _ _)) (const (encOut := encNat) 1))
            (snd _ _).fst')).prod
        (optionMapWithInput' hrevR.fst'
          (binary_sub' (binary_sub' (hLlen.comp (fst _ _)) (const (encOut := encNat) 1))
            (snd _ _).fst')))
      ((const (encOut := encOption encNat) none).prod (const (encOut := encOption encNat) none)))
  have hcSec := polyTime_bool_or
    (polyTime_bool_or
      (polyTime_bool_or
        (checkSecPair_polyTime hlf_spos hlf_sec hbCands.fst' heCands.fst')
        (checkSecPair_polyTime hlf_spos hlf_sec hbCands.fst' heCands.snd'))
      (checkSecPair_polyTime hlf_spos hlf_sec hbCands.snd' heCands.fst'))
    (checkSecPair_polyTime hlf_spos hlf_sec hbCands.snd' heCands.snd')
  have hsec32 := polyTime_bool_or (polyTime_bool_or (polyTime_bool_or hcBdry hcSep) hcChild) hcSec
  exact ite' (polyTime_bool_or (polyTime_beq hls_v hlf_v) (polyTime_beq hlt_v hlf_v))
    (const (encOut := encBool) false)
    (ite' (polyTime_beq hls_v hlt_v) (const (encOut := encBool) true)
      (ite' (polyTime_bool_and (polyTime_beq hhtf hlf_h) hlf_leaf) hleafBranch
        (ite_prop' (unary_lt' (length_bits.comp hhtf) (length_bits.comp hlf_h)) hsec31 hsec32)))

private lemma singleSliceQuery_polyTime :
    ComputableInPolyTime (fun p : SingleSliceLabel × SingleSliceLabel × SingleSliceLabel ↦
        singleSliceQuery p.1 p.2.1 p.2.2)
      (encPair encSingleSlice (encPair encSingleSlice encSingleSlice)) encBool := by
  have hls := equivSingleSlice_polyTime.comp
    (fst encSingleSlice (encPair encSingleSlice encSingleSlice))
  have hlt := equivSingleSlice_polyTime.comp
    ((fst encSingleSlice encSingleSlice).comp
      (snd encSingleSlice (encPair encSingleSlice encSingleSlice)))
  have hlf := equivSingleSlice_polyTime.comp
    ((snd encSingleSlice encSingleSlice).comp
      (snd encSingleSlice (encPair encSingleSlice encSingleSlice)))
  have hhs := (equivDir_polyTime.comp hls.fst').fst'.snd'.fst'
  have hht := (equivDir_polyTime.comp hlt.fst').fst'.snd'.fst'
  have hhf := (equivDir_polyTime.comp hlf.fst').fst'.snd'.fst'
  have hcond := unary_le'
    (length_bits.comp (commonPrefix_polyTime.comp (hht.prod hhf)))
    (length_bits.comp (commonPrefix_polyTime.comp (hhs.prod hhf)))
  exact ite_prop' hcond
    (singleSliceDirQuery_polyTime.comp (hls.fst'.prod (hlt.fst'.prod hlf.fst')))
    (singleSliceDirQuery_polyTime.comp (hlt.snd'.fst'.prod (hls.snd'.fst'.prod hlf.snd'.fst')))

private lemma singleSliceQueryNoFault_polyTime :
    ComputableInPolyTime (fun p : SingleSliceLabel × SingleSliceLabel ↦
        singleSliceQueryNoFault p.1 p.2)
      (encPair encSingleSlice encSingleSlice) encBool := by
  have hls := equivSingleSlice_polyTime.comp (fst encSingleSlice encSingleSlice)
  have hlt := equivSingleSlice_polyTime.comp (snd encSingleSlice encSingleSlice)
  exact thorupQuery_polyTime.comp (hls.snd'.snd'.prod hlt.snd'.snd')

private lemma sliceQueryFT_polyTime :
    ComputableInPolyTime (fun p : SliceLabel × SliceLabel × SliceLabel ↦
        sliceQueryFT p.1 p.2.1 p.2.2)
      (encPair encSliceLabel (encPair encSliceLabel encSliceLabel)) encBool := by
  let encIn := encPair encSliceLabel (encPair encSliceLabel encSliceLabel)
  have hls := equivSlice_polyTime.comp
    (fst encSliceLabel (encPair encSliceLabel encSliceLabel))
  have hlt := equivSlice_polyTime.comp
    ((fst encSliceLabel encSliceLabel).comp
      (snd encSliceLabel (encPair encSliceLabel encSliceLabel)))
  have hlf := equivSlice_polyTime.comp
    ((snd encSliceLabel encSliceLabel).comp
      (snd encSliceLabel (encPair encSliceLabel encSliceLabel)))
  have hsmall : ComputableInPolyTime (fun p : SliceLabel × SliceLabel × SliceLabel ↦
      match p.1.small, p.2.1.small, p.2.2.small with
      | some s, some t, some f =>
        ((s.ftTable.find? fun e ↦ e.1 == t.vertId && e.2.1 == f.vertId).map (·.2.2)).getD false
      | _, _, _ => false) encIn encBool := by
    have h := optionElimWithInput' hls.fst' (const (encOut := encBool) false)
      (optionElimWithInput' (hlt.fst'.comp (fst _ _)) (const (encOut := encBool) false)
        (optionElimWithInput' ((hlf.fst'.comp (fst _ _)).comp (fst _ _))
          (const (encOut := encBool) false)
          (optionGetDWithInput
            (optionMapWithInput'
              (findWithInput'
                ((equivSmallSlice_polyTime.comp
                  (((snd _ _).comp (fst _ _)).comp (fst _ _))).snd'.fst')
                (polyTime_bool_and
                  (polyTime_beq (snd _ _).fst'
                    ((equivSmallSlice_polyTime.comp
                      (((snd _ _).comp (fst _ _)).comp (fst _ _))).fst'))
                  (polyTime_beq (snd _ _).snd'.fst'
                    ((equivSmallSlice_polyTime.comp ((snd _ _).comp (fst _ _))).fst'))))
              (snd _ _).snd'.snd')
            (const (encOut := encBool) false))))
    convert h using 1
    funext ⟨sls, slt, slf⟩
    have he : ∀ sl : SliceLabel, equivSliceLabel sl = (sl.small, sl.large) := fun _ ↦ rfl
    have hes : ∀ s : SmallSliceLabel,
        equivSmallSlice s = (s.vertId, s.ftTable, s.noFaultTable) := fun _ ↦ rfl
    simp only [Function.comp_apply, he, hes]
    cases sls.small <;> cases slt.small <;> cases slf.small <;> rfl
  have h := optionElimWithInput' hls.snd' hsmall
    (optionElimWithInput' (hlt.snd'.comp (fst _ _)) (hsmall.comp (fst _ _))
      (optionElimWithInput' ((hlf.snd'.comp (fst _ _)).comp (fst _ _))
        ((hsmall.comp (fst _ _)).comp (fst _ _))
        (singleSliceQuery_polyTime.comp
          ((((snd _ _).comp (fst _ _)).comp (fst _ _)).prod
            (((snd _ _).comp (fst _ _)).prod (snd _ _))))))
  convert h using 1
  funext ⟨⟨_, l1⟩, ⟨_, l2⟩, ⟨_, l3⟩⟩
  have he : ∀ sl : SliceLabel, equivSliceLabel sl = (sl.small, sl.large) := fun _ ↦ rfl
  simp only [Function.comp_apply, he]
  cases l1 <;> cases l2 <;> cases l3 <;> rfl

private lemma sliceQueryNoFault_polyTime :
    ComputableInPolyTime (fun p : SliceLabel × SliceLabel ↦ sliceQueryNoFault p.1 p.2)
      (encPair encSliceLabel encSliceLabel) encBool := by
  let encIn := encPair encSliceLabel encSliceLabel
  have hls := equivSlice_polyTime.comp (fst encSliceLabel encSliceLabel)
  have hlt := equivSlice_polyTime.comp (snd encSliceLabel encSliceLabel)
  have hsmall : ComputableInPolyTime (fun p : SliceLabel × SliceLabel ↦
      match p.1.small, p.2.small with
      | some s, some t =>
        ((s.noFaultTable.find? fun e ↦ e.1 == t.vertId).map (·.2)).getD false
      | _, _ => false) encIn encBool := by
    have h := optionElimWithInput' hls.fst' (const (encOut := encBool) false)
      (optionElimWithInput' (hlt.fst'.comp (fst _ _)) (const (encOut := encBool) false)
        (optionGetDWithInput
          (optionMapWithInput'
            (findWithInput'
              ((equivSmallSlice_polyTime.comp ((snd _ _).comp (fst _ _))).snd'.snd')
              (polyTime_beq (snd _ _).fst'
                ((equivSmallSlice_polyTime.comp ((snd _ _).comp (fst _ _))).fst')))
            (snd _ _).snd')
          (const (encOut := encBool) false)))
    convert h using 1
    funext ⟨sls, slt⟩
    have he : ∀ sl : SliceLabel, equivSliceLabel sl = (sl.small, sl.large) := fun _ ↦ rfl
    have hes : ∀ s : SmallSliceLabel,
        equivSmallSlice s = (s.vertId, s.ftTable, s.noFaultTable) := fun _ ↦ rfl
    simp only [Function.comp_apply, he, hes]
    cases sls.small <;> cases slt.small <;> rfl
  have h := optionElimWithInput' hls.snd' hsmall
    (optionElimWithInput' (hlt.snd'.comp (fst _ _)) (hsmall.comp (fst _ _))
      (singleSliceQueryNoFault_polyTime.comp (((snd _ _).comp (fst _ _)).prod (snd _ _))))
  convert h using 1
  funext ⟨⟨_, l1⟩, ⟨_, l2⟩⟩
  have he : ∀ sl : SliceLabel, equivSliceLabel sl = (sl.small, sl.large) := fun _ ↦ rfl
  simp only [Function.comp_apply, he]
  cases l1 <;> cases l2 <;> rfl

private lemma fullQuery_polyTime :
    ComputableInPolyTime (fun p : FullVertexLabel × FullVertexLabel × FullVertexLabel ↦
        fullQuery p.1 p.2.1 p.2.2)
      (encPair encFullLabel (encPair encFullLabel encFullLabel)) encBool := by
  let encIn := encPair encFullLabel (encPair encFullLabel encFullLabel)
  have hls := equivFull_polyTime.comp
    (fst encFullLabel (encPair encFullLabel encFullLabel))
  have hlt := equivFull_polyTime.comp
    ((fst encFullLabel encFullLabel).comp
      (snd encFullLabel (encPair encFullLabel encFullLabel)))
  have hlf := equivFull_polyTime.comp
    ((snd encFullLabel encFullLabel).comp
      (snd encFullLabel (encPair encFullLabel encFullLabel)))
  have hm := hls.snd'.fst'
  have hfs := findWithInput' hls.snd'.snd' (polyTime_beq (snd _ _).fst' (hm.comp (fst _ _)))
  have hft := findWithInput' hlt.snd'.snd' (polyTime_beq (snd _ _).fst' (hm.comp (fst _ _)))
  have hff := findWithInput' hlf.snd'.snd' (polyTime_beq (snd _ _).fst' (hm.comp (fst _ _)))
  have hbody := optionMatchWithInput' hfs (const (encOut := encBool) false)
    (optionMatchWithInput' (hft.comp (fst _ _)) (const (encOut := encBool) false)
      (ite' (polyTime_beq ((hlf.fst'.comp (fst _ _)).comp (fst _ _))
          ((hls.fst'.comp (fst _ _)).comp (fst _ _)))
        (optionMatchWithInput' ((hff.comp (fst _ _)).comp (fst _ _))
          (sliceQueryNoFault_polyTime.comp (((snd _ _).snd'.comp (fst _ _)).prod (snd _ _).snd'))
          (sliceQueryFT_polyTime.comp
            ((((snd _ _).snd'.comp (fst _ _)).comp (fst _ _)).prod
              (((snd _ _).snd'.comp (fst _ _)).prod (snd _ _).snd'))))
        (sliceQueryNoFault_polyTime.comp (((snd _ _).snd'.comp (fst _ _)).prod (snd _ _).snd'))))
  have h := ite' (polyTime_bne hls.fst' hlt.fst') (const (encOut := encBool) false) hbody
  convert h using 1
  funext ⟨ls, lt, lf⟩
  have he : ∀ l : FullVertexLabel, equivFullLabel l = (l.compId, l.primarySlice, l.slices) :=
    fun _ ↦ rfl
  have hfq : fullQuery ls lt lf =
      if ls.compId != lt.compId then false else
      let m := ls.primarySlice
      match ls.slices.find? (fun e ↦ e.1 == m), lt.slices.find? (fun e ↦ e.1 == m) with
      | some (_, sls), some (_, slt) =>
        if lf.compId == ls.compId then
          match lf.slices.find? (fun e ↦ e.1 == m) with
          | some (_, slf) => sliceQueryFT sls slt slf
          | none => sliceQueryNoFault sls slt
        else sliceQueryNoFault sls slt
      | _, _ => false := rfl
  simp only [Function.comp_apply, hfq, he]
  by_cases hne : (ls.compId != lt.compId) = true
  · simp only [hne, ↓reduceIte]
  · simp only [hne, ↓reduceIte, Bool.false_eq_true]
    cases ls.slices.find? _ with
    | none => rfl
    | some p1 =>
      cases lt.slices.find? _ with
      | none => rfl
      | some p2 =>
        by_cases hcf : (lf.compId == ls.compId) = true
        · simp only [hcf, ↓reduceIte]
          cases lf.slices.find? _ <;> rfl
        · simp only [hcf, ↓reduceIte, Bool.false_eq_true]

/-- **Polynomial-time universal decoder**: `fullDecode` is computable in polynomial time on a
deterministic multi-tape Turing machine (hence polylogarithmic time in `|V|` on valid planar
vertex labels). -/
theorem fullDecode_polyTime :
    ComputableInPolyTime fullDecode encThreeLabels encBool := by
  have hdec : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool ↦
      (decFullLabel.decode p.1, decFullLabel.decode p.2.1, decFullLabel.decode p.2.2))
      encThreeLabels (encPair encFullLabel (encPair encFullLabel encFullLabel)) := by
    rw [encThreeLabels_eq]
    exact (decFullLabel.computableInPolyTime.comp (fst encBits _)).prod
      ((decFullLabel.computableInPolyTime.comp ((fst encBits encBits).comp (snd encBits _))).prod
        (decFullLabel.computableInPolyTime.comp ((snd encBits encBits).comp (snd encBits _))))
  exact fullQuery_polyTime.comp hdec

/-- **Uniform Word RAM polylogarithmic-time simulation**: one fixed Word RAM program over
`Basis.additive` decides `fullDecode` in polynomial instructions in the total label bit-length
(hence polylogarithmic instructions in `|V|`) at logarithmic word size. -/
theorem fullDecode_wordRAM_polylogTime :
    ∃ (C d : ℕ),
      Cslib.WordRAM.UniformDecidableInTimeLogWord .additive
        {p : List Bool × List Bool × List Bool | fullDecode p = true}
        (fun _ p ↦ (encThreeLabels p).map Bool.toNat)
        (fun p ↦ (encThreeLabels p).length)
        (fun p _ ↦ C * ((encThreeLabels p).length + 1) ^ d + C) := by
  obtain ⟨t, s, ht, hs, hcomp⟩ := fullDecode_polyTime
  obtain ⟨cT, dT, hcT⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  obtain ⟨cS, dS, hcS⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  have hdec : DecidableInTimeAndSpace
      {p : List Bool × List Bool × List Bool | fullDecode p = true}
      encThreeLabels (fun p ↦ cT * ((encThreeLabels p).length + 1) ^ dT)
      (fun p ↦ cS * ((encThreeLabels p).length + 1) ^ dS) := by
    rw [decidableInTimeAndSpace_iff]
    exact ⟨fullDecode, hcomp.mono (fun a ↦ hcT _) (fun a ↦ hcS _), fun _ ↦ Iff.rfl⟩
  obtain ⟨C, hram⟩ :=
    Cslib.WordRAM.uniformDecidableInTimeLogWord_of_decidableInTimeAndSpace hdec
      (D := cS) (e := dS) (fun _ ↦ le_rfl)
  refine ⟨C * cT + C, dT, ?_⟩
  rcases hram with ⟨k, hk, regs, prog, hrun, hadm⟩
  refine ⟨k, hk, regs, prog, fun a w hw hmem ↦ ?_, hadm⟩
  obtain ⟨out, n, hexec, hle, h01, hacc⟩ := hrun a w hw hmem
  refine ⟨out, n, hexec, le_trans hle ?_, h01, hacc⟩
  have h1 : 1 ≤ ((encThreeLabels a).length + 1) ^ dT := Nat.one_le_pow _ _ (by omega)
  nlinarith

end Papers.arxiv_2307_07222
