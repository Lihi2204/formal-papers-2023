module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.PolyTimeMatchingStepsA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Certificates for Edmonds' Matching Subroutines (Part B)

Certifies `expandStep`, `isTopBlossom`, `computeDelta`, `applyDualUpdate`, `findTightEdge`,
`findZeroTBlossom`, and `edmondsPhaseStep` under `Turing.MultiTapeTM.ComputableInPolyTime`.

## Main results

* `Papers.arxiv_2311_17010.computableInPolyTime_expandStep`,
  `computableInPolyTime_isTopBlossom`, `computableInPolyTime_computeDelta`,
  `computableInPolyTime_applyDualUpdate`, `computableInPolyTime_findTightEdge`,
  `computableInPolyTime_findZeroTBlossom`, `computableInPolyTime_edmondsPhaseStep`.
-/

public section

namespace Papers.arxiv_2311_17010

open Turing.MultiTapeTM ComputableInPolyTime

private def expandRestoreTopStep (par : ℕ × List Blossom) (t : List ℕ) (sub : ℕ) : List ℕ :=
  (vertsOf par.1 par.2 sub).foldl (fun t' x => t'.set x sub) t

private def expandEvenStep (par : Blossom × ℕ) (acc : List ℕ × List (Option (ℕ × ℕ))) (step : ℕ) :
    List ℕ × List (Option (ℕ × ℕ)) :=
  let r := par.2 - step
  let sS := par.1.subs.getD (2 * r - 1) 0
  let sT := par.1.subs.getD (2 * r - 2) 0
  let e1 := par.1.edges.getD (2 * r - 1) (0, 0)
  let e2 := par.1.edges.getD (2 * r - 2) (0, 0)
  ((acc.1.set sS 1).set sT 2,
    (acc.2.set sS (some (e1.2, e1.1))).set sT (some (e2.2, e2.1)))

private def expandOddStep (par : Blossom × ℕ) (acc : List ℕ × List (Option (ℕ × ℕ))) (step : ℕ) :
    List ℕ × List (Option (ℕ × ℕ)) :=
  let r := par.2 + step
  let L := par.1.subs.length
  let sS := par.1.subs.getD (2 * r + 2) 0
  let sT := par.1.subs.getD ((2 * r + 3) % L) 0
  let e1 := par.1.edges.getD (2 * r + 1) (0, 0)
  let e2 := par.1.edges.getD (2 * r + 2) (0, 0)
  ((acc.1.set sS 1).set sT 2,
    (acc.2.set sS (some (e1.1, e1.2))).set sT (some (e2.1, e2.2)))

/-- `expandStep` is computable in polynomial time. -/
theorem computableInPolyTime_expandStep :
    ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ => expandStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encEdmondsState) encUnary) encEdmondsState := by
  let encP := encPair encUnary encEdmondsState
  let encIn := encPair encP encUnary
  let encLT := encPair (encList encUnary) (encList (encOption encEdge))
  let encNB := encPair encUnary (encList encBlossom)
  let encS := encPair encIn encEdge
  have hn : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ => p.1.1) encIn encUnary :=
    (fst encUnary encEdmondsState).comp (fst encP encUnary)
  have hs : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ => p.1.2)
      encIn encEdmondsState :=
    (snd encUnary encEdmondsState).comp (fst encP encUnary)
  have hidx : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ => p.2) encIn encUnary :=
    snd encP encUnary
  have hbId : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ => p.1.1 + p.2)
      encIn encUnary := unary_add' hn hidx
  have hB : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ =>
      p.1.2.blossoms.getD p.2 defaultBlossom) encIn encBlossom :=
    listGetDWithInput (encEdmondsState_blossoms_polyTime hs) hidx defaultBlossom
  have hBoff : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ =>
      { p.1.2.blossoms.getD p.2 defaultBlossom with active := false }) encIn encBlossom :=
    encBlossom_mk_polyTime
      (encBlossom_subs_polyTime hB) (encBlossom_edges_polyTime hB)
      (encBlossom_verts_polyTime hB) (encBlossom_dual_polyTime hB) (const false)
  have hbloss' : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ =>
      p.1.2.blossoms.set p.2 { p.1.2.blossoms.getD p.2 defaultBlossom with active := false })
      encIn (encList encBlossom) :=
    computableInPolyTime_listSet (encEdmondsState_blossoms_polyTime hs) hidx hBoff
  have hrestoreStep : ComputableInPolyTime
      (fun q : ((ℕ × List Blossom) × List ℕ) × ℕ => expandRestoreTopStep q.1.1 q.1.2 q.2)
      (encPair (encPair encNB (encList encUnary)) encUnary) (encList encUnary) := by
    let encQ := encPair (encPair encNB (encList encUnary)) encUnary
    have hnb : ComputableInPolyTime (fun q : _ × ℕ => q.1.1) encQ encNB :=
      (fst encNB (encList encUnary)).comp (fst (encPair encNB (encList encUnary)) encUnary)
    have ht : ComputableInPolyTime (fun q : _ × ℕ => q.1.2) encQ (encList encUnary) :=
      (snd encNB (encList encUnary)).comp (fst (encPair encNB (encList encUnary)) encUnary)
    have hsub : ComputableInPolyTime (fun q : _ × ℕ => q.2) encQ encUnary :=
      snd (encPair encNB (encList encUnary)) encUnary
    have hset : ComputableInPolyTime
        (fun w : (ℕ × List ℕ) × ℕ => w.1.2.set w.2 w.1.1)
        (encPair (encPair encUnary (encList encUnary)) encUnary) (encList encUnary) :=
      computableInPolyTime_listSet
        ((snd encUnary (encList encUnary)).comp
          (fst (encPair encUnary (encList encUnary)) encUnary))
        (snd (encPair encUnary (encList encUnary)) encUnary)
        ((fst encUnary (encList encUnary)).comp
          (fst (encPair encUnary (encList encUnary)) encUnary))
    exact foldlWith_of_bounded_growth (step := fun (sub : ℕ) (t : List ℕ) (x : ℕ) => t.set x sub)
      hsub (computableInPolyTime_vertsOf.comp (hnb.prod hsub)) ht hset
      (growth := fun q => 2 * (encQ q).length + 1)
      (by
        refine PolyBounded.of_forall_le 4 1 fun q => ?_
        dsimp only [encQ]; rw [pow_one]; omega)
      (fun q t x _ => by
        have hsubL : q.2 ≤ (encQ q).length := by
          simp only [encQ, length_encPair, encUnary_apply, List.length_replicate]; omega
        have h := length_encList_set_le encUnary t x q.2
        simp only [encUnary_apply, List.length_replicate] at h
        exact h.trans (by omega))
  have htop' : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ =>
      (p.1.2.blossoms.getD p.2 defaultBlossom).subs.foldl
        (expandRestoreTopStep (p.1.1, p.1.2.blossoms.set p.2
          { p.1.2.blossoms.getD p.2 defaultBlossom with active := false }))
        p.1.2.top) encIn (encList encUnary) :=
    foldlWith_of_bounded_growth (hn.prod hbloss') (encBlossom_subs_polyTime hB)
      (encEdmondsState_top_polyTime hs) hrestoreStep
      (growth := fun p => (encIn p).length * (2 * (encIn p).length + 1) + 2)
      (by
        refine PolyBounded.of_forall_le 6 2 fun p => ?_
        set L := (encIn p).length
        have hpow : (L + 1) ^ 2 = L ^ 2 + 2 * L + 1 := by ring
        nlinarith)
      (fun p t sub hsub => by
        have hsubL : sub ≤ (encIn p).length := by
          have h1 := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
            (p.1.2.blossoms.getD p.2 defaultBlossom).subs sub hsub
          have h2 := encBlossom_subs_length_le (p.1.2.blossoms.getD p.2 defaultBlossom)
          rcases getD_mem_or_default p.1.2.blossoms p.2 defaultBlossom with hm | hd
          · have h3 := SizedListEncoding.length_elem_le (encA := encBlossom)
              (encL := encList encBlossom) p.1.2.blossoms _ hm
            have h4 := encEdmondsState_blossoms_length_le p.1.2
            have h5 : (encEdmondsState p.1.2).length ≤ (encIn p).length := by
              simp only [encIn, encP, length_encPair]; omega
            simp only [encUnary_apply, List.length_replicate] at h1; omega
          · rw [hd] at hsub; cases hsub
        have hvs_len : (vertsOf p.1.1 (p.1.2.blossoms.set p.2
            { p.1.2.blossoms.getD p.2 defaultBlossom with active := false }) sub).length ≤
            (encIn p).length := by
          simp only [vertsOf_eq]
          split_ifs
          · simp only [List.length_singleton]
            have : 0 < (encIn p).length := by
              simp only [encIn, encP, length_encPair]; omega
            omega
          · rcases getD_mem_or_default (p.1.2.blossoms.set p.2
                { p.1.2.blossoms.getD p.2 defaultBlossom with active := false })
              (sub - p.1.1) defaultBlossom with hm | hd
            · rcases mem_set_or hm with hm0 | hEq
              · set Bsub := (p.1.2.blossoms.set p.2
                  { p.1.2.blossoms.getD p.2 defaultBlossom with active := false }).getD
                  (sub - p.1.1) defaultBlossom
                have h1 := SizedListEncoding.length_le (encA := encUnary)
                  (encL := encList encUnary) Bsub.verts
                have h2 := encBlossom_verts_length_le Bsub
                have h3 := SizedListEncoding.length_elem_le (encA := encBlossom)
                  (encL := encList encBlossom) p.1.2.blossoms Bsub hm0
                have h4 := encEdmondsState_blossoms_length_le p.1.2
                have h5 : (encEdmondsState p.1.2).length ≤ (encIn p).length := by
                  simp only [encIn, encP, length_encPair]; omega
                omega
              · rw [hEq]
                rcases getD_mem_or_default p.1.2.blossoms p.2 defaultBlossom with hm0 | hd0
                · have h1 := SizedListEncoding.length_le (encA := encUnary)
                    (encL := encList encUnary) (p.1.2.blossoms.getD p.2 defaultBlossom).verts
                  have h2 := encBlossom_verts_length_le (p.1.2.blossoms.getD p.2 defaultBlossom)
                  have h3 := SizedListEncoding.length_elem_le (encA := encBlossom)
                    (encL := encList encBlossom) p.1.2.blossoms _ hm0
                  have h4 := encEdmondsState_blossoms_length_le p.1.2
                  have h5 : (encEdmondsState p.1.2).length ≤ (encIn p).length := by
                    simp only [encIn, encP, length_encPair]; omega
                  dsimp only; omega
                · rw [hd0]; simp [defaultBlossom_eq]
            · rw [hd]; simp [defaultBlossom_eq]
        have hfold_len : ∀ (vs : List ℕ) (acc : List ℕ),
            (encList encUnary (vs.foldl (fun t' x => t'.set x sub) acc)).length ≤
              (encList encUnary acc).length + vs.length * (2 * sub + 1) := by
          intro vs
          induction vs with
          | nil => intro acc; simp
          | cons x rest ih =>
            intro acc
            simp only [List.foldl_cons, List.length_cons]
            have h1 := ih (acc.set x sub)
            have h2 := length_encList_set_le encUnary acc x sub
            simp only [encUnary_apply, List.length_replicate] at h2
            nlinarith
        have hf := hfold_len (vertsOf p.1.1 (p.1.2.blossoms.set p.2
          { p.1.2.blossoms.getD p.2 defaultBlossom with active := false }) sub) t
        have hmul : (vertsOf p.1.1 (p.1.2.blossoms.set p.2
            { p.1.2.blossoms.getD p.2 defaultBlossom with active := false }) sub).length *
            (2 * sub + 1) ≤ (encIn p).length * (2 * (encIn p).length + 1) :=
          Nat.mul_le_mul hvs_len (by omega)
        unfold expandRestoreTopStep; dsimp only at hf hmul ⊢; omega)
  have hlbl0 : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ =>
      (p.1.2.blossoms.getD p.2 defaultBlossom).subs.foldl (fun l sub => l.set sub 0)
        (p.1.2.label.set (p.1.1 + p.2) 0)) encIn (encList encUnary) :=
    foldl_of_bounded_growth (encBlossom_subs_polyTime hB)
      (computableInPolyTime_listSet (encEdmondsState_label_polyTime hs) hbId (const 0))
      (computableInPolyTime_listSet (fst (encList encUnary) encUnary)
        (snd (encList encUnary) encUnary) (const 0))
      (growth := 1) (fun l sub => by
        have h := length_encList_set_le encUnary l sub 0
        simp only [encUnary_apply, List.length_replicate] at h; omega)
  have hte0 : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ =>
      (p.1.2.blossoms.getD p.2 defaultBlossom).subs.foldl (fun t sub => t.set sub none)
        (p.1.2.treeEdge.set (p.1.1 + p.2) none)) encIn (encList (encOption encEdge)) :=
    foldl_of_bounded_growth (encBlossom_subs_polyTime hB)
      (computableInPolyTime_listSet (encEdmondsState_treeEdge_polyTime hs) hbId
        (const (encOut := encOption encEdge) none))
      (computableInPolyTime_listSet (fst (encList (encOption encEdge)) encUnary)
        (snd (encList (encOption encEdge)) encUnary) (const (encOut := encOption encEdge) none))
      (growth := 3) (fun l sub => by
        have h := length_encList_set_le (encOption encEdge) l sub none
        simp only [encOption_none, List.length_nil] at h; omega)
  have hnone := encEdmondsState_mk_polyTime (encEdmondsState_mate_polyTime hs)
    (encEdmondsState_y_polyTime hs) hbloss' htop' hlbl0 hte0
    (encEdmondsState_augmented_polyTime hs)
  have hteLook := listGetDWithInput (encEdmondsState_treeEdge_polyTime hs) hbId none
  have hn' : ComputableInPolyTime (fun q : _ × (ℕ × ℕ) => q.1.1.1) encS encUnary :=
    hn.comp (fst encIn encEdge)
  have hs' : ComputableInPolyTime (fun q : _ × (ℕ × ℕ) => q.1.1.2) encS encEdmondsState :=
    hs.comp (fst encIn encEdge)
  have hB' : ComputableInPolyTime (fun q : _ × (ℕ × ℕ) =>
      q.1.1.2.blossoms.getD q.1.2 defaultBlossom) encS encBlossom :=
    hB.comp (fst encIn encEdge)
  have hbloss'' : ComputableInPolyTime (fun q : _ × (ℕ × ℕ) =>
      q.1.1.2.blossoms.set q.1.2 { q.1.1.2.blossoms.getD q.1.2 defaultBlossom with active :=
        false })
      encS (encList encBlossom) :=
    hbloss'.comp (fst encIn encEdge)
  have htop'' := htop'.comp (fst encIn encEdge)
  have hlbl0' := hlbl0.comp (fst encIn encEdge)
  have hte0' := hte0.comp (fst encIn encEdge)
  have hpv : ComputableInPolyTime (fun q : _ × (ℕ × ℕ) => q.2.1) encS encUnary :=
    (fst encUnary encUnary).comp (snd encIn encEdge)
  have hentry : ComputableInPolyTime (fun q : _ × (ℕ × ℕ) => q.2.2) encS encUnary :=
    (snd encUnary encUnary).comp (snd encIn encEdge)
  have hj : ComputableInPolyTime (fun q : _ × (ℕ × ℕ) =>
      findSubIdx q.1.1.1 (q.1.1.2.blossoms.set q.1.2
        { q.1.1.2.blossoms.getD q.1.2 defaultBlossom with active := false })
        (q.1.1.2.blossoms.getD q.1.2 defaultBlossom).subs q.2.2) encS encUnary :=
    computableInPolyTime_findSubIdx.comp
      (((hn'.prod hbloss'').prod (encBlossom_subs_polyTime hB')).prod hentry)
  have hL := (length_list encUnary).comp (encBlossom_subs_polyTime hB')
  have hsj := listGetDWithInput (encBlossom_subs_polyTime hB') hj 0
  have hlbl1 := computableInPolyTime_listSet hlbl0' hsj (const 2)
  have hte1 := computableInPolyTime_listSet hte0' hsj ((optionSome encEdge).comp (hpv.prod hentry))
  have ht := computableInPolyTime_unary_div' hj (const 2)
  have hk := computableInPolyTime_unary_div' hL (const 2)
  have hevenStep : ComputableInPolyTime
      (fun w : ((Blossom × ℕ) × (List ℕ × List (Option (ℕ × ℕ)))) × ℕ =>
        expandEvenStep w.1.1 w.1.2 w.2)
      (encPair (encPair (encPair encBlossom encUnary) encLT) encUnary) encLT := by
    unfold expandEvenStep
    have hpar := (fst (encPair encBlossom encUnary) encLT).comp
      (fst (encPair (encPair encBlossom encUnary) encLT) encUnary)
    have hBp := (fst encBlossom encUnary).comp hpar
    have htp := (snd encBlossom encUnary).comp hpar
    have hacc := (snd (encPair encBlossom encUnary) encLT).comp
      (fst (encPair (encPair encBlossom encUnary) encLT) encUnary)
    have hst := snd (encPair (encPair encBlossom encUnary) encLT) encUnary
    have hr := unary_sub' htp hst
    have h2r1 := unary_sub' (unary_mul' (const 2) hr) (const 1)
    have h2r2 := unary_sub' (unary_mul' (const 2) hr) (const 2)
    have hsS := listGetDWithInput (encBlossom_subs_polyTime hBp) h2r1 0
    have hsT := listGetDWithInput (encBlossom_subs_polyTime hBp) h2r2 0
    have he1 := listGetDWithInput (encBlossom_edges_polyTime hBp) h2r1 (0, 0)
    have he2 := listGetDWithInput (encBlossom_edges_polyTime hBp) h2r2 (0, 0)
    have hl' := computableInPolyTime_listSet
      (computableInPolyTime_listSet
        ((fst (encList encUnary) (encList (encOption encEdge))).comp hacc) hsS (const 1))
      hsT (const 2)
    have hte' := computableInPolyTime_listSet
      (computableInPolyTime_listSet
        ((snd (encList encUnary) (encList (encOption encEdge))).comp hacc) hsS
        ((optionSome encEdge).comp
          (((snd encUnary encUnary).comp he1).prod ((fst encUnary encUnary).comp he1))))
      hsT ((optionSome encEdge).comp
        (((snd encUnary encUnary).comp he2).prod ((fst encUnary encUnary).comp he2)))
    exact hl'.prod hte'
  have hoddStep : ComputableInPolyTime
      (fun w : ((Blossom × ℕ) × (List ℕ × List (Option (ℕ × ℕ)))) × ℕ =>
        expandOddStep w.1.1 w.1.2 w.2)
      (encPair (encPair (encPair encBlossom encUnary) encLT) encUnary) encLT := by
    unfold expandOddStep
    have hpar := (fst (encPair encBlossom encUnary) encLT).comp
      (fst (encPair (encPair encBlossom encUnary) encLT) encUnary)
    have hBp := (fst encBlossom encUnary).comp hpar
    have htp := (snd encBlossom encUnary).comp hpar
    have hacc := (snd (encPair encBlossom encUnary) encLT).comp
      (fst (encPair (encPair encBlossom encUnary) encLT) encUnary)
    have hst := snd (encPair (encPair encBlossom encUnary) encLT) encUnary
    have hr := unary_add' htp hst
    have hLp := (length_list encUnary).comp (encBlossom_subs_polyTime hBp)
    have hsS := listGetDWithInput (encBlossom_subs_polyTime hBp)
      (unary_add' (unary_mul' (const 2) hr) (const 2)) 0
    have hsT := listGetDWithInput (encBlossom_subs_polyTime hBp)
      (computableInPolyTime_unary_mod' (unary_add' (unary_mul' (const 2) hr) (const 3)) hLp) 0
    have he1 := listGetDWithInput (encBlossom_edges_polyTime hBp)
      (unary_add' (unary_mul' (const 2) hr) (const 1)) (0, 0)
    have he2 := listGetDWithInput (encBlossom_edges_polyTime hBp)
      (unary_add' (unary_mul' (const 2) hr) (const 2)) (0, 0)
    have hl' := computableInPolyTime_listSet
      (computableInPolyTime_listSet
        ((fst (encList encUnary) (encList (encOption encEdge))).comp hacc) hsS (const 1))
      hsT (const 2)
    have hte' := computableInPolyTime_listSet
      (computableInPolyTime_listSet
        ((snd (encList encUnary) (encList (encOption encEdge))).comp hacc) hsS
        ((optionSome encEdge).comp he1))
      hsT ((optionSome encEdge).comp he2)
    exact hl'.prod hte'
  have hBedge_le : ∀ (q : ((ℕ × EdmondsState) × ℕ) × (ℕ × ℕ)) (idx : ℕ),
      let e := (q.1.1.2.blossoms.getD q.1.2 defaultBlossom).edges.getD idx (0, 0)
      e.1 ≤ (encS q).length ∧ e.2 ≤ (encS q).length := by
    intro q idx
    let B := q.1.1.2.blossoms.getD q.1.2 defaultBlossom
    rcases getD_mem_or_default B.edges idx (0, 0) with hm | hd
    · rcases getD_mem_or_default q.1.1.2.blossoms q.1.2 defaultBlossom with hBm | hBd
      · have h1 := SizedListEncoding.length_elem_le (encA := encEdge) (encL := encEdgeList) _ _ hm
        have h2 := encBlossom_edges_length_le B
        have h3 := SizedListEncoding.length_elem_le (encA := encBlossom)
          (encL := encList encBlossom) _ _ hBm
        have h4 := encEdmondsState_blossoms_length_le q.1.1.2
        have h5 : (encEdmondsState q.1.1.2).length ≤ (encS q).length := by
          simp only [encS, encIn, encP, length_encPair]; omega
        simp only [encEdge_apply, length_encPair, encUnary_apply, List.length_replicate] at h1
        dsimp only [B] at h1 h2 ⊢; omega
      · have : B.edges = [] := by change (q.1.1.2.blossoms.getD q.1.2 defaultBlossom).edges = []
                                  rw [hBd]; rfl
        rw [this] at hm; cases hm
    · change (B.edges.getD idx (0, 0)).1 ≤ _ ∧ (B.edges.getD idx (0, 0)).2 ≤ _
      rw [hd]; simp
  have hevenFold := foldlWith_of_bounded_growth (hB'.prod ht) (unary_range' ht)
    (hlbl1.prod hte1) hevenStep
    (growth := fun q => 30 * (encS q).length + 50)
    (by
      refine PolyBounded.of_forall_le 50 1 fun q => ?_
      have : ((encS q).length + 1) ^ 1 = (encS q).length + 1 := pow_one _
      omega)
    (fun q acc st _ => by
      let B := q.1.1.2.blossoms.getD q.1.2 defaultBlossom
      let r := findSubIdx q.1.1.1
        (q.1.1.2.blossoms.set q.1.2 { B with active := false }) B.subs q.2.2 / 2 - st
      let sS := B.subs.getD (2 * r - 1) 0
      let sT := B.subs.getD (2 * r - 2) 0
      let e1 := B.edges.getD (2 * r - 1) (0, 0)
      let e2 := B.edges.getD (2 * r - 2) (0, 0)
      have h1 := length_encList_set_le encUnary acc.1 sS 1
      have h2 := length_encList_set_le encUnary (acc.1.set sS 1) sT 2
      have h3 := length_encList_set_le (encOption encEdge) acc.2 sS (some (e1.2, e1.1))
      have h4 := length_encList_set_le (encOption encEdge)
        (acc.2.set sS (some (e1.2, e1.1))) sT (some (e2.2, e2.1))
      have he1 := hBedge_le q (2 * r - 1)
      have he2 := hBedge_le q (2 * r - 2)
      change (encLT (expandEvenStep (B, _) acc st)).length ≤ _
      unfold expandEvenStep
      simp only [encLT, length_encPair, encOption_some, List.length_cons, encEdge_apply,
        encUnary_apply, List.length_replicate] at h1 h2 h3 h4 ⊢
      dsimp only [B, r, sS, sT, e1, e2] at h1 h2 h3 h4 he1 he2 ⊢; omega)
  have hoddFold := foldlWith_of_bounded_growth (hB'.prod ht)
    (unary_range' (unary_sub' hk ht)) (hlbl1.prod hte1) hoddStep
    (growth := fun q => 30 * (encS q).length + 50)
    (by
      refine PolyBounded.of_forall_le 50 1 fun q => ?_
      have : ((encS q).length + 1) ^ 1 = (encS q).length + 1 := pow_one _
      omega)
    (fun q acc st _ => by
      let B := q.1.1.2.blossoms.getD q.1.2 defaultBlossom
      let r := findSubIdx q.1.1.1
        (q.1.1.2.blossoms.set q.1.2 { B with active := false }) B.subs q.2.2 / 2 + st
      let sS := B.subs.getD (2 * r + 2) 0
      let sT := B.subs.getD ((2 * r + 3) % B.subs.length) 0
      let e1 := B.edges.getD (2 * r + 1) (0, 0)
      let e2 := B.edges.getD (2 * r + 2) (0, 0)
      have h1 := length_encList_set_le encUnary acc.1 sS 1
      have h2 := length_encList_set_le encUnary (acc.1.set sS 1) sT 2
      have h3 := length_encList_set_le (encOption encEdge) acc.2 sS (some (e1.1, e1.2))
      have h4 := length_encList_set_le (encOption encEdge)
        (acc.2.set sS (some (e1.1, e1.2))) sT (some (e2.1, e2.2))
      have he1 := hBedge_le q (2 * r + 1)
      have he2 := hBedge_le q (2 * r + 2)
      change (encLT (expandOddStep (B, _) acc st)).length ≤ _
      unfold expandOddStep
      simp only [encLT, length_encPair, encOption_some, List.length_cons, encEdge_apply,
        encUnary_apply, List.length_replicate] at h1 h2 h3 h4 ⊢
      dsimp only [B, r, sS, sT, e1, e2] at h1 h2 h3 h4 he1 he2 ⊢; omega)
  have hltFin := ComputableInPolyTime.ite
    (unary_beq (computableInPolyTime_unary_mod' hj (const 2)) (const 0))
    hevenFold hoddFold
  have hsome := encEdmondsState_mk_polyTime (encEdmondsState_mate_polyTime hs')
    (encEdmondsState_y_polyTime hs') hbloss'' htop'' hltFin.fst' hltFin.snd'
    (encEdmondsState_augmented_polyTime hs')
  let someBody : ((ℕ × EdmondsState) × ℕ) → (ℕ × ℕ) → EdmondsState := fun p pe =>
    let B := p.1.2.blossoms.getD p.2 defaultBlossom
    let blossoms' := p.1.2.blossoms.set p.2 { B with active := false }
    let top' := B.subs.foldl (expandRestoreTopStep (p.1.1, blossoms')) p.1.2.top
    let lbl0 := B.subs.foldl (fun l sub => l.set sub 0) (p.1.2.label.set (p.1.1 + p.2) 0)
    let te0 := B.subs.foldl (fun t sub => t.set sub none) (p.1.2.treeEdge.set (p.1.1 + p.2) none)
    let j := findSubIdx p.1.1 blossoms' B.subs pe.2
    let sJ := B.subs.getD j 0
    let lbl1 := lbl0.set sJ 2
    let te1 := te0.set sJ (some (pe.1, pe.2))
    let k := B.subs.length / 2
    let t := j / 2
    let lt := if j % 2 == 0 then
        (List.range t).foldl (expandEvenStep (B, t)) (lbl1, te1)
      else
        (List.range (k - t)).foldl (expandOddStep (B, t)) (lbl1, te1)
    { mate := p.1.2.mate, y := p.1.2.y, blossoms := blossoms', top := top',
      label := lt.1, treeEdge := lt.2, augmented := p.1.2.augmented }
  have hsome' : ComputableInPolyTime (fun q : ((ℕ × EdmondsState) × ℕ) × (ℕ × ℕ) =>
      someBody q.1 q.2) (encPair encIn encEdge) encEdmondsState := hsome
  have hopt := optionElimWithInput (body := someBody) hteLook hnone hsome'
  have hEq : (fun p : (ℕ × EdmondsState) × ℕ =>
      (p.1.2.treeEdge.getD (p.1.1 + p.2) none).elim
        ({ mate := p.1.2.mate, y := p.1.2.y,
           blossoms := p.1.2.blossoms.set p.2
             { p.1.2.blossoms.getD p.2 defaultBlossom with active := false },
           top := (p.1.2.blossoms.getD p.2 defaultBlossom).subs.foldl
             (expandRestoreTopStep (p.1.1, p.1.2.blossoms.set p.2
               { p.1.2.blossoms.getD p.2 defaultBlossom with active := false }))
             p.1.2.top,
           label := (p.1.2.blossoms.getD p.2 defaultBlossom).subs.foldl
             (fun l sub => l.set sub 0) (p.1.2.label.set (p.1.1 + p.2) 0),
           treeEdge := (p.1.2.blossoms.getD p.2 defaultBlossom).subs.foldl
             (fun t sub => t.set sub none) (p.1.2.treeEdge.set (p.1.1 + p.2) none),
           augmented := p.1.2.augmented })
        (someBody p)) =
      (fun p : (ℕ × EdmondsState) × ℕ => expandStep p.1.1 p.1.2 p.2) := by
    funext ⟨⟨n, s⟩, idx⟩
    simp only [expandStep_eq]; dsimp only [expandRestoreTopStep, someBody]
    cases s.treeEdge.getD (n + idx) none with
    | none => rfl
    | some pe =>
      rcases pe with ⟨p, entry⟩; simp only [Option.elim_some]
      split_ifs
      · have hf : expandEvenStep = fun (par : Blossom × ℕ)
            (acc : List ℕ × List (Option (ℕ × ℕ))) (step : ℕ) =>
            let r := par.2 - step
            let sS := par.1.subs.getD (2 * r - 1) 0
            let sT := par.1.subs.getD (2 * r - 2) 0
            let e1 := par.1.edges.getD (2 * r - 1) (0, 0)
            let e2 := par.1.edges.getD (2 * r - 2) (0, 0)
            ((acc.1.set sS 1).set sT 2,
              (acc.2.set sS (some (e1.2, e1.1))).set sT (some (e2.2, e2.1))) := rfl
        rw [hf]; dsimp only
        generalize (List.range _).foldl _ _ = res; cases res; rfl
      · have hf : expandOddStep = fun (par : Blossom × ℕ)
            (acc : List ℕ × List (Option (ℕ × ℕ))) (step : ℕ) =>
            let r := par.2 + step
            let L := par.1.subs.length
            let sS := par.1.subs.getD (2 * r + 2) 0
            let sT := par.1.subs.getD ((2 * r + 3) % L) 0
            let e1 := par.1.edges.getD (2 * r + 1) (0, 0)
            let e2 := par.1.edges.getD (2 * r + 2) (0, 0)
            ((acc.1.set sS 1).set sT 2,
              (acc.2.set sS (some (e1.1, e1.2))).set sT (some (e2.1, e2.2))) := rfl
        rw [hf]; dsimp only
        generalize (List.range _).foldl _ _ = res; cases res; rfl
  exact Eq.subst (motive := fun f => ComputableInPolyTime f encIn encEdmondsState) hEq hopt

/-- `isTopBlossom` is computable in polynomial time. -/
theorem computableInPolyTime_isTopBlossom :
    ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ => isTopBlossom p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encEdmondsState) encUnary) encBool := by
  let encP := encPair encUnary encEdmondsState
  let encIn := encPair encP encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ => p.1.1) encIn encUnary :=
    (fst encUnary encEdmondsState).comp (fst encP encUnary)
  have hs : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ => p.1.2)
      encIn encEdmondsState :=
    (snd encUnary encEdmondsState).comp (fst encP encUnary)
  have hb : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ => p.2) encIn encUnary :=
    snd encP encUnary
  exact anyWithInput (unary_range' hn)
    (unary_eq'
      (computableInPolyTime_listGetDSelf
        (encEdmondsState_top_polyTime (hs.comp (fst encIn encUnary))) (snd encIn encUnary))
      (hb.comp (fst encIn encUnary)))

/-- Optional integer minimum helper matching `computeDelta`. -/
@[expose] def optMinInt (a b : Option ℤ) : Option ℤ :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => some (min x y)

private lemma computableInPolyTime_optMinInt :
    ComputableInPolyTime (fun p : Option ℤ × Option ℤ => optMinInt p.1 p.2)
      (encPair (encOption encIntBin) (encOption encIntBin)) (encOption encIntBin) := by
  let encIn := encPair (encOption encIntBin) (encOption encIntBin)
  let encQ := encPair encIn encIntBin
  have h1 : ComputableInPolyTime (fun p : Option ℤ × Option ℤ => p.1) encIn (encOption encIntBin) :=
    fst (encOption encIntBin) (encOption encIntBin)
  have h2 : ComputableInPolyTime (fun p : Option ℤ × Option ℤ => p.2) encIn (encOption encIntBin) :=
    snd (encOption encIntBin) (encOption encIntBin)
  have h2' : ComputableInPolyTime (fun q : (Option ℤ × Option ℤ) × ℤ => q.1.2)
      encQ (encOption encIntBin) := h2.comp (fst encIn encIntBin)
  have hx' : ComputableInPolyTime (fun q : (Option ℤ × Option ℤ) × ℤ => q.2) encQ encIntBin :=
    snd encIn encIntBin
  have hinner : ComputableInPolyTime (fun q : (Option ℤ × Option ℤ) × ℤ =>
      q.1.2.elim (some q.2) fun y => some (min q.2 y)) encQ (encOption encIntBin) :=
    optionElimWithInput (body := fun (q : (Option ℤ × Option ℤ) × ℤ) (y : ℤ) => some (min q.2 y))
      h2' ((optionSome encIntBin).comp hx')
      ((optionSome encIntBin).comp
        (computableInPolyTime_intBin_min' (hx'.comp (fst encQ encIntBin)) (snd encQ encIntBin)))
  have h := optionElimWithInput
    (body := fun (p : Option ℤ × Option ℤ) (x : ℤ) => p.2.elim (some x) fun y => some (min x y))
    h1 h2 hinner
  have hEq : (fun p : Option ℤ × Option ℤ =>
      p.1.elim p.2 fun x => p.2.elim (some x) fun y => some (min x y)) =
      fun p => optMinInt p.1 p.2 := by
    funext ⟨a, b⟩; cases a <;> cases b <;> rfl
  exact Eq.subst (motive := fun f => ComputableInPolyTime f encIn (encOption encIntBin)) hEq h

private lemma length_encOption_optMinInt (a b : Option ℤ) :
    (encOption encIntBin (optMinInt a b)).length ≤
      max (encOption encIntBin a).length (encOption encIntBin b).length := by
  cases a with
  | none => exact le_max_right _ _
  | some x =>
    cases b with
    | none => exact le_max_left _ _
    | some y =>
      dsimp only [optMinInt]
      by_cases h : x ≤ y
      · rw [min_eq_left h]; exact le_max_left _ _
      · rw [min_eq_right (le_of_not_ge h)]; exact le_max_right _ _

/-- `computeDelta` is computable in polynomial time. -/
theorem computableInPolyTime_computeDelta :
    ComputableInPolyTime
      (fun p : (ℕ × List (List ℤ)) × EdmondsState => computeDelta p.1.1 (intCostAt p.1.2) p.2)
      (encPair (encPair encUnary encIntTable) encEdmondsState) (encOption encIntBin) := by
  let encC := encPair encUnary encIntTable
  let encIn := encPair encC encEdmondsState
  have hn : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × EdmondsState => p.1.1)
      encIn encUnary := (fst encUnary encIntTable).comp (fst encC encEdmondsState)
  have hc : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × EdmondsState => p.1.2)
      encIn encIntTable := (snd encUnary encIntTable).comp (fst encC encEdmondsState)
  have hs : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × EdmondsState => p.2)
      encIn encEdmondsState := snd encC encEdmondsState
  let encInnerPar := encPair encIn encUnary
  let innerStep : (((ℕ × List (List ℤ)) × EdmondsState) × ℕ) → Option ℤ → ℕ → Option ℤ :=
    fun par acc2 v =>
      let bu := par.1.2.top.getD par.2 par.2
      let bv := par.1.2.top.getD v v
      if bu != bv then
        let lv := par.1.2.label.getD bv 0
        let rc := intCostAt par.1.1.2 par.2 v - par.1.2.y.getD par.2 0 - par.1.2.y.getD v 0
        if lv == 0 then optMinInt acc2 (some rc)
        else if lv == 1 then optMinInt acc2 (some (rc / 2))
        else acc2
      else acc2
  have hinnerStep : ComputableInPolyTime
      (fun w : ((((ℕ × List (List ℤ)) × EdmondsState) × ℕ) × Option ℤ) × ℕ =>
        innerStep w.1.1 w.1.2 w.2)
      (encPair (encPair encInnerPar (encOption encIntBin)) encUnary) (encOption encIntBin) := by
    unfold innerStep
    have hpar := (fst encInnerPar (encOption encIntBin)).comp
      (fst (encPair encInnerPar (encOption encIntBin)) encUnary)
    have hacc := (snd encInnerPar (encOption encIntBin)).comp
      (fst (encPair encInnerPar (encOption encIntBin)) encUnary)
    have hv := snd (encPair encInnerPar (encOption encIntBin)) encUnary
    have hc' := hc.comp ((fst encIn encUnary).comp hpar)
    have hs' := hs.comp ((fst encIn encUnary).comp hpar)
    have hu := (snd encIn encUnary).comp hpar
    have hbu := computableInPolyTime_listGetDSelf (encEdmondsState_top_polyTime hs') hu
    have hbv := computableInPolyTime_listGetDSelf (encEdmondsState_top_polyTime hs') hv
    have hlv := listGetDWithInput (encEdmondsState_label_polyTime hs') hbv 0
    have hrc := intBin_sub'
      (intBin_sub' (computableInPolyTime_intCostAt hc' hu hv)
        (listGetDWithInput (encEdmondsState_y_polyTime hs') hu 0))
      (listGetDWithInput (encEdmondsState_y_polyTime hs') hv 0)
    have hrc2 := computableInPolyTime_intBin_div2.comp hrc
    have hbranch := ComputableInPolyTime.ite (unary_beq hlv (const 0))
      (computableInPolyTime_optMinInt.comp (hacc.prod ((optionSome encIntBin).comp hrc)))
      (ComputableInPolyTime.ite (unary_beq hlv (const 1))
        (computableInPolyTime_optMinInt.comp (hacc.prod ((optionSome encIntBin).comp hrc2)))
        hacc)
    exact ComputableInPolyTime.ite (bool_not.comp (unary_beq hbu hbv)) hbranch hacc
  have hrc_len : ∀ (p : (ℕ × List (List ℤ)) × EdmondsState) (u v : ℕ),
      (encIntBin (intCostAt p.1.2 u v - p.2.y.getD u 0 - p.2.y.getD v 0)).length ≤
        (encIn p).length + 6 := by
    intro p u v
    have hcL : (intCostAt p.1.2 u v).natAbs.size ≤ (encIn p).length := by
      simp only [intCostAt_eq]
      rcases getD_mem_or_default p.1.2 u [] with hr | hdr
      · rcases getD_mem_or_default (p.1.2.getD u []) v 0 with hz | hdz
        · have h1 := SizedListEncoding.length_elem_le (encA := encIntBin)
            (encL := encList encIntBin) _ _ hz
          have h2 := SizedListEncoding.length_elem_le (encA := encList encIntBin)
            (encL := encIntTable) _ _ hr
          have h3 : (encIntTable p.1.2).length ≤ (encIn p).length := by
            simp only [encIn, encC, length_encPair]; omega
          rw [length_encIntBin] at h1; omega
        · rw [hdz]; simp
      · rw [hdr]; simp
    have hyL : ∀ w, (p.2.y.getD w 0).natAbs.size ≤ (encIn p).length := fun w => by
      rcases getD_mem_or_default p.2.y w 0 with hz | hdz
      · have h1 := SizedListEncoding.length_elem_le (encA := encIntBin)
          (encL := encList encIntBin) _ _ hz
        have h2 := encEdmondsState_y_length_le p.2
        have h3 : (encEdmondsState p.2).length ≤ (encIn p).length := by
          simp only [encIn, length_encPair]; omega
        rw [length_encIntBin] at h1; omega
      · rw [hdz]; simp
    rw [length_encIntBin]
    have h1 := Int.size_natAbs_sub_le (intCostAt p.1.2 u v - p.2.y.getD u 0) (p.2.y.getD v 0)
    have h2 := Int.size_natAbs_sub_le (intCostAt p.1.2 u v) (p.2.y.getD u 0)
    have hyu := hyL u; have hyv := hyL v
    omega
  have hdiv2_len : ∀ z : ℤ, (encIntBin (z / 2)).length ≤ (encIntBin z).length + 1 := by
    intro z
    rw [length_encIntBin, length_encIntBin]
    have hle : (z / 2).natAbs ≤ z.natAbs + 1 := by omega
    have h1 : z.natAbs < 2 ^ z.natAbs.size := Nat.size_le.mp le_rfl
    have h2 : (z / 2).natAbs < 2 ^ (z.natAbs.size + 1) := by
      rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := z.natAbs.size); omega
    have hs := Nat.size_le.mpr h2
    omega
  let outerStep : ((ℕ × List (List ℤ)) × EdmondsState) → Option ℤ → ℕ → Option ℤ :=
    fun p acc u =>
      if p.2.label.getD (p.2.top.getD u u) 0 == 1 then
        (List.range p.1.1).foldl (innerStep (p, u)) acc
      else acc
  have houterStep : ComputableInPolyTime
      (fun w : (((ℕ × List (List ℤ)) × EdmondsState) × Option ℤ) × ℕ =>
        outerStep w.1.1 w.1.2 w.2)
      (encPair (encPair encIn (encOption encIntBin)) encUnary) (encOption encIntBin) := by
    let encW := encPair (encPair encIn (encOption encIntBin)) encUnary
    have hp : ComputableInPolyTime (fun w : _ × ℕ => w.1.1) encW encIn :=
      (fst encIn (encOption encIntBin)).comp (fst (encPair encIn (encOption encIntBin)) encUnary)
    have hacc : ComputableInPolyTime (fun w : _ × ℕ => w.1.2) encW (encOption encIntBin) :=
      (snd encIn (encOption encIntBin)).comp (fst (encPair encIn (encOption encIntBin)) encUnary)
    have hu : ComputableInPolyTime (fun w : _ × ℕ => w.2) encW encUnary :=
      snd (encPair encIn (encOption encIntBin)) encUnary
    have hn' := hn.comp hp
    have hs' := hs.comp hp
    have hcond := unary_beq
      (listGetDWithInput (encEdmondsState_label_polyTime hs')
        (computableInPolyTime_listGetDSelf (encEdmondsState_top_polyTime hs') hu) 0)
      (const 1)
    have hinner := foldlWith_spec (encIn := encW) (encP := encInnerPar) (encA := encUnary)
      (encB := encOption encIntBin) (encL := encList encUnary)
      (par := fun w => (w.1.1, w.2)) (list := fun w => List.range w.1.1.1.1)
      (init := fun w => w.1.2) (step := innerStep)
      (hp.prod hu) (unary_range' hn') hacc hinnerStep
      (fun w _ st => (encOption encIntBin st).length ≤
        max (encOption encIntBin w.1.2).length ((encIn w.1.1).length + 8))
      (fun _ => le_max_left _ _)
      (fun w _ st v _ hst => by
        unfold innerStep; dsimp only
        have hr := hrc_len w.1.1 w.2 v
        have hd := hdiv2_len (intCostAt w.1.1.1.2 w.2 v - w.1.1.2.y.getD w.2 0 - w.1.1.2.y.getD v 0)
        split_ifs
        · exact (length_encOption_optMinInt st _).trans (max_le hst (by
            simp only [encOption_some, List.length_cons]; omega))
        · exact (length_encOption_optMinInt st _).trans (max_le hst (by
            simp only [encOption_some, List.length_cons]; omega))
        · exact hst
        · exact hst)
      (size := fun w => (encW w).length + 8)
      (by
        refine PolyBounded.of_forall_le 8 1 fun w => ?_
        have : ((encW w).length + 1) ^ 1 = (encW w).length + 1 := pow_one _
        omega)
      (fun w _ st _ hst => by
        have h1 : (encOption encIntBin w.1.2).length ≤ (encW w).length := by
          simp only [encW, length_encPair]; omega
        have h2 : (encIn w.1.1).length ≤ (encW w).length := by
          simp only [encW, length_encPair]; omega
        omega)
    exact ComputableInPolyTime.ite hcond hinner.1 hacc
  have hdEdges := foldlWith_spec (encIn := encIn) (encP := encIn) (encA := encUnary)
    (encB := encOption encIntBin) (encL := encList encUnary)
    (par := id) (list := fun p => List.range p.1.1) (init := fun _ => none) (step := outerStep)
    id' (unary_range' hn) (const (encOut := encOption encIntBin) none) houterStep
    (fun p _ st => (encOption encIntBin st).length ≤ (encIn p).length + 8)
    (fun _ => by simp [encOption_none])
    (fun p _ st u _ hst => by
      unfold outerStep
      split_ifs
      · have haux : ∀ (vs : List ℕ) (acc : Option ℤ),
            (encOption encIntBin acc).length ≤ (encIn p).length + 8 →
            (encOption encIntBin (vs.foldl (innerStep (p, u)) acc)).length ≤
              (encIn p).length + 8 := by
          intro vs
          induction vs with
          | nil => intro acc h; exact h
          | cons v rest ih =>
            intro acc hacc
            simp only [List.foldl_cons]
            refine ih _ ?_
            unfold innerStep; dsimp only
            have hr := hrc_len p u v
            have hd := hdiv2_len (intCostAt p.1.2 u v - p.2.y.getD u 0 - p.2.y.getD v 0)
            split_ifs
            · exact (length_encOption_optMinInt acc _).trans (max_le hacc (by
                simp only [encOption_some, List.length_cons]; omega))
            · exact (length_encOption_optMinInt acc _).trans (max_le hacc (by
                simp only [encOption_some, List.length_cons]; omega))
            · exact hacc
            · exact hacc
        exact haux _ st hst
      · exact hst)
    (size := fun p => (encIn p).length + 8)
    (by
      refine PolyBounded.of_forall_le 8 1 fun p => ?_
      have : ((encIn p).length + 1) ^ 1 = (encIn p).length + 1 := pow_one _
      omega)
    (fun _ _ _ _ h => h)
  let blossStep : (ℕ × EdmondsState) → Option ℤ → ℕ → Option ℤ := fun p acc idx =>
    let bId := p.1 + idx
    if isTopBlossom p.1 p.2 bId && p.2.label.getD bId 0 == 2 then
      optMinInt acc (some ((p.2.blossoms.getD idx defaultBlossom).dual / 2))
    else acc
  have hblossStep : ComputableInPolyTime
      (fun w : ((ℕ × EdmondsState) × Option ℤ) × ℕ => blossStep w.1.1 w.1.2 w.2)
      (encPair (encPair (encPair encUnary encEdmondsState) (encOption encIntBin)) encUnary)
      (encOption encIntBin) := by
    unfold blossStep
    have hp := (fst (encPair encUnary encEdmondsState) (encOption encIntBin)).comp
      (fst (encPair (encPair encUnary encEdmondsState) (encOption encIntBin)) encUnary)
    have hacc := (snd (encPair encUnary encEdmondsState) (encOption encIntBin)).comp
      (fst (encPair (encPair encUnary encEdmondsState) (encOption encIntBin)) encUnary)
    have hidx := snd (encPair (encPair encUnary encEdmondsState) (encOption encIntBin)) encUnary
    have hn' := (fst encUnary encEdmondsState).comp hp
    have hs' := (snd encUnary encEdmondsState).comp hp
    have hbId := unary_add' hn' hidx
    have hcond := bool_and.comp
      ((computableInPolyTime_isTopBlossom.comp (hp.prod hbId)).prod
        (unary_beq (listGetDWithInput (encEdmondsState_label_polyTime hs') hbId 0) (const 2)))
    have hdual2 := computableInPolyTime_intBin_div2.comp
      (encBlossom_dual_polyTime
        (listGetDWithInput (encEdmondsState_blossoms_polyTime hs') hidx defaultBlossom))
    exact ComputableInPolyTime.ite hcond
      (computableInPolyTime_optMinInt.comp (hacc.prod ((optionSome encIntBin).comp hdual2)))
      hacc
  have hfin := foldlWith_spec (encIn := encIn) (encP := encPair encUnary encEdmondsState)
    (encA := encUnary) (encB := encOption encIntBin) (encL := encList encUnary)
    (par := fun p => (p.1.1, p.2)) (list := fun p => List.range p.2.blossoms.length)
    (init := fun p => (List.range p.1.1).foldl (outerStep p) none) (step := blossStep)
    (hn.prod hs)
    (unary_range' ((length_list encBlossom).comp (encEdmondsState_blossoms_polyTime hs)))
    hdEdges.1 hblossStep
    (fun p _ st => (encOption encIntBin st).length ≤ (encIn p).length + 8)
    (fun p => hdEdges.2 p)
    (fun p _ st idx _ hst => by
      unfold blossStep; dsimp only
      split_ifs
      · refine (length_encOption_optMinInt st _).trans (max_le hst ?_)
        have hdL : (encIntBin (p.2.blossoms.getD idx defaultBlossom).dual).length ≤
            (encIn p).length + 2 := by
          rcases getD_mem_or_default p.2.blossoms idx defaultBlossom with hm | hd
          · have h1 := encBlossom_dual_length_le (p.2.blossoms.getD idx defaultBlossom)
            have h2 := SizedListEncoding.length_elem_le (encA := encBlossom)
              (encL := encList encBlossom) p.2.blossoms _ hm
            have h3 := encEdmondsState_blossoms_length_le p.2
            have h4 : (encEdmondsState p.2).length ≤ (encIn p).length := by
              simp only [encIn, length_encPair]; omega
            omega
          · rw [hd]; simp [defaultBlossom_eq]
        have hd2 := hdiv2_len (p.2.blossoms.getD idx defaultBlossom).dual
        simp only [encOption_some, List.length_cons]; omega
      · exact hst)
    (size := fun p => (encIn p).length + 8)
    (by
      refine PolyBounded.of_forall_le 8 1 fun p => ?_
      have : ((encIn p).length + 1) ^ 1 = (encIn p).length + 1 := pow_one _
      omega)
    (fun _ _ _ _ h => h)
  have hEq : (fun p : (ℕ × List (List ℤ)) × EdmondsState =>
      (List.range p.2.blossoms.length).foldl (blossStep (p.1.1, p.2))
        ((List.range p.1.1).foldl (outerStep p) none)) =
      fun p => computeDelta p.1.1 (intCostAt p.1.2) p.2 := by
    funext ⟨⟨n, cTab⟩, s⟩
    unfold outerStep innerStep blossStep optMinInt; simp only [computeDelta_eq]; rfl
  exact Eq.subst (motive := fun f => ComputableInPolyTime f encIn (encOption encIntBin)) hEq hfin.1

/-- `applyDualUpdate` is computable in polynomial time. -/
theorem computableInPolyTime_applyDualUpdate :
    ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℤ => applyDualUpdate p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encEdmondsState) encIntBin) encEdmondsState := by
  let encP := encPair encUnary encEdmondsState
  let encIn := encPair encP encIntBin
  have hn : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℤ => p.1.1) encIn encUnary :=
    (fst encUnary encEdmondsState).comp (fst encP encIntBin)
  have hs : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℤ => p.1.2)
      encIn encEdmondsState :=
    (snd encUnary encEdmondsState).comp (fst encP encIntBin)
  have hδ : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℤ => p.2) encIn encIntBin :=
    snd encP encIntBin
  have hy' : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℤ =>
      (List.range p.1.1).map fun v =>
        let lv := p.1.2.label.getD (p.1.2.top.getD v v) 0
        if lv == 1 then p.1.2.y.getD v 0 + p.2
        else if lv == 2 then p.1.2.y.getD v 0 - p.2
        else p.1.2.y.getD v 0) encIn (encList encIntBin) := by
    refine mapWithInput (unary_range' hn) ?_
    have hs' := hs.comp (fst encIn encUnary)
    have hδ' := hδ.comp (fst encIn encUnary)
    have hv := snd encIn encUnary
    have hlv := listGetDWithInput (encEdmondsState_label_polyTime hs')
      (computableInPolyTime_listGetDSelf (encEdmondsState_top_polyTime hs') hv) 0
    have hyv := listGetDWithInput (encEdmondsState_y_polyTime hs') hv 0
    exact ComputableInPolyTime.ite (unary_beq hlv (const 1)) (intBin_add' hyv hδ')
      (ComputableInPolyTime.ite (unary_beq hlv (const 2)) (intBin_sub' hyv hδ') hyv)
  have hbl' : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℤ =>
      (List.range p.1.2.blossoms.length).map fun idx =>
        let B := p.1.2.blossoms.getD idx defaultBlossom
        let bId := p.1.1 + idx
        if isTopBlossom p.1.1 p.1.2 bId then
          let lb := p.1.2.label.getD bId 0
          if lb == 1 then { B with dual := B.dual + 2 * p.2 }
          else if lb == 2 then { B with dual := B.dual - 2 * p.2 }
          else B
        else B) encIn (encList encBlossom) := by
    refine mapWithInput
      (unary_range' ((length_list encBlossom).comp (encEdmondsState_blossoms_polyTime hs))) ?_
    have hn' := hn.comp (fst encIn encUnary)
    have hs' := hs.comp (fst encIn encUnary)
    have hδ' := hδ.comp (fst encIn encUnary)
    have hidx := snd encIn encUnary
    have hB := listGetDWithInput (encEdmondsState_blossoms_polyTime hs') hidx defaultBlossom
    have hbId := unary_add' hn' hidx
    have hlb := listGetDWithInput (encEdmondsState_label_polyTime hs') hbId 0
    have h2δ := intBin_mul.comp ((const (2 : ℤ)).prod hδ')
    have hBplus := encBlossom_mk_polyTime (encBlossom_subs_polyTime hB)
      (encBlossom_edges_polyTime hB) (encBlossom_verts_polyTime hB)
      (intBin_add' (encBlossom_dual_polyTime hB) h2δ) (encBlossom_active_polyTime hB)
    have hBminus := encBlossom_mk_polyTime (encBlossom_subs_polyTime hB)
      (encBlossom_edges_polyTime hB) (encBlossom_verts_polyTime hB)
      (intBin_sub' (encBlossom_dual_polyTime hB) h2δ) (encBlossom_active_polyTime hB)
    exact ComputableInPolyTime.ite
      (computableInPolyTime_isTopBlossom.comp ((hn'.prod hs').prod hbId))
      (ComputableInPolyTime.ite (unary_beq hlb (const 1)) hBplus
        (ComputableInPolyTime.ite (unary_beq hlb (const 2)) hBminus hB)) hB
  exact encEdmondsState_mk_polyTime
    (encEdmondsState_mate_polyTime hs) hy' hbl'
    (encEdmondsState_top_polyTime hs) (encEdmondsState_label_polyTime hs)
    (encEdmondsState_treeEdge_polyTime hs) (encEdmondsState_augmented_polyTime hs)

/-- `findTightEdge` is computable in polynomial time. -/
theorem computableInPolyTime_findTightEdge :
    ComputableInPolyTime
      (fun p : (ℕ × List (List ℤ)) × EdmondsState => findTightEdge p.1.1 (intCostAt p.1.2) p.2)
      (encPair (encPair encUnary encIntTable) encEdmondsState) (encOption encEdge) := by
  let encC := encPair encUnary encIntTable
  let encIn := encPair encC encEdmondsState
  have hn : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × EdmondsState => p.1.1)
      encIn encUnary := (fst encUnary encIntTable).comp (fst encC encEdmondsState)
  have hc : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × EdmondsState => p.1.2)
      encIn encIntTable := (snd encUnary encIntTable).comp (fst encC encEdmondsState)
  have hs : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × EdmondsState => p.2)
      encIn encEdmondsState := snd encC encEdmondsState
  simp only [findTightEdge_eq]
  refine computableInPolyTime_listFindSomeWithInput (unary_range' hn) ?_
  let encU := encPair encIn encUnary
  have hn' : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.1) encU encUnary :=
    hn.comp (fst encIn encUnary)
  have hc' : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.2) encU encIntTable :=
    hc.comp (fst encIn encUnary)
  have hs' : ComputableInPolyTime (fun q : _ × ℕ => q.1.2) encU encEdmondsState :=
    hs.comp (fst encIn encUnary)
  have hu : ComputableInPolyTime (fun q : _ × ℕ => q.2) encU encUnary := snd encIn encUnary
  have hbu := computableInPolyTime_listGetDSelf (encEdmondsState_top_polyTime hs') hu
  have hlu := listGetDWithInput (encEdmondsState_label_polyTime hs') hbu 0
  refine ComputableInPolyTime.ite (unary_beq hlu (const 1)) ?_
    (const (encOut := encOption encEdge) none)
  refine computableInPolyTime_listFindSomeWithInput (unary_range' hn') ?_
  have hc'' := hc'.comp (fst encU encUnary)
  have hs'' := hs'.comp (fst encU encUnary)
  have hu' := hu.comp (fst encU encUnary)
  have hbu' := hbu.comp (fst encU encUnary)
  have hv := snd encU encUnary
  have hbv := computableInPolyTime_listGetDSelf (encEdmondsState_top_polyTime hs'') hv
  have hlv := listGetDWithInput (encEdmondsState_label_polyTime hs'') hbv 0
  have hrc := intBin_sub'
    (intBin_sub' (computableInPolyTime_intCostAt hc'' hu' hv)
      (listGetDWithInput (encEdmondsState_y_polyTime hs'') hu' 0))
    (listGetDWithInput (encEdmondsState_y_polyTime hs'') hv 0)
  have hcond := bool_and.comp
    ((bool_and.comp
      ((bool_not.comp (unary_beq hbu' hbv)).prod
        (bool_or.comp ((unary_beq hlv (const 0)).prod (unary_beq hlv (const 1)))))).prod
      (beq hrc (const (0 : ℤ))))
  exact ComputableInPolyTime.ite hcond ((optionSome encEdge).comp (hu'.prod hv))
    (const (encOut := encOption encEdge) none)

/-- `findZeroTBlossom` is computable in polynomial time. -/
theorem computableInPolyTime_findZeroTBlossom :
    ComputableInPolyTime (fun p : ℕ × EdmondsState => findZeroTBlossom p.1 p.2)
      (encPair encUnary encEdmondsState) (encOption encUnary) := by
  let encIn := encPair encUnary encEdmondsState
  have hn : ComputableInPolyTime (fun p : ℕ × EdmondsState => p.1) encIn encUnary :=
    fst encUnary encEdmondsState
  have hs : ComputableInPolyTime (fun p : ℕ × EdmondsState => p.2) encIn encEdmondsState :=
    snd encUnary encEdmondsState
  simp only [findZeroTBlossom_eq]
  refine findWithInput
    (unary_range' ((length_list encBlossom).comp (encEdmondsState_blossoms_polyTime hs))) ?_
  have hn' := hn.comp (fst encIn encUnary)
  have hs' := hs.comp (fst encIn encUnary)
  have hidx := snd encIn encUnary
  have hbId := unary_add' hn' hidx
  exact bool_and.comp
    ((bool_and.comp
      ((computableInPolyTime_isTopBlossom.comp ((hn'.prod hs').prod hbId)).prod
        (unary_beq (listGetDWithInput (encEdmondsState_label_polyTime hs') hbId 0) (const 2)))).prod
      (beq (encBlossom_dual_polyTime
        (listGetDWithInput (encEdmondsState_blossoms_polyTime hs') hidx defaultBlossom))
        (const (0 : ℤ))))

private def edmondsTightBranch (p : (ℕ × List (List ℤ)) × EdmondsState) (uv : ℕ × ℕ) :
    EdmondsState :=
  let bv := p.2.top.getD uv.2 uv.2
  if p.2.label.getD bv 0 == 0 then growStep p.1.1 p.2 uv.1 uv.2
  else
    let bu := p.2.top.getD uv.1 uv.1
    if !(treeRoot p.1.1 p.2 bu == treeRoot p.1.1 p.2 bv) then augmentStep p.1.1 p.2 uv.1 uv.2
    else shrinkStep p.1.1 p.2 uv.1 uv.2

private def edmondsNoTightBranch (p : (ℕ × List (List ℤ)) × EdmondsState) : EdmondsState :=
  (findZeroTBlossom p.1.1 p.2).elim
    ((computeDelta p.1.1 (intCostAt p.1.2) p.2).elim p.2 fun δ => applyDualUpdate p.1.1 p.2 δ)
    (fun idx => expandStep p.1.1 p.2 idx)

/-- `edmondsPhaseStep` is computable in polynomial time. -/
theorem computableInPolyTime_edmondsPhaseStep :
    ComputableInPolyTime
      (fun p : (ℕ × List (List ℤ)) × EdmondsState =>
        edmondsPhaseStep p.1.1 (intCostAt p.1.2) p.2)
      (encPair (encPair encUnary encIntTable) encEdmondsState) encEdmondsState := by
  let encC := encPair encUnary encIntTable
  let encIn := encPair encC encEdmondsState
  have hn : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × EdmondsState => p.1.1)
      encIn encUnary := (fst encUnary encIntTable).comp (fst encC encEdmondsState)
  have hs : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × EdmondsState => p.2)
      encIn encEdmondsState := snd encC encEdmondsState
  have htightBranch : ComputableInPolyTime
      (fun q : ((ℕ × List (List ℤ)) × EdmondsState) × (ℕ × ℕ) => edmondsTightBranch q.1 q.2)
      (encPair encIn encEdge) encEdmondsState := by
    let Q := ((ℕ × List (List ℤ)) × EdmondsState) × (ℕ × ℕ)
    let encQ := encPair encIn encEdge
    have hn' : ComputableInPolyTime (fun q : Q => q.1.1.1) encQ encUnary :=
      hn.comp (fst encIn encEdge)
    have hs' : ComputableInPolyTime (fun q : Q => q.1.2) encQ encEdmondsState :=
      hs.comp (fst encIn encEdge)
    have huv : ComputableInPolyTime (fun q : Q => q.2) encQ encEdge :=
      snd encIn encEdge
    have hu : ComputableInPolyTime (fun q : Q => q.2.1) encQ encUnary :=
      (fst encUnary encUnary).comp huv
    have hv : ComputableInPolyTime (fun q : Q => q.2.2) encQ encUnary :=
      (snd encUnary encUnary).comp huv
    have hbu : ComputableInPolyTime (fun q : Q => q.1.2.top.getD q.2.1 q.2.1) encQ encUnary :=
      computableInPolyTime_listGetDSelf (encEdmondsState_top_polyTime hs') hu
    have hbv : ComputableInPolyTime (fun q : Q => q.1.2.top.getD q.2.2 q.2.2) encQ encUnary :=
      computableInPolyTime_listGetDSelf (encEdmondsState_top_polyTime hs') hv
    have hlv : ComputableInPolyTime
        (fun q : Q => q.1.2.label.getD (q.1.2.top.getD q.2.2 q.2.2) 0) encQ encUnary :=
      listGetDWithInput (encEdmondsState_label_polyTime hs') hbv 0
    have hrtu : ComputableInPolyTime
        (fun q : Q => treeRoot q.1.1.1 q.1.2 (q.1.2.top.getD q.2.1 q.2.1)) encQ encUnary :=
      computableInPolyTime_treeRoot.comp ((hn'.prod hs').prod hbu)
    have hrtv : ComputableInPolyTime
        (fun q : Q => treeRoot q.1.1.1 q.1.2 (q.1.2.top.getD q.2.2 q.2.2)) encQ encUnary :=
      computableInPolyTime_treeRoot.comp ((hn'.prod hs').prod hbv)
    have hgrow : ComputableInPolyTime
        (fun q : Q => growStep q.1.1.1 q.1.2 q.2.1 q.2.2) encQ encEdmondsState :=
      Eq.subst (motive := fun fn => ComputableInPolyTime fn encQ encEdmondsState)
        (by funext ⟨⟨⟨n, c⟩, s⟩, ⟨u, v⟩⟩; rfl)
        (computableInPolyTime_growStep.comp ((hn'.prod hs').prod huv))
    have haug : ComputableInPolyTime
        (fun q : Q => augmentStep q.1.1.1 q.1.2 q.2.1 q.2.2) encQ encEdmondsState :=
      Eq.subst (motive := fun fn => ComputableInPolyTime fn encQ encEdmondsState)
        (by funext ⟨⟨⟨n, c⟩, s⟩, ⟨u, v⟩⟩; rfl)
        (computableInPolyTime_augmentStep.comp ((hn'.prod hs').prod huv))
    have hshr : ComputableInPolyTime
        (fun q : Q => shrinkStep q.1.1.1 q.1.2 q.2.1 q.2.2) encQ encEdmondsState :=
      Eq.subst (motive := fun fn => ComputableInPolyTime fn encQ encEdmondsState)
        (by funext ⟨⟨⟨n, c⟩, s⟩, ⟨u, v⟩⟩; rfl)
        (computableInPolyTime_shrinkStep.comp ((hn'.prod hs').prod huv))
    have hres := ComputableInPolyTime.ite (unary_beq hlv (const 0)) hgrow
      (ComputableInPolyTime.ite (bool_not.comp (unary_beq hrtu hrtv)) haug hshr)
    exact Eq.subst (motive := fun fn => ComputableInPolyTime fn encQ encEdmondsState)
      (by funext ⟨⟨⟨n, c⟩, s⟩, ⟨u, v⟩⟩; rfl) hres
  have hnoTight : ComputableInPolyTime edmondsNoTightBranch encIn encEdmondsState := by
    have hdualStep : ComputableInPolyTime
        (fun q : ((ℕ × List (List ℤ)) × EdmondsState) × ℤ =>
          applyDualUpdate q.1.1.1 q.1.2 q.2)
        (encPair encIn encIntBin) encEdmondsState :=
      Eq.subst
        (motive := fun fn => ComputableInPolyTime fn (encPair encIn encIntBin) encEdmondsState)
        (by funext ⟨⟨⟨n, c⟩, s⟩, δ⟩; rfl)
        (computableInPolyTime_applyDualUpdate.comp
          (((hn.comp (fst encIn encIntBin)).prod (hs.comp (fst encIn encIntBin))).prod
            (snd encIn encIntBin)))
    have hdualBranch : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × EdmondsState =>
        (computeDelta p.1.1 (intCostAt p.1.2) p.2).elim p.2 fun δ => applyDualUpdate p.1.1 p.2 δ)
        encIn encEdmondsState :=
      optionElimWithInput
        (body := fun (p : (ℕ × List (List ℤ)) × EdmondsState) (δ : ℤ) =>
          applyDualUpdate p.1.1 p.2 δ)
        computableInPolyTime_computeDelta hs hdualStep
    have hexpStep : ComputableInPolyTime
        (fun q : ((ℕ × List (List ℤ)) × EdmondsState) × ℕ =>
          expandStep q.1.1.1 q.1.2 q.2)
        (encPair encIn encUnary) encEdmondsState :=
      Eq.subst
        (motive := fun fn => ComputableInPolyTime fn (encPair encIn encUnary) encEdmondsState)
        (by funext ⟨⟨⟨n, c⟩, s⟩, idx⟩; rfl)
        (computableInPolyTime_expandStep.comp
          (((hn.comp (fst encIn encUnary)).prod (hs.comp (fst encIn encUnary))).prod
            (snd encIn encUnary)))
    exact Eq.subst (motive := fun fn => ComputableInPolyTime fn encIn encEdmondsState)
      (by funext ⟨⟨n, c⟩, s⟩; rfl)
      (optionElimWithInput
        (body := fun (p : (ℕ × List (List ℤ)) × EdmondsState) (idx : ℕ) => expandStep p.1.1 p.2 idx)
        (computableInPolyTime_findZeroTBlossom.comp (hn.prod hs)) hdualBranch hexpStep)
  have hbody := optionElimWithInput (body := edmondsTightBranch)
    computableInPolyTime_findTightEdge hnoTight htightBranch
  have hfull := ComputableInPolyTime.ite (encEdmondsState_augmented_polyTime hs) hs hbody
  have hEq : (fun p : (ℕ × List (List ℤ)) × EdmondsState =>
      if p.2.augmented = true then p.2
      else (findTightEdge p.1.1 (intCostAt p.1.2) p.2).elim
        (edmondsNoTightBranch p) (edmondsTightBranch p)) =
      fun p => edmondsPhaseStep p.1.1 (intCostAt p.1.2) p.2 := by
    funext ⟨⟨n, cTab⟩, s⟩
    simp only [edmondsPhaseStep_eq]
    cases s.augmented with
    | true => rfl
    | false =>
      cases findTightEdge n (intCostAt cTab) s with
      | some uv =>
        rcases uv with ⟨u, v⟩
        simp only [Option.elim_some, edmondsTightBranch, _root_.bne]
      | none =>
        simp only [Option.elim_none, edmondsNoTightBranch]
        cases findZeroTBlossom n s with
        | some idx => simp only [Option.elim_some]
        | none =>
          simp only [Option.elim_none]
          cases computeDelta n (intCostAt cTab) s <;> rfl
  exact Eq.subst (motive := fun f => ComputableInPolyTime f encIn encEdmondsState) hEq hfull

end Papers.arxiv_2311_17010
