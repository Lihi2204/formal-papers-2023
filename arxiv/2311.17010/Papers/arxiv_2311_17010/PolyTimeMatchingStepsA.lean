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

public import Papers.arxiv_2311_17010.PolyTimeMatchingEnc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_17010.WeightedMatchingInv

/-!
# Polynomial-Time Certificates for Edmonds' Matching Subroutines (Part A)

Certifies `vertsOf`, `findSubIdx`, `rerootStep`, `rerootPass`, `pathToRootAux`, `pathToRoot`,
`treeRoot`, `findOutMatchedBase`, `initPhase`, `growStep`, `collectPathAug`, `augmentStep`, and
`shrinkStep` under `Turing.MultiTapeTM.ComputableInPolyTime`.

## Main results

* `Papers.arxiv_2311_17010.computableInPolyTime_vertsOf`,
  `computableInPolyTime_findSubIdx`, `computableInPolyTime_rerootPass`,
  `computableInPolyTime_pathToRoot`, `computableInPolyTime_treeRoot`,
  `computableInPolyTime_initPhase`, `computableInPolyTime_growStep`,
  `computableInPolyTime_augmentStep`, `computableInPolyTime_shrinkStep`.
-/

public section

namespace Papers.arxiv_2311_17010

open Turing.MultiTapeTM ComputableInPolyTime

/-- `vertsOf` is computable in polynomial time. -/
theorem computableInPolyTime_vertsOf :
    ComputableInPolyTime (fun p : (ℕ × List Blossom) × ℕ => vertsOf p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encBlossom)) encUnary) (encList encUnary) := by
  let encP := encPair encUnary (encList encBlossom)
  let encIn := encPair encP encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × List Blossom) × ℕ => p.1.1) encIn encUnary :=
    (fst encUnary (encList encBlossom)).comp (fst encP encUnary)
  have hbl : ComputableInPolyTime (fun p : (ℕ × List Blossom) × ℕ => p.1.2)
      encIn (encList encBlossom) :=
    (snd encUnary (encList encBlossom)).comp (fst encP encUnary)
  have hb : ComputableInPolyTime (fun p : (ℕ × List Blossom) × ℕ => p.2) encIn encUnary :=
    snd encP encUnary
  have hB : ComputableInPolyTime (fun p : (ℕ × List Blossom) × ℕ =>
      (p.1.2.getD (p.2 - p.1.1) defaultBlossom).verts) encIn (encList encUnary) :=
    encBlossom_verts_polyTime (listGetDWithInput hbl (unary_sub' hb hn) defaultBlossom)
  have h := ComputableInPolyTime.ite (unary_lt' hb hn) (cons' hb (const [])) hB
  have hEq : (fun p : (ℕ × List Blossom) × ℕ =>
      if decide (p.2 < p.1.1) = true then [p.2]
      else (p.1.2.getD (p.2 - p.1.1) defaultBlossom).verts) =
      fun p => vertsOf p.1.1 p.1.2 p.2 := by
    funext ⟨⟨n, bl⟩, b⟩; simp only [vertsOf_eq]; by_cases hlt : b < n <;> simp [hlt]
  exact Eq.subst (motive := fun f => ComputableInPolyTime f encIn (encList encUnary)) hEq h

/-- `findSubIdx` is computable in polynomial time. -/
theorem computableInPolyTime_findSubIdx :
    ComputableInPolyTime
      (fun p : ((ℕ × List Blossom) × List ℕ) × ℕ => findSubIdx p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList encBlossom)) (encList encUnary)) encUnary)
      encUnary := by
  let encNB := encPair encUnary (encList encBlossom)
  let encP := encPair encNB (encList encUnary)
  let encIn := encPair encP encUnary
  let encQ := encPair encIn (encPair encUnary encUnary)
  have hnb : ComputableInPolyTime (fun p : ((ℕ × List Blossom) × List ℕ) × ℕ => p.1.1)
      encIn encNB :=
    (fst encNB (encList encUnary)).comp (fst encP encUnary)
  have hsubs : ComputableInPolyTime (fun p : ((ℕ × List Blossom) × List ℕ) × ℕ => p.1.2)
      encIn (encList encUnary) :=
    (snd encNB (encList encUnary)).comp (fst encP encUnary)
  have hx : ComputableInPolyTime (fun p : ((ℕ × List Blossom) × List ℕ) × ℕ => p.2)
      encIn encUnary :=
    snd encP encUnary
  have htest : ComputableInPolyTime
      (fun q : (((ℕ × List Blossom) × List ℕ) × ℕ) × (ℕ × ℕ) =>
        (vertsOf q.1.1.1.1 q.1.1.1.2 q.2.1).contains q.1.2) encQ encBool :=
    computableInPolyTime_listContains
      (computableInPolyTime_vertsOf.comp
        ((hnb.comp (fst encIn (encPair encUnary encUnary))).prod
          ((fst encUnary encUnary).comp (snd encIn (encPair encUnary encUnary)))))
      (hx.comp (fst encIn (encPair encUnary encUnary)))
  have hfind : ComputableInPolyTime (fun p : ((ℕ × List Blossom) × List ℕ) × ℕ =>
      p.1.2.zipIdx.find? fun q => (vertsOf p.1.1.1 p.1.1.2 q.1).contains p.2)
      encIn (encOption (encPair encUnary encUnary)) :=
    findWithInput ((zipIdx encUnary).comp hsubs) htest
  exact optionElimWithInput (body := fun _ q => q.2) hfind (const 0)
    ((snd encUnary encUnary).comp (snd encIn (encPair encUnary encUnary)))

private def rerootInnerStep (par : List ℕ × List (ℕ × ℕ))
    (st : List (Option ℕ) × List (Option ℕ)) (t : ℕ) :
    List (Option ℕ) × List (Option ℕ) :=
  let s1 := par.1.getD (2 * t + 1) 0
  let s2 := par.1.getD (2 * t + 2) 0
  let e := par.2.getD (2 * t + 1) (0, 0)
  ((st.1.set e.1 (some e.2)).set e.2 (some e.1),
    (st.2.set s1 (some e.1)).set s2 (some e.2))

private lemma computableInPolyTime_rerootStep :
    ComputableInPolyTime
      (fun p : (ℕ × (List (Option ℕ) × List Blossom × List (Option ℕ))) × ℕ =>
        rerootStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary
        (encPair (encList (encOption encUnary))
          (encPair (encList encBlossom) (encList (encOption encUnary))))) encUnary)
      (encPair (encList (encOption encUnary))
        (encPair (encList encBlossom) (encList (encOption encUnary)))) := by
  let encOptU := encList (encOption encUnary)
  let encAcc := encPair encOptU (encPair (encList encBlossom) encOptU)
  let encIn := encPair (encPair encUnary encAcc) encUnary
  let encS := encPair encIn encUnary
  have hn : ComputableInPolyTime
      (fun p : (ℕ × (List (Option ℕ) × List Blossom × List (Option ℕ))) × ℕ => p.1.1)
      encIn encUnary :=
    (fst encUnary encAcc).comp (fst (encPair encUnary encAcc) encUnary)
  have hacc : ComputableInPolyTime
      (fun p : (ℕ × (List (Option ℕ) × List Blossom × List (Option ℕ))) × ℕ => p.1.2)
      encIn encAcc :=
    (snd encUnary encAcc).comp (fst (encPair encUnary encAcc) encUnary)
  have hmate : ComputableInPolyTime
      (fun p : (ℕ × (List (Option ℕ) × List Blossom × List (Option ℕ))) × ℕ => p.1.2.1)
      encIn encOptU :=
    (fst encOptU (encPair (encList encBlossom) encOptU)).comp hacc
  have hbl : ComputableInPolyTime
      (fun p : (ℕ × (List (Option ℕ) × List Blossom × List (Option ℕ))) × ℕ => p.1.2.2.1)
      encIn (encList encBlossom) :=
    (fst (encList encBlossom) encOptU).comp
      ((snd encOptU (encPair (encList encBlossom) encOptU)).comp hacc)
  have hneed : ComputableInPolyTime
      (fun p : (ℕ × (List (Option ℕ) × List Blossom × List (Option ℕ))) × ℕ => p.1.2.2.2)
      encIn encOptU :=
    (snd (encList encBlossom) encOptU).comp
      ((snd encOptU (encPair (encList encBlossom) encOptU)).comp hacc)
  have hi : ComputableInPolyTime
      (fun p : (ℕ × (List (Option ℕ) × List Blossom × List (Option ℕ))) × ℕ => p.2)
      encIn encUnary :=
    snd (encPair encUnary encAcc) encUnary
  have hlookup : ComputableInPolyTime
      (fun p : (ℕ × (List (Option ℕ) × List Blossom × List (Option ℕ))) × ℕ =>
        p.1.2.2.2.getD (p.1.1 + p.2) none) encIn (encOption encUnary) :=
    listGetDWithInput hneed (unary_add' hn hi) none
  have hn' : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.1) encS encUnary :=
    hn.comp (fst encIn encUnary)
  have hmate' : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.2.1) encS encOptU :=
    hmate.comp (fst encIn encUnary)
  have hbl' : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.2.2.1) encS (encList encBlossom) :=
    hbl.comp (fst encIn encUnary)
  have hneed' : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.2.2.2) encS encOptU :=
    hneed.comp (fst encIn encUnary)
  have hi' : ComputableInPolyTime (fun q : _ × ℕ => q.1.2) encS encUnary :=
    hi.comp (fst encIn encUnary)
  have hx' : ComputableInPolyTime (fun q : _ × ℕ => q.2) encS encUnary :=
    snd encIn encUnary
  have hB : ComputableInPolyTime
      (fun q : ((ℕ × (List (Option ℕ) × List Blossom × List (Option ℕ))) × ℕ) × ℕ =>
        q.1.1.2.2.1.getD q.1.2 defaultBlossom) encS encBlossom :=
    listGetDWithInput hbl' hi' defaultBlossom
  have hj : ComputableInPolyTime
      (fun q : ((ℕ × (List (Option ℕ) × List Blossom × List (Option ℕ))) × ℕ) × ℕ =>
        findSubIdx q.1.1.1 q.1.1.2.2.1 (q.1.1.2.2.1.getD q.1.2 defaultBlossom).subs q.2)
      encS encUnary :=
    computableInPolyTime_findSubIdx.comp
      (((hn'.prod hbl').prod (encBlossom_subs_polyTime hB)).prod hx')
  have hsubs' : ComputableInPolyTime
      (fun q : ((ℕ × (List (Option ℕ) × List Blossom × List (Option ℕ))) × ℕ) × ℕ =>
        rotateLeft (q.1.1.2.2.1.getD q.1.2 defaultBlossom).subs
          (findSubIdx q.1.1.1 q.1.1.2.2.1 (q.1.1.2.2.1.getD q.1.2 defaultBlossom).subs q.2))
      encS (encList encUnary) :=
    computableInPolyTime_rotateLeft (encBlossom_subs_polyTime hB) hj
  have hedges' : ComputableInPolyTime
      (fun q : ((ℕ × (List (Option ℕ) × List Blossom × List (Option ℕ))) × ℕ) × ℕ =>
        rotateLeft (q.1.1.2.2.1.getD q.1.2 defaultBlossom).edges
          (findSubIdx q.1.1.1 q.1.1.2.2.1 (q.1.1.2.2.1.getD q.1.2 defaultBlossom).subs q.2))
      encS encEdgeList :=
    computableInPolyTime_rotateLeft (encBlossom_edges_polyTime hB) hj
  have hB' : ComputableInPolyTime
      (fun q : ((ℕ × (List (Option ℕ) × List Blossom × List (Option ℕ))) × ℕ) × ℕ =>
        { q.1.1.2.2.1.getD q.1.2 defaultBlossom with
          subs := rotateLeft (q.1.1.2.2.1.getD q.1.2 defaultBlossom).subs
            (findSubIdx q.1.1.1 q.1.1.2.2.1 (q.1.1.2.2.1.getD q.1.2 defaultBlossom).subs q.2)
          edges := rotateLeft (q.1.1.2.2.1.getD q.1.2 defaultBlossom).edges
            (findSubIdx q.1.1.1 q.1.1.2.2.1 (q.1.1.2.2.1.getD q.1.2 defaultBlossom).subs q.2) })
      encS encBlossom :=
    encBlossom_mk_polyTime hsubs' hedges' (encBlossom_verts_polyTime hB)
      (encBlossom_dual_polyTime hB) (encBlossom_active_polyTime hB)
  have hbloss' : ComputableInPolyTime
      (fun q : ((ℕ × (List (Option ℕ) × List Blossom × List (Option ℕ))) × ℕ) × ℕ =>
        q.1.1.2.2.1.set q.1.2
          { q.1.1.2.2.1.getD q.1.2 defaultBlossom with
            subs := rotateLeft (q.1.1.2.2.1.getD q.1.2 defaultBlossom).subs
              (findSubIdx q.1.1.1 q.1.1.2.2.1 (q.1.1.2.2.1.getD q.1.2 defaultBlossom).subs q.2)
            edges := rotateLeft (q.1.1.2.2.1.getD q.1.2 defaultBlossom).edges
              (findSubIdx q.1.1.1 q.1.1.2.2.1 (q.1.1.2.2.1.getD q.1.2 defaultBlossom).subs q.2) })
      encS (encList encBlossom) :=
    computableInPolyTime_listSet hbl' hi' hB'
  have hhead : ComputableInPolyTime
      (fun q : ((ℕ × (List (Option ℕ) × List Blossom × List (Option ℕ))) × ℕ) × ℕ =>
        (rotateLeft (q.1.1.2.2.1.getD q.1.2 defaultBlossom).subs
          (findSubIdx q.1.1.1 q.1.1.2.2.1 (q.1.1.2.2.1.getD q.1.2 defaultBlossom).subs q.2)).head?)
      encS (encOption encUnary) :=
    (computableInPolyTime_listHead? encUnary).comp hsubs'
  have hneed0 : ComputableInPolyTime
      (fun q : ((ℕ × (List (Option ℕ) × List Blossom × List (Option ℕ))) × ℕ) × ℕ =>
        (rotateLeft (q.1.1.2.2.1.getD q.1.2 defaultBlossom).subs
          (findSubIdx q.1.1.1 q.1.1.2.2.1
            (q.1.1.2.2.1.getD q.1.2 defaultBlossom).subs q.2)).head?.elim
          q.1.1.2.2.2 fun s0 => q.1.1.2.2.2.set s0 (some q.2)) encS encOptU :=
    optionElimWithInput (body := fun q s0 => q.1.1.2.2.2.set s0 (some q.2))
      hhead hneed'
      (computableInPolyTime_listSet (hneed'.comp (fst encS encUnary))
        (snd encS encUnary) ((optionSome encUnary).comp (hx'.comp (fst encS encUnary))))
  let encPar := encPair (encList encUnary) encEdgeList
  let encMN := encPair encOptU encOptU
  have hstepF : ComputableInPolyTime
      (fun w : ((List ℕ × List (ℕ × ℕ)) × (List (Option ℕ) × List (Option ℕ))) × ℕ =>
        rerootInnerStep w.1.1 w.1.2 w.2)
      (encPair (encPair encPar encMN) encUnary) encMN := by
    unfold rerootInnerStep
    have hpar := (fst encPar encMN).comp (fst (encPair encPar encMN) encUnary)
    have hst := (snd encPar encMN).comp (fst (encPair encPar encMN) encUnary)
    have ht := snd (encPair encPar encMN) encUnary
    have ht1 := unary_add' (unary_mul' (const 2) ht) (const 1)
    have ht2 := unary_add' (unary_mul' (const 2) ht) (const 2)
    have hs1 := listGetDWithInput ((fst (encList encUnary) encEdgeList).comp hpar) ht1 0
    have hs2 := listGetDWithInput ((fst (encList encUnary) encEdgeList).comp hpar) ht2 0
    have he := listGetDWithInput ((snd (encList encUnary) encEdgeList).comp hpar) ht1 (0, 0)
    have he1 := (fst encUnary encUnary).comp he
    have he2 := (snd encUnary encUnary).comp he
    have hm1 := computableInPolyTime_listSet ((fst encOptU encOptU).comp hst) he1
      ((optionSome encUnary).comp he2)
    have hm2 := computableInPolyTime_listSet hm1 he2 ((optionSome encUnary).comp he1)
    have hn1 := computableInPolyTime_listSet ((snd encOptU encOptU).comp hst) hs1
      ((optionSome encUnary).comp he1)
    have hn2 := computableInPolyTime_listSet hn1 hs2 ((optionSome encUnary).comp he2)
    exact hm2.prod hn2
  have hfold := foldlWith_of_bounded_growth (hsubs'.prod hedges')
    (unary_range' (computableInPolyTime_unary_div'
      ((length_list encUnary).comp hsubs') (const 2)))
    (hmate'.prod hneed0) hstepF
    (growth := fun q => 30 * (encS q).length + 40)
    (by
      refine PolyBounded.of_forall_le 40 1 fun q => ?_
      have : ((encS q).length + 1) ^ 1 = (encS q).length + 1 := pow_one _
      omega)
    (fun q st t _ => by
      let B := q.1.1.2.2.1.getD q.1.2 defaultBlossom
      let j := findSubIdx q.1.1.1 q.1.1.2.2.1 B.subs q.2
      let e := (rotateLeft B.edges j).getD (2 * t + 1) (0, 0)
      have he_le : e.1 ≤ (encS q).length ∧ e.2 ≤ (encS q).length := by
        rcases getD_mem_or_default (rotateLeft B.edges j) (2 * t + 1) (0, 0) with hmem | hdef
        · have hmemB : e ∈ B.edges := (perm_rotateLeft B.edges j).subset hmem
          have h1 := SizedListEncoding.length_elem_le (encA := encEdge) (encL := encEdgeList)
            B.edges e hmemB
          have h2 := encBlossom_edges_length_le B
          have h3 : (encBlossom B).length ≤ (encList encBlossom q.1.1.2.2.1).length := by
            rcases getD_mem_or_default q.1.1.2.2.1 q.1.2 defaultBlossom with hBm | hBd
            · exact SizedListEncoding.length_elem_le (encA := encBlossom)
                (encL := encList encBlossom) q.1.1.2.2.1 B hBm
            · have : B.edges = [] := by
                change (q.1.1.2.2.1.getD q.1.2 defaultBlossom).edges = []; rw [hBd]; rfl
              rw [this] at hmemB; cases hmemB
          have h4 : (encList encBlossom q.1.1.2.2.1).length ≤ (encS q).length := by
            simp only [encS, encIn, encAcc, length_encPair]; omega
          simp only [encEdge_apply, length_encPair, encUnary_apply, List.length_replicate] at h1
          omega
        · have he0 : e = (0, 0) := hdef
          rw [he0]; simp
      have hm1 := length_encList_set_le (encOption encUnary) st.1 e.1 (some e.2)
      have hm2 := length_encList_set_le (encOption encUnary)
        (st.1.set e.1 (some e.2)) e.2 (some e.1)
      have hn1 := length_encList_set_le (encOption encUnary) st.2
        ((rotateLeft B.subs j).getD (2 * t + 1) 0) (some e.1)
      have hn2 := length_encList_set_le (encOption encUnary)
        (st.2.set ((rotateLeft B.subs j).getD (2 * t + 1) 0) (some e.1))
        ((rotateLeft B.subs j).getD (2 * t + 2) 0) (some e.2)
      change (encMN (rerootInnerStep (rotateLeft B.subs j, rotateLeft B.edges j) st t)).length ≤ _
      dsimp only [rerootInnerStep, encMN, encOptU, e] at hm1 hm2 hn1 hn2 he_le ⊢
      simp only [length_encPair, encOption_some, List.length_cons,
        encUnary_apply, List.length_replicate] at hm1 hm2 hn1 hn2 ⊢
      omega)
  have hbody : ComputableInPolyTime
      (fun q : ((ℕ × (List (Option ℕ) × List Blossom × List (Option ℕ))) × ℕ) × ℕ =>
        let B := q.1.1.2.2.1.getD q.1.2 defaultBlossom
        let j := findSubIdx q.1.1.1 q.1.1.2.2.1 B.subs q.2
        let subs' := rotateLeft B.subs j
        let edges' := rotateLeft B.edges j
        let need0 := subs'.head?.elim q.1.1.2.2.2 fun s0 => q.1.1.2.2.2.set s0 (some q.2)
        let res := (List.range (subs'.length / 2)).foldl (rerootInnerStep (subs', edges'))
          (q.1.1.2.1, need0)
        (res.1, q.1.1.2.2.1.set q.1.2 { B with subs := subs', edges := edges' }, res.2))
      encS encAcc :=
    hfold.fst'.prod (hbloss'.prod hfold.snd')
  have hopt := optionElimWithInput
    (body := fun (p : (ℕ × (List (Option ℕ) × List Blossom × List (Option ℕ))) × ℕ) (x : ℕ) =>
      let B := p.1.2.2.1.getD p.2 defaultBlossom
      let j := findSubIdx p.1.1 p.1.2.2.1 B.subs x
      let subs' := rotateLeft B.subs j
      let edges' := rotateLeft B.edges j
      let need0 := subs'.head?.elim p.1.2.2.2 fun s0 => p.1.2.2.2.set s0 (some x)
      let res := (List.range (subs'.length / 2)).foldl (rerootInnerStep (subs', edges'))
        (p.1.2.1, need0)
      (res.1, p.1.2.2.1.set p.2 { B with subs := subs', edges := edges' }, res.2))
    hlookup hacc hbody
  have hEq : (fun p : (ℕ × (List (Option ℕ) × List Blossom × List (Option ℕ))) × ℕ =>
      (p.1.2.2.2.getD (p.1.1 + p.2) none).elim p.1.2 fun x =>
        let B := p.1.2.2.1.getD p.2 defaultBlossom
        let j := findSubIdx p.1.1 p.1.2.2.1 B.subs x
        let subs' := rotateLeft B.subs j
        let edges' := rotateLeft B.edges j
        let need0 := subs'.head?.elim p.1.2.2.2 fun s0 => p.1.2.2.2.set s0 (some x)
        let res := (List.range (subs'.length / 2)).foldl (rerootInnerStep (subs', edges'))
          (p.1.2.1, need0)
        (res.1, p.1.2.2.1.set p.2 { B with subs := subs', edges := edges' }, res.2)) =
      fun p => rerootStep p.1.1 p.1.2 p.2 := by
    funext ⟨⟨n, ⟨mate, blossoms, need⟩⟩, i⟩
    simp only [rerootStep_eq]
    cases need.getD (n + i) none with
    | none => rfl
    | some x =>
      simp only [Option.elim_some]
      have hhead : ((rotateLeft (blossoms.getD i defaultBlossom).subs
          (findSubIdx n blossoms (blossoms.getD i defaultBlossom).subs x)).head?).elim
          need (fun s0 => need.set s0 (some x)) =
          match (rotateLeft (blossoms.getD i defaultBlossom).subs
            (findSubIdx n blossoms (blossoms.getD i defaultBlossom).subs x)).head? with
          | some s0 => need.set s0 (some x) | none => need := by
        cases (rotateLeft _ _).head? <;> rfl
      rw [hhead]; rfl
  exact Eq.subst (motive := fun f => ComputableInPolyTime f encIn encAcc) hEq hopt

/-- `rerootPass` is computable in polynomial time. -/
theorem computableInPolyTime_rerootPass :
    ComputableInPolyTime
      (fun p : ((ℕ × List (Option ℕ)) × List Blossom) × List (Option ℕ) =>
        rerootPass p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList (encOption encUnary))) (encList encBlossom))
        (encList (encOption encUnary)))
      (encPair (encList (encOption encUnary)) (encList encBlossom)) := by
  let encOptU := encList (encOption encUnary)
  let encIn := encPair (encPair (encPair encUnary encOptU) (encList encBlossom)) encOptU
  let encAcc := encPair encOptU (encPair (encList encBlossom) encOptU)
  have hn : ComputableInPolyTime (fun p : _ × _ => p.1.1.1) encIn encUnary :=
    (fst encUnary encOptU).comp
      ((fst (encPair encUnary encOptU) (encList encBlossom)).comp
        (fst (encPair (encPair encUnary encOptU) (encList encBlossom)) encOptU))
  have hmate : ComputableInPolyTime (fun p : _ × _ => p.1.1.2) encIn encOptU :=
    (snd encUnary encOptU).comp
      ((fst (encPair encUnary encOptU) (encList encBlossom)).comp
        (fst (encPair (encPair encUnary encOptU) (encList encBlossom)) encOptU))
  have hbl : ComputableInPolyTime (fun p : _ × _ => p.1.2) encIn (encList encBlossom) :=
    (snd (encPair encUnary encOptU) (encList encBlossom)).comp
      (fst (encPair (encPair encUnary encOptU) (encList encBlossom)) encOptU)
  have hneed : ComputableInPolyTime (fun p : _ × _ => p.2) encIn encOptU :=
    snd (encPair (encPair encUnary encOptU) (encList encBlossom)) encOptU
  let inv : (((ℕ × List (Option ℕ)) × List Blossom) × List (Option ℕ)) → List ℕ →
      (List (Option ℕ) × List Blossom × List (Option ℕ)) → Prop :=
    fun p _ acc =>
      let L := (encIn p).length
      acc.1.length = p.1.1.2.length ∧
      acc.2.2.length = p.2.length ∧
      (encList encBlossom acc.2.1).length = (encList encBlossom p.1.2).length ∧
      (∀ o ∈ acc.1, ∀ v, o = some v → v ≤ L) ∧
      (∀ o ∈ acc.2.2, ∀ v, o = some v → v ≤ L) ∧
      (∀ B ∈ acc.2.1, ∀ e ∈ B.edges, e.1 ≤ L ∧ e.2 ≤ L)
  have hfold := foldlWith_spec (encIn := encIn) (encP := encUnary) (encA := encUnary)
    (encB := encAcc) (encL := encList encUnary)
    (par := fun p => p.1.1.1)
    (list := fun p => (List.range p.1.2.length).reverse)
    (init := fun p => (p.1.1.2, p.1.2, p.2))
    (step := rerootStep)
    hn ((listReverse encUnary).comp (unary_range' ((length_list encBlossom).comp hbl)))
    (hmate.prod (hbl.prod hneed)) computableInPolyTime_rerootStep inv
    (fun p => by
      have hmL : (encOptU p.1.1.2).length ≤ (encIn p).length := by
        simp only [encIn, length_encPair]; omega
      have hblL : (encList encBlossom p.1.2).length ≤ (encIn p).length := by
        simp only [encIn, length_encPair]; omega
      have hnL : (encOptU p.2).length ≤ (encIn p).length := by
        simp only [encIn, length_encPair]; omega
      refine ⟨rfl, rfl, rfl, fun o ho v hv => ?_, fun o ho v hv => ?_, fun B hB e he => ?_⟩
      · subst hv
        have := (SizedListEncoding.length_elem_le (encA := encOption encUnary) (encL := encOptU)
          p.1.1.2 (some v) ho).trans hmL
        simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate] at this
        omega
      · subst hv
        have := (SizedListEncoding.length_elem_le (encA := encOption encUnary) (encL := encOptU)
          p.2 (some v) ho).trans hnL
        simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate] at this
        omega
      · have hBL := (SizedListEncoding.length_elem_le (encA := encBlossom)
          (encL := encList encBlossom) p.1.2 B hB).trans hblL
        have heL := (SizedListEncoding.length_elem_le (encA := encEdge) (encL := encEdgeList)
          B.edges e he).trans ((encBlossom_edges_length_le B).trans hBL)
        simp only [encEdge_apply, length_encPair, encUnary_apply, List.length_replicate] at heL
        omega)
    (fun p _ acc i _ hacc => by
      rcases acc with ⟨mate, blossoms, need⟩
      obtain ⟨hml, hnl, hblEq, hmB, hnB, hBB⟩ := hacc
      set L := (encIn p).length
      simp only [rerootStep_eq]
      cases hni : need.getD (p.1.1.1 + i) none with
      | none => exact ⟨hml, hnl, hblEq, hmB, hnB, hBB⟩
      | some x =>
        dsimp only
        have hxL : x ≤ L := by
          rcases getD_mem_or_default need (p.1.1.1 + i) none with hmem | hdef
          · rw [hni] at hmem; exact hnB (some x) hmem x rfl
          · rw [hni] at hdef; cases hdef
        let B := blossoms.getD i defaultBlossom
        let j := findSubIdx p.1.1.1 blossoms B.subs x
        let edges' := rotateLeft B.edges j
        have he'B : ∀ e ∈ edges', e.1 ≤ L ∧ e.2 ≤ L := by
          intro e he
          have hmemB : e ∈ B.edges := (perm_rotateLeft B.edges j).subset he
          rcases getD_mem_or_default blossoms i defaultBlossom with hBm | hBd
          · exact hBB B hBm e hmemB
          · have : B.edges = [] := by change (blossoms.getD i defaultBlossom).edges = []
                                      rw [hBd]; rfl
            rw [this] at hmemB; cases hmemB
        have hblLen : (encList encBlossom (blossoms.set i
            { B with subs := rotateLeft B.subs j, edges := edges' })).length =
            (encList encBlossom p.1.2).length := by
          rw [length_encList_set_eq_of_eq encBlossom blossoms i _ (fun hi => by
            have hBeq : B = blossoms[i] := getD_eq_getElem_of_lt _ _ _ hi
            rw [← hBeq]; exact length_encBlossom_rotate B j), hblEq]
        have hB'B : ∀ B' ∈ blossoms.set i { B with subs := rotateLeft B.subs j, edges := edges' },
            ∀ e ∈ B'.edges, e.1 ≤ L ∧ e.2 ≤ L := by
          intro B' hB' e he
          rcases mem_set_or hB' with h1 | rfl
          · exact hBB B' h1 e he
          · exact he'B e he
        have hneed0 : (match (rotateLeft B.subs j).head? with
            | some s0 => need.set s0 (some x) | none => need).length = p.2.length ∧
            ∀ o ∈ (match (rotateLeft B.subs j).head? with
              | some s0 => need.set s0 (some x) | none => need), ∀ v, o = some v → v ≤ L := by
          cases (rotateLeft B.subs j).head? with
          | none => exact ⟨hnl, hnB⟩
          | some s0 =>
            refine ⟨by simpa using hnl, fun o ho v hv => ?_⟩
            rcases mem_set_or ho with h1 | h2
            · exact hnB o h1 v hv
            · cases Option.some.inj (hv.symm.trans h2); exact hxL
        have hinner : ∀ (ts : List ℕ) (st : List (Option ℕ) × List (Option ℕ)),
            st.1.length = p.1.1.2.length → st.2.length = p.2.length →
            (∀ o ∈ st.1, ∀ v, o = some v → v ≤ L) →
            (∀ o ∈ st.2, ∀ v, o = some v → v ≤ L) →
            let res := ts.foldl (fun (st : List (Option ℕ) × List (Option ℕ)) t =>
              let s1 := (rotateLeft B.subs j).getD (2 * t + 1) 0
              let s2 := (rotateLeft B.subs j).getD (2 * t + 2) 0
              let (u, v) := edges'.getD (2 * t + 1) (0, 0)
              ((st.1.set u (some v)).set v (some u),
                (st.2.set s1 (some u)).set s2 (some v))) st
            res.1.length = p.1.1.2.length ∧ res.2.length = p.2.length ∧
            (∀ o ∈ res.1, ∀ v, o = some v → v ≤ L) ∧
            (∀ o ∈ res.2, ∀ v, o = some v → v ≤ L) := by
          intro ts
          induction ts with
          | nil => intro st h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
          | cons t rest ih =>
            intro st h1 h2 h3 h4
            simp only [List.foldl_cons]
            let e := edges'.getD (2 * t + 1) (0, 0)
            have heL : e.1 ≤ L ∧ e.2 ≤ L := by
              rcases getD_mem_or_default edges' (2 * t + 1) (0, 0) with hm | hd
              · exact he'B e hm
              · have he0 : e = (0, 0) := hd; rw [he0]; simp
            refine ih _ (by simpa using h1) (by simpa using h2) (fun o ho v hv => ?_)
              (fun o ho v hv => ?_)
            · rcases mem_set_or ho with h5 | h6
              · rcases mem_set_or h5 with h7 | h8
                · exact h3 o h7 v hv
                · cases Option.some.inj (hv.symm.trans h8); exact heL.2
              · cases Option.some.inj (hv.symm.trans h6); exact heL.1
            · rcases mem_set_or ho with h5 | h6
              · rcases mem_set_or h5 with h7 | h8
                · exact h4 o h7 v hv
                · cases Option.some.inj (hv.symm.trans h8); exact heL.1
              · cases Option.some.inj (hv.symm.trans h6); exact heL.2
        have hfin := hinner (List.range ((rotateLeft B.subs j).length / 2))
          (mate, _) hml hneed0.1 hmB hneed0.2
        exact ⟨hfin.1, hfin.2.1, hblLen, hfin.2.2.1, hfin.2.2.2, hB'B⟩)
    (size := fun p =>
      let L := (encIn p).length
      2 * (L * (2 * (L + 1) + 1)) + 1 + (2 * L + 1 + L * (2 * (L + 1) + 1)))
    (by
      dsimp only
      refine PolyBounded.of_forall_le 20 2 fun p => ?_
      set L := (encIn p).length
      have hpow : (L + 1) ^ 2 = L ^ 2 + 2 * L + 1 := by ring
      nlinarith)
    (fun p _ acc _ hacc => by
      obtain ⟨hml, hnl, hblEq, hmB, hnB, _⟩ := hacc
      set L := (encIn p).length
      have hmLen : p.1.1.2.length ≤ L := by
        have h1 := SizedListEncoding.length_le (encA := encOption encUnary) (encL := encOptU)
          p.1.1.2
        have h2 : (encOptU p.1.1.2).length ≤ L := by simp only [L, encIn, length_encPair]; omega
        omega
      have hnLen : p.2.length ≤ L := by
        have h1 := SizedListEncoding.length_le (encA := encOption encUnary) (encL := encOptU) p.2
        have h2 : (encOptU p.2).length ≤ L := by simp only [L, encIn, length_encPair]; omega
        omega
      have hblL : (encList encBlossom p.1.2).length ≤ L := by
        simp only [L, encIn, length_encPair]; omega
      have he1 := length_encList_optUnary_le acc.1 L L (by omega) hmB
      have he2 := length_encList_optUnary_le acc.2.2 L L (by omega) hnB
      simp only [encAcc, encOptU, length_encPair]
      omega)
  exact hfold.1.fst'.prod hfold.1.snd'.fst'

private def pathToRootIterStep (par : List ℕ × List (Option (ℕ × ℕ)))
    (st : List ℕ × ℕ × Bool) : List ℕ × ℕ × Bool :=
  if st.2.2 then st
  else
    match par.2.getD st.2.1 none with
    | none => (st.2.1 :: st.1, st.2.1, true)
    | some (p, _) => (st.2.1 :: st.1, par.1.getD p p, false)

private lemma pathToRootIterStep_true (par : List ℕ × List (Option (ℕ × ℕ)))
    (rev : List ℕ) (cur : ℕ) :
    ∀ k, (pathToRootIterStep par)^[k] (rev, cur, true) = (rev, cur, true) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

private lemma pathToRootIterStep_eq (top : List ℕ) (te : List (Option (ℕ × ℕ))) :
    ∀ (fuel : ℕ) (rev : List ℕ) (cur : ℕ),
      let res := (pathToRootIterStep (top, te))^[fuel] (rev, cur, false)
      (if res.2.2 then res.1.reverse else (res.2.1 :: res.1).reverse) =
        rev.reverse ++ pathToRootAux top te fuel cur := by
  intro fuel
  induction fuel with
  | zero => intro rev cur; simp [pathToRootAux_zero]
  | succ fuel ih =>
    intro rev cur
    dsimp only
    rw [Function.iterate_succ_apply]
    cases hte : te.getD cur none with
    | none =>
      have hst : pathToRootIterStep (top, te) (rev, cur, false) = (cur :: rev, cur, true) := by
        unfold pathToRootIterStep; dsimp only; rw [hte]; rfl
      rw [hst, pathToRootIterStep_true]
      dsimp only; rw [pathToRootAux_succ, hte]; simp
    | some pq =>
      rcases pq with ⟨p, q⟩
      have hst : pathToRootIterStep (top, te) (rev, cur, false) =
          (cur :: rev, top.getD p p, false) := by
        unfold pathToRootIterStep; dsimp only; rw [hte]; rfl
      rw [hst]
      have h := ih (cur :: rev) (top.getD p p)
      dsimp only at h
      rw [h, List.reverse_cons, List.append_assoc, List.singleton_append]
      conv_rhs => rw [pathToRootAux_succ, hte]

private lemma computableInPolyTime_pathToRootAux :
    ComputableInPolyTime
      (fun p : ((List ℕ × List (Option (ℕ × ℕ))) × ℕ) × ℕ =>
        pathToRootAux p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encUnary) (encList (encOption encEdge))) encUnary)
        encUnary)
      (encList encUnary) := by
  let encPar := encPair (encList encUnary) (encList (encOption encEdge))
  let encIn := encPair (encPair encPar encUnary) encUnary
  let encSt := encPair (encList encUnary) (encPair encUnary encBool)
  have hpar : ComputableInPolyTime (fun p : _ × ℕ => p.1.1) encIn encPar :=
    (fst encPar encUnary).comp (fst (encPair encPar encUnary) encUnary)
  have hfuel : ComputableInPolyTime (fun p : _ × ℕ => p.1.2) encIn encUnary :=
    (snd encPar encUnary).comp (fst (encPair encPar encUnary) encUnary)
  have hb : ComputableInPolyTime (fun p : _ × ℕ => p.2) encIn encUnary :=
    snd (encPair encPar encUnary) encUnary
  have hstep : ComputableInPolyTime
      (fun q : (List ℕ × List (Option (ℕ × ℕ))) × (List ℕ × ℕ × Bool) =>
        pathToRootIterStep q.1 q.2)
      (encPair encPar encSt) encSt := by
    let encQ := encPair encPar encSt
    have htop : ComputableInPolyTime (fun q : _ × _ => q.1.1) encQ (encList encUnary) :=
      (fst (encList encUnary) (encList (encOption encEdge))).comp (fst encPar encSt)
    have hte : ComputableInPolyTime (fun q : _ × _ => q.1.2) encQ (encList (encOption encEdge)) :=
      (snd (encList encUnary) (encList (encOption encEdge))).comp (fst encPar encSt)
    have hst : ComputableInPolyTime (fun q : _ × _ => q.2) encQ encSt := snd encPar encSt
    have hrev : ComputableInPolyTime (fun q : _ × _ => q.2.1) encQ (encList encUnary) :=
      (fst (encList encUnary) (encPair encUnary encBool)).comp hst
    have hcur : ComputableInPolyTime (fun q : _ × _ => q.2.2.1) encQ encUnary :=
      (fst encUnary encBool).comp ((snd (encList encUnary) (encPair encUnary encBool)).comp hst)
    have hdone : ComputableInPolyTime (fun q : _ × _ => q.2.2.2) encQ encBool :=
      (snd encUnary encBool).comp ((snd (encList encUnary) (encPair encUnary encBool)).comp hst)
    have hlook := listGetDWithInput hte hcur none
    have hnone := (cons' hcur hrev).prod (hcur.prod (const (encOut := encBool) true))
    have hsome : ComputableInPolyTime
        (fun w : ((List ℕ × List (Option (ℕ × ℕ))) × (List ℕ × ℕ × Bool)) × (ℕ × ℕ) =>
          (w.1.2.2.1 :: w.1.2.1, w.1.1.1.getD w.2.1 w.2.1, false))
        (encPair encQ encEdge) encSt := by
      have hp1 : ComputableInPolyTime (fun w : _ × (ℕ × ℕ) => w.2.1)
          (encPair encQ encEdge) encUnary :=
        (fst encUnary encUnary).comp (snd encQ encEdge)
      have htop' : ComputableInPolyTime (fun w : _ × (ℕ × ℕ) => w.1.1.1)
          (encPair encQ encEdge) (encList encUnary) :=
        htop.comp (fst encQ encEdge)
      have hnext' := computableInPolyTime_listGetDSelf htop' hp1
      exact (cons' (hcur.comp (fst encQ encEdge)) (hrev.comp (fst encQ encEdge))).prod
        (hnext'.prod (const (encOut := encBool) false))
    have helim := optionElimWithInput
      (body := fun (q : (List ℕ × List (Option (ℕ × ℕ))) × (List ℕ × ℕ × Bool)) (pq : ℕ × ℕ) =>
        (q.2.2.1 :: q.2.1, q.1.1.getD pq.1 pq.1, false))
      hlook hnone hsome
    have hite := ComputableInPolyTime.ite hdone hst helim
    have hEq : (fun q : (List ℕ × List (Option (ℕ × ℕ))) × (List ℕ × ℕ × Bool) =>
        if q.2.2.2 = true then q.2
        else (q.1.2.getD q.2.2.1 none).elim (q.2.2.1 :: q.2.1, q.2.2.1, true)
          fun pq => (q.2.2.1 :: q.2.1, q.1.1.getD pq.1 pq.1, false)) =
        fun q => pathToRootIterStep q.1 q.2 := by
      funext ⟨⟨top, te⟩, ⟨rev, cur, done⟩⟩
      unfold pathToRootIterStep; dsimp only
      cases done with
      | true => rfl
      | false => cases te.getD cur none <;> rfl
    exact Eq.subst (motive := fun f => ComputableInPolyTime f encQ encSt) hEq hite
  let inv : (((List ℕ × List (Option (ℕ × ℕ))) × ℕ) × ℕ) → ℕ → (List ℕ × ℕ × Bool) → Prop :=
    fun p i st =>
      let L := (encIn p).length
      st.1.length ≤ i ∧ st.2.1 ≤ L ∧ ∀ x ∈ st.1, x ≤ L
  have hiter := iterateWith_spec (encIn := encIn) (encPar := encPar) (encState := encSt)
    (par := fun p => p.1.1) (count := fun p => p.1.2) (init := fun p => ([], p.2, false))
    (step := pathToRootIterStep) hpar hfuel ((const []).prod (hb.prod (const false))) hstep inv
    (fun p => by
      have hbL : p.2 ≤ (encIn p).length := by
        simp only [encIn, length_encPair, encUnary_apply, List.length_replicate]; omega
      exact ⟨le_rfl, hbL, fun _ h => by cases h⟩)
    (fun p i st _ hst => by
      obtain ⟨hlen, hcur, hrev⟩ := hst
      set L := (encIn p).length
      unfold pathToRootIterStep
      cases st.2.2 with
      | true => simp only [↓reduceIte]; exact ⟨by omega, hcur, hrev⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hte : p.1.1.2.getD st.2.1 none with
        | none =>
          refine ⟨by simp; omega, hcur, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | ht
          · exact hcur
          · exact hrev x ht
        | some pq =>
          have hpL : pq.1 ≤ L := by
            rcases getD_mem_or_default p.1.1.2 st.2.1 none with hm | hd
            · rw [hte] at hm
              have h1 := SizedListEncoding.length_elem_le (encA := encOption encEdge)
                (encL := encList (encOption encEdge)) p.1.1.2 (some pq) hm
              have h2 : (encList (encOption encEdge) p.1.1.2).length ≤ L := by
                simp only [L, encIn, encPar, length_encPair]; omega
              simp only [encOption_some, List.length_cons, encEdge_apply, length_encPair,
                encUnary_apply, List.length_replicate] at h1 h2; omega
            · rw [hte] at hd; cases hd
          have hnextL : p.1.1.1.getD pq.1 pq.1 ≤ L := by
            rcases getD_mem_or_default p.1.1.1 pq.1 pq.1 with hm | hd
            · have h1 := SizedListEncoding.length_elem_le (encA := encUnary)
                (encL := encList encUnary) p.1.1.1 _ hm
              have h2 : (encList encUnary p.1.1.1).length ≤ L := by
                simp only [L, encIn, encPar, length_encPair]; omega
              simp only [encUnary_apply, List.length_replicate] at h1; omega
            · rw [hd]; exact hpL
          refine ⟨by simp; omega, hnextL, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | ht
          · exact hcur
          · exact hrev x ht)
    (size := fun p =>
      let L := (encIn p).length
      2 * (L * (2 * L + 1)) + 1 + (2 * L + 2))
    (by
      dsimp only
      refine PolyBounded.of_forall_le 10 2 fun p => ?_
      set L := (encIn p).length
      have hpow : (L + 1) ^ 2 = L ^ 2 + 2 * L + 1 := by ring
      nlinarith)
    (fun p i st hi hst => by
      obtain ⟨hlen, hcur, hrev⟩ := hst
      set L := (encIn p).length
      have hfL : p.1.2 ≤ L := by
        simp only [L, encIn, length_encPair, encUnary_apply, List.length_replicate]; omega
      have h1 := length_encList_unary_le st.1 L L (by omega) hrev
      have hbool : (encBool st.2.2).length = 1 := by cases st.2.2 <;> rfl
      simp only [encSt, length_encPair, encUnary_apply, List.length_replicate, hbool]
      omega)
  have hfin := ComputableInPolyTime.ite hiter.1.snd'.snd'
    ((listReverse encUnary).comp hiter.1.fst')
    ((listReverse encUnary).comp (cons' hiter.1.snd'.fst' hiter.1.fst'))
  dsimp only [Function.comp_def] at hfin
  have hEq : (fun p : ((List ℕ × List (Option (ℕ × ℕ))) × ℕ) × ℕ =>
      let res := (pathToRootIterStep p.1.1)^[p.1.2] ([], p.2, false)
      if res.2.2 = true then res.1.reverse else (res.2.1 :: res.1).reverse) =
      fun p => pathToRootAux p.1.1.1 p.1.1.2 p.1.2 p.2 := by
    funext ⟨⟨⟨top, te⟩, fuel⟩, b⟩
    simpa using pathToRootIterStep_eq top te fuel [] b
  exact Eq.subst (motive := fun f => ComputableInPolyTime f encIn (encList encUnary)) hEq hfin

/-- `pathToRoot` is computable in polynomial time. -/
theorem computableInPolyTime_pathToRoot :
    ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ => pathToRoot p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encEdmondsState) encUnary) (encList encUnary) := by
  let encP := encPair encUnary encEdmondsState
  have hn := (fst encUnary encEdmondsState).comp (fst encP encUnary)
  have hs := (snd encUnary encEdmondsState).comp (fst encP encUnary)
  have hb := snd encP encUnary
  exact computableInPolyTime_pathToRootAux.comp
    ((((encEdmondsState_top_polyTime hs).prod (encEdmondsState_treeEdge_polyTime hs)).prod hn).prod
      hb)

/-- `treeRoot` is computable in polynomial time. -/
theorem computableInPolyTime_treeRoot :
    ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ => treeRoot p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encEdmondsState) encUnary) encUnary :=
  computableInPolyTime_listGetLastD computableInPolyTime_pathToRoot
    (snd (encPair encUnary encEdmondsState) encUnary)

private lemma computableInPolyTime_findOutMatchedBase :
    ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ => findOutMatchedBase p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encEdmondsState) encUnary) (encOption encEdge) := by
  let encP := encPair encUnary encEdmondsState
  let encIn := encPair encP encUnary
  let encQ := encPair encIn encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ => p.1.1) encIn encUnary :=
    (fst encUnary encEdmondsState).comp (fst encP encUnary)
  have hs : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ => p.1.2)
      encIn encEdmondsState :=
    (snd encUnary encEdmondsState).comp (fst encP encUnary)
  have hb : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ => p.2) encIn encUnary :=
    snd encP encUnary
  have hvs : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ =>
      vertsOf p.1.1 p.1.2.blossoms p.2) encIn (encList encUnary) :=
    computableInPolyTime_vertsOf.comp ((hn.prod (encEdmondsState_blossoms_polyTime hs)).prod hb)
  have hfind : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × ℕ =>
      (vertsOf p.1.1 p.1.2.blossoms p.2).find? fun x =>
        match p.1.2.mate.getD x none with
        | some w => decide (p.1.2.top.getD w w ≠ p.2)
        | none => false) encIn (encOption encUnary) := by
    refine findWithInput hvs ?_
    have hs' : ComputableInPolyTime (fun q : ((ℕ × EdmondsState) × ℕ) × ℕ => q.1.1.2)
        encQ encEdmondsState := hs.comp (fst encIn encUnary)
    have hb' : ComputableInPolyTime (fun q : ((ℕ × EdmondsState) × ℕ) × ℕ => q.1.2)
        encQ encUnary := hb.comp (fst encIn encUnary)
    have hx' : ComputableInPolyTime (fun q : ((ℕ × EdmondsState) × ℕ) × ℕ => q.2)
        encQ encUnary := snd encIn encUnary
    have hlook := listGetDWithInput (encEdmondsState_mate_polyTime hs') hx' none
    have helim := optionElimWithInput
      (body := fun (q : ((ℕ × EdmondsState) × ℕ) × ℕ) w =>
        decide (q.1.1.2.top.getD w w ≠ q.1.2))
      hlook (const false)
      (bool_not.comp (unary_eq'
        (computableInPolyTime_listGetDSelf
          (encEdmondsState_top_polyTime (hs'.comp (fst encQ encUnary))) (snd encQ encUnary))
        (hb'.comp (fst encQ encUnary))))
    have hEq : (fun q : ((ℕ × EdmondsState) × ℕ) × ℕ =>
        (q.1.1.2.mate.getD q.2 none).elim false fun w => decide (q.1.1.2.top.getD w w ≠ q.1.2)) =
        fun q => match q.1.1.2.mate.getD q.2 none with
          | some w => decide (q.1.1.2.top.getD w w ≠ q.1.2)
          | none => false := by
      funext q; cases q.1.1.2.mate.getD q.2 none <;> rfl
    exact Eq.subst (motive := fun f => ComputableInPolyTime f encQ encBool) hEq helim
  refine computableInPolyTime_optionBindWithInput hfind ?_
  have hs' : ComputableInPolyTime (fun q : ((ℕ × EdmondsState) × ℕ) × ℕ => q.1.1.2)
      encQ encEdmondsState := hs.comp (fst encIn encUnary)
  have hx' : ComputableInPolyTime (fun q : ((ℕ × EdmondsState) × ℕ) × ℕ => q.2)
      encQ encUnary := snd encIn encUnary
  exact computableInPolyTime_optionMapWithInput
    (listGetDWithInput (encEdmondsState_mate_polyTime hs') hx' none)
    ((hx'.comp (fst encQ encUnary)).prod (snd encQ encUnary))

/-- `initPhase` is computable in polynomial time. -/
theorem computableInPolyTime_initPhase :
    ComputableInPolyTime (fun p : ℕ × EdmondsState => initPhase p.1 p.2)
      (encPair encUnary encEdmondsState) encEdmondsState := by
  let encIn := encPair encUnary encEdmondsState
  have hn : ComputableInPolyTime (fun p : ℕ × EdmondsState => p.1) encIn encUnary :=
    fst encUnary encEdmondsState
  have hs : ComputableInPolyTime (fun p : ℕ × EdmondsState => p.2) encIn encEdmondsState :=
    snd encUnary encEdmondsState
  have hnumB := unary_add' hn ((length_list encBlossom).comp (encEdmondsState_blossoms_polyTime hs))
  have hlbl0 := replicate hnumB (const (encOut := encUnary) 0)
  have hte0 := replicate hnumB (const (encOut := encOption encEdge) none)
  let stepL : EdmondsState → List ℕ → ℕ → List ℕ := fun s l v =>
    match s.mate.getD v none with
    | none => l.set (s.top.getD v v) 1
    | some _ => l
  have hstepL : ComputableInPolyTime
      (fun q : (EdmondsState × List ℕ) × ℕ => stepL q.1.1 q.1.2 q.2)
      (encPair (encPair encEdmondsState (encList encUnary)) encUnary) (encList encUnary) := by
    let encQ := encPair (encPair encEdmondsState (encList encUnary)) encUnary
    have hs' : ComputableInPolyTime (fun q : (EdmondsState × List ℕ) × ℕ => q.1.1)
        encQ encEdmondsState :=
      (fst encEdmondsState (encList encUnary)).comp (fst _ encUnary)
    have hl' : ComputableInPolyTime (fun q : (EdmondsState × List ℕ) × ℕ => q.1.2)
        encQ (encList encUnary) :=
      (snd encEdmondsState (encList encUnary)).comp (fst _ encUnary)
    have hv' : ComputableInPolyTime (fun q : (EdmondsState × List ℕ) × ℕ => q.2) encQ encUnary :=
      snd (encPair encEdmondsState (encList encUnary)) encUnary
    have hlook := listGetDWithInput (encEdmondsState_mate_polyTime hs') hv' none
    have hset := computableInPolyTime_listSet hl'
      (computableInPolyTime_listGetDSelf (encEdmondsState_top_polyTime hs') hv') (const 1)
    have helim := optionElimWithInput (body := fun q _ => q.1.2) hlook hset
      (hl'.comp (fst encQ encUnary))
    have hEq : (fun q : (EdmondsState × List ℕ) × ℕ =>
        (q.1.1.mate.getD q.2 none).elim (q.1.2.set (q.1.1.top.getD q.2 q.2) 1) fun _ => q.1.2) =
        fun q => stepL q.1.1 q.1.2 q.2 := by
      funext q; unfold stepL; cases q.1.1.mate.getD q.2 none <;> rfl
    exact Eq.subst (motive := fun f => ComputableInPolyTime f encQ (encList encUnary)) hEq helim
  have hlbl := foldlWith_of_bounded_growth hs (unary_range' hn) hlbl0 hstepL
    (growth := fun _ => 3) (PolyBounded.const 3)
    (fun p l v _ => by
      unfold stepL
      cases p.2.mate.getD v none with
      | some _ => dsimp only; omega
      | none =>
        dsimp only
        have h := length_encList_set_le encUnary l (p.2.top.getD v v) 1
        simp only [encUnary_apply, List.length_replicate] at h; omega)
  exact encEdmondsState_mk_polyTime
    (encEdmondsState_mate_polyTime hs) (encEdmondsState_y_polyTime hs)
    (encEdmondsState_blossoms_polyTime hs) (encEdmondsState_top_polyTime hs)
    hlbl hte0 (const false)

private lemma edmondsEdgeInput_proj :
    let encIn := encPair (encPair encUnary encEdmondsState) encEdge
    ComputableInPolyTime (fun p : (ℕ × EdmondsState) × (ℕ × ℕ) => p.1.1) encIn encUnary ∧
    ComputableInPolyTime (fun p : (ℕ × EdmondsState) × (ℕ × ℕ) => p.1.2) encIn encEdmondsState ∧
    ComputableInPolyTime (fun p : (ℕ × EdmondsState) × (ℕ × ℕ) => p.2.1) encIn encUnary ∧
    ComputableInPolyTime (fun p : (ℕ × EdmondsState) × (ℕ × ℕ) => p.2.2) encIn encUnary :=
  ⟨(fst encUnary encEdmondsState).comp (fst (encPair encUnary encEdmondsState) encEdge),
   (snd encUnary encEdmondsState).comp (fst (encPair encUnary encEdmondsState) encEdge),
   (fst encUnary encUnary).comp (snd (encPair encUnary encEdmondsState) encEdge),
   (snd encUnary encUnary).comp (snd (encPair encUnary encEdmondsState) encEdge)⟩

/-- `growStep` is computable in polynomial time. -/
theorem computableInPolyTime_growStep :
    ComputableInPolyTime (fun p : (ℕ × EdmondsState) × (ℕ × ℕ) => growStep p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encEdmondsState) encEdge) encEdmondsState := by
  let encP := encPair encUnary encEdmondsState
  let encIn := encPair encP encEdge
  let encQ := encPair encIn encEdge
  obtain ⟨hn, hs, hu, hv⟩ := edmondsEdgeInput_proj
  have hbv : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × (ℕ × ℕ) =>
      p.1.2.top.getD p.2.2 p.2.2) encIn encUnary :=
    computableInPolyTime_listGetDSelf (encEdmondsState_top_polyTime hs) hv
  have hfind : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × (ℕ × ℕ) =>
      findOutMatchedBase p.1.1 p.1.2 (p.1.2.top.getD p.2.2 p.2.2)) encIn (encOption encEdge) :=
    computableInPolyTime_findOutMatchedBase.comp ((hn.prod hs).prod hbv)
  have hs' : ComputableInPolyTime (fun q : ((ℕ × EdmondsState) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1.2)
      encQ encEdmondsState := hs.comp (fst encIn encEdge)
  have hu' : ComputableInPolyTime (fun q : ((ℕ × EdmondsState) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.1)
      encQ encUnary := hu.comp (fst encIn encEdge)
  have hv' : ComputableInPolyTime (fun q : ((ℕ × EdmondsState) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.2)
      encQ encUnary := hv.comp (fst encIn encEdge)
  have hbv' : ComputableInPolyTime (fun q : ((ℕ × EdmondsState) × (ℕ × ℕ)) × (ℕ × ℕ) =>
      q.1.1.2.top.getD q.1.2.2 q.1.2.2) encQ encUnary := hbv.comp (fst encIn encEdge)
  have hbaseV : ComputableInPolyTime (fun q : ((ℕ × EdmondsState) × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1)
      encQ encUnary := (fst encUnary encUnary).comp (snd encIn encEdge)
  have hw : ComputableInPolyTime (fun q : ((ℕ × EdmondsState) × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2)
      encQ encUnary := (snd encUnary encUnary).comp (snd encIn encEdge)
  have hbw := computableInPolyTime_listGetDSelf (encEdmondsState_top_polyTime hs') hw
  have hlbl1 := computableInPolyTime_listSet
    (computableInPolyTime_listSet (encEdmondsState_label_polyTime hs') hbv' (const 2))
    hbw (const 1)
  have hte1 := computableInPolyTime_listSet
    (computableInPolyTime_listSet (encEdmondsState_treeEdge_polyTime hs') hbv'
      ((optionSome encEdge).comp (hu'.prod hv')))
    hbw ((optionSome encEdge).comp (hbaseV.prod hw))
  have hbody := encEdmondsState_mk_polyTime
    (encEdmondsState_mate_polyTime hs') (encEdmondsState_y_polyTime hs')
    (encEdmondsState_blossoms_polyTime hs') (encEdmondsState_top_polyTime hs')
    hlbl1 hte1 (encEdmondsState_augmented_polyTime hs')
  dsimp only [Function.comp_def] at hbody
  have hopt := optionElimWithInput
    (body := fun (p : (ℕ × EdmondsState) × (ℕ × ℕ)) (bw : ℕ × ℕ) =>
      let bv := p.1.2.top.getD p.2.2 p.2.2
      let bwTop := p.1.2.top.getD bw.2 bw.2
      { p.1.2 with
        label := (p.1.2.label.set bv 2).set bwTop 1
        treeEdge := (p.1.2.treeEdge.set bv (some (p.2.1, p.2.2))).set bwTop
          (some (bw.1, bw.2)) })
    hfind hs hbody
  have hEq : (fun p : (ℕ × EdmondsState) × (ℕ × ℕ) =>
      (findOutMatchedBase p.1.1 p.1.2 (p.1.2.top.getD p.2.2 p.2.2)).elim p.1.2 fun bw =>
        let bv := p.1.2.top.getD p.2.2 p.2.2
        let bwTop := p.1.2.top.getD bw.2 bw.2
        { p.1.2 with
          label := (p.1.2.label.set bv 2).set bwTop 1
          treeEdge := (p.1.2.treeEdge.set bv (some (p.2.1, p.2.2))).set bwTop
            (some (bw.1, bw.2)) }) =
      fun p => growStep p.1.1 p.1.2 p.2.1 p.2.2 := by
    funext ⟨⟨n, s⟩, ⟨u, v⟩⟩; simp only [growStep_eq]
    cases findOutMatchedBase n s (s.top.getD v v) <;> rfl
  exact Eq.subst (motive := fun f => ComputableInPolyTime f encIn encEdmondsState) hEq hopt

private def collectPathAugStep (par : EdmondsState × List ℕ)
    (acc : List (Option ℕ) × List (Option ℕ)) (t : ℕ) :
    List (Option ℕ) × List (Option ℕ) :=
  let aOdd := par.2.getD (2 * t + 1) 0
  let aNext := par.2.getD (2 * t + 2) 0
  match par.1.treeEdge.getD aOdd none with
  | none => acc
  | some (p, q) =>
    ((acc.1.set aOdd (some q)).set aNext (some p),
      (acc.2.set p (some q)).set q (some p))

private lemma computableInPolyTime_collectPathAug :
    ComputableInPolyTime
      (fun p : ((EdmondsState × List ℕ) × List (Option ℕ)) × List (Option ℕ) =>
        collectPathAug p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encEdmondsState (encList encUnary))
        (encList (encOption encUnary))) (encList (encOption encUnary)))
      (encPair (encList (encOption encUnary)) (encList (encOption encUnary))) := by
  let encOptU := encList (encOption encUnary)
  let encPar := encPair encEdmondsState (encList encUnary)
  let encIn := encPair (encPair encPar encOptU) encOptU
  let encAcc := encPair encOptU encOptU
  have hpar : ComputableInPolyTime (fun p : _ × _ => p.1.1) encIn encPar :=
    (fst encPar encOptU).comp (fst (encPair encPar encOptU) encOptU)
  have hpath : ComputableInPolyTime (fun p : _ × _ => p.1.1.2) encIn (encList encUnary) :=
    (snd encEdmondsState (encList encUnary)).comp hpar
  have hneed : ComputableInPolyTime (fun p : _ × _ => p.1.2) encIn encOptU :=
    (snd encPar encOptU).comp (fst (encPair encPar encOptU) encOptU)
  have hmate : ComputableInPolyTime (fun p : _ × _ => p.2) encIn encOptU :=
    snd (encPair encPar encOptU) encOptU
  have hstep : ComputableInPolyTime
      (fun w : ((EdmondsState × List ℕ) × (List (Option ℕ) × List (Option ℕ))) × ℕ =>
        collectPathAugStep w.1.1 w.1.2 w.2)
      (encPair (encPair encPar encAcc) encUnary) encAcc := by
    let encW := encPair (encPair encPar encAcc) encUnary
    have hpar' : ComputableInPolyTime (fun w : _ × ℕ => w.1.1) encW encPar :=
      (fst encPar encAcc).comp (fst (encPair encPar encAcc) encUnary)
    have hs' : ComputableInPolyTime (fun w : _ × ℕ => w.1.1.1) encW encEdmondsState :=
      (fst encEdmondsState (encList encUnary)).comp hpar'
    have hpath' : ComputableInPolyTime (fun w : _ × ℕ => w.1.1.2) encW (encList encUnary) :=
      (snd encEdmondsState (encList encUnary)).comp hpar'
    have hacc' : ComputableInPolyTime (fun w : _ × ℕ => w.1.2) encW encAcc :=
      (snd encPar encAcc).comp (fst (encPair encPar encAcc) encUnary)
    have ht : ComputableInPolyTime (fun w : _ × ℕ => w.2) encW encUnary :=
      snd (encPair encPar encAcc) encUnary
    have haOdd : ComputableInPolyTime (fun w : _ × ℕ => w.1.1.2.getD (2 * w.2 + 1) 0)
        encW encUnary :=
      listGetDWithInput hpath' (unary_add' (unary_mul' (const 2) ht) (const 1)) 0
    have haNext : ComputableInPolyTime (fun w : _ × ℕ => w.1.1.2.getD (2 * w.2 + 2) 0)
        encW encUnary :=
      listGetDWithInput hpath' (unary_add' (unary_mul' (const 2) ht) (const 2)) 0
    have hlook : ComputableInPolyTime
        (fun w : _ × ℕ => w.1.1.1.treeEdge.getD (w.1.1.2.getD (2 * w.2 + 1) 0) none)
        encW (encOption encEdge) :=
      listGetDWithInput (encEdmondsState_treeEdge_polyTime hs') haOdd none
    have hp : ComputableInPolyTime (fun q : _ × (ℕ × ℕ) => q.2.1) (encPair encW encEdge) encUnary :=
      (fst encUnary encUnary).comp (snd encW encEdge)
    have hq : ComputableInPolyTime (fun q : _ × (ℕ × ℕ) => q.2.2) (encPair encW encEdge) encUnary :=
      (snd encUnary encUnary).comp (snd encW encEdge)
    have hnd1 := computableInPolyTime_listSet
      ((fst encOptU encOptU).comp (hacc'.comp (fst encW encEdge)))
      (haOdd.comp (fst encW encEdge)) ((optionSome encUnary).comp hq)
    have hnd2 := computableInPolyTime_listSet hnd1
      (haNext.comp (fst encW encEdge)) ((optionSome encUnary).comp hp)
    have hm1 := computableInPolyTime_listSet
      ((snd encOptU encOptU).comp (hacc'.comp (fst encW encEdge)))
      hp ((optionSome encUnary).comp hq)
    have hm2 := computableInPolyTime_listSet hm1 hq ((optionSome encUnary).comp hp)
    have hbody := hnd2.prod hm2
    dsimp only [Function.comp_def] at hbody
    have hopt := optionElimWithInput
      (body := fun (w : ((EdmondsState × List ℕ) × (List (Option ℕ) × List (Option ℕ))) × ℕ)
          (pq : ℕ × ℕ) =>
        ((w.1.2.1.set (w.1.1.2.getD (2 * w.2 + 1) 0) (some pq.2)).set
            (w.1.1.2.getD (2 * w.2 + 2) 0) (some pq.1),
          (w.1.2.2.set pq.1 (some pq.2)).set pq.2 (some pq.1)))
      hlook hacc' hbody
    have hEq : (fun w : ((EdmondsState × List ℕ) × (List (Option ℕ) × List (Option ℕ))) × ℕ =>
        (w.1.1.1.treeEdge.getD (w.1.1.2.getD (2 * w.2 + 1) 0) none).elim w.1.2 fun pq =>
          ((w.1.2.1.set (w.1.1.2.getD (2 * w.2 + 1) 0) (some pq.2)).set
              (w.1.1.2.getD (2 * w.2 + 2) 0) (some pq.1),
            (w.1.2.2.set pq.1 (some pq.2)).set pq.2 (some pq.1))) =
        fun w => collectPathAugStep w.1.1 w.1.2 w.2 := by
      funext ⟨⟨⟨s, path⟩, ⟨nd, m⟩⟩, t⟩
      unfold collectPathAugStep; dsimp only
      cases s.treeEdge.getD (path.getD (2 * t + 1) 0) none <;> rfl
    exact Eq.subst (motive := fun f => ComputableInPolyTime f encW encAcc) hEq hopt
  exact foldlWith_of_bounded_growth hpar
    (unary_range' (computableInPolyTime_unary_div' ((length_list encUnary).comp hpath) (const 2)))
    (hneed.prod hmate) hstep
    (growth := fun x => 30 * (encIn x).length + 40)
    (by
      refine PolyBounded.of_forall_le 40 1 fun x => ?_
      have : ((encIn x).length + 1) ^ 1 = (encIn x).length + 1 := pow_one _
      omega)
    (fun x acc t _ => by
      unfold collectPathAugStep; dsimp only
      set aOdd := x.1.1.2.getD (2 * t + 1) 0
      set aNext := x.1.1.2.getD (2 * t + 2) 0
      cases hte : x.1.1.1.treeEdge.getD aOdd none with
      | none => dsimp only; omega
      | some pq =>
        have hpqL : pq.1 ≤ (encIn x).length ∧ pq.2 ≤ (encIn x).length := by
          rcases getD_mem_or_default x.1.1.1.treeEdge aOdd none with hm | hd
          · rw [hte] at hm
            have h1 := SizedListEncoding.length_elem_le (encA := encOption encEdge)
              (encL := encList (encOption encEdge)) x.1.1.1.treeEdge (some pq) hm
            have h2 := encEdmondsState_treeEdge_length_le x.1.1.1
            have h3 : (encEdmondsState x.1.1.1).length ≤ (encIn x).length := by
              simp only [encIn, encPar, length_encPair]; omega
            simp only [encOption_some, List.length_cons, encEdge_apply, length_encPair,
              encUnary_apply, List.length_replicate] at h1 h2
            omega
          · rw [hte] at hd; cases hd
        have h1 := length_encList_set_le (encOption encUnary) acc.1 aOdd (some pq.2)
        have h2 := length_encList_set_le (encOption encUnary)
          (acc.1.set aOdd (some pq.2)) aNext (some pq.1)
        have h3 := length_encList_set_le (encOption encUnary) acc.2 pq.1 (some pq.2)
        have h4 := length_encList_set_le (encOption encUnary)
          (acc.2.set pq.1 (some pq.2)) pq.2 (some pq.1)
        simp only [encOptU, length_encPair, encOption_some, List.length_cons,
          encUnary_apply, List.length_replicate] at h1 h2 h3 h4 ⊢
        omega)

/-- `augmentStep` is computable in polynomial time. -/
theorem computableInPolyTime_augmentStep :
    ComputableInPolyTime
      (fun p : (ℕ × EdmondsState) × (ℕ × ℕ) => augmentStep p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encEdmondsState) encEdge) encEdmondsState := by
  let encIn := encPair (encPair encUnary encEdmondsState) encEdge
  obtain ⟨hn, hs, hu, hv⟩ := edmondsEdgeInput_proj
  have hbu := computableInPolyTime_listGetDSelf (encEdmondsState_top_polyTime hs) hu
  have hbv := computableInPolyTime_listGetDSelf (encEdmondsState_top_polyTime hs) hv
  have hpu := computableInPolyTime_pathToRoot.comp ((hn.prod hs).prod hbu)
  have hpv := computableInPolyTime_pathToRoot.comp ((hn.prod hs).prod hbv)
  have hneed0 := replicate
    (unary_add' hn ((length_list encBlossom).comp (encEdmondsState_blossoms_polyTime hs)))
    (const (encOut := encOption encUnary) none)
  have hneed1 := computableInPolyTime_listSet
    (computableInPolyTime_listSet hneed0 hbu ((optionSome encUnary).comp hu))
    hbv ((optionSome encUnary).comp hv)
  have hmate1 := computableInPolyTime_listSet
    (computableInPolyTime_listSet (encEdmondsState_mate_polyTime hs) hu
      ((optionSome encUnary).comp hv))
    hv ((optionSome encUnary).comp hu)
  have haug2 := computableInPolyTime_collectPathAug.comp (((hs.prod hpu).prod hneed1).prod hmate1)
  have haug3 := computableInPolyTime_collectPathAug.comp
    (((hs.prod hpv).prod haug2.fst').prod haug2.snd')
  have hrr := computableInPolyTime_rerootPass.comp
    (((hn.prod haug3.snd').prod (encEdmondsState_blossoms_polyTime hs)).prod haug3.fst')
  have hmk := encEdmondsState_mk_polyTime hrr.fst' (encEdmondsState_y_polyTime hs) hrr.snd'
    (encEdmondsState_top_polyTime hs) (encEdmondsState_label_polyTime hs)
    (encEdmondsState_treeEdge_polyTime hs) (const true)
  dsimp only [Function.comp_def] at hmk
  have hEq : (fun p : (ℕ × EdmondsState) × (ℕ × ℕ) =>
      let bu := p.1.2.top.getD p.2.1 p.2.1
      let bv := p.1.2.top.getD p.2.2 p.2.2
      let pu := pathToRoot p.1.1 p.1.2 bu
      let pv := pathToRoot p.1.1 p.1.2 bv
      let need0 : List (Option ℕ) := List.replicate (p.1.1 + p.1.2.blossoms.length) none
      let need1 := (need0.set bu (some p.2.1)).set bv (some p.2.2)
      let mate1 := (p.1.2.mate.set p.2.1 (some p.2.2)).set p.2.2 (some p.2.1)
      let r2 := collectPathAug p.1.2 pu need1 mate1
      let r3 := collectPathAug p.1.2 pv r2.1 r2.2
      let r4 := rerootPass p.1.1 r3.2 p.1.2.blossoms r3.1
      { p.1.2 with mate := r4.1, blossoms := r4.2, augmented := true }) =
      fun p => augmentStep p.1.1 p.1.2 p.2.1 p.2.2 := by
    funext ⟨⟨n, s⟩, ⟨u, v⟩⟩; rfl
  exact Eq.subst (motive := fun f => ComputableInPolyTime f encIn encEdmondsState) hEq hmk

/-- `shrinkStep` is computable in polynomial time. -/
theorem computableInPolyTime_shrinkStep :
    ComputableInPolyTime
      (fun p : (ℕ × EdmondsState) × (ℕ × ℕ) => shrinkStep p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encEdmondsState) encEdge) encEdmondsState := by
  let encIn := encPair (encPair encUnary encEdmondsState) encEdge
  obtain ⟨hn, hs, hu, hv⟩ := edmondsEdgeInput_proj
  have hbu : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × (ℕ × ℕ) =>
      p.1.2.top.getD p.2.1 p.2.1) encIn encUnary :=
    computableInPolyTime_listGetDSelf (encEdmondsState_top_polyTime hs) hu
  have hbv : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × (ℕ × ℕ) =>
      p.1.2.top.getD p.2.2 p.2.2) encIn encUnary :=
    computableInPolyTime_listGetDSelf (encEdmondsState_top_polyTime hs) hv
  have hpu : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × (ℕ × ℕ) =>
      pathToRoot p.1.1 p.1.2 (p.1.2.top.getD p.2.1 p.2.1)) encIn (encList encUnary) :=
    computableInPolyTime_pathToRoot.comp ((hn.prod hs).prod hbu)
  have hpv : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × (ℕ × ℕ) =>
      pathToRoot p.1.1 p.1.2 (p.1.2.top.getD p.2.2 p.2.2)) encIn (encList encUnary) :=
    computableInPolyTime_pathToRoot.comp ((hn.prod hs).prod hbv)
  have hlca : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × (ℕ × ℕ) =>
      ((pathToRoot p.1.1 p.1.2 (p.1.2.top.getD p.2.1 p.2.1)).find? fun b =>
        (pathToRoot p.1.1 p.1.2 (p.1.2.top.getD p.2.2 p.2.2)).contains b).getD
        (p.1.2.top.getD p.2.1 p.2.1)) encIn encUnary :=
    computableInPolyTime_optionGetDWithInput
      (findWithInput hpu (computableInPolyTime_listContains (hpv.comp (fst encIn encUnary))
        (snd encIn encUnary))) hbu
  have harmU : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × (ℕ × ℕ) =>
      ((pathToRoot p.1.1 p.1.2 (p.1.2.top.getD p.2.1 p.2.1)).takeWhile fun b =>
        decide (b ≠ ((pathToRoot p.1.1 p.1.2 (p.1.2.top.getD p.2.1 p.2.1)).find? fun b =>
          (pathToRoot p.1.1 p.1.2 (p.1.2.top.getD p.2.2 p.2.2)).contains b).getD
          (p.1.2.top.getD p.2.1 p.2.1))).reverse) encIn (encList encUnary) :=
    (listReverse encUnary).comp
      (computableInPolyTime_listTakeWhileWithInput hpu
        (bool_not.comp (unary_eq' (snd encIn encUnary) (hlca.comp (fst encIn encUnary)))))
  have harmV : ComputableInPolyTime (fun p : (ℕ × EdmondsState) × (ℕ × ℕ) =>
      (pathToRoot p.1.1 p.1.2 (p.1.2.top.getD p.2.2 p.2.2)).takeWhile fun b =>
        decide (b ≠ ((pathToRoot p.1.1 p.1.2 (p.1.2.top.getD p.2.1 p.2.1)).find? fun b =>
          (pathToRoot p.1.1 p.1.2 (p.1.2.top.getD p.2.2 p.2.2)).contains b).getD
          (p.1.2.top.getD p.2.1 p.2.1))) encIn (encList encUnary) :=
    computableInPolyTime_listTakeWhileWithInput hpv
      (bool_not.comp (unary_eq' (snd encIn encUnary) (hlca.comp (fst encIn encUnary))))
  have hsubs := cons' hlca (listAppend' harmU harmV)
  have hteLookup : ComputableInPolyTime
      (fun q : ((ℕ × EdmondsState) × (ℕ × ℕ)) × ℕ => (q.1.1.2.treeEdge.getD q.2 none).getD (0, 0))
      (encPair encIn encUnary) encEdge := by
    have h := computableInPolyTime_optionGetDWithInput
      (listGetDWithInput (encEdmondsState_treeEdge_polyTime (hs.comp (fst encIn encUnary)))
        (snd encIn encUnary) none) (const (0, 0))
    simpa only [Function.comp_def] using h
  have hedgesU := mapWithInput (f := fun p b => (p.1.2.treeEdge.getD b none).getD (0, 0))
    harmU hteLookup
  have hedgesV := mapWithInput
    (f := fun p b => let e := (p.1.2.treeEdge.getD b none).getD (0, 0); (e.2, e.1))
    harmV (((snd encUnary encUnary).comp hteLookup).prod ((fst encUnary encUnary).comp hteLookup))
  have hedges := listAppend' (listAppend' hedgesU (cons' (hu.prod hv) (const []))) hedgesV
  have hvertsFn : ComputableInPolyTime
      (fun q : ((ℕ × EdmondsState) × (ℕ × ℕ)) × ℕ => vertsOf q.1.1.1 q.1.1.2.blossoms q.2)
      (encPair encIn encUnary) (encList encUnary) :=
    computableInPolyTime_vertsOf.comp
      (((hn.comp (fst encIn encUnary)).prod
        (encEdmondsState_blossoms_polyTime (hs.comp (fst encIn encUnary)))).prod
        (snd encIn encUnary))
  have hverts := flatMapWithInput (f := fun p b => vertsOf p.1.1 p.1.2.blossoms b) hsubs hvertsFn
  have hnewB := encBlossom_mk_polyTime hsubs hedges hverts (const (0 : ℤ)) (const true)
  have hnewId : ComputableInPolyTime
      (fun p : (ℕ × EdmondsState) × (ℕ × ℕ) => p.1.1 + p.1.2.blossoms.length) encIn encUnary :=
    unary_add' hn ((length_list encBlossom).comp (encEdmondsState_blossoms_polyTime hs))
  have hbloss' := listAppend' (encEdmondsState_blossoms_polyTime hs) (cons' hnewB (const []))
  have htop' := foldlWith_of_bounded_growth (step := fun newId t x => t.set x newId)
    hnewId hverts (encEdmondsState_top_polyTime hs)
    (computableInPolyTime_listSet
      ((snd encUnary (encList encUnary)).comp (fst (encPair encUnary (encList encUnary)) encUnary))
      (snd (encPair encUnary (encList encUnary)) encUnary)
      ((fst encUnary (encList encUnary)).comp (fst (encPair encUnary (encList encUnary)) encUnary)))
    (growth := fun p => 4 * (encIn p).length + 3)
    (by
      refine PolyBounded.of_forall_le 6 1 fun p => ?_
      have : ((encIn p).length + 1) ^ 1 = (encIn p).length + 1 := pow_one _
      omega)
    (fun p t x _ => by
      have hnL : p.1.1 ≤ (encIn p).length := by
        simp only [encIn, length_encPair, encUnary_apply, List.length_replicate]; omega
      have hblL : p.1.2.blossoms.length ≤ (encIn p).length := by
        have h1 := SizedListEncoding.length_le (encA := encBlossom) (encL := encList encBlossom)
          p.1.2.blossoms
        have h2 := encEdmondsState_blossoms_length_le p.1.2
        have h3 : (encEdmondsState p.1.2).length ≤ (encIn p).length := by
          simp only [encIn, length_encPair]; omega
        omega
      have h := length_encList_set_le encUnary t x (p.1.1 + p.1.2.blossoms.length)
      simp only [encUnary_apply, List.length_replicate] at h
      omega)
  have hlbl' := listAppend' (encEdmondsState_label_polyTime hs) (const [1])
  have hte' := listAppend' (encEdmondsState_treeEdge_polyTime hs)
    (cons' (listGetDWithInput (encEdmondsState_treeEdge_polyTime hs) hlca none) (const []))
  exact encEdmondsState_mk_polyTime
    (encEdmondsState_mate_polyTime hs) (encEdmondsState_y_polyTime hs)
    hbloss' htop' hlbl' hte' (encEdmondsState_augmented_polyTime hs)

end Papers.arxiv_2311_17010
