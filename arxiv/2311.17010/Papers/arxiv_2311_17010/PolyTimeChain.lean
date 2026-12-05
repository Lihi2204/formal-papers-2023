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


public import Papers.arxiv_2311_17010.PolyTimeChainDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Polynomial-Time Chain Decomposition (`Theorem~\ref{thm:ChainDecomposition}`)

Certifies `findChainDecompositionTable` and all table-level subroutines of
`Theorem~\ref{thm:ChainDecomposition}` under `Turing.MultiTapeTM.ComputableInPolyTime`.

## Main results

* `Papers.arxiv_2311_17010.computableInPolyTime_findChainDecompositionTable`
-/

public section

namespace Papers.arxiv_2311_17010

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-Time Certificates -/

private lemma computableInPolyTime_findSquareContainingTable :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ => findSquareContainingTable p.1 p.2)
      (encPair encAdjTable encUnary) (encOption encQuad) := by
  let encIn := encPair encAdjTable encUnary
  let encB := encPair encIn encUnary
  let encC := encPair encB encUnary
  let encD := encPair encC encUnary
  have hadj : ComputableInPolyTime (fun p : _ × ℕ => p.1) encIn encAdjTable :=
    fst encAdjTable encUnary
  have hx : ComputableInPolyTime (fun p : _ × ℕ => p.2) encIn encUnary :=
    snd encAdjTable encUnary
  have hn : ComputableInPolyTime (fun p : _ × ℕ => p.1.length) encIn encUnary :=
    (length_list (encList encBool)).comp hadj
  simp only [findSquareContainingTable_apply]
  refine computableInPolyTime_listFindSomeWithInput (unary_range' hn) ?_
  have hadjB := hadj.comp (fst encIn encUnary)
  have hxB := hx.comp (fst encIn encUnary)
  have hnB := hn.comp (fst encIn encUnary)
  have hbB := snd encIn encUnary
  have hinnerC : ComputableInPolyTime (fun q : (List (List Bool) × ℕ) × ℕ =>
      (List.range q.1.1.length).findSome? fun c =>
        if decide (c ≠ q.1.2) && cAdj q.1.1 q.2 c then
          (List.range q.1.1.length).findSome? fun d =>
            if decide (d ≠ q.2) && cAdj q.1.1 c d && cAdj q.1.1 d q.1.2 then
              some (q.1.2, q.2, c, d)
            else none
        else none) encB (encOption encQuad) := by
    refine computableInPolyTime_listFindSomeWithInput (unary_range' hnB) ?_
    have hadjC := hadjB.comp (fst encB encUnary)
    have hxC := hxB.comp (fst encB encUnary)
    have hnC := hnB.comp (fst encB encUnary)
    have hbC := hbB.comp (fst encB encUnary)
    have hcC := snd encB encUnary
    have hinnerD : ComputableInPolyTime (fun r : ((List (List Bool) × ℕ) × ℕ) × ℕ =>
        (List.range r.1.1.1.length).findSome? fun d =>
          if decide (d ≠ r.1.2) && cAdj r.1.1.1 r.2 d && cAdj r.1.1.1 d r.1.1.2 then
            some (r.1.1.2, r.1.2, r.2, d)
          else none) encC (encOption encQuad) := by
      refine computableInPolyTime_listFindSomeWithInput (unary_range' hnC) ?_
      have hadjD := hadjC.comp (fst encC encUnary)
      have hxD := hxC.comp (fst encC encUnary)
      have hbD := hbC.comp (fst encC encUnary)
      have hcD := hcC.comp (fst encC encUnary)
      have hdD := snd encC encUnary
      have hcond := bool_and.comp
        ((bool_and.comp ((bool_not.comp (unary_eq' hdD hbD)).prod
          (computableInPolyTime_cAdj hadjD hcD hdD))).prod
          (computableInPolyTime_cAdj hadjD hdD hxD))
      exact ComputableInPolyTime.ite hcond
        ((optionSome encQuad).comp (hxD.prod (hbD.prod (hcD.prod hdD))))
        (const (encOut := encOption encQuad) none)
    exact ComputableInPolyTime.ite
      (bool_and.comp ((bool_not.comp (unary_eq' hcC hxC)).prod
        (computableInPolyTime_cAdj hadjC hbC hcC)))
      hinnerD (const (encOut := encOption encQuad) none)
  exact ComputableInPolyTime.ite (computableInPolyTime_cAdj hadjB hxB hbB)
    hinnerC (const (encOut := encOption encQuad) none)

private lemma computableInPolyTime_sqShareBoolTable :
    ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × ℕ => sqShareBoolTable p.1.1 p.1.2 p.2)
      (encPair (encPair encAdjTable encUnary) encUnary) encBool := by
  let encP := encPair encAdjTable encUnary
  let encIn := encPair encP encUnary
  have hadj : ComputableInPolyTime (fun p : _ × ℕ => p.1.1) encIn encAdjTable :=
    (fst encAdjTable encUnary).comp (fst encP encUnary)
  have hx : ComputableInPolyTime (fun p : _ × ℕ => p.1.2) encIn encUnary :=
    (snd encAdjTable encUnary).comp (fst encP encUnary)
  have hy : ComputableInPolyTime (fun p : _ × ℕ => p.2) encIn encUnary := snd encP encUnary
  have hn := (length_list (encList encBool)).comp hadj
  have hnx : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ =>
      (List.range p.1.1.length).filter fun w => cAdj p.1.1 p.1.2 w) encIn (encList encUnary) :=
    filterWithInput (unary_range' hn)
      (computableInPolyTime_cAdj (hadj.comp (fst encIn encUnary))
        (hx.comp (fst encIn encUnary)) (snd encIn encUnary))
  have hny : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ =>
      (List.range p.1.1.length).filter fun w => cAdj p.1.1 p.2 w) encIn (encList encUnary) :=
    filterWithInput (unary_range' hn)
      (computableInPolyTime_cAdj (hadj.comp (fst encIn encUnary))
        (hy.comp (fst encIn encUnary)) (snd encIn encUnary))
  have hbranch1 : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ =>
      ((List.range p.1.1.length).filter fun w => cAdj p.1.1 p.1.2 w).any fun a =>
        ((List.range p.1.1.length).filter fun w => cAdj p.1.1 p.2 w).any fun b =>
          decide (a ≠ p.2) && decide (b ≠ p.1.2) && decide (a ≠ b) && cAdj p.1.1 a b)
      encIn encBool := by
    let encA := encPair encIn encUnary
    refine anyWithInput hnx ?_
    refine anyWithInput (hny.comp (fst encIn encUnary)) ?_
    have hadj2 := hadj.comp ((fst encIn encUnary).comp (fst encA encUnary))
    have hx2 := hx.comp ((fst encIn encUnary).comp (fst encA encUnary))
    have hy2 := hy.comp ((fst encIn encUnary).comp (fst encA encUnary))
    have ha2 := (snd encIn encUnary).comp (fst encA encUnary)
    have hb2 := snd encA encUnary
    exact bool_and.comp
      ((bool_and.comp
        ((bool_and.comp ((bool_not.comp (unary_eq' ha2 hy2)).prod
          (bool_not.comp (unary_eq' hb2 hx2)))).prod
          (bool_not.comp (unary_eq' ha2 hb2)))).prod
        (computableInPolyTime_cAdj hadj2 ha2 hb2))
  have hbranch2 : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ =>
      ((List.range p.1.1.length).filter fun w => cAdj p.1.1 p.1.2 w).any fun b =>
        ((List.range p.1.1.length).filter fun w => cAdj p.1.1 p.1.2 w).any fun d =>
          decide (b ≠ d) && cAdj p.1.1 p.2 b && cAdj p.1.1 p.2 d) encIn encBool := by
    let encA := encPair encIn encUnary
    refine anyWithInput hnx ?_
    refine anyWithInput (hnx.comp (fst encIn encUnary)) ?_
    have hadj2 := hadj.comp ((fst encIn encUnary).comp (fst encA encUnary))
    have hy2 := hy.comp ((fst encIn encUnary).comp (fst encA encUnary))
    have hb2 := (snd encIn encUnary).comp (fst encA encUnary)
    have hd2 := snd encA encUnary
    exact bool_and.comp
      ((bool_and.comp ((bool_not.comp (unary_eq' hb2 hd2)).prod
        (computableInPolyTime_cAdj hadj2 hy2 hb2))).prod
        (computableInPolyTime_cAdj hadj2 hy2 hd2))
  exact bool_and.comp
    ((bool_not.comp (unary_eq' hx hy)).prod
      (bool_or.comp ((bool_and.comp ((computableInPolyTime_cAdj hadj hx hy).prod hbranch1)).prod
        hbranch2)))

private lemma computableInPolyTime_sqComponentTable :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ => sqComponentTable p.1 p.2)
      (encPair encAdjTable encUnary) (encList encUnary) := by
  let encIn := encPair encAdjTable encUnary
  have hadj : ComputableInPolyTime (fun p : _ × ℕ => p.1) encIn encAdjTable :=
    fst encAdjTable encUnary
  have hv : ComputableInPolyTime (fun p : _ × ℕ => p.2) encIn encUnary :=
    snd encAdjTable encUnary
  have hstep : ComputableInPolyTime
      (fun q : (List (List Bool) × List ℕ) × ℕ => sqComponentStepTable q.1.1 q.1.2)
      (encPair (encPair encAdjTable (encList encUnary)) encUnary) (encList encUnary) := by
    let encQ := encPair (encPair encAdjTable (encList encUnary)) encUnary
    let encY := encPair encQ encUnary
    have ha := (fst encAdjTable (encList encUnary)).comp
      (fst (encPair encAdjTable (encList encUnary)) encUnary)
    have hc := (snd encAdjTable (encList encUnary)).comp
      (fst (encPair encAdjTable (encList encUnary)) encUnary)
    have hfil : ComputableInPolyTime (fun q : (List (List Bool) × List ℕ) × ℕ =>
        (List.range q.1.1.length).filter fun y =>
          !(q.1.2.contains y) && q.1.2.any fun x => sqShareBoolTable q.1.1 x y)
        encQ (encList encUnary) := by
      refine filterWithInput (unary_range' ((length_list (encList encBool)).comp ha)) ?_
      have ha1 := ha.comp (fst encQ encUnary)
      have hc1 := hc.comp (fst encQ encUnary)
      have hy1 := snd encQ encUnary
      have hany := anyWithInput
        (test := fun (q : ((List (List Bool) × List ℕ) × ℕ) × ℕ) (x : ℕ) =>
          sqShareBoolTable q.1.1.1 x q.2)
        hc1
        (computableInPolyTime_sqShareBoolTable.comp
          (((ha1.comp (fst encY encUnary)).prod (snd encY encUnary)).prod
            (hy1.comp (fst encY encUnary))))
      exact bool_and.comp ((bool_not.comp (computableInPolyTime_listContains hc1 hy1)).prod hany)
    exact listAppend' hc hfil
  have hinit : ComputableInPolyTime (fun p : List (List Bool) × ℕ => [p.2])
      encIn (encList encUnary) :=
    (cons encUnary).comp (hv.prod (const (encOut := encList encUnary) []))
  exact foldlWith_of_bounded_growth
    (step := fun (adj : List (List Bool)) (acc : List ℕ) (_ : ℕ) => sqComponentStepTable adj acc)
    hadj (unary_range' ((length_list (encList encBool)).comp hadj)) hinit hstep
    (growth := fun p => (encIn p).length * (2 * (encIn p).length + 1) + 1)
    (by
      refine PolyBounded.of_forall_le 4 2 fun p => ?_
      set L := (encIn p).length
      have hpow : (L + 1) ^ 2 = L ^ 2 + 2 * L + 1 := by ring
      nlinarith)
    (fun p acc _ _ => by
      simp only [sqComponentStepTable_eq]
      rw [length_encList_append]
      have hfil_le := length_encList_unary_le
        ((List.range p.1.length).filter fun y =>
          !(acc.contains y) && acc.any fun x => sqShareBoolTable p.1 x y)
        p.1.length p.1.length
        ((List.length_filter_le _ _).trans (by simp))
        (fun y hy => Nat.le_of_lt (List.mem_range.mp (List.mem_filter.mp hy).1))
      have hn_le : p.1.length ≤ (encIn p).length := by
        have h1 := SizedListEncoding.length_le (encA := encList encBool)
          (encL := encAdjTable) p.1
        have h2 : (encAdjTable p.1).length ≤ (encIn p).length := by
          simp only [encIn, length_encPair]; omega
        omega
      have hmul : p.1.length * (2 * p.1.length + 1) ≤
          (encIn p).length * (2 * (encIn p).length + 1) :=
        Nat.mul_le_mul hn_le (by omega)
      omega)

private lemma computableInPolyTime_findHexagonInTable :
    ComputableInPolyTime (fun p : List (List Bool) × List ℕ => findHexagonInTable p.1 p.2)
      (encPair encAdjTable (encList encUnary)) (encOption (encList encUnary)) := by
  let encIn := encPair encAdjTable (encList encUnary)
  let encZ := encPair encIn encUnary
  have hadj : ComputableInPolyTime (fun p : _ × _ => p.1) encIn encAdjTable :=
    fst encAdjTable (encList encUnary)
  have hC : ComputableInPolyTime (fun p : _ × _ => p.2) encIn (encList encUnary) :=
    snd encAdjTable (encList encUnary)
  simp only [findHexagonInTable_apply]
  refine computableInPolyTime_listFindSomeWithInput
    (unary_range' ((length_list (encList encBool)).comp hadj)) ?_
  have hadj1 := hadj.comp (fst encIn encUnary)
  have hC1 := hC.comp (fst encIn encUnary)
  have hz1 := snd encIn encUnary
  have hn1 := (length_list (encList encBool)).comp hadj1
  have hnz : ComputableInPolyTime (fun q : (List (List Bool) × List ℕ) × ℕ =>
      (List.range q.1.1.length).filter fun w => cAdj q.1.1 q.2 w) encZ (encList encUnary) :=
    filterWithInput (unary_range' hn1)
      (computableInPolyTime_cAdj (hadj1.comp (fst encZ encUnary))
        (hz1.comp (fst encZ encUnary)) (snd encZ encUnary))
  have ha1 := listGetDWithInput hnz (const 0) 0
  have ha2 := listGetDWithInput hnz (const 1) 0
  have ha3 := listGetDWithInput hnz (const 2) 0
  have mkFind : ∀ {u v : ((List (List Bool) × List ℕ) × ℕ) → ℕ},
      ComputableInPolyTime u encZ encUnary → ComputableInPolyTime v encZ encUnary →
      ComputableInPolyTime (fun q : (List (List Bool) × List ℕ) × ℕ =>
        (List.range q.1.1.length).find? fun b =>
          decide (b ≠ q.2) && decide (b ≠ ((List.range q.1.1.length).filter fun w =>
              cAdj q.1.1 q.2 w).getD 0 0) &&
            decide (b ≠ ((List.range q.1.1.length).filter fun w =>
              cAdj q.1.1 q.2 w).getD 1 0) &&
            decide (b ≠ ((List.range q.1.1.length).filter fun w =>
              cAdj q.1.1 q.2 w).getD 2 0) &&
            cAdj q.1.1 (u q) b && cAdj q.1.1 (v q) b) encZ (encOption encUnary) := by
    intro u v hu hv
    refine findWithInput (unary_range' hn1) ?_
    have hadj2 := hadj1.comp (fst encZ encUnary)
    have hz2 := hz1.comp (fst encZ encUnary)
    have ha12 := ha1.comp (fst encZ encUnary)
    have ha22 := ha2.comp (fst encZ encUnary)
    have ha32 := ha3.comp (fst encZ encUnary)
    have hu2 := hu.comp (fst encZ encUnary)
    have hv2 := hv.comp (fst encZ encUnary)
    have hb2 := snd encZ encUnary
    exact bool_and.comp
      ((bool_and.comp
        ((bool_and.comp
          ((bool_and.comp
            ((bool_and.comp ((bool_not.comp (unary_eq' hb2 hz2)).prod
              (bool_not.comp (unary_eq' hb2 ha12)))).prod
              (bool_not.comp (unary_eq' hb2 ha22)))).prod
            (bool_not.comp (unary_eq' hb2 ha32)))).prod
          (computableInPolyTime_cAdj hadj2 hu2 hb2))).prod
        (computableInPolyTime_cAdj hadj2 hv2 hb2))
  have hf12 := mkFind ha1 ha2
  have hf23 := mkFind ha2 ha3
  have hf31 := mkFind ha3 ha1
  let enc1 := encPair encZ encUnary
  let enc2 := encPair enc1 encUnary
  let enc3 := encPair enc2 encUnary
  have hbody3 : ComputableInPolyTime
      (fun r : ((((List (List Bool) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        if decide (r.1.1.2 ≠ r.1.2) && decide (r.1.1.2 ≠ r.2) && decide (r.1.2 ≠ r.2) then
          some [r.1.1.1.2,
            ((List.range r.1.1.1.1.1.length).filter fun w => cAdj r.1.1.1.1.1 r.1.1.1.2 w).getD 0 0,
            ((List.range r.1.1.1.1.1.length).filter fun w => cAdj r.1.1.1.1.1 r.1.1.1.2 w).getD 1 0,
            ((List.range r.1.1.1.1.1.length).filter fun w => cAdj r.1.1.1.1.1 r.1.1.1.2 w).getD 2 0,
            r.1.1.2, r.1.2, r.2]
        else none) enc3 (encOption (encList encUnary)) := by
    have hq3 := (fst encZ encUnary).comp ((fst enc1 encUnary).comp (fst enc2 encUnary))
    have hb12 := (snd encZ encUnary).comp ((fst enc1 encUnary).comp (fst enc2 encUnary))
    have hb23 := (snd enc1 encUnary).comp (fst enc2 encUnary)
    have hb31 := snd enc2 encUnary
    have hcond := bool_and.comp
      ((bool_and.comp ((bool_not.comp (unary_eq' hb12 hb23)).prod
        (bool_not.comp (unary_eq' hb12 hb31)))).prod
        (bool_not.comp (unary_eq' hb23 hb31)))
    have hlist : ComputableInPolyTime
        (fun r : ((((List (List Bool) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          [r.1.1.1.2,
            ((List.range r.1.1.1.1.1.length).filter fun w => cAdj r.1.1.1.1.1 r.1.1.1.2 w).getD 0 0,
            ((List.range r.1.1.1.1.1.length).filter fun w => cAdj r.1.1.1.1.1 r.1.1.1.2 w).getD 1 0,
            ((List.range r.1.1.1.1.1.length).filter fun w => cAdj r.1.1.1.1.1 r.1.1.1.2 w).getD 2 0,
            r.1.1.2, r.1.2, r.2]) enc3 (encList encUnary) :=
      (cons encUnary).comp ((hz1.comp hq3).prod
        ((cons encUnary).comp ((ha1.comp hq3).prod
          ((cons encUnary).comp ((ha2.comp hq3).prod
            ((cons encUnary).comp ((ha3.comp hq3).prod
              ((cons encUnary).comp (hb12.prod
                ((cons encUnary).comp (hb23.prod
                  ((cons encUnary).comp
                    (hb31.prod (const (encOut := encList encUnary) []))))))))))))))
    exact ComputableInPolyTime.ite hcond
      ((optionSome (encList encUnary)).comp hlist)
      (const (encOut := encOption (encList encUnary)) none)
  have hbody2 := optionElimWithInput
    (body := fun (r : (((List (List Bool) × List ℕ) × ℕ) × ℕ) × ℕ) (b₃₁ : ℕ) =>
      if decide (r.1.2 ≠ r.2) && decide (r.1.2 ≠ b₃₁) && decide (r.2 ≠ b₃₁) then
        some [r.1.1.2,
          ((List.range r.1.1.1.1.length).filter fun w => cAdj r.1.1.1.1 r.1.1.2 w).getD 0 0,
          ((List.range r.1.1.1.1.length).filter fun w => cAdj r.1.1.1.1 r.1.1.2 w).getD 1 0,
          ((List.range r.1.1.1.1.length).filter fun w => cAdj r.1.1.1.1 r.1.1.2 w).getD 2 0,
          r.1.2, r.2, b₃₁]
      else none)
    (hf31.comp ((fst encZ encUnary).comp (fst enc1 encUnary)))
    (const (encOut := encOption (encList encUnary)) none) hbody3
  have hbody1 := optionElimWithInput
    (body := fun (r : ((List (List Bool) × List ℕ) × ℕ) × ℕ) (b₂₃ : ℕ) =>
      ((List.range r.1.1.1.length).find? fun b =>
        decide (b ≠ r.1.2) && decide (b ≠ ((List.range r.1.1.1.length).filter fun w =>
            cAdj r.1.1.1 r.1.2 w).getD 0 0) &&
          decide (b ≠ ((List.range r.1.1.1.length).filter fun w =>
            cAdj r.1.1.1 r.1.2 w).getD 1 0) &&
          decide (b ≠ ((List.range r.1.1.1.length).filter fun w =>
            cAdj r.1.1.1 r.1.2 w).getD 2 0) &&
          cAdj r.1.1.1 (((List.range r.1.1.1.length).filter fun w =>
            cAdj r.1.1.1 r.1.2 w).getD 2 0) b &&
          cAdj r.1.1.1 (((List.range r.1.1.1.length).filter fun w =>
            cAdj r.1.1.1 r.1.2 w).getD 0 0) b).elim none fun b₃₁ =>
        if decide (r.2 ≠ b₂₃) && decide (r.2 ≠ b₃₁) && decide (b₂₃ ≠ b₃₁) then
          some [r.1.2,
            ((List.range r.1.1.1.length).filter fun w => cAdj r.1.1.1 r.1.2 w).getD 0 0,
            ((List.range r.1.1.1.length).filter fun w => cAdj r.1.1.1 r.1.2 w).getD 1 0,
            ((List.range r.1.1.1.length).filter fun w => cAdj r.1.1.1 r.1.2 w).getD 2 0,
            r.2, b₂₃, b₃₁]
        else none)
    (hf23.comp (fst encZ encUnary))
    (const (encOut := encOption (encList encUnary)) none) hbody2
  have hbody0 := optionElimWithInput
    (body := fun (q : (List (List Bool) × List ℕ) × ℕ) (b₁₂ : ℕ) =>
      let nz := (List.range q.1.1.length).filter fun w => cAdj q.1.1 q.2 w
      let a₁ := nz.getD 0 0; let a₂ := nz.getD 1 0; let a₃ := nz.getD 2 0
      let f23 := (List.range q.1.1.length).find? fun b =>
        decide (b ≠ q.2) && decide (b ≠ a₁) && decide (b ≠ a₂) && decide (b ≠ a₃) &&
          cAdj q.1.1 a₂ b && cAdj q.1.1 a₃ b
      let f31 := (List.range q.1.1.length).find? fun b =>
        decide (b ≠ q.2) && decide (b ≠ a₁) && decide (b ≠ a₂) && decide (b ≠ a₃) &&
          cAdj q.1.1 a₃ b && cAdj q.1.1 a₁ b
      f23.elim none fun b₂₃ =>
        f31.elim none fun b₃₁ =>
          if decide (b₁₂ ≠ b₂₃) && decide (b₁₂ ≠ b₃₁) && decide (b₂₃ ≠ b₃₁) then
            some [q.2, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁]
          else none)
    hf12 (const (encOut := encOption (encList encUnary)) none) hbody1
  exact ComputableInPolyTime.ite (computableInPolyTime_listContains hC1 hz1)
    (ComputableInPolyTime.ite (unary_beq ((length_list encUnary).comp hnz) (const 3))
      hbody0 (const (encOut := encOption (encList encUnary)) none))
    (const (encOut := encOption (encList encUnary)) none)

private lemma computableInPolyTime_extendRightTable :
    ComputableInPolyTime
      (fun p : List (List Bool) × (List ℕ × List ℕ) => extendRightTable p.1 p.2)
      (encPair encAdjTable (encPair (encList encUnary) (encList encUnary)))
      (encOption (encPair (encList encUnary) (encList encUnary))) := by
  let encUV := encPair (encList encUnary) (encList encUnary)
  let encIn := encPair encAdjTable encUV
  let enc1 := encPair encIn encUnary
  let enc2 := encPair enc1 encUnary
  let enc3 := encPair enc2 encUnary
  have hadj : ComputableInPolyTime (fun p : _ × _ => p.1) encIn encAdjTable :=
    fst encAdjTable encUV
  have huv : ComputableInPolyTime (fun p : _ × _ => p.2) encIn encUV := snd encAdjTable encUV
  have hu := (fst (encList encUnary) (encList encUnary)).comp huv
  have hv := (snd (encList encUnary) (encList encUnary)).comp huv
  have hbody2 : ComputableInPolyTime
      (fun r : ((List (List Bool) × (List ℕ × List ℕ)) × ℕ) × ℕ =>
        (List.range r.1.1.1.length).findSome? fun u' =>
          if !((r.1.1.2.1 ++ r.1.1.2.2).contains u') && cAdj r.1.1.1 r.1.2 u' then
            (List.range r.1.1.1.length).findSome? fun v' =>
              if !((r.1.1.2.1 ++ r.1.1.2.2).contains v') && decide (u' ≠ v') &&
                  cAdj r.1.1.1 r.2 v' && cAdj r.1.1.1 u' v' then
                some (r.1.1.2.1 ++ [u'], r.1.1.2.2 ++ [v'])
              else none
          else none) enc2 (encOption encUV) := by
    have hp2 := (fst encIn encUnary).comp (fst enc1 encUnary)
    have hadj2 := hadj.comp hp2
    have hu2 := hu.comp hp2
    have hv2 := hv.comp hp2
    have hused2 := listAppend' hu2 hv2
    have hur2 := (snd encIn encUnary).comp (fst enc1 encUnary)
    have hvr2 := snd enc1 encUnary
    have hn2 := (length_list (encList encBool)).comp hadj2
    refine computableInPolyTime_listFindSomeWithInput (unary_range' hn2) ?_
    have hadj3 := hadj2.comp (fst enc2 encUnary)
    have hu3 := hu2.comp (fst enc2 encUnary)
    have hv3 := hv2.comp (fst enc2 encUnary)
    have hused3 := hused2.comp (fst enc2 encUnary)
    have hur3 := hur2.comp (fst enc2 encUnary)
    have hvr3 := hvr2.comp (fst enc2 encUnary)
    have hn3 := hn2.comp (fst enc2 encUnary)
    have hu'3 := snd enc2 encUnary
    have hinner : ComputableInPolyTime
        (fun s : (((List (List Bool) × (List ℕ × List ℕ)) × ℕ) × ℕ) × ℕ =>
          (List.range s.1.1.1.1.length).findSome? fun v' =>
            if !((s.1.1.1.2.1 ++ s.1.1.1.2.2).contains v') && decide (s.2 ≠ v') &&
                cAdj s.1.1.1.1 s.1.2 v' && cAdj s.1.1.1.1 s.2 v' then
              some (s.1.1.1.2.1 ++ [s.2], s.1.1.1.2.2 ++ [v'])
            else none) enc3 (encOption encUV) := by
      refine computableInPolyTime_listFindSomeWithInput (unary_range' hn3) ?_
      have hadj4 := hadj3.comp (fst enc3 encUnary)
      have hu4 := hu3.comp (fst enc3 encUnary)
      have hv4 := hv3.comp (fst enc3 encUnary)
      have hused4 := hused3.comp (fst enc3 encUnary)
      have hvr4 := hvr3.comp (fst enc3 encUnary)
      have hu'4 := hu'3.comp (fst enc3 encUnary)
      have hv'4 := snd enc3 encUnary
      have hcond := bool_and.comp
        ((bool_and.comp
          ((bool_and.comp ((bool_not.comp (computableInPolyTime_listContains hused4 hv'4)).prod
            (bool_not.comp (unary_eq' hu'4 hv'4)))).prod
            (computableInPolyTime_cAdj hadj4 hvr4 hv'4))).prod
          (computableInPolyTime_cAdj hadj4 hu'4 hv'4))
      have hpair := (listAppend' hu4
          ((cons encUnary).comp (hu'4.prod (const (encOut := encList encUnary) [])))).prod
        (listAppend' hv4
          ((cons encUnary).comp (hv'4.prod (const (encOut := encList encUnary) []))))
      exact ComputableInPolyTime.ite hcond
        ((optionSome encUV).comp hpair) (const (encOut := encOption encUV) none)
    exact ComputableInPolyTime.ite
      (bool_and.comp ((bool_not.comp (computableInPolyTime_listContains hused3 hu'3)).prod
        (computableInPolyTime_cAdj hadj3 hur3 hu'3)))
      hinner (const (encOut := encOption encUV) none)
  have hbody1 := optionElimWithInput
    (body := fun (q : (List (List Bool) × (List ℕ × List ℕ)) × ℕ) (vr : ℕ) =>
      (List.range q.1.1.length).findSome? fun u' =>
        if !((q.1.2.1 ++ q.1.2.2).contains u') && cAdj q.1.1 q.2 u' then
          (List.range q.1.1.length).findSome? fun v' =>
            if !((q.1.2.1 ++ q.1.2.2).contains v') && decide (u' ≠ v') &&
                cAdj q.1.1 vr v' && cAdj q.1.1 u' v' then
              some (q.1.2.1 ++ [u'], q.1.2.2 ++ [v'])
            else none
        else none)
    ((computableInPolyTime_listHead? encUnary).comp
      ((listReverse encUnary).comp (hv.comp (fst encIn encUnary))))
    (const (encOut := encOption encUV) none) hbody2
  exact optionElimWithInput
    (body := fun (p : List (List Bool) × (List ℕ × List ℕ)) (ur : ℕ) =>
      p.2.2.reverse.head?.elim none fun vr =>
        (List.range p.1.length).findSome? fun u' =>
          if !((p.2.1 ++ p.2.2).contains u') && cAdj p.1 ur u' then
            (List.range p.1.length).findSome? fun v' =>
              if !((p.2.1 ++ p.2.2).contains v') && decide (u' ≠ v') &&
                  cAdj p.1 vr v' && cAdj p.1 u' v' then
                some (p.2.1 ++ [u'], p.2.2 ++ [v'])
              else none
          else none)
    ((computableInPolyTime_listHead? encUnary).comp ((listReverse encUnary).comp hu))
    (const (encOut := encOption encUV) none) hbody1

private lemma computableInPolyTime_extendLeftTable :
    ComputableInPolyTime
      (fun p : List (List Bool) × (List ℕ × List ℕ) => extendLeftTable p.1 p.2)
      (encPair encAdjTable (encPair (encList encUnary) (encList encUnary)))
      (encOption (encPair (encList encUnary) (encList encUnary))) := by
  let encUV := encPair (encList encUnary) (encList encUnary)
  let encIn := encPair encAdjTable encUV
  let enc1 := encPair encIn encUnary
  let enc2 := encPair enc1 encUnary
  let enc3 := encPair enc2 encUnary
  have hadj : ComputableInPolyTime (fun p : _ × _ => p.1) encIn encAdjTable :=
    fst encAdjTable encUV
  have huv : ComputableInPolyTime (fun p : _ × _ => p.2) encIn encUV := snd encAdjTable encUV
  have hu := (fst (encList encUnary) (encList encUnary)).comp huv
  have hv := (snd (encList encUnary) (encList encUnary)).comp huv
  have hbody2 : ComputableInPolyTime
      (fun r : ((List (List Bool) × (List ℕ × List ℕ)) × ℕ) × ℕ =>
        (List.range r.1.1.1.length).findSome? fun u' =>
          if !((r.1.1.2.1 ++ r.1.1.2.2).contains u') && cAdj r.1.1.1 u' r.1.2 then
            (List.range r.1.1.1.length).findSome? fun v' =>
              if !((r.1.1.2.1 ++ r.1.1.2.2).contains v') && decide (u' ≠ v') &&
                  cAdj r.1.1.1 v' r.2 && cAdj r.1.1.1 u' v' then
                some (u' :: r.1.1.2.1, v' :: r.1.1.2.2)
              else none
          else none) enc2 (encOption encUV) := by
    have hp2 := (fst encIn encUnary).comp (fst enc1 encUnary)
    have hadj2 := hadj.comp hp2
    have hu2 := hu.comp hp2
    have hv2 := hv.comp hp2
    have hused2 := listAppend' hu2 hv2
    have hu02 := (snd encIn encUnary).comp (fst enc1 encUnary)
    have hv02 := snd enc1 encUnary
    have hn2 := (length_list (encList encBool)).comp hadj2
    refine computableInPolyTime_listFindSomeWithInput (unary_range' hn2) ?_
    have hadj3 := hadj2.comp (fst enc2 encUnary)
    have hu3 := hu2.comp (fst enc2 encUnary)
    have hv3 := hv2.comp (fst enc2 encUnary)
    have hused3 := hused2.comp (fst enc2 encUnary)
    have hu03 := hu02.comp (fst enc2 encUnary)
    have hv03 := hv02.comp (fst enc2 encUnary)
    have hn3 := hn2.comp (fst enc2 encUnary)
    have hu'3 := snd enc2 encUnary
    have hinner : ComputableInPolyTime
        (fun s : (((List (List Bool) × (List ℕ × List ℕ)) × ℕ) × ℕ) × ℕ =>
          (List.range s.1.1.1.1.length).findSome? fun v' =>
            if !((s.1.1.1.2.1 ++ s.1.1.1.2.2).contains v') && decide (s.2 ≠ v') &&
                cAdj s.1.1.1.1 v' s.1.2 && cAdj s.1.1.1.1 s.2 v' then
              some (s.2 :: s.1.1.1.2.1, v' :: s.1.1.1.2.2)
            else none) enc3 (encOption encUV) := by
      refine computableInPolyTime_listFindSomeWithInput (unary_range' hn3) ?_
      have hadj4 := hadj3.comp (fst enc3 encUnary)
      have hu4 := hu3.comp (fst enc3 encUnary)
      have hv4 := hv3.comp (fst enc3 encUnary)
      have hused4 := hused3.comp (fst enc3 encUnary)
      have hv04 := hv03.comp (fst enc3 encUnary)
      have hu'4 := hu'3.comp (fst enc3 encUnary)
      have hv'4 := snd enc3 encUnary
      have hcond := bool_and.comp
        ((bool_and.comp
          ((bool_and.comp ((bool_not.comp (computableInPolyTime_listContains hused4 hv'4)).prod
            (bool_not.comp (unary_eq' hu'4 hv'4)))).prod
            (computableInPolyTime_cAdj hadj4 hv'4 hv04))).prod
          (computableInPolyTime_cAdj hadj4 hu'4 hv'4))
      have hpair := ((cons encUnary).comp (hu'4.prod hu4)).prod
        ((cons encUnary).comp (hv'4.prod hv4))
      exact ComputableInPolyTime.ite hcond
        ((optionSome encUV).comp hpair) (const (encOut := encOption encUV) none)
    exact ComputableInPolyTime.ite
      (bool_and.comp ((bool_not.comp (computableInPolyTime_listContains hused3 hu'3)).prod
        (computableInPolyTime_cAdj hadj3 hu'3 hu03)))
      hinner (const (encOut := encOption encUV) none)
  have hbody1 := optionElimWithInput
    (body := fun (q : (List (List Bool) × (List ℕ × List ℕ)) × ℕ) (v0 : ℕ) =>
      (List.range q.1.1.length).findSome? fun u' =>
        if !((q.1.2.1 ++ q.1.2.2).contains u') && cAdj q.1.1 u' q.2 then
          (List.range q.1.1.length).findSome? fun v' =>
            if !((q.1.2.1 ++ q.1.2.2).contains v') && decide (u' ≠ v') &&
                cAdj q.1.1 v' v0 && cAdj q.1.1 u' v' then
              some (u' :: q.1.2.1, v' :: q.1.2.2)
            else none
        else none)
    ((computableInPolyTime_listHead? encUnary).comp (hv.comp (fst encIn encUnary)))
    (const (encOut := encOption encUV) none) hbody2
  exact optionElimWithInput
    (body := fun (p : List (List Bool) × (List ℕ × List ℕ)) (u0 : ℕ) =>
      p.2.2.head?.elim none fun v0 =>
        (List.range p.1.length).findSome? fun u' =>
          if !((p.2.1 ++ p.2.2).contains u') && cAdj p.1 u' u0 then
            (List.range p.1.length).findSome? fun v' =>
              if !((p.2.1 ++ p.2.2).contains v') && decide (u' ≠ v') &&
                  cAdj p.1 v' v0 && cAdj p.1 u' v' then
                some (u' :: p.2.1, v' :: p.2.2)
              else none
          else none)
    ((computableInPolyTime_listHead? encUnary).comp hu)
    (const (encOut := encOption encUV) none) hbody1

private lemma computableInPolyTime_extendLadderIterTable :
    ComputableInPolyTime
      (fun p : List (List Bool) × (List ℕ × List ℕ) => extendLadderIterTable p.1 p.2)
      (encPair encAdjTable (encPair (encList encUnary) (encList encUnary)))
      (encPair (encList encUnary) (encList encUnary)) := by
  let encUV := encPair (encList encUnary) (encList encUnary)
  let encIn := encPair encAdjTable encUV
  have hadj : ComputableInPolyTime (fun p : _ × _ => p.1) encIn encAdjTable :=
    fst encAdjTable encUV
  have huv : ComputableInPolyTime (fun p : _ × _ => p.2) encIn encUV := snd encAdjTable encUV
  have hstep1 : ComputableInPolyTime
      (fun p : List (List Bool) × (List ℕ × List ℕ) => extendLadderStepTable p.1 p.2)
      encIn encUV := by
    simp only [extendLadderStepTable_apply]
    have hL := optionElimWithInput (body := fun (_ : List (List Bool) × (List ℕ × List ℕ)) x => x)
      computableInPolyTime_extendLeftTable huv (snd encIn encUV)
    exact optionElimWithInput (body := fun (_ : List (List Bool) × (List ℕ × List ℕ)) x => x)
      computableInPolyTime_extendRightTable hL (snd encIn encUV)
  have hstep : ComputableInPolyTime
      (fun q : (List (List Bool) × (List ℕ × List ℕ)) × ℕ => extendLadderStepTable q.1.1 q.1.2)
      (encPair encIn encUnary) encUV :=
    Eq.subst (motive := fun fn => ComputableInPolyTime fn (encPair encIn encUnary) encUV)
      (by funext ⟨⟨adj, uv⟩, _⟩; rfl) (hstep1.comp (fst encIn encUnary))
  exact foldlWith_of_bounded_growth
    (step := fun (adj : List (List Bool)) (st : List ℕ × List ℕ) (_ : ℕ) =>
      extendLadderStepTable adj st)
    hadj (unary_range' ((length_list (encList encBool)).comp hadj)) huv hstep
    (growth := fun p => 10 * (encIn p).length + 10)
    (by
      refine PolyBounded.of_forall_le 10 1 fun p => ?_
      dsimp only [encIn, encUV]
      rw [pow_one]
      omega)
    (fun p st _ _ => by
      have hn_le : p.1.length ≤ (encIn p).length := by
        have h1 := SizedListEncoding.length_le (encA := encList encBool)
          (encL := encAdjTable) p.1
        have h2 : (encAdjTable p.1).length ≤ (encIn p).length := by
          simp only [encIn, length_encPair]; omega
        omega
      simp only [extendLadderStepTable_apply]
      cases hR : extendRightTable p.1 st with
      | some res =>
        rw [extendRightTable_eq] at hR
        cases h1 : st.1.reverse.head? with
        | none => rw [h1] at hR; cases hR
        | some ur =>
          rw [h1, Option.elim_some] at hR
          cases h2 : st.2.reverse.head? with
          | none => rw [h2] at hR; cases hR
          | some vr =>
            rw [h2, Option.elim_some] at hR
            obtain ⟨u', hu', hR1⟩ := List.exists_of_findSome?_eq_some hR
            split_ifs at hR1
            obtain ⟨v', hv', hR2⟩ := List.exists_of_findSome?_eq_some hR1
            split_ifs at hR2
            have hres := Option.some.inj hR2; subst hres
            have hu'lt := List.mem_range.mp hu'; have hv'lt := List.mem_range.mp hv'
            simp only [Option.elim_some, id_eq, length_encPair, length_encList_append,
              encList_cons, encList_nil, List.append_nil, length_frame, encUnary_apply,
              List.length_replicate]
            omega
      | none =>
        simp only [Option.elim_none]
        cases hL : extendLeftTable p.1 st with
        | none => simp only [Option.elim_none]; omega
        | some res =>
          rw [extendLeftTable_eq] at hL
          cases h1 : st.1.head? with
          | none => rw [h1] at hL; cases hL
          | some u0 =>
            rw [h1, Option.elim_some] at hL
            cases h2 : st.2.head? with
            | none => rw [h2] at hL; cases hL
            | some v0 =>
              rw [h2, Option.elim_some] at hL
              obtain ⟨u', hu', hL1⟩ := List.exists_of_findSome?_eq_some hL
              split_ifs at hL1
              obtain ⟨v', hv', hL2⟩ := List.exists_of_findSome?_eq_some hL1
              split_ifs at hL2
              have hres := Option.some.inj hL2; subst hres
              have hu'lt := List.mem_range.mp hu'; have hv'lt := List.mem_range.mp hv'
              simp only [Option.elim_some, id_eq, length_encPair, encList_cons,
                List.length_append, length_frame, encUnary_apply, List.length_replicate]
              omega)

private lemma computableInPolyTime_buildFromHexTable :
    ComputableInPolyTime (fun p : List (List Bool) × List ℕ => buildFromHexTable p.1 p.2)
      (encPair encAdjTable (encList encUnary)) encTabComp := by
  let encIn := encPair encAdjTable (encList encUnary)
  have hadj : ComputableInPolyTime (fun p : _ × _ => p.1) encIn encAdjTable :=
    fst encAdjTable (encList encUnary)
  have hH : ComputableInPolyTime (fun p : _ × _ => p.2) encIn (encList encUnary) :=
    snd encAdjTable (encList encUnary)
  have hn := (length_list (encList encBool)).comp hadj
  have hz := listGetDWithInput hH (const 0) 0
  have ha1 := listGetDWithInput hH (const 1) 0
  have ha2 := listGetDWithInput hH (const 2) 0
  have ha3 := listGetDWithInput hH (const 3) 0
  have hb12 := listGetDWithInput hH (const 4) 0
  have hb23 := listGetDWithInput hH (const 5) 0
  have hb31 := listGetDWithInput hH (const 6) 0
  have mkW : ∀ {u v : List (List Bool) × List ℕ → ℕ},
      ComputableInPolyTime u encIn encUnary → ComputableInPolyTime v encIn encUnary →
      ComputableInPolyTime (fun p : List (List Bool) × List ℕ =>
        (List.range p.1.length).find? fun w =>
          !(p.2.contains w) && cAdj p.1 w (u p) && cAdj p.1 w (v p))
        encIn (encOption encUnary) := by
    intro u v hu hv
    refine findWithInput (unary_range' hn) ?_
    have hadj1 := hadj.comp (fst encIn encUnary)
    have hH1 := hH.comp (fst encIn encUnary)
    have hw := snd encIn encUnary
    exact bool_and.comp
      ((bool_and.comp ((bool_not.comp (computableInPolyTime_listContains hH1 hw)).prod
        (computableInPolyTime_cAdj hadj1 hw (hu.comp (fst encIn encUnary))))).prod
        (computableInPolyTime_cAdj hadj1 hw (hv.comp (fst encIn encUnary))))
  have mkList4 : ∀ {f1 f2 f3 f4 : (List (List Bool) × List ℕ) × ℕ → ℕ},
      ComputableInPolyTime f1 (encPair encIn encUnary) encUnary →
      ComputableInPolyTime f2 (encPair encIn encUnary) encUnary →
      ComputableInPolyTime f3 (encPair encIn encUnary) encUnary →
      ComputableInPolyTime f4 (encPair encIn encUnary) encUnary →
      ComputableInPolyTime (fun q => [f1 q, f2 q, f3 q, f4 q])
        (encPair encIn encUnary) (encList encUnary) := fun h1 h2 h3 h4 =>
    (cons encUnary).comp (h1.prod
      ((cons encUnary).comp (h2.prod
        ((cons encUnary).comp (h3.prod
          ((cons encUnary).comp (h4.prod (const (encOut := encList encUnary) []))))))))
  have hhex : ComputableInPolyTime (fun p : List (List Bool) × List ℕ =>
      (true, [p.2.getD 0 0, p.2.getD 1 0, p.2.getD 2 0, p.2.getD 3 0,
        p.2.getD 4 0, p.2.getD 5 0, p.2.getD 6 0], ([] : List ℕ))) encIn encTabComp :=
    (const true).prod
      (((cons encUnary).comp (hz.prod
        ((cons encUnary).comp (ha1.prod
          ((cons encUnary).comp (ha2.prod
            ((cons encUnary).comp (ha3.prod
              ((cons encUnary).comp (hb12.prod
                ((cons encUnary).comp (hb23.prod
                  ((cons encUnary).comp
                    (hb31.prod (const (encOut := encList encUnary) []))))))))))))))).prod
        (const (encOut := encList encUnary) []))
  have hp := fst encIn encUnary
  have hw := snd encIn encUnary
  have hb3 := optionElimWithInput
    (body := fun (p : List (List Bool) × List ℕ) (w : ℕ) =>
      (false, [p.2.getD 5 0, p.2.getD 3 0, p.2.getD 6 0, w],
        [p.2.getD 2 0, p.2.getD 0 0, p.2.getD 1 0, p.2.getD 4 0]))
    (mkW hb31 hb12) hhex
    ((const false).prod ((mkList4 (hb23.comp hp) (ha3.comp hp) (hb31.comp hp) hw).prod
      (mkList4 (ha2.comp hp) (hz.comp hp) (ha1.comp hp) (hb12.comp hp))))
  have hb2 := optionElimWithInput
    (body := fun (p : List (List Bool) × List ℕ) (w : ℕ) =>
      (false, [p.2.getD 4 0, p.2.getD 2 0, p.2.getD 5 0, w],
        [p.2.getD 1 0, p.2.getD 0 0, p.2.getD 3 0, p.2.getD 6 0]))
    (mkW hb23 hb31) hb3
    ((const false).prod ((mkList4 (hb12.comp hp) (ha2.comp hp) (hb23.comp hp) hw).prod
      (mkList4 (ha1.comp hp) (hz.comp hp) (ha3.comp hp) (hb31.comp hp))))
  exact optionElimWithInput
    (body := fun (p : List (List Bool) × List ℕ) (w : ℕ) =>
      (false, [p.2.getD 6 0, p.2.getD 1 0, p.2.getD 4 0, w],
        [p.2.getD 3 0, p.2.getD 0 0, p.2.getD 2 0, p.2.getD 5 0]))
    (mkW hb12 hb23) hb2
    ((const false).prod ((mkList4 (hb31.comp hp) (ha1.comp hp) (hb12.comp hp) hw).prod
      (mkList4 (ha3.comp hp) (hz.comp hp) (ha2.comp hp) (hb23.comp hp))))

private lemma computableInPolyTime_buildComponentTable :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ => buildComponentTable p.1 p.2)
      (encPair encAdjTable encUnary) encTabComp := by
  let encIn := encPair encAdjTable encUnary
  let encQ := encPair encIn encQuad
  have hadj : ComputableInPolyTime (fun p : _ × ℕ => p.1) encIn encAdjTable :=
    fst encAdjTable encUnary
  have hv : ComputableInPolyTime (fun p : _ × ℕ => p.2) encIn encUnary := snd encAdjTable encUnary
  have hp := fst encIn encQuad
  have hq := snd encIn encQuad
  have hadjQ := hadj.comp hp
  have hvQ := hv.comp hp
  have ha := (fst encUnary (encPair encUnary (encPair encUnary encUnary))).comp hq
  have hb := (fst encUnary (encPair encUnary encUnary)).comp
    ((snd encUnary (encPair encUnary (encPair encUnary encUnary))).comp hq)
  have hc := (fst encUnary encUnary).comp
    ((snd encUnary (encPair encUnary encUnary)).comp
      ((snd encUnary (encPair encUnary (encPair encUnary encUnary))).comp hq))
  have hd := (snd encUnary encUnary).comp
    ((snd encUnary (encPair encUnary encUnary)).comp
      ((snd encUnary (encPair encUnary (encPair encUnary encUnary))).comp hq))
  have mk2 : ∀ {f g : (List (List Bool) × ℕ) × (ℕ × ℕ × ℕ × ℕ) → ℕ},
      ComputableInPolyTime f encQ encUnary → ComputableInPolyTime g encQ encUnary →
      ComputableInPolyTime (fun x => [f x, g x]) encQ (encList encUnary) := fun hf hg =>
    (cons encUnary).comp (hf.prod
      ((cons encUnary).comp (hg.prod (const (encOut := encList encUnary) []))))
  have hchord : ComputableInPolyTime
      (fun x : (List (List Bool) × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
        (false, [x.2.1, x.2.2.2.2], [x.2.2.1, x.2.2.2.1])) encQ encTabComp :=
    (const false).prod ((mk2 ha hd).prod (mk2 hb hc))
  let Q := (List (List Bool) × ℕ) × (ℕ × ℕ × ℕ × ℕ)
  let encUV := encPair (encList encUnary) (encList encUnary)
  have hres1 : ComputableInPolyTime
      (fun x : Q => extendLadderIterTable x.1.1 ([x.2.1, x.2.2.2.2], [x.2.2.1, x.2.2.2.1]))
      encQ encUV :=
    Eq.subst (motive := fun fn => ComputableInPolyTime fn encQ encUV)
      (by funext ⟨⟨adj, v⟩, ⟨a, b, c, d⟩⟩; rfl)
      (computableInPolyTime_extendLadderIterTable.comp
        (hadjQ.prod ((mk2 ha hd).prod (mk2 hb hc))))
  have hres2 : ComputableInPolyTime
      (fun x : Q => extendLadderIterTable x.1.1 ([x.2.1, x.2.2.1], [x.2.2.2.2, x.2.2.2.1]))
      encQ encUV :=
    Eq.subst (motive := fun fn => ComputableInPolyTime fn encQ encUV)
      (by funext ⟨⟨adj, v⟩, ⟨a, b, c, d⟩⟩; rfl)
      (computableInPolyTime_extendLadderIterTable.comp
        (hadjQ.prod ((mk2 ha hb).prod (mk2 hd hc))))
  have hnoHex : ComputableInPolyTime
      (fun x : Q =>
        let res1 := extendLadderIterTable x.1.1 ([x.2.1, x.2.2.2.2], [x.2.2.1, x.2.2.2.1])
        if 3 ≤ res1.1.length then (false, res1.1, res1.2)
        else
          let res2 := extendLadderIterTable x.1.1 ([x.2.1, x.2.2.1], [x.2.2.2.2, x.2.2.2.1])
          (false, res2.1, res2.2)) encQ encTabComp :=
    Eq.subst (motive := fun fn => ComputableInPolyTime fn encQ encTabComp)
      (by
        funext ⟨⟨adj, v⟩, ⟨a, b, c, d⟩⟩
        simp only [Function.comp_apply, decide_eq_true_eq])
      (ComputableInPolyTime.ite
        (unary_le' (const 3)
          ((length_list encUnary).comp ((fst (encList encUnary) (encList encUnary)).comp hres1)))
        ((const false).prod hres1) ((const false).prod hres2))
  have hhexOpt := computableInPolyTime_findHexagonInTable.comp
    (hadjQ.prod (computableInPolyTime_sqComponentTable.comp (hadjQ.prod hvQ)))
  have hbuildHex : ComputableInPolyTime
      (fun y : Q × List ℕ => buildFromHexTable y.1.1.1 y.2)
      (encPair encQ (encList encUnary)) encTabComp :=
    Eq.subst
      (motive := fun fn => ComputableInPolyTime fn (encPair encQ (encList encUnary)) encTabComp)
      (by funext ⟨⟨⟨adj, v⟩, q⟩, H⟩; rfl)
      (computableInPolyTime_buildFromHexTable.comp
        ((hadjQ.comp (fst encQ (encList encUnary))).prod (snd encQ (encList encUnary))))
  have helse := optionElimWithInput
    (body := fun (x : Q) (H : List ℕ) => buildFromHexTable x.1.1 H)
    hhexOpt hnoHex hbuildHex
  have hbody := ComputableInPolyTime.ite
    (bool_or.comp ((computableInPolyTime_cAdj hadjQ ha hc).prod
      (computableInPolyTime_cAdj hadjQ hb hd)))
    hchord helse
  exact optionElimWithInput
    (body := fun (p : List (List Bool) × ℕ) (q : ℕ × ℕ × ℕ × ℕ) =>
      if cAdj p.1 q.1 q.2.2.1 || cAdj p.1 q.2.1 q.2.2.2 then
        (false, [q.1, q.2.2.2], [q.2.1, q.2.2.1])
      else
        (findHexagonInTable p.1 (sqComponentTable p.1 p.2)).elim
          (let res1 := extendLadderIterTable p.1 ([q.1, q.2.2.2], [q.2.1, q.2.2.1])
           if 3 ≤ res1.1.length then (false, res1.1, res1.2)
           else
             let res2 := extendLadderIterTable p.1 ([q.1, q.2.1], [q.2.2.2, q.2.2.1])
             (false, res2.1, res2.2))
          (buildFromHexTable p.1))
    computableInPolyTime_findSquareContainingTable
    (const (encOut := encTabComp) (false, [], [])) hbody

private lemma buildComponentTable_bounds (adj : List (List Bool)) (v : ℕ) :
    let c := buildComponentTable adj v
    c.2.1.length ≤ adj.length + 7 ∧ c.2.2.length ≤ adj.length + 7 ∧
    (∀ x ∈ c.2.1, x ≤ max adj.length v) ∧ (∀ x ∈ c.2.2, x ≤ max adj.length v) := by
  have hsq_lt : ∀ a b c d, findSquareContainingTable adj v = some (a, b, c, d) →
      a = v ∧ b < adj.length ∧ c < adj.length ∧ d < adj.length := by
    intro a b c d h
    rw [findSquareContainingTable_apply] at h
    obtain ⟨b', hb', h1⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h1
    obtain ⟨c', hc', h2⟩ := List.exists_of_findSome?_eq_some h1
    split_ifs at h2
    obtain ⟨d', hd', h3⟩ := List.exists_of_findSome?_eq_some h2
    split_ifs at h3
    have hEq := Option.some.inj h3
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
    exact ⟨rfl, List.mem_range.mp hb', List.mem_range.mp hc', List.mem_range.mp hd'⟩
  have hhex_lt : ∀ C H, findHexagonInTable adj C = some H →
      H.length = 7 ∧ ∀ x ∈ H, x < adj.length := by
    intro C H h
    rw [findHexagonInTable_apply] at h
    obtain ⟨z, hz, h1⟩ := List.exists_of_findSome?_eq_some h
    by_cases hCz : C.contains z = true
    · simp only [hCz, ↓reduceIte] at h1
      set nz := (List.range adj.length).filter fun w => cAdj adj z w
      by_cases hlen : (nz.length == 3) = true
      · simp only [hlen, ↓reduceIte] at h1
        have hlen3 : nz.length = 3 := beq_iff_eq.mp hlen
        have hnz_lt : ∀ i < 3, nz.getD i 0 < adj.length := fun i hi => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact List.mem_range.mp (List.mem_filter.mp (List.getElem_mem _)).1
        generalize hf12 : (List.range adj.length).find? (fun b =>
          decide (b ≠ z) && decide (b ≠ nz.getD 0 0) && decide (b ≠ nz.getD 1 0) &&
            decide (b ≠ nz.getD 2 0) && cAdj adj (nz.getD 0 0) b && cAdj adj (nz.getD 1 0) b) =
          o12 at h1
        generalize hf23 : (List.range adj.length).find? (fun b =>
          decide (b ≠ z) && decide (b ≠ nz.getD 0 0) && decide (b ≠ nz.getD 1 0) &&
            decide (b ≠ nz.getD 2 0) && cAdj adj (nz.getD 1 0) b && cAdj adj (nz.getD 2 0) b) =
          o23 at h1
        generalize hf31 : (List.range adj.length).find? (fun b =>
          decide (b ≠ z) && decide (b ≠ nz.getD 0 0) && decide (b ≠ nz.getD 1 0) &&
            decide (b ≠ nz.getD 2 0) && cAdj adj (nz.getD 2 0) b && cAdj adj (nz.getD 0 0) b) =
          o31 at h1
        cases o12 with
        | none => cases h1
        | some b12 =>
          simp only [Option.elim_some] at h1
          cases o23 with
          | none => cases h1
          | some b23 =>
            simp only [Option.elim_some] at h1
            cases o31 with
            | none => cases h1
            | some b31 =>
              simp only [Option.elim_some] at h1
              split_ifs at h1
              cases Option.some.inj h1
              refine ⟨rfl, fun x hx => ?_⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact List.mem_range.mp hz
              · exact hnz_lt 0 (by omega)
              · exact hnz_lt 1 (by omega)
              · exact hnz_lt 2 (by omega)
              · exact List.mem_range.mp (List.mem_of_find?_eq_some hf12)
              · exact List.mem_range.mp (List.mem_of_find?_eq_some hf23)
              · exact List.mem_range.mp (List.mem_of_find?_eq_some hf31)
      · have hlf := Bool.eq_false_iff.mpr hlen
        simp only [hlf, Bool.false_eq_true, ↓reduceIte] at h1
        cases h1
    · have hCf := Bool.eq_false_iff.mpr hCz
      simp only [hCf, Bool.false_eq_true, ↓reduceIte] at h1
      cases h1
  have hext_step : ∀ st : List ℕ × List ℕ,
      let st' := extendLadderStepTable adj st
      st'.1.length ≤ st.1.length + 1 ∧ st'.2.length ≤ st.2.length + 1 ∧
      (∀ x ∈ st'.1, x ∈ st.1 ∨ x < adj.length) ∧
      (∀ x ∈ st'.2, x ∈ st.2 ∨ x < adj.length) := by
    intro st; rw [extendLadderStepTable_apply]
    cases hR : extendRightTable adj st with
    | some res =>
      rw [extendRightTable_eq] at hR
      cases h1 : st.1.reverse.head? with
      | none => rw [h1] at hR; cases hR
      | some ur =>
        rw [h1, Option.elim_some] at hR
        cases h2 : st.2.reverse.head? with
        | none => rw [h2] at hR; cases hR
        | some vr =>
          rw [h2, Option.elim_some] at hR
          obtain ⟨u', hu', hR1⟩ := List.exists_of_findSome?_eq_some hR; split_ifs at hR1
          obtain ⟨v', hv', hR2⟩ := List.exists_of_findSome?_eq_some hR1; split_ifs at hR2
          have hres := Option.some.inj hR2; subst hres
          simp only [Option.elim_some, id_eq, List.length_append, List.length_singleton,
            List.mem_append, List.mem_singleton]
          exact ⟨le_rfl, le_rfl,
            fun x hx => hx.imp id fun h => by rw [h]; exact List.mem_range.mp hu',
            fun x hx => hx.imp id fun h => by rw [h]; exact List.mem_range.mp hv'⟩
    | none =>
      simp only [Option.elim_none]
      cases hL : extendLeftTable adj st with
      | none =>
        simp only [Option.elim_none]
        exact ⟨Nat.le_succ _, Nat.le_succ _, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
      | some res =>
        rw [extendLeftTable_eq] at hL
        cases h1 : st.1.head? with
        | none => rw [h1] at hL; cases hL
        | some u0 =>
          rw [h1, Option.elim_some] at hL
          cases h2 : st.2.head? with
          | none => rw [h2] at hL; cases hL
          | some v0 =>
            rw [h2, Option.elim_some] at hL
            obtain ⟨u', hu', hL1⟩ := List.exists_of_findSome?_eq_some hL; split_ifs at hL1
            obtain ⟨v', hv', hL2⟩ := List.exists_of_findSome?_eq_some hL1; split_ifs at hL2
            have hres := Option.some.inj hL2; subst hres
            simp only [Option.elim_some, id_eq, List.length_cons, List.mem_cons]
            exact ⟨le_rfl, le_rfl,
              fun x hx => hx.elim (fun h => Or.inr (by rw [h]; exact List.mem_range.mp hu')) Or.inl,
              fun x hx => hx.elim (fun h => Or.inr (by rw [h]; exact List.mem_range.mp hv')) Or.inl⟩
  have hext_iter : ∀ (is : List ℕ) (st : List ℕ × List ℕ),
      let r := is.foldl (fun acc _ => extendLadderStepTable adj acc) st
      r.1.length ≤ st.1.length + is.length ∧ r.2.length ≤ st.2.length + is.length ∧
      (∀ x ∈ r.1, x ∈ st.1 ∨ x < adj.length) ∧ (∀ x ∈ r.2, x ∈ st.2 ∨ x < adj.length) := by
    intro is; induction is with
    | nil => intro st; exact ⟨by simp, by simp, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
    | cons _ rest ih =>
      intro st; simp only [List.foldl_cons, List.length_cons]
      have h1 := hext_step st; have h2 := ih (extendLadderStepTable adj st)
      refine ⟨by omega, by omega, fun x hx => ?_, fun x hx => ?_⟩
      · rcases h2.2.2.1 x hx with h | h
        · exact h1.2.2.1 x h
        · exact Or.inr h
      · rcases h2.2.2.2 x hx with h | h
        · exact h1.2.2.2 x h
        · exact Or.inr h
  simp only [buildComponentTable_eq_elim]
  cases hsq : findSquareContainingTable adj v with
  | none => simp
  | some q =>
    rcases q with ⟨a, b, c, d⟩
    obtain ⟨hav, hb, hc, hd⟩ := hsq_lt a b c d hsq
    subst hav
    simp only [Option.elim_some]
    by_cases hch : (cAdj adj a c || cAdj adj b d) = true
    · simp only [hch, ↓reduceIte]
      refine ⟨by simp, by simp, fun x hx => ?_, fun x hx => ?_⟩ <;>
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega
    · have hchf := Bool.eq_false_iff.mpr hch
      simp only [hchf, Bool.false_eq_true, ↓reduceIte]
      cases hhex : findHexagonInTable adj (sqComponentTable adj a) with
      | some H =>
        obtain ⟨hHlen, hHlt⟩ := hhex_lt _ _ hhex
        simp only [Option.elim_some, buildFromHexTable_eq]
        have hget : ∀ i < 7, H.getD i 0 < adj.length := fun i hi => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact hHlt _ (List.getElem_mem _)
        have hfind : ∀ (p : ℕ → Bool) (w : ℕ), (List.range adj.length).find? p = some w →
            w < adj.length := fun p w hw => List.mem_range.mp (List.mem_of_find?_eq_some hw)
        cases hw1 : (List.range adj.length).find? _ with
        | some w =>
          have hwl := hfind _ w hw1
          simp only [Option.elim_some]
          refine ⟨by simp, by simp, fun x hx => ?_, fun x hx => ?_⟩ <;>
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl <;>
                have := hget 0 (by omega) <;> have := hget 1 (by omega) <;>
                have := hget 2 (by omega) <;> have := hget 3 (by omega) <;>
                have := hget 4 (by omega) <;> have := hget 5 (by omega) <;>
                have := hget 6 (by omega) <;> omega
        | none =>
          simp only [Option.elim_none]
          cases hw2 : (List.range adj.length).find? _ with
          | some w =>
            have hwl := hfind _ w hw2
            simp only [Option.elim_some]
            refine ⟨by simp, by simp, fun x hx => ?_, fun x hx => ?_⟩ <;>
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl <;>
                  have := hget 0 (by omega) <;> have := hget 1 (by omega) <;>
                  have := hget 2 (by omega) <;> have := hget 3 (by omega) <;>
                  have := hget 4 (by omega) <;> have := hget 5 (by omega) <;>
                  have := hget 6 (by omega) <;> omega
          | none =>
            simp only [Option.elim_none]
            cases hw3 : (List.range adj.length).find? _ with
            | some w =>
              have hwl := hfind _ w hw3
              simp only [Option.elim_some]
              refine ⟨by simp, by simp, fun x hx => ?_, fun x hx => ?_⟩ <;>
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl <;>
                    have := hget 0 (by omega) <;> have := hget 1 (by omega) <;>
                    have := hget 2 (by omega) <;> have := hget 3 (by omega) <;>
                    have := hget 4 (by omega) <;> have := hget 5 (by omega) <;>
                    have := hget 6 (by omega) <;> omega
            | none =>
              simp only [Option.elim_none]
              refine ⟨by simp, by simp, fun x hx => ?_, fun x hx => by cases hx⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                have := hget 0 (by omega) <;> have := hget 1 (by omega) <;>
                have := hget 2 (by omega) <;> have := hget 3 (by omega) <;>
                have := hget 4 (by omega) <;> have := hget 5 (by omega) <;>
                have := hget 6 (by omega) <;> omega
      | none =>
        simp only [Option.elim_none]
        have hr1 := hext_iter (List.range adj.length) ([a, d], [b, c])
        have hr2 := hext_iter (List.range adj.length) ([a, b], [d, c])
        simp only [List.length_range, List.length_cons, List.length_nil] at hr1 hr2
        split_ifs
        · simp only [extendLadderIterTable_eq_foldl]
          refine ⟨by omega, by omega, fun x hx => ?_, fun x hx => ?_⟩
          · rcases hr1.2.2.1 x hx with h | h
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl <;> omega
            · omega
          · rcases hr1.2.2.2 x hx with h | h
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl <;> omega
            · omega
        · simp only [extendLadderIterTable_eq_foldl]
          refine ⟨by omega, by omega, fun x hx => ?_, fun x hx => ?_⟩
          · rcases hr2.2.2.1 x hx with h | h
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl <;> omega
            · omega
          · rcases hr2.2.2.2 x hx with h | h
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl <;> omega
            · omega

/-- `findChainDecompositionTable` is computable in polynomial time. -/
theorem computableInPolyTime_findChainDecompositionTable :
    ComputableInPolyTime findChainDecompositionTable
      encAdjTable (encPair (encList encTabComp) (encList encUnary)) := by
  let encAcc := encPair (encList encUnary) (encPair (encList encTabComp) (encList encUnary))
  let encQ := encPair (encPair encAdjTable encAcc) encUnary
  have hstep : ComputableInPolyTime
      (fun q : (List (List Bool) × (List ℕ × List TabComp × List ℕ)) × ℕ =>
        chainDecompStepTable q.1.1 q.1.2 q.2) encQ encAcc := by
    have hadj : ComputableInPolyTime (fun q : _ × ℕ => q.1.1) encQ encAdjTable :=
      (fst encAdjTable encAcc).comp (fst (encPair encAdjTable encAcc) encUnary)
    have hacc : ComputableInPolyTime (fun q : _ × ℕ => q.1.2) encQ encAcc :=
      (snd encAdjTable encAcc).comp (fst (encPair encAdjTable encAcc) encUnary)
    have hvis :=
      (fst (encList encUnary) (encPair (encList encTabComp) (encList encUnary))).comp hacc
    have hcl :=
      (snd (encList encUnary) (encPair (encList encTabComp) (encList encUnary))).comp hacc
    have hcomps := (fst (encList encTabComp) (encList encUnary)).comp hcl
    have hlon := (snd (encList encTabComp) (encList encUnary)).comp hcl
    have hv : ComputableInPolyTime (fun q : _ × ℕ => q.2) encQ encUnary :=
      snd (encPair encAdjTable encAcc) encUnary
    have hnone : ComputableInPolyTime
        (fun q : (List (List Bool) × (List ℕ × List TabComp × List ℕ)) × ℕ =>
          (q.2 :: q.1.2.1, q.1.2.2.1, q.2 :: q.1.2.2.2)) encQ encAcc :=
      ((cons encUnary).comp (hv.prod hvis)).prod
        (hcomps.prod ((cons encUnary).comp (hv.prod hlon)))
    have hcomp := computableInPolyTime_buildComponentTable.comp (hadj.prod hv)
    have hverts : ComputableInPolyTime
        (fun q : (List (List Bool) × (List ℕ × List TabComp × List ℕ)) × ℕ =>
          tabCompVerts (buildComponentTable q.1.1 q.2)) encQ (encList encUnary) :=
      listAppend'
        ((fst (encList encUnary) (encList encUnary)).comp
          ((snd encBool (encPair (encList encUnary) (encList encUnary))).comp hcomp))
        ((snd (encList encUnary) (encList encUnary)).comp
          ((snd encBool (encPair (encList encUnary) (encList encUnary))).comp hcomp))
    have hsome : ComputableInPolyTime
        (fun q : (List (List Bool) × (List ℕ × List TabComp × List ℕ)) × ℕ =>
          (q.1.2.1 ++ tabCompVerts (buildComponentTable q.1.1 q.2),
            q.1.2.2.1 ++ [buildComponentTable q.1.1 q.2], q.1.2.2.2)) encQ encAcc :=
      (listAppend' hvis hverts).prod
        ((listAppend' hcomps
          ((cons encTabComp).comp (hcomp.prod (const (encOut := encList encTabComp) [])))).prod
          hlon)
    have helim := optionElimWithInput
      (body := fun (q : (List (List Bool) × (List ℕ × List TabComp × List ℕ)) × ℕ)
          (_ : ℕ × ℕ × ℕ × ℕ) =>
        (q.1.2.1 ++ tabCompVerts (buildComponentTable q.1.1 q.2),
          q.1.2.2.1 ++ [buildComponentTable q.1.1 q.2], q.1.2.2.2))
      (computableInPolyTime_findSquareContainingTable.comp (hadj.prod hv))
      hnone (hsome.comp (fst encQ encQuad))
    exact ComputableInPolyTime.ite (computableInPolyTime_listContains hvis hv) hacc helim
  have hfold := foldlWith_of_bounded_growth
    (encIn := encAdjTable) (encP := encAdjTable) (encA := encUnary)
    (encB := encAcc) (encL := encList encUnary)
    id' (unary_range' (length_list (encList encBool)))
    (const (encOut := encAcc) ([], [], [])) hstep
    (growth := fun adj =>
      100 * ((encAdjTable adj).length + 8) * (2 * (encAdjTable adj).length + 3) + 100)
    (by
      refine PolyBounded.of_forall_le 4000 2 fun adj => ?_
      set L := (encAdjTable adj).length
      have hpow : (L + 1) ^ 2 = L ^ 2 + 2 * L + 1 := by ring
      nlinarith)
    (fun adj acc v hv => by
      have hv_lt : v < adj.length := List.mem_range.mp hv
      have hn_le : adj.length ≤ (encAdjTable adj).length :=
        SizedListEncoding.length_le (encA := encList encBool) (encL := encAdjTable) adj
      simp only [chainDecompStepTable_eq]
      split_ifs
      · omega
      · cases findSquareContainingTable adj v with
        | none =>
          simp only [Option.elim_none, encAcc, length_encPair, encList_cons, List.length_append,
            length_frame, encUnary_apply, List.length_replicate]
          nlinarith
        | some _ =>
          simp only [Option.elim_some, encAcc, length_encPair, length_encList_append,
            encList_cons, encList_nil, List.append_nil, length_frame]
          obtain ⟨h1, h2, h3, h4⟩ := buildComponentTable_bounds adj v
          set c := buildComponentTable adj v
          have hmax : max adj.length v = adj.length := max_eq_left (by omega)
          have hl1 := length_encList_unary_le c.2.1 (adj.length + 7) adj.length h1
            (fun x hx => by have := h3 x hx; omega)
          have hl2 := length_encList_unary_le c.2.2 (adj.length + 7) adj.length h2
            (fun x hx => by have := h4 x hx; omega)
          have hvlen : (encList encUnary (tabCompVerts c)).length ≤
              2 * ((adj.length + 7) * (2 * adj.length + 1)) := by
            rw [tabCompVerts_eq, length_encList_append]; omega
          have hbool : (encBool c.1).length = 1 := by cases c.1 <;> rfl
          have hclen : (encTabComp c).length ≤
              4 * ((adj.length + 7) * (2 * adj.length + 1)) + 10 := by
            simp only [encTabComp_apply, length_encPair, hbool]; omega
          nlinarith)
  exact (snd (encList encUnary) (encPair (encList encTabComp) (encList encUnary))).comp hfold

end Papers.arxiv_2311_17010
