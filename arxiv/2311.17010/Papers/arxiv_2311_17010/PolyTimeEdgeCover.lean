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

public import Papers.arxiv_2311_17010.PolyTimeEdgeCoverDefs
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
# Polynomial-Time Certificate for Minimum `N`-Edge Cover (`Lemma~\ref{lem:SEdgeCover}`)

Certifies the simple-graph Minimum `N`-Edge Cover solver (`solveNEdgeCoverTable`,
`Lemma~\ref{lem:SEdgeCover}`, `main.tex:198-201`) under `Turing.MultiTapeTM.ComputableInPolyTime`,
combining the polynomial-time certificates with `solveNEdgeCoverTable_eq`.

## Main results

* `Papers.arxiv_2311_17010.computableInPolyTime_solveNEdgeCoverTable`,
  `Papers.arxiv_2311_17010.lemma_SEdgeCover_polyTime`.
-/

public section

namespace Papers.arxiv_2311_17010

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-Time Certificates for Simple-Graph `N`-Edge Cover -/

private lemma computableInPolyTime_symAdjAt {γ : Type} {encIn : γ ↪ List Bool}
    {adj : γ → List (List Bool)} {u v : γ → ℕ}
    (hadj : ComputableInPolyTime adj encIn encAdjTable)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => symAdjAt (adj x) (u x) (v x)) encIn encBool :=
  bool_and.comp
    ((bool_not.comp (unary_eq' hu hv)).prod
      (bool_or.comp ((computableInPolyTime_adjAt hadj hu hv).prod
        (computableInPolyTime_adjAt hadj hv hu))))

private lemma computableInPolyTime_symIntCostAt {γ : Type} {encIn : γ ↪ List Bool}
    {cost : γ → List (List ℤ)} {u v : γ → ℕ}
    (hc : ComputableInPolyTime cost encIn encIntTable)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => symIntCostAt (cost x) (u x) (v x)) encIn encIntBin :=
  computableInPolyTime_intCostAt hc
    (computableInPolyTime_unary_min' hu hv) (computableInPolyTime_unary_max' hu hv)

private lemma computableInPolyTime_negEdgesTable :
    ComputableInPolyTime (fun p : List (List Bool) × List (List ℤ) => negEdgesTable p.1 p.2)
      (encPair encAdjTable encIntTable) encEdgeList := by
  let encIn := encPair encAdjTable encIntTable
  let encU := encPair encIn encUnary
  let encUV := encPair encU encUnary
  have hadj : ComputableInPolyTime (fun p : _ × _ => p.1) encIn encAdjTable :=
    fst encAdjTable encIntTable
  have hcost : ComputableInPolyTime (fun p : _ × _ => p.2) encIn encIntTable :=
    snd encAdjTable encIntTable
  have hn : ComputableInPolyTime (fun p : _ × _ => p.1.length) encIn encUnary :=
    (length_list (encList encBool)).comp hadj
  simp only [negEdgesTable_eq]
  refine flatMapWithInput (unary_range' hn) ?_
  have hadj1 : ComputableInPolyTime (fun q : _ × ℕ => q.1.1) encU encAdjTable :=
    hadj.comp (fst encIn encUnary)
  have hcost1 : ComputableInPolyTime (fun q : _ × ℕ => q.1.2) encU encIntTable :=
    hcost.comp (fst encIn encUnary)
  have hn1 : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.length) encU encUnary :=
    hn.comp (fst encIn encUnary)
  have hu1 : ComputableInPolyTime (fun q : _ × ℕ => q.2) encU encUnary := snd encIn encUnary
  have hfil : ComputableInPolyTime (fun q : (List (List Bool) × List (List ℤ)) × ℕ =>
      (List.range q.1.1.length).filter fun v =>
        decide (q.2 < v) && symAdjAt q.1.1 q.2 v && decide (symIntCostAt q.1.2 q.2 v ≤ 0))
      encU (encList encUnary) := by
    refine filterWithInput (unary_range' hn1) ?_
    have hadj2 := hadj1.comp (fst encU encUnary)
    have hcost2 := hcost1.comp (fst encU encUnary)
    have hu2 := hu1.comp (fst encU encUnary)
    have hv2 := snd encU encUnary
    exact bool_and.comp
      ((bool_and.comp ((unary_lt' hu2 hv2).prod (computableInPolyTime_symAdjAt hadj2 hu2 hv2))).prod
        (intBin_le' (computableInPolyTime_symIntCostAt hcost2 hu2 hv2) (const (0 : ℤ))))
  exact mapWithInput hfil ((hu1.comp (fst encU encUnary)).prod (snd encU encUnary))

private lemma poly_eq {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB :=
  (funext h) ▸ hf

private lemma filterPairEC {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {p : γ × α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hp : ComputableInPolyTime p (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).filter fun a => p (x, a)) encIn (encList encA) :=
  filterWithInput (test := fun x a => p (x, a)) hlist hp

private lemma mapPairEC {γ α β : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {list : γ → List α} {f : γ × α → β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime f (encPair encIn encA) encB) :
    ComputableInPolyTime (fun x => (list x).map fun a => f (x, a)) encIn (encList encB) :=
  mapWithInput (f := fun x a => f (x, a)) hlist hf

private lemma computableInPolyTime_remReqTable :
    ComputableInPolyTime
      (fun p : List (List Bool) × List Bool × List (List ℤ) => remReqTable p.1 p.2.1 p.2.2)
      (encPair encAdjTable (encPair (encList encBool) encIntTable)) (encList encUnary) := by
  let encIn := encPair encAdjTable (encPair (encList encBool) encIntTable)
  let encV := encPair encIn encUnary
  have hadj := fst encAdjTable (encPair (encList encBool) encIntTable)
  have hreq := (fst (encList encBool) encIntTable).comp (snd encAdjTable _)
  have hcost := (snd (encList encBool) encIntTable).comp (snd encAdjTable _)
  have hneg := computableInPolyTime_negEdgesTable.comp (hadj.prod hcost)
  have hreq' := hreq.comp (fst encIn encUnary)
  have hneg' := hneg.comp (fst encIn encUnary)
  have hv := snd encIn encUnary
  have hinc := anyWithInput (test := fun q e => e.1 == q.2 || e.2 == q.2) hneg'
    (poly_eq
      (bool_or.comp
        ((unary_beq ((fst encUnary encUnary).comp (snd encV encEdge))
          (hv.comp (fst encV encEdge))).prod
         (unary_beq ((snd encUnary encUnary).comp (snd encV encEdge))
           (hv.comp (fst encV encEdge)))))
      fun ⟨_, _⟩ => rfl)
  have hres := filterPairEC (unary_range' ((length_list (encList encBool)).comp hadj))
    (bool_and.comp ((listGetDWithInput hreq' hv false).prod (bool_not.comp hinc)))
  exact poly_eq hres fun ⟨adj, req, cost⟩ => by simp only [remReqTable_eq, Function.comp_apply]

private lemma computableInPolyTime_bestNeighborTable :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List ℤ)) × ℕ => bestNeighborTable p.1.1 p.1.2 p.2)
      (encPair (encPair encAdjTable encIntTable) encUnary) (encOption encUnary) := by
  let encIn := encPair (encPair encAdjTable encIntTable) encUnary
  let encPar := encPair encAdjTable (encPair encIntTable encUnary)
  have hadj : ComputableInPolyTime (fun p : _ × ℕ => p.1.1) encIn encAdjTable :=
    (fst encAdjTable encIntTable).comp (fst (encPair encAdjTable encIntTable) encUnary)
  have hcost : ComputableInPolyTime (fun p : _ × ℕ => p.1.2) encIn encIntTable :=
    (snd encAdjTable encIntTable).comp (fst (encPair encAdjTable encIntTable) encUnary)
  have hv : ComputableInPolyTime (fun p : _ × ℕ => p.2) encIn encUnary :=
    snd (encPair encAdjTable encIntTable) encUnary
  have hstep : ComputableInPolyTime
      (fun q : ((List (List Bool) × List (List ℤ) × ℕ) × Option ℕ) × ℕ =>
        bestNeighborStepTable q.1.1 q.1.2 q.2)
      (encPair (encPair encPar (encOption encUnary)) encUnary) (encOption encUnary) := by
    let encQ := encPair (encPair encPar (encOption encUnary)) encUnary
    have hpar : ComputableInPolyTime (fun q : _ × ℕ => q.1.1) encQ encPar :=
      (fst encPar (encOption encUnary)).comp (fst (encPair encPar (encOption encUnary)) encUnary)
    have hacc : ComputableInPolyTime (fun q : _ × ℕ => q.1.2) encQ (encOption encUnary) :=
      (snd encPar (encOption encUnary)).comp (fst (encPair encPar (encOption encUnary)) encUnary)
    have hw : ComputableInPolyTime (fun q : _ × ℕ => q.2) encQ encUnary :=
      snd (encPair encPar (encOption encUnary)) encUnary
    have ha := (fst encAdjTable (encPair encIntTable encUnary)).comp hpar
    have hc := (fst encIntTable encUnary).comp
      ((snd encAdjTable (encPair encIntTable encUnary)).comp hpar)
    have hv' := (snd encIntTable encUnary).comp
      ((snd encAdjTable (encPair encIntTable encUnary)).comp hpar)
    have hbody : ComputableInPolyTime
        (fun r : (((List (List Bool) × List (List ℤ) × ℕ) × Option ℕ) × ℕ) × ℕ =>
          if symIntCostAt r.1.1.1.2.1 r.1.1.1.2.2 r.1.2 <
              symIntCostAt r.1.1.1.2.1 r.1.1.1.2.2 r.2 then some r.1.2 else some r.2)
        (encPair encQ encUnary) (encOption encUnary) := by
      have hc' := hc.comp (fst encQ encUnary)
      have hv'' := hv'.comp (fst encQ encUnary)
      have hw' := hw.comp (fst encQ encUnary)
      have hbest := snd encQ encUnary
      exact Eq.subst (motive := fun f => ComputableInPolyTime f (encPair encQ encUnary)
          (encOption encUnary))
        (by
          funext ⟨⟨⟨⟨a, c, v⟩, acc⟩, w⟩, best⟩
          simp only [Function.comp_apply, decide_eq_true_eq])
        (ComputableInPolyTime.ite
          (intBin_lt' (computableInPolyTime_symIntCostAt hc' hv'' hw')
            (computableInPolyTime_symIntCostAt hc' hv'' hbest))
          ((optionSome encUnary).comp hw') ((optionSome encUnary).comp hbest))
    have helim := optionElimWithInput
      (body := fun (q : ((List (List Bool) × List (List ℤ) × ℕ) × Option ℕ) × ℕ) (best : ℕ) =>
        if symIntCostAt q.1.1.2.1 q.1.1.2.2 q.2 <
            symIntCostAt q.1.1.2.1 q.1.1.2.2 best then some q.2 else some best)
      hacc ((optionSome encUnary).comp hw) hbody
    exact ComputableInPolyTime.ite (computableInPolyTime_symAdjAt ha hv' hw) helim hacc
  exact (foldlWith_spec (encIn := encIn) (encP := encPar) (encA := encUnary)
    (encB := encOption encUnary) (encL := encList encUnary)
    (par := fun p => (p.1.1, p.1.2, p.2)) (list := fun p => List.range p.1.1.length)
    (init := fun _ => none) (step := bestNeighborStepTable)
    (hadj.prod (hcost.prod hv)) (unary_range' ((length_list (encList encBool)).comp hadj))
    (const (encOut := encOption encUnary) none) hstep
    (fun p _ st => ∀ w, st = some w → w < p.1.1.length)
    (fun _ _ h => by cases h)
    (fun p _ st w hpref hst => by
      have hw_lt : w < p.1.1.length := List.mem_range.mp (hpref.subset (by simp))
      simp only [bestNeighborStepTable_eq]
      split_ifs
      · cases st with
        | none => intro x hx; cases Option.some.inj hx; exact hw_lt
        | some b =>
          simp only [Option.elim_some]
          split_ifs
          · intro x hx; cases Option.some.inj hx; exact hw_lt
          · intro x hx; cases Option.some.inj hx; exact hst b rfl
      · exact hst)
    (size := fun p => (encIn p).length + 1)
    (by
      refine PolyBounded.of_forall_le 2 1 fun p => ?_
      have : ((encIn p).length + 1) ^ 1 = (encIn p).length + 1 := pow_one _
      omega)
    (fun p _ st _ hst => by
      cases st with
      | none => simp [encOption_none]
      | some w =>
        have hw_lt := hst w rfl
        have hnL : p.1.1.length ≤ (encIn p).length := by
          have h1 := SizedListEncoding.length_le (encA := encList encBool) (encL := encAdjTable)
            p.1.1
          have h2 : (encAdjTable p.1.1).length ≤ (encIn p).length := by
            simp only [encIn, length_encPair]; omega
          omega
        simp only [encOption_some, List.length_cons, encUnary_apply,
          List.length_replicate]; omega)).1

private lemma computableInPolyTime_minIncidentCostTable :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List ℤ)) × ℕ => minIncidentCostTable p.1.1 p.1.2 p.2)
      (encPair (encPair encAdjTable encIntTable) encUnary) encIntBin := by
  let encIn := encPair (encPair encAdjTable encIntTable) encUnary
  simp only [minIncidentCostTable_eq_elim]
  have hcost : ComputableInPolyTime (fun p : _ × ℕ => p.1.2) encIn encIntTable :=
    (snd encAdjTable encIntTable).comp (fst (encPair encAdjTable encIntTable) encUnary)
  have hv : ComputableInPolyTime (fun p : _ × ℕ => p.2) encIn encUnary :=
    snd (encPair encAdjTable encIntTable) encUnary
  exact optionElimWithInput
    (body := fun (p : (List (List Bool) × List (List ℤ)) × ℕ) (w : ℕ) => symIntCostAt p.1.2 p.2 w)
    computableInPolyTime_bestNeighborTable (const (0 : ℤ))
    (computableInPolyTime_symIntCostAt (hcost.comp (fst encIn encUnary))
      (hv.comp (fst encIn encUnary)) (snd encIn encUnary))

private lemma computableInPolyTime_edgeCoverMatchCostTable :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List ℤ)) × List ℕ =>
        edgeCoverMatchCostTable p.1.1 p.1.2 p.2)
      (encPair (encPair encAdjTable encIntTable) (encList encUnary)) encIntTable := by
  let encAC := encPair encAdjTable encIntTable
  let encIn := encPair encAC (encList encUnary)
  have hac := fst encAC (encList encUnary)
  have hadj := (fst encAdjTable encIntTable).comp hac
  have hcost := (snd encAdjTable encIntTable).comp hac
  have hL := snd encAC (encList encUnary)
  have hk := (length_list encUnary).comp hL
  have h2k := unary_mul' (const 2) hk
  have hbigM := intBin_add'
    (intBin_mul.comp ((const (2 : ℤ)).prod
      (intBin_sum.comp (mapWithInput (f := fun p v => minIncidentCostTable p.1.1 p.1.2 v) hL
        (poly_eq
          (computableInPolyTime_minIncidentCostTable.comp
            ((hac.comp (fst encIn encUnary)).prod (snd encIn encUnary)))
          fun ⟨_, _⟩ => rfl)))))
    (const (1 : ℤ))
  let encA := encPair encIn encUnary
  let encAB := encPair encA encUnary
  have hp := (fst encIn encUnary).comp (fst encA encUnary)
  have hac' := hac.comp hp
  have hadj' := hadj.comp hp
  have hcost' := hcost.comp hp
  have hL' := hL.comp hp
  have hk' := hk.comp hp
  have hbigM' := hbigM.comp hp
  have ha := (snd encIn encUnary).comp (fst encA encUnary)
  have hb := snd encA encUnary
  have hu1 := listGetDWithInput hL' ha 0
  have hv1 := listGetDWithInput hL' hb 0
  have hmu1 := intBin_add'
    (computableInPolyTime_minIncidentCostTable.comp (hac'.prod hu1))
    (computableInPolyTime_minIncidentCostTable.comp (hac'.prod hv1))
  have hbr1 := ComputableInPolyTime.ite (computableInPolyTime_symAdjAt hadj' hu1 hv1)
    (computableInPolyTime_intBin_min' (computableInPolyTime_symIntCostAt hcost' hu1 hv1) hmu1) hmu1
  have hu2 := listGetDWithInput hL' (unary_sub' ha hk') 0
  have hv2 := listGetDWithInput hL' (unary_sub' hb hk') 0
  have hmu2 := intBin_add'
    (computableInPolyTime_minIncidentCostTable.comp (hac'.prod hu2))
    (computableInPolyTime_minIncidentCostTable.comp (hac'.prod hv2))
  have hbr2 := ComputableInPolyTime.ite (computableInPolyTime_symAdjAt hadj' hu2 hv2)
    (computableInPolyTime_intBin_min' (computableInPolyTime_symIntCostAt hcost' hu2 hv2) hmu2) hmu2
  have hbr3 := intBin_mul.comp ((const (2 : ℤ)).prod
    (computableInPolyTime_minIncidentCostTable.comp
      (hac'.prod (listGetDWithInput hL' (computableInPolyTime_unary_min' ha hb) 0))))
  have hentry := ComputableInPolyTime.ite (unary_beq ha hb) (const (0 : ℤ))
    (ComputableInPolyTime.ite (bool_and.comp ((unary_lt' ha hk').prod (unary_lt' hb hk'))) hbr1
      (ComputableInPolyTime.ite (bool_and.comp ((unary_le' hk' ha).prod (unary_le' hk' hb))) hbr2
        (ComputableInPolyTime.ite
          (bool_or.comp
            ((bool_and.comp ((unary_lt' ha hk').prod (unary_beq hb (unary_add' hk' ha)))).prod
             (bool_and.comp ((unary_lt' hb hk').prod (unary_beq ha (unary_add' hk' hb))))))
          hbr3 hbigM')))
  have hres := mapPairEC (unary_range' h2k)
    (mapPairEC (unary_range' (h2k.comp (fst encIn encUnary))) hentry)
  exact poly_eq hres fun ⟨⟨adj, cost⟩, L⟩ => by
    simp only [edgeCoverMatchCostTable_eq, Function.comp_apply]

/-- `canonicalizeEdges` is computable in polynomial time. -/
theorem computableInPolyTime_canonicalizeEdges :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => canonicalizeEdges p.1 p.2)
      (encPair encUnary encEdgeList) encEdgeList := by
  let encIn := encPair encUnary encEdgeList
  let encU := encPair encIn encUnary
  let encUV := encPair encU encUnary
  let encUVE := encPair encUV encEdge
  have hn : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.1) encIn encUnary :=
    fst encUnary encEdgeList
  have hE : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.2) encIn encEdgeList :=
    snd encUnary encEdgeList
  simp only [canonicalizeEdges_eq]
  refine flatMapWithInput (unary_range' hn) ?_
  have hn1 := hn.comp (fst encIn encUnary)
  have hE1 := hE.comp (fst encIn encUnary)
  have hu1 := snd encIn encUnary
  have hfil : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × ℕ =>
      (List.range q.1.1).filter fun v =>
        decide (q.2 < v) &&
          q.1.2.any fun e => (e.1 == q.2 && e.2 == v) || (e.1 == v && e.2 == q.2))
      encU (encList encUnary) := by
    refine filterWithInput (unary_range' hn1) ?_
    have hE2 := hE1.comp (fst encU encUnary)
    have hu2 := hu1.comp (fst encU encUnary)
    have hv2 := snd encU encUnary
    refine bool_and.comp ((unary_lt' hu2 hv2).prod (anyWithInput hE2 ?_))
    have hu3 := hu2.comp (fst encUV encEdge)
    have hv3 := hv2.comp (fst encUV encEdge)
    have he1 := (fst encUnary encUnary).comp (snd encUV encEdge)
    have he2 := (snd encUnary encUnary).comp (snd encUV encEdge)
    exact bool_or.comp
      ((bool_and.comp ((unary_beq he1 hu3).prod (unary_beq he2 hv3))).prod
       (bool_and.comp ((unary_beq he1 hv3).prod (unary_beq he2 hu3))))
  exact mapWithInput hfil ((hu1.comp (fst encU encUnary)).prod (snd encU encUnary))

private lemma computableInPolyTime_decodeHalfCoverTable :
    ComputableInPolyTime
      (fun p : (((List (List Bool) × List (List ℤ)) × List ℕ) × List (Option ℕ)) × ℕ =>
        decodeHalfCoverTable p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encAdjTable encIntTable) (encList encUnary))
        (encList (encOption encUnary))) encUnary) encEdgeList := by
  let encAC := encPair encAdjTable encIntTable
  let encACL := encPair encAC (encList encUnary)
  let encACLM := encPair encACL (encList (encOption encUnary))
  let encIn := encPair encACLM encUnary
  let encI := encPair encIn encUnary
  let encIB := encPair encI encUnary
  have hac : ComputableInPolyTime (fun p : _ × ℕ => p.1.1.1) encIn encAC :=
    (fst encAC (encList encUnary)).comp
      ((fst encACL (encList (encOption encUnary))).comp (fst encACLM encUnary))
  have hadj : ComputableInPolyTime (fun p : _ × ℕ => p.1.1.1.1) encIn encAdjTable :=
    (fst encAdjTable encIntTable).comp hac
  have hcost : ComputableInPolyTime (fun p : _ × ℕ => p.1.1.1.2) encIn encIntTable :=
    (snd encAdjTable encIntTable).comp hac
  have hL : ComputableInPolyTime (fun p : _ × ℕ => p.1.1.2) encIn (encList encUnary) :=
    (snd encAC (encList encUnary)).comp
      ((fst encACL (encList (encOption encUnary))).comp (fst encACLM encUnary))
  have hmate : ComputableInPolyTime (fun p : _ × ℕ => p.1.2) encIn (encList (encOption encUnary)) :=
    (snd encACL (encList (encOption encUnary))).comp (fst encACLM encUnary)
  have hoff : ComputableInPolyTime (fun p : _ × ℕ => p.2) encIn encUnary := snd encACLM encUnary
  have hdecAt : ComputableInPolyTime
      (fun q : ((((List (List Bool) × List (List ℤ)) × List ℕ) × List (Option ℕ)) × ℕ) × ℕ =>
        decodeEdgeAtTable q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      encI (encOption encEdge) := by
    have hac1 : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.1.1) encI encAC :=
      hac.comp (fst encIn encUnary)
    have hadj1 : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.1.1.1) encI encAdjTable :=
      hadj.comp (fst encIn encUnary)
    have hcost1 : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.1.1.2) encI encIntTable :=
      hcost.comp (fst encIn encUnary)
    have hL1 : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.1.2) encI (encList encUnary) :=
      hL.comp (fst encIn encUnary)
    have hmate1 : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.2) encI
        (encList (encOption encUnary)) := hmate.comp (fst encIn encUnary)
    have hoff1 : ComputableInPolyTime (fun q : _ × ℕ => q.1.2) encI encUnary :=
      hoff.comp (fst encIn encUnary)
    have hi1 : ComputableInPolyTime (fun q : _ × ℕ => q.2) encI encUnary := snd encIn encUnary
    have hu1 : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.1.2.getD q.2 0) encI encUnary :=
      listGetDWithInput hL1 hi1 0
    have hbn1 : ComputableInPolyTime (fun q : _ × ℕ =>
        bestNeighborTable q.1.1.1.1.1 q.1.1.1.1.2 (q.1.1.1.2.getD q.2 0))
        encI (encOption encUnary) :=
      Eq.subst (motive := fun f => ComputableInPolyTime f encI (encOption encUnary))
        (by funext ⟨⟨⟨⟨⟨a, c⟩, L⟩, m⟩, off⟩, i⟩; simp only [Function.comp_apply])
        (computableInPolyTime_bestNeighborTable.comp (hac1.prod hu1))
    have hfb : ComputableInPolyTime (fun q : _ × ℕ =>
        (bestNeighborTable q.1.1.1.1.1 q.1.1.1.1.2 (q.1.1.1.2.getD q.2 0)).map fun w =>
          (min (q.1.1.1.2.getD q.2 0) w, max (q.1.1.1.2.getD q.2 0) w)) encI (encOption encEdge) :=
      computableInPolyTime_optionMapWithInput hbn1
        ((computableInPolyTime_unary_min' (hu1.comp (fst encI encUnary)) (snd encI encUnary)).prod
          (computableInPolyTime_unary_max' (hu1.comp (fst encI encUnary)) (snd encI encUnary)))
    have hlook := listGetDWithInput hmate1 (unary_add' hoff1 hi1) none
    have hbody : ComputableInPolyTime
        (fun r : (((((List (List Bool) × List (List ℤ)) × List ℕ) × List (Option ℕ)) × ℕ) × ℕ) ×
            ℕ =>
          let u := r.1.1.1.1.2.getD r.1.2 0
          let fb := (bestNeighborTable r.1.1.1.1.1.1 r.1.1.1.1.1.2 u).map fun w => (min u w,
            max u w)
          if decide (r.1.1.2 ≤ r.2) && decide (r.2 < r.1.1.2 + r.1.1.1.1.2.length) then
            let v := r.1.1.1.1.2.getD (r.2 - r.1.1.2) 0
            if symAdjAt r.1.1.1.1.1.1 u v &&
                decide (symIntCostAt r.1.1.1.1.1.2 u v ≤
                  minIncidentCostTable r.1.1.1.1.1.1 r.1.1.1.1.1.2 u +
                  minIncidentCostTable r.1.1.1.1.1.1 r.1.1.1.1.1.2 v) then
              some (min u v, max u v)
            else fb
          else fb) encIB (encOption encEdge) := by
      have hac2 : ComputableInPolyTime (fun r : _ × ℕ => r.1.1.1.1.1) encIB encAC :=
        hac1.comp (fst encI encUnary)
      have hadj2 : ComputableInPolyTime (fun r : _ × ℕ => r.1.1.1.1.1.1) encIB encAdjTable :=
        hadj1.comp (fst encI encUnary)
      have hcost2 : ComputableInPolyTime (fun r : _ × ℕ => r.1.1.1.1.1.2) encIB encIntTable :=
        hcost1.comp (fst encI encUnary)
      have hL2 : ComputableInPolyTime (fun r : _ × ℕ => r.1.1.1.1.2) encIB (encList encUnary) :=
        hL1.comp (fst encI encUnary)
      have hoff2 : ComputableInPolyTime (fun r : _ × ℕ => r.1.1.2) encIB encUnary :=
        hoff1.comp (fst encI encUnary)
      have hu2 : ComputableInPolyTime (fun r : _ × ℕ => r.1.1.1.1.2.getD r.1.2 0) encIB encUnary :=
        hu1.comp (fst encI encUnary)
      have hfb2 := hfb.comp (fst encI encUnary)
      have hb2 : ComputableInPolyTime (fun r : _ × ℕ => r.2) encIB encUnary := snd encI encUnary
      have hv2 := listGetDWithInput hL2 (unary_sub' hb2 hoff2) 0
      have hmu := intBin_add'
        (computableInPolyTime_minIncidentCostTable.comp (hac2.prod hu2))
        (computableInPolyTime_minIncidentCostTable.comp (hac2.prod hv2))
      have hcond2 := bool_and.comp
        ((computableInPolyTime_symAdjAt hadj2 hu2 hv2).prod
          (intBin_le' (computableInPolyTime_symIntCostAt hcost2 hu2 hv2) hmu))
      have hcond1 := bool_and.comp
        ((unary_le' hoff2 hb2).prod
          (unary_lt' hb2 (unary_add' hoff2 ((length_list encUnary).comp hL2))))
      exact Eq.subst (motive := fun f => ComputableInPolyTime f encIB (encOption encEdge))
        (by funext ⟨⟨⟨⟨⟨⟨a, c⟩, L⟩, m⟩, off⟩, i⟩, b⟩; simp only [Function.comp_apply])
        (ComputableInPolyTime.ite hcond1
          (ComputableInPolyTime.ite hcond2
            ((optionSome encEdge).comp
              ((computableInPolyTime_unary_min' hu2 hv2).prod
                (computableInPolyTime_unary_max' hu2 hv2)))
            hfb2)
          hfb2)
    have helim := optionElimWithInput
      (body := fun q b =>
        let u := q.1.1.1.2.getD q.2 0
        let fb := (bestNeighborTable q.1.1.1.1.1 q.1.1.1.1.2 u).map fun w => (min u w, max u w)
        if decide (q.1.2 ≤ b) && decide (b < q.1.2 + q.1.1.1.2.length) then
          let v := q.1.1.1.2.getD (b - q.1.2) 0
          if symAdjAt q.1.1.1.1.1 u v &&
              decide (symIntCostAt q.1.1.1.1.2 u v ≤
                minIncidentCostTable q.1.1.1.1.1 q.1.1.1.1.2 u +
                minIncidentCostTable q.1.1.1.1.1 q.1.1.1.1.2 v) then
            some (min u v, max u v)
          else fb
        else fb)
      hlook hfb hbody
    exact Eq.subst (motive := fun f => ComputableInPolyTime f encI (encOption encEdge))
      (by funext ⟨⟨⟨⟨⟨a, c⟩, L⟩, m⟩, off⟩, i⟩; simp only [decodeEdgeAtTable_eq])
      helim
  have hraw := computableInPolyTime_listFilterMapWithInput
    (f := fun p i => decodeEdgeAtTable p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 i)
    (unary_range' ((length_list encUnary).comp hL)) hdecAt
  exact Eq.subst (motive := fun f => ComputableInPolyTime f encIn encEdgeList)
    (by funext ⟨⟨⟨⟨a, c⟩, L⟩, m⟩, off⟩; simp only [decodeHalfCoverTable_eq, Function.comp_apply])
    (computableInPolyTime_canonicalizeEdges.comp
      (((length_list (encList encBool)).comp hadj).prod hraw))

/-- `solveNEdgeCoverTable` is computable in polynomial time. -/
theorem computableInPolyTime_solveNEdgeCoverTable :
    ComputableInPolyTime
      (fun p : List (List Bool) × List Bool × List (List ℤ) => solveNEdgeCoverTable p.1 p.2.1 p.2.2)
      (encPair encAdjTable (encPair (encList encBool) encIntTable)) (encOption encEdgeList) := by
  let encIn := encPair encAdjTable (encPair (encList encBool) encIntTable)
  have hadj := fst encAdjTable (encPair (encList encBool) encIntTable)
  have hcost := (snd (encList encBool) encIntTable).comp (snd encAdjTable _)
  have hac := hadj.prod hcost
  have hneg := computableInPolyTime_negEdgesTable.comp hac
  have hL := computableInPolyTime_remReqTable
  have hall := allWithInput (test := fun p v => (bestNeighborTable p.1 p.2.2 v).isSome) hL
    (poly_eq
      (optionIsSome (computableInPolyTime_bestNeighborTable.comp
        ((hac.comp (fst encIn encUnary)).prod (snd encIn encUnary))))
      fun ⟨_, _⟩ => rfl)
  have hmate := computableInPolyTime_edmondsMinWeightPerfectMatchingTable.comp
    (computableInPolyTime_edgeCoverMatchCostTable.comp (hac.prod hL))
  have hfL := computableInPolyTime_decodeHalfCoverTable.comp
    (((hac.prod hL).prod hmate).prod (const 0))
  have hfR := computableInPolyTime_decodeHalfCoverTable.comp
    (((hac.prod hL).prod hmate).prod ((length_list encUnary).comp hL))
  have hcL := intBin_sum.comp (mapPairEC hfL
    (computableInPolyTime_symIntCostAt (hcost.comp (fst encIn encEdge))
      ((fst encUnary encUnary).comp (snd encIn encEdge))
      ((snd encUnary encUnary).comp (snd encIn encEdge))))
  have hcR := intBin_sum.comp (mapPairEC hfR
    (computableInPolyTime_symIntCostAt (hcost.comp (fst encIn encEdge))
      ((fst encUnary encUnary).comp (snd encIn encEdge))
      ((snd encUnary encUnary).comp (snd encIn encEdge))))
  have hfBest := ComputableInPolyTime.ite (intBin_le' hcL hcR) hfL hfR
  have hcan := computableInPolyTime_canonicalizeEdges.comp
    (((length_list (encList encBool)).comp hadj).prod (listAppend' hneg hfBest))
  have hres := ComputableInPolyTime.ite hall
    (ComputableInPolyTime.ite (unary_beq ((length_list encUnary).comp hL) (const 0))
      ((optionSome encEdgeList).comp hneg) ((optionSome encEdgeList).comp hcan))
    (const (encOut := encOption encEdgeList) none)
  exact poly_eq hres fun ⟨adj, req, cost⟩ => by
    simp only [solveNEdgeCoverTable_apply, Function.comp_apply, decide_eq_true_eq]


/-- **Lemma (`lem:SEdgeCover`, `main.tex:198-201`) with Polynomial-Time Certificate**:
`solveNEdgeCoverTable` runs in polynomial time (`ComputableInPolyTime`) on binary integer edge
costs and computes a minimum-cost `N`-edge cover whenever one exists (and `none` otherwise). -/
theorem lemma_SEdgeCover_polyTime :
    ComputableInPolyTime
      (fun p : List (List Bool) × List Bool × List (List ℤ) => solveNEdgeCoverTable p.1 p.2.1 p.2.2)
      (encPair encAdjTable (encPair (encList encBool) encIntTable)) (encOption encEdgeList) ∧
    ∀ (adj : List (List Bool)) (req : List Bool) (cost : List (List ℤ)),
      let inst := tableNEdgeCoverInst adj req cost
      (solveNEdgeCoverTable adj req cost = none ↔ ¬ ∃ F, IsNEdgeCover inst F) ∧
      ∀ E, solveNEdgeCoverTable adj req cost = some E →
        let F := edgeListToSym2Finset adj.length E
        IsNEdgeCover inst F ∧ ∀ F', IsNEdgeCover inst F' →
          nEdgeCoverCost inst F ≤ nEdgeCoverCost inst F' := by
  refine ⟨computableInPolyTime_solveNEdgeCoverTable, fun adj req cost => ?_⟩
  have heq := solveNEdgeCoverTable_eq adj req cost
  have hspec := lemma_SEdgeCover (tableNEdgeCoverInst adj req cost)
  refine ⟨?_, fun E hE => ?_⟩
  · rw [← hspec.1, ← heq, Option.map_eq_none_iff]
  · rw [hE] at heq; exact hspec.2 _ heq.symm

end Papers.arxiv_2311_17010
