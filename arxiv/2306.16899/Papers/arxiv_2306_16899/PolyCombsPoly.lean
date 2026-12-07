module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, Anthony Perez, "An improved
   kernelization algorithm for Trivially Perfect Editing", arXiv:2306.16899v2,
   https://arxiv.org/abs/2306.16899. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16899.PolyCombs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Proofs for Comb Reconstruction and Validation

This module proves `ComputableInPolyTime` for `combVp`, `combCparts`, `combRparts`, `combVf`, and
`isValidComb` from `Papers.arxiv_2306_16899.PolyCombs`.
-/

public section

namespace Papers.arxiv_2306_16899

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-time proofs for comb reconstruction and validation -/

private theorem computableInPolyTime_filterNotContains :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => p.1.filter fun v => !p.2.contains v)
      (encPair (encList encNat) (encList encNat)) (encList encNat) :=
  ComputableInPolyTime.filterWith
    (encP := encList encNat) (encA := encNat)
    (par := fun p : List ℕ × List ℕ => p.2)
    (list := fun p : List ℕ × List ℕ => p.1)
    (test := fun q : List ℕ × ℕ => !q.1.contains q.2)
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.contains
        (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)))
    (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)

private theorem computableInPolyTime_filterNotContains2 :
    ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × List ℕ =>
        p.2.filter fun w => !p.1.1.contains w && !p.1.2.contains w)
      (encPair (encPair (encList encNat) (encList encNat)) (encList encNat)) (encList encNat) :=
  ComputableInPolyTime.filterWith
    (encP := encPair (encList encNat) (encList encNat)) (encA := encNat)
    (par := fun p : (List ℕ × List ℕ) × List ℕ => p.1)
    (list := fun p : (List ℕ × List ℕ) × List ℕ => p.2)
    (test := fun q : (List ℕ × List ℕ) × ℕ => !q.1.1.contains q.2 && !q.1.2.contains q.2)
    (ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.contains
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _))).prod
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.contains
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _)))))
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)

@[fun_prop]
theorem computableInPolyTime_combVp :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) =>
      combVp p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) (encList encNat) := by
  have h1 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) => p.1)
      (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat))
      (encPair encGraph (encList encNat)) := ComputableInPolyTime.fst _ _
  have hx0 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) => p.2.1)
      (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hx1 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) => p.2.2)
      (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hN0 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) => closedNbr p.1.1 p.1.2 p.2.1)
      (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) (encList encNat) :=
    computableInPolyTime_closedNbr.comp (h1.prod hx0)
  have hN1 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) => closedNbr p.1.1 p.1.2 p.2.2)
      (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) (encList encNat) :=
    computableInPolyTime_closedNbr.comp (h1.prod hx1)
  have hC0 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) => critClique p.1.1 p.1.2 p.2.1)
      (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) (encList encNat) :=
    computableInPolyTime_critClique.comp (h1.prod hx0)
  have hR0 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) =>
        (closedNbr p.1.1 p.1.2 p.2.1).filter fun w => !(closedNbr p.1.1 p.1.2 p.2.2).contains w)
      (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) (encList encNat) :=
    computableInPolyTime_filterNotContains.comp (hN0.prod hN1)
  have hr0 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) =>
        ((closedNbr p.1.1 p.1.2 p.2.1).filter
          fun w => !(closedNbr p.1.1 p.1.2 p.2.2).contains w).headD 0)
      (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) encNat :=
    ComputableInPolyTime.listHeadDWithInput hR0 (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.filterWith
    (encP := encPair (encPair (encPair encGraph encNat) (encList encNat)) (encList encNat))
    (encA := encNat)
    (par := fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) =>
      let N0 := closedNbr p.1.1 p.1.2 p.2.1
      let N1 := closedNbr p.1.1 p.1.2 p.2.2
      let C0 := critClique p.1.1 p.1.2 p.2.1
      let R0 := N0.filter fun w => !N1.contains w
      (((p.1.1, R0.headD 0), C0), R0))
    (list := fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) => p.1.2)
    (test := fun q : (((Cslib.Complexity.Graph × ℕ) × List ℕ) × List ℕ) × ℕ =>
      q.1.1.1.1.adjBool q.1.1.1.2 q.2 && !q.1.1.2.contains q.2 && !q.1.2.contains q.2)
    (by fun_prop)
    (((((ComputableInPolyTime.fst _ _).comp h1).prod hr0).prod hC0).prod hR0)
    ((ComputableInPolyTime.snd _ _).comp h1)

@[fun_prop]
theorem computableInPolyTime_combCparts :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) =>
      combCparts p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair encGraph (encList encNat)) (encPair (encPair encNat encNat) encNat))
      (encList (encList encNat)) := by
  let encIn := encPair (encPair encGraph (encList encNat)) (encPair (encPair encNat encNat) encNat)
  have h1 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => p.1)
      encIn (encPair encGraph (encList encNat)) := ComputableInPolyTime.fst _ _
  have hx0 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => p.2.1.1) encIn encNat :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hx1 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => p.2.1.2) encIn encNat :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hxlast : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => p.2.2) encIn encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hN0 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        closedNbr p.1.1 p.1.2 p.2.1.1) encIn (encList encNat) :=
    computableInPolyTime_closedNbr.comp (h1.prod hx0)
  have hN1 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        closedNbr p.1.1 p.1.2 p.2.1.2) encIn (encList encNat) :=
    computableInPolyTime_closedNbr.comp (h1.prod hx1)
  have hNlast : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        closedNbr p.1.1 p.1.2 p.2.2) encIn (encList encNat) :=
    computableInPolyTime_closedNbr.comp (h1.prod hxlast)
  have hC0 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        critClique p.1.1 p.1.2 p.2.1.1) encIn (encList encNat) :=
    computableInPolyTime_critClique.comp (h1.prod hx0)
  have hvs : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => p.1.2)
      encIn (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp h1
  have hR0 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        (closedNbr p.1.1 p.1.2 p.2.1.1).filter fun w =>
          !(closedNbr p.1.1 p.1.2 p.2.1.2).contains w) encIn (encList encNat) :=
    computableInPolyTime_filterNotContains.comp (hN0.prod hN1)
  let encP := encPair (encPair (encPair encGraph (encList encNat)) (encList encNat))
    (encPair (encList encNat) (encList encNat))
  let Q := (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (List ℕ × List ℕ)) × ℕ
  have hQ1 : ComputableInPolyTime (fun q : Q => q.1.1.1) (encPair encP encNat)
      (encPair encGraph (encList encNat)) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hQG : ComputableInPolyTime (fun q : Q => q.1.1.1.1) (encPair encP encNat) encGraph :=
    (ComputableInPolyTime.fst _ _).comp hQ1
  have hQNlast : ComputableInPolyTime (fun q : Q => q.1.1.2) (encPair encP encNat)
      (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hQN0 : ComputableInPolyTime (fun q : Q => q.1.2.1) (encPair encP encNat)
      (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hQR0 : ComputableInPolyTime (fun q : Q => q.1.2.2) (encPair encP encNat)
      (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hQv : ComputableInPolyTime (fun q : Q => q.2) (encPair encP encNat) encNat :=
    ComputableInPolyTime.snd _ _
  have hNvP : ComputableInPolyTime
      (fun q : Q => closedNbr q.1.1.1.1 q.1.1.1.2 q.2) (encPair encP encNat) (encList encNat) :=
    computableInPolyTime_closedNbr.comp (hQ1.prod hQv)
  have hc1 : ComputableInPolyTime
      (fun q : Q => q.1.1.2.all fun w => decide (w = q.2) || q.1.1.1.1.adjBool q.2 w)
      (encPair encP encNat) encBool :=
    ComputableInPolyTime.allWith (encP := encPair encGraph encNat) (encA := encNat)
      (par := fun q : Q => (q.1.1.1.1, q.2)) (list := fun q : Q => q.1.1.2)
      (test := fun r : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        decide (r.2 = r.1.2) || r.1.1.adjBool r.1.2 r.2)
      (ComputableInPolyTime.bool_or.comp
        ((ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).prod
          (Graph.computableInPolyTime_adjBool_comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _))))
      (hQG.prod hQv) hQNlast
  have hc2 : ComputableInPolyTime
      (fun q : Q => (closedNbr q.1.1.1.1 q.1.1.1.2 q.2).all fun w => q.1.2.1.contains w)
      (encPair encP encNat) encBool :=
    ComputableInPolyTime.allWith (encP := encList encNat) (encA := encNat)
      (par := fun q : Q => q.1.2.1)
      (list := fun q : Q => closedNbr q.1.1.1.1 q.1.1.1.2 q.2)
      (test := fun r : List ℕ × ℕ => r.1.contains r.2)
      (ComputableInPolyTime.contains (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))
      hQN0 hNvP
  have hc3 : ComputableInPolyTime
      (fun q : Q => decide ((closedNbr q.1.1.1.1 q.1.1.1.2 q.2).length < q.1.2.1.length))
      (encPair encP encNat) encBool :=
    ComputableInPolyTime.unary_lt'
      ((ComputableInPolyTime.length_list encNat).comp hNvP)
      ((ComputableInPolyTime.length_list encNat).comp hQN0)
  have hc4 : ComputableInPolyTime
      (fun q : Q => q.1.2.2.all fun r => decide (q.2 ≠ r) && !q.1.1.1.1.adjBool q.2 r)
      (encPair encP encNat) encBool :=
    ComputableInPolyTime.allWith (encP := encPair encGraph encNat) (encA := encNat)
      (par := fun q : Q => (q.1.1.1.1, q.2)) (list := fun q : Q => q.1.2.2)
      (test := fun r : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        decide (r.1.2 ≠ r.2) && !r.1.1.adjBool r.1.2 r.2)
      (ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.decide_ne
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _)).prod
          (ComputableInPolyTime.bool_not.comp
            (Graph.computableInPolyTime_adjBool_comp
              ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
              ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
              (ComputableInPolyTime.snd _ _)))))
      (hQG.prod hQv) hQR0
  have hCtail : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        let N0 := closedNbr p.1.1 p.1.2 p.2.1.1
        let N1 := closedNbr p.1.1 p.1.2 p.2.1.2
        let Nlast := closedNbr p.1.1 p.1.2 p.2.2
        let R0 := N0.filter fun w => !N1.contains w
        p.1.2.filter fun v =>
          Nlast.all (fun w => decide (w = v) || p.1.1.adjBool v w) &&
          (closedNbr p.1.1 p.1.2 v).all (fun w => N0.contains w) &&
          decide ((closedNbr p.1.1 p.1.2 v).length < N0.length) &&
          R0.all (fun r => decide (v ≠ r) && !p.1.1.adjBool v r)) encIn (encList encNat) :=
    ComputableInPolyTime.filterWith (encP := encP) (encA := encNat)
      (par := fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        let N0 := closedNbr p.1.1 p.1.2 p.2.1.1
        let N1 := closedNbr p.1.1 p.1.2 p.2.1.2
        let Nlast := closedNbr p.1.1 p.1.2 p.2.2
        let R0 := N0.filter fun w => !N1.contains w
        ((p.1, Nlast), (N0, R0)))
      (list := fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => p.1.2)
      (ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp (hc1.prod hc2)).prod hc3)).prod hc4))
      ((h1.prod hNlast).prod (hN0.prod hR0)) hvs
  have hCall : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        let N0 := closedNbr p.1.1 p.1.2 p.2.1.1
        let N1 := closedNbr p.1.1 p.1.2 p.2.1.2
        let Nlast := closedNbr p.1.1 p.1.2 p.2.2
        let C0 := critClique p.1.1 p.1.2 p.2.1.1
        let R0 := N0.filter fun w => !N1.contains w
        let Ctail := p.1.2.filter fun v =>
          Nlast.all (fun w => decide (w = v) || p.1.1.adjBool v w) &&
          (closedNbr p.1.1 p.1.2 v).all (fun w => N0.contains w) &&
          decide ((closedNbr p.1.1 p.1.2 v).length < N0.length) &&
          R0.all (fun r => decide (v ≠ r) && !p.1.1.adjBool v r)
        p.1.2.filter fun v => C0.contains v || Ctail.contains v) encIn (encList encNat) :=
    ComputableInPolyTime.filterWith
      (encP := encPair (encList encNat) (encList encNat)) (encA := encNat)
      (par := fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        let N0 := closedNbr p.1.1 p.1.2 p.2.1.1
        let N1 := closedNbr p.1.1 p.1.2 p.2.1.2
        let Nlast := closedNbr p.1.1 p.1.2 p.2.2
        let C0 := critClique p.1.1 p.1.2 p.2.1.1
        let R0 := N0.filter fun w => !N1.contains w
        let Ctail := p.1.2.filter fun v =>
          Nlast.all (fun w => decide (w = v) || p.1.1.adjBool v w) &&
          (closedNbr p.1.1 p.1.2 v).all (fun w => N0.contains w) &&
          decide ((closedNbr p.1.1 p.1.2 v).length < N0.length) &&
          R0.all (fun r => decide (v ≠ r) && !p.1.1.adjBool v r)
        (C0, Ctail))
      (list := fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => p.1.2)
      (test := fun q : (List ℕ × List ℕ) × ℕ => q.1.1.contains q.2 || q.1.2.contains q.2)
      (ComputableInPolyTime.bool_or.comp
        ((ComputableInPolyTime.contains
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _)).prod
          (ComputableInPolyTime.contains
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _))))
      (hC0.prod hCtail) hvs
  have hreps : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        let N0 := closedNbr p.1.1 p.1.2 p.2.1.1
        let N1 := closedNbr p.1.1 p.1.2 p.2.1.2
        let Nlast := closedNbr p.1.1 p.1.2 p.2.2
        let C0 := critClique p.1.1 p.1.2 p.2.1.1
        let R0 := N0.filter fun w => !N1.contains w
        let Ctail := p.1.2.filter fun v =>
          Nlast.all (fun w => decide (w = v) || p.1.1.adjBool v w) &&
          (closedNbr p.1.1 p.1.2 v).all (fun w => N0.contains w) &&
          decide ((closedNbr p.1.1 p.1.2 v).length < N0.length) &&
          R0.all (fun r => decide (v ≠ r) && !p.1.1.adjBool v r)
        let Call := p.1.2.filter fun v => C0.contains v || Ctail.contains v
        Call.filter fun u => decide ((critClique p.1.1 p.1.2 u).headD 0 = u))
      encIn (encList encNat) :=
    ComputableInPolyTime.filterWith
      (encP := encPair encGraph (encList encNat)) (encA := encNat)
      (par := fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => p.1)
      (list := fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        let N0 := closedNbr p.1.1 p.1.2 p.2.1.1
        let N1 := closedNbr p.1.1 p.1.2 p.2.1.2
        let Nlast := closedNbr p.1.1 p.1.2 p.2.2
        let C0 := critClique p.1.1 p.1.2 p.2.1.1
        let R0 := N0.filter fun w => !N1.contains w
        let Ctail := p.1.2.filter fun v =>
          Nlast.all (fun w => decide (w = v) || p.1.1.adjBool v w) &&
          (closedNbr p.1.1 p.1.2 v).all (fun w => N0.contains w) &&
          decide ((closedNbr p.1.1 p.1.2 v).length < N0.length) &&
          R0.all (fun r => decide (v ≠ r) && !p.1.1.adjBool v r)
        p.1.2.filter fun v => C0.contains v || Ctail.contains v)
      (test := fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        decide ((critClique q.1.1 q.1.2 q.2).headD 0 = q.2))
      (ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.listHeadDWithInput computableInPolyTime_critClique
          (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.snd _ _))
      h1 hCall
  have hrevRange : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        (List.range (p.1.2.length + 1)).reverse) encIn (encList encUnary) :=
    (ComputableInPolyTime.listReverse encUnary).comp
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add'
          ((ComputableInPolyTime.length_list encNat).comp hvs)
          (ComputableInPolyTime.const 1)))
  have hcreps : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        let N0 := closedNbr p.1.1 p.1.2 p.2.1.1
        let N1 := closedNbr p.1.1 p.1.2 p.2.1.2
        let Nlast := closedNbr p.1.1 p.1.2 p.2.2
        let C0 := critClique p.1.1 p.1.2 p.2.1.1
        let R0 := N0.filter fun w => !N1.contains w
        let Ctail := p.1.2.filter fun v =>
          Nlast.all (fun w => decide (w = v) || p.1.1.adjBool v w) &&
          (closedNbr p.1.1 p.1.2 v).all (fun w => N0.contains w) &&
          decide ((closedNbr p.1.1 p.1.2 v).length < N0.length) &&
          R0.all (fun r => decide (v ≠ r) && !p.1.1.adjBool v r)
        let Call := p.1.2.filter fun v => C0.contains v || Ctail.contains v
        let reps := Call.filter fun u => decide ((critClique p.1.1 p.1.2 u).headD 0 = u)
        (List.range (p.1.2.length + 1)).reverse.flatMap fun d =>
          reps.filter fun u => decide ((closedNbr p.1.1 p.1.2 u).length = d))
      encIn (encList encNat) := by
    have hfiltD : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ =>
          q.1.2.filter fun u => decide ((closedNbr q.1.1.1 q.1.1.2 u).length = q.2))
        (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encUnary)
        (encList encNat) :=
      ComputableInPolyTime.filterWith
        (encP := encPair (encPair encGraph (encList encNat)) encUnary) (encA := encNat)
        (par := fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => (q.1.1, q.2))
        (list := fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => q.1.2)
        (test := fun r : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ =>
          decide ((closedNbr r.1.1.1 r.1.1.2 r.2).length = r.1.2))
        (ComputableInPolyTime.decide_eq'
          ((ComputableInPolyTime.length_list encNat).comp
            (computableInPolyTime_closedNbr.comp
              (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
                (ComputableInPolyTime.snd _ _))))
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
        (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.flatMapWith
      (encP := encPair (encPair encGraph (encList encNat)) (encList encNat)) (encA := encUnary)
      (par := fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        let N0 := closedNbr p.1.1 p.1.2 p.2.1.1
        let N1 := closedNbr p.1.1 p.1.2 p.2.1.2
        let Nlast := closedNbr p.1.1 p.1.2 p.2.2
        let C0 := critClique p.1.1 p.1.2 p.2.1.1
        let R0 := N0.filter fun w => !N1.contains w
        let Ctail := p.1.2.filter fun v =>
          Nlast.all (fun w => decide (w = v) || p.1.1.adjBool v w) &&
          (closedNbr p.1.1 p.1.2 v).all (fun w => N0.contains w) &&
          decide ((closedNbr p.1.1 p.1.2 v).length < N0.length) &&
          R0.all (fun r => decide (v ≠ r) && !p.1.1.adjBool v r)
        let Call := p.1.2.filter fun v => C0.contains v || Ctail.contains v
        let reps := Call.filter fun u => decide ((critClique p.1.1 p.1.2 u).headD 0 = u)
        (p.1, reps))
      (list := fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        (List.range (p.1.2.length + 1)).reverse)
      hfiltD (h1.prod hreps) hrevRange
  exact ComputableInPolyTime.mapWith
    (encP := encPair encGraph (encList encNat)) (encA := encNat)
    (par := fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => p.1)
    (list := fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) =>
      let N0 := closedNbr p.1.1 p.1.2 p.2.1.1
      let N1 := closedNbr p.1.1 p.1.2 p.2.1.2
      let Nlast := closedNbr p.1.1 p.1.2 p.2.2
      let C0 := critClique p.1.1 p.1.2 p.2.1.1
      let R0 := N0.filter fun w => !N1.contains w
      let Ctail := p.1.2.filter fun v =>
        Nlast.all (fun w => decide (w = v) || p.1.1.adjBool v w) &&
        (closedNbr p.1.1 p.1.2 v).all (fun w => N0.contains w) &&
        decide ((closedNbr p.1.1 p.1.2 v).length < N0.length) &&
        R0.all (fun r => decide (v ≠ r) && !p.1.1.adjBool v r)
      let Call := p.1.2.filter fun v => C0.contains v || Ctail.contains v
      let reps := Call.filter fun u => decide ((critClique p.1.1 p.1.2 u).headD 0 = u)
      (List.range (p.1.2.length + 1)).reverse.flatMap fun d =>
        reps.filter fun u => decide ((closedNbr p.1.1 p.1.2 u).length = d))
    computableInPolyTime_critClique h1 hcreps

private def combRpartsAux (G : Cslib.Complexity.Graph) (vs : List ℕ)
    (Cparts : List (List ℕ)) (Vp : List ℕ) : List (List ℕ) :=
  let Call := Cparts.flatten
  let l := Cparts.length
  let Rinit := (List.range (l - 1)).map fun i =>
    let ci := (Cparts.getD i []).headD 0
    let cnext := (Cparts.getD (i + 1) []).headD 0
    let Nci := closedNbr G vs ci
    let Ncnext := closedNbr G vs cnext
    Nci.filter fun w => !Ncnext.contains w
  let clast := (Cparts.getD (l - 1) []).headD 0
  let CandLast := (closedNbr G vs clast).filter fun w => !Vp.contains w && !Call.contains w
  let Rlast := CandLast.filter fun w =>
    let K := compOf G CandLast w
    isTPBool G K && K.all fun y => vs.all fun z =>
      if Vp.contains z || Call.contains z then G.adjBool y z
      else if K.contains z then true else !G.adjBool y z
  Rinit ++ [Rlast]

private theorem computableInPolyTime_combRpartsAux :
    ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × List (List ℕ)) × List ℕ =>
        combRpartsAux p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) (encList (encList encNat)))
        (encList encNat))
      (encList (encList encNat)) := by
  unfold combRpartsAux
  let encIn := encPair (encPair (encPair encGraph (encList encNat)) (encList (encList encNat)))
    (encList encNat)
  let T := ((Cslib.Complexity.Graph × List ℕ) × List (List ℕ)) × List ℕ
  have h11 : ComputableInPolyTime (fun p : T => p.1.1) encIn (encPair encGraph (encList encNat)) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hCp : ComputableInPolyTime (fun p : T => p.1.2) encIn (encList (encList encNat)) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hVp : ComputableInPolyTime (fun p : T => p.2) encIn (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hCall : ComputableInPolyTime (fun p : T => p.1.2.flatten) encIn (encList encNat) :=
    (ComputableInPolyTime.flatten encNat).comp hCp
  have hl : ComputableInPolyTime (fun p : T => p.1.2.length) encIn encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp hCp
  have hlsub : ComputableInPolyTime (fun p : T => p.1.2.length - 1) encIn encUnary :=
    ComputableInPolyTime.unary_sub' hl (ComputableInPolyTime.const 1)
  have hrng : ComputableInPolyTime
      (fun p : T => List.range (p.1.2.length - 1)) encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp hlsub
  have hRinit_step : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × List (List ℕ)) × ℕ =>
        let ci := (q.1.2.getD q.2 []).headD 0
        let cnext := (q.1.2.getD (q.2 + 1) []).headD 0
        let Nci := closedNbr q.1.1.1 q.1.1.2 ci
        let Ncnext := closedNbr q.1.1.1 q.1.1.2 cnext
        Nci.filter fun w => !Ncnext.contains w)
      (encPair (encPair (encPair encGraph (encList encNat)) (encList (encList encNat))) encUnary)
      (encList encNat) := by
    let encQ := encPair (encPair (encPair encGraph (encList encNat)) (encList (encList encNat)))
      encUnary
    have hq11 : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List ℕ) × List (List ℕ)) × ℕ => q.1.1)
        encQ (encPair encGraph (encList encNat)) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hq12 : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List ℕ) × List (List ℕ)) × ℕ => q.1.2)
        encQ (encList (encList encNat)) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hq2 : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List ℕ) × List (List ℕ)) × ℕ => q.2)
        encQ encUnary := ComputableInPolyTime.snd _ _
    have hci : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List ℕ) × List (List ℕ)) × ℕ =>
          (q.1.2.getD q.2 []).headD 0) encQ encNat :=
      ComputableInPolyTime.listHeadDWithInput
        (ComputableInPolyTime.listGetDWithInput hq12 hq2 [])
        (ComputableInPolyTime.const 0)
    have hcnext : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List ℕ) × List (List ℕ)) × ℕ =>
          (q.1.2.getD (q.2 + 1) []).headD 0) encQ encNat :=
      ComputableInPolyTime.listHeadDWithInput
        (ComputableInPolyTime.listGetDWithInput hq12
          (ComputableInPolyTime.unary_add' hq2 (ComputableInPolyTime.const 1)) [])
        (ComputableInPolyTime.const 0)
    have hNci : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List ℕ) × List (List ℕ)) × ℕ =>
          closedNbr q.1.1.1 q.1.1.2 ((q.1.2.getD q.2 []).headD 0)) encQ (encList encNat) :=
      computableInPolyTime_closedNbr.comp (hq11.prod hci)
    have hNcnext : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List ℕ) × List (List ℕ)) × ℕ =>
          closedNbr q.1.1.1 q.1.1.2 ((q.1.2.getD (q.2 + 1) []).headD 0)) encQ (encList encNat) :=
      computableInPolyTime_closedNbr.comp (hq11.prod hcnext)
    exact computableInPolyTime_filterNotContains.comp (hNci.prod hNcnext)
  have hRinit : ComputableInPolyTime
      (fun p : T =>
        (List.range (p.1.2.length - 1)).map fun i =>
          let ci := (p.1.2.getD i []).headD 0
          let cnext := (p.1.2.getD (i + 1) []).headD 0
          let Nci := closedNbr p.1.1.1 p.1.1.2 ci
          let Ncnext := closedNbr p.1.1.1 p.1.1.2 cnext
          Nci.filter fun w => !Ncnext.contains w) encIn (encList (encList encNat)) :=
    ComputableInPolyTime.mapWith
      (encP := encPair (encPair encGraph (encList encNat)) (encList (encList encNat)))
      (encA := encUnary)
      (par := fun p : T => p.1)
      (list := fun p : T => List.range (p.1.2.length - 1))
      hRinit_step (ComputableInPolyTime.fst _ _) hrng
  have hclast : ComputableInPolyTime
      (fun p : T => (p.1.2.getD (p.1.2.length - 1) []).headD 0) encIn encNat :=
    ComputableInPolyTime.listHeadDWithInput
      (ComputableInPolyTime.listGetDWithInput hCp hlsub [])
      (ComputableInPolyTime.const 0)
  have hNclast : ComputableInPolyTime
      (fun p : T => closedNbr p.1.1.1 p.1.1.2 ((p.1.2.getD (p.1.2.length - 1) []).headD 0))
      encIn (encList encNat) :=
    computableInPolyTime_closedNbr.comp (h11.prod hclast)
  have hCandLast : ComputableInPolyTime
      (fun p : T =>
        let clast := (p.1.2.getD (p.1.2.length - 1) []).headD 0
        (closedNbr p.1.1.1 p.1.1.2 clast).filter fun w =>
          !p.2.contains w && !p.1.2.flatten.contains w)
      encIn (encList encNat) :=
    computableInPolyTime_filterNotContains2.comp ((hVp.prod hCall).prod hNclast)
  let encRLP := encPair (encPair (encPair encGraph (encList encNat)) (encList encNat))
    (encPair (encList encNat) (encList encNat))
  have hRL_test : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
        let K := compOf q.1.1.1.1 q.1.1.2 q.2
        isTPBool q.1.1.1.1 K && K.all fun y => q.1.1.1.2.all fun z =>
          if q.1.2.1.contains z || q.1.2.2.contains z then q.1.1.1.1.adjBool y z
          else if K.contains z then true else !q.1.1.1.1.adjBool y z)
      (encPair encRLP encNat) encBool := by
    have hqG : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
          q.1.1.1.1) (encPair encRLP encNat) encGraph :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hq111 : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
          q.1.1.1) (encPair encRLP encNat) (encPair encGraph (encList encNat)) :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hqCL : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
          q.1.1.2) (encPair encRLP encNat) (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hq12 : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
          q.1.2) (encPair encRLP encNat) (encPair (encList encNat) (encList encNat)) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hqw : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (List ℕ × List ℕ)) × ℕ => q.2)
        (encPair encRLP encNat) encNat := ComputableInPolyTime.snd _ _
    have hK : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
          compOf q.1.1.1.1 q.1.1.2 q.2) (encPair encRLP encNat) (encList encNat) :=
      computableInPolyTime_compOf.comp ((hqG.prod hqCL).prod hqw)
    have htp : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
          isTPBool q.1.1.1.1 (compOf q.1.1.1.1 q.1.1.2 q.2)) (encPair encRLP encNat) encBool :=
      computableInPolyTime_isTPBool.comp (hqG.prod hK)
    let encZ := encPair (encPair (encPair encGraph (encList encNat))
      (encPair (encList encNat) (encList encNat))) encNat
    have hinnerZ : ComputableInPolyTime
        (fun r : (((Cslib.Complexity.Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ =>
          if r.1.1.2.1.contains r.2 || r.1.1.2.2.contains r.2 then r.1.1.1.1.adjBool r.1.2 r.2
          else if r.1.1.1.2.contains r.2 then true else !r.1.1.1.1.adjBool r.1.2 r.2)
        (encPair encZ encNat) encBool := by
      have hrG : ComputableInPolyTime
          (fun r : (((Cslib.Complexity.Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ =>
            r.1.1.1.1) (encPair encZ encNat) encGraph :=
        (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      have hrK : ComputableInPolyTime
          (fun r : (((Cslib.Complexity.Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ =>
            r.1.1.1.2) (encPair encZ encNat) (encList encNat) :=
        (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      have hrVp : ComputableInPolyTime
          (fun r : (((Cslib.Complexity.Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ =>
            r.1.1.2.1) (encPair encZ encNat) (encList encNat) :=
        (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      have hrCall : ComputableInPolyTime
          (fun r : (((Cslib.Complexity.Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ =>
            r.1.1.2.2) (encPair encZ encNat) (encList encNat) :=
        (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      have hry : ComputableInPolyTime
          (fun r : (((Cslib.Complexity.Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ => r.1.2)
          (encPair encZ encNat) encNat :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hrz : ComputableInPolyTime
          (fun r : (((Cslib.Complexity.Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ => r.2)
          (encPair encZ encNat) encNat := ComputableInPolyTime.snd _ _
      have hadj : ComputableInPolyTime
          (fun r : (((Cslib.Complexity.Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ =>
            r.1.1.1.1.adjBool r.1.2 r.2) (encPair encZ encNat) encBool :=
        Graph.computableInPolyTime_adjBool.comp ((hrG.prod hry).prod hrz)
      exact (ComputableInPolyTime.bool_or.comp
          ((ComputableInPolyTime.contains hrVp hrz).prod
            (ComputableInPolyTime.contains hrCall hrz))).ite
        hadj
        ((ComputableInPolyTime.contains hrK hrz).ite
          (ComputableInPolyTime.const true) (ComputableInPolyTime.bool_not.comp hadj))
    let encY := encPair (encPair (encPair encGraph (encList encNat)) (encList encNat))
      (encPair (encList encNat) (encList encNat))
    have hallZ : ComputableInPolyTime
        (fun s : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
          s.1.1.1.2.all fun z =>
            if s.1.2.1.contains z || s.1.2.2.contains z then s.1.1.1.1.adjBool s.2 z
            else if s.1.1.2.contains z then true else !s.1.1.1.1.adjBool s.2 z)
        (encPair encY encNat) encBool := by
      have hsG : ComputableInPolyTime
          (fun s : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
            s.1.1.1.1) (encPair encY encNat) encGraph :=
        (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      have hsvs : ComputableInPolyTime
          (fun s : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
            s.1.1.1.2) (encPair encY encNat) (encList encNat) :=
        (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      have hsK : ComputableInPolyTime
          (fun s : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
            s.1.1.2) (encPair encY encNat) (encList encNat) :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hs12 : ComputableInPolyTime
          (fun s : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
            s.1.2) (encPair encY encNat) (encPair (encList encNat) (encList encNat)) :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hsy : ComputableInPolyTime
          (fun s : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (List ℕ × List ℕ)) × ℕ => s.2)
          (encPair encY encNat) encNat := ComputableInPolyTime.snd _ _
      exact ComputableInPolyTime.allWith
        (encP := encZ) (encA := encNat)
        (par := fun s : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
          (((s.1.1.1.1, s.1.1.2), s.1.2), s.2))
        (list := fun s : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
          s.1.1.1.2)
        hinnerZ (((hsG.prod hsK).prod hs12).prod hsy) hsvs
    have hallK : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
          let K := compOf q.1.1.1.1 q.1.1.2 q.2
          K.all fun y => q.1.1.1.2.all fun z =>
            if q.1.2.1.contains z || q.1.2.2.contains z then q.1.1.1.1.adjBool y z
            else if K.contains z then true else !q.1.1.1.1.adjBool y z)
        (encPair encRLP encNat) encBool :=
      ComputableInPolyTime.allWith
        (encP := encY) (encA := encNat)
        (par := fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
          ((q.1.1.1, compOf q.1.1.1.1 q.1.1.2 q.2), q.1.2))
        (list := fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
          compOf q.1.1.1.1 q.1.1.2 q.2)
        hallZ ((hq111.prod hK).prod hq12) hK
    exact ComputableInPolyTime.bool_and.comp (htp.prod hallK)
  have hRlast : ComputableInPolyTime
      (fun p : T =>
        let clast := (p.1.2.getD (p.1.2.length - 1) []).headD 0
        let CandLast := (closedNbr p.1.1.1 p.1.1.2 clast).filter fun w =>
          !p.2.contains w && !p.1.2.flatten.contains w
        CandLast.filter fun w =>
          let K := compOf p.1.1.1 CandLast w
          isTPBool p.1.1.1 K && K.all fun y => p.1.1.2.all fun z =>
            if p.2.contains z || p.1.2.flatten.contains z then p.1.1.1.adjBool y z
            else if K.contains z then true else !p.1.1.1.adjBool y z) encIn (encList encNat) :=
    ComputableInPolyTime.filterWith
      (encP := encRLP) (encA := encNat)
      (par := fun p : T =>
        let clast := (p.1.2.getD (p.1.2.length - 1) []).headD 0
        let CandLast := (closedNbr p.1.1.1 p.1.1.2 clast).filter fun w =>
          !p.2.contains w && !p.1.2.flatten.contains w
        ((p.1.1, CandLast), (p.2, p.1.2.flatten)))
      (list := fun p : T =>
        let clast := (p.1.2.getD (p.1.2.length - 1) []).headD 0
        (closedNbr p.1.1.1 p.1.1.2 clast).filter fun w =>
          !p.2.contains w && !p.1.2.flatten.contains w)
      hRL_test ((h11.prod hCandLast).prod (hVp.prod hCall)) hCandLast
  have hRlast_sing : ComputableInPolyTime
      (fun p : T =>
        [let clast := (p.1.2.getD (p.1.2.length - 1) []).headD 0
         let CandLast := (closedNbr p.1.1.1 p.1.1.2 clast).filter fun w =>
           !p.2.contains w && !p.1.2.flatten.contains w
         CandLast.filter fun w =>
           let K := compOf p.1.1.1 CandLast w
           isTPBool p.1.1.1 K && K.all fun y => p.1.1.2.all fun z =>
             if p.2.contains z || p.1.2.flatten.contains z then p.1.1.1.adjBool y z
             else if K.contains z then true else !p.1.1.1.adjBool y z])
      encIn (encList (encList encNat)) :=
    (ComputableInPolyTime.cons (encList encNat)).comp
      (hRlast.prod (ComputableInPolyTime.const []))
  exact (ComputableInPolyTime.listAppend (encList encNat)).comp (hRinit.prod hRlast_sing)

@[fun_prop]
theorem computableInPolyTime_combRparts :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) =>
      combRparts p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair encGraph (encList encNat)) (encPair (encPair encNat encNat) encNat))
      (encList (encList encNat)) := by
  let encIn := encPair (encPair encGraph (encList encNat)) (encPair (encPair encNat encNat) encNat)
  have h1 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => p.1)
      encIn (encPair encGraph (encList encNat)) := ComputableInPolyTime.fst _ _
  have h21 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => p.2.1)
      encIn (encPair encNat encNat) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hres := computableInPolyTime_combRpartsAux.comp
    ((h1.prod computableInPolyTime_combCparts).prod
      (computableInPolyTime_combVp.comp (h1.prod h21)))
  exact Eq.mp (congrArg (fun f => ComputableInPolyTime f encIn (encList (encList encNat)))
    (funext fun _ => rfl)) hres

private def combVfAux (G : Cslib.Complexity.Graph) (vs : List ℕ)
    (Cparts Rparts : List (List ℕ)) (Vp : List ℕ) : List ℕ :=
  let Call := Cparts.flatten
  let clast := (Cparts.getD (Cparts.length - 1) []).headD 0
  let CandLast := (closedNbr G vs clast).filter fun w => !Vp.contains w && !Call.contains w
  let Rlast := Rparts.getD (Rparts.length - 1) []
  CandLast.filter fun w => !Rlast.contains w

private theorem computableInPolyTime_combVfAux :
    ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × (List (List ℕ) × List (List ℕ))) × List ℕ =>
        combVfAux p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat))
        (encPair (encList (encList encNat)) (encList (encList encNat)))) (encList encNat))
      (encList encNat) := by
  unfold combVfAux
  let encIn := encPair (encPair (encPair encGraph (encList encNat))
    (encPair (encList (encList encNat)) (encList (encList encNat)))) (encList encNat)
  let T := ((Cslib.Complexity.Graph × List ℕ) × (List (List ℕ) × List (List ℕ))) × List ℕ
  have h11 : ComputableInPolyTime (fun p : T => p.1.1) encIn (encPair encGraph (encList encNat)) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have h12 : ComputableInPolyTime (fun p : T => p.1.2) encIn
      (encPair (encList (encList encNat)) (encList (encList encNat))) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hCp : ComputableInPolyTime (fun p : T => p.1.2.1) encIn (encList (encList encNat)) :=
    (ComputableInPolyTime.fst _ _).comp h12
  have hRp : ComputableInPolyTime (fun p : T => p.1.2.2) encIn (encList (encList encNat)) :=
    (ComputableInPolyTime.snd _ _).comp h12
  have hVp : ComputableInPolyTime (fun p : T => p.2) encIn (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hCall : ComputableInPolyTime (fun p : T => p.1.2.1.flatten) encIn (encList encNat) :=
    (ComputableInPolyTime.flatten encNat).comp hCp
  have hclast : ComputableInPolyTime
      (fun p : T => (p.1.2.1.getD (p.1.2.1.length - 1) []).headD 0) encIn encNat :=
    ComputableInPolyTime.listHeadDWithInput
      (ComputableInPolyTime.listGetDWithInput hCp
        (ComputableInPolyTime.unary_sub'
          ((ComputableInPolyTime.length_list (encList encNat)).comp hCp)
          (ComputableInPolyTime.const 1)) [])
      (ComputableInPolyTime.const 0)
  have hNclast : ComputableInPolyTime
      (fun p : T => closedNbr p.1.1.1 p.1.1.2 ((p.1.2.1.getD (p.1.2.1.length - 1) []).headD 0))
      encIn (encList encNat) :=
    computableInPolyTime_closedNbr.comp (h11.prod hclast)
  have hCandLast : ComputableInPolyTime
      (fun p : T =>
        let clast := (p.1.2.1.getD (p.1.2.1.length - 1) []).headD 0
        (closedNbr p.1.1.1 p.1.1.2 clast).filter fun w =>
          !p.2.contains w && !p.1.2.1.flatten.contains w)
      encIn (encList encNat) :=
    computableInPolyTime_filterNotContains2.comp ((hVp.prod hCall).prod hNclast)
  have hRlast : ComputableInPolyTime
      (fun p : T => p.1.2.2.getD (p.1.2.2.length - 1) []) encIn (encList encNat) :=
    ComputableInPolyTime.listGetDWithInput hRp
      (ComputableInPolyTime.unary_sub'
        ((ComputableInPolyTime.length_list (encList encNat)).comp hRp)
        (ComputableInPolyTime.const 1)) []
  exact computableInPolyTime_filterNotContains.comp (hCandLast.prod hRlast)

@[fun_prop]
theorem computableInPolyTime_combVf :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) =>
      combVf p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair encGraph (encList encNat)) (encPair (encPair encNat encNat) encNat))
      (encList encNat) := by
  let encIn := encPair (encPair encGraph (encList encNat)) (encPair (encPair encNat encNat) encNat)
  have h1 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => p.1)
      encIn (encPair encGraph (encList encNat)) := ComputableInPolyTime.fst _ _
  have h21 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => p.2.1)
      encIn (encPair encNat encNat) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hres := computableInPolyTime_combVfAux.comp
    ((h1.prod (computableInPolyTime_combCparts.prod computableInPolyTime_combRparts)).prod
      (computableInPolyTime_combVp.comp (h1.prod h21)))
  exact Eq.mp (congrArg (fun f => ComputableInPolyTime f encIn (encList encNat))
    (funext fun _ => rfl)) hres

@[fun_prop]
theorem computableInPolyTime_isValidComb :
    ComputableInPolyTime (fun p : ((Cslib.Complexity.Graph × List ℕ) ×
        (List (List ℕ) × List (List ℕ))) × (List ℕ × List ℕ) =>
      isValidComb p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encGraph (encList encNat))
        (encPair (encList (encList encNat)) (encList (encList encNat))))
        (encPair (encList encNat) (encList encNat))) encBool := by
  let encIn := encPair (encPair (encPair encGraph (encList encNat))
    (encPair (encList (encList encNat)) (encList (encList encNat))))
    (encPair (encList encNat) (encList encNat))
  let T := ((Cslib.Complexity.Graph × List ℕ) ×
    (List (List ℕ) × List (List ℕ))) × (List ℕ × List ℕ)
  have hGvs : ComputableInPolyTime (fun p : T => p.1.1) encIn
      (encPair encGraph (encList encNat)) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hG : ComputableInPolyTime (fun p : T => p.1.1.1) encIn encGraph :=
    (ComputableInPolyTime.fst _ _).comp hGvs
  have hCR : ComputableInPolyTime (fun p : T => p.1.2) encIn
      (encPair (encList (encList encNat)) (encList (encList encNat))) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hCp : ComputableInPolyTime (fun p : T => p.1.2.1) encIn (encList (encList encNat)) :=
    (ComputableInPolyTime.fst _ _).comp hCR
  have hRp : ComputableInPolyTime (fun p : T => p.1.2.2) encIn (encList (encList encNat)) :=
    (ComputableInPolyTime.snd _ _).comp hCR
  have hVpVf : ComputableInPolyTime (fun p : T => p.2) encIn
      (encPair (encList encNat) (encList encNat)) :=
    ComputableInPolyTime.snd _ _
  have hVp : ComputableInPolyTime (fun p : T => p.2.1) encIn (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp hVpVf
  have hVf : ComputableInPolyTime (fun p : T => p.2.2) encIn (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp hVpVf
  have hl : ComputableInPolyTime (fun p : T => p.1.2.1.length) encIn encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp hCp
  have hRl : ComputableInPolyTime (fun p : T => p.1.2.2.length) encIn encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp hRp
  have hCall : ComputableInPolyTime (fun p : T => p.1.2.1.flatten) encIn (encList encNat) :=
    (ComputableInPolyTime.flatten encNat).comp hCp
  have hRall : ComputableInPolyTime (fun p : T => p.1.2.2.flatten) encIn (encList encNat) :=
    (ComputableInPolyTime.flatten encNat).comp hRp
  have hrng : ComputableInPolyTime (fun p : T => List.range p.1.2.1.length)
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp hl
  have h1 : ComputableInPolyTime (fun p : T => decide (1 ≤ p.1.2.1.length)) encIn encBool :=
    ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) hl
  have h2 : ComputableInPolyTime
      (fun p : T => decide (p.1.2.2.length = p.1.2.1.length)) encIn encBool :=
    ComputableInPolyTime.decide_eq' hRl hl
  have h3 : ComputableInPolyTime
      (fun p : T => p.1.2.1.all fun Ci =>
        decide (1 ≤ Ci.length) &&
        let u := Ci.headD 0
        p.1.1.2.contains u && p.1.1.2.all fun v =>
          decide (Ci.contains v = isTrueTwin p.1.1.1 p.1.1.2 u v)) encIn encBool := by
    have hCi : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × List ℕ =>
          decide (1 ≤ q.2.length) &&
          let u := q.2.headD 0
          q.1.2.contains u && q.1.2.all fun v =>
            decide (q.2.contains v = isTrueTwin q.1.1 q.1.2 u v))
        (encPair (encPair encGraph (encList encNat)) (encList encNat)) encBool := by
      let encQ := encPair (encPair encGraph (encList encNat)) (encList encNat)
      have hq1 : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × List ℕ) × List ℕ => q.1) encQ
          (encPair encGraph (encList encNat)) := ComputableInPolyTime.fst _ _
      have hq12 : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × List ℕ) × List ℕ => q.1.2) encQ (encList encNat) :=
        (ComputableInPolyTime.snd _ _).comp hq1
      have hq2 : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × List ℕ) × List ℕ => q.2) encQ (encList encNat) :=
        ComputableInPolyTime.snd _ _
      have ha : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × List ℕ) × List ℕ => decide (1 ≤ q.2.length))
          encQ encBool :=
        ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1)
          ((ComputableInPolyTime.length_list encNat).comp hq2)
      have hu : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × List ℕ) × List ℕ => q.2.headD 0) encQ encNat :=
        ComputableInPolyTime.listHeadDWithInput hq2 (ComputableInPolyTime.const 0)
      have hb : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × List ℕ) × List ℕ => q.1.2.contains (q.2.headD 0))
          encQ encBool :=
        ComputableInPolyTime.contains hq12 hu
      have hc : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × List ℕ) × List ℕ =>
            let u := q.2.headD 0
            q.1.2.all fun v => decide (q.2.contains v = isTrueTwin q.1.1 q.1.2 u v))
          encQ encBool :=
        ComputableInPolyTime.allWith
          (encP := encPair (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat))
          (encA := encNat)
          (par := fun q : (Cslib.Complexity.Graph × List ℕ) × List ℕ => ((q.1, q.2.headD 0), q.2))
          (list := fun q : (Cslib.Complexity.Graph × List ℕ) × List ℕ => q.1.2)
          (test := fun r : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × List ℕ) × ℕ =>
            decide (r.1.2.contains r.2 = isTrueTwin r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.2))
          (ComputableInPolyTime.decide_eq'
            (ComputableInPolyTime.contains
              ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
              (ComputableInPolyTime.snd _ _))
            (computableInPolyTime_isTrueTwin.comp
              (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
                (ComputableInPolyTime.snd _ _))))
          ((hq1.prod hu).prod hq2) hq12
      exact ComputableInPolyTime.bool_and.comp (ha.prod (ComputableInPolyTime.bool_and.comp
        (hb.prod hc)))
    exact ComputableInPolyTime.allWith
      (encP := encPair encGraph (encList encNat)) (encA := encList encNat)
      (par := fun p : T => p.1.1) (list := fun p : T => p.1.2.1) hCi hGvs hCp
  have h4 : ComputableInPolyTime
      (fun p : T => (List.range p.1.2.1.length).all fun i =>
        (List.range p.1.2.1.length).all fun j =>
          decide (i = j) || !(p.1.2.1.getD i []).any fun x => (p.1.2.1.getD j []).contains x)
      encIn encBool := by
    have hpair : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × ℕ =>
          decide (q.1.2 = q.2) || !(q.1.1.getD q.1.2 []).any fun x =>
            (q.1.1.getD q.2 []).contains x)
        (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encBool := by
      have hL : ComputableInPolyTime
          (fun q : (List (List ℕ) × ℕ) × ℕ => q.1.1)
          (encPair (encPair (encList (encList encNat)) encUnary) encUnary)
          (encList (encList encNat)) :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hi : ComputableInPolyTime
          (fun q : (List (List ℕ) × ℕ) × ℕ => q.1.2)
          (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hj : ComputableInPolyTime
          (fun q : (List (List ℕ) × ℕ) × ℕ => q.2)
          (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encUnary :=
        ComputableInPolyTime.snd _ _
      have hgi := ComputableInPolyTime.listGetDWithInput hL hi []
      have hgj := ComputableInPolyTime.listGetDWithInput hL hj []
      have hany : ComputableInPolyTime
          (fun q : (List (List ℕ) × ℕ) × ℕ =>
            (q.1.1.getD q.1.2 []).any fun x => (q.1.1.getD q.2 []).contains x)
          (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encBool :=
        ComputableInPolyTime.anyWith (encP := encList encNat) (encA := encNat)
          (par := fun q : (List (List ℕ) × ℕ) × ℕ => q.1.1.getD q.2 [])
          (list := fun q : (List (List ℕ) × ℕ) × ℕ => q.1.1.getD q.1.2 [])
          (test := fun r : List ℕ × ℕ => r.1.contains r.2)
          (ComputableInPolyTime.contains
            (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))
          hgj hgi
      exact ComputableInPolyTime.bool_or.comp
        ((ComputableInPolyTime.decide_eq' hi hj).prod
          (ComputableInPolyTime.bool_not.comp hany))
    have houter : ComputableInPolyTime
        (fun r : (List (List ℕ) × List ℕ) × ℕ =>
          r.1.2.all fun j => decide (r.2 = j) || !(r.1.1.getD r.2 []).any fun x =>
            (r.1.1.getD j []).contains x)
        (encPair (encPair (encList (encList encNat)) (encList encUnary)) encUnary) encBool :=
      ComputableInPolyTime.allWith
        (encP := encPair (encList (encList encNat)) encUnary) (encA := encUnary)
        (par := fun r : (List (List ℕ) × List ℕ) × ℕ => (r.1.1, r.2))
        (list := fun r : (List (List ℕ) × List ℕ) × ℕ => r.1.2)
        hpair
        (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.allWith
      (encP := encPair (encList (encList encNat)) (encList encUnary)) (encA := encUnary)
      (par := fun p : T => (p.1.2.1, List.range p.1.2.1.length))
      (list := fun p : T => List.range p.1.2.1.length)
      houter (hCp.prod hrng) hrng
  have h5 : ComputableInPolyTime
      (fun p : T => p.1.2.1.flatten.all fun x => p.1.2.1.flatten.all fun y =>
        decide (x = y) || p.1.1.1.adjBool x y) encIn encBool := by
    have hinner : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
          q.1.2.all fun y => decide (q.2 = y) || q.1.1.adjBool q.2 y)
        (encPair (encPair encGraph (encList encNat)) encNat) encBool :=
      ComputableInPolyTime.allWith (encP := encPair encGraph encNat) (encA := encNat)
        (par := fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => (q.1.1, q.2))
        (list := fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.1.2)
        (test := fun r : (Cslib.Complexity.Graph × ℕ) × ℕ =>
          decide (r.1.2 = r.2) || r.1.1.adjBool r.1.2 r.2)
        (ComputableInPolyTime.bool_or.comp
          ((ComputableInPolyTime.decide_eq'
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _)).prod
            (Graph.computableInPolyTime_adjBool_comp
              ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
              ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
              (ComputableInPolyTime.snd _ _))))
        (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.allWith
      (encP := encPair encGraph (encList encNat)) (encA := encNat)
      (par := fun p : T => (p.1.1.1, p.1.2.1.flatten))
      (list := fun p : T => p.1.2.1.flatten)
      hinner (hG.prod hCall) hCall
  have h6 : ComputableInPolyTime
      (fun p : T => p.1.2.2.all fun Ri =>
        decide (1 ≤ Ri.length) && isTPBool p.1.1.1 Ri && isModuleBool p.1.1.1 p.1.1.2 Ri)
      encIn encBool := by
    have hRi : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × List ℕ =>
          decide (1 ≤ q.2.length) && isTPBool q.1.1 q.2 && isModuleBool q.1.1 q.1.2 q.2)
        (encPair (encPair encGraph (encList encNat)) (encList encNat)) encBool :=
      ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1)
            ((ComputableInPolyTime.length_list encNat).comp (ComputableInPolyTime.snd _ _))).prod
            (computableInPolyTime_isTPBool.comp
              (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
                (ComputableInPolyTime.snd _ _))))).prod
          computableInPolyTime_isModuleBool)
    exact ComputableInPolyTime.allWith
      (encP := encPair encGraph (encList encNat)) (encA := encList encNat)
      (par := fun p : T => p.1.1) (list := fun p : T => p.1.2.2) hRi hGvs hRp
  have h7 : ComputableInPolyTime
      (fun p : T => (List.range p.1.2.1.length).all fun i =>
        (List.range p.1.2.1.length).all fun j =>
          decide (i = j) || (p.1.2.2.getD i []).all fun x => (p.1.2.2.getD j []).all fun y =>
            decide (x ≠ y) && !p.1.1.1.adjBool x y) encIn encBool := by
    have hxy : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List (List ℕ)) × ℕ) × ℕ =>
          decide (q.1.2 = q.2) || (q.1.1.2.getD q.1.2 []).all fun x =>
            (q.1.1.2.getD q.2 []).all fun y => decide (x ≠ y) && !q.1.1.1.adjBool x y)
        (encPair (encPair (encPair encGraph (encList (encList encNat))) encUnary) encUnary)
        encBool := by
      let encQ := encPair (encPair (encPair encGraph (encList (encList encNat))) encUnary) encUnary
      have hqG : ComputableInPolyTime
          (fun q : ((Cslib.Complexity.Graph × List (List ℕ)) × ℕ) × ℕ => q.1.1.1) encQ encGraph :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hqR : ComputableInPolyTime
          (fun q : ((Cslib.Complexity.Graph × List (List ℕ)) × ℕ) × ℕ => q.1.1.2) encQ
          (encList (encList encNat)) :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hqi : ComputableInPolyTime
          (fun q : ((Cslib.Complexity.Graph × List (List ℕ)) × ℕ) × ℕ => q.1.2) encQ encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hqj : ComputableInPolyTime
          (fun q : ((Cslib.Complexity.Graph × List (List ℕ)) × ℕ) × ℕ => q.2) encQ encUnary :=
        ComputableInPolyTime.snd _ _
      have hgi := ComputableInPolyTime.listGetDWithInput hqR hqi []
      have hgj := ComputableInPolyTime.listGetDWithInput hqR hqj []
      have hally : ComputableInPolyTime
          (fun r : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
            r.1.2.all fun y => decide (r.2 ≠ y) && !r.1.1.adjBool r.2 y)
          (encPair (encPair encGraph (encList encNat)) encNat) encBool :=
        ComputableInPolyTime.allWith (encP := encPair encGraph encNat) (encA := encNat)
          (par := fun r : (Cslib.Complexity.Graph × List ℕ) × ℕ => (r.1.1, r.2))
          (list := fun r : (Cslib.Complexity.Graph × List ℕ) × ℕ => r.1.2)
          (test := fun s : (Cslib.Complexity.Graph × ℕ) × ℕ =>
            decide (s.1.2 ≠ s.2) && !s.1.1.adjBool s.1.2 s.2)
          (ComputableInPolyTime.bool_and.comp
            ((ComputableInPolyTime.decide_ne
              ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
              (ComputableInPolyTime.snd _ _)).prod
              (ComputableInPolyTime.bool_not.comp
                (Graph.computableInPolyTime_adjBool_comp
                  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
                  ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
                  (ComputableInPolyTime.snd _ _)))))
          (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
            (ComputableInPolyTime.snd _ _))
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hallx : ComputableInPolyTime
          (fun q : ((Cslib.Complexity.Graph × List (List ℕ)) × ℕ) × ℕ =>
            (q.1.1.2.getD q.1.2 []).all fun x => (q.1.1.2.getD q.2 []).all fun y =>
              decide (x ≠ y) && !q.1.1.1.adjBool x y) encQ encBool :=
        ComputableInPolyTime.allWith (encP := encPair encGraph (encList encNat)) (encA := encNat)
          (par := fun q : ((Cslib.Complexity.Graph × List (List ℕ)) × ℕ) × ℕ =>
            (q.1.1.1, q.1.1.2.getD q.2 []))
          (list := fun q : ((Cslib.Complexity.Graph × List (List ℕ)) × ℕ) × ℕ =>
            q.1.1.2.getD q.1.2 [])
          hally (hqG.prod hgj) hgi
      exact ComputableInPolyTime.bool_or.comp
        ((ComputableInPolyTime.decide_eq' hqi hqj).prod hallx)
    have houter : ComputableInPolyTime
        (fun r : ((Cslib.Complexity.Graph × List (List ℕ)) × List ℕ) × ℕ =>
          r.1.2.all fun j => decide (r.2 = j) || (r.1.1.2.getD r.2 []).all fun x =>
            (r.1.1.2.getD j []).all fun y => decide (x ≠ y) && !r.1.1.1.adjBool x y)
        (encPair (encPair (encPair encGraph (encList (encList encNat))) (encList encUnary))
          encUnary)
        encBool :=
      ComputableInPolyTime.allWith
        (encP := encPair (encPair encGraph (encList (encList encNat))) encUnary) (encA := encUnary)
        (par := fun r : ((Cslib.Complexity.Graph × List (List ℕ)) × List ℕ) × ℕ => (r.1.1, r.2))
        (list := fun r : ((Cslib.Complexity.Graph × List (List ℕ)) × List ℕ) × ℕ => r.1.2)
        hxy
        (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.allWith
      (encP := encPair (encPair encGraph (encList (encList encNat))) (encList encUnary))
      (encA := encUnary)
      (par := fun p : T => ((p.1.1.1, p.1.2.2), List.range p.1.2.1.length))
      (list := fun p : T => List.range p.1.2.1.length)
      houter ((hG.prod hRp).prod hrng) hrng
  have h8 : ComputableInPolyTime
      (fun p : T => !p.1.2.1.flatten.any fun x => p.1.2.2.flatten.contains x) encIn encBool :=
    ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.anyWith (encP := encList encNat) (encA := encNat)
        (par := fun p : T => p.1.2.2.flatten) (list := fun p : T => p.1.2.1.flatten)
        (test := fun q : List ℕ × ℕ => q.1.contains q.2)
        (ComputableInPolyTime.contains
          (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))
        hRall hCall)
  have h9 : ComputableInPolyTime
      (fun p : T => (List.range p.1.2.1.length).all fun i =>
        (List.range p.1.2.1.length).all fun j =>
          (p.1.2.1.getD i []).all fun x => (p.1.2.2.getD j []).all fun y =>
            decide (p.1.1.1.adjBool x y = decide (i ≤ j))) encIn encBool := by
    let encCR := encPair encGraph (encPair (encList (encList encNat)) (encList (encList encNat)))
    have hxy : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × (List (List ℕ) × List (List ℕ))) × ℕ) × ℕ =>
          (q.1.1.2.1.getD q.1.2 []).all fun x => (q.1.1.2.2.getD q.2 []).all fun y =>
            decide (q.1.1.1.adjBool x y = decide (q.1.2 ≤ q.2)))
        (encPair (encPair encCR encUnary) encUnary) encBool := by
      let encQ := encPair (encPair encCR encUnary) encUnary
      have hqCR : ComputableInPolyTime
          (fun q : ((Cslib.Complexity.Graph × (List (List ℕ) × List (List ℕ))) × ℕ) × ℕ => q.1.1)
          encQ encCR :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hqG : ComputableInPolyTime
          (fun q : ((Cslib.Complexity.Graph × (List (List ℕ) × List (List ℕ))) × ℕ) × ℕ => q.1.1.1)
          encQ encGraph :=
        (ComputableInPolyTime.fst _ _).comp hqCR
      have hqCp : ComputableInPolyTime
          (fun q : ((Cslib.Complexity.Graph × (List (List ℕ) × List (List ℕ))) × ℕ) × ℕ =>
            q.1.1.2.1) encQ (encList (encList encNat)) :=
        (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hqCR)
      have hqRp : ComputableInPolyTime
          (fun q : ((Cslib.Complexity.Graph × (List (List ℕ) × List (List ℕ))) × ℕ) × ℕ =>
            q.1.1.2.2) encQ (encList (encList encNat)) :=
        (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hqCR)
      have hqi : ComputableInPolyTime
          (fun q : ((Cslib.Complexity.Graph × (List (List ℕ) × List (List ℕ))) × ℕ) × ℕ => q.1.2)
          encQ encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hqj : ComputableInPolyTime
          (fun q : ((Cslib.Complexity.Graph × (List (List ℕ) × List (List ℕ))) × ℕ) × ℕ => q.2)
          encQ encUnary :=
        ComputableInPolyTime.snd _ _
      have hgi := ComputableInPolyTime.listGetDWithInput hqCp hqi []
      have hgj := ComputableInPolyTime.listGetDWithInput hqRp hqj []
      have hle := ComputableInPolyTime.unary_le' hqi hqj
      have hally : ComputableInPolyTime
          (fun r : ((Cslib.Complexity.Graph × Bool) × List ℕ) × ℕ =>
            r.1.2.all fun y => decide (r.1.1.1.adjBool r.2 y = r.1.1.2))
          (encPair (encPair (encPair encGraph encBool) (encList encNat)) encNat) encBool :=
        ComputableInPolyTime.allWith
          (encP := encPair (encPair encGraph encBool) encNat) (encA := encNat)
          (par := fun r : ((Cslib.Complexity.Graph × Bool) × List ℕ) × ℕ => (r.1.1, r.2))
          (list := fun r : ((Cslib.Complexity.Graph × Bool) × List ℕ) × ℕ => r.1.2)
          (test := fun s : ((Cslib.Complexity.Graph × Bool) × ℕ) × ℕ =>
            decide (s.1.1.1.adjBool s.1.2 s.2 = s.1.1.2))
          (ComputableInPolyTime.decide_eq'
            (Graph.computableInPolyTime_adjBool_comp
              ((ComputableInPolyTime.fst _ _).comp
                ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
              ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
              (ComputableInPolyTime.snd _ _))
            ((ComputableInPolyTime.snd _ _).comp
              ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
          (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
            (ComputableInPolyTime.snd _ _))
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      exact ComputableInPolyTime.allWith
        (encP := encPair (encPair encGraph encBool) (encList encNat)) (encA := encNat)
        (par := fun q : ((Cslib.Complexity.Graph × (List (List ℕ) × List (List ℕ))) × ℕ) × ℕ =>
          ((q.1.1.1, decide (q.1.2 ≤ q.2)), q.1.1.2.2.getD q.2 []))
        (list := fun q : ((Cslib.Complexity.Graph × (List (List ℕ) × List (List ℕ))) × ℕ) × ℕ =>
          q.1.1.2.1.getD q.1.2 [])
        hally ((hqG.prod hle).prod hgj) hgi
    have houter : ComputableInPolyTime
        (fun r : ((Cslib.Complexity.Graph × (List (List ℕ) × List (List ℕ))) × List ℕ) × ℕ =>
          r.1.2.all fun j => (r.1.1.2.1.getD r.2 []).all fun x =>
            (r.1.1.2.2.getD j []).all fun y => decide (r.1.1.1.adjBool x y = decide (r.2 ≤ j)))
        (encPair (encPair encCR (encList encUnary)) encUnary) encBool :=
      ComputableInPolyTime.allWith
        (encP := encPair encCR encUnary) (encA := encUnary)
        (par := fun r :
            ((Cslib.Complexity.Graph × (List (List ℕ) × List (List ℕ))) × List ℕ) × ℕ =>
          (r.1.1, r.2))
        (list := fun r :
            ((Cslib.Complexity.Graph × (List (List ℕ) × List (List ℕ))) × List ℕ) × ℕ =>
          r.1.2)
        hxy
        (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.allWith
      (encP := encPair encCR (encList encUnary)) (encA := encUnary)
      (par := fun p : T => ((p.1.1.1, p.1.2), List.range p.1.2.1.length))
      (list := fun p : T => List.range p.1.2.1.length)
      houter ((hG.prod hCR).prod hrng) hrng
  have h10 : ComputableInPolyTime
      (fun p : T => !p.2.1.any fun x => p.2.2.contains x) encIn encBool :=
    ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.anyWith (encP := encList encNat) (encA := encNat)
        (par := fun p : T => p.2.2) (list := fun p : T => p.2.1)
        (test := fun q : List ℕ × ℕ => q.1.contains q.2)
        (ComputableInPolyTime.contains
          (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))
        hVf hVp)
  have hOrContains : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ℕ => q.1.1.contains q.2 || q.1.2.contains q.2)
      (encPair (encPair (encList encNat) (encList encNat)) encNat) encBool :=
    ComputableInPolyTime.bool_or.comp
      ((ComputableInPolyTime.contains
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)).prod
        (ComputableInPolyTime.contains
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _)))
  have h11 : ComputableInPolyTime
      (fun p : T => !p.2.1.any fun x => p.1.2.1.flatten.contains x || p.1.2.2.flatten.contains x)
      encIn encBool :=
    ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.anyWith
        (encP := encPair (encList encNat) (encList encNat)) (encA := encNat)
        (par := fun p : T => (p.1.2.1.flatten, p.1.2.2.flatten)) (list := fun p : T => p.2.1)
        hOrContains (hCall.prod hRall) hVp)
  have h12 : ComputableInPolyTime
      (fun p : T => !p.2.2.any fun x => p.1.2.1.flatten.contains x || p.1.2.2.flatten.contains x)
      encIn encBool :=
    ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.anyWith
        (encP := encPair (encList encNat) (encList encNat)) (encA := encNat)
        (par := fun p : T => (p.1.2.1.flatten, p.1.2.2.flatten)) (list := fun p : T => p.2.2)
        hOrContains (hCall.prod hRall) hVf)
  let encExt := encPair (encPair (encPair encGraph (encList encNat))
    (encPair (encList encNat) (encList encNat))) (encPair (encList encNat) (encList encNat))
  have h13 : ComputableInPolyTime
      (fun p : T => p.1.2.1.flatten.all fun x => p.1.1.2.all fun w =>
        p.1.2.1.flatten.contains w || p.1.2.2.flatten.contains w ||
        decide (p.1.1.1.adjBool x w = (p.2.1.contains w || p.2.2.contains w))) encIn encBool := by
    have htest13 : ComputableInPolyTime
        (fun r : ((Cslib.Complexity.Graph × ℕ) ×
            ((List ℕ × List ℕ) × (List ℕ × List ℕ))) × ℕ =>
          r.1.2.1.1.contains r.2 || r.1.2.1.2.contains r.2 ||
          decide (r.1.1.1.adjBool r.1.1.2 r.2 =
            (r.1.2.2.1.contains r.2 || r.1.2.2.2.contains r.2)))
        (encPair (encPair (encPair encGraph encNat)
          (encPair (encPair (encList encNat) (encList encNat))
            (encPair (encList encNat) (encList encNat)))) encNat) encBool := by
      let encR := encPair (encPair (encPair encGraph encNat)
        (encPair (encPair (encList encNat) (encList encNat))
          (encPair (encList encNat) (encList encNat)))) encNat
      let R := ((Cslib.Complexity.Graph × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) × ℕ
      have hrGx : ComputableInPolyTime (fun r : R => r.1.1) encR (encPair encGraph encNat) :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hrCR : ComputableInPolyTime (fun r : R => r.1.2.1) encR
          (encPair (encList encNat) (encList encNat)) :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hrVpf : ComputableInPolyTime (fun r : R => r.1.2.2) encR
          (encPair (encList encNat) (encList encNat)) :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hrw : ComputableInPolyTime (fun r : R => r.2) encR encNat :=
        ComputableInPolyTime.snd _ _
      exact ComputableInPolyTime.bool_or.comp
        ((hOrContains.comp (hrCR.prod hrw)).prod
          (ComputableInPolyTime.decide_eq'
            (Graph.computableInPolyTime_adjBool_comp
              ((ComputableInPolyTime.fst _ _).comp hrGx)
              ((ComputableInPolyTime.snd _ _).comp hrGx) hrw)
            (hOrContains.comp (hrVpf.prod hrw))))
    have hallw : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × List ℕ) × (List ℕ × List ℕ)) ×
            (List ℕ × List ℕ)) × ℕ =>
          q.1.1.1.2.all fun w => q.1.1.2.1.contains w || q.1.1.2.2.contains w ||
            decide (q.1.1.1.1.adjBool q.2 w = (q.1.2.1.contains w || q.1.2.2.contains w)))
        (encPair encExt encNat) encBool :=
      ComputableInPolyTime.allWith
        (encP := encPair (encPair encGraph encNat)
          (encPair (encPair (encList encNat) (encList encNat))
            (encPair (encList encNat) (encList encNat)))) (encA := encNat)
        (par := fun q : (((Cslib.Complexity.Graph × List ℕ) × (List ℕ × List ℕ)) ×
            (List ℕ × List ℕ)) × ℕ => ((q.1.1.1.1, q.2), (q.1.1.2, q.1.2)))
        (list := fun q : (((Cslib.Complexity.Graph × List ℕ) × (List ℕ × List ℕ)) ×
            (List ℕ × List ℕ)) × ℕ => q.1.1.1.2)
        htest13
        ((((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp
              ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))).prod
            (ComputableInPolyTime.snd _ _)).prod
          (((ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).prod
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
    exact ComputableInPolyTime.allWith (encP := encExt) (encA := encNat)
      (par := fun p : T => ((p.1.1, (p.1.2.1.flatten, p.1.2.2.flatten)), p.2))
      (list := fun p : T => p.1.2.1.flatten)
      hallw ((hGvs.prod (hCall.prod hRall)).prod hVpVf) hCall
  have h14 : ComputableInPolyTime
      (fun p : T => p.1.2.2.flatten.all fun y => p.1.1.2.all fun w =>
        p.1.2.1.flatten.contains w || p.1.2.2.flatten.contains w ||
        decide (p.1.1.1.adjBool y w = p.2.1.contains w)) encIn encBool := by
    have htest14 : ComputableInPolyTime
        (fun r : ((Cslib.Complexity.Graph × ℕ) ×
            ((List ℕ × List ℕ) × List ℕ)) × ℕ =>
          r.1.2.1.1.contains r.2 || r.1.2.1.2.contains r.2 ||
          decide (r.1.1.1.adjBool r.1.1.2 r.2 = r.1.2.2.contains r.2))
        (encPair (encPair (encPair encGraph encNat)
          (encPair (encPair (encList encNat) (encList encNat)) (encList encNat))) encNat)
        encBool := by
      let encR := encPair (encPair (encPair encGraph encNat)
        (encPair (encPair (encList encNat) (encList encNat)) (encList encNat))) encNat
      let R := ((Cslib.Complexity.Graph × ℕ) × ((List ℕ × List ℕ) × List ℕ)) × ℕ
      have hrGx : ComputableInPolyTime (fun r : R => r.1.1) encR (encPair encGraph encNat) :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hrCR : ComputableInPolyTime (fun r : R => r.1.2.1) encR
          (encPair (encList encNat) (encList encNat)) :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hrVp : ComputableInPolyTime (fun r : R => r.1.2.2) encR (encList encNat) :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hrw : ComputableInPolyTime (fun r : R => r.2) encR encNat :=
        ComputableInPolyTime.snd _ _
      exact ComputableInPolyTime.bool_or.comp
        ((hOrContains.comp (hrCR.prod hrw)).prod
          (ComputableInPolyTime.decide_eq'
            (Graph.computableInPolyTime_adjBool_comp
              ((ComputableInPolyTime.fst _ _).comp hrGx)
              ((ComputableInPolyTime.snd _ _).comp hrGx) hrw)
            (ComputableInPolyTime.contains hrVp hrw)))
    have hallw : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × List ℕ) × (List ℕ × List ℕ)) ×
            (List ℕ × List ℕ)) × ℕ =>
          q.1.1.1.2.all fun w => q.1.1.2.1.contains w || q.1.1.2.2.contains w ||
            decide (q.1.1.1.1.adjBool q.2 w = q.1.2.1.contains w))
        (encPair encExt encNat) encBool :=
      ComputableInPolyTime.allWith
        (encP := encPair (encPair encGraph encNat)
          (encPair (encPair (encList encNat) (encList encNat)) (encList encNat))) (encA := encNat)
        (par := fun q : (((Cslib.Complexity.Graph × List ℕ) × (List ℕ × List ℕ)) ×
            (List ℕ × List ℕ)) × ℕ => ((q.1.1.1.1, q.2), (q.1.1.2, q.1.2.1)))
        (list := fun q : (((Cslib.Complexity.Graph × List ℕ) × (List ℕ × List ℕ)) ×
            (List ℕ × List ℕ)) × ℕ => q.1.1.1.2)
        htest14
        ((((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp
              ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))).prod
            (ComputableInPolyTime.snd _ _)).prod
          (((ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).prod
            ((ComputableInPolyTime.fst _ _).comp
              ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))))
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
    exact ComputableInPolyTime.allWith (encP := encExt) (encA := encNat)
      (par := fun p : T => ((p.1.1, (p.1.2.1.flatten, p.1.2.2.flatten)), p.2))
      (list := fun p : T => p.1.2.2.flatten)
      hallw ((hGvs.prod (hCall.prod hRall)).prod hVpVf) hRall
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp
            ((ComputableInPolyTime.bool_and.comp
              ((ComputableInPolyTime.bool_and.comp
                ((ComputableInPolyTime.bool_and.comp
                  ((ComputableInPolyTime.bool_and.comp
                    ((ComputableInPolyTime.bool_and.comp
                      ((ComputableInPolyTime.bool_and.comp
                        ((ComputableInPolyTime.bool_and.comp
                          ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)).prod
                          h4)).prod h5)).prod h6)).prod h7)).prod h8)).prod h9)).prod h10)).prod
              h11)).prod h12)).prod h13)).prod h14)

end Papers.arxiv_2306_16899

end
