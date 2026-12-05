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

public import Papers.arxiv_2304_02524.CombinedStageTwo

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.ModEq

/-!
# Appendix B.2 (Theorem 7, Stage 3): Degree-`≤ 3` Monotonization on `EqCNF`

Formalizes **Stage 3** (`eqToMonotone`) of **Theorem 7** (,
`qpl_paper.tex:690–710`), replacing every negative literal in a binary degree-`≤ 3` straight-line
planar `EqCNF` (`clauses.vars.Nodup`) with an `r`-rung positive NOT-ladder (`multiNotLadderGraph`),
preserving `clauses.vars.Nodup`, `IsThreeDeg`, `IsStraightLinePlanar`, positive binary clauses, and
model count modulo `2 ^ r`.
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity PaperLib.SimpleGraph
  Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Negative-Literal Occurrences and `eqToMonotone` Compiler -/

/-- Negative literal positions `(clauseIdx, posInClause)` of `clauses`. -/
@[expose]
def eqNegOccs (clauses : CNF ℕ) : List (ℕ × ℕ) :=
  (eqClauseOccs clauses).filter fun p ↦ !((clauses.getD p.1 []).getD p.2 (0, true)).2

theorem nodup_eqNegOccs (clauses : CNF ℕ) : (eqNegOccs clauses).Nodup :=
  (nodup_eqClauseOccs clauses).filter _

theorem mem_eqNegOccs_iff (clauses : CNF ℕ) (p : ℕ × ℕ) :
    p ∈ eqNegOccs clauses ↔
      ∃ (hj : p.1 < clauses.length) (hi : p.2 < clauses[p.1].length),
        (clauses[p.1][p.2]).2 = false := by
  simp only [eqNegOccs, List.mem_filter, mem_eqClauseOccs_iff, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hj, hi⟩, hpol⟩
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi] at hpol
    exact ⟨hj, hi, hpol⟩
  · rintro ⟨hj, hi, hpol⟩
    refine ⟨⟨hj, hi⟩, ?_⟩
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]
    exact hpol

/-- **Stage 3 (`eqToMonotone r E`)**: replaces each negative literal occurrence `e < L` by a fresh
positive output `u_out(e)` and an `r`-rung degree-`≤ 3` positive NOT-ladder modulo `2 ^ r`. -/
@[expose]
def eqToMonotone (r : ℕ) (E : EqCNF) : EqCNF :=
  let n := E.numVars
  let m := E.clauses.length
  let negs := eqNegOccs E.clauses
  let L := negs.length
  let uOut (e : ℕ) : ℕ := n + 3 * e
  let xZero (e : ℕ) : ℕ := n + 3 * e + 1
  let uZero (e : ℕ) : ℕ := n + 3 * e + 2
  let rungBase (e t : ℕ) : ℕ := n + 3 * L + 4 * (e * r + t)
  let xRung (e t : ℕ) : ℕ := rungBase e t
  let wZero (e t : ℕ) : ℕ := rungBase e t + 1
  let wOne (e t : ℕ) : ℕ := rungBase e t + 2
  let uRung (e t : ℕ) : ℕ := rungBase e t + 3
  let mainClauses : CNF ℕ :=
    (List.range m).map fun j ↦
      let c := E.clauses.getD j []
      (List.range c.length).map fun i ↦
        let lit := c.getD i (0, true)
        if lit.2 then (lit.1, true) else (uOut (negs.idxOf (j, i)), true)
  let baseClauses : CNF ℕ :=
    (List.range L).map fun e ↦ [(xZero e, true), (uZero e, true)]
  let rungClauses : CNF ℕ :=
    (List.range L).flatMap fun e ↦
      (List.range r).flatMap fun t ↦
        [[(xRung e t, true), (wZero e t, true)], [(wOne e t, true), (uRung e t, true)]]
  let baseEqs : List (ℕ × ℕ) :=
    (List.range L).flatMap fun e ↦
      let ji := negs.getD e (0, 0)
      let xOrig := ((E.clauses.getD ji.1 []).getD ji.2 (0, false)).1
      [(xOrig, xZero e), (uZero e, uOut e)]
  let rungEqs : List (ℕ × ℕ) :=
    (List.range L).flatMap fun e ↦
      (List.range r).flatMap fun t ↦
        [(if decide (t = 0) then xZero e else xRung e (t - 1), xRung e t),
         (wZero e t, wOne e t),
         (uRung e t, if decide (t = 0) then uZero e else uRung e (t - 1))]
  ⟨n + 3 * L + 4 * (L * r), mainClauses ++ baseClauses ++ rungClauses,
   E.eqs ++ baseEqs ++ rungEqs⟩

theorem eqToMonotone_numVars (r : ℕ) (E : EqCNF) :
    (eqToMonotone r E).numVars =
      E.numVars + 3 * (eqNegOccs E.clauses).length + 4 * ((eqNegOccs E.clauses).length * r) := rfl

theorem eqToMonotone_clauses (r : ℕ) (E : EqCNF) :
    (eqToMonotone r E).clauses =
      let n := E.numVars; let negs := eqNegOccs E.clauses; let L := negs.length
      ((List.range E.clauses.length).map fun j ↦ let c := E.clauses.getD j []
        (List.range c.length).map fun i ↦ let lit := c.getD i (0, true)
          if lit.2 then (lit.1, true) else (n + 3 * negs.idxOf (j, i), true)) ++
      ((List.range L).map fun e ↦ [(n + 3 * e + 1, true), (n + 3 * e + 2, true)]) ++
      ((List.range L).flatMap fun e ↦ (List.range r).flatMap fun t ↦
        [[(n + 3 * L + 4 * (e * r + t), true), (n + 3 * L + 4 * (e * r + t) + 1, true)],
         [(n + 3 * L + 4 * (e * r + t) + 2, true), (n + 3 * L + 4 * (e * r + t) + 3, true)]]) :=
  rfl

theorem eqToMonotone_eqs (r : ℕ) (E : EqCNF) :
    (eqToMonotone r E).eqs =
      let n := E.numVars; let negs := eqNegOccs E.clauses; let L := negs.length
      E.eqs ++
      ((List.range L).flatMap fun e ↦ let ji := negs.getD e (0, 0)
        [(((E.clauses.getD ji.1 []).getD ji.2 (0, false)).1, n + 3 * e + 1),
         (n + 3 * e + 2, n + 3 * e)]) ++
      ((List.range L).flatMap fun e ↦ (List.range r).flatMap fun t ↦
        [(if decide (t = 0) then n + 3 * e + 1 else n + 3 * L + 4 * (e * r + (t - 1)),
          n + 3 * L + 4 * (e * r + t)),
         (n + 3 * L + 4 * (e * r + t) + 1, n + 3 * L + 4 * (e * r + t) + 2),
         (n + 3 * L + 4 * (e * r + t) + 3,
          if decide (t = 0) then n + 3 * e + 2 else n + 3 * L + 4 * (e * r + (t - 1)) + 3)]) :=
  rfl

theorem computableInPolyTime_eqToMonotone_pair :
    ComputableInPolyTime (fun p : ℕ × EqCNF ↦ eqToMonotone p.1 p.2)
      (encPair encUnary encEqCNF) encEqCNF := by
  let rOf (p : ℕ × EqCNF) : ℕ := p.1
  let nOf (p : ℕ × EqCNF) : ℕ := p.2.numVars
  let csOf (p : ℕ × EqCNF) : CNF ℕ := p.2.clauses
  let mOf (p : ℕ × EqCNF) : ℕ := (csOf p).length
  let occsOf (p : ℕ × EqCNF) : List (ℕ × ℕ) := eqClauseOccs (csOf p)
  let negsOf (p : ℕ × EqCNF) : List (ℕ × ℕ) := eqNegOccs (csOf p)
  let LOf (p : ℕ × EqCNF) : ℕ := (negsOf p).length
  have hr := ComputableInPolyTime.fst encUnary encEqCNF
  have hE := ComputableInPolyTime.snd encUnary encEqCNF
  have hn := computableInPolyTime_eqCNF_numVars.comp hE
  have hcs := computableInPolyTime_eqCNF_clauses.comp hE
  have heqs0 := computableInPolyTime_eqCNF_eqs.comp hE
  have hm := CNF.computableInPolyTime_length hcs
  have hoccs : ComputableInPolyTime occsOf (encPair encUnary encEqCNF)
      (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hm) ?_
    have hq1 := ComputableInPolyTime.fst (encPair encUnary encEqCNF) encUnary
    have hj := ComputableInPolyTime.snd (encPair encUnary encEqCNF) encUnary
    have hc := ComputableInPolyTime.listGetDWithInput (hcs.comp hq1) hj []
    have hlenC := (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hc
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hlenC) ?_
    have hs1 := ComputableInPolyTime.fst (encPair (encPair encUnary encEqCNF) encUnary) encUnary
    have hi := ComputableInPolyTime.snd (encPair (encPair encUnary encEqCNF) encUnary) encUnary
    exact (ComputableInPolyTime.unary_to_binary.comp (hj.comp hs1)).prod
      (ComputableInPolyTime.unary_to_binary.comp hi)
  have hgetLitPair : ∀ {α : Type} {encA : α ↪ List Bool}
      (fcs : α → CNF ℕ) (fji : α → ℕ × ℕ),
      ComputableInPolyTime fcs encA encCNF →
      ComputableInPolyTime fji encA (encPair encNat encNat) →
      (dflt : Literal ℕ) →
      ComputableInPolyTime (fun a ↦ ((fcs a).getD (fji a).1 []).getD (fji a).2 dflt)
        encA (encPair encNat encBool) := by
    intro α encA fcs fji hfcs hfji dflt
    have hlenCs := CNF.computableInPolyTime_length hfcs
    have hjB := (ComputableInPolyTime.fst encNat encNat).comp hfji
    have hiB := (ComputableInPolyTime.snd encNat encNat).comp hfji
    have hjU := ComputableInPolyTime.binary_min_unary' hlenCs hjB
    have hcMin := ComputableInPolyTime.listGetDWithInput hfcs hjU []
    have hjLt := ComputableInPolyTime.binary_lt' hjB
      (ComputableInPolyTime.unary_to_binary.comp hlenCs)
    have hc : ComputableInPolyTime (fun a ↦ (fcs a).getD (fji a).1 []) encA (encClause encNat) :=
      (hjLt.ite hcMin (ComputableInPolyTime.const [])).of_enc_eq fun a ↦ by
        dsimp only [Function.comp_apply]
        by_cases hlt : (fji a).1 < (fcs a).length
        · simp [hlt, Nat.min_eq_right (le_of_lt hlt)]
        · simp [hlt]
    have hlenC := (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hc
    have hiU := ComputableInPolyTime.binary_min_unary' hlenC hiB
    have hlMin := ComputableInPolyTime.listGetDWithInput hc hiU dflt
    have hiLt := ComputableInPolyTime.binary_lt' hiB
      (ComputableInPolyTime.unary_to_binary.comp hlenC)
    exact (hiLt.ite hlMin (ComputableInPolyTime.const dflt)).of_enc_eq fun a ↦ by
      congr 1; dsimp only [Function.comp_apply]
      by_cases hlt : (fji a).2 < ((fcs a).getD (fji a).1 []).length
      · simp only [decide_eq_true hlt, ↓reduceIte, Nat.min_eq_right (le_of_lt hlt)]
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte,
          List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
  have hnegs : ComputableInPolyTime negsOf (encPair encUnary encEqCNF)
      (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput hoccs ?_
    have hlit := hgetLitPair
      (fun q : (ℕ × EqCNF) × (ℕ × ℕ) ↦ csOf q.1)
      (fun q ↦ q.2)
      (hcs.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _) (0, true)
    exact (ComputableInPolyTime.of_finite (encOut := encBool) Bool.not).comp
      ((ComputableInPolyTime.snd encNat encBool).comp hlit)
  have hL := (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hnegs
  have h3L := computableInPolyTime_unary_mul (ComputableInPolyTime.const 3) hL
  have hLr := computableInPolyTime_unary_mul hL hr
  have h4Lr := computableInPolyTime_unary_mul (ComputableInPolyTime.const 4) hLr
  have hn3L := ComputableInPolyTime.unary_add' hn h3L
  have hN' := ComputableInPolyTime.unary_add' hn3L h4Lr
  have hposCl : ComputableInPolyTime
      (fun q : ℕ × ℕ ↦ ([(q.1, true), (q.2, true)] : Clause ℕ))
      (encPair encNat encNat) (encClause encNat) := by fun_prop
  have htwoClList : ComputableInPolyTime
      (fun q : Clause ℕ × Clause ℕ ↦ ([q.1, q.2] : CNF ℕ))
      (encPair (encClause encNat) (encClause encNat)) encCNF := by fun_prop
  have hthreeEqList : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) ↦ ([q.1, q.2.1, q.2.2] : List (ℕ × ℕ)))
      (encPair (encPair encNat encNat) (encPair (encPair encNat encNat) (encPair encNat encNat)))
      (encList (encPair encNat encNat)) := by fun_prop
  have htwoEqList : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦ ([q.1, q.2] : List (ℕ × ℕ)))
      (encPair (encPair encNat encNat) (encPair encNat encNat))
      (encList (encPair encNat encNat)) := by fun_prop
  have hmainCl : ComputableInPolyTime
      (fun p : ℕ × EqCNF ↦
        (List.range (mOf p)).map fun j ↦
          let c := (csOf p).getD j []
          (List.range c.length).map fun i ↦
            let lit := c.getD i (0, true)
            if lit.2 then (lit.1, true) else (nOf p + 3 * (negsOf p).idxOf (j, i), true))
      (encPair encUnary encEqCNF) encCNF := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hm) ?_
    have hq1 := ComputableInPolyTime.fst (encPair encUnary encEqCNF) encUnary
    have hj := ComputableInPolyTime.snd (encPair encUnary encEqCNF) encUnary
    have hc := ComputableInPolyTime.listGetDWithInput (hcs.comp hq1) hj []
    have hlenC := (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hc
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hlenC) ?_
    have hs1 := ComputableInPolyTime.fst (encPair (encPair encUnary encEqCNF) encUnary) encUnary
    have hi := ComputableInPolyTime.snd (encPair (encPair encUnary encEqCNF) encUnary) encUnary
    have hlit := ComputableInPolyTime.listGetDWithInput (hc.comp hs1) hi ((0, true) : Literal ℕ)
    have hjiB := (ComputableInPolyTime.unary_to_binary.comp (hj.comp hs1)).prod
      (ComputableInPolyTime.unary_to_binary.comp hi)
    have hidxU := ComputableInPolyTime.idxOfWithInput ((hnegs.comp hq1).comp hs1) hjiB
    have huOutB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' ((hn.comp hq1).comp hs1)
        (computableInPolyTime_unary_mul (ComputableInPolyTime.const 3) hidxU))
    have hvB := ((ComputableInPolyTime.snd encNat encBool).comp hlit).ite
      ((ComputableInPolyTime.fst encNat encBool).comp hlit) huOutB
    exact (hvB.prod (ComputableInPolyTime.const (encOut := encBool) true)).of_enc_eq fun s ↦ by
      congr 1; dsimp only [Function.comp_apply, csOf, nOf]
      by_cases h : (((s.1.1.2.clauses.getD s.1.2 []).getD s.2 (0, true)).2) = true <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte]
  have hbaseCl : ComputableInPolyTime
      (fun p : ℕ × EqCNF ↦
        (List.range (LOf p)).map fun e ↦
          ([(nOf p + 3 * e + 1, true), (nOf p + 3 * e + 2, true)] : Clause ℕ))
      (encPair encUnary encEqCNF) encCNF := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hL) ?_
    have hp1 := ComputableInPolyTime.fst (encPair encUnary encEqCNF) encUnary
    have he := ComputableInPolyTime.snd (encPair encUnary encEqCNF) encUnary
    have hbase := ComputableInPolyTime.unary_add' (hn.comp hp1)
      (computableInPolyTime_unary_mul (ComputableInPolyTime.const 3) he)
    have hx0 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hbase (ComputableInPolyTime.const 1))
    have hu0 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hbase (ComputableInPolyTime.const 2))
    exact (hposCl.comp (hx0.prod hu0)).of_enc_eq fun _ ↦ rfl
  have hrungCl : ComputableInPolyTime
      (fun p : ℕ × EqCNF ↦
        (List.range (LOf p)).flatMap fun e ↦
          (List.range (rOf p)).flatMap fun t ↦
            let rb := nOf p + 3 * LOf p + 4 * (e * rOf p + t)
            ([[(rb, true), (rb + 1, true)], [(rb + 2, true), (rb + 3, true)]] : CNF ℕ))
      (encPair encUnary encEqCNF) encCNF := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hL) ?_
    have hq1 := ComputableInPolyTime.fst (encPair encUnary encEqCNF) encUnary
    have he := ComputableInPolyTime.snd (encPair encUnary encEqCNF) encUnary
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp (hr.comp hq1)) ?_
    have hs1 := ComputableInPolyTime.fst (encPair (encPair encUnary encEqCNF) encUnary) encUnary
    have ht := ComputableInPolyTime.snd (encPair (encPair encUnary encEqCNF) encUnary) encUnary
    have hert := ComputableInPolyTime.unary_add'
      (computableInPolyTime_unary_mul (he.comp hs1) ((hr.comp hq1).comp hs1)) ht
    have hrbU := ComputableInPolyTime.unary_add' ((hn3L.comp hq1).comp hs1)
      (computableInPolyTime_unary_mul (ComputableInPolyTime.const 4) hert)
    have hrbB := ComputableInPolyTime.unary_to_binary.comp hrbU
    have hrb1 := ComputableInPolyTime.binary_add' hrbB (ComputableInPolyTime.const 1)
    have hrb2 := ComputableInPolyTime.binary_add' hrbB (ComputableInPolyTime.const 2)
    have hrb3 := ComputableInPolyTime.binary_add' hrbB (ComputableInPolyTime.const 3)
    exact (htwoClList.comp ((hposCl.comp (hrbB.prod hrb1)).prod
      (hposCl.comp (hrb2.prod hrb3)))).of_enc_eq fun _ ↦ rfl
  have hbaseEqs : ComputableInPolyTime
      (fun p : ℕ × EqCNF ↦
        (List.range (LOf p)).flatMap fun e ↦
          let ji := (negsOf p).getD e (0, 0)
          let xOrig := (((csOf p).getD ji.1 []).getD ji.2 (0, false)).1
          [(xOrig, nOf p + 3 * e + 1), (nOf p + 3 * e + 2, nOf p + 3 * e)])
      (encPair encUnary encEqCNF) (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hL) ?_
    have hp1 := ComputableInPolyTime.fst (encPair encUnary encEqCNF) encUnary
    have he := ComputableInPolyTime.snd (encPair encUnary encEqCNF) encUnary
    have hji := ComputableInPolyTime.listGetDWithInput (hnegs.comp hp1) he ((0, 0) : ℕ × ℕ)
    have hlit := hgetLitPair (fun s : (ℕ × EqCNF) × ℕ ↦ csOf s.1)
      (fun s ↦ (negsOf s.1).getD s.2 (0, 0)) (hcs.comp hp1) hji (0, false)
    have hxOrig := (ComputableInPolyTime.fst encNat encBool).comp hlit
    have hbaseB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (hn.comp hp1)
        (computableInPolyTime_unary_mul (ComputableInPolyTime.const 3) he))
    have hx0 := ComputableInPolyTime.binary_add' hbaseB (ComputableInPolyTime.const 1)
    have hu0 := ComputableInPolyTime.binary_add' hbaseB (ComputableInPolyTime.const 2)
    exact (htwoEqList.comp ((hxOrig.prod hx0).prod (hu0.prod hbaseB))).of_enc_eq fun _ ↦ rfl
  have hrungEqs : ComputableInPolyTime
      (fun p : ℕ × EqCNF ↦
        (List.range (LOf p)).flatMap fun e ↦
          (List.range (rOf p)).flatMap fun t ↦
            let rb := nOf p + 3 * LOf p + 4 * (e * rOf p + t)
            let rbPrev := nOf p + 3 * LOf p + 4 * (e * rOf p + (t - 1))
            [(if decide (t = 0) then nOf p + 3 * e + 1 else rbPrev, rb),
             (rb + 1, rb + 2),
             (rb + 3, if decide (t = 0) then nOf p + 3 * e + 2 else rbPrev + 3)])
      (encPair encUnary encEqCNF) (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hL) ?_
    have hq1 := ComputableInPolyTime.fst (encPair encUnary encEqCNF) encUnary
    have he := ComputableInPolyTime.snd (encPair encUnary encEqCNF) encUnary
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp (hr.comp hq1)) ?_
    have hs1 := ComputableInPolyTime.fst (encPair (encPair encUnary encEqCNF) encUnary) encUnary
    have ht := ComputableInPolyTime.snd (encPair (encPair encUnary encEqCNF) encUnary) encUnary
    have ht0 : ComputableInPolyTime
        (fun s : ((ℕ × EqCNF) × ℕ) × ℕ ↦ decide (s.2 = 0))
        (encPair (encPair (encPair encUnary encEqCNF) encUnary) encUnary) encBool :=
      (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp ht)
        (ComputableInPolyTime.const 1)).of_enc_eq fun ⟨_, t'⟩ ↦ by rcases t' with _ | _ <;> rfl
    have her := computableInPolyTime_unary_mul (he.comp hs1) ((hr.comp hq1).comp hs1)
    have hrbB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' ((hn3L.comp hq1).comp hs1)
        (computableInPolyTime_unary_mul (ComputableInPolyTime.const 4)
          (ComputableInPolyTime.unary_add' her ht)))
    have hrbPrevB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' ((hn3L.comp hq1).comp hs1)
        (computableInPolyTime_unary_mul (ComputableInPolyTime.const 4)
          (ComputableInPolyTime.unary_add' her
            (ComputableInPolyTime.unary_sub' ht (ComputableInPolyTime.const 1)))))
    have hbaseB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' ((hn.comp hq1).comp hs1)
        (computableInPolyTime_unary_mul (ComputableInPolyTime.const 3) (he.comp hs1)))
    have hx0 := ComputableInPolyTime.binary_add' hbaseB (ComputableInPolyTime.const 1)
    have hu0 := ComputableInPolyTime.binary_add' hbaseB (ComputableInPolyTime.const 2)
    have hp1 := (ht0.ite hx0 hrbPrevB).prod hrbB
    have hp2 := (ComputableInPolyTime.binary_add' hrbB (ComputableInPolyTime.const 1)).prod
      (ComputableInPolyTime.binary_add' hrbB (ComputableInPolyTime.const 2))
    have hp3 := (ComputableInPolyTime.binary_add' hrbB (ComputableInPolyTime.const 3)).prod
      (ht0.ite hu0 (ComputableInPolyTime.binary_add' hrbPrevB (ComputableInPolyTime.const 3)))
    exact (hthreeEqList.comp (hp1.prod (hp2.prod hp3))).of_enc_eq fun _ ↦ rfl
  have hallCl := (ComputableInPolyTime.listAppend (encClause encNat)).comp
    (((ComputableInPolyTime.listAppend (encClause encNat)).comp (hmainCl.prod hbaseCl)).prod
      hrungCl)
  have hallEqs := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
    (((ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
      (heqs0.prod hbaseEqs)).prod hrungEqs)
  exact (computableInPolyTime_eqCNF_mk hN' hallCl hallEqs).of_enc_eq fun _ ↦ rfl

/-! ### 2. Structural Invariants of `eqToMonotone` -/

theorem flatMap_pair_len {α β : Type*} (l : List α) (f g : α → β) :
    (l.flatMap fun a ↦ [f a, g a]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      List.length_cons, ih]; omega

theorem flatMap_triple_len {α β : Type*} (l : List α) (f g h : α → β) :
    (l.flatMap fun a ↦ [f a, g a, h a]).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      List.length_cons, ih]; omega

theorem flatMap_pair_getElem {α β : Type*} (l : List α) (f g : α → β)
    (k : ℕ) (hk : k < 2 * l.length) :
    (l.flatMap fun a ↦ [f a, g a])[k]'(by rw [flatMap_pair_len]; exact hk) =
      if k % 2 = 0 then f (l[k / 2]'(by omega)) else g (l[k / 2]'(by omega)) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a tl ih =>
    rcases k with _ | _ | k'
    · simp
    · simp
    · have hk' : k' < 2 * tl.length := by simp at hk; omega
      have hd : (k' + 2) / 2 = k' / 2 + 1 := by omega
      have hm : (k' + 2) % 2 = k' % 2 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ,
        ih k' hk', hd, hm]

theorem flatMap_triple_getElem {α β : Type*} (l : List α) (f g h : α → β)
    (k : ℕ) (hk : k < 3 * l.length) :
    (l.flatMap fun a ↦ [f a, g a, h a])[k]'(by rw [flatMap_triple_len]; exact hk) =
      if k % 3 = 0 then f (l[k / 3]'(by omega))
      else if k % 3 = 1 then g (l[k / 3]'(by omega))
      else h (l[k / 3]'(by omega)) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a tl ih =>
    rcases k with _ | _ | _ | k'
    · simp
    · simp
    · simp
    · have hk' : k' < 3 * tl.length := by simp at hk; omega
      have hd : (k' + 3) / 3 = k' / 3 + 1 := by omega
      have hm : (k' + 3) % 3 = k' % 3 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ,
        ih k' hk', hd, hm]

theorem eqToMonotone_wellFormed (r : ℕ) {E : EqCNF} (hwf : E.WellFormed) :
    (eqToMonotone r E).WellFormed := by
  let n := E.numVars
  let m := E.clauses.length
  let negs := eqNegOccs E.clauses
  let L := negs.length
  let N' := n + 3 * L + 4 * (L * r)
  refine ⟨fun v hv ↦ ?_, fun p hp ↦ ?_⟩
  · dsimp only [eqToMonotone] at hv
    simp only [List.append_assoc, cnf_vars_append_eq, List.mem_append] at hv
    rcases hv with hmain | hbase | hrung
    · obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hmain
      obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hc
      have hj : j < m := List.mem_range.mp hjR
      rw [List.getD_eq_getElem _ _ hj] at hb
      obtain ⟨i, hiR, heq⟩ := List.mem_map.mp hb
      have hi : i < E.clauses[j].length := List.mem_range.mp hiR
      rw [List.getD_eq_getElem _ _ hi] at heq
      by_cases hpol : (E.clauses[j][i]).2 = true
      · simp only [hpol, ↓reduceIte, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, _⟩
        have hlt := hwf.1 (E.clauses[j][i]).1
          (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, _, List.getElem_mem hi⟩)
        change _ < N'; dsimp only [N', n, L, negs]; omega
      · have hpf : (E.clauses[j][i]).2 = false := Bool.eq_false_iff.mpr hpol
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, _⟩
        have hmem_neg : (j, i) ∈ negs := (mem_eqNegOccs_iff E.clauses (j, i)).mpr ⟨hj, hi, hpf⟩
        have hidx_lt : (eqNegOccs E.clauses).idxOf (j, i) < (eqNegOccs E.clauses).length :=
          List.idxOf_lt_length_of_mem hmem_neg
        change _ < N'; dsimp only [N', n, L, negs]; omega
    · obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hbase
      obtain ⟨e, heR, rfl⟩ := List.mem_map.mp hc
      have he : e < (eqNegOccs E.clauses).length := List.mem_range.mp heR
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (change _ < N'; dsimp only [N', n, L, negs]; omega)
    · obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hrung
      obtain ⟨e, heR, hc1⟩ := List.mem_flatMap.mp hc
      obtain ⟨t, htR, hc2⟩ := List.mem_flatMap.mp hc1
      have he : e < (eqNegOccs E.clauses).length := List.mem_range.mp heR
      have ht : t < r := List.mem_range.mp htR
      have hert : e * r + t < (eqNegOccs E.clauses).length * r := by
        have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt he); nlinarith
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
      rcases hc2 with rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb;
         rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
           (change _ < N'; dsimp only [N', n, L, negs]; omega))
  · dsimp only [eqToMonotone] at hp
    simp only [List.append_assoc, List.mem_append] at hp
    rcases hp with hp0 | hbase | hrung
    · obtain ⟨h1, h2, hne⟩ := hwf.2 p hp0
      exact ⟨by change _ < N'; dsimp only [N', n, L, negs]; omega,
             by change _ < N'; dsimp only [N', n, L, negs]; omega, hne⟩
    · obtain ⟨e, heR, hp1⟩ := List.mem_flatMap.mp hbase
      have he : e < L := List.mem_range.mp heR
      have he' : e < (eqNegOccs E.clauses).length := he
      obtain ⟨hj, hi, _⟩ := (mem_eqNegOccs_iff E.clauses negs[e]).mp (List.getElem_mem he)
      rw [List.getD_eq_getElem _ _ he, List.getD_eq_getElem _ _ hj,
        List.getD_eq_getElem _ _ hi] at hp1
      have hx_lt := hwf.1 (E.clauses[negs[e].1][negs[e].2]).1
        (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, _, List.getElem_mem hi⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1
      rcases hp1 with rfl | rfl <;>
        exact ⟨by change _ < N'; dsimp only [N', n, L, negs] at hx_lt ⊢; omega,
               by change _ < N'; dsimp only [N', n, L, negs]; omega, by omega⟩
    · obtain ⟨e, heR, hp1⟩ := List.mem_flatMap.mp hrung
      obtain ⟨t, htR, hp2⟩ := List.mem_flatMap.mp hp1
      have he : e < (eqNegOccs E.clauses).length := List.mem_range.mp heR
      have ht : t < r := List.mem_range.mp htR
      have hert : e * r + t < (eqNegOccs E.clauses).length * r := by
        have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt he); nlinarith
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp2
      rcases hp2 with rfl | rfl | rfl
      · by_cases ht0 : t = 0 <;> simp only [ht0, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte] <;>
          exact ⟨by change _ < N'; dsimp only [N', n, L, negs]; omega,
                 by change _ < N'; dsimp only [N', n, L, negs]; omega, by omega⟩
      · exact ⟨by change _ < N'; dsimp only [N', n, L, negs]; omega,
               by change _ < N'; dsimp only [N', n, L, negs]; omega, by omega⟩
      · by_cases ht0 : t = 0 <;> simp only [ht0, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte] <;>
          exact ⟨by change _ < N'; dsimp only [N', n, L, negs]; omega,
                 by change _ < N'; dsimp only [N', n, L, negs]; omega, by omega⟩

theorem eqToMonotone_clauses_posTwo (r : ℕ) {E : EqCNF} (hwf : E.WellFormed)
    (htwo : ∀ c ∈ E.clauses,
      ∃ h : c.length = 2, (c[0]'(by omega)).1 ≠ (c[1]'(by omega)).1) :
    ∀ c ∈ (eqToMonotone r E).clauses,
      ∃ h : c.length = 2,
        (c[0]'(by omega)).1 ≠ (c[1]'(by omega)).1 ∧
        (c[0]'(by omega)).2 = true ∧ (c[1]'(by omega)).2 = true := by
  let n := E.numVars
  let negs := eqNegOccs E.clauses
  intro c hc
  dsimp only [eqToMonotone] at hc
  simp only [List.append_assoc, List.mem_append] at hc
  rcases hc with hmain | hbase | hrung
  · obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hmain
    have hj : j < E.clauses.length := List.mem_range.mp hjR
    obtain ⟨hcl2, hne01⟩ := htwo E.clauses[j] (List.getElem_mem hj)
    have hcl_len : ((List.range (E.clauses.getD j []).length).map fun i ↦
        let lit := (E.clauses.getD j []).getD i (0, true)
        if lit.2 then (lit.1, true) else (n + 3 * negs.idxOf (j, i), true)).length = 2 := by
      rw [List.length_map, List.length_range, List.getD_eq_getElem _ _ hj, hcl2]
    refine ⟨hcl_len, ?_, ?_, ?_⟩
    · have hv0_lt := hwf.1 (E.clauses[j][0]'(by omega)).1 (CNF.mem_vars.mpr
        ⟨_, List.getElem_mem hj, _, List.getElem_mem (by omega : 0 < E.clauses[j].length)⟩)
      have hv1_lt := hwf.1 (E.clauses[j][1]'(by omega)).1 (CNF.mem_vars.mpr
        ⟨_, List.getElem_mem hj, _, List.getElem_mem (by omega : 1 < E.clauses[j].length)⟩)
      simp only [List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ hj,
        List.getD_eq_getElem _ _ (by omega : 0 < E.clauses[j].length),
        List.getD_eq_getElem _ _ (by omega : 1 < E.clauses[j].length)]
      by_cases hp0 : (E.clauses[j][0]'(by omega)).2 = true <;>
        by_cases hp1 : (E.clauses[j][1]'(by omega)).2 = true <;>
        simp only [hp0, hp1, Bool.false_eq_true, ↓reduceIte]
      · exact hne01
      · omega
      · omega
      · have hm0 : (j, 0) ∈ negs := (mem_eqNegOccs_iff E.clauses (j, 0)).mpr
          ⟨hj, by simp [hcl2], Bool.eq_false_iff.mpr hp0⟩
        have hm1 : (j, 1) ∈ negs := (mem_eqNegOccs_iff E.clauses (j, 1)).mpr
          ⟨hj, by simp [hcl2], Bool.eq_false_iff.mpr hp1⟩
        intro heq
        have hidx : negs.idxOf (j, 0) = negs.idxOf (j, 1) := by dsimp only [n, negs] at heq ⊢; omega
        have hp_eq : (j, 0) = (j, 1) := by
          rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hm0),
            ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hm1)]
          simp [hidx]
        cases hp_eq
    · simp only [List.getElem_map, List.getElem_range]
      split_ifs <;> rfl
    · simp only [List.getElem_map, List.getElem_range]
      split_ifs <;> rfl
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hbase
    exact ⟨rfl, by simp only [List.getElem_cons_zero, List.getElem_cons_succ]; omega, rfl, rfl⟩
  · obtain ⟨e, _, hc1⟩ := List.mem_flatMap.mp hrung
    obtain ⟨t, _, hc2⟩ := List.mem_flatMap.mp hc1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
    rcases hc2 with rfl | rfl <;>
      exact ⟨rfl, by simp only [List.getElem_cons_zero, List.getElem_cons_succ]; omega, rfl, rfl⟩

theorem eqToMonotone_clauses_vars_nodup (r : ℕ) {E : EqCNF} (hwf : E.WellFormed)
    (hnd : E.clauses.vars.Nodup) :
    (eqToMonotone r E).clauses.vars.Nodup := by
  let n := E.numVars
  let m := E.clauses.length
  let occs := eqClauseOccs E.clauses
  let negs := eqNegOccs E.clauses
  let L := negs.length
  dsimp only [eqToMonotone]
  -- Partition variable ranges cleanly: mainClauses `< n + 3*L` (`% 3 = 0` when `≥ n`),
  -- baseClauses `< n + 3*L` (`% 3 ∈ {1, 2}`), rungClauses `≥ n + 3*L`.
  have hmain_eq : CNF.vars ((List.range m).map fun j ↦
      let c := E.clauses.getD j []
      (List.range c.length).map fun i ↦
        let lit := c.getD i (0, true)
        if lit.2 then (lit.1, true) else (n + 3 * negs.idxOf (j, i), true)) =
      occs.map fun p ↦
        let lit := (E.clauses.getD p.1 []).getD p.2 (0, true)
        if lit.2 then lit.1 else n + 3 * negs.idxOf p := by
    dsimp only [occs]; rw [eqClauseOccs_eq_flatMap]
    have hgen : ∀ k ≤ m,
        CNF.vars ((List.range k).map fun j ↦
          let c := E.clauses.getD j []
          (List.range c.length).map fun i ↦
            let lit := c.getD i (0, true)
            if lit.2 then (lit.1, true) else (n + 3 * negs.idxOf (j, i), true)) =
        ((List.range k).flatMap fun j ↦
          (List.range (E.clauses.getD j []).length).map fun i ↦ (j, i)).map fun p ↦
          let lit := (E.clauses.getD p.1 []).getD p.2 (0, true)
          if lit.2 then lit.1 else n + 3 * negs.idxOf p := by
      intro k; induction k with
      | zero => simp [CNF.vars]
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, cnf_vars_append_eq, List.flatMap_append,
          List.map_append, ih (Nat.le_of_succ_le hk)]
        congr 1
        simp only [CNF.vars, List.map_singleton, List.flatten_singleton, List.flatMap_singleton,
          List.map_map]
        refine List.map_congr_left fun i _ ↦ ?_
        dsimp only [Function.comp_apply]
        split_ifs <;> rfl
    exact hgen m le_rfl
  have hmain_nd : (CNF.vars ((List.range m).map fun j ↦
      let c := E.clauses.getD j []
      (List.range c.length).map fun i ↦
        let lit := c.getD i (0, true)
        if lit.2 then (lit.1, true) else (n + 3 * negs.idxOf (j, i), true))).Nodup := by
    rw [hmain_eq, List.nodup_map_iff_inj_on (nodup_eqClauseOccs E.clauses)]
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hj₁, hi₁⟩ := (mem_eqClauseOccs_iff E.clauses p₁).mp hp₁
    obtain ⟨hj₂, hi₂⟩ := (mem_eqClauseOccs_iff E.clauses p₂).mp hp₂
    dsimp only at heq
    rw [List.getD_eq_getElem _ _ hj₁, List.getD_eq_getElem _ _ hi₁,
      List.getD_eq_getElem _ _ hj₂, List.getD_eq_getElem _ _ hi₂] at heq
    have hv1 := hwf.1 (E.clauses[p₁.1][p₁.2]).1
      (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj₁, _, List.getElem_mem hi₁⟩)
    have hv2 := hwf.1 (E.clauses[p₂.1][p₂.2]).1
      (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj₂, _, List.getElem_mem hi₂⟩)
    by_cases b1 : (E.clauses[p₁.1][p₁.2]).2 = true <;>
      by_cases b2 : (E.clauses[p₂.1][p₂.2]).2 = true <;>
      simp only [b1, b2, Bool.false_eq_true, ↓reduceIte] at heq
    · have hvars_eq := map_eqClauseOccs_vars E.clauses
      rw [← hvars_eq] at hnd
      exact (List.nodup_map_iff_inj_on (nodup_eqClauseOccs E.clauses)).mp hnd p₁ hp₁ p₂ hp₂ (by
        rw [List.getD_eq_getElem _ _ hj₁, List.getD_eq_getElem _ _ hi₁,
          List.getD_eq_getElem _ _ hj₂, List.getD_eq_getElem _ _ hi₂]
        exact heq)
    · dsimp only [n] at heq; omega
    · dsimp only [n] at heq; omega
    · have hm1 : p₁ ∈ negs := (mem_eqNegOccs_iff E.clauses p₁).mpr
        ⟨hj₁, hi₁, Bool.eq_false_iff.mpr b1⟩
      have hm2 : p₂ ∈ negs := (mem_eqNegOccs_iff E.clauses p₂).mpr
        ⟨hj₂, hi₂, Bool.eq_false_iff.mpr b2⟩
      have hidx : negs.idxOf p₁ = negs.idxOf p₂ := by dsimp only [n, negs] at heq ⊢; omega
      rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hm1),
        ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hm2)]
      simp [hidx]
  have hbase_nd : (CNF.vars ((List.range L).map fun e ↦
      ([(n + 3 * e + 1, true), (n + 3 * e + 2, true)] : Clause ℕ))).Nodup := by
    have hgen : ∀ k : ℕ, (CNF.vars ((List.range k).map fun e ↦
        ([(n + 3 * e + 1, true), (n + 3 * e + 2, true)] : Clause ℕ))).Nodup ∧
        ∀ v ∈ CNF.vars ((List.range k).map fun e ↦
          ([(n + 3 * e + 1, true), (n + 3 * e + 2, true)] : Clause ℕ)),
          n ≤ v ∧ v < n + 3 * k ∧ (v - n) % 3 ≠ 0 := by
      intro k; induction k with
      | zero => simp [CNF.vars]
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, cnf_vars_append_eq]
        have htail : CNF.vars [([(n + 3 * k + 1, true), (n + 3 * k + 2, true)] : Clause ℕ)] =
            [n + 3 * k + 1, n + 3 * k + 2] := rfl
        rw [htail, List.nodup_append]
        refine ⟨⟨ih.1, by simp, fun x hx y hy heq ↦ ?_⟩, fun v hv ↦ ?_⟩
        · subst heq
          have hxk := (ih.2 x hx).2.1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> omega
        · rw [List.mem_append] at hv
          rcases hv with hv1 | hv2
          · obtain ⟨a, b, c⟩ := ih.2 v hv1; exact ⟨a, by omega, c⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
            rcases hv2 with rfl | rfl <;> exact ⟨by omega, by omega, by omega⟩
    exact (hgen L).1
  have hrung_eq : CNF.vars ((List.range L).flatMap fun e ↦
      (List.range r).flatMap fun t ↦
        let rb := n + 3 * L + 4 * (e * r + t)
        ([[(rb, true), (rb + 1, true)], [(rb + 2, true), (rb + 3, true)]] : CNF ℕ)) =
      (List.range (4 * (L * r))).map fun s ↦ n + 3 * L + s := by
    have hflat1 : ((List.range L).flatMap fun e ↦
        (List.range r).flatMap fun t ↦
          let rb := n + 3 * L + 4 * (e * r + t)
          ([[(rb, true), (rb + 1, true)], [(rb + 2, true), (rb + 3, true)]] : CNF ℕ)) =
        (List.range (L * r)).flatMap fun idx ↦
          let rb := n + 3 * L + 4 * idx
          ([[(rb, true), (rb + 1, true)], [(rb + 2, true), (rb + 3, true)]] : CNF ℕ) := by
      have hmap_eq : ∀ e : ℕ,
          ((List.range r).flatMap fun t ↦
            let rb := n + 3 * L + 4 * (e * r + t)
            ([[(rb, true), (rb + 1, true)], [(rb + 2, true), (rb + 3, true)]] : CNF ℕ)) =
          ((List.range r).map fun t ↦ e * r + t).flatMap fun idx ↦
            let rb := n + 3 * L + 4 * idx
            ([[(rb, true), (rb + 1, true)], [(rb + 2, true), (rb + 3, true)]] : CNF ℕ) :=
        fun _ ↦ by rw [List.flatMap_map]
      simp_rw [hmap_eq, ← List.flatMap_assoc]
      congr 1
      by_cases hr0 : r = 0
      · subst hr0; simp
      · refine List.ext_getElem (by simp [List.length_flatMap, List.map_const']) fun idx h1 h2 ↦ ?_
        simp only [List.length_range] at h2
        rw [List.getElem_range, getElem_flatMap_range_range L r _ idx h2]
        have hd := Nat.div_add_mod idx r; have hm_c := mul_comm r (idx / r); omega
    rw [hflat1]
    have hgen : ∀ K : ℕ,
        CNF.vars ((List.range K).flatMap fun idx ↦
          let rb := n + 3 * L + 4 * idx
          ([[(rb, true), (rb + 1, true)], [(rb + 2, true), (rb + 3, true)]] : CNF ℕ)) =
        (List.range (4 * K)).map fun s ↦ n + 3 * L + s := by
      intro K; induction K with
      | zero => simp [CNF.vars]
      | succ K ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, cnf_vars_append_eq, ih]
        have h4 : 4 * (K + 1) = 4 * K + 1 + 1 + 1 + 1 := by omega
        rw [h4, List.range_succ, List.range_succ, List.range_succ, List.range_succ]
        simp only [CNF.vars, List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
          List.map_cons, List.map_nil, List.map_append, List.append_assoc, Nat.add_assoc]
    exact hgen (L * r)
  simp only [List.append_assoc, cnf_vars_append_eq, List.nodup_append]
  have hmain_range : ∀ v ∈ CNF.vars ((List.range m).map fun j ↦
      let c := E.clauses.getD j []
      (List.range c.length).map fun i ↦
        let lit := c.getD i (0, true)
        if lit.2 then (lit.1, true) else (n + 3 * negs.idxOf (j, i), true)),
      v < n ∨ (n ≤ v ∧ v < n + 3 * L ∧ (v - n) % 3 = 0) := by
    rw [hmain_eq]
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    obtain ⟨hj, hi⟩ := (mem_eqClauseOccs_iff E.clauses p).mp hp
    dsimp only
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]
    by_cases hpol : (E.clauses[p.1][p.2]).2 = true
    · rw [ite_eq_left hpol]
      exact Or.inl (hwf.1 _ (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, _, List.getElem_mem hi⟩))
    · rw [ite_eq_right hpol]
      have hm_neg : p ∈ negs := (mem_eqNegOccs_iff E.clauses p).mpr
        ⟨hj, hi, Bool.eq_false_iff.mpr hpol⟩
      have hlt_L := List.idxOf_lt_length_of_mem hm_neg
      exact Or.inr ⟨by omega, by omega, by omega⟩
  have hbase_range : ∀ v ∈ CNF.vars ((List.range L).map fun e ↦
      ([(n + 3 * e + 1, true), (n + 3 * e + 2, true)] : Clause ℕ)),
      n ≤ v ∧ v < n + 3 * L ∧ (v - n) % 3 ≠ 0 := by
    intro v hv
    obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv
    obtain ⟨e, heR, rfl⟩ := List.mem_map.mp hc
    have he : e < L := List.mem_range.mp heR
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨by omega, by omega, by omega⟩
  have hrung_range : ∀ v ∈ CNF.vars ((List.range L).flatMap fun e ↦
      (List.range r).flatMap fun t ↦
        let rb := n + 3 * L + 4 * (e * r + t)
        ([[(rb, true), (rb + 1, true)], [(rb + 2, true), (rb + 3, true)]] : CNF ℕ)),
      n + 3 * L ≤ v := by
    rw [hrung_eq]
    intro v hv
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hv; omega
  refine ⟨hmain_nd, ⟨hbase_nd, ?_, ?_⟩, ?_⟩
  · rw [hrung_eq]; exact List.nodup_range.map fun _ _ h ↦ by omega
  · intro x hx y hy heq; subst heq
    linarith [(hbase_range x hx).2.1, hrung_range x hy]
  · intro x hx y hy heq; subst heq
    rw [List.mem_append] at hy
    rcases hy with hy_b | hy_r
    · obtain ⟨hge, _, hmod_ne⟩ := hbase_range x hy_b
      rcases hmain_range x hx with hlt | ⟨_, _, hmod0⟩
      · omega
      · exact hmod_ne hmod0
    · have hge := hrung_range x hy_r
      rcases hmain_range x hx with hlt | ⟨_, hltL, _⟩ <;> omega

theorem eqToMonotone_isThreeDeg (r : ℕ) {E : EqCNF} (hwf : E.WellFormed)
    (hnd : E.clauses.vars.Nodup) (hdeg : E.IsThreeDeg) :
    (eqToMonotone r E).IsThreeDeg := by
  let n := E.numVars
  let m := E.clauses.length
  let occs := eqClauseOccs E.clauses
  let negs := eqNegOccs E.clauses
  let L := negs.length
  have hnd_out := eqToMonotone_clauses_vars_nodup r hwf hnd
  let baseEqs : List (ℕ × ℕ) :=
    (List.range L).flatMap fun e ↦
      let ji := negs.getD e (0, 0)
      let xOrig := ((E.clauses.getD ji.1 []).getD ji.2 (0, false)).1
      [(xOrig, n + 3 * e + 1), (n + 3 * e + 2, n + 3 * e)]
  let rungEqs : List (ℕ × ℕ) :=
    (List.range L).flatMap fun e ↦
      (List.range r).flatMap fun t ↦
        let rb := n + 3 * L + 4 * (e * r + t)
        let rbPrev := n + 3 * L + 4 * (e * r + (t - 1))
        [(if decide (t = 0) then n + 3 * e + 1 else rbPrev, rb),
         (rb + 1, rb + 2),
         (rb + 3, if decide (t = 0) then n + 3 * e + 2 else rbPrev + 3)]
  intro v
  have hcl_le1 : (eqToMonotone r E).clauses.vars.count v ≤ 1 := nodup_count_le_one_nat hnd_out v
  rw [EqCNF.varDeg_eq_counts]
  change (eqToMonotone r E).clauses.vars.count v +
    (((E.eqs ++ baseEqs ++ rungEqs).map Prod.fst).count v) +
    (((E.eqs ++ baseEqs ++ rungEqs).map Prod.snd).count v) ≤ 3
  simp only [List.append_assoc, List.map_append, List.count_append]
  by_cases hvn : v < n
  · -- Old variable `v < n`: `rungEqs` = 0, `baseEqs.snd` = 0, and `mainClauses + baseEqs.fst` =
    -- `E.clauses.vars.count v`!
    have hr1 : (rungEqs.map Prod.fst).count v = 0 :=
      List.count_eq_zero.mpr fun hm_v ↦ by
        obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hm_v
        obtain ⟨e, _, h1⟩ := List.mem_flatMap.mp hp
        obtain ⟨t, _, h2⟩ := List.mem_flatMap.mp h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl
        · by_cases ht0 : t = 0 <;> simp [ht0] at hvn <;> omega
        · dsimp only at hvn; omega
        · dsimp only at hvn; omega
    have hr2 : (rungEqs.map Prod.snd).count v = 0 :=
      List.count_eq_zero.mpr fun hm_v ↦ by
        obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hm_v
        obtain ⟨e, _, h1⟩ := List.mem_flatMap.mp hp
        obtain ⟨t, _, h2⟩ := List.mem_flatMap.mp h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl
        · dsimp only at hvn; omega
        · dsimp only at hvn; omega
        · by_cases ht0 : t = 0 <;> simp [ht0] at hvn <;> omega
    have hb2 : (baseEqs.map Prod.snd).count v = 0 :=
      List.count_eq_zero.mpr fun hm_v ↦ by
        obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hm_v
        obtain ⟨e, _, h1⟩ := List.mem_flatMap.mp hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> (dsimp only at hvn; omega)
    -- Every negative variable occurrence `(j, i)` of `v` in `E.clauses` was removed from
    -- `mainClauses` and added once to `baseEqs.map Prod.fst`:
    have hsum_old : (eqToMonotone r E).clauses.vars.count v +
        (baseEqs.map Prod.fst).count v ≤ E.clauses.vars.count v := by
      by_cases hv_neg : ∃ e < L,
          ((E.clauses.getD (negs.getD e (0, 0)).1 []).getD (negs.getD e (0, 0)).2 (0, false)).1 = v
      · obtain ⟨e₀, he₀, hv_eq⟩ := hv_neg
        obtain ⟨hj₀, hi₀, hpol₀⟩ := (mem_eqNegOccs_iff E.clauses negs[e₀]).mp (List.getElem_mem he₀)
        rw [List.getD_eq_getElem _ _ he₀, List.getD_eq_getElem _ _ hj₀,
          List.getD_eq_getElem _ _ hi₀] at hv_eq
        have hv_mem_E : v ∈ E.clauses.vars := hv_eq ▸
          CNF.mem_vars.mpr ⟨_, List.getElem_mem hj₀, _, List.getElem_mem hi₀⟩
        have hE_cnt : E.clauses.vars.count v = 1 :=
          le_antisymm (nodup_count_le_one_nat hnd v) (List.count_pos_iff.mpr hv_mem_E)
        have hcl0 : (eqToMonotone r E).clauses.vars.count v = 0 := by
          refine List.count_eq_zero.mpr fun hv_out ↦ ?_
          dsimp only [eqToMonotone] at hv_out
          simp only [List.append_assoc, cnf_vars_append_eq, List.mem_append] at hv_out
          rcases hv_out with hmain | hbase | hrung
          · obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hmain
            obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hc
            have hj : j < m := List.mem_range.mp hjR
            rw [List.getD_eq_getElem _ _ hj] at hb
            obtain ⟨i, hiR, heq⟩ := List.mem_map.mp hb
            have hi : i < E.clauses[j].length := List.mem_range.mp hiR
            rw [List.getD_eq_getElem _ _ hi] at heq
            by_cases hp_ji : (E.clauses[j][i]).2 = true
            · simp only [hp_ji, ↓reduceIte, Prod.mk.injEq] at heq
              rcases heq with ⟨hv_ji, _⟩
              have hvars_eq := map_eqClauseOccs_vars E.clauses
              rw [← hvars_eq] at hnd
              have hp1_mem : (j, i) ∈ occs := (mem_eqClauseOccs_iff E.clauses (j, i)).mpr ⟨hj, hi⟩
              have hp2_mem : negs[e₀] ∈ occs :=
                (mem_eqClauseOccs_iff E.clauses negs[e₀]).mpr ⟨hj₀, hi₀⟩
              have hp_eq := (List.nodup_map_iff_inj_on (nodup_eqClauseOccs E.clauses)).mp hnd
                (j, i) hp1_mem negs[e₀] hp2_mem (by
                  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi,
                    List.getD_eq_getElem _ _ hj₀, List.getD_eq_getElem _ _ hi₀]
                  exact hv_ji.trans hv_eq.symm)
              have hp_pol : (E.clauses[j][i]).2 = (E.clauses[negs[e₀].1][negs[e₀].2]).2 := by
                rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩; rfl
              rw [hp_ji, hpol₀] at hp_pol; cases hp_pol
            · simp only [hp_ji, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, _⟩; omega
          · obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hbase
            obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
            rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          · obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hrung
            obtain ⟨e, _, h1⟩ := List.mem_flatMap.mp hc
            obtain ⟨t, _, h2⟩ := List.mem_flatMap.mp h1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl <;>
              (simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb;
               rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
        have hb1_nd : ((baseEqs.map Prod.fst).filter (· < n)).Nodup := by
          have hfilt_eq : (baseEqs.map Prod.fst).filter (· < n) =
              negs.map fun p ↦ ((E.clauses.getD p.1 []).getD p.2 (0, false)).1 := by
            dsimp only [baseEqs]
            have hgen : ∀ k ≤ L,
                ((((List.range k).flatMap fun e ↦
                  let ji := negs.getD e (0, 0)
                  let xOrig := ((E.clauses.getD ji.1 []).getD ji.2 (0, false)).1
                  [(xOrig, n + 3 * e + 1), (n + 3 * e + 2, n + 3 * e)]).map Prod.fst).filter
                  (· < n)) =
                (negs.take k).map fun p ↦ ((E.clauses.getD p.1 []).getD p.2 (0, false)).1 := by
              intro k; induction k with
              | zero => simp
              | succ k ih =>
                intro hk
                have hk_lt : k < L := hk
                obtain ⟨hjk, hik, _⟩ := (mem_eqNegOccs_iff E.clauses negs[k]).mp
                  (List.getElem_mem hk_lt)
                have hxk := hwf.1 (E.clauses[negs[k].1][negs[k].2]).1 (CNF.mem_vars.mpr
                  ⟨_, List.getElem_mem hjk, _, List.getElem_mem hik⟩)
                rw [List.range_succ, List.flatMap_append, List.map_append, List.filter_append,
                  ih (Nat.le_of_succ_le hk), List.take_add_one, List.getElem?_eq_getElem hk_lt,
                  Option.toList_some, List.map_append, List.map_singleton]
                simp only [List.flatMap_singleton, List.map_cons, List.map_nil, List.filter_cons,
                  List.filter_nil]
                rw [List.getD_eq_getElem _ _ hk_lt, List.getD_eq_getElem _ _ hjk,
                  List.getD_eq_getElem _ _ hik]
                simp only [show decide ((E.clauses[negs[k].1][negs[k].2]).1 < n) = true from
                    decide_eq_true hxk,
                  show decide (n + 3 * k + 2 < n) = false from decide_eq_false (by omega),
                  ↓reduceIte, Bool.false_eq_true]
            have hL := hgen L le_rfl
            rwa [List.take_of_length_le le_rfl] at hL
          rw [hfilt_eq]
          have hsub : List.Sublist negs occs := List.filter_sublist
          have hvars_eq := map_eqClauseOccs_vars E.clauses
          rw [← hvars_eq] at hnd
          exact (hsub.map _).nodup hnd
        have hb1_le1 : (baseEqs.map Prod.fst).count v ≤ 1 := by
          have hc_eq : (baseEqs.map Prod.fst).count v =
              ((baseEqs.map Prod.fst).filter (· < n)).count v := by
            simp only [List.count_filter, hvn, decide_true]
          rw [hc_eq]
          exact nodup_count_le_one_nat hb1_nd v
        omega
      · have hb1_0 : (baseEqs.map Prod.fst).count v = 0 :=
          List.count_eq_zero.mpr fun hm_v ↦ by
            obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hm_v
            obtain ⟨e, heR, h1⟩ := List.mem_flatMap.mp hp
            have he : e < L := List.mem_range.mp heR
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl
            · exact hv_neg ⟨e, he, rfl⟩
            · dsimp only at hvn; omega
        by_cases hv_in : v ∈ E.clauses.vars
        · have := List.count_pos_iff.mpr hv_in; omega
        · have hcl0 : (eqToMonotone r E).clauses.vars.count v = 0 :=
            List.count_eq_zero.mpr fun hv_out ↦ by
              dsimp only [eqToMonotone] at hv_out
              simp only [List.append_assoc, cnf_vars_append_eq, List.mem_append] at hv_out
              rcases hv_out with hmain | hbase | hrung
              · obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hmain
                obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hc
                have hj : j < m := List.mem_range.mp hjR
                rw [List.getD_eq_getElem _ _ hj] at hb
                obtain ⟨i, hiR, heq⟩ := List.mem_map.mp hb
                have hi : i < E.clauses[j].length := List.mem_range.mp hiR
                rw [List.getD_eq_getElem _ _ hi] at heq
                by_cases hp_ji : (E.clauses[j][i]).2 = true
                · simp only [hp_ji, ↓reduceIte, Prod.mk.injEq] at heq
                  rcases heq with ⟨rfl, _⟩
                  exact hv_in (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, _, List.getElem_mem hi⟩)
                · simp only [hp_ji, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
                  rcases heq with ⟨rfl, _⟩; omega
              · obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hbase
                obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc
                simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
                rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
              · obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hrung
                obtain ⟨e, _, h1⟩ := List.mem_flatMap.mp hc
                obtain ⟨t, _, h2⟩ := List.mem_flatMap.mp h1
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl <;>
                  (simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb;
                   rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
          omega
    have hdeg_v := hdeg v
    rw [EqCNF.varDeg_eq_counts] at hdeg_v
    omega
  · -- Fresh variable `v ≥ n`: `E.eqs` count = 0, `clauses ≤ 1`, and total new `eqs` count `≤ 2`!
    have he0_1 : (E.eqs.map Prod.fst).count v = 0 :=
      List.count_eq_zero.mpr fun hm_v ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm_v; have := (hwf.2 p hp).1; omega
    have he0_2 : (E.eqs.map Prod.snd).count v = 0 :=
      List.count_eq_zero.mpr fun hm_v ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm_v; have := (hwf.2 p hp).2.1; omega
    -- Show `(baseEqs ++ rungEqs).map Prod.fst` (filtered `≥ n`) and `.map Prod.snd` each have
    -- `Nodup`!
    have hnew_fst_nd : (((baseEqs ++ rungEqs).map Prod.fst).filter (n ≤ ·)).Nodup := by
      rw [List.map_append, List.filter_append, List.nodup_append]
      have hb_fst : ((baseEqs.map Prod.fst).filter (n ≤ ·)) =
          (List.range L).map (fun e ↦ n + 3 * e + 2) := by
        dsimp only [baseEqs]
        have hgen : ∀ k ≤ L,
            ((((List.range k).flatMap fun e ↦
              let ji := negs.getD e (0, 0)
              let xOrig := ((E.clauses.getD ji.1 []).getD ji.2 (0, false)).1
              [(xOrig, n + 3 * e + 1), (n + 3 * e + 2, n + 3 * e)]).map Prod.fst).filter
              (n ≤ ·)) = (List.range k).map (fun e ↦ n + 3 * e + 2) := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            intro hk
            have hk_lt : k < L := hk
            obtain ⟨hjk, hik, _⟩ := (mem_eqNegOccs_iff E.clauses negs[k]).mp
              (List.getElem_mem hk_lt)
            have hxk := hwf.1 (E.clauses[negs[k].1][negs[k].2]).1 (CNF.mem_vars.mpr
              ⟨_, List.getElem_mem hjk, _, List.getElem_mem hik⟩)
            rw [List.range_succ, List.flatMap_append, List.map_append, List.filter_append,
              ih (Nat.le_of_succ_le hk), List.map_append, List.map_singleton]
            simp only [List.flatMap_singleton, List.map_cons, List.map_nil, List.filter_cons,
              List.filter_nil]
            rw [List.getD_eq_getElem _ _ hk_lt, List.getD_eq_getElem _ _ hjk,
              List.getD_eq_getElem _ _ hik]
            simp only [show decide (n ≤ (E.clauses[negs[k].1][negs[k].2]).1) = false from
                decide_eq_false (by omega),
              show decide (n ≤ n + 3 * k + 2) = true from decide_eq_true (by omega),
              Bool.false_eq_true, ↓reduceIte]
        exact hgen L le_rfl
      have hr_all_ge : ∀ x ∈ rungEqs.map Prod.fst, n ≤ x := by
        intro x hx
        obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hx
        obtain ⟨e, _, h1⟩ := List.mem_flatMap.mp hp
        obtain ⟨t, _, h2⟩ := List.mem_flatMap.mp h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl
        · by_cases ht0 : t = 0 <;> simp [ht0] <;> omega
        · dsimp only; omega
        · dsimp only; omega
      have hr_filt : (rungEqs.map Prod.fst).filter (n ≤ ·) = rungEqs.map Prod.fst :=
        List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (hr_all_ge x hx)
      rw [hb_fst, hr_filt]
      have hr_fst_nd : (rungEqs.map Prod.fst).Nodup := by
        dsimp only [rungEqs]
        rw [List.map_flatMap, List.nodup_flatMap]
        refine ⟨fun e heR ↦ ?_, ?_⟩
        · have he : e < L := List.mem_range.mp heR
          rw [List.map_flatMap, List.nodup_flatMap]
          refine ⟨fun t _ ↦ ?_, ?_⟩
          · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
              List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
            by_cases ht0 : t = 0 <;> simp [ht0] <;> omega
          · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
            intro t₁ t₂ ht₁R ht₂R hlt x hx₁ hx₂
            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hx₁ hx₂
            rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with heq | heq | heq <;>
              (by_cases h1 : t₁ = 0 <;> by_cases h2 : t₂ = 0 <;>
               (try simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
                 at heq) <;> omega)
        · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
          intro e₁ e₂ he₁R he₂R hlt x hx₁ hx₂
          have he₁ : e₁ < L := List.mem_range.mp he₁R
          have he₂ : e₂ < L := List.mem_range.mp he₂R
          dsimp only at hx₁ hx₂
          rw [List.map_flatMap] at hx₁ hx₂
          obtain ⟨t₁, ht₁R, hx₁'⟩ := List.mem_flatMap.mp hx₁
          obtain ⟨t₂, ht₂R, hx₂'⟩ := List.mem_flatMap.mp hx₂
          have ht₁ : t₁ < r := List.mem_range.mp ht₁R
          have ht₂ : t₂ < r := List.mem_range.mp ht₂R
          have hsep : e₁ * r + t₁ < e₂ * r := by
            have := Nat.mul_le_mul_right r hlt; nlinarith
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hx₁' hx₂'
          rcases hx₁' with rfl | rfl | rfl <;> rcases hx₂' with heq | heq | heq <;>
            (by_cases h1 : t₁ = 0 <;> by_cases h2 : t₂ = 0 <;>
             (try simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
               at heq) <;> omega)
      refine ⟨List.nodup_range.map fun _ _ h ↦ by omega, hr_fst_nd, fun x hx y hy heq ↦ ?_⟩
      subst heq
      obtain ⟨e₁, he₁R, rfl⟩ := List.mem_map.mp hx
      have he₁ : e₁ < L := List.mem_range.mp he₁R
      obtain ⟨_, hp, h1⟩ := List.mem_map.mp hy
      obtain ⟨e₂, _, h2⟩ := List.mem_flatMap.mp hp
      obtain ⟨t₂, _, h3⟩ := List.mem_flatMap.mp h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl | rfl
      · by_cases ht0 : t₂ = 0 <;> simp [ht0] at h1 <;> omega
      · dsimp only at h1; omega
      · dsimp only at h1; omega
    have hnew_snd_nd : ((baseEqs ++ rungEqs).map Prod.snd).Nodup := by
      rw [List.map_append, List.nodup_append]
      have hb_snd_nd : (baseEqs.map Prod.snd).Nodup := by
        dsimp only [baseEqs]
        rw [List.map_flatMap, List.nodup_flatMap]
        refine ⟨fun e _ ↦ by simp, ?_⟩
        refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
        intro e₁ e₂ _ _ hlt x hx₁ hx₂
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with heq | heq <;> omega
      have hr_snd_nd : (rungEqs.map Prod.snd).Nodup := by
        dsimp only [rungEqs]
        rw [List.map_flatMap, List.nodup_flatMap]
        refine ⟨fun e heR ↦ ?_, ?_⟩
        · have he : e < L := List.mem_range.mp heR
          rw [List.map_flatMap, List.nodup_flatMap]
          refine ⟨fun t _ ↦ ?_, ?_⟩
          · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
              List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
            by_cases ht0 : t = 0 <;> simp [ht0] <;> omega
          · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
            intro t₁ t₂ _ _ hlt x hx₁ hx₂
            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hx₁ hx₂
            rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with heq | heq | heq <;>
              (by_cases h1 : t₁ = 0 <;> by_cases h2 : t₂ = 0 <;>
               (try simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
                 at heq) <;> omega)
        · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
          intro e₁ e₂ he₁R he₂R hlt x hx₁ hx₂
          have he₁ : e₁ < L := List.mem_range.mp he₁R
          have he₂ : e₂ < L := List.mem_range.mp he₂R
          dsimp only at hx₁ hx₂
          rw [List.map_flatMap] at hx₁ hx₂
          obtain ⟨t₁, ht₁R, hx₁'⟩ := List.mem_flatMap.mp hx₁
          obtain ⟨t₂, ht₂R, hx₂'⟩ := List.mem_flatMap.mp hx₂
          have ht₁ : t₁ < r := List.mem_range.mp ht₁R
          have ht₂ : t₂ < r := List.mem_range.mp ht₂R
          have hsep : e₁ * r + t₁ < e₂ * r := by
            have := Nat.mul_le_mul_right r hlt; nlinarith
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hx₁' hx₂'
          rcases hx₁' with rfl | rfl | rfl <;> rcases hx₂' with heq | heq | heq <;>
            (by_cases h1 : t₁ = 0 <;> by_cases h2 : t₂ = 0 <;>
             (try simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
               at heq) <;> omega)
      refine ⟨hb_snd_nd, hr_snd_nd, fun x hx y hy heq ↦ ?_⟩
      subst heq
      obtain ⟨_, hp1, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e₁, he₁R, h1⟩ := List.mem_flatMap.mp hp1
      have he₁ : e₁ < L := List.mem_range.mp he₁R
      obtain ⟨_, hp2, h2⟩ := List.mem_map.mp hy
      obtain ⟨e₂, _, h3⟩ := List.mem_flatMap.mp hp2
      obtain ⟨t₂, _, h4⟩ := List.mem_flatMap.mp h3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h4
      rcases h1 with rfl | rfl <;> rcases h4 with rfl | rfl | rfl
      · dsimp only at h2; omega
      · dsimp only at h2; omega
      · by_cases ht0 : t₂ = 0 <;> simp [ht0] at h2 <;> omega
      · dsimp only at h2; omega
      · dsimp only at h2; omega
      · by_cases ht0 : t₂ = 0 <;> simp [ht0] at h2 <;> omega
    have hfst_le1 : ((baseEqs ++ rungEqs).map Prod.fst).count v ≤ 1 := by
      have hc_eq : ((baseEqs ++ rungEqs).map Prod.fst).count v =
          (((baseEqs ++ rungEqs).map Prod.fst).filter (n ≤ ·)).count v := by
        simp only [List.count_filter, Nat.le_of_not_lt hvn, decide_true]
      rw [hc_eq]; exact nodup_count_le_one_nat hnew_fst_nd v
    have hsnd_le1 : ((baseEqs ++ rungEqs).map Prod.snd).count v ≤ 1 :=
      nodup_count_le_one_nat hnew_snd_nd v
    rw [List.map_append, List.count_append] at hfst_le1 hsnd_le1
    omega


end Papers.arxiv_2304_02524

end
