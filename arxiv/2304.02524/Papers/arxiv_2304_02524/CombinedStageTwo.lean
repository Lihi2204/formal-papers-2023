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

public import Papers.arxiv_2304_02524.CombinedGraphOps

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
# Appendix B.2 (Theorem 7, Stage 2): Degree-`≤ 3` Clause-Width Reduction on `EqCNF`

Establishes multi-edge uniform subdivision (`subdivideEdgesFixedGraph`) and **Stage 2**
(`eqToTwoSAT`) of **Theorem 7** (, `qpl_paper.tex:690–710`), reducing any
degree-`≤ 3` straight-line planar `EqCNF` with clause lengths in `[1, 3]` and `clauses.vars.Nodup`
to a binary (`2-SAT`) `EqCNF` preserving `clauses.vars.Nodup`, `IsThreeDeg`, `IsStraightLinePlanar`,
and model count modulo `2 ^ r + 1`.
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity PaperLib.SimpleGraph
  Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Stage 2 (`eqToTwoSAT`): Definition and Polynomial-Time Computability -/

/-- **Stage 2 (`eqToTwoSAT r E`)**: reduces any degree-`≤ 3` `EqCNF` with non-empty clauses of
width `≤ 3` and `clauses.vars.Nodup` to a `2-SAT` `EqCNF` modulo `2 ^ r + 1`. -/
def eqToTwoSAT (r : ℕ) (E : EqCNF) : EqCNF :=
  let n := E.numVars; let m := E.clauses.length
  let occs := eqClauseOccs E.clauses; let L := occs.length
  let yVar (j : ℕ) : ℕ := n + j; let gVar (q : ℕ) : ℕ := n + m + q
  let sVar (j t : ℕ) : ℕ := n + m + L + (j * r + t)
  let wVar (j t : ℕ) : ℕ := n + m + L + m * r + (j * r + t)
  let hubClauses : CNF ℕ :=
    (List.range L).map fun q ↦
      let ji := occs.getD q (0, 0)
      let lit := (E.clauses.getD ji.1 []).getD ji.2 (0, false)
      [(lit.1, !lit.2), (gVar q, false)]
  let leafClauses : CNF ℕ :=
    (List.range m).flatMap fun j ↦
      (List.range r).map fun t ↦ [(sVar j t, true), (wVar j t, true)]
  let copyEqs : List (ℕ × ℕ) :=
    (List.range L).map fun q ↦ (gVar q, yVar (occs.getD q (0, 0)).1)
  let spineEqs : List (ℕ × ℕ) :=
    (List.range m).flatMap fun j ↦
      let q0 := occs.idxOf (j, 0)
      (List.range r).map fun t ↦
        (if decide (t = 0) then gVar q0 else sVar j (t - 1), sVar j t)
  ⟨n + m + L + m * r + m * r, hubClauses ++ leafClauses, E.eqs ++ copyEqs ++ spineEqs⟩

theorem computableInPolyTime_eqToTwoSAT_pair :
    ComputableInPolyTime (fun p : ℕ × EqCNF ↦ eqToTwoSAT p.1 p.2)
      (encPair encUnary encEqCNF) encEqCNF := by
  let rOf (p : ℕ × EqCNF) : ℕ := p.1; let nOf (p : ℕ × EqCNF) : ℕ := p.2.numVars
  let csOf (p : ℕ × EqCNF) : CNF ℕ := p.2.clauses; let mOf (p : ℕ × EqCNF) : ℕ := (csOf p).length
  let occsOf (p : ℕ × EqCNF) : List (ℕ × ℕ) := eqClauseOccs (csOf p)
  let LOf (p : ℕ × EqCNF) : ℕ := (occsOf p).length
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
  have hL := (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hoccs
  have hmr := computableInPolyTime_unary_mul hm hr
  have hnm := ComputableInPolyTime.unary_add' hn hm
  have hnmL := ComputableInPolyTime.unary_add' hnm hL
  have hnmLmr := ComputableInPolyTime.unary_add' hnmL hmr
  have hN' := ComputableInPolyTime.unary_add' hnmLmr hmr
  have htwoCl : ComputableInPolyTime
      (fun q : Literal ℕ × Literal ℕ ↦ ([q.1, q.2] : Clause ℕ))
      (encPair (encPair encNat encBool) (encPair encNat encBool)) (encClause encNat) := by fun_prop
  have hhubCl : ComputableInPolyTime
      (fun p : ℕ × EqCNF ↦
        (List.range (LOf p)).map fun q ↦
          let ji := (occsOf p).getD q (0, 0)
          let lit := ((csOf p).getD ji.1 []).getD ji.2 (0, false)
          ([(lit.1, !lit.2), (nOf p + mOf p + q, false)] : Clause ℕ))
      (encPair encUnary encEqCNF) encCNF := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hL) ?_
    have hp1 := ComputableInPolyTime.fst (encPair encUnary encEqCNF) encUnary
    have hq := ComputableInPolyTime.snd (encPair encUnary encEqCNF) encUnary
    have hji := ComputableInPolyTime.listGetDWithInput (hoccs.comp hp1) hq ((0, 0) : ℕ × ℕ)
    have hjU := ComputableInPolyTime.binary_min_unary' (hm.comp hp1)
      ((ComputableInPolyTime.fst encNat encNat).comp hji)
    have hc : ComputableInPolyTime
        (fun s : (ℕ × EqCNF) × ℕ ↦ (csOf s.1).getD ((occsOf s.1).getD s.2 (0, 0)).1 [])
        (encPair (encPair encUnary encEqCNF) encUnary) (encClause encNat) := by
      have hcMin := ComputableInPolyTime.listGetDWithInput (hcs.comp hp1) hjU []
      have hjLt := ComputableInPolyTime.binary_lt'
        ((ComputableInPolyTime.fst encNat encNat).comp hji)
        (ComputableInPolyTime.unary_to_binary.comp (hm.comp hp1))
      refine (hjLt.ite hcMin (ComputableInPolyTime.const [])).of_enc_eq fun s ↦ ?_
      congr 1; dsimp only [Function.comp_apply, csOf]
      by_cases hlt : ((occsOf s.1).getD s.2 (0, 0)).1 < s.1.2.clauses.length
      · simp only [decide_eq_true hlt, ↓reduceIte, Nat.min_eq_right (le_of_lt hlt)]
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte,
          List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
    have hlenC := (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hc
    have hiU := ComputableInPolyTime.binary_min_unary' hlenC
      ((ComputableInPolyTime.snd encNat encNat).comp hji)
    have hlit : ComputableInPolyTime
        (fun s : (ℕ × EqCNF) × ℕ ↦
          ((csOf s.1).getD ((occsOf s.1).getD s.2 (0, 0)).1 []).getD
            ((occsOf s.1).getD s.2 (0, 0)).2 (0, false))
        (encPair (encPair encUnary encEqCNF) encUnary) (encPair encNat encBool) := by
      have hlMin := ComputableInPolyTime.listGetDWithInput hc hiU ((0, false) : Literal ℕ)
      have hiLt := ComputableInPolyTime.binary_lt'
        ((ComputableInPolyTime.snd encNat encNat).comp hji)
        (ComputableInPolyTime.unary_to_binary.comp hlenC)
      refine (hiLt.ite hlMin (ComputableInPolyTime.const (0, false))).of_enc_eq fun s ↦ ?_
      congr 1; dsimp only [Function.comp_apply]
      by_cases hlt : ((occsOf s.1).getD s.2 (0, 0)).2 <
          ((csOf s.1).getD ((occsOf s.1).getD s.2 (0, 0)).1 []).length
      · simp only [decide_eq_true hlt, ↓reduceIte, Nat.min_eq_right (le_of_lt hlt)]
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte,
          List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
    have hl1 : ComputableInPolyTime
        (fun s : (ℕ × EqCNF) × ℕ ↦
          let lit := ((csOf s.1).getD ((occsOf s.1).getD s.2 (0, 0)).1 []).getD
            ((occsOf s.1).getD s.2 (0, 0)).2 (0, false)
          (lit.1, !lit.2))
        (encPair (encPair encUnary encEqCNF) encUnary) (encPair encNat encBool) :=
      ((ComputableInPolyTime.fst encNat encBool).comp hlit).prod
        ((ComputableInPolyTime.of_finite (encOut := encBool) Bool.not).comp
          ((ComputableInPolyTime.snd encNat encBool).comp hlit))
    have hgB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (hnm.comp hp1) hq)
    have hl2 := hgB.prod (ComputableInPolyTime.const (encOut := encBool) false)
    exact (htwoCl.comp (hl1.prod hl2)).of_enc_eq fun _ ↦ rfl
  have hleafCl : ComputableInPolyTime
      (fun p : ℕ × EqCNF ↦
        (List.range (mOf p)).flatMap fun j ↦
          (List.range (rOf p)).map fun t ↦
            ([(nOf p + mOf p + LOf p + (j * rOf p + t), true),
              (nOf p + mOf p + LOf p + mOf p * rOf p + (j * rOf p + t), true)] : Clause ℕ))
      (encPair encUnary encEqCNF) encCNF := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hm) ?_
    have hq1 := ComputableInPolyTime.fst (encPair encUnary encEqCNF) encUnary
    have hj := ComputableInPolyTime.snd (encPair encUnary encEqCNF) encUnary
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (hr.comp hq1)) ?_
    have hs1 := ComputableInPolyTime.fst (encPair (encPair encUnary encEqCNF) encUnary) encUnary
    have ht := ComputableInPolyTime.snd (encPair (encPair encUnary encEqCNF) encUnary) encUnary
    have hjrt := ComputableInPolyTime.unary_add'
      (computableInPolyTime_unary_mul (hj.comp hs1) ((hr.comp hq1).comp hs1)) ht
    have hsB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' ((hnmL.comp hq1).comp hs1) hjrt)
    have hwB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' ((hnmLmr.comp hq1).comp hs1) hjrt)
    have hl1 := hsB.prod (ComputableInPolyTime.const (encOut := encBool) true)
    have hl2 := hwB.prod (ComputableInPolyTime.const (encOut := encBool) true)
    exact (htwoCl.comp (hl1.prod hl2)).of_enc_eq fun _ ↦ rfl
  have hcopyEqs : ComputableInPolyTime
      (fun p : ℕ × EqCNF ↦
        (List.range (LOf p)).map fun q ↦
          (nOf p + mOf p + q, nOf p + ((occsOf p).getD q (0, 0)).1))
      (encPair encUnary encEqCNF) (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hL) ?_
    have hp1 := ComputableInPolyTime.fst (encPair encUnary encEqCNF) encUnary
    have hq := ComputableInPolyTime.snd (encPair encUnary encEqCNF) encUnary
    have hji := ComputableInPolyTime.listGetDWithInput (hoccs.comp hp1) hq ((0, 0) : ℕ × ℕ)
    have hgB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (hnm.comp hp1) hq)
    have hyB := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.unary_to_binary.comp (hn.comp hp1))
      ((ComputableInPolyTime.fst encNat encNat).comp hji)
    exact hgB.prod hyB
  have hspineEqs : ComputableInPolyTime
      (fun p : ℕ × EqCNF ↦
        (List.range (mOf p)).flatMap fun j ↦
          let q0 := (occsOf p).idxOf (j, 0)
          (List.range (rOf p)).map fun t ↦
            (if decide (t = 0) then nOf p + mOf p + q0
             else nOf p + mOf p + LOf p + (j * rOf p + (t - 1)),
             nOf p + mOf p + LOf p + (j * rOf p + t)))
      (encPair encUnary encEqCNF) (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hm) ?_
    have hq1 := ComputableInPolyTime.fst (encPair encUnary encEqCNF) encUnary
    have hj := ComputableInPolyTime.snd (encPair encUnary encEqCNF) encUnary
    have hj0Pair := (ComputableInPolyTime.unary_to_binary.comp hj).prod
      (ComputableInPolyTime.const (encOut := encNat) 0)
    have hq0U := ComputableInPolyTime.idxOfWithInput (hoccs.comp hq1) hj0Pair
    have hgq0B := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (hnm.comp hq1) hq0U)
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (hr.comp hq1)) ?_
    have hs1 := ComputableInPolyTime.fst (encPair (encPair encUnary encEqCNF) encUnary) encUnary
    have ht := ComputableInPolyTime.snd (encPair (encPair encUnary encEqCNF) encUnary) encUnary
    have ht0 : ComputableInPolyTime
        (fun s : ((ℕ × EqCNF) × ℕ) × ℕ ↦ decide (s.2 = 0))
        (encPair (encPair (encPair encUnary encEqCNF) encUnary) encUnary) encBool :=
      (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp ht)
        (ComputableInPolyTime.const 1)).of_enc_eq fun ⟨_, t'⟩ ↦ by rcases t' with _ | _ <;> rfl
    have hjr := computableInPolyTime_unary_mul (hj.comp hs1) ((hr.comp hq1).comp hs1)
    have hsPrevB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' ((hnmL.comp hq1).comp hs1)
        (ComputableInPolyTime.unary_add' hjr
          (ComputableInPolyTime.unary_sub' ht (ComputableInPolyTime.const 1))))
    have hsCurB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' ((hnmL.comp hq1).comp hs1)
        (ComputableInPolyTime.unary_add' hjr ht))
    exact (ht0.ite (hgq0B.comp hs1) hsPrevB).prod hsCurB
  have hallCl := (ComputableInPolyTime.listAppend (encClause encNat)).comp (hhubCl.prod hleafCl)
  have hallEqs := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
    (((ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
      (heqs0.prod hcopyEqs)).prod hspineEqs)
  exact (computableInPolyTime_eqCNF_mk hN' hallCl hallEqs).of_enc_eq fun _ ↦ rfl

/-! ### 2. Structural Invariants of `eqToTwoSAT` -/

theorem eqToTwoSAT_wellFormed (r : ℕ) {E : EqCNF} (hwf : E.WellFormed)
    (hlen : ∀ c ∈ E.clauses, 1 ≤ c.length ∧ c.length ≤ 3) :
    (eqToTwoSAT r E).WellFormed := by
  let n := E.numVars; let m := E.clauses.length
  let occs := eqClauseOccs E.clauses; let L := occs.length
  let N' := n + m + L + m * r + m * r
  refine ⟨fun v hv ↦ ?_, fun p hp ↦ ?_⟩
  · dsimp only [eqToTwoSAT] at hv
    rw [cnf_vars_append_eq, List.mem_append] at hv
    rcases hv with hhub | hleaf
    · obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hhub
      obtain ⟨q, hqR, rfl⟩ := List.mem_map.mp hc
      have hq : q < L := List.mem_range.mp hqR
      have hmem_occ : occs[q] ∈ occs := List.getElem_mem hq
      obtain ⟨hj, hi⟩ := (mem_eqClauseOccs_iff E.clauses occs[q]).mp hmem_occ
      rw [List.getD_eq_getElem _ _ hq, List.getD_eq_getElem _ _ hj,
        List.getD_eq_getElem _ _ hi] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      have hq' : q < (eqClauseOccs E.clauses).length := hq
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · have hlt_n := hwf.1 (E.clauses[occs[q].1][occs[q].2]).1 (CNF.mem_vars.mpr
          ⟨E.clauses[occs[q].1], List.getElem_mem hj, _, List.getElem_mem hi⟩)
        change _ < N'; dsimp only [N', n, m, L]; omega
      · change _ < N'; dsimp only [N', n, m, L, occs]; omega
    · obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hleaf
      obtain ⟨j, hjR, hc'⟩ := List.mem_flatMap.mp hc
      obtain ⟨t, htR, rfl⟩ := List.mem_map.mp hc'
      have hj : j < m := List.mem_range.mp hjR
      have ht : t < r := List.mem_range.mp htR
      have hjt : j * r + t < m * r := by
        have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hj); nlinarith
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        (change _ < N'; simp only [N', n, m, L, occs] at *; omega)
  · dsimp only [eqToTwoSAT] at hp
    rw [List.append_assoc, List.mem_append] at hp
    rcases hp with hp0 | hp_rest
    · obtain ⟨h1, h2, hne⟩ := hwf.2 p hp0
      exact ⟨by change _ < N'; simp only [N', n, m, L, occs] at *; omega,
             by change _ < N'; simp only [N', n, m, L, occs] at *; omega, hne⟩
    · rw [List.mem_append] at hp_rest
      rcases hp_rest with hcopy | hspine
      · obtain ⟨q, hqR, rfl⟩ := List.mem_map.mp hcopy
        have hq : q < L := List.mem_range.mp hqR
        obtain ⟨hj, _⟩ := (mem_eqClauseOccs_iff E.clauses occs[q]).mp (List.getElem_mem hq)
        have hq' : q < (eqClauseOccs E.clauses).length := hq
        have hj' : (eqClauseOccs E.clauses)[q].1 < E.clauses.length := hj
        rw [List.getD_eq_getElem _ _ hq]
        exact ⟨by change _ < N'; dsimp only [N', n, m, L, occs]; omega,
               by change _ < N'; dsimp only [N', n, m, L, occs]; omega, by omega⟩
      · obtain ⟨j, hjR, hs'⟩ := List.mem_flatMap.mp hspine
        obtain ⟨t, htR, rfl⟩ := List.mem_map.mp hs'
        have hj : j < m := List.mem_range.mp hjR
        have ht : t < r := List.mem_range.mp htR
        have hjt : j * r + t < m * r := by
          have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hj); nlinarith
        have hc_ge1 := (hlen E.clauses[j] (List.getElem_mem hj)).1
        have hq0_mem : (j, 0) ∈ occs := (mem_eqClauseOccs_iff E.clauses (j, 0)).mpr ⟨hj, hc_ge1⟩
        have hq0_lt : occs.idxOf (j, 0) < L := List.idxOf_lt_length_of_mem hq0_mem
        by_cases ht0 : t = 0
        · simp only [ht0, decide_true, ↓reduceIte]
          exact ⟨by change _ < N'; simp only [N', n, m, L, occs] at *; omega,
                 by change _ < N'; simp only [N', n, m, L, occs] at *; omega,
                 by simp only [m, L, occs] at *; omega⟩
        · have hjt_prev : j * r + (t - 1) < j * r + t := by omega
          simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by change _ < N'; simp only [N', n, m, L, occs] at *; omega,
                 by change _ < N'; simp only [N', n, m, L, occs] at *; omega, by omega⟩

theorem eqToTwoSAT_clauses_two {r : ℕ} {E : EqCNF} (hwf : E.WellFormed) :
    ∀ c ∈ (eqToTwoSAT r E).clauses,
      ∃ h : c.length = 2, (c[0]'(by omega)).1 ≠ (c[1]'(by omega)).1 := by
  intro c hc
  dsimp only [eqToTwoSAT] at hc
  rw [List.mem_append] at hc
  rcases hc with hhub | hleaf
  · obtain ⟨q, hqR, rfl⟩ := List.mem_map.mp hhub
    have hq : q < (eqClauseOccs E.clauses).length := List.mem_range.mp hqR
    obtain ⟨hj, hi⟩ := (mem_eqClauseOccs_iff E.clauses _).mp (List.getElem_mem hq)
    rw [List.getD_eq_getElem _ _ hq, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]
    have hlt_n := hwf.1 (E.clauses[(eqClauseOccs E.clauses)[q].1][(eqClauseOccs E.clauses)[q].2]).1
      (CNF.mem_vars.mpr
        ⟨E.clauses[(eqClauseOccs E.clauses)[q].1], List.getElem_mem hj, _, List.getElem_mem hi⟩)
    exact ⟨rfl, by simp only [List.getElem_cons_zero, List.getElem_cons_succ]; omega⟩
  · obtain ⟨j, hjR, hc'⟩ := List.mem_flatMap.mp hleaf
    obtain ⟨t, htR, rfl⟩ := List.mem_map.mp hc'
    have hj : j < E.clauses.length := List.mem_range.mp hjR
    have ht : t < r := List.mem_range.mp htR
    have hm_pos : 0 < E.clauses.length * r := Nat.mul_pos (by omega) (by omega)
    exact ⟨rfl, by simp only [List.getElem_cons_zero, List.getElem_cons_succ]; omega⟩

private lemma hubClauses_vars_perm (E : EqCNF) :
    let n := E.numVars
    let m := E.clauses.length
    let occs := eqClauseOccs E.clauses
    List.Perm
      (CNF.vars ((List.range occs.length).map fun q ↦
        let ji := occs.getD q (0, 0)
        let lit := (E.clauses.getD ji.1 []).getD ji.2 (0, false)
        ([(lit.1, !lit.2), (n + m + q, false)] : Clause ℕ)))
      (E.clauses.vars ++ ((List.range occs.length).map fun q ↦ n + m + q)) := by
  intro n m occs
  have hgen : ∀ l : List ℕ,
      List.Perm (CNF.vars (l.map fun q ↦
        let ji := occs.getD q (0, 0)
        let lit := (E.clauses.getD ji.1 []).getD ji.2 (0, false)
        ([(lit.1, !lit.2), (n + m + q, false)] : Clause ℕ)))
        ((l.map fun q ↦
          ((E.clauses.getD (occs.getD q (0, 0)).1 []).getD
            (occs.getD q (0, 0)).2 (0, false)).1) ++
          (l.map fun q ↦ n + m + q)) := by
    intro l; induction l with
    | nil => simp [CNF.vars]
    | cons q tl ih =>
      change List.Perm (_ :: _ :: CNF.vars _) (_ :: _ ++ (_ :: _))
      exact ((ih.cons _).cons _).trans (List.Perm.cons _ List.perm_middle.symm)
  have hmap_occs : ((List.range occs.length).map fun q ↦
      ((E.clauses.getD (occs.getD q (0, 0)).1 []).getD
        (occs.getD q (0, 0)).2 (0, false)).1) = E.clauses.vars := by
    rw [← map_eqClauseOccs_vars E.clauses]
    refine List.ext_getElem (by simp [occs]) fun q hq1 _ ↦ ?_
    simp only [List.length_map, List.length_range] at hq1
    rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getD_eq_getElem _ _ hq1]
  simpa only [hmap_occs] using hgen (List.range occs.length)

theorem eqToTwoSAT_clauses_vars_nodup (r : ℕ) {E : EqCNF} (hwf : E.WellFormed)
    (hnd : E.clauses.vars.Nodup) :
    (eqToTwoSAT r E).clauses.vars.Nodup := by
  set n := E.numVars
  set m := E.clauses.length
  set occs := eqClauseOccs E.clauses
  set L := occs.length
  dsimp only [eqToTwoSAT]
  rw [cnf_vars_append_eq, List.nodup_append]
  have hhub_vars : ∀ v ∈ CNF.vars ((List.range L).map fun q ↦
      let ji := occs.getD q (0, 0)
      let lit := (E.clauses.getD ji.1 []).getD ji.2 (0, false)
      ([(lit.1, !lit.2), (n + m + q, false)] : Clause ℕ)),
      v < n + m + L := by
    intro v hv
    obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv
    obtain ⟨q, hqR, rfl⟩ := List.mem_map.mp hc
    have hq : q < L := List.mem_range.mp hqR
    obtain ⟨hj, hi⟩ := (mem_eqClauseOccs_iff E.clauses occs[q]).mp (List.getElem_mem hq)
    dsimp only at hb
    rw [List.getD_eq_getElem _ _ hq, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have hlt := hwf.1 (E.clauses[occs[q].1][occs[q].2]).1
        (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, _, List.getElem_mem hi⟩)
      omega
    · omega
  have hleaf_vars : ∀ v ∈ CNF.vars ((List.range m).flatMap fun j ↦
      (List.range r).map fun t ↦
        ([(n + m + L + (j * r + t), true), (n + m + L + m * r + (j * r + t), true)] : Clause ℕ)),
      n + m + L ≤ v := by
    intro v hv
    obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv
    obtain ⟨j, _, hc'⟩ := List.mem_flatMap.mp hc
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  refine ⟨?_, ?_, fun x hx y hy heq ↦ by subst heq; linarith [hhub_vars x hx, hleaf_vars x hy]⟩
  · have hperm : List.Perm
        (CNF.vars ((List.range L).map fun q ↦
          let ji := occs.getD q (0, 0)
          let lit := (E.clauses.getD ji.1 []).getD ji.2 (0, false)
          ([(lit.1, !lit.2), (n + m + q, false)] : Clause ℕ)))
        (E.clauses.vars ++ ((List.range L).map fun q ↦ n + m + q)) :=
      hubClauses_vars_perm E
    rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨hnd, List.nodup_range.map fun _ _ h ↦ by omega, fun x hx y hy heq ↦ ?_⟩
    subst heq
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
    have hlt := hwf.1 _ hx
    omega
  · have hflat_eq : ((List.range m).flatMap fun j ↦
        (List.range r).map fun t ↦
          ([(n + m + L + (j * r + t), true),
            (n + m + L + m * r + (j * r + t), true)] : Clause ℕ)) =
        (List.range (m * r)).map fun idx ↦
          [(n + m + L + idx, true), (n + m + L + m * r + idx, true)] := by
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
        refine List.ext_getElem (by simp [List.length_flatMap, List.map_const']) fun idx h1 h2 ↦ ?_
        simp only [List.length_map, List.length_range] at h2
        rw [List.getElem_map, List.getElem_range]
        rw [getElem_flatMap_range_range m r _ idx h2]
        have hdiv := Nat.div_add_mod idx r
        have hmul : r * (idx / r) = idx / r * r := mul_comm _ _
        congr 2 <;> congr 1 <;> omega
    rw [hflat_eq]
    have hperm : ∀ K : ℕ, List.Perm
        (CNF.vars ((List.range K).map fun idx ↦
          ([(n + m + L + idx, true), (n + m + L + m * r + idx, true)] : Clause ℕ)))
        (((List.range K).map fun idx ↦ n + m + L + idx) ++
          ((List.range K).map fun idx ↦ n + m + L + m * r + idx)) := by
      intro K; induction K with
      | zero => simp [CNF.vars]
      | succ K ih =>
        rw [List.range_succ, List.map_append, cnf_vars_append_eq, List.map_append, List.map_append]
        change List.Perm (CNF.vars _ ++ [n + m + L + K, n + m + L + m * r + K])
          ((_ ++ [n + m + L + K]) ++ (_ ++ [n + m + L + m * r + K]))
        refine (ih.append_right _).trans ?_
        simp only [List.append_assoc]
        refine List.Perm.append_left _ ?_
        simp
    rw [(hperm (m * r)).nodup_iff, List.nodup_append]
    refine ⟨List.nodup_range.map fun _ _ h ↦ by omega,
      List.nodup_range.map fun _ _ h ↦ by omega, fun x hx y hy heq ↦ ?_⟩
    subst heq
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i₂, hi₂, heq2⟩ := List.mem_map.mp hy
    have := List.mem_range.mp hi₁
    omega

theorem eqToTwoSAT_isThreeDeg (r : ℕ) {E : EqCNF} (hwf : E.WellFormed)
    (hlen : ∀ c ∈ E.clauses, 1 ≤ c.length ∧ c.length ≤ 3)
    (hnd : E.clauses.vars.Nodup) (hdeg : E.IsThreeDeg) :
    (eqToTwoSAT r E).IsThreeDeg := by
  let n := E.numVars
  let m := E.clauses.length
  let occs := eqClauseOccs E.clauses
  let L := occs.length
  have hnd2 := eqToTwoSAT_clauses_vars_nodup r hwf hnd
  intro v
  rw [EqCNF.varDeg_eq_counts]
  have hcl_le1 : (eqToTwoSAT r E).clauses.vars.count v ≤ 1 := nodup_count_le_one_nat hnd2 v
  dsimp only [eqToTwoSAT]
  simp only [List.append_assoc, List.map_append, List.count_append]
  let copyEqs : List (ℕ × ℕ) :=
    (List.range L).map fun q ↦ (n + m + q, n + (occs.getD q (0, 0)).1)
  let spineEqs : List (ℕ × ℕ) :=
    (List.range m).flatMap fun j ↦
      let q0 := occs.idxOf (j, 0)
      (List.range r).map fun t ↦
        (if decide (t = 0) then n + m + q0 else n + m + L + (j * r + (t - 1)),
         n + m + L + (j * r + t))
  change (eqToTwoSAT r E).clauses.vars.count v +
    ((E.eqs.map Prod.fst).count v + ((copyEqs.map Prod.fst).count v +
      (spineEqs.map Prod.fst).count v)) +
    ((E.eqs.map Prod.snd).count v + ((copyEqs.map Prod.snd).count v +
      (spineEqs.map Prod.snd).count v)) ≤ 3
  have hcopy1_lt : v < n + m → (copyEqs.map Prod.fst).count v = 0 := fun hv ↦
    List.count_eq_zero.mpr fun hmem ↦ by
      obtain ⟨_, h1, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp h1; dsimp only at *; omega
  have hsp1_lt : v < n + m → (spineEqs.map Prod.fst).count v = 0 := fun hv ↦
    List.count_eq_zero.mpr fun hmem ↦ by
      obtain ⟨_, h1, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨j, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp h2
      by_cases ht0 : t = 0 <;>
        simp only [ht0, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hv <;> omega
  have hsp2_lt : v < n + m → (spineEqs.map Prod.snd).count v = 0 := fun hv ↦
    List.count_eq_zero.mpr fun hmem ↦ by
      obtain ⟨_, h1, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨j, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp h2; dsimp only at *; omega
  by_cases hvn : v < n
  · have hcopy1 := hcopy1_lt (by omega)
    have hcopy2 : (copyEqs.map Prod.snd).count v = 0 :=
      List.count_eq_zero.mpr fun hmem ↦ by
        obtain ⟨_, h1, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp h1; dsimp only at *; omega
    have hsp1 := hsp1_lt (by omega)
    have hsp2 := hsp2_lt (by omega)
    have hcl_eq : (eqToTwoSAT r E).clauses.vars.count v = E.clauses.vars.count v := by
      dsimp only [eqToTwoSAT]
      rw [cnf_vars_append_eq, List.count_append]
      have hleaf0 : (CNF.vars ((List.range m).flatMap fun j ↦
          (List.range r).map fun t ↦
            ([(n + m + L + (j * r + t), true),
              (n + m + L + m * r + (j * r + t), true)] : Clause ℕ))).count v = 0 :=
        List.count_eq_zero.mpr fun hv_mem ↦ by
          obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv_mem
          obtain ⟨j, _, hc'⟩ := List.mem_flatMap.mp hc
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc'
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
          rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      rw [hleaf0, add_zero]
      have hperm : List.Perm
          (CNF.vars ((List.range L).map fun q ↦
            let ji := occs.getD q (0, 0)
            let lit := (E.clauses.getD ji.1 []).getD ji.2 (0, false)
            ([(lit.1, !lit.2), (n + m + q, false)] : Clause ℕ)))
          (E.clauses.vars ++ ((List.range L).map fun q ↦ n + m + q)) :=
        hubClauses_vars_perm E
      rw [hperm.count_eq, List.count_append]
      have hgen0 : (((List.range L).map fun q ↦ n + m + q)).count v = 0 :=
        List.count_eq_zero.mpr fun hm ↦ by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hm; omega
      rw [hgen0, add_zero]
    have hdeg_v := hdeg v
    rw [EqCNF.varDeg_eq_counts] at hdeg_v
    omega
  · have heqs0_1 : (E.eqs.map Prod.fst).count v = 0 :=
      List.count_eq_zero.mpr fun hmem ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
        have := (hwf.2 p hp).1; omega
    have heqs0_2 : (E.eqs.map Prod.snd).count v = 0 :=
      List.count_eq_zero.mpr fun hmem ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
        have := (hwf.2 p hp).2.1; omega
    by_cases hvm : v < n + m
    · -- Hub variable `y_j` (`v = n + j`, `0` clauses, `|c_j| ≤ 3` copyEqs.snd, `0` others)
      have hcl0 : (eqToTwoSAT r E).clauses.vars.count v = 0 :=
        List.count_eq_zero.mpr fun hv_mem ↦ by
          dsimp only [eqToTwoSAT] at hv_mem
          rw [cnf_vars_append_eq, List.mem_append] at hv_mem
          rcases hv_mem with hhub | hleaf
          · rcases List.mem_append.mp ((hubClauses_vars_perm E).subset hhub) with hx | hx
            · exact hvn (hwf.1 v hx)
            · obtain ⟨q, _, hq⟩ := List.mem_map.mp hx; omega
          · obtain ⟨c, hc, _, hb⟩ := CNF.mem_vars.mp hleaf
            obtain ⟨j, _, hc'⟩ := List.mem_flatMap.mp hc
            obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc'
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
            rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      have hcopy1 := hcopy1_lt hvm
      have hsp1 := hsp1_lt hvm
      have hsp2 := hsp2_lt hvm
      have hcopy2_le : (copyEqs.map Prod.snd).count v ≤ 3 := by
        let j₀ := v - n
        have hj₀ : j₀ < m := by omega
        have hv_eq : v = n + j₀ := by omega
        have hsnd_eq : copyEqs.map Prod.snd = occs.map (fun p ↦ n + p.1) := by
          dsimp only [copyEqs]
          rw [List.map_map]
          refine List.ext_getElem (by simp [L]) fun q hq1 _ ↦ ?_
          simp only [List.length_map, List.length_range] at hq1
          rw [List.getElem_map, List.getElem_range, List.getElem_map]
          dsimp only [Function.comp_apply]
          rw [List.getD_eq_getElem _ _ hq1]
        rw [hsnd_eq, hv_eq, List.count_eq_length_filter]
        have hnd_f : (occs.filter (fun p ↦ (n + p.1 == n + j₀))).Nodup :=
          (nodup_eqClauseOccs E.clauses).filter _
        have hinj : ∀ p₁ ∈ occs.filter (fun p ↦ (n + p.1 == n + j₀)),
            ∀ p₂ ∈ occs.filter (fun p ↦ (n + p.1 == n + j₀)),
            p₁.2 = p₂.2 → p₁ = p₂ := by
          intro p₁ hp₁ p₂ hp₂ h2
          have h1a : p₁.1 = j₀ := by have := (List.mem_filter.mp hp₁).2; simp at this; omega
          have h1b : p₂.1 = j₀ := by have := (List.mem_filter.mp hp₂).2; simp at this; omega
          exact Prod.ext (h1a.trans h1b.symm) h2
        have hsub : ((occs.filter (fun p ↦ (n + p.1 == n + j₀))).map Prod.snd).toFinset ⊆
            Finset.range (E.clauses[j₀].length) := by
          intro i hi
          obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
          obtain ⟨hp_mem, hp_eq⟩ := List.mem_filter.mp hp
          have hp1 : p1 = j₀ := by simp at hp_eq; omega
          obtain ⟨_, hi'⟩ := (mem_eqClauseOccs_iff E.clauses (p1, p2)).mp hp_mem
          subst hp1; exact Finset.mem_range.mpr hi'
        have hnd_map : ((occs.filter (fun p ↦ (n + p.1 == n + j₀))).map Prod.snd).Nodup :=
          List.nodup_map_iff_inj_on hnd_f |>.mpr hinj
        have hcard := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hnd_map, Finset.card_range, List.length_map] at hcard
        have hc3 := (hlen E.clauses[j₀] (List.getElem_mem hj₀)).2
        have hfilt_eq : (List.map (fun p ↦ n + p.1) occs).filter (· == n + j₀) =
            (occs.filter (fun p ↦ (n + p.1 == n + j₀))).map (fun p ↦ n + p.1) := by
          rw [List.filter_map]; rfl
        rw [hfilt_eq, List.length_map]
        omega
      omega
    · -- Copy / spine / leaf variables (`v ≥ n + m`): `clauses ≤ 1`, `copyEqs ≤ 1`, `spineEqs ≤ 2`
      have hcopy_fst_nd : (copyEqs.map Prod.fst).Nodup := by
        dsimp only [copyEqs]; rw [List.map_map]
        exact List.nodup_range.map fun _ _ h ↦ by dsimp only [Function.comp_apply] at h; omega
      have hcopy2_0 : (copyEqs.map Prod.snd).count v = 0 :=
        List.count_eq_zero.mpr fun hmem ↦ by
          obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hmem
          obtain ⟨q, hqR, rfl⟩ := List.mem_map.mp hp
          have hq : q < L := List.mem_range.mp hqR
          obtain ⟨hj, _⟩ := (mem_eqClauseOccs_iff E.clauses occs[q]).mp (List.getElem_mem hq)
          dsimp only at hvm
          rw [List.getD_eq_getElem _ _ hq] at hvm
          omega
      have hsp_fst_nd : (spineEqs.map Prod.fst).Nodup := by
        dsimp only [spineEqs]
        rw [List.map_flatMap, List.nodup_flatMap]
        refine ⟨fun j hjR ↦ ?_, ?_⟩
        · have hj : j < m := List.mem_range.mp hjR
          have hc_ge1 := (hlen E.clauses[j] (List.getElem_mem hj)).1
          have hq0_lt : occs.idxOf (j, 0) < L :=
            List.idxOf_lt_length_of_mem ((mem_eqClauseOccs_iff E.clauses (j, 0)).mpr ⟨hj, hc_ge1⟩)
          rw [List.map_map, List.nodup_iff_injective_getElem]
          intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
          simp only [List.length_map, List.length_range] at ht₁ ht₂
          simp only [List.getElem_map, List.getElem_range, Function.comp_apply] at heq
          by_cases h1 : t₁ = 0 <;> by_cases h2 : t₂ = 0 <;>
            simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at heq
          · exact Fin.ext (by dsimp only; omega)
          · omega
          · omega
          · exact Fin.ext (by dsimp only at heq ⊢; omega)
        · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
          intro j₁ j₂ hj₁R hj₂R hlt x hx₁ hx₂
          have hj₁ : j₁ < m := List.mem_range.mp hj₁R
          have hj₂ : j₂ < m := List.mem_range.mp hj₂R
          have hq1_mem : (j₁, 0) ∈ occs :=
            (mem_eqClauseOccs_iff E.clauses (j₁, 0)).mpr
              ⟨hj₁, (hlen E.clauses[j₁] (List.getElem_mem hj₁)).1⟩
          have hq2_mem : (j₂, 0) ∈ occs :=
            (mem_eqClauseOccs_iff E.clauses (j₂, 0)).mpr
              ⟨hj₂, (hlen E.clauses[j₂] (List.getElem_mem hj₂)).1⟩
          have hq1_lt := List.idxOf_lt_length_of_mem hq1_mem
          have hq2_lt := List.idxOf_lt_length_of_mem hq2_mem
          obtain ⟨_, hx₁', rfl⟩ := List.mem_map.mp hx₁
          obtain ⟨t₁, ht₁R, rfl⟩ := List.mem_map.mp hx₁'
          obtain ⟨_, hx₂', heq⟩ := List.mem_map.mp hx₂
          obtain ⟨t₂, ht₂R, rfl⟩ := List.mem_map.mp hx₂'
          have ht₁ : t₁ < r := List.mem_range.mp ht₁R
          have ht₂ : t₂ < r := List.mem_range.mp ht₂R
          by_cases h1 : t₁ = 0 <;> by_cases h2 : t₂ = 0 <;>
            simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at heq
          · have hidx_eq : occs.idxOf (j₁, 0) = occs.idxOf (j₂, 0) := by omega
            have hp_eq : (j₁, 0) = (j₂, 0) := by
              rw [← List.getElem_idxOf hq1_lt, ← List.getElem_idxOf hq2_lt]; simp [hidx_eq]
            have := (Prod.mk.inj hp_eq).1; omega
          · omega
          · omega
          · have hsep : j₁ * r + (t₁ - 1) < j₂ * r := by
              have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hlt)
              have ht1' : t₁ - 1 < r := by omega
              nlinarith [Nat.succ_mul j₁ r]
            omega
      have hsp_snd_nd : (spineEqs.map Prod.snd).Nodup := by
        dsimp only [spineEqs]
        rw [List.map_flatMap, List.nodup_flatMap]
        refine ⟨fun j _ ↦ ?_, ?_⟩
        · rw [List.map_map]
          exact List.nodup_range.map fun _ _ h ↦ by dsimp only [Function.comp_apply] at h; omega
        · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
          intro j₁ j₂ _ _ hlt x hx₁ hx₂
          obtain ⟨_, hx₁', rfl⟩ := List.mem_map.mp hx₁
          obtain ⟨t₁, ht₁R, rfl⟩ := List.mem_map.mp hx₁'
          obtain ⟨_, hx₂', heq⟩ := List.mem_map.mp hx₂
          obtain ⟨t₂, ht₂R, rfl⟩ := List.mem_map.mp hx₂'
          have ht₁ : t₁ < r := List.mem_range.mp ht₁R
          have := Nat.mul_le_mul_right r hlt
          dsimp only at heq; nlinarith
      have hc1 := nodup_count_le_one_nat hcopy_fst_nd v
      have hs1 := nodup_count_le_one_nat hsp_fst_nd v
      have hs2 := nodup_count_le_one_nat hsp_snd_nd v
      by_cases hvg : v < n + m + L
      · have hs2_0 : (spineEqs.map Prod.snd).count v = 0 :=
          List.count_eq_zero.mpr fun hmem ↦ by
            obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hmem
            obtain ⟨j, _, h2⟩ := List.mem_flatMap.mp hp
            obtain ⟨t, _, rfl⟩ := List.mem_map.mp h2; dsimp only at *; omega
        omega
      · have hc1_0 : (copyEqs.map Prod.fst).count v = 0 :=
          List.count_eq_zero.mpr fun hmem ↦ by
            obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hmem
            obtain ⟨q, hqR, rfl⟩ := List.mem_map.mp hp
            have := List.mem_range.mp hqR; dsimp only at *; omega
        omega

/-! ### 4. Straight-Line Planarity of `eqToTwoSAT` -/

theorem eqToTwoSAT_isStraightLinePlanar (r : ℕ) {E : EqCNF}
    (hlen : ∀ c ∈ E.clauses, 1 ≤ c.length ∧ c.length ≤ 3)
    (hnd : E.clauses.vars.Nodup) (hsl : E.IsStraightLinePlanar) :
    (eqToTwoSAT r E).IsStraightLinePlanar := by
  have hwf := hsl.1
  refine ⟨eqToTwoSAT_wellFormed r hwf hlen, ?_⟩
  let n := E.numVars
  let m := E.clauses.length
  let occs := eqClauseOccs E.clauses
  let L := occs.length
  let V₀ := Fin n ⊕ (Fin m ⊕ Fin E.eqs.length)
  have hoccs_lt : ∀ q : Fin L,
      occs[q.1].1 < m ∧ occs[q.1].2 < (E.clauses[occs[q.1].1]'
        ((mem_eqClauseOccs_iff E.clauses occs[q.1]).mp (List.getElem_mem q.2)).1).length :=
    fun q ↦
      let h := (mem_eqClauseOccs_iff E.clauses occs[q.1]).mp (List.getElem_mem q.2)
      ⟨h.1, h.2⟩
  let litVar (q : Fin L) : Fin n :=
    have hj := (hoccs_lt q).1
    have hi := (hoccs_lt q).2
    ⟨(E.clauses[occs[q.1].1][occs[q.1].2]).1,
     hwf.1 _ (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, _, List.getElem_mem hi⟩)⟩
  let litEdges : List (V₀ × V₀) :=
    (List.finRange L).map fun q ↦ (Sum.inl (litVar q), Sum.inr (Sum.inl ⟨occs[q.1].1,
      (hoccs_lt q).1⟩))
  have hlit_len : litEdges.length = L := by simp [litEdges]
  have hlit_adj : ∀ p ∈ litEdges, E.bipartiteGraph.Adj p.1 p.2 := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    change (litVar q).1 ∈ clauseVars (E.clauses[occs[q.1].1]'(hoccs_lt q).1)
    exact List.mem_map.mpr ⟨_, List.getElem_mem (hoccs_lt q).2, rfl⟩
  have hlit_nd : (litEdges.map fun p ↦ s(p.1, p.2)).Nodup := by
    rw [List.map_map, List.nodup_map_iff_inj_on (List.nodup_finRange L)]
    intro q₁ _ q₂ _ heq
    dsimp only [Function.comp_apply] at heq
    rcases Sym2.eq_iff.mp heq with ⟨hv_eq, hj_eq⟩ | ⟨himp, _⟩
    · have hj12 : occs[q₁.1].1 = occs[q₂.1].1 := Fin.mk.inj (Sum.inl.inj (Sum.inr.inj hj_eq))
      have hv12 : (litVar q₁).1 = (litVar q₂).1 := Fin.mk.inj (Sum.inl.inj hv_eq)
      have hmap_nd : ((List.finRange L).map fun q ↦ (litVar q).1).Nodup := by
        have heq_vars : ((List.finRange L).map fun q ↦ (litVar q).1) = E.clauses.vars := by
          rw [← map_eqClauseOccs_vars E.clauses]
          refine List.ext_getElem (by simp [L, occs]) fun k hk1 hk2 ↦ ?_
          simp only [List.length_map, List.length_finRange] at hk1
          simp only [List.getElem_map, List.getElem_finRange, litVar, Fin.val_cast]
          rw [List.getD_eq_getElem _ _ (hoccs_lt ⟨k, hk1⟩).1,
            List.getD_eq_getElem _ _ (hoccs_lt ⟨k, hk1⟩).2]
        rwa [heq_vars]
      exact (List.nodup_map_iff_inj_on (List.nodup_finRange L)).mp hmap_nd
        q₁ (List.mem_finRange _) q₂ (List.mem_finRange _) hv12
    · cases himp
  let G₁ := subdivideEdgesFixedGraph E.bipartiteGraph litEdges 2
  have hG₁ : PaperLib.SimpleGraph.HasStraightLineDrawing G₁ :=
    isStraightLinePlanar_subdivideEdgesFixed hsl.2 2 litEdges hlit_adj hlit_nd
  let q0Fin (j : Fin m) : Fin litEdges.length :=
    ⟨occs.idxOf (j.1, 0), by
      rw [hlit_len]
      exact List.idxOf_lt_length_of_mem ((mem_eqClauseOccs_iff E.clauses (j.1, 0)).mpr
        ⟨j.2, (hlen E.clauses[j.1] (List.getElem_mem j.2)).1⟩)⟩
  let spineHubs : List (V₀ ⊕ (Fin litEdges.length × Fin 3)) :=
    (List.finRange m).map fun j ↦ Sum.inr (q0Fin j, 1)
  have hsh_len : spineHubs.length = m := by simp [spineHubs]
  let G₂ := attachPendantPathsGraph G₁ (2 * r) spineHubs
  have hG₂ : PaperLib.SimpleGraph.HasStraightLineDrawing G₂ :=
    isStraightLinePlanar_attachPendantPaths hG₁ (2 * r) spineHubs
  let leafHubs : List ((V₀ ⊕ (Fin litEdges.length × Fin 3)) ⊕ (Fin spineHubs.length × Fin (2 * r)))
    :=
    (List.finRange (m * r)).map fun idx : Fin (m * r) ↦
      have hr0 : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by
        have h2 : idx.1 < m * 0 := h0 ▸ idx.2; omega
      have hj : idx.1 / r < spineHubs.length := by
        rw [hsh_len]; exact (Nat.div_lt_iff_lt_mul hr0).mpr idx.2
      Sum.inr (⟨idx.1 / r, hj⟩, ⟨2 * (idx.1 % r) + 1, by have := Nat.mod_lt idx.1 hr0; omega⟩)
  have hlh_len : leafHubs.length = m * r := by simp [leafHubs]
  let G₃ := attachPendantPathsGraph G₂ 2 leafHubs
  have hG₃ : PaperLib.SimpleGraph.HasStraightLineDrawing G₃ :=
    isStraightLinePlanar_attachPendantPaths hG₂ 2 leafHubs
  set E' := eqToTwoSAT r E
  have hN' : E'.numVars = n + m + L + m * r + m * r := rfl
  have hC' : E'.clauses.length = L + m * r := by
    dsimp only [E', eqToTwoSAT]
    simp [List.length_append, List.length_flatMap, List.map_const', L, m, occs]
  have hQ' : E'.eqs.length = E.eqs.length + L + m * r := by
    dsimp only [E', eqToTwoSAT]
    simp [List.length_append, List.length_flatMap, List.map_const', L, m, occs]; omega
  let emb : Fin E'.numVars ⊕ (Fin E'.clauses.length ⊕ Fin E'.eqs.length) →
      (((V₀ ⊕ (Fin litEdges.length × Fin 3)) ⊕ (Fin spineHubs.length × Fin (2 * r))) ⊕
        (Fin leafHubs.length × Fin 2))
    | Sum.inl w =>
      if h0 : w.1 < n then
        Sum.inl (Sum.inl (Sum.inl (Sum.inl ⟨w.1, h0⟩)))
      else if h1 : w.1 < n + m then
        Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨w.1 - n, by omega⟩))))
      else if h2 : w.1 < n + m + L then
        Sum.inl (Sum.inl (Sum.inr (⟨w.1 - (n + m), by rw [hlit_len]; omega⟩, 1)))
      else if h3 : w.1 < n + m + L + m * r then
        let idx := w.1 - (n + m + L)
        have hidx : idx < m * r := by omega
        have hr0 : 0 < r := by by_contra hc; simp [Nat.eq_zero_of_not_pos hc] at hidx
        Sum.inl (Sum.inr (⟨idx / r, by rw [hsh_len]; exact (Nat.div_lt_iff_lt_mul hr0).mpr hidx⟩,
          ⟨2 * (idx % r) + 1, by have := Nat.mod_lt idx hr0; omega⟩))
      else
        let idx := w.1 - (n + m + L + m * r)
        have hidx : idx < leafHubs.length := by rw [hlh_len]; have := w.2; omega
        Sum.inr (⟨idx, hidx⟩, 1)
    | Sum.inr (Sum.inl c) =>
      if hc0 : c.1 < L then
        Sum.inl (Sum.inl (Sum.inr (⟨c.1, by rw [hlit_len]; exact hc0⟩, 0)))
      else
        let idx := c.1 - L
        have hidx : idx < leafHubs.length := by rw [hlh_len]; have := c.2; omega
        Sum.inr (⟨idx, hidx⟩, 0)
    | Sum.inr (Sum.inr e) =>
      if he0 : e.1 < E.eqs.length then
        Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ⟨e.1, he0⟩))))
      else if he1 : e.1 < E.eqs.length + L then
        Sum.inl (Sum.inl (Sum.inr (⟨e.1 - E.eqs.length, by rw [hlit_len]; omega⟩, 2)))
      else
        let idx := e.1 - (E.eqs.length + L)
        have hidx : idx < m * r := by have := e.2; omega
        have hr0 : 0 < r := by by_contra hc; simp [Nat.eq_zero_of_not_pos hc] at hidx
        Sum.inl (Sum.inr (⟨idx / r, by rw [hsh_len]; exact (Nat.div_lt_iff_lt_mul hr0).mpr hidx⟩,
          ⟨2 * (idx % r), by have := Nat.mod_lt idx hr0; omega⟩))
  have hemb_inj : Function.Injective emb := by
    let code : (((V₀ ⊕ (Fin litEdges.length × Fin 3)) ⊕ (Fin spineHubs.length × Fin (2 * r))) ⊕
        (Fin leafHubs.length × Fin 2)) → ℕ × ℕ
      | Sum.inl (Sum.inl (Sum.inl (Sum.inl w))) => (0, w.1)
      | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl j)))) => (0, n + j.1)
      | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr e)))) => (2, e.1)
      | Sum.inl (Sum.inl (Sum.inr (q, k))) =>
          if k.1 = 0 then (1, q.1)
          else if k.1 = 1 then (0, n + m + q.1)
          else (2, E.eqs.length + q.1)
      | Sum.inl (Sum.inr (j, k)) =>
          if k.1 % 2 = 1 then (0, n + m + L + (j.1 * r + k.1 / 2))
          else (2, E.eqs.length + L + (j.1 * r + k.1 / 2))
      | Sum.inr (idx, b) =>
          if b.1 = 0 then (1, L + idx.1)
          else (0, n + m + L + m * r + idx.1)
    have hcode : ∀ z, code (emb z) =
        match z with
        | Sum.inl w => (0, w.1)
        | Sum.inr (Sum.inl c) => (1, c.1)
        | Sum.inr (Sum.inr e) => (2, e.1) := by
      rintro (w | (c | e)) <;> dsimp only [emb] <;> split_ifs <;>
        simp only [code]
      · congr 1; omega
      · simp; omega
      · have h1 : (2 * ((w.1 - (n + m + L)) % r) + 1) % 2 = 1 := by omega
        have h2 : (2 * ((w.1 - (n + m + L)) % r) + 1) / 2 = (w.1 - (n + m + L)) % r := by omega
        rw [ite_eq_left h1, h2]
        have hd := Nat.div_add_mod (w.1 - (n + m + L)) r
        have hm_c := mul_comm r ((w.1 - (n + m + L)) / r)
        congr 1; omega
      · simp; omega
      · simp
      · simp; omega
      · simp; omega
      · have h1 : ¬ ((2 * ((e.1 - (E.eqs.length + L)) % r)) % 2 = 1) := by omega
        have h2 : (2 * ((e.1 - (E.eqs.length + L)) % r)) / 2 =
            (e.1 - (E.eqs.length + L)) % r := by omega
        rw [ite_eq_right h1, h2]
        have hd := Nat.div_add_mod (e.1 - (E.eqs.length + L)) r
        have hm_c := mul_comm r ((e.1 - (E.eqs.length + L)) / r)
        congr 1; omega
    intro z₁ z₂ heq
    have hc := (hcode z₁).symm.trans ((congrArg code heq).trans (hcode z₂))
    rcases z₁ with w₁ | (c₁ | e₁) <;> rcases z₂ with w₂ | (c₂ | e₂) <;>
      simp only [Prod.mk.injEq] at hc
    · exact congrArg Sum.inl (Fin.ext hc.2)
    · omega
    · omega
    · omega
    · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hc.2)
    · omega
    · omega
    · omega
    · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext hc.2)
  refine (isStraightLinePlanar_comap_injective hG₃ hemb_inj).mono ?_
  have hcheck : ∀ (w : Fin E'.numVars) (u : Fin E'.clauses.length ⊕ Fin E'.eqs.length),
      E'.bipartiteGraph.Adj (Sum.inl w) (Sum.inr u) →
        G₃.Adj (emb (Sum.inl w)) (emb (Sum.inr u)) := by
    intro w u hadj
    rcases u with c | e
    · change w.1 ∈ clauseVars (E'.clauses[c.1]) at hadj
      by_cases hc0 : c.1 < L
      · have hcl_eq : E'.clauses[c.1] =
            [( (litVar ⟨c.1, hc0⟩).1,
               !((E.clauses[occs[c.1].1]'((hoccs_lt ⟨c.1, hc0⟩).1))[occs[c.1].2]'
                  ((hoccs_lt ⟨c.1, hc0⟩).2)).2),
             (n + m + c.1, false)] := by
          dsimp only [E', eqToTwoSAT]
          refine (List.getElem_append_left (i := c.1) (by simpa [L, occs] using hc0)).trans ?_
          rw [List.getElem_map, List.getElem_range]
          have hj := (hoccs_lt ⟨c.1, hc0⟩).1
          have hi := (hoccs_lt ⟨c.1, hc0⟩).2
          have hc0' : c.1 < (eqClauseOccs E.clauses).length := hc0
          rw [List.getD_eq_getElem _ _ hc0', List.getD_eq_getElem _ _ hj,
            List.getD_eq_getElem _ _ hi]
        rw [hcl_eq] at hadj
        simp only [clauseVars_cons, clauseVars_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hadj
        rcases hadj with hw_v | hw_g
        · have hwn : w.1 < n := hw_v ▸ (litVar ⟨c.1, hc0⟩).2
          dsimp only [emb]
          rw [dite_eq_left hwn, dite_eq_left hc0]
          change G₁.Adj (Sum.inl (Sum.inl ⟨w.1, hwn⟩)) (Sum.inr (⟨c.1, _⟩, 0))
          refine Or.inl ⟨?_, rfl⟩
          dsimp only [litEdges]
          rw [List.getElem_map, List.getElem_finRange]
          exact congrArg Sum.inl (Fin.ext hw_v)
        · have hn0 : ¬ w.1 < n := by omega
          have hn1 : ¬ w.1 < n + m := by omega
          have hn2 : w.1 < n + m + L := by omega
          dsimp only [emb]
          rw [dite_eq_right hn0, dite_eq_right hn1, dite_eq_left hn2, dite_eq_left hc0]
          change G₁.Adj (Sum.inr (⟨w.1 - (n + m), _⟩, 1)) (Sum.inr (⟨c.1, _⟩, 0))
          exact ⟨Fin.ext (by dsimp only; omega), Or.inr rfl⟩
      · have hidx : c.1 - L < m * r := by have := c.2; omega
        have hr0 : 0 < r := by by_contra hc; simp [Nat.eq_zero_of_not_pos hc] at hidx
        have hcl_eq : E'.clauses[c.1] =
            [(n + m + L + (c.1 - L), true), (n + m + L + m * r + (c.1 - L), true)] := by
          have hc0' : ¬ c.1 < (eqClauseOccs E.clauses).length := hc0
          dsimp only [E', eqToTwoSAT]
          refine (List.getElem_append_right (i := c.1) (by simp; omega)).trans ?_
          simp only [List.length_map, List.length_range]
          rw [getElem_flatMap_range_range m r _ (c.1 - L) hidx]
          dsimp only [n, m, L, occs]
          have hd := Nat.div_add_mod (c.1 - (eqClauseOccs E.clauses).length) r
          have hm_c := mul_comm r ((c.1 - (eqClauseOccs E.clauses).length) / r)
          congr 2 <;> congr 1 <;> omega
        rw [hcl_eq] at hadj
        simp only [clauseVars_cons, clauseVars_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hadj
        rcases hadj with hw_s | hw_w
        · have hn0 : ¬ w.1 < n := by omega
          have hn1 : ¬ w.1 < n + m := by omega
          have hn2 : ¬ w.1 < n + m + L := by omega
          have hn3 : w.1 < n + m + L + m * r := by omega
          dsimp only [emb]
          rw [dite_eq_right hn0, dite_eq_right hn1, dite_eq_right hn2, dite_eq_left hn3,
            dite_eq_right hc0]
          change G₃.Adj (Sum.inl _) (Sum.inr (⟨c.1 - L, _⟩, 0))
          refine ⟨?_, rfl⟩
          dsimp only [leafHubs]
          rw [List.getElem_map, List.getElem_finRange]
          have hsub : w.1 - (n + m + L) = c.1 - L := by omega
          congr 2 <;> ext <;> simp [hsub]
        · have hn0 : ¬ w.1 < n := by omega
          have hn1 : ¬ w.1 < n + m := by omega
          have hn2 : ¬ w.1 < n + m + L := by omega
          have hn3 : ¬ w.1 < n + m + L + m * r := by omega
          dsimp only [emb]
          rw [dite_eq_right hn0, dite_eq_right hn1, dite_eq_right hn2, dite_eq_right hn3,
            dite_eq_right hc0]
          change G₃.Adj (Sum.inr (⟨w.1 - (n + m + L + m * r), _⟩, 1))
            (Sum.inr (⟨c.1 - L, _⟩, 0))
          exact ⟨Fin.ext (by dsimp only; omega), Or.inr rfl⟩
    · change w.1 = (E'.eqs[e.1]).1 ∨ w.1 = (E'.eqs[e.1]).2 at hadj
      by_cases he0 : e.1 < E.eqs.length
      · have heq_p : E'.eqs[e.1] = E.eqs[e.1] :=
          (List.getElem_append_left (i := e.1) (by simp; omega)).trans
            (List.getElem_append_left he0)
        rw [heq_p] at hadj
        have hp_wf := hwf.2 E.eqs[e.1] (List.getElem_mem he0)
        have hwn : w.1 < n := by rcases hadj with h | h <;> omega
        dsimp only [emb]
        rw [dite_eq_left hwn, dite_eq_left he0]
        change G₁.Adj (Sum.inl (Sum.inl ⟨w.1, hwn⟩)) (Sum.inl (Sum.inr (Sum.inr ⟨e.1, he0⟩)))
        refine ⟨hadj, fun p hp heq_s ↦ ?_⟩
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
        rcases Sym2.eq_iff.mp heq_s with ⟨_, h2⟩ | ⟨h1, _⟩
        · cases Sum.inr.inj h2
        · cases h1
      · by_cases he1 : e.1 < E.eqs.length + L
        · let q := e.1 - E.eqs.length
          have hq : q < L := by omega
          have heq_p : E'.eqs[e.1] = (n + m + q, n + occs[q].1) := by
            dsimp only [E', eqToTwoSAT]
            refine (List.getElem_append_left (i := e.1) (by simpa [L, occs] using he1)).trans ?_
            refine (List.getElem_append_right (Nat.not_lt.mp he0)).trans ?_
            rw [List.getElem_map, List.getElem_range]
            have hq' : e.1 - E.eqs.length < (eqClauseOccs E.clauses).length := hq
            rw [List.getD_eq_getElem _ _ hq']
          rw [heq_p] at hadj
          rcases hadj with hw_g | hw_y
          · have hn0 : ¬ w.1 < n := by omega
            have hn1 : ¬ w.1 < n + m := by omega
            have hn2 : w.1 < n + m + L := by omega
            dsimp only [emb]
            rw [dite_eq_right hn0, dite_eq_right hn1, dite_eq_left hn2,
              dite_eq_right he0, dite_eq_left he1]
            change G₁.Adj (Sum.inr (⟨w.1 - (n + m), _⟩, 1)) (Sum.inr (⟨q, _⟩, 2))
            exact ⟨Fin.ext (by dsimp only [q]; omega), Or.inl rfl⟩
          · have hj : occs[q].1 < m := (hoccs_lt ⟨q, hq⟩).1
            have hn0 : ¬ w.1 < n := by omega
            have hn1 : w.1 < n + m := by omega
            dsimp only [emb]
            rw [dite_eq_right hn0, dite_eq_left hn1, dite_eq_right he0, dite_eq_left he1]
            change G₁.Adj (Sum.inl (Sum.inr (Sum.inl ⟨w.1 - n, _⟩))) (Sum.inr (⟨q, _⟩, 2))
            refine Or.inr ⟨?_, rfl⟩
            dsimp only [litEdges]
            rw [List.getElem_map, List.getElem_finRange]
            exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp only [Fin.val_cast]; omega))
        · let idx := e.1 - (E.eqs.length + L)
          have hidx : idx < m * r := by have := e.2; omega
          have hr0 : 0 < r := by by_contra hc; simp [Nat.eq_zero_of_not_pos hc] at hidx
          let j := idx / r
          let t := idx % r
          have hj : j < m := (Nat.div_lt_iff_lt_mul hr0).mpr hidx
          have ht : t < r := Nat.mod_lt idx hr0
          have heq_p : E'.eqs[e.1] =
              (if decide (t = 0) then n + m + occs.idxOf (j, 0)
               else n + m + L + (j * r + (t - 1)),
               n + m + L + (j * r + t)) := by
            have he1' : ¬ e.1 < E.eqs.length + (eqClauseOccs E.clauses).length := he1
            dsimp only [E', eqToTwoSAT]
            refine (List.getElem_append_right (i := e.1) (by simp; omega)).trans ?_
            simp only [List.length_append, List.length_map, List.length_range]
            exact getElem_flatMap_range_range m r _ idx hidx
          have hjrt_eq : j * r + t = idx := by
            have hd := Nat.div_add_mod idx r; have hm_c := mul_comm r (idx / r)
            dsimp only [j, t]; omega
          rw [heq_p] at hadj
          rcases hadj with hw_fst | hw_snd
          · by_cases ht0 : t = 0
            · simp only [ht0, decide_true, ↓reduceIte] at hw_fst
              have hq0_lt : occs.idxOf (j, 0) < L :=
                List.idxOf_lt_length_of_mem ((mem_eqClauseOccs_iff E.clauses (j, 0)).mpr
                  ⟨hj, (hlen E.clauses[j] (List.getElem_mem hj)).1⟩)
              have hn0 : ¬ w.1 < n := by omega
              have hn1 : ¬ w.1 < n + m := by omega
              have hn2 : w.1 < n + m + L := by omega
              dsimp only [emb]
              rw [dite_eq_right hn0, dite_eq_right hn1, dite_eq_left hn2,
                dite_eq_right he0, dite_eq_right he1]
              change G₂.Adj (Sum.inl (Sum.inr (⟨w.1 - (n + m), _⟩, 1)))
                (Sum.inr (⟨j, _⟩, ⟨2 * t, _⟩))
              refine ⟨?_, by simp [ht0]⟩
              dsimp only [spineHubs, q0Fin]
              rw [List.getElem_map, List.getElem_finRange]
              exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp only [Fin.val_cast]; omega)) rfl)
            · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte] at hw_fst
              have hprev_lt : j * r + (t - 1) < m * r := by omega
              have hn0 : ¬ w.1 < n := by omega
              have hn1 : ¬ w.1 < n + m := by omega
              have hn2 : ¬ w.1 < n + m + L := by omega
              have hn3 : w.1 < n + m + L + m * r := by omega
              dsimp only [emb]
              rw [dite_eq_right hn0, dite_eq_right hn1, dite_eq_right hn2, dite_eq_left hn3,
                dite_eq_right he0, dite_eq_right he1]
              have hw_sub : w.1 - (n + m + L) = (t - 1) + r * j := by
                have := mul_comm j r; omega
              have hd_prev : (w.1 - (n + m + L)) / r = j := by
                rw [hw_sub, Nat.add_mul_div_left _ _ hr0,
                  Nat.div_eq_of_lt (by omega), zero_add]
              have hm_prev : (w.1 - (n + m + L)) % r = t - 1 := by
                rw [hw_sub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              change G₂.Adj (Sum.inr (⟨(w.1 - (n + m + L)) / r, _⟩,
                ⟨2 * ((w.1 - (n + m + L)) % r) + 1, _⟩)) (Sum.inr (⟨j, _⟩, ⟨2 * t, _⟩))
              exact ⟨Fin.ext hd_prev, Or.inl (by dsimp only; rw [hm_prev]; omega)⟩
          · have hn0 : ¬ w.1 < n := by omega
            have hn1 : ¬ w.1 < n + m := by omega
            have hn2 : ¬ w.1 < n + m + L := by omega
            have hn3 : w.1 < n + m + L + m * r := by omega
            dsimp only [emb]
            rw [dite_eq_right hn0, dite_eq_right hn1, dite_eq_right hn2, dite_eq_left hn3,
              dite_eq_right he0, dite_eq_right he1]
            have hw_sub : w.1 - (n + m + L) = idx := by omega
            change G₂.Adj (Sum.inr (⟨(w.1 - (n + m + L)) / r, _⟩,
              ⟨2 * ((w.1 - (n + m + L)) % r) + 1, _⟩)) (Sum.inr (⟨j, _⟩, ⟨2 * t, _⟩))
            exact ⟨Fin.ext (by dsimp only; rw [hw_sub]), Or.inr (by dsimp only; rw [hw_sub])⟩
  rintro (w₁ | u₁) (w₂ | u₂) hadj
  · simp at hadj
  · exact hcheck w₁ u₂ hadj
  · exact (hcheck w₂ u₁ hadj.symm).symm
  · simp at hadj

/-! ### 5. Modular Model-Count Identity of `eqToTwoSAT` -/

private lemma card_powSucc_hub (r : ℕ) (satJ : Bool) :
    Fintype.card {g : Bool × (Fin r → Bool) //
      (satJ = false ∨ g.1 = false) ∧ ∀ t : Fin r, (g.1 || g.2 t) = true} =
      if satJ then 1 else 2 ^ r + 1 := by
  by_cases hsat : satJ = true
  · rw [ite_eq_left hsat]
    have huniq : ∀ g : Bool × (Fin r → Bool),
        ((satJ = false ∨ g.1 = false) ∧ ∀ t : Fin r, (g.1 || g.2 t) = true) ↔
          g = (false, fun _ ↦ true) := by
      rintro ⟨y, w⟩
      simp only [hsat, Bool.true_eq_false, false_or, Prod.mk.injEq, funext_iff]
      constructor
      · rintro ⟨rfl, hw⟩; exact ⟨rfl, fun t ↦ by simpa using hw t⟩
      · rintro ⟨rfl, hw⟩; exact ⟨rfl, fun t ↦ by simp [hw t]⟩
    simp_rw [huniq]
    exact Fintype.card_unique
  · have hsf : satJ = false := Bool.eq_false_iff.mpr hsat
    rw [ite_eq_right hsat]
    let sumEq : (Unit ⊕ (Fin r → Bool)) ≃
        {g : Bool × (Fin r → Bool) //
          (satJ = false ∨ g.1 = false) ∧ ∀ t : Fin r, (g.1 || g.2 t) = true} :=
      { toFun
          | Sum.inl () => ⟨(false, fun _ ↦ true), Or.inl hsf, fun _ ↦ rfl⟩
          | Sum.inr w => ⟨(true, w), Or.inl hsf, fun _ ↦ rfl⟩
        invFun := fun ⟨⟨y, w⟩, _⟩ ↦ if y then Sum.inr w else Sum.inl ()
        left_inv := by rintro (_ | w) <;> simp
        right_inv := by
          rintro ⟨⟨y, w⟩, _, hw⟩
          cases y
          · have hall : w = fun _ ↦ true := funext fun t ↦ by simpa using hw t
            subst hall; rfl
          · rfl }
    rw [Fintype.card_congr sumEq.symm, Fintype.card_sum, Fintype.card_unit, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, add_comm]

private def eqToTwoSATSplit (n m L r : ℕ) :
    (Fin (n + m + L + m * r + m * r) → Bool) ≃
      (Fin n → Bool) × (Fin m → Bool) × (Fin L → Bool) ×
        (Fin m → Fin r → Bool) × (Fin m → Fin r → Bool) :=
  let hjt : ∀ (j : Fin m) (t : Fin r), j.1 * r + t.1 < m * r := fun j t ↦ by
    have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt j.2); nlinarith [t.2]
  { toFun := fun τ ↦
      (fun i ↦ τ ⟨i.1, by omega⟩,
       fun j ↦ τ ⟨n + j.1, by omega⟩,
       fun q ↦ τ ⟨n + m + q.1, by omega⟩,
       fun j t ↦ τ ⟨n + m + L + (j.1 * r + t.1), by have := hjt j t; omega⟩,
       fun j t ↦ τ ⟨n + m + L + m * r + (j.1 * r + t.1), by have := hjt j t; omega⟩)
    invFun := fun ⟨σ, y, g, s, w⟩ u ↦
      if h0 : u.1 < n then σ ⟨u.1, h0⟩
      else if h1 : u.1 < n + m then y ⟨u.1 - n, by omega⟩
      else if h2 : u.1 < n + m + L then g ⟨u.1 - (n + m), by omega⟩
      else if h3 : u.1 < n + m + L + m * r then
        let idx := u.1 - (n + m + L)
        have hidx : idx < m * r := by omega
        have hr0 : 0 < r := by by_contra hc; simp [Nat.eq_zero_of_not_pos hc] at hidx
        s ⟨idx / r, (Nat.div_lt_iff_lt_mul hr0).mpr hidx⟩ ⟨idx % r, Nat.mod_lt _ hr0⟩
      else
        let idx := u.1 - (n + m + L + m * r)
        have hidx : idx < m * r := by have := u.2; omega
        have hr0 : 0 < r := by by_contra hc; simp [Nat.eq_zero_of_not_pos hc] at hidx
        w ⟨idx / r, (Nat.div_lt_iff_lt_mul hr0).mpr hidx⟩ ⟨idx % r, Nat.mod_lt _ hr0⟩
    left_inv := fun τ ↦ by
      ext u; dsimp only
      split_ifs with h0 h1 h2 h3
      · rfl
      · congr 1; ext; dsimp only; omega
      · congr 1; ext; dsimp only; omega
      · congr 1; ext; dsimp only
        have hd := Nat.div_add_mod (u.1 - (n + m + L)) r
        have hm_c := mul_comm r ((u.1 - (n + m + L)) / r); omega
      · congr 1; ext; dsimp only
        have hd := Nat.div_add_mod (u.1 - (n + m + L + m * r)) r
        have hm_c := mul_comm r ((u.1 - (n + m + L + m * r)) / r); omega
    right_inv := fun ⟨σ, y, g, s, w⟩ ↦ by
      have hdm : ∀ (j : Fin m) (t : Fin r),
          (j.1 * r + t.1) / r = j.1 ∧ (j.1 * r + t.1) % r = t.1 := fun j t ↦ by
        have hr0 : 0 < r := Nat.pos_of_ne_zero fun h ↦ by have := t.2; omega
        have heq : j.1 * r + t.1 = t.1 + r * j.1 := by ring
        exact ⟨by rw [heq, Nat.add_mul_div_left _ _ hr0, Nat.div_eq_of_lt t.2, zero_add],
               by rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.2]⟩
      refine Prod.ext (by ext i; dsimp only; rw [dite_eq_left i.2])
        (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · ext j; dsimp only
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 1; ext; dsimp only; omega
      · ext q; dsimp only
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 1; ext; dsimp only; omega
      · ext j t; dsimp only
        have hjt' := hjt j t
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_left (by omega)]
        have hsub : n + m + L + (j.1 * r + t.1) - (n + m + L) = j.1 * r + t.1 := by omega
        congr 1 <;> ext <;> simp [hsub, (hdm j t).1, (hdm j t).2]
      · ext j t; dsimp only
        have hjt' := hjt j t
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega)]
        have hsub : n + m + L + m * r + (j.1 * r + t.1) - (n + m + L + m * r) =
            j.1 * r + t.1 := by omega
        congr 1 <;> ext <;> simp [hsub, (hdm j t).1, (hdm j t).2] }

private lemma eqToTwoSAT_eval_split_iff (r : ℕ) {E : EqCNF} (hwf : E.WellFormed)
    (hlen : ∀ c ∈ E.clauses, 1 ≤ c.length ∧ c.length ≤ 3)
    (tup : (Fin E.numVars → Bool) × (Fin E.clauses.length → Bool) ×
      (Fin (eqClauseOccs E.clauses).length → Bool) ×
      (Fin E.clauses.length → Fin r → Bool) × (Fin E.clauses.length → Fin r → Bool)) :
    let n := E.numVars; let m := E.clauses.length
    let occs := eqClauseOccs E.clauses; let L := occs.length
    let σNat (σ : Fin n → Bool) (v : ℕ) : Bool := if h : v < n then σ ⟨v, h⟩ else false
    let hoccs_j : ∀ q : Fin L, occs[q.1].1 < m :=
      fun q ↦ ((mem_eqClauseOccs_iff E.clauses occs[q.1]).mp (List.getElem_mem q.2)).1
    (eqToTwoSAT r E).eval ((eqToTwoSATSplit n m L r).symm tup) = true ↔
      (E.eqs.all (fun p ↦ σNat tup.1 p.1 == σNat tup.1 p.2) = true ∧
        tup.2.2.1 = (fun q ↦ tup.2.1 ⟨occs[q.1].1, hoccs_j q⟩) ∧
        tup.2.2.2.1 = (fun j _ ↦ tup.2.1 j) ∧
        ∀ j : Fin m,
          ((E.clauses[j.1].eval (σNat tup.1) = false ∨ tup.2.1 j = false) ∧
            ∀ t : Fin r, (tup.2.1 j || tup.2.2.2.2 j t) = true)) := by
  intro n m occs L σNat hoccs_j
  let N' := n + m + L + m * r + m * r
  have hjt_lt : ∀ (j : Fin m) (t : Fin r), j.1 * r + t.1 < m * r := fun j t ↦ by
    have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt j.2); nlinarith [t.2]
  let splitAssign := eqToTwoSATSplit n m L r
  rcases tup with ⟨σ, y, g, s, w⟩
  let τ := splitAssign.symm (σ, y, g, s, w)
  let τNat (v : ℕ) : Bool := if h : v < N' then τ ⟨v, h⟩ else false
  have hinv := splitAssign.right_inv (σ, y, g, s, w)
  have hτ_var : ∀ v < n, τNat v = σNat σ v := fun v hv ↦ by
    have h1 := congrFun (congrArg Prod.fst hinv) ⟨v, hv⟩
    dsimp only [splitAssign, eqToTwoSATSplit, Equiv.coe_fn_mk] at h1
    simp only [τNat, σNat, hv, show v < N' by dsimp only [N']; omega, ↓reduceDIte]; exact h1
  have hτ_y : ∀ j : Fin m, τNat (n + j.1) = y j := fun j ↦ by
    have h1 := congrFun (congrArg (Prod.fst ∘ Prod.snd) hinv) j
    dsimp only [splitAssign, eqToTwoSATSplit, Equiv.coe_fn_mk] at h1
    simp only [τNat, show n + j.1 < N' by dsimp only [N']; omega, ↓reduceDIte]; exact h1
  have hτ_g : ∀ q : Fin L, τNat (n + m + q.1) = g q := fun q ↦ by
    have h1 := congrFun (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) hinv) q
    dsimp only [splitAssign, eqToTwoSATSplit, Equiv.coe_fn_mk] at h1
    simp only [τNat, show n + m + q.1 < N' by dsimp only [N']; omega, ↓reduceDIte]; exact h1
  have hτ_s : ∀ (j : Fin m) (t : Fin r), τNat (n + m + L + (j.1 * r + t.1)) = s j t :=
    fun j t ↦ by
      have h1 := congrFun (congrFun
        (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hinv) j) t
      dsimp only [splitAssign, eqToTwoSATSplit, Equiv.coe_fn_mk] at h1
      simp only [τNat, show n + m + L + (j.1 * r + t.1) < N' by
        have := hjt_lt j t; dsimp only [N']; omega, ↓reduceDIte]; exact h1
  have hτ_w : ∀ (j : Fin m) (t : Fin r), τNat (n + m + L + m * r + (j.1 * r + t.1)) = w j t :=
    fun j t ↦ by
      have h1 := congrFun (congrFun
        (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hinv) j) t
      dsimp only [splitAssign, eqToTwoSATSplit, Equiv.coe_fn_mk] at h1
      simp only [τNat, show n + m + L + m * r + (j.1 * r + t.1) < N' by
        have := hjt_lt j t; dsimp only [N']; omega, ↓reduceDIte]; exact h1
  change (CNF.eval τNat (eqToTwoSAT r E).clauses &&
    (eqToTwoSAT r E).eqs.all fun p ↦ τNat p.1 == τNat p.2) = true ↔ _
  dsimp only [eqToTwoSAT]
  simp only [CNF.eval_append, List.all_append, Bool.and_eq_true]
  have heqs0_iff :
      (E.eqs.all fun p ↦ τNat p.1 == τNat p.2) = true ↔
        (E.eqs.all fun p ↦ σNat σ p.1 == σNat σ p.2) = true := by
    simp only [List.all_eq_true]
    refine forall₂_congr fun p hp ↦ ?_
    obtain ⟨h1, h2, _⟩ := hwf.2 p hp
    rw [hτ_var p.1 h1, hτ_var p.2 h2]
  have hcopy_iff :
      (((List.range L).map fun q ↦ (n + m + q, n + (occs.getD q (0, 0)).1)).all
        fun p ↦ τNat p.1 == τNat p.2) = true ↔
        g = fun q ↦ y ⟨occs[q.1].1, hoccs_j q⟩ := by
    simp only [List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply,
      beq_iff_eq, funext_iff]
    constructor
    · intro hall q
      have h := hall q.1 q.2
      rw [List.getD_eq_getElem _ _ q.2, hτ_g q, hτ_y ⟨occs[q.1].1, hoccs_j q⟩] at h
      exact h
    · intro hg q hq
      rw [List.getD_eq_getElem _ _ hq, hτ_g ⟨q, hq⟩, hτ_y ⟨occs[q].1, hoccs_j ⟨q, hq⟩⟩,
        hg ⟨q, hq⟩]
  constructor
  · rintro ⟨⟨hhub, hleaf⟩, ⟨he0, hcopy⟩, hspine⟩
    have he0' := heqs0_iff.mp he0
    have hg_eq := hcopy_iff.mp hcopy
    have hs_eq : s = fun j _ ↦ y j := by
      ext j t
      have hq0_mem : (j.1, 0) ∈ occs :=
        (mem_eqClauseOccs_iff E.clauses (j.1, 0)).mpr
          ⟨j.2, (hlen E.clauses[j.1] (List.getElem_mem j.2)).1⟩
      have hq0_lt : occs.idxOf (j.1, 0) < L := List.idxOf_lt_length_of_mem hq0_mem
      have hq0_get : occs[occs.idxOf (j.1, 0)]'hq0_lt = (j.1, 0) := List.getElem_idxOf hq0_lt
      have hsp_all := List.all_eq_true.mp hspine
      have hind : ∀ k : ℕ, (hk : k < r) → s j ⟨k, hk⟩ = y j := by
        intro k; induction k with
        | zero =>
          intro hk
          have hp_mem : (n + m + occs.idxOf (j.1, 0), n + m + L + (j.1 * r + 0)) ∈
              (List.range m).flatMap fun j' ↦
                let q0 := occs.idxOf (j', 0)
                (List.range r).map fun t' ↦
                  (if decide (t' = 0) then n + m + q0
                   else n + m + L + (j' * r + (t' - 1)), n + m + L + (j' * r + t')) :=
            List.mem_flatMap.mpr ⟨j.1, List.mem_range.mpr j.2,
              List.mem_map.mpr ⟨0, List.mem_range.mpr hk, rfl⟩⟩
          have hev := beq_iff_eq.mp (hsp_all _ hp_mem)
          rw [hτ_g ⟨occs.idxOf (j.1, 0), hq0_lt⟩, hτ_s j ⟨0, hk⟩, hg_eq] at hev
          exact hev.symm.trans (congrArg y (Fin.ext (congrArg Prod.fst hq0_get)))
        | succ k ih =>
          intro hk
          have hp_mem : (n + m + L + (j.1 * r + k), n + m + L + (j.1 * r + (k + 1))) ∈
              (List.range m).flatMap fun j' ↦
                let q0 := occs.idxOf (j', 0)
                (List.range r).map fun t' ↦
                  (if decide (t' = 0) then n + m + q0
                   else n + m + L + (j' * r + (t' - 1)), n + m + L + (j' * r + t')) :=
            List.mem_flatMap.mpr ⟨j.1, List.mem_range.mpr j.2,
              List.mem_map.mpr ⟨k + 1, List.mem_range.mpr hk, rfl⟩⟩
          have hev := beq_iff_eq.mp (hsp_all _ hp_mem)
          rw [hτ_s j ⟨k, by omega⟩, hτ_s j ⟨k + 1, hk⟩, ih (by omega)] at hev
          exact hev.symm
      exact hind t.1 t.2
    refine ⟨he0', hg_eq, hs_eq, fun j ↦ ⟨?_, fun t ↦ ?_⟩⟩
    · by_cases hyj : y j = false
      · exact Or.inr hyj
      · have hyjt : y j = true := Bool.eq_true_of_not_eq_false hyj
        left
        rw [Clause.eval_eq_false_iff]
        intro lit hlit
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hlit
        have hmem_occ : (j.1, i) ∈ occs := (mem_eqClauseOccs_iff E.clauses (j.1, i)).mpr ⟨j.2, hi⟩
        let q : Fin L := ⟨occs.idxOf (j.1, i), List.idxOf_lt_length_of_mem hmem_occ⟩
        have hq_get : occs[q.1] = (j.1, i) := List.getElem_idxOf q.2
        have hcl_mem := (CNF.eval_eq_true_iff _ _).mp hhub _
          (List.mem_map.mpr ⟨q.1, List.mem_range.mpr q.2, rfl⟩)
        rw [List.getD_eq_getElem _ _ q.2, hq_get, List.getD_eq_getElem _ _ j.2,
          List.getD_eq_getElem _ _ hi] at hcl_mem
        have hv_lt := hwf.1 (E.clauses[j.1][i]).1
          (CNF.mem_vars.mpr ⟨_, List.getElem_mem j.2, _, List.getElem_mem hi⟩)
        have hgq : g q = true := by
          rw [hg_eq]; exact (congrArg y (Fin.ext (congrArg Prod.fst hq_get))).trans hyjt
        simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval] at hcl_mem
        rw [hτ_var _ hv_lt, hτ_g q, hgq] at hcl_mem
        have hbool : ∀ a b : Bool, ((a == !b) || (true == false)) = true → a = !b := by decide
        exact hbool _ _ hcl_mem
    · have hcl_mem := ((CNF.eval_flatMap_eq_true_iff _ _ _).mp hleaf j.1
        (List.mem_range.mpr j.2))
      have hcl_t := (CNF.eval_eq_true_iff _ _).mp hcl_mem _
        (List.mem_map.mpr ⟨t.1, List.mem_range.mpr t.2, rfl⟩)
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval] at hcl_t
      rw [hτ_s j t, hτ_w j t, hs_eq] at hcl_t
      simpa only [beq_true] using hcl_t
  · rintro ⟨he0', rfl, rfl, hallJ⟩
    refine ⟨⟨?_, ?_⟩, ⟨heqs0_iff.mpr he0', hcopy_iff.mpr rfl⟩, ?_⟩
    · refine (CNF.eval_eq_true_iff _ _).mpr fun c hc ↦ ?_
      obtain ⟨qNat, hqR, rfl⟩ := List.mem_map.mp hc
      let q : Fin L := ⟨qNat, List.mem_range.mp hqR⟩
      have hj := hoccs_j q
      have hi := ((mem_eqClauseOccs_iff E.clauses occs[q.1]).mp (List.getElem_mem q.2)).2
      rw [List.getD_eq_getElem _ _ q.2, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]
      have hv_lt := hwf.1 (E.clauses[occs[q.1].1][occs[q.1].2]).1
        (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, _, List.getElem_mem hi⟩)
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval]
      rw [hτ_var _ hv_lt, hτ_g q]
      rcases (hallJ ⟨occs[q.1].1, hj⟩).1 with hfalse | hyf
      · have hl_f := (Clause.eval_eq_false_iff _ _).mp hfalse _ (List.getElem_mem hi)
        have hbool : ∀ a b c : Bool, a = !b → ((a == !b) || (c == false)) = true := by decide
        exact hbool _ _ _ hl_f
      · simp only [hyf, beq_self_eq_true, Bool.or_true]
    · refine (CNF.eval_flatMap_eq_true_iff _ _ _).mpr fun jNat hjR ↦ ?_
      let j : Fin m := ⟨jNat, List.mem_range.mp hjR⟩
      refine (CNF.eval_eq_true_iff _ _).mpr fun c hc ↦ ?_
      obtain ⟨tNat, htR, rfl⟩ := List.mem_map.mp hc
      let t : Fin r := ⟨tNat, List.mem_range.mp htR⟩
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval]
      rw [hτ_s j t, hτ_w j t]
      simp only [beq_true]
      exact (hallJ j).2 t
    · rw [List.all_flatMap, List.all_eq_true]
      intro jNat hjR
      let j : Fin m := ⟨jNat, List.mem_range.mp hjR⟩
      rw [List.all_map, List.all_eq_true]
      intro tNat htR
      let t : Fin r := ⟨tNat, List.mem_range.mp htR⟩
      dsimp only [Function.comp_apply]
      by_cases ht0 : tNat = 0
      · have hq0_mem : (jNat, 0) ∈ occs :=
          (mem_eqClauseOccs_iff E.clauses (jNat, 0)).mpr
            ⟨j.2, (hlen (E.clauses[jNat]'j.2) (List.getElem_mem j.2)).1⟩
        have hq0_lt : occs.idxOf (jNat, 0) < L := List.idxOf_lt_length_of_mem hq0_mem
        have hq0_get : occs[occs.idxOf (jNat, 0)]'hq0_lt = (jNat, 0) := List.getElem_idxOf hq0_lt
        have hsub0 : n + m + L + (jNat * r + 0) = n + m + L + (j.1 * r + t.1) := by
          dsimp only [j, t]; omega
        simp only [ht0, decide_true, ↓reduceIte, beq_iff_eq]
        rw [hsub0, hτ_g ⟨occs.idxOf (jNat, 0), hq0_lt⟩, hτ_s j t]
        exact congrArg y (Fin.ext (congrArg Prod.fst hq0_get))
      · have ht_prev : tNat - 1 < r := by have := List.mem_range.mp htR; omega
        simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
        rw [hτ_s j ⟨tNat - 1, ht_prev⟩, hτ_s j t]

theorem eqToTwoSAT_modelCount_mod (r : ℕ) {E : EqCNF} (hwf : E.WellFormed)
    (hlen : ∀ c ∈ E.clauses, 1 ≤ c.length ∧ c.length ≤ 3) :
    (eqToTwoSAT r E).modelCount ≡ E.modelCount [MOD 2 ^ r + 1] := by
  let n := E.numVars; let m := E.clauses.length
  let occs := eqClauseOccs E.clauses; let L := occs.length
  let N' := n + m + L + m * r + m * r
  let splitAssign := eqToTwoSATSplit n m L r
  let σNat (σ : Fin n → Bool) (v : ℕ) : Bool := if h : v < n then σ ⟨v, h⟩ else false
  have hoccs_j : ∀ q : Fin L, occs[q.1].1 < m :=
    fun q ↦ ((mem_eqClauseOccs_iff E.clauses occs[q.1]).mp (List.getElem_mem q.2)).1
  have heval_iff := eqToTwoSAT_eval_split_iff r hwf hlen
  -- Collapse g and s, then fiber over σ : Fin n → Bool
  have collapsedEquiv :
      {τ : Fin (eqToTwoSAT r E).numVars → Bool // (eqToTwoSAT r E).eval τ = true} ≃
      Σ σ : {σ : Fin n → Bool // (E.eqs.all fun p ↦ σNat σ p.1 == σNat σ p.2) = true},
        ∀ j : Fin m, {yw : Bool × (Fin r → Bool) //
          (E.clauses[j.1].eval (σNat σ.1) = false ∨ yw.1 = false) ∧
            ∀ t : Fin r, (yw.1 || yw.2 t) = true} :=
    { toFun := fun x ↦
        have h := (heval_iff (splitAssign x.1)).mp
          ((congrArg (eqToTwoSAT r E).eval (splitAssign.symm_apply_apply x.1)).trans x.2)
        ⟨⟨(splitAssign x.1).1, h.1⟩,
          fun j ↦ ⟨((splitAssign x.1).2.1 j, (splitAssign x.1).2.2.2.2 j), h.2.2.2 j⟩⟩
      invFun := fun ⟨⟨σ, heq⟩, F⟩ ↦
        let y := fun j ↦ (F j).1.1
        let w := fun j ↦ (F j).1.2
        let g := fun q : Fin L ↦ y ⟨occs[q.1].1, hoccs_j q⟩
        let s := fun j (_ : Fin r) ↦ y j
        ⟨splitAssign.symm (σ, y, g, s, w),
         (heval_iff (σ, y, g, s, w)).mpr ⟨heq, rfl, rfl, fun j ↦ (F j).2⟩⟩
      left_inv := fun ⟨τ, hτ⟩ ↦ by
        apply Subtype.ext; dsimp only
        have h := (heval_iff (splitAssign τ)).mp
          ((congrArg (eqToTwoSAT r E).eval (splitAssign.symm_apply_apply τ)).trans hτ)
        rcases hsp : splitAssign τ with ⟨σ, y, g, s, w⟩
        rw [hsp] at h
        have htup : (σ, y, (fun q : Fin L ↦ y ⟨occs[q.1].1, hoccs_j q⟩),
            (fun j (_ : Fin r) ↦ y j), w) = splitAssign τ := by
          rw [hsp]
          exact Prod.ext rfl (Prod.ext rfl (Prod.ext h.2.1.symm (Prod.ext h.2.2.1.symm rfl)))
        exact (congrArg splitAssign.symm htup).trans (splitAssign.symm_apply_apply τ)
      right_inv := fun ⟨⟨σ, heq⟩, F⟩ ↦ by
        dsimp only
        have hri := splitAssign.apply_symm_apply
          (σ, fun j ↦ (F j).1.1, fun q ↦ (F ⟨occs[q.1].1, hoccs_j q⟩).1.1,
           fun j _ ↦ (F j).1.1, fun j ↦ (F j).1.2)
        refine Sigma.ext (Subtype.ext (congrArg Prod.fst hri)) ?_
        refine Function.hfunext rfl fun j₁ j₂ hj ↦ ?_
        subst hj
        refine (Subtype.heq_iff_coe_eq fun yw ↦ ?_).mpr ?_
        · dsimp only; rw [congrArg Prod.fst hri]
        · exact Prod.ext
            (congrFun (congrArg (Prod.fst ∘ Prod.snd) hri) j₁)
            (congrFun (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hri) j₁) }
  have hmc_lhs : (eqToTwoSAT r E).modelCount =
      Fintype.card {τ : Fin (eqToTwoSAT r E).numVars → Bool // (eqToTwoSAT r E).eval τ = true} :=
    (Fintype.card_subtype (fun τ : Fin (eqToTwoSAT r E).numVars → Bool ↦
      (eqToTwoSAT r E).eval τ = true)).symm
  rw [hmc_lhs, Fintype.card_congr collapsedEquiv, Fintype.card_sigma]
  simp_rw [Fintype.card_pi, card_powSucc_hub]
  have hprod_mod : ∀ σ : {σ : Fin n → Bool //
      (E.eqs.all fun p ↦ σNat σ p.1 == σNat σ p.2) = true},
      (∏ j : Fin m, if E.clauses[j.1].eval (σNat σ.1) then 1 else 2 ^ r + 1) ≡
        (if E.eval σ.1 then 1 else 0) [MOD 2 ^ r + 1] := by
    intro ⟨σ, heq⟩
    have hev_eq : E.eval σ = E.clauses.eval (σNat σ) := by
      rw [EqCNF.eval_eq_and, heq, Bool.and_true]
    rw [hev_eq]
    by_cases hcs : E.clauses.eval (σNat σ) = true
    · rw [ite_eq_left hcs]
      have hall_j : ∀ j : Fin m, E.clauses[j.1].eval (σNat σ) = true :=
        fun j ↦ (CNF.eval_eq_true_iff _ _).mp hcs _ (List.getElem_mem j.2)
      simp [hall_j, Nat.ModEq]
    · rw [ite_eq_right hcs]
      have hnot : ¬ ∀ c ∈ E.clauses, c.eval (σNat σ) = true := mt (CNF.eval_eq_true_iff _ _).mpr hcs
      push Not at hnot
      obtain ⟨c, hc, hcf⟩ := hnot
      obtain ⟨jNat, hj, rfl⟩ := List.getElem_of_mem hc
      have hdvd := Finset.dvd_prod_of_mem
        (fun j : Fin m ↦ if E.clauses[j.1].eval (σNat σ) then 1 else 2 ^ r + 1)
        (Finset.mem_univ (⟨jNat, hj⟩ : Fin m))
      simp only [Bool.eq_false_iff.mpr hcf, Bool.false_eq_true, ↓reduceIte] at hdvd
      exact Nat.modEq_zero_iff_dvd.mpr hdvd
  have hsum_mod : ∀ S : Finset {σ : Fin n → Bool //
      (E.eqs.all fun p ↦ σNat σ p.1 == σNat σ p.2) = true},
      (∑ σ ∈ S, ∏ j : Fin m, if E.clauses[j.1].eval (σNat σ.1) then 1 else 2 ^ r + 1) ≡
        (∑ σ ∈ S, if E.eval σ.1 then 1 else 0) [MOD 2 ^ r + 1] := by
    intro S; induction S using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (hprod_mod a).add ih
  refine (hsum_mod Finset.univ).trans ?_
  have hrhs :
      (∑ σ : {σ : Fin n → Bool // (E.eqs.all fun p ↦ σNat σ p.1 == σNat σ p.2) = true},
        if E.eval σ.1 then 1 else 0) = E.modelCount := by
    rw [EqCNF.modelCount_eq_card, Finset.card_filter]
    let p : (Fin n → Bool) → Prop := fun σ ↦ (E.eqs.all fun q ↦ σNat σ q.1 == σNat σ q.2) = true
    have h1 : (∑ σ : {σ // p σ}, if E.eval σ.1 = true then 1 else 0) =
        ∑ σ ∈ Finset.univ.filter p, if E.eval σ = true then 1 else 0 :=
      (Finset.sum_subtype (p := p) (Finset.univ.filter p)
        (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (fun σ ↦ if E.eval σ = true then 1 else 0)).symm
    exact h1.trans (Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hnot ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      by_cases hev : E.eval σ = true
      · exact (hnot ((Bool.and_eq_true _ _).mp hev).2).elim
      · simp [hev])
  rw [hrhs]

end Papers.arxiv_2304_02524

end
