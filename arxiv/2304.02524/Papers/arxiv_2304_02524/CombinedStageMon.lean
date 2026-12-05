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

public import Papers.arxiv_2304_02524.CombinedStageMonSpec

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
# Appendix B.2 (Theorem 7, Stage 3, Part 2): Planarity and Modular Count of `eqToMonotone`

Proves straight-line planarity (`eqToMonotone_isStraightLinePlanar`) and modular model-count
preservation (`eqToMonotone_modelCount_mod`) of `eqToMonotone`.
-/
public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity PaperLib.SimpleGraph
  Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Negative-Literal Occurrences and `eqToMonotone` Compiler -/

/-! ### 3. Straight-Line Planarity of `eqToMonotone` -/

private lemma eqToMonotone_baseEqs_length (E : EqCNF) :
    ((List.range (eqNegOccs E.clauses).length).flatMap fun e ↦
      let ji := (eqNegOccs E.clauses).getD e (0, 0)
      let xOrig := ((E.clauses.getD ji.1 []).getD ji.2 (0, false)).1
      [(xOrig, E.numVars + 3 * e + 1), (E.numVars + 3 * e + 2, E.numVars + 3 * e)]).length =
      2 * (eqNegOccs E.clauses).length := by
  rw [List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
    smul_eq_mul, List.length_range]
  ring

private lemma eqToMonotone_clauses_length (r : ℕ) (E : EqCNF) :
    (eqToMonotone r E).clauses.length =
      E.clauses.length + (eqNegOccs E.clauses).length + 2 * ((eqNegOccs E.clauses).length * r) := by
  rw [eqToMonotone_clauses]; dsimp only
  have hr_len : ((List.range (eqNegOccs E.clauses).length).flatMap fun e ↦
      (List.range r).flatMap fun t ↦
        let rb := E.numVars + 3 * (eqNegOccs E.clauses).length + 4 * (e * r + t)
        ([[(rb, true), (rb + 1, true)], [(rb + 2, true), (rb + 3, true)]] : CNF ℕ)).length =
      2 * ((eqNegOccs E.clauses).length * r) := by
    rw [List.length_flatMap]
    have h1 : ∀ e, ((List.range r).flatMap fun t ↦
        let rb := E.numVars + 3 * (eqNegOccs E.clauses).length + 4 * (e * r + t)
        ([[(rb, true), (rb + 1, true)], [(rb + 2, true), (rb + 3, true)]] : CNF ℕ)).length =
        2 * r := fun _ ↦ by
      rw [List.length_flatMap]
      simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
        smul_eq_mul, List.length_range]
      ring
    simp only [h1, List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]; ring
  simp only [List.length_append, List.length_map, List.length_range]
  rw [hr_len]

private lemma eqToMonotone_eqs_length (r : ℕ) (E : EqCNF) :
    (eqToMonotone r E).eqs.length =
      E.eqs.length + 2 * (eqNegOccs E.clauses).length + 3 * ((eqNegOccs E.clauses).length * r) := by
  rw [eqToMonotone_eqs]; dsimp only
  have hr_len : ((List.range (eqNegOccs E.clauses).length).flatMap fun e ↦
      (List.range r).flatMap fun t ↦
        let rb := E.numVars + 3 * (eqNegOccs E.clauses).length + 4 * (e * r + t)
        let rbPrev := E.numVars + 3 * (eqNegOccs E.clauses).length + 4 * (e * r + (t - 1))
        [(if decide (t = 0) then E.numVars + 3 * e + 1 else rbPrev, rb),
         (rb + 1, rb + 2),
         (rb + 3, if decide (t = 0) then E.numVars + 3 * e + 2 else rbPrev + 3)]).length =
      3 * ((eqNegOccs E.clauses).length * r) := by
    rw [List.length_flatMap]
    have h1 : ∀ e, ((List.range r).flatMap fun t ↦
        let rb := E.numVars + 3 * (eqNegOccs E.clauses).length + 4 * (e * r + t)
        let rbPrev := E.numVars + 3 * (eqNegOccs E.clauses).length + 4 * (e * r + (t - 1))
        [(if decide (t = 0) then E.numVars + 3 * e + 1 else rbPrev, rb),
         (rb + 1, rb + 2),
         (rb + 3, if decide (t = 0) then E.numVars + 3 * e + 2 else rbPrev + 3)]).length =
        3 * r := fun _ ↦ by
      rw [List.length_flatMap]
      simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
        smul_eq_mul, List.length_range]
      ring
    simp only [h1, List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]; ring
  simp only [List.length_append]
  rw [eqToMonotone_baseEqs_length E, hr_len]

private def eqToMonotoneEmb (r : ℕ) (E : EqCNF) (M : ℕ)
    (hM : M = (eqNegOccs E.clauses).length) :
    Fin (eqToMonotone r E).numVars ⊕
        (Fin (eqToMonotone r E).clauses.length ⊕ Fin (eqToMonotone r E).eqs.length) →
      (Fin E.numVars ⊕ (Fin E.clauses.length ⊕ Fin E.eqs.length)) ⊕ (Fin M × Fin (6 + 9 * r))
  | Sum.inl w =>
    let n := E.numVars; let L := (eqNegOccs E.clauses).length
    if h0 : w.1 < n then Sum.inl (Sum.inl ⟨w.1, h0⟩)
    else if h1 : w.1 < n + 3 * L then
      let e := (w.1 - n) / 3
      let s := (w.1 - n) % 3
      Sum.inr (⟨e, by rw [hM]; omega⟩,
        ⟨if s = 0 then 5 else if s = 1 then 1 else 3, by split_ifs <;> omega⟩)
    else
      let rem := w.1 - (n + 3 * L)
      let idx := rem / 4
      let s := rem % 4
      have hidx : idx < L * r := by
        have := w.2; change w.1 < n + 3 * L + 4 * (L * r) at this; omega
      have hr0 : 0 < r := by by_contra hc; simp [Nat.eq_zero_of_not_pos hc] at hidx
      Sum.inr (⟨idx / r, by rw [hM]; exact (Nat.div_lt_iff_lt_mul hr0).mpr hidx⟩,
        ⟨6 + 9 * (idx % r) + (2 * s + 1), by have := Nat.mod_lt idx hr0; omega⟩)
  | Sum.inr (Sum.inl c) =>
    let m := E.clauses.length; let L := (eqNegOccs E.clauses).length
    if hc0 : c.1 < m then Sum.inl (Sum.inr (Sum.inl ⟨c.1, hc0⟩))
    else if hc1 : c.1 < m + L then
      Sum.inr (⟨c.1 - m, by rw [hM]; omega⟩, ⟨2, by omega⟩)
    else
      let rem := c.1 - (m + L)
      let idx := rem / 2
      let s := rem % 2
      have hidx : idx < L * r := by
        have := Nat.lt_of_lt_of_eq c.2 (eqToMonotone_clauses_length r E)
        dsimp only [m, L] at *; omega
      have hr0 : 0 < r := by by_contra hc; simp [Nat.eq_zero_of_not_pos hc] at hidx
      Sum.inr (⟨idx / r, by rw [hM]; exact (Nat.div_lt_iff_lt_mul hr0).mpr hidx⟩,
        ⟨6 + 9 * (idx % r) + (4 * s + 2), by have := Nat.mod_lt idx hr0; omega⟩)
  | Sum.inr (Sum.inr q) =>
    let L := (eqNegOccs E.clauses).length
    if hq0 : q.1 < E.eqs.length then Sum.inl (Sum.inr (Sum.inr ⟨q.1, hq0⟩))
    else if hq1 : q.1 < E.eqs.length + 2 * L then
      let rem := q.1 - E.eqs.length
      Sum.inr (⟨rem / 2, by rw [hM]; omega⟩, ⟨4 * (rem % 2), by omega⟩)
    else
      let rem := q.1 - (E.eqs.length + 2 * L)
      let idx := rem / 3
      let s := rem % 3
      have hidx : idx < L * r := by
        have := Nat.lt_of_lt_of_eq q.2 (eqToMonotone_eqs_length r E)
        dsimp only [L] at *; omega
      have hr0 : 0 < r := by by_contra hc; simp [Nat.eq_zero_of_not_pos hc] at hidx
      Sum.inr (⟨idx / r, by rw [hM]; exact (Nat.div_lt_iff_lt_mul hr0).mpr hidx⟩,
        ⟨6 + 9 * (idx % r) + 4 * s, by have := Nat.mod_lt idx hr0; omega⟩)

private lemma eqToMonotoneEmb_injective (r : ℕ) (E : EqCNF) (M : ℕ)
    (hM : M = (eqNegOccs E.clauses).length) :
    Function.Injective (eqToMonotoneEmb r E M hM) := by
  let n := E.numVars; let m := E.clauses.length; let L := (eqNegOccs E.clauses).length
  let V₀ := Fin n ⊕ (Fin m ⊕ Fin E.eqs.length)
  let code : V₀ ⊕ (Fin M × Fin (6 + 9 * r)) → ℕ × ℕ
    | Sum.inl (Sum.inl w) => (0, w.1)
    | Sum.inl (Sum.inr (Sum.inl c)) => (1, c.1)
    | Sum.inl (Sum.inr (Sum.inr q)) => (2, q.1)
    | Sum.inr (e, k) =>
      if k.1 < 6 then
        if k.1 = 5 then (0, n + 3 * e.1)
        else if k.1 = 1 then (0, n + 3 * e.1 + 1)
        else if k.1 = 3 then (0, n + 3 * e.1 + 2)
        else if k.1 = 2 then (1, m + e.1)
        else if k.1 = 0 then (2, E.eqs.length + 2 * e.1)
        else (2, E.eqs.length + 2 * e.1 + 1)
      else
        let t := (k.1 - 6) / 9
        let u := (k.1 - 6) % 9
        let idx := e.1 * r + t
        if u % 2 = 1 then (0, n + 3 * L + 4 * idx + u / 2)
        else if u % 4 = 2 then (1, m + L + 2 * idx + u / 4)
        else (2, E.eqs.length + 2 * L + 3 * idx + u / 4)
  have hcode : ∀ z, code (eqToMonotoneEmb r E M hM z) =
      match z with
      | Sum.inl w => (0, w.1)
      | Sum.inr (Sum.inl c) => (1, c.1)
      | Sum.inr (Sum.inr q) => (2, q.1) := by
    rintro (w | (c | q))
    · dsimp only [eqToMonotoneEmb]
      by_cases h0 : w.1 < n
      · rw [dite_eq_left h0]
      · by_cases h1 : w.1 < n + 3 * L
        · rw [dite_eq_right h0, dite_eq_left h1]; dsimp only [code, n, L]
          have hmod3 : (w.1 - E.numVars) % 3 = 0 ∨ (w.1 - E.numVars) % 3 = 1 ∨
              (w.1 - E.numVars) % 3 = 2 := by omega
          rcases hmod3 with hmod | hmod | hmod <;> simp [hmod] <;> omega
        · rw [dite_eq_right h0, dite_eq_right h1]; dsimp only [code, n, L]
          set rem := w.1 - (E.numVars + 3 * (eqNegOccs E.clauses).length)
          set idx := rem / 4
          set s := rem % 4
          have hnot6 : ¬ (6 + 9 * (idx % r) + (2 * s + 1) < 6) := by omega
          have ht_eq : (6 + 9 * (idx % r) + (2 * s + 1) - 6) / 9 = idx % r := by omega
          have hu_eq : (6 + 9 * (idx % r) + (2 * s + 1) - 6) % 9 = 2 * s + 1 := by omega
          have hodd : (2 * s + 1) % 2 = 1 := by omega
          have hdiv2 : (2 * s + 1) / 2 = s := by omega
          rw [ite_eq_right hnot6, ht_eq, hu_eq, ite_eq_left hodd, hdiv2]
          congr 1
          rw [mul_comm (idx / r) r, Nat.div_add_mod idx r]
          dsimp only [n, L] at h1; omega
    · dsimp only [eqToMonotoneEmb]
      by_cases hc0 : c.1 < m
      · rw [dite_eq_left hc0]
      · by_cases hc1 : c.1 < m + L
        · rw [dite_eq_right hc0, dite_eq_left hc1]; dsimp only [code]; simp; omega
        · rw [dite_eq_right hc0, dite_eq_right hc1]; dsimp only [code, m, L]
          set rem := c.1 - (E.clauses.length + (eqNegOccs E.clauses).length)
          set idx := rem / 2
          set s := rem % 2
          have hnot6 : ¬ (6 + 9 * (idx % r) + (4 * s + 2) < 6) := by omega
          have ht_eq : (6 + 9 * (idx % r) + (4 * s + 2) - 6) / 9 = idx % r := by omega
          have hu_eq : (6 + 9 * (idx % r) + (4 * s + 2) - 6) % 9 = 4 * s + 2 := by omega
          have heven : ¬ ((4 * s + 2) % 2 = 1) := by omega
          have hm4 : (4 * s + 2) % 4 = 2 := by omega
          have hd4 : (4 * s + 2) / 4 = s := by omega
          rw [ite_eq_right hnot6, ht_eq, hu_eq, ite_eq_right heven, ite_eq_left hm4, hd4]
          congr 1
          rw [mul_comm (idx / r) r, Nat.div_add_mod idx r]
          dsimp only [m, L] at hc1; omega
    · dsimp only [eqToMonotoneEmb]
      by_cases hq0 : q.1 < E.eqs.length
      · rw [dite_eq_left hq0]
      · by_cases hq1 : q.1 < E.eqs.length + 2 * L
        · rw [dite_eq_right hq0, dite_eq_left hq1]; dsimp only [code]
          have hmod2 : (q.1 - E.eqs.length) % 2 = 0 ∨ (q.1 - E.eqs.length) % 2 = 1 := by omega
          rcases hmod2 with hmod | hmod <;> simp [hmod] <;> omega
        · rw [dite_eq_right hq0, dite_eq_right hq1]; dsimp only [code, L]
          set rem := q.1 - (E.eqs.length + 2 * (eqNegOccs E.clauses).length)
          set idx := rem / 3
          set s := rem % 3
          have hnot6 : ¬ (6 + 9 * (idx % r) + 4 * s < 6) := by omega
          have ht_eq : (6 + 9 * (idx % r) + 4 * s - 6) / 9 = idx % r := by omega
          have hu_eq : (6 + 9 * (idx % r) + 4 * s - 6) % 9 = 4 * s := by omega
          have heven : ¬ ((4 * s) % 2 = 1) := by omega
          have hm4 : ¬ ((4 * s) % 4 = 2) := by omega
          have hd4 : (4 * s) / 4 = s := by omega
          rw [ite_eq_right hnot6, ht_eq, hu_eq, ite_eq_right heven, ite_eq_right hm4, hd4]
          congr 1
          rw [mul_comm (idx / r) r, Nat.div_add_mod idx r]
          dsimp only [L] at hq1; omega
  intro z₁ z₂ heq
  have hc := (hcode z₁).symm.trans ((congrArg code heq).trans (hcode z₂))
  rcases z₁ with w₁ | (c₁ | q₁) <;> rcases z₂ with w₂ | (c₂ | q₂) <;>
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

theorem eqToMonotone_isStraightLinePlanar (r : ℕ) {E : EqCNF}
    (hnd : E.clauses.vars.Nodup) (hsl : E.IsStraightLinePlanar) :
    (eqToMonotone r E).IsStraightLinePlanar := by
  have hwf := hsl.1
  refine ⟨eqToMonotone_wellFormed r hwf, ?_⟩
  let n := E.numVars
  let m := E.clauses.length
  let negs := eqNegOccs E.clauses
  let L := negs.length
  have hnd_occs : (eqClauseOccs E.clauses |>.map fun p ↦
      ((E.clauses.getD p.1 []).getD p.2 (0, false)).1).Nodup :=
    map_eqClauseOccs_vars E.clauses ▸ hnd
  let V₀ := Fin n ⊕ (Fin m ⊕ Fin E.eqs.length)
  have hnegs_spec : ∀ e : Fin L,
      ∃ (hj : negs[e.1].1 < m) (hi : negs[e.1].2 < (E.clauses[negs[e.1].1]'hj).length),
        ((E.clauses[negs[e.1].1]'hj)[negs[e.1].2]'hi).2 = false :=
    fun e ↦ (mem_eqNegOccs_iff E.clauses negs[e.1]).mp (List.getElem_mem e.2)
  let negVar (e : Fin L) : Fin n :=
    let hj := (hnegs_spec e).1
    let hi := (hnegs_spec e).2.1
    ⟨((E.clauses[negs[e.1].1]'hj)[negs[e.1].2]'hi).1,
     hwf.1 _ (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, _, List.getElem_mem hi⟩)⟩
  let negEdges : List (V₀ × V₀) :=
    (List.finRange L).map fun e ↦
      (Sum.inl (negVar e), Sum.inr (Sum.inl ⟨negs[e.1].1, (hnegs_spec e).1⟩))
  have hneg_len : negEdges.length = L := by simp [negEdges]
  have hneg_adj : ∀ p ∈ negEdges, E.bipartiteGraph.Adj p.1 p.2 := by
    intro p hp
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
    change (negVar e).1 ∈ clauseVars (E.clauses[negs[e.1].1]'(hnegs_spec e).1)
    exact List.mem_map.mpr ⟨_, List.getElem_mem (hnegs_spec e).2.1, rfl⟩
  have hneg_nd : (negEdges.map fun p ↦ s(p.1, p.2)).Nodup := by
    rw [List.map_map, List.nodup_map_iff_inj_on (List.nodup_finRange L)]
    intro e₁ _ e₂ _ heq
    dsimp only [Function.comp_apply] at heq
    rcases Sym2.eq_iff.mp heq with ⟨hv_eq, _⟩ | ⟨himp, _⟩
    · have hv12 : (negVar e₁).1 = (negVar e₂).1 := Fin.mk.inj (Sum.inl.inj hv_eq)
      have hsub : List.Sublist negs (eqClauseOccs E.clauses) := List.filter_sublist
      have hnd_negs := (hsub.map _).nodup hnd_occs
      have hmap_eq : ((List.finRange L).map fun e ↦ (negVar e).1) =
          negs.map fun p ↦ ((E.clauses.getD p.1 []).getD p.2 (0, false)).1 := by
        refine List.ext_getElem (by simp [L]) fun k hk1 _ ↦ ?_
        simp only [List.length_map, List.length_finRange] at hk1
        simp only [List.getElem_map, List.getElem_finRange]
        have hj := (hnegs_spec ⟨k, hk1⟩).1
        have hi := (hnegs_spec ⟨k, hk1⟩).2.1
        rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]
        rfl
      rw [← hmap_eq] at hnd_negs
      exact (List.nodup_map_iff_inj_on (List.nodup_finRange L)).mp hnd_negs
        e₁ (List.mem_finRange _) e₂ (List.mem_finRange _) hv12
    · cases himp
  let G := multiNotLadderGraph E.bipartiteGraph negEdges r
  have hG : PaperLib.SimpleGraph.HasStraightLineDrawing G :=
    isStraightLinePlanar_multiNotLadder hsl.2 r negEdges hneg_adj hneg_nd
  set E' := eqToMonotone r E
  have hget_eq : ∀ {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) {i₁ i₂ : ℕ} (hi_eq : i₁ = i₂)
      (hi : i₁ < l₁.length), l₁[i₁]'hi = l₂[i₂]'(hi_eq ▸ h ▸ hi) := by
    rintro _ _ _ rfl _ _ rfl _; rfl
  have hb_eq_len := eqToMonotone_baseEqs_length E
  have hC' : E'.clauses.length = m + L + 2 * (L * r) := eqToMonotone_clauses_length r E
  have hQ' : E'.eqs.length = E.eqs.length + 2 * L + 3 * (L * r) := eqToMonotone_eqs_length r E
  let emb := eqToMonotoneEmb r E negEdges.length hneg_len
  have hemb_inj : Function.Injective emb := eqToMonotoneEmb_injective r E negEdges.length hneg_len
  -- Helper: `notLadderInternalAdj r` holds along any rung `t < r`
  have hdir_le : ∀ {t r' i j : ℕ}, t ≤ r' → notLadderDirEdge t i j → notLadderDirEdge r' i j := by
    intro t r' i j hle hd
    induction hle with
    | refl => exact hd
    | step _ ih => exact Or.inl ih
  have hadj_base : ∀ {i j : ℕ}, i < 5 → j = i + 1 → notLadderInternalAdj r i j :=
    fun hi hj ↦ Or.inl (hdir_le (Nat.zero_le r) ⟨hi, hj⟩)
  have hadj_rung_x : ∀ {t : ℕ}, t < r →
      notLadderInternalAdj r (notLadderXTop t) (6 + 9 * t) :=
    fun ht ↦ Or.inl (hdir_le ht (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hadj_rung_step : ∀ {t s : ℕ}, t < r → s < 8 →
      notLadderInternalAdj r (6 + 9 * t + s) (6 + 9 * t + s + 1) :=
    fun ht hs ↦ Or.inl (hdir_le ht (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩))))
  have hadj_rung_u : ∀ {t : ℕ}, t < r →
      notLadderInternalAdj r (6 + 9 * t + 8) (notLadderUTop t) :=
    fun ht ↦ Or.inl (hdir_le ht (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have hadj_symm : ∀ {i j : ℕ}, notLadderInternalAdj r i j → notLadderInternalAdj r j i :=
    fun h ↦ h.symm
  have hxtop_eq : ∀ k, k ≠ 0 → notLadderXTop k = 6 + 9 * (k - 1) + 1 := by
    rintro (_ | k) hk; exacts [(hk rfl).elim, rfl]
  have hutop_eq : ∀ k, k ≠ 0 → notLadderUTop k = 6 + 9 * (k - 1) + 7 := by
    rintro (_ | k) hk; exacts [(hk rfl).elim, rfl]
  refine (isStraightLinePlanar_comap_injective hG hemb_inj).mono ?_
  have hcheck : ∀ (w : Fin E'.numVars) (u : Fin E'.clauses.length ⊕ Fin E'.eqs.length),
      E'.bipartiteGraph.Adj (Sum.inl w) (Sum.inr u) →
        G.Adj (emb (Sum.inl w)) (emb (Sum.inr u)) := by
    intro w u hadj
    -- Helper to compute `emb (Sum.inl w)` on the 3 base and 4 rung variable slots
    have hemb_uOut : ∀ (e : ℕ) (he : e < L) (hw : w.1 = n + 3 * e),
        emb (Sum.inl w) = Sum.inr (⟨e, hneg_len ▸ he⟩, ⟨5, by omega⟩) := fun e he hw ↦ by
      dsimp only [n, L, negs] at he hw
      dsimp only [emb, eqToMonotoneEmb]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; refine Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext ?_)
      have hm0 : (w.1 - E.numVars) % 3 = 0 := by omega
      simp [hm0]
    have hemb_x0 : ∀ (e : ℕ) (he : e < L) (hw : w.1 = n + 3 * e + 1),
        emb (Sum.inl w) = Sum.inr (⟨e, hneg_len ▸ he⟩, ⟨1, by omega⟩) := fun e he hw ↦ by
      dsimp only [n, L, negs] at he hw
      dsimp only [emb, eqToMonotoneEmb]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; refine Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext ?_)
      have hm1 : (w.1 - E.numVars) % 3 = 1 := by omega
      simp [hm1]
    have hemb_u0 : ∀ (e : ℕ) (he : e < L) (hw : w.1 = n + 3 * e + 2),
        emb (Sum.inl w) = Sum.inr (⟨e, hneg_len ▸ he⟩, ⟨3, by omega⟩) := fun e he hw ↦ by
      dsimp only [n, L, negs] at he hw
      dsimp only [emb, eqToMonotoneEmb]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; refine Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext ?_)
      have hm2 : (w.1 - E.numVars) % 3 = 2 := by omega
      simp [hm2]
    have hemb_rungVar : ∀ (e t s : ℕ) (he : e < L) (ht : t < r) (hs : s < 4)
        (hw : w.1 = n + 3 * L + 4 * (e * r + t) + s),
        emb (Sum.inl w) =
          Sum.inr (⟨e, hneg_len ▸ he⟩, ⟨6 + 9 * t + (2 * s + 1), by omega⟩) :=
      fun e t s he ht hs hw ↦ by
        dsimp only [n, L, negs] at he hw
        have hr0 : 0 < r := by omega
        dsimp only [emb, eqToMonotoneEmb]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        have hrem_d : (w.1 - (E.numVars + 3 * (eqNegOccs E.clauses).length)) / 4 = t + r * e := by
          have : w.1 - (E.numVars + 3 * (eqNegOccs E.clauses).length) = s + 4 * (t + r * e) := by
            have := mul_comm e r; omega
          rw [this, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hs, zero_add]
        have hrem_m : (w.1 - (E.numVars + 3 * (eqNegOccs E.clauses).length)) % 4 = s := by
          have : w.1 - (E.numVars + 3 * (eqNegOccs E.clauses).length) = s + 4 * (e * r + t) := by
            omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
        have hd_e : ((w.1 - (E.numVars + 3 * (eqNegOccs E.clauses).length)) / 4) / r = e := by
          rw [hrem_d, Nat.add_mul_div_left _ _ hr0, Nat.div_eq_of_lt ht, zero_add]
        have hm_t : ((w.1 - (E.numVars + 3 * (eqNegOccs E.clauses).length)) / 4) % r = t := by
          rw [hrem_d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
        congr 1; exact Prod.ext (Fin.ext hd_e) (Fin.ext (by simp [hm_t, hrem_m]))
    rcases u with c | q
    · change w.1 ∈ clauseVars (E'.clauses[c.1]) at hadj
      by_cases hc0 : c.1 < m
      · have hcl_eq : E'.clauses[c.1] =
            (List.range E.clauses[c.1].length).map fun i ↦
              let lit := E.clauses[c.1].getD i (0, true)
              if lit.2 then (lit.1, true) else (n + 3 * negs.idxOf (c.1, i), true) := by
          dsimp only [E']
          refine (hget_eq (eqToMonotone_clauses r E) rfl _).trans ?_; dsimp only
          refine (List.getElem_append_left (i := c.1) (by
            simp only [List.length_append, List.length_map, List.length_range]; omega)).trans ?_
          refine (List.getElem_append_left (i := c.1) (by
            simp only [List.length_map, List.length_range]; exact hc0)).trans ?_
          rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hc0]
        rw [hcl_eq, clauseVars_eq_map, List.map_map] at hadj
        obtain ⟨i, hiR, hw_eq⟩ := List.mem_map.mp hadj
        have hi : i < E.clauses[c.1].length := List.mem_range.mp hiR
        dsimp only [Function.comp_apply] at hw_eq
        rw [List.getD_eq_getElem _ _ hi] at hw_eq
        have hemb_c : emb (Sum.inr (Sum.inl c)) = Sum.inl (Sum.inr (Sum.inl ⟨c.1, hc0⟩)) := by
          dsimp only [emb, eqToMonotoneEmb]; rw [dite_eq_left hc0]
        rw [hemb_c]
        by_cases hpol : (E.clauses[c.1][i]).2 = true
        · rw [ite_eq_left hpol] at hw_eq
          have hw_v : w.1 = (E.clauses[c.1][i]).1 := hw_eq.symm
          have hwn : w.1 < n := hw_v ▸ hwf.1 (E.clauses[c.1][i]).1
            (CNF.mem_vars.mpr ⟨_, List.getElem_mem hc0, _, List.getElem_mem hi⟩)
          have hemb_w : emb (Sum.inl w) = Sum.inl (Sum.inl ⟨w.1, hwn⟩) := by
            dsimp only [emb, eqToMonotoneEmb]; rw [dite_eq_left hwn]
          rw [hemb_w]
          refine ⟨?_, fun p hp hs ↦ ?_⟩
          · change w.1 ∈ clauseVars (E.clauses[c.1])
            rw [hw_v]
            exact List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩
          obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
          rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, _⟩
          · have hv_e : w.1 = (negVar e).1 := Fin.mk.inj (Sum.inl.inj h1)
            have hp1_mem : (c.1, i) ∈ eqClauseOccs E.clauses :=
              (mem_eqClauseOccs_iff E.clauses (c.1, i)).mpr ⟨hc0, hi⟩
            have hp2_mem : negs[e.1] ∈ eqClauseOccs E.clauses :=
              (mem_eqClauseOccs_iff E.clauses negs[e.1]).mpr
                ⟨(hnegs_spec e).1, (hnegs_spec e).2.1⟩
            have hp_eq := (List.nodup_map_iff_inj_on (nodup_eqClauseOccs E.clauses)).mp hnd_occs
              (c.1, i) hp1_mem negs[e.1] hp2_mem (by
                have hj_e := (hnegs_spec e).1; have hi_e := (hnegs_spec e).2.1
                rw [List.getD_eq_getElem _ _ hc0, List.getD_eq_getElem _ _ hi,
                  List.getD_eq_getElem _ _ hj_e, List.getD_eq_getElem _ _ hi_e]
                exact hw_v.symm.trans hv_e)
            have hpol_eq : ∀ {a₁ b₁ a₂ b₂ : ℕ}
                (ha₁ : a₁ < m) (hb₁ : b₁ < (E.clauses[a₁]'ha₁).length)
                (ha₂ : a₂ < m) (hb₂ : b₂ < (E.clauses[a₂]'ha₂).length),
                a₁ = a₂ → b₁ = b₂ →
                  ((E.clauses[a₁]'ha₁)[b₁]'hb₁).2 = ((E.clauses[a₂]'ha₂)[b₂]'hb₂).2 := by
              rintro _ _ _ _ _ _ _ _ rfl rfl; rfl
            have hp_pol := hpol_eq hc0 hi (hnegs_spec e).1 (hnegs_spec e).2.1
              (congrArg Prod.fst hp_eq) (congrArg Prod.snd hp_eq)
            rw [hpol, (hnegs_spec e).2.2] at hp_pol; cases hp_pol
          · cases h1
        · rw [ite_eq_right hpol] at hw_eq
          have hm_neg : (c.1, i) ∈ negs :=
            (mem_eqNegOccs_iff E.clauses (c.1, i)).mpr ⟨hc0, hi, Bool.eq_false_iff.mpr hpol⟩
          let e := negs.idxOf (c.1, i)
          have he : e < L := List.idxOf_lt_length_of_mem hm_neg
          have hget_e : negs[e]'he = (c.1, i) := List.getElem_idxOf he
          rw [hemb_uOut e he hw_eq.symm]
          refine Or.inr ⟨?_, rfl⟩
          dsimp only [negEdges]
          rw [List.getElem_map, List.getElem_finRange]
          exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (congrArg Prod.fst hget_e).symm)
      · by_cases hc1 : c.1 < m + L
        · let e := c.1 - m
          have he : e < L := by omega
          have hcl_eq : E'.clauses[c.1] = [(n + 3 * e + 1, true), (n + 3 * e + 2, true)] := by
            dsimp only [E']
            refine (hget_eq (eqToMonotone_clauses r E) rfl _).trans ?_; dsimp only
            refine (List.getElem_append_left (i := c.1) (by
              simp only [List.length_append, List.length_map, List.length_range]; exact hc1)).trans
              ?_
            refine (List.getElem_append_right (i := c.1) (by
              simp only [List.length_map, List.length_range]; omega)).trans ?_
            simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
            rfl
          rw [hcl_eq] at hadj
          have hemb_c : emb (Sum.inr (Sum.inl c)) =
            Sum.inr (⟨e, hneg_len ▸ he⟩, ⟨2, by omega⟩) := by
            dsimp only [emb, eqToMonotoneEmb]; rw [dite_eq_right hc0, dite_eq_left hc1]
          rw [hemb_c]
          simp only [clauseVars_cons, clauseVars_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hadj
          rcases hadj with hw1 | hw2
          · rw [hemb_x0 e he hw1]; exact ⟨rfl, hadj_base (i := 1) (by omega) rfl⟩
          · rw [hemb_u0 e he hw2]; exact ⟨rfl, hadj_symm (hadj_base (i := 2) (by omega) rfl)⟩
        · let rem := c.1 - (m + L)
          have hrem : rem < 2 * (L * r) := by have := Nat.lt_of_lt_of_eq c.2 hC'; omega
          let idx := rem / 2
          let s := rem % 2
          have hidx : idx < L * r := by omega
          have hr0 : 0 < r := by by_contra hc; simp [Nat.eq_zero_of_not_pos hc] at hidx
          let e := idx / r
          let t := idx % r
          have he : e < L := (Nat.div_lt_iff_lt_mul hr0).mpr hidx
          have ht : t < r := Nat.mod_lt idx hr0
          have hert_eq : e * r + t = idx := by
            dsimp only [e, t]; rw [mul_comm]; exact Nat.div_add_mod idx r
          have hcl_eq : E'.clauses[c.1] =
              if s = 0 then
                [(n + 3 * L + 4 * (e * r + t), true), (n + 3 * L + 4 * (e * r + t) + 1, true)]
              else
                [(n + 3 * L + 4 * (e * r + t) + 2, true),
                 (n + 3 * L + 4 * (e * r + t) + 3, true)] := by
            dsimp only [E']
            refine (hget_eq (eqToMonotone_clauses r E) rfl _).trans ?_; dsimp only
            refine (List.getElem_append_right (i := c.1) (by
              simp only [List.length_append, List.length_map, List.length_range]
              dsimp only [m, L, negs] at hc1; omega)).trans ?_
            have hfl : ((List.range L).flatMap fun e' ↦
                (List.range r).flatMap fun t' ↦
                  let rb := n + 3 * L + 4 * (e' * r + t')
                  ([[(rb, true), (rb + 1, true)], [(rb + 2, true), (rb + 3, true)]] : CNF ℕ)) =
                (List.range (L * r)).flatMap fun idx' ↦
                  let rb := n + 3 * L + 4 * idx'
                  ([[(rb, true), (rb + 1, true)], [(rb + 2, true), (rb + 3, true)]] : CNF ℕ) := by
              have h1 : ∀ e' : ℕ,
                  ((List.range r).flatMap fun t' ↦
                    let rb := n + 3 * L + 4 * (e' * r + t')
                    ([[(rb, true), (rb + 1, true)], [(rb + 2, true), (rb + 3, true)]] : CNF ℕ)) =
                  ((List.range r).map fun t' ↦ e' * r + t').flatMap fun idx' ↦
                    let rb := n + 3 * L + 4 * idx'
                    ([[(rb, true), (rb + 1, true)], [(rb + 2, true), (rb + 3, true)]] : CNF ℕ) :=
                fun _ ↦ by rw [List.flatMap_map]
              simp_rw [h1, ← List.flatMap_assoc]
              congr 1
              refine List.ext_getElem (by simp [List.length_flatMap, List.map_const'])
                fun k hk1 hk2 ↦ ?_
              simp only [List.length_range] at hk2
              rw [List.getElem_range, getElem_flatMap_range_range L r _ k hk2,
                mul_comm (k / r) r, Nat.div_add_mod k r]
            refine (hget_eq hfl (by
              simp only [List.length_append, List.length_map, List.length_range]; rfl) _).trans ?_
            rw [flatMap_pair_getElem (List.range (L * r)) _ _ rem (by simp [hrem])]
            simp only [List.getElem_range, hert_eq]
            rfl
          have hemb_c : emb (Sum.inr (Sum.inl c)) =
              Sum.inr (⟨e, hneg_len ▸ he⟩, ⟨6 + 9 * t + (4 * s + 2), by omega⟩) := by
            dsimp only [emb, eqToMonotoneEmb]; rw [dite_eq_right hc0, dite_eq_right hc1]
          rw [hemb_c]
          rw [hcl_eq] at hadj
          have hs2 : s = 0 ∨ s = 1 := by dsimp only [s]; omega
          rcases hs2 with hs | hs
          · simp only [hs, ↓reduceIte, clauseVars_cons, clauseVars_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hadj
            rcases hadj with hw0 | hw1
            · rw [hemb_rungVar e t 0 he ht (by decide) (by omega)]
              exact ⟨rfl, by simpa [hs] using hadj_rung_step ht (s := 1) (by omega)⟩
            · rw [hemb_rungVar e t 1 he ht (by decide) hw1]
              exact ⟨rfl, by simpa [hs] using hadj_symm (hadj_rung_step ht (s := 2) (by omega))⟩
          · simp only [hs, Nat.one_ne_zero, ↓reduceIte, clauseVars_cons, clauseVars_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hadj
            rcases hadj with hw2 | hw3
            · rw [hemb_rungVar e t 2 he ht (by decide) hw2]
              exact ⟨rfl, by simpa [hs] using hadj_rung_step ht (s := 5) (by omega)⟩
            · rw [hemb_rungVar e t 3 he ht (by decide) hw3]
              exact ⟨rfl, by simpa [hs] using hadj_symm (hadj_rung_step ht (s := 6) (by omega))⟩
    · change w.1 = (E'.eqs[q.1]).1 ∨ w.1 = (E'.eqs[q.1]).2 at hadj
      by_cases hq0 : q.1 < E.eqs.length
      · have heq_p : E'.eqs[q.1] = E.eqs[q.1] := by
          dsimp only [E']
          refine (hget_eq (eqToMonotone_eqs r E) rfl _).trans ?_; dsimp only
          refine (List.getElem_append_left (i := q.1) (by
            simp only [List.length_append]; omega)).trans ?_
          exact List.getElem_append_left (i := q.1) hq0
        rw [heq_p] at hadj
        have hp_wf := hwf.2 E.eqs[q.1] (List.getElem_mem hq0)
        have hwn : w.1 < n := by rcases hadj with h | h <;> omega
        dsimp only [emb, eqToMonotoneEmb]
        rw [dite_eq_left hwn, dite_eq_left hq0]
        refine ⟨hadj, fun p hp hs ↦ ?_⟩
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
        rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
        · cases Sum.inr.inj h2
        · cases h1
      · by_cases hq1 : q.1 < E.eqs.length + 2 * L
        · let rem := q.1 - E.eqs.length
          have hrem : rem < 2 * L := by omega
          let e := rem / 2
          let s := rem % 2
          have he : e < L := by omega
          have heq_p : E'.eqs[q.1] =
              if s = 0 then ((negVar ⟨e, he⟩).1, n + 3 * e + 1)
              else (n + 3 * e + 2, n + 3 * e) := by
            dsimp only [E']
            refine (hget_eq (eqToMonotone_eqs r E) rfl _).trans ?_; dsimp only
            refine (List.getElem_append_left (i := q.1) (by
              simp only [List.length_append]; rw [hb_eq_len]; exact hq1)).trans ?_
            refine (List.getElem_append_right (i := q.1) (Nat.not_lt.mp hq0)).trans ?_
            rw [flatMap_pair_getElem (List.range L) _ _ rem (by simp [hrem])]
            simp only [List.getElem_range]
            have hj := (hnegs_spec ⟨e, he⟩).1; have hi := (hnegs_spec ⟨e, he⟩).2.1
            rw [List.getD_eq_getElem _ _ he, List.getD_eq_getElem _ _ hj,
              List.getD_eq_getElem _ _ hi]
          have hemb_q : emb (Sum.inr (Sum.inr q)) =
              Sum.inr (⟨e, hneg_len ▸ he⟩, ⟨4 * s, by omega⟩) := by
            dsimp only [emb, eqToMonotoneEmb]; rw [dite_eq_right hq0, dite_eq_left hq1]
          rw [hemb_q]
          rw [heq_p] at hadj
          have hs2 : s = 0 ∨ s = 1 := by dsimp only [s]; omega
          rcases hs2 with hs | hs
          · simp only [hs, ↓reduceIte] at hadj
            rcases hadj with hw_orig | hw_x0
            · have hwn : w.1 < n := hw_orig ▸ (negVar ⟨e, he⟩).2
              dsimp only [emb, eqToMonotoneEmb]; rw [dite_eq_left hwn]
              refine Or.inl ⟨?_, by simp [hs]⟩
              dsimp only [negEdges]
              rw [List.getElem_map, List.getElem_finRange]
              exact congrArg Sum.inl (Fin.ext hw_orig)
            · rw [hemb_x0 e he hw_x0]
              exact ⟨rfl, by simpa [hs] using hadj_symm (hadj_base (i := 0) (by omega) rfl)⟩
          · simp only [hs, Nat.one_ne_zero, ↓reduceIte] at hadj
            rcases hadj with hw_u0 | hw_uOut
            · rw [hemb_u0 e he hw_u0]
              exact ⟨rfl, by simpa [hs] using hadj_base (i := 3) (by omega) rfl⟩
            · rw [hemb_uOut e he hw_uOut]
              exact ⟨rfl, by simpa [hs] using hadj_symm (hadj_base (i := 4) (by omega) rfl)⟩
        · let rem := q.1 - (E.eqs.length + 2 * L)
          have hrem : rem < 3 * (L * r) := by have := Nat.lt_of_lt_of_eq q.2 hQ'; omega
          let idx := rem / 3
          let s := rem % 3
          have hidx : idx < L * r := by omega
          have hr0 : 0 < r := by by_contra hc; simp [Nat.eq_zero_of_not_pos hc] at hidx
          let e := idx / r
          let t := idx % r
          have he : e < L := (Nat.div_lt_iff_lt_mul hr0).mpr hidx
          have ht : t < r := Nat.mod_lt idx hr0
          have hert_eq : e * r + t = idx := by
            dsimp only [e, t]; rw [mul_comm]; exact Nat.div_add_mod idx r
          have heq_p : E'.eqs[q.1] =
              let rb := n + 3 * L + 4 * (e * r + t)
              let rbPrev := n + 3 * L + 4 * (e * r + (t - 1))
              if s = 0 then (if decide (t = 0) then n + 3 * e + 1 else rbPrev, rb)
              else if s = 1 then (rb + 1, rb + 2)
              else (rb + 3, if decide (t = 0) then n + 3 * e + 2 else rbPrev + 3) := by
            dsimp only [E']
            refine (hget_eq (eqToMonotone_eqs r E) rfl _).trans ?_; dsimp only
            refine (List.getElem_append_right (i := q.1) (by
              simp only [List.length_append]; rw [hb_eq_len]
              dsimp only [L, negs] at hq1; omega)).trans ?_
            have hfl : ((List.range L).flatMap fun e' ↦
                (List.range r).flatMap fun t' ↦
                  let rb := n + 3 * L + 4 * (e' * r + t')
                  let rbPrev := n + 3 * L + 4 * (e' * r + (t' - 1))
                  [(if decide (t' = 0) then n + 3 * e' + 1 else rbPrev, rb),
                   (rb + 1, rb + 2),
                   (rb + 3, if decide (t' = 0) then n + 3 * e' + 2 else rbPrev + 3)]) =
                (List.range (L * r)).flatMap fun idx' ↦
                  let e' := idx' / r
                  let t' := idx' % r
                  let rb := n + 3 * L + 4 * idx'
                  let rbPrev := n + 3 * L + 4 * (e' * r + (t' - 1))
                  [(if decide (t' = 0) then n + 3 * e' + 1 else rbPrev, rb),
                   (rb + 1, rb + 2),
                   (rb + 3, if decide (t' = 0) then n + 3 * e' + 2 else rbPrev + 3)] := by
              have h1 : ∀ e' : ℕ, e' < L →
                  ((List.range r).flatMap fun t' ↦
                    let rb := n + 3 * L + 4 * (e' * r + t')
                    let rbPrev := n + 3 * L + 4 * (e' * r + (t' - 1))
                    [(if decide (t' = 0) then n + 3 * e' + 1 else rbPrev, rb),
                     (rb + 1, rb + 2),
                     (rb + 3, if decide (t' = 0) then n + 3 * e' + 2 else rbPrev + 3)]) =
                  ((List.range r).map fun t' ↦ e' * r + t').flatMap fun idx' ↦
                    let e'' := idx' / r
                    let t'' := idx' % r
                    let rb := n + 3 * L + 4 * idx'
                    let rbPrev := n + 3 * L + 4 * (e'' * r + (t'' - 1))
                    [(if decide (t'' = 0) then n + 3 * e'' + 1 else rbPrev, rb),
                     (rb + 1, rb + 2),
                     (rb + 3, if decide (t'' = 0) then n + 3 * e'' + 2 else rbPrev + 3)] := by
                intro e' _
                rw [List.flatMap_map]
                refine List.flatMap_congr fun t' ht'R ↦ ?_
                have ht' : t' < r := List.mem_range.mp ht'R
                have heq_idx : e' * r + t' = t' + r * e' := by ring
                have hd : (e' * r + t') / r = e' := by
                  rw [heq_idx, Nat.add_mul_div_left _ _ hr0, Nat.div_eq_of_lt ht', zero_add]
                have hm : (e' * r + t') % r = t' := by
                  rw [heq_idx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht']
                dsimp only; rw [hd, hm]
              have hfg : ((List.range L).flatMap fun e' ↦
                  (List.range r).flatMap fun t' ↦
                    let rb := n + 3 * L + 4 * (e' * r + t')
                    let rbPrev := n + 3 * L + 4 * (e' * r + (t' - 1))
                    [(if decide (t' = 0) then n + 3 * e' + 1 else rbPrev, rb),
                     (rb + 1, rb + 2),
                     (rb + 3, if decide (t' = 0) then n + 3 * e' + 2 else rbPrev + 3)]) =
                  ((List.range L).flatMap fun e' ↦
                    ((List.range r).map fun t' ↦ e' * r + t').flatMap fun idx' ↦
                      let e'' := idx' / r
                      let t'' := idx' % r
                      let rb := n + 3 * L + 4 * idx'
                      let rbPrev := n + 3 * L + 4 * (e'' * r + (t'' - 1))
                      [(if decide (t'' = 0) then n + 3 * e'' + 1 else rbPrev, rb),
                       (rb + 1, rb + 2),
                       (rb + 3, if decide (t'' = 0) then n + 3 * e'' + 2 else rbPrev + 3)]) :=
                List.flatMap_congr fun e' he'R ↦ h1 e' (List.mem_range.mp he'R)
              rw [hfg, ← List.flatMap_assoc]
              congr 1
              refine List.ext_getElem (by simp [List.length_flatMap, List.map_const'])
                fun k hk1 hk2 ↦ ?_
              simp only [List.length_range] at hk2
              rw [List.getElem_range, getElem_flatMap_range_range L r _ k hk2,
                mul_comm (k / r) r, Nat.div_add_mod k r]
            refine (hget_eq hfl (by
              simp only [List.length_append]; rw [hb_eq_len]) _).trans ?_
            rw [flatMap_triple_getElem (List.range (L * r)) _ _ _ rem (by simp [hrem])]
            simp only [List.getElem_range, hert_eq]
            rfl
          have hemb_q : emb (Sum.inr (Sum.inr q)) =
              Sum.inr (⟨e, hneg_len ▸ he⟩, ⟨6 + 9 * t + 4 * s, by omega⟩) := by
            dsimp only [emb, eqToMonotoneEmb]; rw [dite_eq_right hq0, dite_eq_right hq1]
          rw [hemb_q]
          rw [heq_p] at hadj
          have hs3 : s = 0 ∨ s = 1 ∨ s = 2 := by dsimp only [s]; omega
          rcases hs3 with hs | hs | hs
          · simp only [hs, ↓reduceIte] at hadj
            rcases hadj with hw_prev | hw_cur
            · by_cases ht0 : t = 0
              · simp only [ht0, decide_true, ↓reduceIte] at hw_prev
                rw [hemb_x0 e he hw_prev]
                exact ⟨rfl, by simpa [hs, ht0] using hadj_rung_x ht⟩
              · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte] at hw_prev
                rw [hemb_rungVar e (t - 1) 0 he (by omega) (by decide) (by omega)]
                exact ⟨rfl, by simpa [hs, hxtop_eq t ht0] using hadj_rung_x ht⟩
            · rw [hemb_rungVar e t 0 he ht (by decide) (by omega)]
              exact ⟨rfl, by simpa [hs] using hadj_symm (hadj_rung_step ht (s := 0) (by omega))⟩
          · simp only [hs, Nat.one_ne_zero, ↓reduceIte] at hadj
            rcases hadj with hw1 | hw2
            · rw [hemb_rungVar e t 1 he ht (by decide) hw1]
              exact ⟨rfl, by simpa [hs] using hadj_rung_step ht (s := 3) (by omega)⟩
            · rw [hemb_rungVar e t 2 he ht (by decide) hw2]
              exact ⟨rfl, by simpa [hs] using hadj_symm (hadj_rung_step ht (s := 4) (by omega))⟩
          · have hs0 : ¬ ((2 : ℕ) = 0) := by decide
            have hs1 : ¬ ((2 : ℕ) = 1) := by decide
            simp only [hs, hs0, hs1, ↓reduceIte] at hadj
            rcases hadj with hw_cur | hw_prev
            · rw [hemb_rungVar e t 3 he ht (by decide) hw_cur]
              exact ⟨rfl, by simpa [hs] using hadj_rung_step ht (s := 7) (by omega)⟩
            · by_cases ht0 : t = 0
              · simp only [ht0, decide_true, ↓reduceIte] at hw_prev
                rw [hemb_u0 e he hw_prev]
                exact ⟨rfl, by simpa [hs, ht0] using hadj_symm (hadj_rung_u ht)⟩
              · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte] at hw_prev
                rw [hemb_rungVar e (t - 1) 3 he (by omega) (by decide) (by omega)]
                exact ⟨rfl, by simpa [hs, hutop_eq t ht0] using hadj_symm (hadj_rung_u ht)⟩
  rintro (w₁ | u₁) (w₂ | u₂) hadj
  · simp at hadj
  · exact hcheck w₁ u₂ hadj
  · exact (hcheck w₂ u₁ hadj.symm).symm
  · simp at hadj

/-! ### 4. Modular Model-Count Identity of `eqToMonotone` -/

private lemma card_notLadder_w (r : ℕ) (xVal uVal : Bool) :
    Fintype.card {w : Fin r → Bool //
      (xVal || uVal) = true ∧ ∀ t : Fin r, (xVal || w t) = true ∧ (uVal || w t) = true} =
      if xVal = false ∧ uVal = false then 0
      else if xVal = true ∧ uVal = true then 2 ^ r
      else 1 := by
  cases xVal <;> cases uVal
  · change Fintype.card {w : Fin r → Bool // (false || false) = true ∧ _} = 0
    simp only [Bool.or_self, Bool.false_eq_true, false_and]
    exact Fintype.card_eq_zero
  · change Fintype.card {w : Fin r → Bool // (false || true) = true ∧ _} = 1
    simp only [Bool.false_or, Bool.true_or, true_and, and_true]
    have huniq : ∀ w : Fin r → Bool, (∀ t : Fin r, w t = true) ↔ w = fun _ ↦ true :=
      fun _ ↦ funext_iff.symm
    simp_rw [huniq]
    exact Fintype.card_unique
  · change Fintype.card {w : Fin r → Bool // (true || false) = true ∧ _} = 1
    simp only [Bool.true_or, Bool.false_or, true_and]
    have huniq : ∀ w : Fin r → Bool, (∀ t : Fin r, w t = true) ↔ w = fun _ ↦ true :=
      fun _ ↦ funext_iff.symm
    simp_rw [huniq]
    exact Fintype.card_unique
  · change Fintype.card {w : Fin r → Bool // (true || true) = true ∧ _} = 2 ^ r
    simp only [Bool.true_or, and_self, implies_true]
    rw [Fintype.card_subtype_true, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

theorem eqToMonotone_modelCount_mod (r : ℕ) {E : EqCNF} (hwf : E.WellFormed) :
    (eqToMonotone r E).modelCount ≡ E.modelCount [MOD 2 ^ r] := by
  let n := E.numVars
  let m := E.clauses.length
  let negs := eqNegOccs E.clauses
  let L := negs.length
  have hnegs_v : ∀ e : Fin L,
      ∃ (hj : negs[e.1].1 < m) (hi : negs[e.1].2 < (E.clauses[negs[e.1].1]'hj).length),
        ((E.clauses[negs[e.1].1]'hj)[negs[e.1].2]'hi).2 = false :=
    fun e ↦ (mem_eqNegOccs_iff E.clauses negs[e.1]).mp (List.getElem_mem e.2)
  let xOrigFin (e : Fin L) : Fin n :=
    let hj := (hnegs_v e).1; let hi := (hnegs_v e).2.1
    ⟨((E.clauses[negs[e.1].1]'hj)[negs[e.1].2]'hi).1,
     hwf.1 _ (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, _, List.getElem_mem hi⟩)⟩
  let splitAssign : (Fin (eqToMonotone r E).numVars → Bool) ≃
      (Fin n → Bool) × (Fin L → Fin 3 → Bool) × (Fin L → Fin r → Fin 4 → Bool) :=
    { toFun := fun τ ↦
        (fun i ↦ τ ⟨i.1, by change i.1 < n + 3 * L + 4 * (L * r); omega⟩,
         fun e k ↦ τ ⟨n + 3 * e.1 + k.1, by
           change n + 3 * e.1 + k.1 < n + 3 * L + 4 * (L * r); omega⟩,
         fun e t k ↦ τ ⟨n + 3 * L + 4 * (e.1 * r + t.1) + k.1, by
           have : e.1 * r + t.1 < L * r := by
             have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt e.2); nlinarith [t.2]
           change n + 3 * L + 4 * (e.1 * r + t.1) + k.1 < n + 3 * L + 4 * (L * r); omega⟩)
      invFun := fun ⟨σ, b, rg⟩ v ↦
        if h0 : v.1 < n then σ ⟨v.1, h0⟩
        else if h1 : v.1 < n + 3 * L then
          b ⟨(v.1 - n) / 3, by omega⟩ ⟨(v.1 - n) % 3, by omega⟩
        else
          let rem := v.1 - (n + 3 * L)
          let idx := rem / 4
          have hidx : idx < L * r := by
            have := v.2; change v.1 < n + 3 * L + 4 * (L * r) at this; omega
          have hr0 : 0 < r := by by_contra hc; simp [Nat.eq_zero_of_not_pos hc] at hidx
          rg ⟨idx / r, (Nat.div_lt_iff_lt_mul hr0).mpr hidx⟩
             ⟨idx % r, Nat.mod_lt _ hr0⟩ ⟨rem % 4, by omega⟩
      left_inv := fun τ ↦ by
        ext v; dsimp only
        split_ifs with h0 h1
        · rfl
        · congr 1; ext; dsimp only
          have hd := Nat.div_add_mod (v.1 - n) 3; omega
        · congr 1; ext; dsimp only
          have hd1 := Nat.div_add_mod ((v.1 - (n + 3 * L)) / 4) r
          have hm1 := mul_comm r (((v.1 - (n + 3 * L)) / 4) / r)
          have hd2 := Nat.div_add_mod (v.1 - (n + 3 * L)) 4
          omega
      right_inv := fun ⟨σ, b, rg⟩ ↦ by
        refine Prod.ext (by ext i; dsimp only; rw [dite_eq_left i.2]) (Prod.ext ?_ ?_)
        · ext e k; dsimp only
          rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          have hsub : n + 3 * e.1 + k.1 - n = k.1 + 3 * e.1 := by omega
          have hd : (k.1 + 3 * e.1) / 3 = e.1 := by
            rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt k.2, zero_add]
          have hm : (k.1 + 3 * e.1) % 3 = k.1 := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
          congr 1 <;> ext <;> simp [hsub, hd, hm]
        · ext e t k; dsimp only
          have hr0 : 0 < r := Nat.zero_lt_of_lt t.2
          have hert : e.1 * r + t.1 < L * r := by
            have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt e.2); nlinarith [t.2]
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          have hsub : n + 3 * L + 4 * (e.1 * r + t.1) + k.1 - (n + 3 * L) =
              k.1 + 4 * (t.1 + r * e.1) := by have := mul_comm e.1 r; omega
          have hd4 : (k.1 + 4 * (t.1 + r * e.1)) / 4 = t.1 + r * e.1 := by
            rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt k.2, zero_add]
          have hm4 : (k.1 + 4 * (t.1 + r * e.1)) % 4 = k.1 := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
          have hde : (t.1 + r * e.1) / r = e.1 := by
            rw [Nat.add_mul_div_left _ _ hr0, Nat.div_eq_of_lt t.2, zero_add]
          have hmt : (t.1 + r * e.1) % r = t.1 := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.2]
          congr 1 <;> ext <;> simp [hsub, hd4, hm4, hde, hmt] }
  let σNat (σ : Fin n → Bool) (v : ℕ) : Bool := if h : v < n then σ ⟨v, h⟩ else false
  let mainEval (σ : Fin n → Bool) (u : Fin L → Bool) : Bool :=
    CNF.eval
      (fun v ↦ if hv : v < n then σ ⟨v, hv⟩
        else if he : (v - n) / 3 < L then u ⟨(v - n) / 3, he⟩ else false)
      ((List.range m).map fun j ↦
        let c := E.clauses.getD j []
        (List.range c.length).map fun i ↦
          let lit := c.getD i (0, true)
          if lit.2 then (lit.1, true) else (n + 3 * negs.idxOf (j, i), true))
  have heval_iff : ∀ tup : (Fin n → Bool) × (Fin L → Fin 3 → Bool) ×
        (Fin L → Fin r → Fin 4 → Bool),
      (eqToMonotone r E).eval (splitAssign.symm tup) = true ↔
        ((E.eqs.all fun p ↦ σNat tup.1 p.1 == σNat tup.1 p.2) = true ∧
          mainEval tup.1 (fun e ↦ tup.2.1 e 0) = true ∧
          (∀ e : Fin L, tup.2.1 e 1 = tup.1 (xOrigFin e) ∧ tup.2.1 e 2 = tup.2.1 e 0) ∧
          (∀ (e : Fin L) (t : Fin r),
            tup.2.2 e t 0 = tup.1 (xOrigFin e) ∧
            tup.2.2 e t 2 = tup.2.2 e t 1 ∧
            tup.2.2 e t 3 = tup.2.1 e 0) ∧
          (∀ e : Fin L,
            (tup.1 (xOrigFin e) || tup.2.1 e 0) = true ∧
            ∀ t : Fin r,
              (tup.1 (xOrigFin e) || tup.2.2 e t 1) = true ∧
              (tup.2.1 e 0 || tup.2.2 e t 1) = true)) := by
    rintro ⟨σ, b, rg⟩
    let τ := splitAssign.symm (σ, b, rg)
    let τNat (v : ℕ) : Bool := if h : v < (eqToMonotone r E).numVars then τ ⟨v, h⟩ else false
    have hτ_var : ∀ v (hv : v < n), τNat v = σNat σ v := fun v hv ↦ by
      have hlt : v < (eqToMonotone r E).numVars := by
        change v < n + 3 * L + 4 * (L * r); omega
      have h1 := congrFun (congrArg Prod.fst (splitAssign.apply_symm_apply (σ, b, rg))) ⟨v, hv⟩
      dsimp only [τNat, σNat]
      rw [dite_eq_left hlt, dite_eq_left hv]
      exact h1
    have hτ_b : ∀ (e : Fin L) (k : Fin 3), τNat (n + 3 * e.1 + k.1) = b e k := fun e k ↦ by
      have hlt : n + 3 * e.1 + k.1 < (eqToMonotone r E).numVars := by
        change n + 3 * e.1 + k.1 < n + 3 * L + 4 * (L * r); omega
      have h1 := congrFun
        (congrFun (congrArg (Prod.fst ∘ Prod.snd) (splitAssign.apply_symm_apply (σ, b, rg))) e) k
      dsimp only [τNat]
      rw [dite_eq_left hlt]
      exact h1
    have hτ_b0 : ∀ e : Fin L, τNat (n + 3 * e.1) = b e 0 := fun e ↦ hτ_b e 0
    have hτ_b1 : ∀ e : Fin L, τNat (n + 3 * e.1 + 1) = b e 1 := fun e ↦ hτ_b e 1
    have hτ_b2 : ∀ e : Fin L, τNat (n + 3 * e.1 + 2) = b e 2 := fun e ↦ hτ_b e 2
    have hτ_rg : ∀ (e : Fin L) (t : Fin r) (k : Fin 4),
        τNat (n + 3 * L + 4 * (e.1 * r + t.1) + k.1) = rg e t k := fun e t k ↦ by
      have hlt : n + 3 * L + 4 * (e.1 * r + t.1) + k.1 < (eqToMonotone r E).numVars := by
        have : e.1 * r + t.1 < L * r := by
          have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt e.2); nlinarith [t.2]
        change n + 3 * L + 4 * (e.1 * r + t.1) + k.1 < n + 3 * L + 4 * (L * r); omega
      have h1 := congrFun (congrFun
        (congrFun (congrArg (Prod.snd ∘ Prod.snd) (splitAssign.apply_symm_apply (σ, b, rg))) e) t)
        k
      dsimp only [τNat]
      rw [dite_eq_left hlt]
      exact h1
    have hτ_rg0 : ∀ (e : Fin L) (t : Fin r), τNat (n + 3 * L + 4 * (e.1 * r + t.1)) = rg e t 0 :=
      fun e t ↦ hτ_rg e t 0
    have hτ_rg1 : ∀ (e : Fin L) (t : Fin r),
        τNat (n + 3 * L + 4 * (e.1 * r + t.1) + 1) = rg e t 1 := fun e t ↦ hτ_rg e t 1
    have hτ_rg2 : ∀ (e : Fin L) (t : Fin r),
        τNat (n + 3 * L + 4 * (e.1 * r + t.1) + 2) = rg e t 2 := fun e t ↦ hτ_rg e t 2
    have hτ_rg3 : ∀ (e : Fin L) (t : Fin r),
        τNat (n + 3 * L + 4 * (e.1 * r + t.1) + 3) = rg e t 3 := fun e t ↦ hτ_rg e t 3
    have hmain_congr :
        CNF.eval τNat ((List.range m).map fun j ↦
          let c := E.clauses.getD j []
          (List.range c.length).map fun i ↦
            let lit := c.getD i (0, true)
            if lit.2 then (lit.1, true) else (n + 3 * negs.idxOf (j, i), true)) =
        mainEval σ (fun e ↦ b e 0) := by
      refine CNF.eval_congr fun v hv ↦ ?_
      obtain ⟨c, hc, _, hb_m⟩ := CNF.mem_vars.mp hv
      obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hc
      have hj : j < m := List.mem_range.mp hjR
      rw [List.getD_eq_getElem _ _ hj] at hb_m
      obtain ⟨i, hiR, heq⟩ := List.mem_map.mp hb_m
      have hi : i < E.clauses[j].length := List.mem_range.mp hiR
      rw [List.getD_eq_getElem _ _ hi] at heq
      by_cases hp_ji : (E.clauses[j][i]).2 = true
      · rw [ite_eq_left hp_ji] at heq
        rcases Prod.mk.inj heq with ⟨rfl, _⟩
        have hv_lt := hwf.1 (E.clauses[j][i]).1
          (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, _, List.getElem_mem hi⟩)
        rw [hτ_var _ hv_lt]
        dsimp only [σNat]
        rw [dite_eq_left hv_lt, dite_eq_left hv_lt]
      · rw [ite_eq_right hp_ji] at heq
        rcases Prod.mk.inj heq with ⟨rfl, _⟩
        have hm_neg : (j, i) ∈ negs :=
          (mem_eqNegOccs_iff E.clauses (j, i)).mpr ⟨hj, hi, Bool.eq_false_iff.mpr hp_ji⟩
        let e : Fin L := ⟨negs.idxOf (j, i), List.idxOf_lt_length_of_mem hm_neg⟩
        rw [hτ_b0 e]
        have hn_lt : ¬ (n + 3 * e.1 < n) := by omega
        have hdiv : (n + 3 * e.1 - n) / 3 = e.1 := by omega
        rw [dite_eq_right hn_lt, dite_eq_left (by rw [hdiv]; exact e.2)]
        congr 1; ext; exact hdiv.symm
    change (CNF.eval τNat (eqToMonotone r E).clauses &&
      (eqToMonotone r E).eqs.all fun p ↦ τNat p.1 == τNat p.2) = true ↔ _
    rw [eqToMonotone_clauses, eqToMonotone_eqs]; dsimp only
    simp only [CNF.eval_append, List.all_append, Bool.and_eq_true]
    rw [hmain_congr]
    have he0_iff :
        (E.eqs.all fun p ↦ τNat p.1 == τNat p.2) = true ↔
          (E.eqs.all fun p ↦ σNat σ p.1 == σNat σ p.2) = true := by
      simp only [List.all_eq_true]
      refine forall₂_congr fun p hp ↦ ?_
      obtain ⟨h1, h2, _⟩ := hwf.2 p hp
      rw [hτ_var p.1 h1, hτ_var p.2 h2]
    have hbaseEq_iff :
        (((List.range L).flatMap fun e ↦
          let ji := negs.getD e (0, 0)
          let xOrig := ((E.clauses.getD ji.1 []).getD ji.2 (0, false)).1
          [(xOrig, n + 3 * e + 1), (n + 3 * e + 2, n + 3 * e)]).all
          fun p ↦ τNat p.1 == τNat p.2) = true ↔
        ∀ e : Fin L, b e 1 = σ (xOrigFin e) ∧ b e 2 = b e 0 := by
      simp only [List.all_flatMap, List.all_eq_true, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, beq_iff_eq]
      constructor
      · intro hall e
        obtain ⟨h1, h2⟩ := hall e.1 e.2
        have hj := (hnegs_v e).1; have hi := (hnegs_v e).2.1
        rw [List.getD_eq_getElem _ _ e.2, List.getD_eq_getElem _ _ hj,
          List.getD_eq_getElem _ _ hi] at h1
        have hx_lt := (xOrigFin e).2
        rw [hτ_var _ hx_lt, hτ_b1 e] at h1
        rw [hτ_b2 e, hτ_b0 e] at h2
        exact ⟨by simpa [σNat, hx_lt] using h1.symm, h2⟩
      · intro hall eNat he
        let e : Fin L := ⟨eNat, he⟩
        obtain ⟨h1, h2⟩ := hall e
        have hj := (hnegs_v e).1; have hi := (hnegs_v e).2.1
        have hx_lt := (xOrigFin e).2
        refine ⟨?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ he, List.getD_eq_getElem _ _ hj,
            List.getD_eq_getElem _ _ hi, hτ_var _ hx_lt, hτ_b1 e]
          simpa [σNat, hx_lt] using h1.symm
        · rw [hτ_b2 e, hτ_b0 e, h2]
    constructor
    · rintro ⟨⟨⟨hm_ev, hb_cl⟩, hr_cl⟩, ⟨he0, hb_eq⟩, hr_eq⟩
      have hb_ok := hbaseEq_iff.mp hb_eq
      have hrg_ok : ∀ (e : Fin L) (t : Fin r),
          rg e t 0 = σ (xOrigFin e) ∧ rg e t 2 = rg e t 1 ∧ rg e t 3 = b e 0 := by
        have hr_all := List.all_eq_true.mp hr_eq
        intro e t
        have hind : ∀ k : ℕ, (hk : k < r) →
            rg e ⟨k, hk⟩ 0 = σ (xOrigFin e) ∧
            rg e ⟨k, hk⟩ 2 = rg e ⟨k, hk⟩ 1 ∧
            rg e ⟨k, hk⟩ 3 = b e 0 := by
          intro k; induction k with
          | zero =>
            intro hk
            have hmem1 : (n + 3 * e.1 + 1, n + 3 * L + 4 * (e.1 * r + 0)) ∈
                (List.range L).flatMap fun e' ↦ (List.range r).flatMap fun t' ↦
                  let rb := n + 3 * L + 4 * (e' * r + t')
                  let rbPrev := n + 3 * L + 4 * (e' * r + (t' - 1))
                  [(if decide (t' = 0) then n + 3 * e' + 1 else rbPrev, rb),
                   (rb + 1, rb + 2),
                   (rb + 3, if decide (t' = 0) then n + 3 * e' + 2 else rbPrev + 3)] :=
              List.mem_flatMap.mpr ⟨e.1, List.mem_range.mpr e.2,
                List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hk, List.mem_cons_self ..⟩⟩
            have hmem2 : (n + 3 * L + 4 * (e.1 * r + 0) + 1,
                n + 3 * L + 4 * (e.1 * r + 0) + 2) ∈
                (List.range L).flatMap fun e' ↦ (List.range r).flatMap fun t' ↦
                  let rb := n + 3 * L + 4 * (e' * r + t')
                  let rbPrev := n + 3 * L + 4 * (e' * r + (t' - 1))
                  [(if decide (t' = 0) then n + 3 * e' + 1 else rbPrev, rb),
                   (rb + 1, rb + 2),
                   (rb + 3, if decide (t' = 0) then n + 3 * e' + 2 else rbPrev + 3)] :=
              List.mem_flatMap.mpr ⟨e.1, List.mem_range.mpr e.2,
                List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hk,
                  List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩⟩
            have hmem3 : (n + 3 * L + 4 * (e.1 * r + 0) + 3, n + 3 * e.1 + 2) ∈
                (List.range L).flatMap fun e' ↦ (List.range r).flatMap fun t' ↦
                  let rb := n + 3 * L + 4 * (e' * r + t')
                  let rbPrev := n + 3 * L + 4 * (e' * r + (t' - 1))
                  [(if decide (t' = 0) then n + 3 * e' + 1 else rbPrev, rb),
                   (rb + 1, rb + 2),
                   (rb + 3, if decide (t' = 0) then n + 3 * e' + 2 else rbPrev + 3)] :=
              List.mem_flatMap.mpr ⟨e.1, List.mem_range.mpr e.2,
                List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hk,
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩⟩
            have e1 := beq_iff_eq.mp (hr_all _ hmem1)
            have e2 := beq_iff_eq.mp (hr_all _ hmem2)
            have e3 := beq_iff_eq.mp (hr_all _ hmem3)
            dsimp only at e1 e2 e3
            rw [hτ_b1 e, hτ_rg0 e ⟨0, hk⟩, (hb_ok e).1] at e1
            rw [hτ_rg1 e ⟨0, hk⟩, hτ_rg2 e ⟨0, hk⟩] at e2
            rw [hτ_rg3 e ⟨0, hk⟩, hτ_b2 e, (hb_ok e).2] at e3
            exact ⟨e1.symm, e2.symm, e3⟩
          | succ k ih =>
            intro hk
            obtain ⟨ih0, _, ih3⟩ := ih (by omega)
            have hmem1 : (n + 3 * L + 4 * (e.1 * r + k),
                n + 3 * L + 4 * (e.1 * r + (k + 1))) ∈
                (List.range L).flatMap fun e' ↦ (List.range r).flatMap fun t' ↦
                  let rb := n + 3 * L + 4 * (e' * r + t')
                  let rbPrev := n + 3 * L + 4 * (e' * r + (t' - 1))
                  [(if decide (t' = 0) then n + 3 * e' + 1 else rbPrev, rb),
                   (rb + 1, rb + 2),
                   (rb + 3, if decide (t' = 0) then n + 3 * e' + 2 else rbPrev + 3)] :=
              List.mem_flatMap.mpr ⟨e.1, List.mem_range.mpr e.2,
                List.mem_flatMap.mpr ⟨k + 1, List.mem_range.mpr hk, List.mem_cons_self ..⟩⟩
            have hmem2 : (n + 3 * L + 4 * (e.1 * r + (k + 1)) + 1,
                n + 3 * L + 4 * (e.1 * r + (k + 1)) + 2) ∈
                (List.range L).flatMap fun e' ↦ (List.range r).flatMap fun t' ↦
                  let rb := n + 3 * L + 4 * (e' * r + t')
                  let rbPrev := n + 3 * L + 4 * (e' * r + (t' - 1))
                  [(if decide (t' = 0) then n + 3 * e' + 1 else rbPrev, rb),
                   (rb + 1, rb + 2),
                   (rb + 3, if decide (t' = 0) then n + 3 * e' + 2 else rbPrev + 3)] :=
              List.mem_flatMap.mpr ⟨e.1, List.mem_range.mpr e.2,
                List.mem_flatMap.mpr ⟨k + 1, List.mem_range.mpr hk,
                  List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩⟩
            have hmem3 : (n + 3 * L + 4 * (e.1 * r + (k + 1)) + 3,
                n + 3 * L + 4 * (e.1 * r + k) + 3) ∈
                (List.range L).flatMap fun e' ↦ (List.range r).flatMap fun t' ↦
                  let rb := n + 3 * L + 4 * (e' * r + t')
                  let rbPrev := n + 3 * L + 4 * (e' * r + (t' - 1))
                  [(if decide (t' = 0) then n + 3 * e' + 1 else rbPrev, rb),
                   (rb + 1, rb + 2),
                   (rb + 3, if decide (t' = 0) then n + 3 * e' + 2 else rbPrev + 3)] :=
              List.mem_flatMap.mpr ⟨e.1, List.mem_range.mpr e.2,
                List.mem_flatMap.mpr ⟨k + 1, List.mem_range.mpr hk,
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩⟩
            have e1 := beq_iff_eq.mp (hr_all _ hmem1)
            have e2 := beq_iff_eq.mp (hr_all _ hmem2)
            have e3 := beq_iff_eq.mp (hr_all _ hmem3)
            dsimp only at e1 e2 e3
            rw [hτ_rg0 e ⟨k, by omega⟩, hτ_rg0 e ⟨k + 1, hk⟩, ih0] at e1
            rw [hτ_rg1 e ⟨k + 1, hk⟩, hτ_rg2 e ⟨k + 1, hk⟩] at e2
            rw [hτ_rg3 e ⟨k + 1, hk⟩, hτ_rg3 e ⟨k, by omega⟩, ih3] at e3
            exact ⟨e1.symm, e2.symm, e3⟩
        exact hind t.1 t.2
      refine ⟨he0_iff.mp he0, hm_ev, hb_ok, hrg_ok, fun e ↦ ⟨?_, fun t ↦ ⟨?_, ?_⟩⟩⟩
      · have hc := (CNF.eval_eq_true_iff _ _).mp hb_cl _
          (List.mem_map.mpr ⟨e.1, List.mem_range.mpr e.2, rfl⟩)
        rw [Clause.eval_cons, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval,
          Literal.eval] at hc
        dsimp only at hc
        rw [hτ_b1 e, hτ_b2 e, (hb_ok e).1, (hb_ok e).2] at hc
        simpa only [beq_true] using hc
      · have h1 := (CNF.eval_flatMap_eq_true_iff _ _ _).mp hr_cl e.1 (List.mem_range.mpr e.2)
        have h2 := (CNF.eval_flatMap_eq_true_iff _ _ _).mp h1 t.1 (List.mem_range.mpr t.2)
        have hc := (CNF.eval_eq_true_iff _ _).mp h2 _ (List.mem_cons_self ..)
        rw [Clause.eval_cons, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval,
          Literal.eval] at hc
        dsimp only at hc
        rw [hτ_rg0 e t, hτ_rg1 e t, (hrg_ok e t).1] at hc
        simpa only [beq_true] using hc
      · have h1 := (CNF.eval_flatMap_eq_true_iff _ _ _).mp hr_cl e.1 (List.mem_range.mpr e.2)
        have h2 := (CNF.eval_flatMap_eq_true_iff _ _ _).mp h1 t.1 (List.mem_range.mpr t.2)
        have hc := (CNF.eval_eq_true_iff _ _).mp h2 _
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [Clause.eval_cons, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval,
          Literal.eval] at hc
        dsimp only at hc
        rw [hτ_rg2 e t, hτ_rg3 e t, (hrg_ok e t).2.1, (hrg_ok e t).2.2] at hc
        simpa only [beq_true, Bool.or_comm] using hc
    · rintro ⟨he0', hm_ev, hb_ok, hrg_ok, hladder⟩
      refine ⟨⟨⟨hm_ev, ?_⟩, ?_⟩, ⟨he0_iff.mpr he0', hbaseEq_iff.mpr hb_ok⟩, ?_⟩
      · refine (CNF.eval_eq_true_iff _ _).mpr fun c hc ↦ ?_
        obtain ⟨eNat, heR, rfl⟩ := List.mem_map.mp hc
        let e : Fin L := ⟨eNat, List.mem_range.mp heR⟩
        rw [Clause.eval_cons, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval,
          Literal.eval]
        dsimp only
        rw [hτ_b1 e, hτ_b2 e, (hb_ok e).1, (hb_ok e).2]
        simpa only [beq_true] using (hladder e).1
      · refine (CNF.eval_flatMap_eq_true_iff _ _ _).mpr fun eNat heR ↦ ?_
        let e : Fin L := ⟨eNat, List.mem_range.mp heR⟩
        refine (CNF.eval_flatMap_eq_true_iff _ _ _).mpr fun tNat htR ↦ ?_
        let t : Fin r := ⟨tNat, List.mem_range.mp htR⟩
        refine (CNF.eval_eq_true_iff _ _).mpr fun c hc ↦ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · rw [Clause.eval_cons, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval,
            Literal.eval]
          dsimp only
          rw [hτ_rg0 e t, hτ_rg1 e t, (hrg_ok e t).1]
          simpa only [beq_true] using ((hladder e).2 t).1
        · rw [Clause.eval_cons, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval,
            Literal.eval]
          dsimp only
          rw [hτ_rg2 e t, hτ_rg3 e t, (hrg_ok e t).2.1, (hrg_ok e t).2.2]
          simpa only [beq_true, Bool.or_comm] using ((hladder e).2 t).2
      · simp only [List.all_flatMap, List.all_eq_true, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, beq_iff_eq]
        intro eNat he tNat ht
        let e : Fin L := ⟨eNat, he⟩
        let t : Fin r := ⟨tNat, ht⟩
        refine ⟨?_, ?_, ?_⟩
        · by_cases ht0 : tNat = 0
          · simp only [ht0, decide_true, ↓reduceIte]
            have h0_idx : n + 3 * L + 4 * (eNat * r + 0) = n + 3 * L + 4 * (e.1 * r + t.1) := by
              simp [e, t, ht0]
            rw [hτ_b1 e, h0_idx, hτ_rg0 e t, (hb_ok e).1, (hrg_ok e t).1]
          · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [hτ_rg0 e ⟨tNat - 1, by omega⟩, hτ_rg0 e t,
              (hrg_ok e ⟨tNat - 1, by omega⟩).1, (hrg_ok e t).1]
        · rw [hτ_rg1 e t, hτ_rg2 e t, (hrg_ok e t).2.1]
        · by_cases ht0 : tNat = 0
          · simp only [ht0, decide_true, ↓reduceIte]
            have h0_idx : n + 3 * L + 4 * (eNat * r + 0) + 3 =
                n + 3 * L + 4 * (e.1 * r + t.1) + 3 := by simp [e, t, ht0]
            rw [h0_idx, hτ_rg3 e t, hτ_b2 e, (hrg_ok e t).2.2, (hb_ok e).2]
          · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [hτ_rg3 e t, hτ_rg3 e ⟨tNat - 1, by omega⟩,
              (hrg_ok e t).2.2, (hrg_ok e ⟨tNat - 1, by omega⟩).2.2]
  -- Collapse forced copies to `(σ, u, w)` where `u : Fin L → Bool` and `w : Fin L → Fin r → Bool`
  let collapsedEquiv :
      {τ : Fin (eqToMonotone r E).numVars → Bool // (eqToMonotone r E).eval τ = true} ≃
      Σ su : {su : (Fin n → Bool) × (Fin L → Bool) //
          (E.eqs.all fun p ↦ σNat su.1 p.1 == σNat su.1 p.2) = true ∧
            mainEval su.1 su.2 = true},
        ∀ e : Fin L, {we : Fin r → Bool //
          (su.1.1 (xOrigFin e) || su.1.2 e) = true ∧
          ∀ t : Fin r,
            (su.1.1 (xOrigFin e) || we t) = true ∧ (su.1.2 e || we t) = true} :=
    { toFun := fun ⟨τ, hτ⟩ ↦
        let tup := splitAssign τ
        have h := (heval_iff tup).mp ((congrArg (eqToMonotone r E).eval
          (splitAssign.symm_apply_apply τ)).trans hτ)
        ⟨⟨(tup.1, fun e ↦ tup.2.1 e 0), h.1, h.2.1⟩,
         fun e ↦ ⟨fun t ↦ tup.2.2 e t 1, h.2.2.2.2 e⟩⟩
      invFun := fun ⟨⟨⟨σ, u⟩, he0, hmev⟩, W⟩ ↦
        let b : Fin L → Fin 3 → Bool := fun e k ↦
          if k.1 = 0 then u e else if k.1 = 1 then σ (xOrigFin e) else u e
        let rg : Fin L → Fin r → Fin 4 → Bool := fun e t k ↦
          if k.1 = 0 then σ (xOrigFin e)
          else if k.1 = 1 then (W e).1 t
          else if k.1 = 2 then (W e).1 t
          else u e
        ⟨splitAssign.symm (σ, b, rg),
         (heval_iff (σ, b, rg)).mpr ⟨he0, hmev, fun _ ↦ ⟨rfl, rfl⟩,
           fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun e ↦ (W e).2⟩⟩
      left_inv := fun ⟨τ, hτ⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have h := (heval_iff (splitAssign τ)).mp ((congrArg (eqToMonotone r E).eval
          (splitAssign.symm_apply_apply τ)).trans hτ)
        have hb_eq : (fun (e : Fin L) (k : Fin 3) ↦
            if k.1 = 0 then (splitAssign τ).2.1 e 0
            else if k.1 = 1 then (splitAssign τ).1 (xOrigFin e)
            else (splitAssign τ).2.1 e 0) = (splitAssign τ).2.1 := by
          ext e k; fin_cases k
          · rfl
          · exact (h.2.2.1 e).1.symm
          · exact (h.2.2.1 e).2.symm
        have hrg_eq : (fun (e : Fin L) (t : Fin r) (k : Fin 4) ↦
            if k.1 = 0 then (splitAssign τ).1 (xOrigFin e)
            else if k.1 = 1 then (splitAssign τ).2.2 e t 1
            else if k.1 = 2 then (splitAssign τ).2.2 e t 1
            else (splitAssign τ).2.1 e 0) = (splitAssign τ).2.2 := by
          ext e t k; fin_cases k
          · exact (h.2.2.2.1 e t).1.symm
          · rfl
          · exact (h.2.2.2.1 e t).2.1.symm
          · exact (h.2.2.2.1 e t).2.2.symm
        have hpair : ((splitAssign τ).1,
            (fun (e : Fin L) (k : Fin 3) ↦
              if k.1 = 0 then (splitAssign τ).2.1 e 0
              else if k.1 = 1 then (splitAssign τ).1 (xOrigFin e)
              else (splitAssign τ).2.1 e 0),
            (fun (e : Fin L) (t : Fin r) (k : Fin 4) ↦
              if k.1 = 0 then (splitAssign τ).1 (xOrigFin e)
              else if k.1 = 1 then (splitAssign τ).2.2 e t 1
              else if k.1 = 2 then (splitAssign τ).2.2 e t 1
              else (splitAssign τ).2.1 e 0)) = splitAssign τ := by
          rw [hb_eq, hrg_eq]
        exact (congrArg splitAssign.symm hpair).trans (splitAssign.symm_apply_apply τ)
      right_inv := fun ⟨⟨⟨σ, u⟩, he0, hmev⟩, W⟩ ↦ by
        dsimp only
        let b : Fin L → Fin 3 → Bool := fun e k ↦
          if k.1 = 0 then u e else if k.1 = 1 then σ (xOrigFin e) else u e
        let rg : Fin L → Fin r → Fin 4 → Bool := fun e t k ↦
          if k.1 = 0 then σ (xOrigFin e)
          else if k.1 = 1 then (W e).1 t
          else if k.1 = 2 then (W e).1 t
          else u e
        have hinv : splitAssign (splitAssign.symm (σ, b, rg)) = (σ, b, rg) :=
          splitAssign.apply_symm_apply (σ, b, rg)
        have h1 : (splitAssign (splitAssign.symm (σ, b, rg))).1 = σ := congrArg Prod.fst hinv
        have h2 : (fun e ↦ (splitAssign (splitAssign.symm (σ, b, rg))).2.1 e 0) = u := by
          ext e; exact congrFun (congrFun (congrArg (Prod.fst ∘ Prod.snd) hinv) e) 0
        refine Sigma.ext (Subtype.ext (Prod.ext h1 h2)) ?_
        refine Function.hfunext rfl fun e₁ e₂ he ↦ ?_
        subst he
        refine (Subtype.heq_iff_coe_eq fun we ↦ ?_).mpr ?_
        · have h2e : (splitAssign (splitAssign.symm (σ, b, rg))).2.1 e₁ 0 = u e₁ := congrFun h2 e₁
          dsimp only; rw [h1, h2e]
        · ext t
          exact congrFun (congrFun (congrFun (congrArg (Prod.snd ∘ Prod.snd) hinv) e₁) t) 1 }
  have hmc_lhs : (eqToMonotone r E).modelCount =
      Fintype.card
        {τ : Fin (eqToMonotone r E).numVars → Bool // (eqToMonotone r E).eval τ = true} :=
    (Fintype.card_subtype _).symm
  rw [hmc_lhs, Fintype.card_congr collapsedEquiv, Fintype.card_sigma]
  simp_rw [Fintype.card_pi, card_notLadder_w]
  let wt (σ : Fin n → Bool) (u : Fin L → Bool) : ℕ :=
    if (E.eqs.all fun p ↦ σNat σ p.1 == σNat σ p.2) = true ∧ mainEval σ u = true then
      ∏ e : Fin L,
        if σ (xOrigFin e) = false ∧ u e = false then 0
        else if σ (xOrigFin e) = true ∧ u e = true then 2 ^ r
        else 1
    else 0
  have hsum_sub :
      (∑ su : {su : (Fin n → Bool) × (Fin L → Bool) //
          (E.eqs.all fun p ↦ σNat su.1 p.1 == σNat su.1 p.2) = true ∧
            mainEval su.1 su.2 = true},
        ∏ e : Fin L,
          if su.1.1 (xOrigFin e) = false ∧ su.1.2 e = false then 0
          else if su.1.1 (xOrigFin e) = true ∧ su.1.2 e = true then 2 ^ r
          else 1) =
      ∑ σ : Fin n → Bool, ∑ u : Fin L → Bool, wt σ u := by
    let p : (Fin n → Bool) × (Fin L → Bool) → Prop := fun su ↦
      (E.eqs.all fun q ↦ σNat su.1 q.1 == σNat su.1 q.2) = true ∧ mainEval su.1 su.2 = true
    have h0 : (∑ su : {su // p su},
          ∏ e : Fin L,
            if su.1.1 (xOrigFin e) = false ∧ su.1.2 e = false then 0
            else if su.1.1 (xOrigFin e) = true ∧ su.1.2 e = true then 2 ^ r else 1) =
        ∑ su : {su // p su}, wt su.1.1 su.1.2 :=
      Finset.sum_congr rfl fun ⟨⟨σ, u⟩, h⟩ _ ↦ by dsimp only [wt]; rw [ite_eq_left h]
    have h1 : (∑ su : {su // p su}, wt su.1.1 su.1.2) =
        ∑ su ∈ Finset.univ.filter p, wt su.1 su.2 :=
      (Finset.sum_subtype (p := p) (Finset.univ.filter p)
        (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (fun su ↦ wt su.1 su.2)).symm
    have h2 : (∑ su ∈ Finset.univ.filter p, wt su.1 su.2) =
        ∑ su : (Fin n → Bool) × (Fin L → Bool), wt su.1 su.2 :=
      Finset.sum_subset (Finset.filter_subset _ _) fun ⟨σ, u⟩ _ hnot ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        dsimp only [wt]; rw [ite_eq_right hnot]
    exact (h0.trans (h1.trans h2)).trans
      (Fintype.sum_prod_type (fun su : (Fin n → Bool) × (Fin L → Bool) ↦ wt su.1 su.2))
  rw [hsum_sub]
  -- For fixed `σ`, only `uCanon σ := fun e ↦ !(σ (xOrigFin e))` survives modulo `2 ^ r`
  have hinner_mod : ∀ σ : Fin n → Bool,
      (∑ u : Fin L → Bool, wt σ u) ≡ (if E.eval σ then 1 else 0) [MOD 2 ^ r] := by
    intro σ
    let uCanon : Fin L → Bool := fun e ↦ !(σ (xOrigFin e))
    have hterm : ∀ u : Fin L → Bool,
        wt σ u ≡ (if u = uCanon then wt σ uCanon else 0) [MOD 2 ^ r] := by
      intro u
      by_cases hu : u = uCanon
      · subst hu; simp [Nat.ModEq]
      · rw [ite_eq_right hu]
        have hex : ∃ e : Fin L, u e ≠ !(σ (xOrigFin e)) := not_forall.mp (mt funext hu)
        obtain ⟨e₀, he₀⟩ := hex
        dsimp only [wt]
        split_ifs with hcond
        · have hsame : u e₀ = σ (xOrigFin e₀) := by
            cases h1 : σ (xOrigFin e₀) <;> cases h2 : u e₀ <;> simp_all
          cases hx0 : σ (xOrigFin e₀)
          · have hu0 : u e₀ = false := hsame.trans hx0
            have hprod0 : (∏ e : Fin L,
                if σ (xOrigFin e) = false ∧ u e = false then 0
                else if σ (xOrigFin e) = true ∧ u e = true then 2 ^ r
                else 1) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [hx0, hu0])
            rw [hprod0]
          · have hu0 : u e₀ = true := hsame.trans hx0
            have hval : (if σ (xOrigFin e₀) = false ∧ u e₀ = false then 0
                else if σ (xOrigFin e₀) = true ∧ u e₀ = true then 2 ^ r else 1) = 2 ^ r := by
              simp [hx0, hu0]
            have hdvd : 2 ^ r ∣ ∏ e : Fin L,
                if σ (xOrigFin e) = false ∧ u e = false then 0
                else if σ (xOrigFin e) = true ∧ u e = true then 2 ^ r
                else 1 := by
              have hdiv := Finset.dvd_prod_of_mem (fun e : Fin L ↦
                if σ (xOrigFin e) = false ∧ u e = false then 0
                else if σ (xOrigFin e) = true ∧ u e = true then 2 ^ r
                else 1) (Finset.mem_univ e₀)
              rw [hval] at hdiv; exact hdiv
            exact Nat.modEq_zero_iff_dvd.mpr hdvd
        · rfl
    have hsum_u :
        (∑ u : Fin L → Bool, wt σ u) ≡
          (∑ u : Fin L → Bool, if u = uCanon then wt σ uCanon else 0) [MOD 2 ^ r] := by
      have hgen : ∀ S : Finset (Fin L → Bool),
          (∑ u ∈ S, wt σ u) ≡ (∑ u ∈ S, if u = uCanon then wt σ uCanon else 0) [MOD 2 ^ r] := by
        intro S; induction S using Finset.induction_on with
        | empty => simp [Nat.ModEq]
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (hterm a).add ih
      exact hgen Finset.univ
    rw [Finset.sum_ite_eq' Finset.univ uCanon, ite_eq_left (Finset.mem_univ _)] at hsum_u
    have hprod_canon :
        (∏ e : Fin L,
          if σ (xOrigFin e) = false ∧ uCanon e = false then 0
          else if σ (xOrigFin e) = true ∧ uCanon e = true then 2 ^ r
          else 1) = 1 :=
      Finset.prod_eq_one fun e _ ↦ by
        dsimp only [uCanon]
        rcases Bool.eq_false_or_eq_true (σ (xOrigFin e)) with hx | hx <;> simp [hx]
    have hget_lit : ∀ {a b j i : ℕ} (ha : a < m) (hb : b < (E.clauses[a]'ha).length)
        (hj : j < m) (hi : i < (E.clauses[j]'hj).length),
        a = j → b = i → ((E.clauses[a]'ha)[b]'hb).1 = ((E.clauses[j]'hj)[i]'hi).1 := by
      rintro _ _ _ _ _ _ _ _ rfl rfl; rfl
    have hmain_canon : mainEval σ uCanon = E.clauses.eval (σNat σ) := by
      dsimp only [mainEval]
      rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
      constructor
      · intro hall c hc
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        have hc' := hall _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
        rw [List.getD_eq_getElem _ _ hj] at hc'
        obtain ⟨lit', hlit', hev'⟩ := List.any_eq_true.mp hc'
        obtain ⟨i, hiR, rfl⟩ := List.mem_map.mp hlit'
        have hi : i < E.clauses[j].length := List.mem_range.mp hiR
        rw [List.getD_eq_getElem _ _ hi] at hev'
        refine List.any_eq_true.mpr ⟨E.clauses[j][i], List.getElem_mem hi, ?_⟩
        have hv_lt := hwf.1 (E.clauses[j][i]).1
          (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, _, List.getElem_mem hi⟩)
        by_cases hpol : (E.clauses[j][i]).2 = true
        · rw [ite_eq_left hpol] at hev'
          dsimp only [Literal.eval, σNat] at hev' ⊢
          rw [dite_eq_left hv_lt] at hev' ⊢
          rw [hpol]; exact hev'
        · rw [ite_eq_right hpol] at hev'
          have hpf : (E.clauses[j][i]).2 = false := Bool.eq_false_iff.mpr hpol
          have hm_neg : (j, i) ∈ negs := (mem_eqNegOccs_iff E.clauses (j, i)).mpr ⟨hj, hi, hpf⟩
          let e : Fin L := ⟨negs.idxOf (j, i), List.idxOf_lt_length_of_mem hm_neg⟩
          have hget_e : negs[e.1] = (j, i) := List.getElem_idxOf e.2
          have hn_lt : ¬ (n + 3 * negs.idxOf (j, i) < n) := by omega
          have hdiv : (n + 3 * negs.idxOf (j, i) - n) / 3 = e.1 := by dsimp only [e]; omega
          have hlt_L : (n + 3 * negs.idxOf (j, i) - n) / 3 < L := hdiv ▸ e.2
          dsimp only [Literal.eval] at hev'
          rw [dite_eq_right hn_lt, dite_eq_left hlt_L, beq_true] at hev'
          have hxorig_eq : xOrigFin ⟨(n + 3 * negs.idxOf (j, i) - n) / 3, hlt_L⟩ =
              ⟨(E.clauses[j][i]).1, hv_lt⟩ := by
            rw [show (⟨(n + 3 * negs.idxOf (j, i) - n) / 3, hlt_L⟩ : Fin L) = e from Fin.ext hdiv]
            exact Fin.ext (hget_lit (hnegs_v e).1 (hnegs_v e).2.1 hj hi
              (congrArg Prod.fst hget_e) (congrArg Prod.snd hget_e))
          have hu_eq : uCanon ⟨(n + 3 * negs.idxOf (j, i) - n) / 3, hlt_L⟩ =
              !(σ ⟨(E.clauses[j][i]).1, hv_lt⟩) := by
            dsimp only [uCanon]; rw [hxorig_eq]
          rw [hu_eq] at hev'
          dsimp only [Literal.eval, σNat]
          rw [dite_eq_left hv_lt, hpf]
          simpa using hev'
      · intro hall c' hc'
        obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hc'
        have hj : j < m := List.mem_range.mp hjR
        rw [List.getD_eq_getElem _ _ hj]
        obtain ⟨lit, hlit, hev⟩ := List.any_eq_true.mp (hall _ (List.getElem_mem hj))
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hlit
        refine List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, ?_⟩
        rw [List.getD_eq_getElem _ _ hi]
        have hv_lt := hwf.1 (E.clauses[j][i]).1
          (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, _, List.getElem_mem hi⟩)
        by_cases hpol : (E.clauses[j][i]).2 = true
        · rw [ite_eq_left hpol]
          dsimp only [Literal.eval, σNat] at hev ⊢
          rw [dite_eq_left hv_lt] at hev ⊢
          rw [hpol] at hev; exact hev
        · rw [ite_eq_right hpol]
          have hpf : (E.clauses[j][i]).2 = false := Bool.eq_false_iff.mpr hpol
          have hm_neg : (j, i) ∈ negs := (mem_eqNegOccs_iff E.clauses (j, i)).mpr ⟨hj, hi, hpf⟩
          let e : Fin L := ⟨negs.idxOf (j, i), List.idxOf_lt_length_of_mem hm_neg⟩
          have hget_e : negs[e.1] = (j, i) := List.getElem_idxOf e.2
          have hn_lt : ¬ (n + 3 * negs.idxOf (j, i) < n) := by omega
          have hdiv : (n + 3 * negs.idxOf (j, i) - n) / 3 = e.1 := by dsimp only [e]; omega
          have hlt_L : (n + 3 * negs.idxOf (j, i) - n) / 3 < L := hdiv ▸ e.2
          dsimp only [Literal.eval]
          rw [dite_eq_right hn_lt, dite_eq_left hlt_L, beq_true]
          have hxorig_eq : xOrigFin ⟨(n + 3 * negs.idxOf (j, i) - n) / 3, hlt_L⟩ =
              ⟨(E.clauses[j][i]).1, hv_lt⟩ := by
            rw [show (⟨(n + 3 * negs.idxOf (j, i) - n) / 3, hlt_L⟩ : Fin L) = e from Fin.ext hdiv]
            exact Fin.ext (hget_lit (hnegs_v e).1 (hnegs_v e).2.1 hj hi
              (congrArg Prod.fst hget_e) (congrArg Prod.snd hget_e))
          have hu_eq : uCanon ⟨(n + 3 * negs.idxOf (j, i) - n) / 3, hlt_L⟩ =
              !(σ ⟨(E.clauses[j][i]).1, hv_lt⟩) := by
            dsimp only [uCanon]; rw [hxorig_eq]
          rw [hu_eq]
          dsimp only [Literal.eval, σNat] at hev
          rw [dite_eq_left hv_lt, hpf] at hev
          simpa using hev
    have hwt_canon : wt σ uCanon = if E.eval σ = true then 1 else 0 := by
      dsimp only [wt]
      rw [hprod_canon, hmain_canon]
      have heq_and :
          ((E.eqs.all fun p ↦ σNat σ p.1 == σNat σ p.2) = true ∧
            E.clauses.eval (σNat σ) = true) ↔ E.eval σ = true := by
        rw [EqCNF.eval_eq_and]; dsimp only [σNat]
        rw [Bool.and_eq_true, and_comm]
      by_cases hev : E.eval σ = true
      · rw [ite_eq_left (heq_and.mpr hev), ite_eq_left hev]
      · rw [ite_eq_right (mt heq_and.mp hev), ite_eq_right hev]
    rwa [hwt_canon] at hsum_u
  have hsum_all :
      (∑ σ : Fin n → Bool, ∑ u : Fin L → Bool, wt σ u) ≡
        (∑ σ : Fin n → Bool, if E.eval σ then 1 else 0) [MOD 2 ^ r] := by
    have hgen : ∀ S : Finset (Fin n → Bool),
        (∑ σ ∈ S, ∑ u : Fin L → Bool, wt σ u) ≡
          (∑ σ ∈ S, if E.eval σ then 1 else 0) [MOD 2 ^ r] := by
      intro S; induction S using Finset.induction_on with
      | empty => simp [Nat.ModEq]
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (hinner_mod a).add ih
    exact hgen Finset.univ
  have hmc_rhs : (∑ σ : Fin n → Bool, if E.eval σ = true then 1 else 0) = E.modelCount := by
    simp only [EqCNF.modelCount_eq_card, Finset.card_filter]; rfl
  exact hmc_rhs ▸ hsum_all

end Papers.arxiv_2304_02524

end
