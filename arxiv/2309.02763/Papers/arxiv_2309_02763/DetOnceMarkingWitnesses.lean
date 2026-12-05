module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, Luca Prigioniero,
   "Once-Marking and Always-Marking 1-Limited Automata", arXiv:2309.02763,
   https://arxiv.org/abs/2309.02763, DOI: https://doi.org/10.4204/EPTCS.386.17. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02763.Defs
public import Papers.arxiv_2309_02763.DetOnceMarkingGraph

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Sharpness, Graph-Cycle, and Non-Vacuity Witnesses for Theorem 5 (`th:det-OM`)

This module provides concrete compiling witnesses under standard Lean axioms accompanying
Theorem 5 (`th:det-OM`, `main.tex:761-922`) of Giovanni Pighizzini and Luca Prigioniero,
*"Once-Marking and Always-Marking 1-Limited Automata"* (`arXiv:2309.02763`):

- `frozenMarkTwiceM` and `frozen_mark_twice_counterexample`: a `5`-state binary `D-OM-1-LA`
  executing its marking transition twice on `[false, true, false]` (first on an already-frozen
  cell, then marking an unvisited cell), witnessing the necessity of `NoFrozenMarkBeforeMark`
  relative to `main.tex:858-860`.
- `markingCycleM` and `marking_cycle_and_nonvacuity_witness`: a `3`-state binary `D-OM-1-LA`
  satisfying `NoFrozenMarkBeforeMark` whose unmodified unmarked transition relation has a `2`-cycle
  through its marking root `(0, 1)` on `[false, false]` (pruned to a sink in `preNext`, refining
  `main.tex:888-891`), simultaneously witnessing joint non-vacuity of `det_omLA_to_twoWayDFA`.
-/

public section

namespace Papers.arxiv_2309_02763

/-! ### Sharpness, Graph-Cycle, and Non-Vacuity Witnesses -/

section Witnesses

/-- `5`-state binary `D-OM-1-LA` executing its marking transition `(2, false) ↦ (3, false•, left)`
first on frozen cell `0` (where the mark is ignored) and then on unvisited cell `2` (marking cell
`2`), accepting `[false, true, false]` (`aba`). -/
def frozenMarkTwiceM : OneLimitedAutomaton (Fin 5) Bool (MarkedSym Bool) where
  step q s := match q.val, s with
    | 0, .sym (.unmarked false) => {(1, .unmarked false, .right)}
    | 1, .sym (.unmarked true) => {(2, .unmarked true, .left)}
    | 2, .sym (.unmarked false) => {(3, .marked false, .left)}
    | 3, .lend => {(3, .unmarked false, .right)}
    | 3, .sym (.unmarked false) => {(3, .unmarked false, .right)}
    | 3, .sym (.unmarked true) => {(2, .unmarked true, .right)}
    | 2, .sym (.marked false) => {(4, .marked false, .right)}
    | 4, .rend => {(4, .unmarked false, .right)}
    | _, _ => ∅
  start := 0
  accept := {4}
  ofInput := MarkedSym.ofInput

/-- **Counterexample to `main.tex:858-860` without `NoFrozenMarkBeforeMark`**: `frozenMarkTwiceM`
is a `5`-state deterministic once-marking `1-LA` that violates `NoFrozenMarkBeforeMark`, executes
its marking transition on frozen cell `0` before marking cell `2`, and accepts
`[false, true, false]`. -/
theorem frozen_mark_twice_counterexample :
    frozenMarkTwiceM.IsDeterministic ∧
    frozenMarkTwiceM.IsOnceMarking ∧
    ¬ frozenMarkTwiceM.NoFrozenMarkBeforeMark ∧
    [false, true, false] ∈ frozenMarkTwiceM.language := by
  have hdet : frozenMarkTwiceM.IsDeterministic := by
    rw [OneLimitedAutomaton.isDeterministic_iff]
    intro q s t₁ ht₁ t₂ ht₂
    fin_cases q <;> cases s with
    | lend => simp_all [frozenMarkTwiceM]
    | rend => simp_all [frozenMarkTwiceM]
    | sym x => cases x with
      | unmarked b => cases b <;> simp_all [frozenMarkTwiceM]
      | marked b => cases b <;> simp_all [frozenMarkTwiceM]
  -- On any input `w`, every reachable configuration of `frozenMarkTwiceM` marks at most cell `2`.
  have hreach_inv : ∀ (w : List Bool)
      (c : OneLimitedAutomaton.Cfg (Fin 5) (MarkedSym Bool) w),
      frozenMarkTwiceM.Reachable w c →
      (∀ i : Fin w.length,
        (c.tape i = .unmarked w[i] ∨ c.tape i = .marked w[i]) ∧
        (c.tape i = .marked w[i] → i.val = 2)) ∧
      (c.state = 2 → c.pos.val = 1 ∨ c.pos.val = 3) ∧
      (c.state = 2 → c.pos.val = 1 → ∀ h0 : 0 < w.length, c.visited ⟨0, h0⟩ = true) ∧
      (c.state = 3 → c.pos.val ≤ 2) ∧
      (c.state = 0 → c.pos.val = 1) ∧
      (c.state = 1 → c.pos.val = 2 ∧
        (∀ h0 : 0 < w.length, c.visited ⟨0, h0⟩ = true ∧ c.tape ⟨0, h0⟩ = .unmarked false)) ∧
      ((c.state = 2 ∨ c.state = 3) →
        (∀ h0 : 0 < w.length, c.tape ⟨0, h0⟩ = .unmarked false) ∧
        (∀ h1 : 1 < w.length, c.tape ⟨1, h1⟩ = .unmarked true)) := by
    intro w c hrc
    rw [OneLimitedAutomaton.reachable_iff] at hrc
    induction hrc with
    | refl =>
      refine ⟨fun i => ⟨Or.inl (by simp [frozenMarkTwiceM, MarkedSym.ofInput_apply]),
        fun h => by simp [frozenMarkTwiceM, MarkedSym.ofInput_apply] at h⟩,
        fun h => by simp [frozenMarkTwiceM] at h,
        fun h => by simp [frozenMarkTwiceM] at h,
        fun h => by simp [frozenMarkTwiceM] at h,
        fun _ => by simp,
        fun h => by simp [frozenMarkTwiceM] at h,
        fun h => by rcases h with h | h <;> simp [frozenMarkTwiceM] at h⟩
    | @tail a b hab hstep ih =>
      rcases ih with ⟨htape, h2pos, h2vis, h3pos, h0pos, h1pos, h23⟩
      by_cases hp0 : a.pos.val = 0
      · rw [OneLimitedAutomaton.step_lend_iff _ hp0] at hstep
        rcases hstep with ⟨γ, htr, hbp, hbt, hbv⟩
        have hq : a.state = 3 ∧ b.state = 3 := by
          generalize hs : a.state = st
          fin_cases st <;> dsimp only at hs
          · simp [frozenMarkTwiceM, hs] at htr
          · simp [frozenMarkTwiceM, hs] at htr
          · simp [frozenMarkTwiceM, hs] at htr
          · exact ⟨rfl, (by simpa [frozenMarkTwiceM, hs] using htr : b.state = 3 ∧ _).1⟩
          · simp [frozenMarkTwiceM, hs] at htr
        refine ⟨by rw [hbt]; exact htape,
          fun h => by simp [hq.2] at h,
          fun h => by simp [hq.2] at h,
          fun _ => by omega,
          fun h => by simp [hq.2] at h,
          fun h => by simp [hq.2] at h,
          fun _ => by rw [hbt]; exact h23 (Or.inr hq.1)⟩
      · by_cases hp1 : a.pos.val ≤ w.length
        · rw [OneLimitedAutomaton.step_cell_iff _ (by omega) hp1] at hstep
          rcases hstep with ⟨γ, d, htr, hbp, hbt, hbv⟩
          set idx : Fin w.length := ⟨a.pos.val - 1, by omega⟩
          have hsym := (htape idx).1
          generalize hq : a.state = st
          fin_cases st <;> (dsimp only at hq; simp only [hq] at htr)
          · -- state 0
            have ha0 : a.pos.val = 1 := h0pos hq
            have htr' : b.state = 1 ∧ γ = .unmarked false ∧ d = .right ∧
                a.tape idx = .unmarked false := by
              cases ht : a.tape idx with
              | unmarked x =>
                cases x with
                | false =>
                  have h' : b.state = 1 ∧ γ = .unmarked false ∧ d = .right := by
                    simpa [frozenMarkTwiceM, ht] using htr
                  exact ⟨h'.1, h'.2.1, h'.2.2, rfl⟩
                | true => simp [frozenMarkTwiceM, ht] at htr
              | marked x => simp [frozenMarkTwiceM, ht] at htr
            rcases htr' with ⟨hbq, hγ, hd, hti⟩
            refine ⟨?_, fun h => by simp [hbq] at h, fun h => by simp [hbq] at h,
              fun h => by simp [hbq] at h, fun h => by simp [hbq] at h, ?_,
              fun h => by rcases h with h | h <;> simp [hbq] at h⟩
            · intro i
              rw [hbt]
              by_cases hv : a.visited idx <;>
                simp only [hv, ite_true, Bool.false_eq_true, ite_false]
              · exact htape i
              · by_cases hi : i = idx
                · subst hi; rw [Function.update_self, hγ]
                  rcases hsym with hu | hm
                  · rw [hu] at hti
                    exact ⟨Or.inl (by rw [MarkedSym.unmarked.inj hti]), fun h => by cases h⟩
                  · rw [hm] at hti; cases hti
                · rw [Function.update_of_ne hi]; exact htape i
            · intro _
              refine ⟨by simp [hbp, hd, ha0], fun h0 => ?_⟩
              have heq : (⟨0, h0⟩ : Fin w.length) = idx := Fin.ext (by simp [idx, ha0])
              refine ⟨by rw [hbv, heq, Function.update_self], ?_⟩
              rw [hbt, heq]
              by_cases hv : a.visited idx <;>
                simp only [hv, ite_true, Bool.false_eq_true, ite_false]
              · exact hti
              · rw [Function.update_self, hγ]
          · -- state 1
            have ha1 := h1pos hq
            have htr' : b.state = 2 ∧ γ = .unmarked true ∧ d = .left ∧
                a.tape idx = .unmarked true := by
              cases ht : a.tape idx with
              | unmarked x =>
                cases x with
                | false => simp [frozenMarkTwiceM, ht] at htr
                | true =>
                  have h' : b.state = 2 ∧ γ = .unmarked true ∧ d = .left := by
                    simpa [frozenMarkTwiceM, ht] using htr
                  exact ⟨h'.1, h'.2.1, h'.2.2, rfl⟩
              | marked x => simp [frozenMarkTwiceM, ht] at htr
            rcases htr' with ⟨hbq, hγ, hd, hti⟩
            have hidx1 : idx.val = 1 := by simp [idx, ha1.1]
            refine ⟨?_, fun _ => Or.inl (by simp [hbp, hd, ha1.1]),
              fun _ _ h0 => by
                rw [hbv]; by_cases heq : (⟨0, h0⟩ : Fin w.length) = idx
                · rw [heq, Function.update_self]
                · rw [Function.update_of_ne heq]; exact (ha1.2 h0).1,
              fun h => by simp [hbq] at h, fun h => by simp [hbq] at h,
              fun h => by simp [hbq] at h, fun _ => ?_⟩
            · intro i; rw [hbt]
              by_cases hv : a.visited idx <;>
                simp only [hv, ite_true, Bool.false_eq_true, ite_false]
              · exact htape i
              · by_cases hi : i = idx
                · subst hi; rw [Function.update_self, hγ]
                  rcases hsym with hu | hm
                  · rw [hu] at hti
                    exact ⟨Or.inl (by rw [MarkedSym.unmarked.inj hti]), fun h => by cases h⟩
                  · rw [hm] at hti; cases hti
                · rw [Function.update_of_ne hi]; exact htape i
            · refine ⟨fun h0 => ?_, fun h1 => ?_⟩
              · rw [hbt]
                have hne0 : (⟨0, h0⟩ : Fin w.length) ≠ idx := by
                  intro heq; have := congrArg Fin.val heq; simp [hidx1] at this
                by_cases hv : a.visited idx <;>
                  simp only [hv, ite_true, Bool.false_eq_true, ite_false]
                · exact (ha1.2 h0).2
                · rw [Function.update_of_ne hne0]; exact (ha1.2 h0).2
              · rw [hbt]
                have heq : (⟨1, h1⟩ : Fin w.length) = idx := Fin.ext hidx1.symm
                by_cases hv : a.visited idx <;>
                  simp only [hv, ite_true, Bool.false_eq_true, ite_false]
                · rw [heq]; exact hti
                · rw [heq, Function.update_self, hγ]
          · -- state 2
            have ha2 := h2pos hq
            have ha23 := h23 (Or.inl hq)
            cases ht : a.tape idx with
            | unmarked x =>
              cases x with
              | true => simp [frozenMarkTwiceM, ht] at htr
              | false =>
                have ⟨hbq, hγ, hd⟩ : b.state = 3 ∧ γ = .marked false ∧ d = .left := by
                  simpa [frozenMarkTwiceM, ht] using htr
                have hwidx : w[idx] = false := by
                  rcases hsym with hu | hm
                  · rw [hu] at ht; exact MarkedSym.unmarked.inj ht
                  · rw [hm] at ht; cases ht
                refine ⟨?_, fun h => by simp [hbq] at h, fun h => by simp [hbq] at h,
                  fun _ => by rcases ha2 with h | h <;> simp [hbp, hd, h],
                  fun h => by simp [hbq] at h, fun h => by simp [hbq] at h,
                  fun _ => ?_⟩
                · intro i; rw [hbt]
                  by_cases hv : a.visited idx <;>
                    simp only [hv, ite_true, Bool.false_eq_true, ite_false]
                  · exact htape i
                  · by_cases hi : i = idx
                    · subst hi; rw [Function.update_self, hγ]
                      have hidx2 : idx.val = 2 := by
                        rcases ha2 with ha1 | ha3
                        · have hv0 := h2vis hq ha1 (by omega)
                          have h0eq : idx = ⟨0, by omega⟩ := Fin.ext (by simp [idx, ha1])
                          rw [h0eq] at hv; exact False.elim (hv hv0)
                        · simp [idx, ha3]
                      exact ⟨Or.inr (by rw [hwidx]), fun _ => hidx2⟩
                    · rw [Function.update_of_ne hi]; exact htape i
                · refine ⟨fun h0 => ?_, fun h1 => ?_⟩
                  · rw [hbt]
                    by_cases hv : a.visited idx <;>
                      simp only [hv, ite_true, Bool.false_eq_true, ite_false]
                    · exact ha23.1 h0
                    · have hidx2 : idx.val = 2 := by
                        rcases ha2 with ha1 | ha3
                        · have hv0 := h2vis hq ha1 (by omega)
                          have h0eq : idx = ⟨0, by omega⟩ := Fin.ext (by simp [idx, ha1])
                          rw [h0eq] at hv; exact False.elim (hv hv0)
                        · simp [idx, ha3]
                      have hne0 : (⟨0, h0⟩ : Fin w.length) ≠ idx := by
                        intro heq; have := congrArg Fin.val heq; simp [hidx2] at this
                      rw [Function.update_of_ne hne0]; exact ha23.1 h0
                  · rw [hbt]
                    by_cases hv : a.visited idx <;>
                      simp only [hv, ite_true, Bool.false_eq_true, ite_false]
                    · exact ha23.2 h1
                    · have hne1 : (⟨1, h1⟩ : Fin w.length) ≠ idx := by
                        intro heq; have := congrArg Fin.val heq; rcases ha2 with h | h <;>
                          simp [idx, h] at this
                      rw [Function.update_of_ne hne1]; exact ha23.2 h1
            | marked x =>
              cases x with
              | true => simp [frozenMarkTwiceM, ht] at htr
              | false =>
                have ⟨hbq, hγ, hd⟩ : b.state = 4 ∧ γ = .marked false ∧ d = .right := by
                  simpa [frozenMarkTwiceM, ht] using htr
                refine ⟨?_, fun h => by simp [hbq] at h, fun h => by simp [hbq] at h,
                  fun h => by simp [hbq] at h, fun h => by simp [hbq] at h,
                  fun h => by simp [hbq] at h,
                  fun h => by rcases h with h | h <;> simp [hbq] at h⟩
                intro i; rw [hbt]
                by_cases hv : a.visited idx <;>
                  simp only [hv, ite_true, Bool.false_eq_true, ite_false]
                · exact htape i
                · by_cases hi : i = idx
                  · subst hi; rw [Function.update_self, hγ, ← ht]; exact htape idx
                  · rw [Function.update_of_ne hi]; exact htape i
          · -- state 3
            have ha3 := h3pos hq
            have ha23 := h23 (Or.inr hq)
            cases ht : a.tape idx with
            | marked x => simp [frozenMarkTwiceM, ht] at htr
            | unmarked x =>
              cases x with
              | false =>
                have ⟨hbq, hγ, hd⟩ : b.state = 3 ∧ γ = .unmarked false ∧ d = .right := by
                  simpa [frozenMarkTwiceM, ht] using htr
                have ha_eq1 : a.pos.val = 1 := by
                  by_contra hne
                  have ha2' : a.pos.val = 2 := by omega
                  have h1 : 1 < w.length := by omega
                  have heq : idx = ⟨1, h1⟩ := Fin.ext (by simp [idx, ha2'])
                  rw [heq] at ht
                  have ht1 := ha23.2 h1
                  rw [ht1] at ht; cases ht
                refine ⟨?_, fun h => by simp [hbq] at h, fun h => by simp [hbq] at h,
                  fun _ => by simp [hbp, hd, ha_eq1], fun h => by simp [hbq] at h,
                  fun h => by simp [hbq] at h, fun _ => ?_⟩
                · intro i; rw [hbt]
                  by_cases hv : a.visited idx <;>
                    simp only [hv, ite_true, Bool.false_eq_true, ite_false]
                  · exact htape i
                  · by_cases hi : i = idx
                    · subst hi; rw [Function.update_self, hγ, ← ht]; exact htape idx
                    · rw [Function.update_of_ne hi]; exact htape i
                · refine ⟨fun h0 => ?_, fun h1 => ?_⟩
                  · rw [hbt]
                    have heq : (⟨0, h0⟩ : Fin w.length) = idx := Fin.ext (by simp [idx, ha_eq1])
                    by_cases hv : a.visited idx <;>
                      simp only [hv, ite_true, Bool.false_eq_true, ite_false]
                    · exact ha23.1 h0
                    · rw [heq, Function.update_self, hγ]
                  · rw [hbt]
                    have hne1 : (⟨1, h1⟩ : Fin w.length) ≠ idx := by
                      intro heq; have := congrArg Fin.val heq; simp [idx, ha_eq1] at this
                    by_cases hv : a.visited idx <;>
                      simp only [hv, ite_true, Bool.false_eq_true, ite_false]
                    · exact ha23.2 h1
                    · rw [Function.update_of_ne hne1]; exact ha23.2 h1
              | true =>
                have ⟨hbq, hγ, hd⟩ : b.state = 2 ∧ γ = .unmarked true ∧ d = .right := by
                  simpa [frozenMarkTwiceM, ht] using htr
                have ha_eq2 : a.pos.val = 2 := by
                  by_contra hne
                  have ha1' : a.pos.val = 1 := by omega
                  have h0 : 0 < w.length := by omega
                  have heq : idx = ⟨0, h0⟩ := Fin.ext (by simp [idx, ha1'])
                  rw [heq] at ht
                  have ht0 := ha23.1 h0
                  rw [ht0] at ht; cases ht
                refine ⟨?_, fun _ => Or.inr (by simp [hbp, hd, ha_eq2]),
                  fun _ hb1 _ => by simp [hbp, hd, ha_eq2] at hb1,
                  fun h => by simp [hbq] at h, fun h => by simp [hbq] at h,
                  fun h => by simp [hbq] at h, fun _ => ?_⟩
                · intro i; rw [hbt]
                  by_cases hv : a.visited idx <;>
                    simp only [hv, ite_true, Bool.false_eq_true, ite_false]
                  · exact htape i
                  · by_cases hi : i = idx
                    · subst hi; rw [Function.update_self, hγ, ← ht]; exact htape idx
                    · rw [Function.update_of_ne hi]; exact htape i
                · refine ⟨fun h0 => ?_, fun h1 => ?_⟩
                  · rw [hbt]
                    have hne0 : (⟨0, h0⟩ : Fin w.length) ≠ idx := by
                      intro heq; have := congrArg Fin.val heq; simp [idx, ha_eq2] at this
                    by_cases hv : a.visited idx <;>
                      simp only [hv, ite_true, Bool.false_eq_true, ite_false]
                    · exact ha23.1 h0
                    · rw [Function.update_of_ne hne0]; exact ha23.1 h0
                  · rw [hbt]
                    have heq : (⟨1, h1⟩ : Fin w.length) = idx := Fin.ext (by simp [idx, ha_eq2])
                    by_cases hv : a.visited idx <;>
                      simp only [hv, ite_true, Bool.false_eq_true, ite_false]
                    · exact ha23.2 h1
                    · rw [heq, Function.update_self, hγ]
          · -- state 4
            simp [frozenMarkTwiceM] at htr
        · have hle : a.pos.val ≤ w.length + 1 := by
            by_contra hgt; exact OneLimitedAutomaton.not_step_halted _ (by omega) hstep
          have hp2 : a.pos.val = w.length + 1 := by omega
          rw [OneLimitedAutomaton.step_rend_iff _ hp2] at hstep
          rcases hstep with ⟨γ, d, htr, hbp, hbt, hbv⟩
          have hq : a.state = 4 ∧ b.state = 4 := by
            generalize hs : a.state = st
            fin_cases st <;> dsimp only at hs
            · simp [frozenMarkTwiceM, hs] at htr
            · simp [frozenMarkTwiceM, hs] at htr
            · simp [frozenMarkTwiceM, hs] at htr
            · simp [frozenMarkTwiceM, hs] at htr
            · exact ⟨rfl, (by simpa [frozenMarkTwiceM, hs] using htr : b.state = 4 ∧ _).1⟩
          refine ⟨by rw [hbt]; exact htape,
            fun h => by simp [hq.2] at h,
            fun h => by simp [hq.2] at h,
            fun h => by simp [hq.2] at h,
            fun h => by simp [hq.2] at h,
            fun h => by simp [hq.2] at h,
            fun h => by rcases h with h | h <;> simp [hq.2] at h⟩
  have hom : frozenMarkTwiceM.IsOnceMarking := by
    rw [OneLimitedAutomaton.isOnceMarking_iff]
    refine ⟨rfl, fun w c hrc => ?_⟩
    have hi := (hreach_inv w c hrc).1
    exact ⟨fun i => (hi i).1, fun i hmi j hmj => Fin.ext (by
      rw [(hi i).2 hmi, (hi j).2 hmj])⟩
  -- Witness `¬ NoFrozenMarkBeforeMark` and `[false, true, false] ∈ language` by explicit steps.
  let w : List Bool := [false, true, false]
  let t0 : Fin w.length → MarkedSym Bool := fun i => .unmarked w[i]
  let v0 : Fin w.length → Bool := fun _ => false
  let c0 : OneLimitedAutomaton.Cfg (Fin 5) (MarkedSym Bool) w := ⟨0, ⟨1, by decide⟩, t0, v0⟩
  have hc0 : frozenMarkTwiceM.initCfg w = c0 := by
    cases h : frozenMarkTwiceM.initCfg w with
    | mk st pos tp vis =>
      have h1 : st = 0 := by
        have hs := frozenMarkTwiceM.initCfg_state w; rw [h] at hs; exact hs
      have h2 : pos = ⟨1, by decide⟩ := by
        ext; have hp := frozenMarkTwiceM.initCfg_pos w; rw [h] at hp; exact hp
      have h3 : tp = t0 := by
        funext i
        have ht := frozenMarkTwiceM.initCfg_tape w i
        rw [h] at ht
        simpa [frozenMarkTwiceM, MarkedSym.ofInput_apply, t0] using ht
      have h4 : vis = v0 := by
        funext i; have hv := frozenMarkTwiceM.initCfg_visited w i; rw [h] at hv; exact hv
      subst h1; subst h2; subst h3; subst h4; rfl
  let c1 : OneLimitedAutomaton.Cfg (Fin 5) (MarkedSym Bool) w :=
    ⟨1, ⟨2, by decide⟩, t0, Function.update v0 ⟨0, by decide⟩ true⟩
  let c2 : OneLimitedAutomaton.Cfg (Fin 5) (MarkedSym Bool) w :=
    ⟨2, ⟨1, by decide⟩, t0, Function.update c1.visited ⟨1, by decide⟩ true⟩
  have hs01 : frozenMarkTwiceM.Step w c0 c1 := by
    rw [OneLimitedAutomaton.step_cell_iff _ (by decide) (by decide)]
    refine ⟨.unmarked false, .right, by simp [frozenMarkTwiceM, c0, c1, t0, w],
      by decide, ?_, rfl⟩
    funext i; fin_cases i <;> rfl
  have hs12 : frozenMarkTwiceM.Step w c1 c2 := by
    rw [OneLimitedAutomaton.step_cell_iff _ (by decide) (by decide)]
    refine ⟨.unmarked true, .left, by simp [frozenMarkTwiceM, c1, c2, t0, w],
      by decide, ?_, rfl⟩
    funext i; fin_cases i <;> rfl
  have hrc2 : frozenMarkTwiceM.Reachable w c2 := by
    rw [OneLimitedAutomaton.reachable_iff, hc0]
    exact (Relation.ReflTransGen.refl.tail hs01).tail hs12
  have hnot_nfm : ¬ frozenMarkTwiceM.NoFrozenMarkBeforeMark := by
    rw [OneLimitedAutomaton.noFrozenMarkBeforeMark_iff]
    intro h
    have hvf := h w c2 hrc2 (fun i => rfl) (by decide) (by decide) 3 .left
      (by simp [frozenMarkTwiceM, c2, w])
    simp [c2, c1, v0] at hvf
  -- Continue the run from `c2` to acceptance!
  let c3 : OneLimitedAutomaton.Cfg (Fin 5) (MarkedSym Bool) w :=
    ⟨3, ⟨0, by decide⟩, t0, Function.update c2.visited ⟨0, by decide⟩ true⟩
  let c4 : OneLimitedAutomaton.Cfg (Fin 5) (MarkedSym Bool) w :=
    ⟨3, ⟨1, by decide⟩, t0, c3.visited⟩
  let c5 : OneLimitedAutomaton.Cfg (Fin 5) (MarkedSym Bool) w :=
    ⟨3, ⟨2, by decide⟩, t0, Function.update c4.visited ⟨0, by decide⟩ true⟩
  let c6 : OneLimitedAutomaton.Cfg (Fin 5) (MarkedSym Bool) w :=
    ⟨2, ⟨3, by decide⟩, t0, Function.update c5.visited ⟨1, by decide⟩ true⟩
  let tMark : Fin w.length → MarkedSym Bool := Function.update t0 ⟨2, by decide⟩ (.marked false)
  let c7 : OneLimitedAutomaton.Cfg (Fin 5) (MarkedSym Bool) w :=
    ⟨3, ⟨2, by decide⟩, tMark, Function.update c6.visited ⟨2, by decide⟩ true⟩
  let c8 : OneLimitedAutomaton.Cfg (Fin 5) (MarkedSym Bool) w :=
    ⟨2, ⟨3, by decide⟩, tMark, Function.update c7.visited ⟨1, by decide⟩ true⟩
  let c9 : OneLimitedAutomaton.Cfg (Fin 5) (MarkedSym Bool) w :=
    ⟨4, ⟨4, by decide⟩, tMark, Function.update c8.visited ⟨2, by decide⟩ true⟩
  let c10 : OneLimitedAutomaton.Cfg (Fin 5) (MarkedSym Bool) w :=
    ⟨4, ⟨5, by decide⟩, tMark, c9.visited⟩
  have hs23 : frozenMarkTwiceM.Step w c2 c3 := by
    rw [OneLimitedAutomaton.step_cell_iff _ (by decide) (by decide)]
    refine ⟨.marked false, .left, by simp [frozenMarkTwiceM, c2, c3, t0, w],
      by decide, ?_, rfl⟩
    simp [c3, c2, c1, v0]
  have hs34 : frozenMarkTwiceM.Step w c3 c4 := by
    rw [OneLimitedAutomaton.step_lend_iff _ (by decide)]
    exact ⟨.unmarked false, by simp [frozenMarkTwiceM, c3, c4], by decide, rfl, rfl⟩
  have hs45 : frozenMarkTwiceM.Step w c4 c5 := by
    rw [OneLimitedAutomaton.step_cell_iff _ (by decide) (by decide)]
    refine ⟨.unmarked false, .right, by simp [frozenMarkTwiceM, c4, c5, t0, w],
      by decide, ?_, rfl⟩
    simp [c5, c4, c3, c2, c1, v0]
  have hs56 : frozenMarkTwiceM.Step w c5 c6 := by
    rw [OneLimitedAutomaton.step_cell_iff _ (by decide) (by decide)]
    refine ⟨.unmarked true, .right, by simp [frozenMarkTwiceM, c5, c6, t0, w],
      by decide, ?_, rfl⟩
    simp [c6, c5, c4, c3, c2, c1, v0]
  have hs67 : frozenMarkTwiceM.Step w c6 c7 := by
    rw [OneLimitedAutomaton.step_cell_iff _ (by decide) (by decide)]
    refine ⟨.marked false, .left, by simp [frozenMarkTwiceM, c6, c7, t0, w],
      by decide, ?_, rfl⟩
    simp [c7, c6, c5, c4, c3, c2, c1, v0, tMark]
  have hs78 : frozenMarkTwiceM.Step w c7 c8 := by
    rw [OneLimitedAutomaton.step_cell_iff _ (by decide) (by decide)]
    refine ⟨.unmarked true, .right, by simp [frozenMarkTwiceM, c7, c8, tMark, t0, w],
      by decide, by simp [c8, c7, c6, c5, c4, c3, c2, c1, v0], rfl⟩
  have hs89 : frozenMarkTwiceM.Step w c8 c9 := by
    rw [OneLimitedAutomaton.step_cell_iff _ (by decide) (by decide)]
    refine ⟨.marked false, .right, by simp [frozenMarkTwiceM, c8, c9, tMark],
      by decide, by simp [c9, c8, c7, c6, c5, c4, c3, c2, c1, v0], rfl⟩
  have hs910 : frozenMarkTwiceM.Step w c9 c10 := by
    rw [OneLimitedAutomaton.step_rend_iff _ (by decide)]
    exact ⟨.unmarked false, .right, by simp [frozenMarkTwiceM, c9, c10], by decide, rfl, rfl⟩
  have hmem : w ∈ frozenMarkTwiceM.language := by
    rw [OneLimitedAutomaton.mem_language_iff, OneLimitedAutomaton.accepts_iff]
    refine ⟨c10, ?_, (OneLimitedAutomaton.isAcceptingCfg_iff _ _).mpr
      ⟨by decide, by simp [frozenMarkTwiceM, c10]⟩⟩
    rw [OneLimitedAutomaton.reachable_iff, hc0]
    exact ((((((((((Relation.ReflTransGen.refl.tail hs01).tail hs12).tail hs23).tail hs34).tail
      hs45).tail hs56).tail hs67).tail hs78).tail hs89).tail hs910)
  exact ⟨hdet, hom, hnot_nfm, hmem⟩

/-- `3`-state binary `D-OM-1-LA` satisfying `NoFrozenMarkBeforeMark` that marks cell `0`, visits
cell `1`, returns to cell `0` (reading `false•`), and accepts `[false, false]`. Its unmodified
unmarked transition graph has a `2`-cycle `(0, 1) ↔ (1, 2)` through its marking root `(0, 1)`. -/
def markingCycleM : OneLimitedAutomaton (Fin 3) Bool (MarkedSym Bool) where
  step q s := match q.val, s with
    | 0, .sym (.unmarked false) => {(1, .marked false, .right)}
    | 1, .sym (.unmarked false) => {(0, .unmarked false, .left)}
    | 0, .sym (.marked false) => {(2, .marked false, .right)}
    | 2, .sym (.unmarked false) => {(2, .unmarked false, .right)}
    | 2, .rend => {(2, .unmarked false, .right)}
    | _, _ => ∅
  start := 0
  accept := {2}
  ofInput := MarkedSym.ofInput

/-- **Witness for `main.tex:888-891` and joint non-vacuity of Theorem 5**: `markingCycleM` is a
`3`-state `D-OM-1-LA` satisfying `NoFrozenMarkBeforeMark` that marks cell `0` and revisits it on
`[false, false]` (rejecting `[]`), while its unmodified unmarked transition relation has a
`2`-cycle `(0, 1) → (1, 2) → (0, 1)` through its marking root `(0, 1)` that is pruned to a sink
`preNext markingCycleM [false, false] (0, 1) = none`. -/
theorem marking_cycle_and_nonvacuity_witness :
    markingCycleM.IsDeterministic ∧
    markingCycleM.IsOnceMarking ∧
    markingCycleM.NoFrozenMarkBeforeMark ∧
    [false, false] ∈ markingCycleM.language ∧
    [] ∉ markingCycleM.language ∧
    ((1, .marked false, .right) ∈ markingCycleM.step 0 (.sym (.unmarked false)) ∧
      (0, .unmarked false, .left) ∈ markingCycleM.step 1 (.sym (.unmarked false))) ∧
    preNext markingCycleM [false, false] (0, ⟨1, by decide⟩) = none := by
  have hdet : markingCycleM.IsDeterministic := by
    rw [OneLimitedAutomaton.isDeterministic_iff]
    intro q s t₁ ht₁ t₂ ht₂
    fin_cases q <;> cases s with
    | lend => simp_all [markingCycleM]
    | rend => simp_all [markingCycleM]
    | sym x => cases x with
      | unmarked b => cases b <;> simp_all [markingCycleM]
      | marked b => cases b <;> simp_all [markingCycleM]
  have hreach_inv : ∀ (w : List Bool)
      (c : OneLimitedAutomaton.Cfg (Fin 3) (MarkedSym Bool) w),
      markingCycleM.Reachable w c →
      (∀ i : Fin w.length,
        (c.tape i = .unmarked w[i] ∨ c.tape i = .marked w[i]) ∧
        (c.tape i = .marked w[i] → i.val = 0)) ∧
      (c.state = 0 → c.pos.val = 1) ∧
      (c.state = 1 → c.pos.val = 2 ∧ ∀ h0 : 0 < w.length, c.tape ⟨0, h0⟩ = .marked false) ∧
      (c.state = 0 → ∀ h0 : 0 < w.length,
        c.visited ⟨0, h0⟩ = true → c.tape ⟨0, h0⟩ = .marked false) := by
    intro w c hrc
    rw [OneLimitedAutomaton.reachable_iff] at hrc
    induction hrc with
    | refl =>
      refine ⟨fun i => ⟨Or.inl (by simp [markingCycleM, MarkedSym.ofInput_apply]),
        fun h => by simp [markingCycleM, MarkedSym.ofInput_apply] at h⟩,
        fun _ => by simp,
        fun h => by simp [markingCycleM] at h,
        fun _ _ hv => by simp at hv⟩
    | @tail a b hab hstep ih =>
      rcases ih with ⟨htape, h0pos, h1pos, h0vis⟩
      by_cases hp0 : a.pos.val = 0
      · rw [OneLimitedAutomaton.step_lend_iff _ hp0] at hstep
        rcases hstep with ⟨_, htr, -⟩
        generalize hs : a.state = st
        fin_cases st <;> simp [markingCycleM, hs] at htr
      · by_cases hp1 : a.pos.val ≤ w.length
        · rw [OneLimitedAutomaton.step_cell_iff _ (by omega) hp1] at hstep
          rcases hstep with ⟨γ, d, htr, hbp, hbt, hbv⟩
          set idx : Fin w.length := ⟨a.pos.val - 1, by omega⟩
          have hsym := (htape idx).1
          generalize hq : a.state = st
          fin_cases st <;> (dsimp only at hq; simp only [hq] at htr)
          · -- state 0
            have ha0 : a.pos.val = 1 := h0pos hq
            have hidx0 : idx.val = 0 := by simp [idx, ha0]
            cases ht : a.tape idx with
            | unmarked x =>
              cases x with
              | true => simp [markingCycleM, ht] at htr
              | false =>
                have ⟨hbq, hγ, hd⟩ : b.state = 1 ∧ γ = .marked false ∧ d = .right := by
                  simpa [markingCycleM, ht] using htr
                have hw0 : w[idx] = false := by
                  rcases hsym with hu | hm
                  · rw [hu] at ht; exact MarkedSym.unmarked.inj ht
                  · rw [hm] at ht; cases ht
                have hnv : a.visited idx = false := by
                  by_contra hv
                  have hvt : a.visited idx = true := Bool.eq_true_of_not_eq_false hv
                  have h0' : 0 < w.length := by omega
                  have heq : idx = ⟨0, h0'⟩ := Fin.ext hidx0
                  rw [heq] at hvt ht
                  have hm := h0vis hq h0' hvt
                  rw [hm] at ht; cases ht
                refine ⟨?_, fun h => by simp [hbq] at h,
                  fun _ => ⟨by simp [hbp, hd, ha0], fun h0 => ?_⟩,
                  fun h => by simp [hbq] at h⟩
                · intro i; rw [hbt, hnv]
                  simp only [Bool.false_eq_true, ite_false]
                  by_cases hi : i = idx
                  · subst hi; rw [Function.update_self, hγ, hw0]
                    exact ⟨Or.inr rfl, fun _ => hidx0⟩
                  · rw [Function.update_of_ne hi]; exact htape i
                · rw [hbt, hnv]; simp only [Bool.false_eq_true, ite_false]
                  have heq : (⟨0, h0⟩ : Fin w.length) = idx := Fin.ext hidx0.symm
                  rw [heq, Function.update_self, hγ]
            | marked x =>
              cases x with
              | true => simp [markingCycleM, ht] at htr
              | false =>
                have ⟨hbq, hγ, hd⟩ : b.state = 2 ∧ γ = .marked false ∧ d = .right := by
                  simpa [markingCycleM, ht] using htr
                refine ⟨?_, fun h => by simp [hbq] at h,
                  fun h => by simp [hbq] at h, fun h => by simp [hbq] at h⟩
                intro i; rw [hbt]
                by_cases hv : a.visited idx <;>
                  simp only [hv, ite_true, Bool.false_eq_true, ite_false]
                · exact htape i
                · by_cases hi : i = idx
                  · subst hi; rw [Function.update_self, hγ, ← ht]; exact htape idx
                  · rw [Function.update_of_ne hi]; exact htape i
          · -- state 1
            have ha1 := h1pos hq
            cases ht : a.tape idx with
            | marked x => simp [markingCycleM, ht] at htr
            | unmarked x =>
              cases x with
              | true => simp [markingCycleM, ht] at htr
              | false =>
                have ⟨hbq, hγ, hd⟩ : b.state = 0 ∧ γ = .unmarked false ∧ d = .left := by
                  simpa [markingCycleM, ht] using htr
                have hidx1 : idx.val = 1 := by simp [idx, ha1.1]
                refine ⟨?_, fun _ => by simp [hbp, hd, ha1.1],
                  fun h => by simp [hbq] at h, fun _ h0 _ => ?_⟩
                · intro i; rw [hbt]
                  by_cases hv : a.visited idx <;>
                    simp only [hv, ite_true, Bool.false_eq_true, ite_false]
                  · exact htape i
                  · by_cases hi : i = idx
                    · subst hi; rw [Function.update_self, hγ, ← ht]; exact htape idx
                    · rw [Function.update_of_ne hi]; exact htape i
                · rw [hbt]
                  by_cases hv : a.visited idx <;>
                    simp only [hv, ite_true, Bool.false_eq_true, ite_false]
                  · exact ha1.2 h0
                  · have hne : (⟨0, h0⟩ : Fin w.length) ≠ idx := by
                      intro heq; have := congrArg Fin.val heq; simp [hidx1] at this
                    rw [Function.update_of_ne hne]; exact ha1.2 h0
          · -- state 2
            cases ht : a.tape idx with
            | marked x => simp [markingCycleM, ht] at htr
            | unmarked x =>
              cases x with
              | true => simp [markingCycleM, ht] at htr
              | false =>
                have ⟨hbq, hγ, hd⟩ : b.state = 2 ∧ γ = .unmarked false ∧ d = .right := by
                  simpa [markingCycleM, ht] using htr
                refine ⟨?_, fun h => by simp [hbq] at h,
                  fun h => by simp [hbq] at h, fun h => by simp [hbq] at h⟩
                intro i; rw [hbt]
                by_cases hv : a.visited idx <;>
                  simp only [hv, ite_true, Bool.false_eq_true, ite_false]
                · exact htape i
                · by_cases hi : i = idx
                  · subst hi; rw [Function.update_self, hγ, ← ht]; exact htape idx
                  · rw [Function.update_of_ne hi]; exact htape i
        · have hle : a.pos.val ≤ w.length + 1 := by
            by_contra hgt; exact OneLimitedAutomaton.not_step_halted _ (by omega) hstep
          have hp2 : a.pos.val = w.length + 1 := by omega
          rw [OneLimitedAutomaton.step_rend_iff _ hp2] at hstep
          rcases hstep with ⟨γ, d, htr, hbp, hbt, hbv⟩
          have hq : a.state = 2 ∧ b.state = 2 := by
            generalize hs : a.state = st
            fin_cases st <;> dsimp only at hs
            · simp [markingCycleM, hs] at htr
            · simp [markingCycleM, hs] at htr
            · exact ⟨rfl, (by simpa [markingCycleM, hs] using htr : b.state = 2 ∧ _).1⟩
          refine ⟨by rw [hbt]; exact htape,
            fun h => by simp [hq.2] at h,
            fun h => by simp [hq.2] at h,
            fun h => by simp [hq.2] at h⟩
  have hom : markingCycleM.IsOnceMarking := by
    rw [OneLimitedAutomaton.isOnceMarking_iff]
    refine ⟨rfl, fun w c hrc => ?_⟩
    have hi := (hreach_inv w c hrc).1
    exact ⟨fun i => (hi i).1, fun i hmi j hmj => Fin.ext (by rw [(hi i).2 hmi, (hi j).2 hmj])⟩
  have hnfm : markingCycleM.NoFrozenMarkBeforeMark := by
    rw [OneLimitedAutomaton.noFrozenMarkBeforeMark_iff]
    intro w c hrc hunm hp1 hple q' d htr
    have hq0 : c.state = 0 := by
      generalize hs : c.state = st
      generalize hx : w[c.pos.val - 1] = x at htr
      fin_cases st <;> dsimp only at hs
      · rfl
      · cases x <;> simp [markingCycleM, hs] at htr
      · cases x <;> simp [markingCycleM, hs] at htr
    have hinv := hreach_inv w c hrc
    have hc1 : c.pos.val = 1 := hinv.2.1 hq0
    by_contra hv
    have hvt : c.visited ⟨c.pos.val - 1, by omega⟩ = true :=
      Bool.eq_true_of_not_eq_false hv
    have h0' : 0 < w.length := by omega
    have hidx : (⟨c.pos.val - 1, by omega⟩ : Fin w.length) = ⟨0, h0'⟩ :=
      Fin.ext (by simp [hc1])
    rw [hidx] at hvt
    have hm := hinv.2.2.2 hq0 h0' hvt
    have hu := hunm ⟨0, h0'⟩
    rw [hm] at hu; cases hu
  -- Explicit accepting run on `[false, false]` and rejection of `[]`.
  let w : List Bool := [false, false]
  let tInit : Fin w.length → MarkedSym Bool := fun i => .unmarked w[i]
  let vInit : Fin w.length → Bool := fun _ => false
  let c0 : OneLimitedAutomaton.Cfg (Fin 3) (MarkedSym Bool) w :=
    ⟨0, ⟨1, by decide⟩, tInit, vInit⟩
  have hc0 : markingCycleM.initCfg w = c0 := by
    cases h : markingCycleM.initCfg w with
    | mk st pos tp vis =>
      have h1 : st = 0 := by
        have hs := markingCycleM.initCfg_state w; rw [h] at hs; exact hs
      have h2 : pos = ⟨1, by decide⟩ := by
        ext; have hp := markingCycleM.initCfg_pos w; rw [h] at hp; exact hp
      have h3 : tp = tInit := by
        funext i
        have ht := markingCycleM.initCfg_tape w i
        rw [h] at ht
        simpa [markingCycleM, MarkedSym.ofInput_apply, tInit] using ht
      have h4 : vis = vInit := by
        funext i; have hv := markingCycleM.initCfg_visited w i; rw [h] at hv; exact hv
      subst h1; subst h2; subst h3; subst h4; rfl
  let t0 : Fin w.length → MarkedSym Bool := Function.update tInit ⟨0, by decide⟩ (.marked false)
  let c1 : OneLimitedAutomaton.Cfg (Fin 3) (MarkedSym Bool) w :=
    ⟨1, ⟨2, by decide⟩, t0, Function.update vInit ⟨0, by decide⟩ true⟩
  let c2 : OneLimitedAutomaton.Cfg (Fin 3) (MarkedSym Bool) w :=
    ⟨0, ⟨1, by decide⟩, t0, Function.update c1.visited ⟨1, by decide⟩ true⟩
  let c3 : OneLimitedAutomaton.Cfg (Fin 3) (MarkedSym Bool) w :=
    ⟨2, ⟨2, by decide⟩, t0, Function.update c2.visited ⟨0, by decide⟩ true⟩
  let c4 : OneLimitedAutomaton.Cfg (Fin 3) (MarkedSym Bool) w :=
    ⟨2, ⟨3, by decide⟩, t0, Function.update c3.visited ⟨1, by decide⟩ true⟩
  let c5 : OneLimitedAutomaton.Cfg (Fin 3) (MarkedSym Bool) w :=
    ⟨2, ⟨4, by decide⟩, t0, c4.visited⟩
  have hs01 : markingCycleM.Step w c0 c1 := by
    rw [OneLimitedAutomaton.step_cell_iff _ (by decide) (by decide)]
    exact ⟨.marked false, .right, by simp [markingCycleM, c0, c1, tInit, w],
      by decide, by simp [c0, c1, vInit, t0], rfl⟩
  have hs12 : markingCycleM.Step w c1 c2 := by
    rw [OneLimitedAutomaton.step_cell_iff _ (by decide) (by decide)]
    refine ⟨.unmarked false, .left, by simp [markingCycleM, c1, c2, t0, tInit, w],
      by decide, ?_, rfl⟩
    funext i; fin_cases i <;> simp [c1, c2, vInit, t0, tInit, w]
  have hs23 : markingCycleM.Step w c2 c3 := by
    rw [OneLimitedAutomaton.step_cell_iff _ (by decide) (by decide)]
    refine ⟨.marked false, .right, by simp [markingCycleM, c2, c3, t0],
      by decide, by simp [c2, c3, c1, vInit], rfl⟩
  have hs34 : markingCycleM.Step w c3 c4 := by
    rw [OneLimitedAutomaton.step_cell_iff _ (by decide) (by decide)]
    refine ⟨.unmarked false, .right, by simp [markingCycleM, c3, c4, t0, tInit, w],
      by decide, by simp [c3, c4, c2, c1, vInit], rfl⟩
  have hs45 : markingCycleM.Step w c4 c5 := by
    rw [OneLimitedAutomaton.step_rend_iff _ (by decide)]
    exact ⟨.unmarked false, .right, by simp [markingCycleM, c4, c5], by decide, rfl, rfl⟩
  have hmem : w ∈ markingCycleM.language := by
    rw [OneLimitedAutomaton.mem_language_iff, OneLimitedAutomaton.accepts_iff]
    refine ⟨c5, ?_, (OneLimitedAutomaton.isAcceptingCfg_iff _ _).mpr
      ⟨by decide, by simp [markingCycleM, c5]⟩⟩
    rw [OneLimitedAutomaton.reachable_iff, hc0]
    exact (((((Relation.ReflTransGen.refl.tail hs01).tail hs12).tail hs23).tail hs34).tail hs45)
  have hnot_nil : [] ∉ markingCycleM.language := by
    rw [OneLimitedAutomaton.mem_language_iff, OneLimitedAutomaton.accepts_iff]
    rintro ⟨c_acc, hrc, hacc⟩
    rw [OneLimitedAutomaton.reachable_iff] at hrc
    rcases Relation.ReflTransGen.cases_head hrc with rfl | ⟨mid, hstep, _⟩
    · rw [OneLimitedAutomaton.isAcceptingCfg_iff] at hacc
      simp [markingCycleM] at hacc
    · rw [OneLimitedAutomaton.step_rend_iff _ (by simp)] at hstep
      rcases hstep with ⟨_, _, htr, -⟩
      simp [markingCycleM] at htr
  have hsink : preNext markingCycleM [false, false] (0, ⟨1, by decide⟩) = none := by
    apply preNext_eq_none_of_marking
    rw [rawSymAt_cell [false, false] (by decide) (by decide), liftTapeSym_sym, isMarkingTrans_iff]
    exact ⟨false, 1, .right, rfl, by simp [markingCycleM]⟩
  exact ⟨hdet, hom, hnfm, hmem, hnot_nil, ⟨by simp [markingCycleM], by simp [markingCycleM]⟩, hsink⟩

end Witnesses

end Papers.arxiv_2309_02763
