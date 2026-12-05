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

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2309_02763.Defs
public import Papers.arxiv_2309_02763.DetOnceMarkingDFS
public import Papers.arxiv_2309_02763.DetOnceMarkingGraph

import Mathlib.Data.Fintype.Card

/-!
# Cubic-State `2DFA` Simulation of Deterministic Once-Marking `1-LA`s (Theorem 5)

This module proves language equivalence `(domToTwoWayDFA M e).language = M.language` and derives
Theorem 5 (`th:det-OM`, `main.tex:761-922`) of Giovanni Pighizzini and Luca Prigioniero,
*"Once-Marking and Always-Marking 1-Limited Automata"* (`arXiv:2309.02763`): every `n`-state
deterministic once-marking `1`-limited automaton satisfying `NoFrozenMarkBeforeMark` can be
simulated by an equivalent `2DFA` with `5 * n^3 + n^2 + n + 1 ≤ 8 * n^3` (`O(n^3)`) states and
zero dependence on alphabet cardinality.

Concrete sharpness, graph-cycle, and joint non-vacuity witnesses for this theorem live in
`Papers.arxiv_2309_02763.DetOnceMarkingWitnesses`.

## Main results

- `domToTwoWayDFA_language`: `(domToTwoWayDFA M e).language = M.language`.
- `det_omLA_to_twoWayDFA`: **Theorem 5 (`th:det-OM`)** — `O(n^3)`-state `2DFA` simulation.
-/

public section

namespace Papers.arxiv_2309_02763

/-! ### Bisimulation Between `M` and `domToTwoWayDFA M e` -/

section Bisimulation

/-- Pre-marking tape invariant: every tape cell still carries its unmarked input symbol. -/
private def UnmarkedTape {α : Type*} (w : List α) (tape : Fin w.length → MarkedSym α) : Prop :=
  ∀ i : Fin w.length, tape i = .unmarked w[i]

/-- Post-marking invariant: `M` has marked a unique cell `m` from marking state `s`, and
`initNode M w` reaches the sink `(s, m + 1)` in `G_pre`. -/
private def PostMarkInv {Q α : Type*} (M : OneLimitedAutomaton Q α (MarkedSym α))
    (w : List α) (s : Q) (m : Fin w.length) (c : OneLimitedAutomaton.Cfg Q (MarkedSym α) w) :
    Prop :=
  IsMarkingTrans M s (.sym (.unmarked w[m])) ∧
  InSubtree (preNext M w) (initNode M w) (s, ⟨m.val + 1, by omega⟩) ∧
  c.tape m = .marked w[m] ∧
  ∀ i : Fin w.length, i ≠ m → c.tape i = .unmarked w[i]

/-- Simulation correspondence between a non-halted `M`-configuration `c` and a `2DFA` configuration
`sim` in `beforeMarking` or `afterMarking` mode. -/
private def SimRel {Q α : Type*} (M : OneLimitedAutomaton Q α (MarkedSym α)) (w : List α)
    (c : OneLimitedAutomaton.Cfg Q (MarkedSym α) w) (sim : TwoWayNFA.Cfg (DOMSimState Q) w) :
    Prop :=
  M.Reachable w c ∧
  c.pos.val ≤ w.length + 1 ∧
  sim.pos.val = c.pos.val ∧
  ((UnmarkedTape w c.tape ∧ sim.state = .beforeMarking c.state) ∨
   (∃ s m, PostMarkInv M w s m c ∧ sim.state = .afterMarking s c.state))

private lemma tapeSym_of_unmarked {Q α : Type*} {w : List α}
    {c : OneLimitedAutomaton.Cfg Q (MarkedSym α) w} (hu : UnmarkedTape w c.tape)
    {p : ℕ} (hp1 : 1 ≤ p) (hple : p ≤ w.length) :
    liftTapeSym (rawSymAt w ⟨p, by omega⟩) = .sym (c.tape ⟨p - 1, by omega⟩) := by
  simp [rawSymAt_cell w hp1 hple, hu ⟨p - 1, by omega⟩]

/-- Forward macro-step simulation for a single `M`-step `c → c'`. -/
private lemma simRel_step {Q α : Type*} [Fintype Q]
    {M : OneLimitedAutomaton Q α (MarkedSym α)} (hdet : M.IsDeterministic)
    (hom : M.IsOnceMarking) (hnfm : M.NoFrozenMarkBeforeMark)
    (e : Q ≃ Fin (Fintype.card Q)) {w : List α}
    {c : OneLimitedAutomaton.Cfg Q (MarkedSym α) w}
    {sim : TwoWayNFA.Cfg (DOMSimState Q) w}
    (hrel : SimRel M w c sim) :
    (∀ c', M.Step w c c' →
      (c'.pos.val ≤ w.length + 1 →
        ∃ sim', SimRel M w c' sim' ∧
          (∃ mid, (domToTwoWayDFA M e).Step w sim mid ∧ SimRun M e w mid sim')) ∧
      (M.IsAcceptingCfg c' →
        ∃ sim_acc, (domToTwoWayDFA M e).IsAcceptingCfg sim_acc ∧
          SimRun M e w sim sim_acc) ∧
      (c'.pos.val = w.length + 2 ∧ c'.state ∉ M.accept →
        ∃ stuck, stuck.pos.val ≤ w.length + 1 ∧ SimRun M e w sim stuck ∧
          ∀ x, ¬ (domToTwoWayDFA M e).Step w stuck x)) ∧
    ((∀ c', ¬ M.Step w c c') →
      ∃ stuck, stuck.pos.val ≤ w.length + 1 ∧ SimRun M e w sim stuck ∧
        ∀ x, ¬ (domToTwoWayDFA M e).Step w stuck x) := by
  rcases hrel with ⟨hreach, hcpos, hsimpos, hmode⟩
  set i : Fin (w.length + 2) := ⟨c.pos.val, by omega⟩
  have hi_val : i.val = c.pos.val := rfl
  have hsim_eq : sim = ⟨sim.state, ⟨i.val, by omega⟩⟩ := by
    ext
    · rfl
    · exact hsimpos
  -- Helper: match `afterStep M s c.state (rawSymAt w i) ms` against `M.step c.state ms`.
  have hafter_behav : ∀ (s : Q) (m : Fin w.length) (hpm : PostMarkInv M w s m c)
      (st_trig : DOMSimState Q) (hrun_to : SimRun M e w sim ⟨st_trig, ⟨i.val, by omega⟩⟩)
      (ms : TapeSym (MarkedSym α))
      (hms_eq :
        (i.val = 0 → ms = .lend) ∧
        (∀ (h1 : 1 ≤ i.val) (hle : i.val ≤ w.length),
          ms = .sym (c.tape ⟨i.val - 1, by omega⟩)) ∧
        (i.val = w.length + 1 → ms = .rend))
      (hfun_eq : domStepFun M e st_trig (rawSymAt w i) =
        afterStep M s c.state (rawSymAt w i) ms),
      (∀ c', M.Step w c c' →
        (c'.pos.val ≤ w.length + 1 →
          ∃ sim', SimRel M w c' sim' ∧
            (∃ mid, (domToTwoWayDFA M e).Step w sim mid ∧ SimRun M e w mid sim')) ∧
        (M.IsAcceptingCfg c' →
          ∃ sim_acc, (domToTwoWayDFA M e).IsAcceptingCfg sim_acc ∧
            SimRun M e w sim sim_acc) ∧
        (c'.pos.val = w.length + 2 ∧ c'.state ∉ M.accept →
          ∃ stuck, stuck.pos.val ≤ w.length + 1 ∧ SimRun M e w sim stuck ∧
            ∀ x, ¬ (domToTwoWayDFA M e).Step w stuck x)) ∧
      ((∀ c', ¬ M.Step w c c') →
        ∃ stuck, stuck.pos.val ≤ w.length + 1 ∧ SimRun M e w sim stuck ∧
          ∀ x, ¬ (domToTwoWayDFA M e).Step w stuck x) := by
    intro s m hpm st_trig hrun_to ms hms_eq hfun_eq
    have hstep_to_sim : ∀ (st' : DOMSimState Q) (d : Dir),
        domStepFun M e st_trig (rawSymAt w i) = some (st', d) →
        ¬ (i.val = 0 ∧ d = Dir.left) →
        ∃ mid, (domToTwoWayDFA M e).Step w sim mid ∧
          SimRun M e w mid ⟨st', ⟨d.stepPos i.val, by
            cases d <;> simp only [Dir.stepPos_left, Dir.stepPos_right] <;> omega⟩⟩ := by
      intro st' d hf hnl
      have hs := domStep_of_fun M e w st_trig st' i d hf hnl
      have hgen_peel : ∀ {u v : TwoWayNFA.Cfg (DOMSimState Q) w},
          SimRun M e w sim u → u.pos.val ≤ w.length + 1 →
          (domToTwoWayDFA M e).Step w u v →
          ∃ mid, (domToTwoWayDFA M e).Step w sim mid ∧ SimRun M e w mid v := by
        intro u v hr hu huv
        cases hr with
        | refl => exact ⟨v, huv, SimRun.refl v⟩
        | head _ h1 hrest => exact ⟨_, h1, simRun_trans hrest (SimRun.head hu huv (SimRun.refl v))⟩
      exact hgen_peel hrun_to (by simp; omega) hs
    have hpm_pres : ∀ c', M.Step w c c' → PostMarkInv M w s m c' := by
      intro c' hstep
      have hrc' : M.Reachable w c' := by
        rw [OneLimitedAutomaton.reachable_iff] at hreach ⊢; exact hreach.tail hstep
      have hom' := ((OneLimitedAutomaton.isOnceMarking_iff M).mp hom).2 w c' hrc'
      have hm_vis : c.visited m = true := by
        by_contra hnv
        have hvf : c.visited m = false := Bool.eq_false_iff.mpr hnv
        have ht := M.tape_eq_of_not_visited hreach hvf
        rw [((OneLimitedAutomaton.isOnceMarking_iff M).mp hom).1, MarkedSym.ofInput_apply] at ht
        rw [hpm.2.2.1] at ht; cases ht
      have hm_pres := (M.step_visited_mono hstep hm_vis).2
      refine ⟨hpm.1, hpm.2.1, hm_pres.trans hpm.2.2.1, ?_⟩
      intro j hj
      rcases hom'.1 j with hunm | hmk
      · exact hunm
      · have hjm : j = m := hom'.2 hmk (hm_pres.trans hpm.2.2.1)
        exact False.elim (hj hjm)
    constructor
    · intro c' hstep
      have hrc' : M.Reachable w c' := by
        rw [OneLimitedAutomaton.reachable_iff] at hreach ⊢; exact hreach.tail hstep
      have hpm' := hpm_pres c' hstep
      have htr_info : ∃ γ d, (c'.state, γ, d) ∈ M.step c.state ms ∧
          c'.pos.val = d.stepPos i.val ∧ ¬ (i.val = 0 ∧ d = Dir.left) := by
        by_cases h0 : c.pos.val = 0
        · rw [OneLimitedAutomaton.step_lend_iff _ h0] at hstep
          rcases hstep with ⟨γ, htr, hp, -, -⟩
          exact ⟨γ, Dir.right, by rw [hms_eq.1 h0]; exact htr, by simp [i, h0, hp], by simp⟩
        · by_cases h1 : c.pos.val ≤ w.length
          · rw [OneLimitedAutomaton.step_cell_iff _ (by omega) h1] at hstep
            rcases hstep with ⟨γ, d, htr, hp, -, -⟩
            exact ⟨γ, d, by rw [hms_eq.2.1 (by omega) h1]; exact htr, hp, by simp [i, h0]⟩
          · have h2 : c.pos.val = w.length + 1 := by omega
            rw [OneLimitedAutomaton.step_rend_iff _ h2] at hstep
            rcases hstep with ⟨γ, d, htr, hp, -, -⟩
            exact ⟨γ, d, by rw [hms_eq.2.2 h2]; exact htr, hp, by simp [i, h2]⟩
      rcases htr_info with ⟨γ, d, htr, hc'pos, hnl⟩
      have hdet_c : detStep M c.state ms = some (c'.state, γ, d) :=
        (detStep_eq_some_iff hdet _ _ _).mpr htr
      refine ⟨?_, ?_, ?_⟩
      · intro hc'le
        have hnot_lend_l : ¬ (rawSymAt w i = .lend ∧ d = Dir.left) :=
          fun ⟨hl, hd⟩ => hnl ⟨(rawSymAt_eq_lend_iff w i).mp hl, hd⟩
        have hnot_rend_r : ¬ (rawSymAt w i = .rend ∧ d = Dir.right) := by
          rintro ⟨hrend, rfl⟩
          have hi2 : i.val = w.length + 1 := (rawSymAt_eq_rend_iff w i).mp hrend
          simp [hi2] at hc'pos; omega
        have hfun : domStepFun M e st_trig (rawSymAt w i) =
            some (.afterMarking s c'.state, d) := by
          rw [hfun_eq]
          exact afterStep_nonhalting M s c.state c'.state γ d _ ms hdet_c hnot_lend_l hnot_rend_r
        rcases hstep_to_sim (.afterMarking s c'.state) d hfun hnl with ⟨mid, hm1, hm2⟩
        refine ⟨⟨.afterMarking s c'.state,
            ⟨d.stepPos i.val, by
              cases d <;> (simp only [Dir.stepPos_left, Dir.stepPos_right]; omega)⟩⟩,
          ⟨hrc', hc'le, hc'pos.symm, Or.inr ⟨s, m, hpm', rfl⟩⟩, mid, hm1, hm2⟩
      · intro hacc'
        rw [OneLimitedAutomaton.isAcceptingCfg_iff] at hacc'
        have hi2 : i.val = w.length + 1 := by cases d <;> simp at hc'pos <;> omega
        have hd : d = Dir.right := by
          cases d with
          | left => simp at hc'pos; omega
          | right => rfl
        subst hd
        have hrend : rawSymAt w i = .rend := (rawSymAt_eq_rend_iff w i).mpr hi2
        have hfun : domStepFun M e st_trig (rawSymAt w i) = some (.accept, Dir.right) := by
          rw [hfun_eq, hrend]
          exact (afterStep_rend_right M s c.state c'.state γ ms hdet_c).1 hacc'.2
        have hs := domStep_of_fun M e w st_trig .accept i Dir.right hfun (by simp)
        refine ⟨⟨.accept, ⟨Dir.stepPos i.val Dir.right, by simp [hi2]⟩⟩,
          (TwoWayNFA.isAcceptingCfg_iff _ _).mpr
            ⟨by simp [hi2], by rw [domToTwoWayDFA_accept]; rfl⟩,
          simRun_trans hrun_to (SimRun.head (by simp; omega) hs (SimRun.refl _))⟩
      · rintro ⟨hc'2, hnot_acc⟩
        have hi2 : i.val = w.length + 1 := by cases d <;> simp at hc'pos <;> omega
        have hd : d = Dir.right := by
          cases d with
          | left => simp at hc'pos; omega
          | right => rfl
        subst hd
        have hrend : rawSymAt w i = .rend := (rawSymAt_eq_rend_iff w i).mpr hi2
        have hnone : domStepFun M e st_trig (rawSymAt w i) = none := by
          rw [hfun_eq, hrend]
          exact (afterStep_rend_right M s c.state c'.state γ ms hdet_c).2 hnot_acc
        exact ⟨⟨st_trig, ⟨i.val, by omega⟩⟩, by simp; omega, hrun_to,
          domStep_stuck_of_none M e w st_trig i hnone⟩
    · intro hno_step
      have hnone : domStepFun M e st_trig (rawSymAt w i) = none := by
        rw [hfun_eq]
        cases hdt : detStep M c.state ms with
        | none => exact afterStep_of_none M s c.state _ ms hdt
        | some tr =>
          rcases tr with ⟨q', γ', d⟩
          have htr := (detStep_eq_some_iff hdet _ _ _).mp hdt
          by_cases h0 : c.pos.val = 0
          · have hlend : rawSymAt w i = .lend := (rawSymAt_eq_lend_iff w i).mpr h0
            rw [hms_eq.1 h0] at htr
            cases d with
            | left =>
              rw [hlend]
              exact afterStep_lend_left M s c.state q' γ' ms hdt
            | right =>
              exact False.elim (hno_step ⟨q', ⟨1, by omega⟩, c.tape, c.visited⟩
                ((OneLimitedAutomaton.step_lend_iff _ h0).mpr ⟨γ', htr, rfl, rfl, rfl⟩))
          · by_cases h1 : c.pos.val ≤ w.length
            · rw [hms_eq.2.1 (by omega) h1] at htr
              let idx : Fin w.length := ⟨c.pos.val - 1, by omega⟩
              exact False.elim (hno_step
                ⟨q', ⟨d.stepPos c.pos.val, by cases d <;> simp <;> omega⟩,
                  if c.visited idx then c.tape else Function.update c.tape idx γ',
                  Function.update c.visited idx true⟩
                ((OneLimitedAutomaton.step_cell_iff _ (by omega) h1).mpr
                  ⟨γ', d, htr, rfl, rfl, rfl⟩))
            · have h2 : c.pos.val = w.length + 1 := by omega
              rw [hms_eq.2.2 h2] at htr
              exact False.elim (hno_step
                ⟨q', ⟨d.stepPos c.pos.val, by cases d <;> simp <;> omega⟩, c.tape, c.visited⟩
                ((OneLimitedAutomaton.step_rend_iff _ h2).mpr ⟨γ', d, htr, rfl, rfl, rfl⟩))
      exact ⟨⟨st_trig, ⟨i.val, by omega⟩⟩, by simp; omega, hrun_to,
        domStep_stuck_of_none M e w st_trig i hnone⟩
  -- Split on whether `sim` is in `beforeMarking` or `afterMarking` mode.
  rcases hmode with ⟨hunm, hst_eq⟩ | ⟨s, m, hpm, hst_eq⟩
  · -- Mode 1: `beforeMarking c.state` (tape is completely unmarked).
    have hpre_reach : InSubtree (preNext M w) (initNode M w) (c.state, i) := by
      have hgen : ∀ (x : OneLimitedAutomaton.Cfg Q (MarkedSym α) w),
          Relation.ReflTransGen (M.Step w) (M.initCfg w) x →
          ∀ (hxle : x.pos.val ≤ w.length + 1), UnmarkedTape w x.tape →
          InSubtree (preNext M w) (initNode M w) (x.state, ⟨x.pos.val, by omega⟩) := by
        intro x hx
        induction hx with
        | refl =>
          intro _ _
          exact (inSubtree_iff _ _ _).mpr
            ⟨0, by simp only [initNode_eq, OneLimitedAutomaton.initCfg_state,
              OneLimitedAutomaton.initCfg_pos]; exact FunPath.zero _⟩
        | @tail a b hax hab ih =>
          intro hb_le hb_unm
          have ha_reach : M.Reachable w a := (OneLimitedAutomaton.reachable_iff _ _ _).mpr hax
          have ha_le : a.pos.val ≤ w.length + 1 := by
            by_contra hgt; exact OneLimitedAutomaton.not_step_halted M (by omega) hab
          have ha_unm : UnmarkedTape w a.tape := by
            intro idx
            have hom_a := ((OneLimitedAutomaton.isOnceMarking_iff M).mp hom).2 w a ha_reach
            rcases hom_a.1 idx with h | hmk
            · exact h
            · have hv : a.visited idx = true := by
                by_contra hnv
                have ht := M.tape_eq_of_not_visited ha_reach (Bool.eq_false_iff.mpr hnv)
                rw [((OneLimitedAutomaton.isOnceMarking_iff M).mp hom).1,
                  MarkedSym.ofInput_apply] at ht
                rw [hmk] at ht; cases ht
              have hbt := (M.step_visited_mono hab hv).2
              rw [hmk] at hbt
              have hb' := hb_unm idx
              rw [hbt] at hb'; cases hb'
          rcases (inSubtree_iff _ _ _).mp (ih ha_le ha_unm) with ⟨k, hk⟩
          have hpa : preNext M w (a.state, ⟨a.pos.val, by omega⟩) =
              some (b.state, ⟨b.pos.val, by omega⟩) := by
            rw [preNext_eq_some_iff hdet]
            by_cases h0 : a.pos.val = 0
            · rw [OneLimitedAutomaton.step_lend_iff _ h0] at hab
              rcases hab with ⟨γ, htr, hp, -, -⟩
              have hsym : rawSymAt w ⟨a.pos.val, by omega⟩ = .lend :=
                (rawSymAt_eq_lend_iff w _).mpr h0
              refine ⟨Dir.right, ?_, by simp [h0, hp]⟩
              rw [isPreEdge_iff, hsym, liftTapeSym_lend]
              exact ⟨not_isMarkingTrans_lend M _, ⟨γ, htr⟩, by simp, by simp⟩
            · by_cases h1 : a.pos.val ≤ w.length
              · rw [OneLimitedAutomaton.step_cell_iff _ (by omega) h1] at hab
                rcases hab with ⟨γ, d, htr, hp, ht, -⟩
                set idx : Fin w.length := ⟨a.pos.val - 1, by omega⟩
                have hsym : rawSymAt w ⟨a.pos.val, by omega⟩ = .sym w[idx] :=
                  rawSymAt_cell w (by omega) h1
                have hnot_mk : ¬ IsMarkingTrans M a.state (.sym (.unmarked w[idx])) := by
                  rw [isMarkingTrans_iff]
                  rintro ⟨x, q', d', hxe, hmk_tr⟩
                  cases hxe
                  have hv_f : a.visited idx = false :=
                    (OneLimitedAutomaton.noFrozenMarkBeforeMark_iff M).mp hnfm w a ha_reach ha_unm
                      (by omega) h1 q' d' hmk_tr
                  rw [ha_unm idx] at htr
                  have heq := (OneLimitedAutomaton.isDeterministic_iff M).mp hdet _ _ htr hmk_tr
                  have hγ : γ = .marked w[idx] := congrArg (fun z => z.2.1) heq
                  rw [hv_f] at ht
                  simp only [Bool.false_eq_true, ite_false] at ht
                  have hb_idx := hb_unm idx
                  rw [ht, Function.update_self, hγ] at hb_idx
                  cases hb_idx
                refine ⟨d, ?_, hp⟩
                rw [isPreEdge_iff, hsym, liftTapeSym_sym]
                exact ⟨hnot_mk, ⟨γ, by rw [← ha_unm idx]; exact htr⟩, by simp, by simp⟩
              · have h2 : a.pos.val = w.length + 1 := by omega
                rw [OneLimitedAutomaton.step_rend_iff _ h2] at hab
                rcases hab with ⟨γ, d, htr, hp, -, -⟩
                have hd : d = Dir.left := by
                  cases d with
                  | left => rfl
                  | right => simp [h2] at hp; omega
                subst hd
                have hsym : rawSymAt w ⟨a.pos.val, by omega⟩ = .rend :=
                  (rawSymAt_eq_rend_iff w _).mpr h2
                refine ⟨Dir.left, ?_, hp⟩
                rw [isPreEdge_iff, hsym, liftTapeSym_rend]
                exact ⟨not_isMarkingTrans_rend M _, ⟨γ, htr⟩, by simp, by simp⟩
          exact (inSubtree_iff _ _ _).mpr
            ⟨k + 1, funPath_trans hk (FunPath.succ hpa (FunPath.zero _))⟩
      exact hgen c ((OneLimitedAutomaton.reachable_iff _ _ _).mp hreach) hcpos hunm
    rw [hsim_eq, hst_eq]
    constructor
    · intro c' hstep
      have hrc' : M.Reachable w c' := by
        rw [OneLimitedAutomaton.reachable_iff] at hreach ⊢; exact hreach.tail hstep
      have htr_info : ∃ γ d, (c'.state, γ, d) ∈ M.step c.state (liftTapeSym (rawSymAt w i)) ∧
          c'.pos.val = d.stepPos i.val ∧ ¬ (i.val = 0 ∧ d = Dir.left) := by
        by_cases h0 : c.pos.val = 0
        · rw [OneLimitedAutomaton.step_lend_iff _ h0] at hstep
          rcases hstep with ⟨γ, htr, hp, -, -⟩
          have hsym : rawSymAt w i = .lend := (rawSymAt_eq_lend_iff w i).mpr h0
          exact ⟨γ, Dir.right, by rw [hsym, liftTapeSym_lend]; exact htr,
            by simp [i, h0, hp], by simp⟩
        · by_cases h1 : c.pos.val ≤ w.length
          · rw [OneLimitedAutomaton.step_cell_iff _ (by omega) h1] at hstep
            rcases hstep with ⟨γ, d, htr, hp, -, -⟩
            exact ⟨γ, d, by rw [tapeSym_of_unmarked hunm (by omega) h1]; exact htr, hp,
              by simp [i, h0]⟩
          · have h2 : c.pos.val = w.length + 1 := by omega
            rw [OneLimitedAutomaton.step_rend_iff _ h2] at hstep
            rcases hstep with ⟨γ, d, htr, hp, -, -⟩
            have hsym : rawSymAt w i = .rend := (rawSymAt_eq_rend_iff w i).mpr h2
            exact ⟨γ, d, by rw [hsym, liftTapeSym_rend]; exact htr, hp, by simp [i, h2]⟩
      rcases htr_info with ⟨γ, d, htr, hc'pos, hnl⟩
      have hdet_c : detStep M c.state (liftTapeSym (rawSymAt w i)) = some (c'.state, γ, d) :=
        (detStep_eq_some_iff hdet _ _ _).mpr htr
      refine ⟨?_, ?_, ?_⟩
      · intro hc'le
        have hnot_lend_l : ¬ (rawSymAt w i = .lend ∧ d = Dir.left) :=
          fun ⟨hl, hd⟩ => hnl ⟨(rawSymAt_eq_lend_iff w i).mp hl, hd⟩
        have hnot_rend_r : ¬ (rawSymAt w i = .rend ∧ d = Dir.right) := by
          rintro ⟨hrend, rfl⟩
          have hi2 : i.val = w.length + 1 := (rawSymAt_eq_rend_iff w i).mp hrend
          simp [hi2] at hc'pos; omega
        by_cases hmk : IsMarkingTrans M c.state (liftTapeSym (rawSymAt w i))
        · have hfun : domStepFun M e (.beforeMarking c.state) (rawSymAt w i) =
              some (.afterMarking c.state c'.state, d) :=
            (domStepFun_beforeMarking_nonhalting M e c.state c'.state γ d _ hdet_c
              hnot_lend_l hnot_rend_r).1 hmk
          have hstep_sim := domStep_of_fun M e w (.beforeMarking c.state)
            (.afterMarking c.state c'.state) i d hfun hnl
          have hi_cell : 1 ≤ c.pos.val ∧ c.pos.val ≤ w.length := by
            rw [isMarkingTrans_iff] at hmk
            rcases hmk with ⟨a, _, _, hs_eq, _⟩
            have hne0 : i.val ≠ 0 := fun h => by
              have := (rawSymAt_eq_lend_iff w i).mpr h
              rw [this, liftTapeSym_lend] at hs_eq; cases hs_eq
            have hner : i.val ≠ w.length + 1 := fun h => by
              have := (rawSymAt_eq_rend_iff w i).mpr h
              rw [this, liftTapeSym_rend] at hs_eq; cases hs_eq
            omega
          set idx : Fin w.length := ⟨c.pos.val - 1, by omega⟩
          have hsym_cell : rawSymAt w i = .sym w[idx] := rawSymAt_cell w hi_cell.1 hi_cell.2
          rw [hsym_cell, liftTapeSym_sym] at hmk htr
          rw [isMarkingTrans_iff] at hmk
          rcases hmk with ⟨x, q', d', hx, hmk_tr⟩
          cases hx
          have hv_f : c.visited idx = false :=
            (OneLimitedAutomaton.noFrozenMarkBeforeMark_iff M).mp hnfm w c hreach hunm
              hi_cell.1 hi_cell.2 q' d' hmk_tr
          rw [OneLimitedAutomaton.step_cell_iff _ hi_cell.1 hi_cell.2] at hstep
          rcases hstep with ⟨γ₁, d₁, htr₁, -, ht₁, -⟩
          rw [hunm idx] at htr₁
          have hγ₁ : γ₁ = .marked w[idx] :=
            congrArg (fun z => z.2.1)
              ((OneLimitedAutomaton.isDeterministic_iff M).mp hdet _ _ htr₁ hmk_tr)
          rw [hv_f] at ht₁
          simp only [Bool.false_eq_true, ite_false] at ht₁
          have hpm' : PostMarkInv M w c.state idx c' := by
            refine ⟨(isMarkingTrans_iff M _ _).mpr ⟨w[idx], q', d', rfl, hmk_tr⟩, ?_, ?_, ?_⟩
            · have hi_eq : (⟨idx.val + 1, by omega⟩ : Fin (w.length + 2)) = i :=
                Fin.ext (by simp [idx, i]; omega)
              rw [hi_eq]; exact hpre_reach
            · rw [ht₁, Function.update_self, hγ₁]
            · intro j hj; rw [ht₁, Function.update_of_ne hj, hunm j]
          refine ⟨⟨.afterMarking c.state c'.state,
              ⟨d.stepPos i.val, by
              cases d <;> (simp only [Dir.stepPos_left, Dir.stepPos_right]; omega)⟩⟩,
            ⟨hrc', hc'le, hc'pos.symm, Or.inr ⟨c.state, idx, hpm', rfl⟩⟩,
            _, hstep_sim, SimRun.refl _⟩
        · have hfun : domStepFun M e (.beforeMarking c.state) (rawSymAt w i) =
              some (.beforeMarking c'.state, d) :=
            (domStepFun_beforeMarking_nonhalting M e c.state c'.state γ d _ hdet_c
              hnot_lend_l hnot_rend_r).2 hmk
          have hstep_sim := domStep_of_fun M e w (.beforeMarking c.state)
            (.beforeMarking c'.state) i d hfun hnl
          have hunm' : UnmarkedTape w c'.tape := by
            intro j
            have hom' := ((OneLimitedAutomaton.isOnceMarking_iff M).mp hom).2 w c' hrc'
            rcases hom'.1 j with h | hmk_j
            · exact h
            · by_cases h0 : c.pos.val = 0
              · rw [OneLimitedAutomaton.step_lend_iff _ h0] at hstep
                rw [hstep.choose_spec.2.2.1, hunm j] at hmk_j; cases hmk_j
              · by_cases h1 : c.pos.val ≤ w.length
                · rw [OneLimitedAutomaton.step_cell_iff _ (by omega) h1] at hstep
                  rcases hstep with ⟨γ₁, d₁, htr₁, -, ht₁, -⟩
                  set idx : Fin w.length := ⟨c.pos.val - 1, by omega⟩
                  by_cases hj : j = idx
                  · subst hj
                    cases hv : c.visited idx
                    · rw [hv] at ht₁; simp only [Bool.false_eq_true, ite_false] at ht₁
                      rw [ht₁, Function.update_self] at hmk_j
                      rw [hmk_j, hunm idx] at htr₁
                      have hsym : rawSymAt w i = .sym w[idx] := rawSymAt_cell w (by omega) h1
                      exact False.elim (hmk (by
                        rw [hsym, liftTapeSym_sym, isMarkingTrans_iff]
                        exact ⟨w[idx], c'.state, d₁, rfl, htr₁⟩))
                    · rw [hv] at ht₁; simp only [ite_true] at ht₁
                      rw [ht₁, hunm idx] at hmk_j; cases hmk_j
                  · cases hv : c.visited idx <;> rw [hv] at ht₁
                    · simp only [Bool.false_eq_true, ite_false] at ht₁
                      rw [ht₁, Function.update_of_ne hj, hunm j] at hmk_j; cases hmk_j
                    · simp only [ite_true] at ht₁
                      rw [ht₁, hunm j] at hmk_j; cases hmk_j
                · have h2 : c.pos.val = w.length + 1 := by omega
                  rw [OneLimitedAutomaton.step_rend_iff _ h2] at hstep
                  rcases hstep with ⟨_, _, _, -, ht, -⟩
                  rw [ht, hunm j] at hmk_j; cases hmk_j
          refine ⟨⟨.beforeMarking c'.state,
              ⟨d.stepPos i.val, by
              cases d <;> (simp only [Dir.stepPos_left, Dir.stepPos_right]; omega)⟩⟩,
            ⟨hrc', hc'le, hc'pos.symm, Or.inl ⟨hunm', rfl⟩⟩, _, hstep_sim, SimRun.refl _⟩
      · intro hacc'
        rw [OneLimitedAutomaton.isAcceptingCfg_iff] at hacc'
        have hi2 : i.val = w.length + 1 := by cases d <;> simp at hc'pos <;> omega
        have hd : d = Dir.right := by
          cases d with
          | left => simp at hc'pos; omega
          | right => rfl
        subst hd
        have hrend : rawSymAt w i = .rend := (rawSymAt_eq_rend_iff w i).mpr hi2
        rw [hrend, liftTapeSym_rend] at hdet_c
        have hfun : domStepFun M e (.beforeMarking c.state) (rawSymAt w i) =
            some (.accept, Dir.right) := by
          rw [hrend]
          exact (domStepFun_beforeMarking_rend_right M e c.state c'.state γ hdet_c).1 hacc'.2
        have hs := domStep_of_fun M e w (.beforeMarking c.state) .accept i Dir.right hfun (by simp)
        exact ⟨⟨.accept, ⟨Dir.stepPos i.val Dir.right, by simp [hi2]⟩⟩,
          (TwoWayNFA.isAcceptingCfg_iff _ _).mpr
            ⟨by simp [hi2], by rw [domToTwoWayDFA_accept]; rfl⟩,
          SimRun.head (by simp; omega) hs (SimRun.refl _)⟩
      · rintro ⟨hc'2, hnot_acc⟩
        have hi2 : i.val = w.length + 1 := by cases d <;> simp at hc'pos <;> omega
        have hd : d = Dir.right := by
          cases d with
          | left => simp at hc'pos; omega
          | right => rfl
        subst hd
        have hrend : rawSymAt w i = .rend := (rawSymAt_eq_rend_iff w i).mpr hi2
        rw [hrend, liftTapeSym_rend] at hdet_c
        have hnone : domStepFun M e (.beforeMarking c.state) (rawSymAt w i) = none := by
          rw [hrend]
          exact (domStepFun_beforeMarking_rend_right M e c.state c'.state γ hdet_c).2 hnot_acc
        exact ⟨⟨.beforeMarking c.state, ⟨i.val, by omega⟩⟩, by simp; omega, SimRun.refl _,
          domStep_stuck_of_none M e w (.beforeMarking c.state) i hnone⟩
    · intro hno_step
      have hnone : domStepFun M e (.beforeMarking c.state) (rawSymAt w i) = none := by
        cases hdt : detStep M c.state (liftTapeSym (rawSymAt w i)) with
        | none => exact domStepFun_beforeMarking_none M e c.state _ hdt
        | some tr =>
          rcases tr with ⟨q', γ', d⟩
          have htr := (detStep_eq_some_iff hdet _ _ _).mp hdt
          by_cases h0 : c.pos.val = 0
          · have hlend : rawSymAt w i = .lend := (rawSymAt_eq_lend_iff w i).mpr h0
            rw [hlend, liftTapeSym_lend] at htr hdt
            cases d with
            | left =>
              rw [hlend]
              exact domStepFun_beforeMarking_lend_left M e c.state q' γ' hdt
            | right =>
              exact False.elim (hno_step ⟨q', ⟨1, by omega⟩, c.tape, c.visited⟩
                ((OneLimitedAutomaton.step_lend_iff _ h0).mpr ⟨γ', htr, rfl, rfl, rfl⟩))
          · by_cases h1 : c.pos.val ≤ w.length
            · rw [tapeSym_of_unmarked hunm (by omega) h1] at htr
              let idx : Fin w.length := ⟨c.pos.val - 1, by omega⟩
              exact False.elim (hno_step
                ⟨q', ⟨d.stepPos c.pos.val, by cases d <;> simp <;> omega⟩,
                  if c.visited idx then c.tape else Function.update c.tape idx γ',
                  Function.update c.visited idx true⟩
                ((OneLimitedAutomaton.step_cell_iff _ (by omega) h1).mpr
                  ⟨γ', d, htr, rfl, rfl, rfl⟩))
            · have h2 : c.pos.val = w.length + 1 := by omega
              have hrend : rawSymAt w i = .rend := (rawSymAt_eq_rend_iff w i).mpr h2
              rw [hrend, liftTapeSym_rend] at htr
              exact False.elim (hno_step
                ⟨q', ⟨d.stepPos c.pos.val, by cases d <;> simp <;> omega⟩, c.tape, c.visited⟩
                ((OneLimitedAutomaton.step_rend_iff _ h2).mpr ⟨γ', d, htr, rfl, rfl, rfl⟩))
      exact ⟨⟨.beforeMarking c.state, ⟨i.val, by omega⟩⟩, by simp; omega, SimRun.refl _,
        domStep_stuck_of_none M e w (.beforeMarking c.state) i hnone⟩
  · -- Mode 2: `afterMarking s c.state` with `PostMarkInv M w s m c`.
    have hsim_after : sim = ⟨.afterMarking s c.state, ⟨i.val, by omega⟩⟩ := by
      ext
      · exact hst_eq
      · exact hsimpos
    have hrefl_after : SimRun M e w sim ⟨.afterMarking s c.state, ⟨i.val, by omega⟩⟩ := by
      exact hsim_after ▸ SimRun.refl _
    by_cases h0 : c.pos.val = 0
    · have hlend : rawSymAt w i = .lend := (rawSymAt_eq_lend_iff w i).mpr h0
      refine hafter_behav s m hpm (.afterMarking s c.state) hrefl_after .lend
        ⟨fun _ => rfl, fun h1 _ => by omega, fun h2 => by omega⟩ ?_
      rw [hlend]; exact domStepFun_afterMarking_lend M e s c.state
    · by_cases h1 : c.pos.val ≤ w.length
      · set idx : Fin w.length := ⟨c.pos.val - 1, by omega⟩
        have hidx_eq : (⟨i.val - 1, by omega⟩ : Fin w.length) = idx :=
          Fin.ext (by simp [idx, hi_val])
        have hcell : rawSymAt w i = .sym w[idx] := rawSymAt_cell w (by omega) h1
        by_cases hcand : IsMarkingTrans M s (.sym (.unmarked w[idx]))
        · have hroot_sink : preNext M w (s, i) = none :=
            preNext_eq_none_of_marking M w (by rw [hcell, liftTapeSym_sym]; exact hcand)
          have hstep_enter : (domToTwoWayDFA M e).Step w sim (enterCfg w s c.state (s, i)) := by
            rw [hsim_after]
            apply step_enterStep
            rw [hcell]
            exact (domStepFun_afterMarking_sym M e s c.state w[idx]).1 hcand
          have hdfs := dfs_subtree_correct hdet e w s c.state hroot_sink
            (Fintype.card Q * (w.length + 2)) (s, i) 0 (FunPath.zero _) (Nat.sub_le _ _)
          by_cases him : idx = m
          · subst him
            have hi_eq : i = ⟨idx.val + 1, by omega⟩ := Fin.ext (by simp [idx, hi_val]; omega)
            have hsub : InSubtree (preNext M w) (initNode M w) (s, i) := by
              rw [hi_eq]; exact hpm.2.1
            have hrun_dfs := hdfs.1 hsub
            rw [inSubtree_iff] at hsub
            rcases hsub with ⟨k_rb, hk_rb⟩
            have hrun_rb : SimRun M e w
                ⟨.rollback s c.state M.start, ⟨1, by omega⟩⟩
                ⟨.rollback s c.state s, ⟨i.val, by omega⟩⟩ := by
              simpa [initNode_eq] using rollback_along_funPath hdet e w s c.state hk_rb
            have hrun_full : SimRun M e w sim ⟨.rollback s c.state s, ⟨i.val, by omega⟩⟩ :=
              SimRun.head (by omega) hstep_enter (simRun_trans hrun_dfs hrun_rb)
            refine hafter_behav s idx hpm (.rollback s c.state s) hrun_full
              (.sym (.marked w[idx]))
              ⟨fun h => by omega, fun _ _ => by rw [hidx_eq, hpm.2.2.1],
                fun h => by omega⟩ ?_
            rw [hcell]; exact domStepFun_rollback_root M e s c.state w[idx] hcand
          · have hnot_sub : ¬ InSubtree (preNext M w) (initNode M w) (s, i) := by
              rw [inSubtree_iff]
              rintro ⟨k₁, hk₁⟩
              have hpm_sub := (inSubtree_iff _ _ _).mp hpm.2.1
              rcases hpm_sub with ⟨k₂, hk₂⟩
              have hm_sink : preNext M w (s, ⟨m.val + 1, by omega⟩) = none := by
                apply preNext_eq_none_of_marking
                rw [rawSymAt_cell w (by omega) (by omega), liftTapeSym_sym]
                exact hpm.1
              have heq_sink := (funPath_sink_unique hroot_sink hm_sink hk₁ hk₂).2
              have hval := congrArg (fun x => x.2.val) heq_sink
              simp [i] at hval
              exact him (Fin.ext (by simp [idx]; omega))
            have hrun_dfs := hdfs.2 hnot_sub
            have hi_ne_r : i.val ≠ w.length + 1 := by omega
            rw [atFinishCfg_of_ne_rend w s c.state (s, i) hi_ne_r] at hrun_dfs
            have hrun_full : SimRun M e w sim ⟨.dfsFinish s c.state s, ⟨i.val, by omega⟩⟩ :=
              SimRun.head (by omega) hstep_enter hrun_dfs
            refine hafter_behav s m hpm (.dfsFinish s c.state s) hrun_full
              (.sym (.unmarked w[idx]))
              ⟨fun h => by omega, fun _ _ => by rw [hidx_eq, hpm.2.2.2 idx him],
                fun h => by omega⟩ ?_
            rw [hcell]; exact domStepFun_dfsFinish_root M e s c.state w[idx] hcand
        · have him : idx ≠ m := fun heq => by subst heq; exact hcand hpm.1
          refine hafter_behav s m hpm (.afterMarking s c.state) hrefl_after
            (.sym (.unmarked w[idx]))
            ⟨fun h => by omega, fun _ _ => by rw [hidx_eq, hpm.2.2.2 idx him],
              fun h => by omega⟩ ?_
          rw [hcell]; exact (domStepFun_afterMarking_sym M e s c.state w[idx]).2 hcand
      · have h2 : c.pos.val = w.length + 1 := by omega
        have hrend : rawSymAt w i = .rend := (rawSymAt_eq_rend_iff w i).mpr h2
        refine hafter_behav s m hpm (.afterMarking s c.state) hrefl_after .rend
          ⟨fun h => by omega, fun _ hle => by omega, fun _ => rfl⟩ ?_
        rw [hrend]; exact domStepFun_afterMarking_rend M e s c.state

/-- Exact `k`-step path in `domToTwoWayDFA M e` for strong induction in soundness. -/
private inductive SimPathN {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (w : List α) :
    ℕ → TwoWayNFA.Cfg (DOMSimState Q) w → TwoWayNFA.Cfg (DOMSimState Q) w → Prop
  | zero (x) : SimPathN M e w 0 x x
  | succ {k x y z} :
      (domToTwoWayDFA M e).Step w x y → SimPathN M e w k y z → SimPathN M e w (k + 1) x z

private lemma rtg_iff_exists_simPathN {Q α : Type*} [Fintype Q]
    {M : OneLimitedAutomaton Q α (MarkedSym α)} {e : Q ≃ Fin (Fintype.card Q)}
    {w : List α} {x y} :
    Relation.ReflTransGen ((domToTwoWayDFA M e).Step w) x y ↔ ∃ k, SimPathN M e w k x y := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, SimPathN.zero _⟩
    | head hxy _ ih => rcases ih with ⟨k, hk⟩; exact ⟨k + 1, SimPathN.succ hxy hk⟩
  · rintro ⟨k, hk⟩
    induction hk with
    | zero => exact Relation.ReflTransGen.refl
    | succ hxy _ ih => exact Relation.ReflTransGen.head hxy ih

/-- Determinism peels a `SimRun` prefix off any `SimPathN` ending at an accepting configuration. -/
private lemma simPathN_peel_simRun {Q α : Type*} [Fintype Q]
    {M : OneLimitedAutomaton Q α (MarkedSym α)} {e : Q ≃ Fin (Fintype.card Q)}
    {w : List α} {a b acc} (hrun : SimRun M e w a b)
    (hacc : (domToTwoWayDFA M e).IsAcceptingCfg acc) :
    ∀ {k}, SimPathN M e w k a acc → ∃ k', k' ≤ k ∧ SimPathN M e w k' b acc := by
  induction hrun with
  | refl => intro k hk; exact ⟨k, le_rfl, hk⟩
  | @head u v z hp huv _ ih =>
    intro k hk
    cases hk with
    | zero =>
      rw [TwoWayNFA.isAcceptingCfg_iff] at hacc
      omega
    | @succ k₁ _ v' _ huv' hrest =>
      have hv : v' = v := (domToTwoWayDFA_isDeterministic M e).step_unique huv' huv
      subst hv
      rcases ih hrest with ⟨k', hk'le, hk'⟩
      exact ⟨k', by omega, hk'⟩

/-- `domToTwoWayDFA M e` accepts the exact language of any deterministic once-marking `1-LA` `M`
satisfying `NoFrozenMarkBeforeMark`. -/
theorem domToTwoWayDFA_language {Q α : Type*} [Fintype Q]
    {M : OneLimitedAutomaton Q α (MarkedSym α)}
    (hdet : M.IsDeterministic) (hom : M.IsOnceMarking) (hnfm : M.NoFrozenMarkBeforeMark)
    (e : Q ≃ Fin (Fintype.card Q)) :
    (domToTwoWayDFA M e).language = M.language := by
  ext w
  rw [TwoWayNFA.mem_language_iff, TwoWayNFA.accepts_iff,
    OneLimitedAutomaton.mem_language_iff, OneLimitedAutomaton.accepts_iff]
  have hinit_rel : SimRel M w (M.initCfg w) ((domToTwoWayDFA M e).initCfg w) := by
    refine ⟨(OneLimitedAutomaton.reachable_iff _ _ _).mpr Relation.ReflTransGen.refl,
      by simp, by simp, Or.inl ⟨?_, by simp [domToTwoWayDFA_start]⟩⟩
    intro idx
    rw [OneLimitedAutomaton.initCfg_tape, ((OneLimitedAutomaton.isOnceMarking_iff M).mp hom).1,
      MarkedSym.ofInput_apply]
  constructor
  · rintro ⟨sim_acc, hreach_sim, hacc_sim⟩
    rw [TwoWayNFA.reachable_iff, rtg_iff_exists_simPathN] at hreach_sim
    rcases hreach_sim with ⟨k, hk⟩
    have hsound : ∀ n c sim, SimRel M w c sim →
        ∀ k ≤ n, SimPathN M e w k sim sim_acc →
        ∃ c_acc, M.Reachable w c_acc ∧ M.IsAcceptingCfg c_acc := by
      intro n
      induction n with
      | zero =>
        intro c sim hrel k hk0 hpath
        have hk' : k = 0 := by omega
        subst hk'
        cases hpath
        rw [TwoWayNFA.isAcceptingCfg_iff] at hacc_sim
        have := hrel.2.1; have := hrel.2.2.1; omega
      | succ n ih =>
        intro c sim hrel k hkle hpath
        have hbeh := simRel_step hdet hom hnfm e hrel
        by_cases hex : ∃ c', M.Step w c c'
        · rcases hex with ⟨c', hstep⟩
          have hc' := hbeh.1 c' hstep
          by_cases hle' : c'.pos.val ≤ w.length + 1
          · rcases hc'.1 hle' with ⟨sim', hrel', mid, hsm, hrun_m⟩
            cases hpath with
            | zero =>
              rw [TwoWayNFA.isAcceptingCfg_iff] at hacc_sim
              have := hrel.2.1; have := hrel.2.2.1; omega
            | @succ k₁ _ mid' _ hsm' hrest =>
              have hmeq : mid' = mid :=
                (domToTwoWayDFA_isDeterministic M e).step_unique hsm' hsm
              subst hmeq
              rcases simPathN_peel_simRun hrun_m hacc_sim hrest with ⟨k', hk'le, hk'⟩
              exact ih c' sim' hrel' k' (by omega) hk'
          · have hc'2 : c'.pos.val = w.length + 2 := by omega
            by_cases hacc' : c'.state ∈ M.accept
            · refine ⟨c', ?_, (OneLimitedAutomaton.isAcceptingCfg_iff _ _).mpr ⟨hc'2, hacc'⟩⟩
              rw [OneLimitedAutomaton.reachable_iff]
              exact ((OneLimitedAutomaton.reachable_iff _ _ _).mp hrel.1).tail hstep
            · rcases hc'.2.2 ⟨hc'2, hacc'⟩ with ⟨stuck, hst_le, hrun_st, hstuck⟩
              rcases simPathN_peel_simRun hrun_st hacc_sim hpath with ⟨k', _, hk'⟩
              cases hk' with
              | zero =>
                rw [TwoWayNFA.isAcceptingCfg_iff] at hacc_sim; omega
              | succ hbad _ => exact False.elim (hstuck _ hbad)
        · push Not at hex
          rcases hbeh.2 hex with ⟨stuck, hst_le, hrun_st, hstuck⟩
          rcases simPathN_peel_simRun hrun_st hacc_sim hpath with ⟨k', _, hk'⟩
          cases hk' with
          | zero =>
            rw [TwoWayNFA.isAcceptingCfg_iff] at hacc_sim; omega
          | succ hbad _ => exact False.elim (hstuck _ hbad)
    exact hsound k (M.initCfg w) ((domToTwoWayDFA M e).initCfg w) hinit_rel k le_rfl hk
  · rintro ⟨c_acc, hreach_m, hacc_m⟩
    rw [OneLimitedAutomaton.reachable_iff] at hreach_m
    rw [OneLimitedAutomaton.isAcceptingCfg_iff] at hacc_m
    rcases Relation.ReflTransGen.cases_tail hreach_m with heq | ⟨c_last, hpre, hlast⟩
    · have hp := congrArg (fun x => x.pos.val) heq
      simp at hp; omega
    · have hcl_le : c_last.pos.val ≤ w.length + 1 := by
        by_contra hgt; exact OneLimitedAutomaton.not_step_halted M (by omega) hlast
      have hsim_pre : ∀ c, Relation.ReflTransGen (M.Step w) (M.initCfg w) c →
          c.pos.val ≤ w.length + 1 →
          ∃ sim, SimRel M w c sim ∧ (domToTwoWayDFA M e).Reachable w sim := by
        intro c hc
        induction hc with
        | refl =>
          intro _
          exact ⟨(domToTwoWayDFA M e).initCfg w, hinit_rel,
            (TwoWayNFA.reachable_iff _ _ _).mpr Relation.ReflTransGen.refl⟩
        | @tail a b hab hstep ih =>
          intro hb_le
          have ha_le : a.pos.val ≤ w.length + 1 := by
            by_contra hgt; exact OneLimitedAutomaton.not_step_halted M (by omega) hstep
          rcases ih ha_le with ⟨sim_a, hrel_a, hreach_a⟩
          rcases ((simRel_step hdet hom hnfm e hrel_a).1 b hstep).1 hb_le with
            ⟨sim_b, hrel_b, mid, hsm, hrun_m⟩
          refine ⟨sim_b, hrel_b, ?_⟩
          rw [TwoWayNFA.reachable_iff] at hreach_a ⊢
          exact (hreach_a.tail hsm).trans (simRun_to_rtg hrun_m)
      rcases hsim_pre c_last hpre hcl_le with ⟨sim_last, hrel_last, hreach_last⟩
      rcases ((simRel_step hdet hom hnfm e hrel_last).1 c_acc hlast).2.1
          ((OneLimitedAutomaton.isAcceptingCfg_iff _ _).mpr hacc_m) with
        ⟨sim_acc, hacc_sim, hrun_acc⟩
      refine ⟨sim_acc, ?_, hacc_sim⟩
      rw [TwoWayNFA.reachable_iff] at hreach_last ⊢
      exact hreach_last.trans (simRun_to_rtg hrun_acc)

end Bisimulation

/-! ### Theorem 5 (`th:det-OM`) -/

section Headline

/-- **Theorem 5 (`th:det-OM`, `main.tex:761-922`)**: Every `n`-state deterministic once-marking
`1-LA` satisfying `NoFrozenMarkBeforeMark` can be simulated by an equivalent `2DFA` with
`5 * n^3 + n^2 + n + 1 ≤ 8 * n^3` (`O(n^3)`) states, with no dependence on alphabet cardinality. -/
theorem det_omLA_to_twoWayDFA.{u, v} {Q : Type u} {α : Type v} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α))
    (hdet : M.IsDeterministic) (hom : M.IsOnceMarking) (hnfm : M.NoFrozenMarkBeforeMark) :
    ∃ (S : Type u) (_ : Fintype S) (A : TwoWayNFA S α),
      A.IsDeterministic ∧
      A.language = M.language ∧
      Fintype.card S = 5 * Fintype.card Q ^ 3 + Fintype.card Q ^ 2 + Fintype.card Q + 1 ∧
      Fintype.card S ≤ 8 * Fintype.card Q ^ 3 := by
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  rcases card_domSimState (Q := Q) with ⟨instS, hcard⟩
  have hQ : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have hbound : 5 * Fintype.card Q ^ 3 + Fintype.card Q ^ 2 + Fintype.card Q + 1 ≤
      8 * Fintype.card Q ^ 3 := by
    have h1 : 1 ≤ Fintype.card Q ^ 3 := Nat.one_le_pow 3 _ hQ
    have h2 : Fintype.card Q ≤ Fintype.card Q ^ 3 := by
      calc Fintype.card Q = Fintype.card Q ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card Q ^ 3 := Nat.pow_le_pow_right hQ (by omega)
    have h3 : Fintype.card Q ^ 2 ≤ Fintype.card Q ^ 3 := Nat.pow_le_pow_right hQ (by omega)
    omega
  exact ⟨DOMSimState Q, instS, domToTwoWayDFA M e, domToTwoWayDFA_isDeterministic M e,
    domToTwoWayDFA_language hdet hom hnfm e, hcard, hcard ▸ hbound⟩

end Headline

end Papers.arxiv_2309_02763
