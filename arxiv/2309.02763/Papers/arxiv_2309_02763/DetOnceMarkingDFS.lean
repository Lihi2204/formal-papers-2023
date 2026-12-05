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
public import Papers.arxiv_2309_02763.DetOnceMarkingGraph

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fintype

/-!
# Backward-Tree DFS and Rollback Engine for Deterministic Once-Marking `1-LA`s

This module constructs the cubic-state `2DFA` `domToTwoWayDFA` (`5 * n^3 + n^2 + n + 1` states,
with no dependence on alphabet cardinality `|Σ|`) for Theorem 5 (`th:det-OM`, `main.tex:761-922`)
of Giovanni Pighizzini and Luca Prigioniero, *"Once-Marking and Always-Marking 1-Limited Automata"*
(`arXiv:2309.02763`), and proves correctness of its Sipser / Geffert–Mereghetti–Pighizzini
backward-tree depth-first search and deterministic forward rollback on the sink-pruned pre-marking
configuration graph `G_pre`.

## Main definitions and results

- `DOMSimState`, `card_domSimState`: control state space of cardinality `5 * n^3 + n^2 + n + 1`.
- `domToTwoWayDFA`, `domToTwoWayDFA_isDeterministic`: deterministic `2DFA` simulator.
- `dfs_subtree_correct`: master correctness theorem for backward-tree DFS on `G_pre`.
- `rollback_along_funPath`: forward rollback along any pre-marking path in `G_pre`.
-/

public section

namespace Papers.arxiv_2309_02763

/-! ### Cubic-State `2DFA` Construction (`5 * n^3 + n^2 + n + 1` States) -/

section SimAutomaton

universe u

/-- Control states of the cubic-state `2DFA` simulating a deterministic once-marking `1-LA`
(`main.tex:761-922`), with cardinality `5 * n^3 + n^2 + n + 1`. -/
inductive DOMSimState (Q : Type u) : Type u
  /-- Direct simulation prior to the unique marking step. -/
  | beforeMarking (p : Q)
  /-- Direct simulation after the marking step from state `s`, currently simulating `p`. -/
  | afterMarking (s p : Q)
  /-- Backward DFS standing at `i - 1`, checking for `(q_I, 1)` or the first left predecessor
  of `(q, i)`. -/
  | dfsSeekLeft (s p q : Q)
  /-- Backward DFS standing at `i` after exhausting left predecessors of `(q, i)`. -/
  | dfsGoRight (s p q : Q)
  /-- Backward DFS standing at `i + 1`, searching for the first right predecessor of `(q, i)`. -/
  | dfsSeekRight (s p q : Q)
  /-- Backward DFS standing at `i` after exhausting all predecessors of `(q, i)`. -/
  | dfsFinish (s p q : Q)
  /-- Deterministic forward rollback from `(q_I, 1)` to locate the marked cell `j*` and then
  execute `M`'s marked transition from `p`. -/
  | rollback (s p r : Q)
  /-- Accepting halting state entered when moving past `⊲`. -/
  | accept

/-- Explicit equivalence witnessing `Fintype.card (DOMSimState Q) = 5 * n^3 + n^2 + n + 1`. -/
private def domSimStateEquiv (Q : Type u) :
    DOMSimState Q ≃
      Q ⊕ (Q × Q) ⊕ (Q × Q × Q) ⊕ (Q × Q × Q) ⊕ (Q × Q × Q) ⊕ (Q × Q × Q) ⊕
      (Q × Q × Q) ⊕ PUnit.{u + 1} where
  toFun
    | .beforeMarking p => .inl p
    | .afterMarking s p => .inr (.inl (s, p))
    | .dfsSeekLeft s p q => .inr (.inr (.inl (s, p, q)))
    | .dfsGoRight s p q => .inr (.inr (.inr (.inl (s, p, q))))
    | .dfsSeekRight s p q => .inr (.inr (.inr (.inr (.inl (s, p, q)))))
    | .dfsFinish s p q => .inr (.inr (.inr (.inr (.inr (.inl (s, p, q))))))
    | .rollback s p r => .inr (.inr (.inr (.inr (.inr (.inr (.inl (s, p, r)))))))
    | .accept => .inr (.inr (.inr (.inr (.inr (.inr (.inr PUnit.unit))))))
  invFun
    | .inl p => .beforeMarking p
    | .inr (.inl (s, p)) => .afterMarking s p
    | .inr (.inr (.inl (s, p, q))) => .dfsSeekLeft s p q
    | .inr (.inr (.inr (.inl (s, p, q)))) => .dfsGoRight s p q
    | .inr (.inr (.inr (.inr (.inl (s, p, q))))) => .dfsSeekRight s p q
    | .inr (.inr (.inr (.inr (.inr (.inl (s, p, q)))))) => .dfsFinish s p q
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (s, p, r))))))) => .rollback s p r
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr PUnit.unit)))))) => .accept
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with p | (⟨s, p⟩ | (⟨s, p, q⟩ | (⟨s, p, q⟩ | (⟨s, p, q⟩ | (⟨s, p, q⟩ |
      (⟨s, p, r⟩ | ⟨⟩)))))) <;> rfl

/-- Exact cardinality of `DOMSimState Q`: `5 * n^3 + n^2 + n + 1`. -/
lemma card_domSimState {Q : Type u} [Fintype Q] :
    ∃ (_ : Fintype (DOMSimState Q)),
      Fintype.card (DOMSimState Q) =
        5 * Fintype.card Q ^ 3 + Fintype.card Q ^ 2 + Fintype.card Q + 1 := by
  let instF : Fintype (DOMSimState Q) := Fintype.ofEquiv _ (domSimStateEquiv Q).symm
  refine ⟨instF, ?_⟩
  have h := @Fintype.card_congr _ _ instF _ (domSimStateEquiv Q)
  rw [h]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_punit]
  have h3 : Fintype.card Q ^ 3 = Fintype.card Q * (Fintype.card Q * Fintype.card Q) := by
    rw [pow_succ, pow_two, mul_assoc]
  have h2 : Fintype.card Q ^ 2 = Fintype.card Q * Fintype.card Q := sq _
  rw [h3, h2]
  omega

/-- Single-move entry into node `(r, pos)` when standing at `pos` reading `sym`. -/
def enterStep {Q α : Type*} (s p r : Q) (sym : TapeSym α) : DOMSimState Q × Dir :=
  match sym with
  | .lend => (.dfsSeekRight s p r, Dir.right)
  | _ => (.dfsSeekLeft s p r, Dir.left)

/-- Simulate one step of `M` in `afterMarking s` mode on an already-known work symbol `ms`. -/
noncomputable def afterStep {Q α : Type*} (M : OneLimitedAutomaton Q α (MarkedSym α))
    (s p : Q) (sym : TapeSym α) (ms : TapeSym (MarkedSym α)) : Option (DOMSimState Q × Dir) :=
  match detStep M p ms with
  | none => none
  | some (p', _, d) =>
    match sym, d with
    | .lend, .left => none
    | .rend, .right =>
      match Classical.dec (p' ∈ M.accept) with
      | isTrue _ => some (.accept, Dir.right)
      | isFalse _ => none
    | _, _ => some (.afterMarking s p', d)

/-- Backtracking move from a completely explored node `(q, pos)` standing at `pos` reading `sym`. -/
private noncomputable def backtrackStep {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (s p q : Q) (sym : TapeSym α) : Option (DOMSimState Q × Dir) :=
  match Classical.dec (q = s ∧ IsMarkingTrans M s (liftTapeSym sym)) with
  | isTrue _ =>
    -- Exhausted the entire backward tree of the root `(s, j)` without finding `(q_I, 1)`:
    -- cell `j` is NOT marked, so simulate `M`'s unmarked transition from `p`.
    afterStep M s p sym (liftTapeSym sym)
  | isFalse _ =>
    -- Proper ancestor in `G_pre`: move to next sibling or parent via `detStep M q`.
    match detStep M q (liftTapeSym sym) with
    | none => none
    | some (parent, _, d) =>
      match d with
      | .right =>
        match sym with
        | .rend => none
        | _ =>
          match nextPredFrom M e sym Dir.right parent q with
          | some r => some (enterStep s p r sym)
          | none => some (.dfsGoRight s p parent, Dir.right)
      | .left =>
        match sym with
        | .lend => none
        | _ =>
          match nextPredFrom M e sym Dir.left parent q with
          | some r => some (enterStep s p r sym)
          | none => some (.dfsFinish s p parent, Dir.left)

/-- Deterministic partial transition function of the simulating `2DFA`. -/
noncomputable def domStepFun {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (st : DOMSimState Q) (sym : TapeSym α) : Option (DOMSimState Q × Dir) :=
  match st with
  | .beforeMarking p =>
    match detStep M p (liftTapeSym sym) with
    | none => none
    | some (p', _, d) =>
      match sym, d with
      | .lend, .left => none
      | .rend, .right =>
        match Classical.dec (p' ∈ M.accept) with
        | isTrue _ => some (.accept, Dir.right)
        | isFalse _ => none
      | _, _ =>
        match Classical.dec (IsMarkingTrans M p (liftTapeSym sym)) with
        | isTrue _ => some (.afterMarking p p', d)
        | isFalse _ => some (.beforeMarking p', d)
  | .afterMarking s p =>
    match sym with
    | .sym a =>
      match Classical.dec (IsMarkingTrans M s (.sym (.unmarked a))) with
      | isTrue _ => some (enterStep s p s sym)
      | isFalse _ => afterStep M s p sym (.sym (.unmarked a))
    | .lend => afterStep M s p .lend .lend
    | .rend => afterStep M s p .rend .rend
  | .dfsSeekLeft s p q =>
    match Classical.dec (q = M.start ∧ sym = .lend) with
    | isTrue _ => some (.rollback s p M.start, Dir.right)
    | isFalse _ =>
      match firstPredFrom M e sym Dir.right q with
      | some r => some (enterStep s p r sym)
      | none => some (.dfsGoRight s p q, Dir.right)
  | .dfsGoRight s p q =>
    match sym with
    | .rend => backtrackStep M e s p q .rend
    | _ => some (.dfsSeekRight s p q, Dir.right)
  | .dfsSeekRight s p q =>
    match firstPredFrom M e sym Dir.left q with
    | some r => some (enterStep s p r sym)
    | none => some (.dfsFinish s p q, Dir.left)
  | .dfsFinish s p q =>
    backtrackStep M e s p q sym
  | .rollback s p r =>
    match sym with
    | .sym a =>
      match Classical.dec (IsMarkingTrans M r (.sym (.unmarked a))) with
      | isTrue _ => afterStep M s p sym (.sym (.marked a))
      | isFalse _ =>
        match detStep M r (.sym (.unmarked a)) with
        | none => none
        | some (r', _, d) => some (.rollback s p r', d)
    | .lend =>
      match detStep M r .lend with
      | some (r', _, .right) => some (.rollback s p r', Dir.right)
      | _ => none
    | .rend =>
      match detStep M r .rend with
      | some (r', _, .left) => some (.rollback s p r', Dir.left)
      | _ => none
  | .accept => none

/-- The cubic-state `2DFA` simulating a deterministic once-marking `1-LA` `M` with respect to an
enumeration `e : Q ≃ Fin (Fintype.card Q)`. -/
noncomputable def domToTwoWayDFA {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q)) :
    TwoWayNFA (DOMSimState Q) α where
  step st sym := { x | domStepFun M e st sym = some x }
  start := .beforeMarking M.start
  accept := {.accept}

/-- `domToTwoWayDFA M e` is deterministic (`2DFA`). -/
lemma domToTwoWayDFA_isDeterministic {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q)) :
    (domToTwoWayDFA M e).IsDeterministic := by
  rw [TwoWayNFA.isDeterministic_iff]
  intro q s x hx y hy
  simp only [domToTwoWayDFA, Set.mem_ofPred_eq] at hx hy
  rw [hx] at hy
  exact Option.some.inj hy

/-- Start state of `domToTwoWayDFA M e`. -/
lemma domToTwoWayDFA_start {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q)) :
    (domToTwoWayDFA M e).start = .beforeMarking M.start := by rfl

/-- Accepting state set of `domToTwoWayDFA M e`. -/
lemma domToTwoWayDFA_accept {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q)) :
    (domToTwoWayDFA M e).accept = {.accept} := by rfl

/-! ### Correctness of Backward-Tree DFS and Rollback -/

/-- Exact `m`-step run in `domToTwoWayDFA M e` whose intermediate states stay on the tape. -/
inductive SimRun {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (w : List α) :
    TwoWayNFA.Cfg (DOMSimState Q) w → TwoWayNFA.Cfg (DOMSimState Q) w → Prop
  | refl (c) : SimRun M e w c c
  | head {a b c} :
      a.pos.val ≤ w.length + 1 →
      (domToTwoWayDFA M e).Step w a b →
      SimRun M e w b c →
      SimRun M e w a c

/-- Transitivity of `SimRun`. -/
lemma simRun_trans {Q α : Type*} [Fintype Q]
    {M : OneLimitedAutomaton Q α (MarkedSym α)} {e : Q ≃ Fin (Fintype.card Q)}
    {w : List α} {a b c}
    (h1 : SimRun M e w a b) (h2 : SimRun M e w b c) : SimRun M e w a c := by
  induction h1 with
  | refl => exact h2
  | head hp hs _ ih => exact SimRun.head hp hs (ih h2)

/-- Every `SimRun` induces a reflexive-transitive reachability chain in `domToTwoWayDFA M e`. -/
lemma simRun_to_rtg {Q α : Type*} [Fintype Q]
    {M : OneLimitedAutomaton Q α (MarkedSym α)} {e : Q ≃ Fin (Fintype.card Q)}
    {w : List α} {a b} (h : SimRun M e w a b) :
    Relation.ReflTransGen ((domToTwoWayDFA M e).Step w) a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | head _ hs _ ih => exact Relation.ReflTransGen.head hs ih

/-- One deterministic step of `domToTwoWayDFA` at a valid tape position `i : Fin (w.length + 2)`. -/
lemma domStep_of_fun {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (w : List α) (st st' : DOMSimState Q) (i : Fin (w.length + 2)) (d : Dir)
    (hfun : domStepFun M e st (rawSymAt w i) = some (st', d))
    (hl : ¬ (i.val = 0 ∧ d = Dir.left)) :
    (domToTwoWayDFA M e).Step w
      ⟨st, ⟨i.val, by omega⟩⟩
      ⟨st', ⟨d.stepPos i.val, by
        cases d <;> simp only [Dir.stepPos_left, Dir.stepPos_right] <;> omega⟩⟩ := by
  by_cases h0 : i.val = 0
  · rw [TwoWayNFA.step_lend_iff _ (by simp [h0])]
    have hd : d = Dir.right := by
      cases d with
      | left => exact False.elim (hl ⟨h0, rfl⟩)
      | right => rfl
    subst hd
    have hsym : rawSymAt w i = .lend := (rawSymAt_eq_lend_iff w i).mpr h0
    rw [hsym] at hfun
    exact ⟨hfun, by simp [h0]⟩
  · by_cases h1 : i.val ≤ w.length
    · rw [TwoWayNFA.step_cell_iff _ (by simp; omega) (by simp; omega)]
      have hsym : rawSymAt w i = .sym (w[i.val - 1]'(by omega)) := by
        simpa [Fin.eta] using rawSymAt_cell w (by omega) h1
      rw [hsym] at hfun
      exact ⟨d, hfun, rfl⟩
    · have h2 : i.val = w.length + 1 := by omega
      rw [TwoWayNFA.step_rend_iff _ (by simp [h2])]
      have hsym : rawSymAt w i = .rend := (rawSymAt_eq_rend_iff w i).mpr h2
      rw [hsym] at hfun
      exact ⟨d, hfun, rfl⟩

/-- When `domStepFun` returns `none` at `j`, `domToTwoWayDFA` has no outgoing step from `(st, j)`.
-/
lemma domStep_stuck_of_none {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (w : List α) (st : DOMSimState Q) (j : Fin (w.length + 2))
    (hnone : domStepFun M e st (rawSymAt w j) = none) :
    ∀ x, ¬ (domToTwoWayDFA M e).Step w ⟨st, ⟨j.val, by omega⟩⟩ x := by
  intro x hx
  by_cases h0 : j.val = 0
  · rw [TwoWayNFA.step_lend_iff _ (by simp [h0])] at hx
    rw [(rawSymAt_eq_lend_iff w j).mpr h0] at hnone
    have htr : domStepFun M e st .lend = some (x.state, Dir.right) := hx.1
    rw [hnone] at htr; cases htr
  · by_cases h1 : j.val ≤ w.length
    · rw [TwoWayNFA.step_cell_iff _ (by simp; omega) (by simp; omega)] at hx
      rcases hx with ⟨d, htr, -⟩
      have hsym : rawSymAt w j = .sym (w[j.val - 1]'(by omega)) := by
        simpa [Fin.eta] using rawSymAt_cell w (by omega) h1
      rw [hsym] at hnone
      have htr' : domStepFun M e st (.sym (w[j.val - 1]'(by omega))) = some (x.state, d) := htr
      rw [hnone] at htr'; cases htr'
    · have h2 : j.val = w.length + 1 := by omega
      rw [TwoWayNFA.step_rend_iff _ (by simp [h2])] at hx
      rcases hx with ⟨d, htr, -⟩
      rw [(rawSymAt_eq_rend_iff w j).mpr h2] at hnone
      have htr' : domStepFun M e st .rend = some (x.state, d) := htr
      rw [hnone] at htr'; cases htr'

/-- Entry configuration of the DFS right after taking `enterStep` out of node `v`. -/
def enterCfg {Q α : Type*} (w : List α) (s p : Q) (v : PreNode Q w) :
    TwoWayNFA.Cfg (DOMSimState Q) w :=
  if h0 : v.2.val = 0 then
    ⟨.dfsSeekRight s p v.1, ⟨1, by omega⟩⟩
  else
    ⟨.dfsSeekLeft s p v.1, ⟨v.2.val - 1, by omega⟩⟩

/-- Finish configuration of the DFS right when all children of `v` have been exhausted. -/
def atFinishCfg {Q α : Type*} (w : List α) (s p : Q) (v : PreNode Q w) :
    TwoWayNFA.Cfg (DOMSimState Q) w :=
  if hr : v.2.val = w.length + 1 then
    ⟨.dfsGoRight s p v.1, ⟨w.length + 1, by omega⟩⟩
  else
    ⟨.dfsFinish s p v.1, ⟨v.2.val, by omega⟩⟩

/-- At any position strictly left of `⊲`, `atFinishCfg` is in state `dfsFinish`. -/
lemma atFinishCfg_of_ne_rend {Q α : Type*} (w : List α) (s p : Q) (v : PreNode Q w)
    (hne : v.2.val ≠ w.length + 1) :
    atFinishCfg w s p v = ⟨.dfsFinish s p v.1, ⟨v.2.val, by omega⟩⟩ := by
  simp [atFinishCfg, hne]

/-- Executing `enterStep s p r (rawSymAt w i)` lands exactly in `enterCfg w s p (r, i)`. -/
lemma step_enterStep {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (w : List α) (st : DOMSimState Q) (s p r : Q) (i : Fin (w.length + 2))
    (hfun : domStepFun M e st (rawSymAt w i) = some (enterStep s p r (rawSymAt w i))) :
    (domToTwoWayDFA M e).Step w ⟨st, ⟨i.val, by omega⟩⟩ (enterCfg w s p (r, i)) := by
  by_cases h0 : i.val = 0
  · have hsym : rawSymAt w i = .lend := (rawSymAt_eq_lend_iff w i).mpr h0
    have hfun' : domStepFun M e st (rawSymAt w i) = some (.dfsSeekRight s p r, Dir.right) := by
      simpa [enterStep, hsym] using hfun
    have hs := domStep_of_fun M e w st (.dfsSeekRight s p r) i Dir.right hfun' (by simp)
    simpa [enterCfg, h0] using hs
  · have hne : rawSymAt w i ≠ .lend := fun h => h0 ((rawSymAt_eq_lend_iff w i).mp h)
    have hent : enterStep s p r (rawSymAt w i) = (.dfsSeekLeft s p r, Dir.left) := by
      cases hs : rawSymAt w i with
      | lend => exact False.elim (hne hs)
      | rend => rfl
      | sym _ => rfl
    rw [hent] at hfun
    have hs := domStep_of_fun M e w st (.dfsSeekLeft s p r) i Dir.left hfun (by simp [h0])
    simpa [enterCfg, h0] using hs

/-- Initial node `(M.start, 1)` of `G_pre` on input `w`. -/
def initNode {Q α : Type*} (M : OneLimitedAutomaton Q α (MarkedSym α)) (w : List α) :
    PreNode Q w :=
  (M.start, ⟨1, by omega⟩)

/-- Explicit value of `initNode M w`. -/
lemma initNode_eq {Q α : Type*} (M : OneLimitedAutomaton Q α (MarkedSym α)) (w : List α) :
    initNode M w = (M.start, ⟨1, by omega⟩) := by rfl

private lemma backtrackStep_right_of_edge {Q α : Type*} [Fintype Q]
    {M : OneLimitedAutomaton Q α (MarkedSym α)} (hdet : M.IsDeterministic)
    (e : Q ≃ Fin (Fintype.card Q)) (s p q r : Q) {sym : TapeSym α}
    (hedge : IsPreEdge M r sym Dir.right q) :
    backtrackStep M e s p r sym =
      match nextPredFrom M e sym Dir.right q r with
      | some r' => some (enterStep s p r' sym)
      | none => some (.dfsGoRight s p q, Dir.right) := by
  rw [isPreEdge_iff] at hedge
  have hnot_mk := hedge.1
  rcases hedge.2.1 with ⟨γ, htr⟩
  have hdet_r : detStep M r (liftTapeSym sym) = some (q, γ, Dir.right) :=
    (detStep_eq_some_iff hdet _ _ _).mpr htr
  have hnot_rend : sym ≠ .rend := fun h => hedge.2.2.2 ⟨h, rfl⟩
  unfold backtrackStep
  cases hdec : Classical.dec (r = s ∧ IsMarkingTrans M s (liftTapeSym sym)) with
  | isTrue hbad => exact False.elim (hnot_mk (hbad.1 ▸ hbad.2))
  | isFalse _ =>
    rw [hdet_r]
    cases sym with
    | rend => exact False.elim (hnot_rend rfl)
    | lend => rfl
    | sym a => rfl

private lemma backtrackStep_left_of_edge {Q α : Type*} [Fintype Q]
    {M : OneLimitedAutomaton Q α (MarkedSym α)} (hdet : M.IsDeterministic)
    (e : Q ≃ Fin (Fintype.card Q)) (s p q r : Q) {sym : TapeSym α}
    (hedge : IsPreEdge M r sym Dir.left q) :
    backtrackStep M e s p r sym =
      match nextPredFrom M e sym Dir.left q r with
      | some r' => some (enterStep s p r' sym)
      | none => some (.dfsFinish s p q, Dir.left) := by
  rw [isPreEdge_iff] at hedge
  have hnot_mk := hedge.1
  rcases hedge.2.1 with ⟨γ, htr⟩
  have hdet_r : detStep M r (liftTapeSym sym) = some (q, γ, Dir.left) :=
    (detStep_eq_some_iff hdet _ _ _).mpr htr
  have hnot_lend : sym ≠ .lend := fun h => hedge.2.2.1 ⟨h, rfl⟩
  unfold backtrackStep
  cases hdec : Classical.dec (r = s ∧ IsMarkingTrans M s (liftTapeSym sym)) with
  | isTrue hbad => exact False.elim (hnot_mk (hbad.1 ▸ hbad.2))
  | isFalse _ =>
    rw [hdet_r]
    cases sym with
    | lend => exact False.elim (hnot_lend rfl)
    | rend => rfl
    | sym a => rfl

/-- **Master Backward-Tree DFS Correctness Theorem**:
For any sink `root` of `G_pre` and any node `v` in the backward tree of `root`:
- if `initNode M w` is in the subtree of `v`, the DFS from `enterCfg w s p v` reaches
  `(rollback s p M.start, 1)`;
- otherwise, it finishes cleanly at `atFinishCfg w s p v`. -/
lemma dfs_subtree_correct {Q α : Type*} [Fintype Q]
    {M : OneLimitedAutomaton Q α (MarkedSym α)} (hdet : M.IsDeterministic)
    (e : Q ≃ Fin (Fintype.card Q)) (w : List α) (s p : Q)
    {root : PreNode Q w} (hroot_sink : preNext M w root = none) :
    ∀ (m : ℕ) (v : PreNode Q w) (d : ℕ),
      FunPath (preNext M w) d v root →
      Fintype.card Q * (w.length + 2) - d ≤ m →
      (InSubtree (preNext M w) (initNode M w) v →
        SimRun M e w (enterCfg w s p v) ⟨.rollback s p M.start, ⟨1, by omega⟩⟩) ∧
      (¬ InSubtree (preNext M w) (initNode M w) v →
        SimRun M e w (enterCfg w s p v) (atFinishCfg w s p v)) := by
  intro m
  induction m with
  | zero =>
    intro v d hd hle
    have hlt := funPath_preNode_lt_of_sink hroot_sink hd
    omega
  | succ m ih =>
    intro v d hd hle
    rcases v with ⟨q, i⟩
    -- Helper: invoke outer IH on any child `u` of `(q, i)` (`preNext M w u = some (q, i)`).
    have hchild : ∀ u : PreNode Q w, preNext M w u = some (q, i) →
        (InSubtree (preNext M w) (initNode M w) u →
          SimRun M e w (enterCfg w s p u) ⟨.rollback s p M.start, ⟨1, by omega⟩⟩) ∧
        (¬ InSubtree (preNext M w) (initNode M w) u →
          SimRun M e w (enterCfg w s p u) (atFinishCfg w s p u)) := by
      intro u hu
      have hdu : FunPath (preNext M w) (d + 1) u root := FunPath.succ hu hd
      have hlt := funPath_preNode_lt_of_sink hroot_sink hd
      exact ih u (d + 1) hdu (by omega)
    -- Case 1: `(q, i) = initNode M w`!
    by_cases hinit : (q, i) = initNode M w
    · have hq_eq : q = M.start := congrArg Prod.fst hinit
      have hi_val : i.val = 1 := congrArg (fun x => x.2.val) hinit
      refine ⟨fun _ => ?_, fun hnot =>
        False.elim (hnot ((inSubtree_iff _ _ _).mpr ⟨0, by rw [hinit]; exact FunPath.zero _⟩))⟩
      have hent : enterCfg w s p (q, i) = ⟨.dfsSeekLeft s p M.start, ⟨0, by omega⟩⟩ := by
        simp [enterCfg, hq_eq, hi_val]
      rw [hent]
      have hfun : domStepFun M e (.dfsSeekLeft s p M.start) (rawSymAt w ⟨0, by omega⟩) =
          some (.rollback s p M.start, Dir.right) := by
        rw [rawSymAt_zero]; unfold domStepFun; dsimp only
        cases hdec : Classical.dec (M.start = M.start ∧ TapeSym.lend = TapeSym.lend) with
        | isTrue _ => rfl
        | isFalse hn => exact False.elim (hn ⟨rfl, rfl⟩)
      have hs := domStep_of_fun M e w (.dfsSeekLeft s p M.start) (.rollback s p M.start)
        ⟨0, by omega⟩ Dir.right hfun (by simp)
      exact SimRun.head (by simp) (by simpa using hs) (SimRun.refl _)
    · -- Case 2: `(q, i) ≠ initNode M w`, so `InSubtree init (q, i)` iff some left or right child
      -- contains `init`.
      have hsub_split : InSubtree (preNext M w) (initNode M w) (q, i) ↔
          (∃ (hi1 : 1 ≤ i.val) (r : Q),
            IsPreEdge M r (rawSymAt w ⟨i.val - 1, by omega⟩) Dir.right q ∧
            InSubtree (preNext M w) (initNode M w) (r, ⟨i.val - 1, by omega⟩)) ∨
          (∃ (hir : i.val ≤ w.length) (r : Q),
            IsPreEdge M r (rawSymAt w ⟨i.val + 1, by omega⟩) Dir.left q ∧
            InSubtree (preNext M w) (initNode M w) (r, ⟨i.val + 1, by omega⟩)) := by
        rw [inSubtree_iff_eq_or_child]
        constructor
        · rintro (heq | ⟨⟨r, j⟩, hpar, hsub⟩)
          · exact False.elim (hinit heq.symm)
          · rw [preNext_eq_some_iff hdet] at hpar
            rcases hpar with ⟨dir, hedge, hpos⟩
            cases dir with
            | right =>
              simp only [Dir.stepPos_right] at hpos
              have hj : j = ⟨i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
              rw [hj] at hedge hsub
              exact Or.inl ⟨by omega, r, hedge, hsub⟩
            | left =>
              simp only [Dir.stepPos_left] at hpos
              have hj_pos : 1 ≤ j.val := by
                by_contra h0
                have hj0 : j.val = 0 := by omega
                exact ((isPreEdge_iff M _ _ _ _).mp hedge).2.2.1
                  ⟨(rawSymAt_eq_lend_iff w j).mpr hj0, rfl⟩
              have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext (by simp; omega)
              rw [hj] at hedge hsub
              exact Or.inr ⟨by omega, r, hedge, hsub⟩
        · rintro (⟨hi1, r, hedge, hsub⟩ | ⟨hir, r, hedge, hsub⟩)
          · refine Or.inr ⟨(r, ⟨i.val - 1, by omega⟩), ?_, hsub⟩
            rw [preNext_eq_some_iff hdet]
            exact ⟨Dir.right, hedge, by simp; omega⟩
          · refine Or.inr ⟨(r, ⟨i.val + 1, by omega⟩), ?_, hsub⟩
            rw [preNext_eq_some_iff hdet]
            exact ⟨Dir.left, hedge, by simp⟩
      -- Inner loop 1: explore all left children `(r', i - 1)` from `r` onward (when `1 ≤ i.val`).
      have hleft_loop : ∀ (hi1 : 1 ≤ i.val),
          let jL : Fin (w.length + 2) := ⟨i.val - 1, by omega⟩
          ∀ (rem : ℕ) (r : Q),
            Fintype.card Q - ((e r).val + 1) ≤ rem →
            IsPreEdge M r (rawSymAt w jL) Dir.right q →
            ((∃ r', (e r).val ≤ (e r').val ∧ IsPreEdge M r' (rawSymAt w jL) Dir.right q ∧
                InSubtree (preNext M w) (initNode M w) (r', jL)) →
              SimRun M e w (enterCfg w s p (r, jL)) ⟨.rollback s p M.start, ⟨1, by omega⟩⟩) ∧
            ((∀ r', (e r).val ≤ (e r').val → IsPreEdge M r' (rawSymAt w jL) Dir.right q →
                ¬ InSubtree (preNext M w) (initNode M w) (r', jL)) →
              SimRun M e w (enterCfg w s p (r, jL)) ⟨.dfsGoRight s p q, ⟨i.val, by omega⟩⟩) := by
        intro hi1 jL rem
        induction rem with
        | zero =>
          intro r hrem hr_edge
          have hpar : preNext M w (r, jL) = some (q, i) := by
            rw [preNext_eq_some_iff hdet]
            exact ⟨Dir.right, hr_edge, by simp [jL]; omega⟩
          have hlast : ∀ r', (e r).val < (e r').val → False := by
            intro r' hlt; have := (e r').isLt; omega
          have hch := hchild (r, jL) hpar
          constructor
          · rintro ⟨r', hge, _, hsub⟩
            have heq : r' = r := e.injective (Fin.ext (by
              by_contra hne; exact hlast r' (by omega)))
            subst heq
            exact hch.1 hsub
          · intro hnone
            have hrun1 := hch.2 (hnone r le_rfl hr_edge)
            have hjL_ne : jL.val ≠ w.length + 1 := by simp [jL]; omega
            have hfin : atFinishCfg w s p (r, jL) = ⟨.dfsFinish s p r, ⟨jL.val, by omega⟩⟩ := by
              simp [atFinishCfg, hjL_ne]
            rw [hfin] at hrun1
            have hnext_none : nextPredFrom M e (rawSymAt w jL) Dir.right q r = none :=
              nextPredFrom_of_last M e (rawSymAt w jL) Dir.right q r (by omega)
            have hfun : domStepFun M e (.dfsFinish s p r) (rawSymAt w jL) =
                some (.dfsGoRight s p q, Dir.right) := by
              change backtrackStep M e s p r (rawSymAt w jL) = _
              rw [backtrackStep_right_of_edge hdet e s p q r hr_edge, hnext_none]
            have hstep := domStep_of_fun M e w (.dfsFinish s p r) (.dfsGoRight s p q) jL
              Dir.right hfun (by simp)
            have hpos : Dir.stepPos jL.val Dir.right = i.val := by simp [jL]; omega
            refine simRun_trans hrun1 (SimRun.head (by simp [jL]) ?_ (SimRun.refl _))
            simpa [hpos] using hstep
        | succ rem ihr =>
          intro r hrem hr_edge
          have hpar : preNext M w (r, jL) = some (q, i) := by
            rw [preNext_eq_some_iff hdet]
            exact ⟨Dir.right, hr_edge, by simp [jL]; omega⟩
          have hch := hchild (r, jL) hpar
          have hjL_ne : jL.val ≠ w.length + 1 := by simp [jL]; omega
          have hspec := nextPredFrom_spec M e (rawSymAt w jL) Dir.right q r
          have hback_step :
              match nextPredFrom M e (rawSymAt w jL) Dir.right q r with
              | some r' =>
                (domToTwoWayDFA M e).Step w ⟨.dfsFinish s p r, ⟨jL.val, by omega⟩⟩
                  (enterCfg w s p (r', jL))
              | none =>
                (domToTwoWayDFA M e).Step w ⟨.dfsFinish s p r, ⟨jL.val, by omega⟩⟩
                  ⟨.dfsGoRight s p q, ⟨i.val, by omega⟩⟩ := by
            have hbe := backtrackStep_right_of_edge hdet e s p q r hr_edge
            cases hnxt : nextPredFrom M e (rawSymAt w jL) Dir.right q r with
            | some r' =>
              apply step_enterStep
              change backtrackStep M e s p r (rawSymAt w jL) = _
              rw [hbe, hnxt]
            | none =>
              have hfun : domStepFun M e (.dfsFinish s p r) (rawSymAt w jL) =
                  some (.dfsGoRight s p q, Dir.right) := by
                change backtrackStep M e s p r (rawSymAt w jL) = _
                rw [hbe, hnxt]
              have hs := domStep_of_fun M e w (.dfsFinish s p r) (.dfsGoRight s p q) jL
                Dir.right hfun (by simp)
              have hpos : Dir.stepPos jL.val Dir.right = i.val := by simp [jL]; omega
              simpa [hpos] using hs
          constructor
          · rintro ⟨r', hge, hr'_edge, hr'_sub⟩
            by_cases hcur : InSubtree (preNext M w) (initNode M w) (r, jL)
            · exact hch.1 hcur
            · have hrun1 : SimRun M e w (enterCfg w s p (r, jL))
                  ⟨.dfsFinish s p r, ⟨jL.val, by omega⟩⟩ := by
                simpa [atFinishCfg, hjL_ne] using hch.2 hcur
              have hlt_r' : (e r).val + 1 ≤ (e r').val := by
                by_contra hle'
                have heq : r' = r := e.injective (Fin.ext (by omega))
                subst heq; exact hcur hr'_sub
              cases hnxt : nextPredFrom M e (rawSymAt w jL) Dir.right q r with
              | none =>
                rw [hnxt] at hspec
                exact False.elim (hspec r' hlt_r' hr'_edge)
              | some r₁ =>
                rw [hnxt] at hback_step hspec
                rcases hspec with ⟨hr₁_ge, hr₁_edge, hr₁_min⟩
                have hr₁_le_r' : (e r₁).val ≤ (e r').val := by
                  by_contra hgt
                  exact hr₁_min r' hlt_r' (by omega) hr'_edge
                have htail := (ihr r₁ (by omega) hr₁_edge).1 ⟨r', hr₁_le_r', hr'_edge, hr'_sub⟩
                exact simRun_trans hrun1 (SimRun.head (by simp [jL]) hback_step htail)
          · intro hnone
            have hrun1 : SimRun M e w (enterCfg w s p (r, jL))
                ⟨.dfsFinish s p r, ⟨jL.val, by omega⟩⟩ := by
              simpa [atFinishCfg, hjL_ne] using hch.2 (hnone r le_rfl hr_edge)
            cases hnxt : nextPredFrom M e (rawSymAt w jL) Dir.right q r with
            | none =>
              rw [hnxt] at hback_step
              exact simRun_trans hrun1
                (SimRun.head (by simp [jL]) hback_step (SimRun.refl _))
            | some r₁ =>
              rw [hnxt] at hback_step hspec
              rcases hspec with ⟨hr₁_ge, hr₁_edge, -⟩
              have htail := (ihr r₁ (by omega) hr₁_edge).2
                (fun r' hr' he' => hnone r' (by omega) he')
              exact simRun_trans hrun1 (SimRun.head (by simp [jL]) hback_step htail)
      -- Inner loop 2: explore all right children `(r', i + 1)` from `r` onward (when `i ≤ |w|`).
      have hright_loop : ∀ (hir : i.val ≤ w.length),
          let jR : Fin (w.length + 2) := ⟨i.val + 1, by omega⟩
          ∀ (rem : ℕ) (r : Q),
            Fintype.card Q - ((e r).val + 1) ≤ rem →
            IsPreEdge M r (rawSymAt w jR) Dir.left q →
            ((∃ r', (e r).val ≤ (e r').val ∧ IsPreEdge M r' (rawSymAt w jR) Dir.left q ∧
                InSubtree (preNext M w) (initNode M w) (r', jR)) →
              SimRun M e w (enterCfg w s p (r, jR)) ⟨.rollback s p M.start, ⟨1, by omega⟩⟩) ∧
            ((∀ r', (e r).val ≤ (e r').val → IsPreEdge M r' (rawSymAt w jR) Dir.left q →
                ¬ InSubtree (preNext M w) (initNode M w) (r', jR)) →
              SimRun M e w (enterCfg w s p (r, jR)) ⟨.dfsFinish s p q, ⟨i.val, by omega⟩⟩) := by
        intro hir jR rem
        induction rem with
        | zero =>
          intro r hrem hr_edge
          have hpar : preNext M w (r, jR) = some (q, i) := by
            rw [preNext_eq_some_iff hdet]
            exact ⟨Dir.left, hr_edge, by simp [jR]⟩
          have hlast : ∀ r', (e r).val < (e r').val → False := by
            intro r' hlt; have := (e r').isLt; omega
          have hch := hchild (r, jR) hpar
          have hjR_pos : jR.val ≠ 0 := by simp [jR]
          have hnext_none : nextPredFrom M e (rawSymAt w jR) Dir.left q r = none :=
            nextPredFrom_of_last M e (rawSymAt w jR) Dir.left q r (by omega)
          constructor
          · rintro ⟨r', hge, _, hsub⟩
            have heq : r' = r := e.injective (Fin.ext (by
              by_contra hne; exact hlast r' (by omega)))
            subst heq
            exact hch.1 hsub
          · intro hnone
            have hrun1 := hch.2 (hnone r le_rfl hr_edge)
            have hstep : (domToTwoWayDFA M e).Step w (atFinishCfg w s p (r, jR))
                ⟨.dfsFinish s p q, ⟨i.val, by omega⟩⟩ := by
              have hback_eq : backtrackStep M e s p r (rawSymAt w jR) =
                  some (.dfsFinish s p q, Dir.left) := by
                rw [backtrackStep_left_of_edge hdet e s p q r hr_edge, hnext_none]
              have hpos : Dir.stepPos jR.val Dir.left = i.val := by simp [jR]
              by_cases hjR_r : jR.val = w.length + 1
              · have hi_len : i.val = w.length := by simp [jR] at hjR_r; omega
                have hfun : domStepFun M e (.dfsGoRight s p r) (rawSymAt w jR) =
                    some (.dfsFinish s p q, Dir.left) := by
                  rw [(rawSymAt_eq_rend_iff w jR).mpr hjR_r] at hback_eq ⊢; exact hback_eq
                simpa [atFinishCfg, hjR_r, hi_len] using
                  domStep_of_fun M e w (.dfsGoRight s p r) (.dfsFinish s p q) jR
                    Dir.left hfun (by simp [hjR_pos])
              · simpa [atFinishCfg, hjR_r, hpos] using
                  domStep_of_fun M e w (.dfsFinish s p r) (.dfsFinish s p q) jR
                    Dir.left hback_eq (by simp [hjR_pos])
            have hpos_le : (atFinishCfg w s p (r, jR)).pos.val ≤ w.length + 1 := by
              unfold atFinishCfg; split_ifs <;> simp [jR]; omega
            exact simRun_trans hrun1 (SimRun.head hpos_le hstep (SimRun.refl _))
        | succ rem ihr =>
          intro r hrem hr_edge
          have hpar : preNext M w (r, jR) = some (q, i) := by
            rw [preNext_eq_some_iff hdet]
            exact ⟨Dir.left, hr_edge, by simp [jR]⟩
          have hch := hchild (r, jR) hpar
          have hjR_pos : jR.val ≠ 0 := by simp [jR]
          have hspec := nextPredFrom_spec M e (rawSymAt w jR) Dir.left q r
          have hpos_le : (atFinishCfg w s p (r, jR)).pos.val ≤ w.length + 1 := by
            unfold atFinishCfg; split_ifs <;> simp [jR]; omega
          have hback_step :
              match nextPredFrom M e (rawSymAt w jR) Dir.left q r with
              | some r' =>
                (domToTwoWayDFA M e).Step w (atFinishCfg w s p (r, jR))
                  (enterCfg w s p (r', jR))
              | none =>
                (domToTwoWayDFA M e).Step w (atFinishCfg w s p (r, jR))
                  ⟨.dfsFinish s p q, ⟨i.val, by omega⟩⟩ := by
            have hbe := backtrackStep_left_of_edge hdet e s p q r hr_edge
            cases hnxt : nextPredFrom M e (rawSymAt w jR) Dir.left q r with
            | some r' =>
              have hback_eq : backtrackStep M e s p r (rawSymAt w jR) =
                  some (enterStep s p r' (rawSymAt w jR)) := by rw [hbe, hnxt]
              by_cases hjR_r : jR.val = w.length + 1
              · have hfun : domStepFun M e (.dfsGoRight s p r) (rawSymAt w jR) =
                    some (enterStep s p r' (rawSymAt w jR)) := by
                  rw [(rawSymAt_eq_rend_iff w jR).mpr hjR_r] at hback_eq ⊢; exact hback_eq
                simpa [atFinishCfg, hjR_r] using
                  step_enterStep M e w (.dfsGoRight s p r) s p r' jR hfun
              · simpa [atFinishCfg, hjR_r] using
                  step_enterStep M e w (.dfsFinish s p r) s p r' jR hback_eq
            | none =>
              have hback_eq : backtrackStep M e s p r (rawSymAt w jR) =
                  some (.dfsFinish s p q, Dir.left) := by rw [hbe, hnxt]
              have hpos : Dir.stepPos jR.val Dir.left = i.val := by simp [jR]
              by_cases hjR_r : jR.val = w.length + 1
              · have hi_len : i.val = w.length := by simp [jR] at hjR_r; omega
                have hfun : domStepFun M e (.dfsGoRight s p r) (rawSymAt w jR) =
                    some (.dfsFinish s p q, Dir.left) := by
                  rw [(rawSymAt_eq_rend_iff w jR).mpr hjR_r] at hback_eq ⊢; exact hback_eq
                simpa [atFinishCfg, hjR_r, hi_len] using
                  domStep_of_fun M e w (.dfsGoRight s p r) (.dfsFinish s p q) jR
                    Dir.left hfun (by simp [hjR_pos])
              · simpa [atFinishCfg, hjR_r, hpos] using
                  domStep_of_fun M e w (.dfsFinish s p r) (.dfsFinish s p q) jR
                    Dir.left hback_eq (by simp [hjR_pos])
          constructor
          · rintro ⟨r', hge, hr'_edge, hr'_sub⟩
            by_cases hcur : InSubtree (preNext M w) (initNode M w) (r, jR)
            · exact hch.1 hcur
            · have hrun1 := hch.2 hcur
              have hlt_r' : (e r).val + 1 ≤ (e r').val := by
                by_contra hle'
                have heq : r' = r := e.injective (Fin.ext (by omega))
                subst heq; exact hcur hr'_sub
              cases hnxt : nextPredFrom M e (rawSymAt w jR) Dir.left q r with
              | none =>
                rw [hnxt] at hspec
                exact False.elim (hspec r' hlt_r' hr'_edge)
              | some r₁ =>
                rw [hnxt] at hback_step hspec
                rcases hspec with ⟨hr₁_ge, hr₁_edge, hr₁_min⟩
                have hr₁_le_r' : (e r₁).val ≤ (e r').val := by
                  by_contra hgt
                  exact hr₁_min r' hlt_r' (by omega) hr'_edge
                have htail := (ihr r₁ (by omega) hr₁_edge).1 ⟨r', hr₁_le_r', hr'_edge, hr'_sub⟩
                exact simRun_trans hrun1 (SimRun.head hpos_le hback_step htail)
          · intro hnone
            have hrun1 := hch.2 (hnone r le_rfl hr_edge)
            cases hnxt : nextPredFrom M e (rawSymAt w jR) Dir.left q r with
            | none =>
              rw [hnxt] at hback_step
              exact simRun_trans hrun1 (SimRun.head hpos_le hback_step (SimRun.refl _))
            | some r₁ =>
              rw [hnxt] at hback_step hspec
              rcases hspec with ⟨hr₁_ge, hr₁_edge, -⟩
              have htail := (ihr r₁ (by omega) hr₁_edge).2
                (fun r' hr' he' => hnone r' (by omega) he')
              exact simRun_trans hrun1 (SimRun.head hpos_le hback_step htail)
      -- Helper: from `dfsSeekRight s p q` at `i + 1` (when `i ≤ w.length`), finish right subtree.
      have hseekR : ∀ (hir : i.val ≤ w.length),
          let jR : Fin (w.length + 2) := ⟨i.val + 1, by omega⟩
          ((∃ r, IsPreEdge M r (rawSymAt w jR) Dir.left q ∧
              InSubtree (preNext M w) (initNode M w) (r, jR)) →
            SimRun M e w ⟨.dfsSeekRight s p q, ⟨jR.val, by omega⟩⟩
              ⟨.rollback s p M.start, ⟨1, by omega⟩⟩) ∧
          ((∀ r, IsPreEdge M r (rawSymAt w jR) Dir.left q →
              ¬ InSubtree (preNext M w) (initNode M w) (r, jR)) →
            SimRun M e w ⟨.dfsSeekRight s p q, ⟨jR.val, by omega⟩⟩ (atFinishCfg w s p (q, i))) := by
        intro hir jR
        have hi_ne_r : i.val ≠ w.length + 1 := by omega
        have hspec := firstPredFrom_spec M e (rawSymAt w jR) Dir.left q
        cases hfst : firstPredFrom M e (rawSymAt w jR) Dir.left q with
        | none =>
          rw [hfst] at hspec
          refine ⟨fun ⟨r, hedge, _⟩ => False.elim (hspec r hedge), fun _ => ?_⟩
          have hfun : domStepFun M e (.dfsSeekRight s p q) (rawSymAt w jR) =
              some (.dfsFinish s p q, Dir.left) := by
            simp [domStepFun, hfst]
          have hs := domStep_of_fun M e w (.dfsSeekRight s p q) (.dfsFinish s p q) jR
            Dir.left hfun (by simp [jR])
          have hpos : Dir.stepPos jR.val Dir.left = i.val := by simp [jR]
          exact SimRun.head (by simp [jR]; omega) (by simpa [atFinishCfg, hi_ne_r, hpos] using hs)
            (SimRun.refl _)
        | some r₀ =>
          have hstep0 : (domToTwoWayDFA M e).Step w ⟨.dfsSeekRight s p q, ⟨jR.val, by omega⟩⟩
              (enterCfg w s p (r₀, jR)) := by
            apply step_enterStep
            simp [domStepFun, hfst]
          rw [hfst] at hspec
          rcases hspec with ⟨hr₀_edge, hr₀_min⟩
          have hlp := hright_loop hir (Fintype.card Q) r₀ (Nat.sub_le _ _) hr₀_edge
          constructor
          · rintro ⟨r', hr'_edge, hr'_sub⟩
            have hr₀_le : (e r₀).val ≤ (e r').val := by
              by_contra hgt
              exact hr₀_min r' (by omega) hr'_edge
            exact SimRun.head (by simp [jR]; omega) hstep0 (hlp.1 ⟨r', hr₀_le, hr'_edge, hr'_sub⟩)
          · intro hnone
            have hrun := hlp.2 (fun r' _ he' => hnone r' he')
            exact SimRun.head (by simp [jR]; omega) hstep0
              (by simpa [atFinishCfg, hi_ne_r] using hrun)
      -- Helper: from `dfsGoRight s p q` at `i`, finish right subtree (or immediately at `⊲`).
      have hgoR :
          ((∃ (hir : i.val ≤ w.length) (r : Q),
              IsPreEdge M r (rawSymAt w ⟨i.val + 1, by omega⟩) Dir.left q ∧
              InSubtree (preNext M w) (initNode M w) (r, ⟨i.val + 1, by omega⟩)) →
            SimRun M e w ⟨.dfsGoRight s p q, ⟨i.val, by omega⟩⟩
              ⟨.rollback s p M.start, ⟨1, by omega⟩⟩) ∧
          ((∀ (hir : i.val ≤ w.length) (r : Q),
              IsPreEdge M r (rawSymAt w ⟨i.val + 1, by omega⟩) Dir.left q →
              ¬ InSubtree (preNext M w) (initNode M w) (r, ⟨i.val + 1, by omega⟩)) →
            SimRun M e w ⟨.dfsGoRight s p q, ⟨i.val, by omega⟩⟩ (atFinishCfg w s p (q, i))) := by
        by_cases hir : i.val ≤ w.length
        · have hi_not_rend : rawSymAt w i ≠ .rend :=
            fun h => by have := (rawSymAt_eq_rend_iff w i).mp h; omega
          have hfun : domStepFun M e (.dfsGoRight s p q) (rawSymAt w i) =
              some (.dfsSeekRight s p q, Dir.right) := by
            unfold domStepFun; dsimp only
            cases hs : rawSymAt w i with
            | rend => exact False.elim (hi_not_rend hs)
            | lend => rfl
            | sym _ => rfl
          have hs := domStep_of_fun M e w (.dfsGoRight s p q) (.dfsSeekRight s p q) i
            Dir.right hfun (by simp)
          have hsr := hseekR hir
          exact ⟨fun ⟨_, r, hr_e, hr_s⟩ =>
              SimRun.head (by simp; omega) (by simpa using hs) (hsr.1 ⟨r, hr_e, hr_s⟩),
            fun hnone =>
              SimRun.head (by simp; omega) (by simpa using hs) (hsr.2 (hnone hir))⟩
        · have hi_r : i.val = w.length + 1 := by omega
          exact ⟨fun ⟨hbad, _⟩ => False.elim (hir hbad),
            fun _ => by
              simpa [atFinishCfg, hi_r] using
                (SimRun.refl (M := M) (e := e) (w := w)
                  ⟨.dfsGoRight s p q, ⟨w.length + 1, by omega⟩⟩)⟩
      -- Assemble `enterCfg w s p (q, i)` from left + right parts!
      by_cases h0 : i.val = 0
      · -- At `i = 0`, `enterCfg` starts directly at `dfsSeekRight` on cell `1`.
        have hent : enterCfg w s p (q, i) = ⟨.dfsSeekRight s p q, ⟨1, by omega⟩⟩ := by
          simp [enterCfg, h0]
        rw [hent]
        have hsr := hseekR (by omega : i.val ≤ w.length)
        constructor
        · intro hsub
          rcases hsub_split.mp hsub with ⟨hbad, _⟩ | ⟨_, r, hr_e, hr_s⟩
          · omega
          · simpa [h0] using hsr.1 ⟨r, by simpa [h0] using hr_e, by simpa [h0] using hr_s⟩
        · intro hnot
          have hnoR : ∀ r, IsPreEdge M r (rawSymAt w ⟨i.val + 1, by omega⟩) Dir.left q →
              ¬ InSubtree (preNext M w) (initNode M w) (r, ⟨i.val + 1, by omega⟩) :=
            fun r hr_e hr_s => hnot (hsub_split.mpr (Or.inr ⟨by omega, r, hr_e, hr_s⟩))
          simpa [h0] using hsr.2 hnoR
      · -- At `1 ≤ i.val`, `enterCfg` starts at `dfsSeekLeft` on `jL = i - 1`.
        have hi1 : 1 ≤ i.val := by omega
        set jL : Fin (w.length + 2) := ⟨i.val - 1, by omega⟩
        have hent : enterCfg w s p (q, i) = ⟨.dfsSeekLeft s p q, ⟨jL.val, by omega⟩⟩ := by
          simp [enterCfg, h0, jL]
        rw [hent]
        have hnot_init_check : ¬ (q = M.start ∧ rawSymAt w jL = .lend) := by
          rintro ⟨rfl, hlend⟩
          have hj0 : jL.val = 0 := (rawSymAt_eq_lend_iff w jL).mp hlend
          have hi1' : i = ⟨1, by omega⟩ := Fin.ext (by simp [jL] at hj0 ⊢; omega)
          exact hinit (Prod.ext rfl hi1')
        have hspec := firstPredFrom_spec M e (rawSymAt w jL) Dir.right q
        cases hfst : firstPredFrom M e (rawSymAt w jL) Dir.right q with
        | none =>
          rw [hfst] at hspec
          have hfun : domStepFun M e (.dfsSeekLeft s p q) (rawSymAt w jL) =
              some (.dfsGoRight s p q, Dir.right) := by
            simp only [domStepFun]
            cases hdec : Classical.dec (q = M.start ∧ rawSymAt w jL = .lend) with
            | isTrue hbad => exact False.elim (hnot_init_check hbad)
            | isFalse _ => simp [hfst]
          have hs := domStep_of_fun M e w (.dfsSeekLeft s p q) (.dfsGoRight s p q) jL
            Dir.right hfun (by simp)
          have hpos : Dir.stepPos jL.val Dir.right = i.val := by simp [jL]; omega
          have hstep_go : (domToTwoWayDFA M e).Step w ⟨.dfsSeekLeft s p q, ⟨jL.val, by omega⟩⟩
              ⟨.dfsGoRight s p q, ⟨i.val, by omega⟩⟩ := by
            simpa [hpos] using hs
          constructor
          · intro hsub
            rcases hsub_split.mp hsub with ⟨_, r, hr_e, _⟩ | hR
            · exact False.elim (hspec r hr_e)
            · exact SimRun.head (by simp [jL]) hstep_go (hgoR.1 hR)
          · intro hnot
            exact SimRun.head (by simp [jL]) hstep_go
              (hgoR.2 (fun hir r hr_e hr_s => hnot (hsub_split.mpr (Or.inr ⟨hir, r, hr_e, hr_s⟩))))
        | some r₀ =>
          have hstep0 : (domToTwoWayDFA M e).Step w ⟨.dfsSeekLeft s p q, ⟨jL.val, by omega⟩⟩
              (enterCfg w s p (r₀, jL)) := by
            apply step_enterStep
            simp only [domStepFun]
            cases hdec : Classical.dec (q = M.start ∧ rawSymAt w jL = .lend) with
            | isTrue hbad => exact False.elim (hnot_init_check hbad)
            | isFalse _ => simp [hfst]
          rw [hfst] at hspec
          rcases hspec with ⟨hr₀_edge, hr₀_min⟩
          have hlp := hleft_loop hi1 (Fintype.card Q) r₀ (Nat.sub_le _ _) hr₀_edge
          constructor
          · intro hsub
            rcases hsub_split.mp hsub with ⟨_, r', hr'_e, hr'_s⟩ | hR
            · have hr₀_le : (e r₀).val ≤ (e r').val := by
                by_contra hgt
                exact hr₀_min r' (by omega) hr'_e
              exact SimRun.head (by simp [jL]) hstep0
                (hlp.1 ⟨r', hr₀_le, hr'_e, hr'_s⟩)
            · by_cases hL : ∃ r', (e r₀).val ≤ (e r').val ∧
                  IsPreEdge M r' (rawSymAt w jL) Dir.right q ∧
                  InSubtree (preNext M w) (initNode M w) (r', jL)
              · exact SimRun.head (by simp [jL]) hstep0 (hlp.1 hL)
              · push Not at hL
                exact SimRun.head (by simp [jL]) hstep0
                  (simRun_trans (hlp.2 hL) (hgoR.1 hR))
          · intro hnot
            have hnoL : ∀ r', (e r₀).val ≤ (e r').val →
                IsPreEdge M r' (rawSymAt w jL) Dir.right q →
                ¬ InSubtree (preNext M w) (initNode M w) (r', jL) :=
              fun r' _ he' hs' => hnot (hsub_split.mpr (Or.inl ⟨hi1, r', he', hs'⟩))
            have hnoR : ∀ (hir : i.val ≤ w.length) (r : Q),
                IsPreEdge M r (rawSymAt w ⟨i.val + 1, by omega⟩) Dir.left q →
                ¬ InSubtree (preNext M w) (initNode M w) (r, ⟨i.val + 1, by omega⟩) :=
              fun hir r he' hs' => hnot (hsub_split.mpr (Or.inr ⟨hir, r, he', hs'⟩))
            exact SimRun.head (by simp [jL]) hstep0
              (simRun_trans (hlp.2 hnoL) (hgoR.2 hnoR))

/-- Deterministic forward rollback along any pre-marking `FunPath` from `u` to `v`. -/
lemma rollback_along_funPath {Q α : Type*} [Fintype Q]
    {M : OneLimitedAutomaton Q α (MarkedSym α)} (hdet : M.IsDeterministic)
    (e : Q ≃ Fin (Fintype.card Q)) (w : List α) (s p : Q) :
    ∀ {k : ℕ} {u v : PreNode Q w},
      FunPath (preNext M w) k u v →
      SimRun M e w
        ⟨.rollback s p u.1, ⟨u.2.val, by omega⟩⟩
        ⟨.rollback s p v.1, ⟨v.2.val, by omega⟩⟩ := by
  intro k u v h
  induction h with
  | zero x => exact SimRun.refl _
  | @succ m a b z hab _ ih =>
    rw [preNext_eq_some_iff hdet] at hab
    rcases hab with ⟨d, hedge, hpos⟩
    rw [isPreEdge_iff] at hedge
    rcases hedge with ⟨hnot_mk, ⟨γ, htr⟩, hnl, hnr⟩
    have hdet_a : detStep M a.1 (liftTapeSym (rawSymAt w a.2)) = some (b.1, γ, d) :=
      (detStep_eq_some_iff hdet _ _ _).mpr htr
    have hfun : domStepFun M e (.rollback s p a.1) (rawSymAt w a.2) =
        some (.rollback s p b.1, d) := by
      unfold domStepFun; dsimp only
      cases hs : rawSymAt w a.2 with
      | sym x =>
        rw [hs, liftTapeSym_sym] at hnot_mk hdet_a
        dsimp only
        cases hdec : Classical.dec (IsMarkingTrans M a.1 (.sym (.unmarked x))) with
        | isTrue hm => exact False.elim (hnot_mk hm)
        | isFalse _ => simp [hdet_a]
      | lend =>
        rw [hs, liftTapeSym_lend] at hdet_a
        rw [hs] at hnl
        dsimp only
        cases d with
        | left => exact False.elim (hnl ⟨rfl, rfl⟩)
        | right => simp [hdet_a]
      | rend =>
        rw [hs, liftTapeSym_rend] at hdet_a
        rw [hs] at hnr
        dsimp only
        cases d with
        | right => exact False.elim (hnr ⟨rfl, rfl⟩)
        | left => simp [hdet_a]
    have hstep := domStep_of_fun M e w (.rollback s p a.1) (.rollback s p b.1) a.2 d hfun
      (fun ⟨h0, hd⟩ => hnl ⟨(rawSymAt_eq_lend_iff w a.2).mpr h0, hd⟩)
    exact SimRun.head (by simp; omega) (by simpa [← hpos] using hstep) ih

/-! ### Semantic Transition Equations for `afterStep` and `domStepFun` -/

/-- `afterStep` returns `none` when `detStep` is `none`. -/
lemma afterStep_of_none {Q α : Type*} (M : OneLimitedAutomaton Q α (MarkedSym α))
    (s p : Q) (sym : TapeSym α) (ms : TapeSym (MarkedSym α)) (h : detStep M p ms = none) :
    afterStep M s p sym ms = none := by
  simp [afterStep, h]

/-- `afterStep` returns `none` when attempting to move left off `.lend`. -/
lemma afterStep_lend_left {Q α : Type*} (M : OneLimitedAutomaton Q α (MarkedSym α))
    (s p p' : Q) (γ : MarkedSym α) (ms : TapeSym (MarkedSym α))
    (h : detStep M p ms = some (p', γ, Dir.left)) :
    afterStep M s p .lend ms = none := by
  simp [afterStep, h]

/-- `afterStep` returns `some (.afterMarking s p', d)` for non-halting moves. -/
lemma afterStep_nonhalting {Q α : Type*} (M : OneLimitedAutomaton Q α (MarkedSym α))
    (s p p' : Q) (γ : MarkedSym α) (d : Dir) (sym : TapeSym α) (ms : TapeSym (MarkedSym α))
    (h : detStep M p ms = some (p', γ, d))
    (hnl : ¬ (sym = .lend ∧ d = Dir.left)) (hnr : ¬ (sym = .rend ∧ d = Dir.right)) :
    afterStep M s p sym ms = some (.afterMarking s p', d) := by
  unfold afterStep; rw [h]
  cases sym <;> cases d <;> simp_all

/-- `afterStep` moving right off `.rend` accepts iff `p' ∈ M.accept`. -/
lemma afterStep_rend_right {Q α : Type*} (M : OneLimitedAutomaton Q α (MarkedSym α))
    (s p p' : Q) (γ : MarkedSym α) (ms : TapeSym (MarkedSym α))
    (h : detStep M p ms = some (p', γ, Dir.right)) :
    (p' ∈ M.accept → afterStep M s p .rend ms = some (.accept, Dir.right)) ∧
    (p' ∉ M.accept → afterStep M s p .rend ms = none) := by
  unfold afterStep; rw [h]; dsimp only
  cases hdec : Classical.dec (p' ∈ M.accept) with
  | isTrue ha => exact ⟨fun _ => rfl, fun hn => False.elim (hn ha)⟩
  | isFalse hn => exact ⟨fun ha => False.elim (hn ha), fun _ => rfl⟩

/-- `domStepFun` in `beforeMarking` when `detStep` is `none`. -/
lemma domStepFun_beforeMarking_none {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (p : Q) (sym : TapeSym α) (h : detStep M p (liftTapeSym sym) = none) :
    domStepFun M e (.beforeMarking p) sym = none := by
  simp [domStepFun, h]

/-- `domStepFun` in `beforeMarking` moving left off `.lend` returns `none`. -/
lemma domStepFun_beforeMarking_lend_left {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (p p' : Q) (γ : MarkedSym α) (h : detStep M p .lend = some (p', γ, Dir.left)) :
    domStepFun M e (.beforeMarking p) .lend = none := by
  simp [domStepFun, h]

/-- `domStepFun` in `beforeMarking` on a non-halting move enters `afterMarking` iff marking. -/
lemma domStepFun_beforeMarking_nonhalting {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (p p' : Q) (γ : MarkedSym α) (d : Dir) (sym : TapeSym α)
    (h : detStep M p (liftTapeSym sym) = some (p', γ, d))
    (hnl : ¬ (sym = .lend ∧ d = Dir.left)) (hnr : ¬ (sym = .rend ∧ d = Dir.right)) :
    (IsMarkingTrans M p (liftTapeSym sym) →
      domStepFun M e (.beforeMarking p) sym = some (.afterMarking p p', d)) ∧
    (¬ IsMarkingTrans M p (liftTapeSym sym) →
      domStepFun M e (.beforeMarking p) sym = some (.beforeMarking p', d)) := by
  unfold domStepFun; dsimp only; rw [h]; dsimp only
  cases sym with
  | lend =>
    cases d with
    | left => exact False.elim (hnl ⟨rfl, rfl⟩)
    | right =>
      dsimp only
      cases hdec : Classical.dec (IsMarkingTrans M p (liftTapeSym (.lend : TapeSym α))) with
      | isTrue hm => exact ⟨fun _ => rfl, fun hn => False.elim (hn hm)⟩
      | isFalse hn => exact ⟨fun hm => False.elim (hn hm), fun _ => rfl⟩
  | sym a =>
    cases d with
    | left =>
      dsimp only
      cases hdec : Classical.dec (IsMarkingTrans M p (liftTapeSym (.sym a))) with
      | isTrue hm => exact ⟨fun _ => rfl, fun hn => False.elim (hn hm)⟩
      | isFalse hn => exact ⟨fun hm => False.elim (hn hm), fun _ => rfl⟩
    | right =>
      dsimp only
      cases hdec : Classical.dec (IsMarkingTrans M p (liftTapeSym (.sym a))) with
      | isTrue hm => exact ⟨fun _ => rfl, fun hn => False.elim (hn hm)⟩
      | isFalse hn => exact ⟨fun hm => False.elim (hn hm), fun _ => rfl⟩
  | rend =>
    cases d with
    | left =>
      dsimp only
      cases hdec : Classical.dec (IsMarkingTrans M p (liftTapeSym (.rend : TapeSym α))) with
      | isTrue hm => exact ⟨fun _ => rfl, fun hn => False.elim (hn hm)⟩
      | isFalse hn => exact ⟨fun hm => False.elim (hn hm), fun _ => rfl⟩
    | right => exact False.elim (hnr ⟨rfl, rfl⟩)

/-- `domStepFun` in `beforeMarking` moving right off `.rend` accepts iff `p' ∈ M.accept`. -/
lemma domStepFun_beforeMarking_rend_right {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (p p' : Q) (γ : MarkedSym α) (h : detStep M p .rend = some (p', γ, Dir.right)) :
    (p' ∈ M.accept → domStepFun M e (.beforeMarking p) .rend = some (.accept, Dir.right)) ∧
    (p' ∉ M.accept → domStepFun M e (.beforeMarking p) .rend = none) := by
  have h' : detStep M p (liftTapeSym (.rend : TapeSym α)) = some (p', γ, Dir.right) := by
    rw [liftTapeSym_rend]; exact h
  unfold domStepFun; dsimp only; rw [h']; dsimp only
  cases hdec : Classical.dec (p' ∈ M.accept) with
  | isTrue ha => exact ⟨fun _ => rfl, fun hn => False.elim (hn ha)⟩
  | isFalse hn => exact ⟨fun ha => False.elim (hn ha), fun _ => rfl⟩

/-- `domStepFun` in `afterMarking` on `.lend` delegates to `afterStep`. -/
lemma domStepFun_afterMarking_lend {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q)) (s p : Q) :
    domStepFun M e (.afterMarking s p) .lend = afterStep M s p .lend .lend := by rfl

/-- `domStepFun` in `afterMarking` on `.rend` delegates to `afterStep`. -/
lemma domStepFun_afterMarking_rend {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q)) (s p : Q) :
    domStepFun M e (.afterMarking s p) .rend = afterStep M s p .rend .rend := by rfl

/-- `domStepFun` in `afterMarking` on `.sym a` launches DFS if marking, else calls `afterStep`. -/
lemma domStepFun_afterMarking_sym {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (s p : Q) (a : α) :
    (IsMarkingTrans M s (.sym (.unmarked a)) →
      domStepFun M e (.afterMarking s p) (.sym a) = some (enterStep s p s (.sym a))) ∧
    (¬ IsMarkingTrans M s (.sym (.unmarked a)) →
      domStepFun M e (.afterMarking s p) (.sym a) =
        afterStep M s p (.sym a) (.sym (.unmarked a))) := by
  unfold domStepFun; dsimp only
  cases hdec : Classical.dec (IsMarkingTrans M s (.sym (.unmarked a))) with
  | isTrue hm => exact ⟨fun _ => rfl, fun hn => False.elim (hn hm)⟩
  | isFalse hn => exact ⟨fun hm => False.elim (hn hm), fun _ => rfl⟩

/-- `domStepFun` in `dfsFinish` at root `s` on a marking symbol calls unmarked `afterStep`. -/
lemma domStepFun_dfsFinish_root {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (s p : Q) (a : α) (hm : IsMarkingTrans M s (.sym (.unmarked a))) :
    domStepFun M e (.dfsFinish s p s) (.sym a) =
      afterStep M s p (.sym a) (.sym (.unmarked a)) := by
  unfold domStepFun backtrackStep; dsimp only
  cases hdec : Classical.dec (s = s ∧ IsMarkingTrans M s (liftTapeSym (.sym a))) with
  | isTrue _ => dsimp only; rw [liftTapeSym_sym]
  | isFalse hn => exact False.elim (hn ⟨rfl, by rw [liftTapeSym_sym]; exact hm⟩)

/-- `domStepFun` in `rollback` at root `s` on a marking symbol calls marked `afterStep`. -/
lemma domStepFun_rollback_root {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (s p : Q) (a : α) (hm : IsMarkingTrans M s (.sym (.unmarked a))) :
    domStepFun M e (.rollback s p s) (.sym a) =
      afterStep M s p (.sym a) (.sym (.marked a)) := by
  unfold domStepFun; dsimp only
  cases hdec : Classical.dec (IsMarkingTrans M s (.sym (.unmarked a))) with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn hm)

end SimAutomaton

end Papers.arxiv_2309_02763
