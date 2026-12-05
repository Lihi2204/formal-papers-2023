module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, "State-deterministic Finite
   Automata with Translucent Letters and Finite Automata with Nondeterministically Translucent
   Letters", arXiv:2309.02759, https://arxiv.org/abs/2309.02759, DOI:
   https://doi.org/10.4204/EPTCS.386.14. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02759.StateDeterministicExamples
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Count

/-!
# Figure 1: A Rational Trace Language Accepted by a DFAwntl but Not by Any DFAwtl

This module formalizes Figure 1 (`figure:Hier`, `main.tex:559-566`) from Benedek Nagy,
*"State-deterministic Finite Automata with Translucent Letters and Finite Automata with
Nondeterministically Translucent Letters"* (`arXiv:2309.02759`, `main.tex`).

## Main definitions

* `Papers.arxiv_2309_02759.fig1Lang`: the rational trace language
  `{w ∈ {a, b}^* | |w|_a = |w|_b ∨ 2|w|_a = |w|_b}`.
* `Papers.arxiv_2309_02759.Fig1State`, `fig1Automaton`: an explicit 14-state DFAwntl accepting
  `fig1Lang`.

## Main results

* `Papers.arxiv_2309_02759.fig1Automaton_language` and `fig1Lang_isDFAwntlLanguage`:
  `fig1Lang` is accepted by a DFAwntl (`main.tex:560-566`).
* `Papers.arxiv_2309_02759.fig1Lang_not_isDFAwtlLanguage`: `fig1Lang` is not accepted by any
  DFAwtl (`main.tex:559-560`).
-/

public section

namespace Papers.arxiv_2309_02759

section Figure1

/-- The rational trace language `{w ∈ {a, b}^* | |w|_a = |w|_b ∨ 2|w|_a = |w|_b}`
(Figure 1, `main.tex:559-566`). -/
def fig1Lang : Language Letter2 :=
  { w | w.count .a = w.count .b ∨ 2 * w.count .a = w.count .b }

/-- Membership characterization of `fig1Lang`. -/
theorem mem_fig1Lang_iff {w : List Letter2} :
    w ∈ fig1Lang ↔ w.count .a = w.count .b ∨ 2 * w.count .a = w.count .b :=
  Iff.rfl

/-- Control states of the 14-state DFAwntl accepting `fig1Lang` (Figure 1, `main.tex:565`). -/
inductive Fig1State : Type
  /-- Initial accepting state `q₀`. -/
  | q0
  /-- Nondeterministic branching state entered after reading `a` from `q₀`. -/
  | qa
  /-- Nondeterministic branching state entered after reading `b` from `q₀`. -/
  | qb
  /-- 1:1 balanced accepting state (`|w|_a = |w|_b`). -/
  | s0
  /-- 1:1 state needing one `b` (`|w|_a + 1 = |w|_b`). -/
  | sa
  /-- 1:1 state needing one `a` (`|w|_a = |w|_b + 1`). -/
  | sb
  /-- 1:1 state needing two `b`'s (`|w|_a + 2 = |w|_b`). -/
  | sa2
  /-- Accepting bridge state (`w = [] ∨ 2|w|_a + 1 = |w|_b`). -/
  | tstar
  /-- 1:2 state needing one `a` (`2|w|_a = |w|_b + 2`). -/
  | ta
  /-- 1:2 balanced accepting state (`2|w|_a = |w|_b`). -/
  | t0
  /-- 1:2 state needing three `b`'s (`2|w|_a + 3 = |w|_b`). -/
  | tb3
  /-- 1:2 state needing two `b`'s (`2|w|_a + 2 = |w|_b`). -/
  | tb2
  /-- 1:2 state needing one `b` (`2|w|_a + 1 = |w|_b`). -/
  | tb1
  /-- 1:2 state needing one `a` and one `b` (`2|w|_a = |w|_b + 1`). -/
  | tab
  deriving DecidableEq, Repr

instance : Fintype Fig1State where
  elems := {.q0, .qa, .qb, .s0, .sa, .sb, .sa2, .tstar, .ta, .t0, .tb3, .tb2, .tb1, .tab}
  complete s := by cases s <;> simp

/-- Explicit 14-state DFAwntl accepting `fig1Lang`
(`{w ∈ {a, b}^* | |w|_a = |w|_b ∨ 2|w|_a = |w|_b}`, Figure 1, `main.tex:560-566`). -/
def fig1Automaton : FAwntl Fig1State Letter2 where
  tau s := match s with
    | .q0 | .s0 | .tstar | .t0 => ∅
    | .qa | .qb => {.a, .b}
    | .sa | .sa2 | .tb3 | .tb2 | .tb1 => {.a}
    | .sb | .ta | .tab => {.b}
  initial := {.q0}
  accept := {.q0, .s0, .tstar, .t0}
  delta s x := match s, x with
    | .q0, .a => {.qa}
    | .q0, .b => {.qb}
    | .qa, .a => {.sa2}
    | .qa, .b => {.tstar}
    | .qb, .a => {.s0}
    | .qb, .b => {.ta}
    | .s0, .a => {.sa}
    | .s0, .b => {.sb}
    | .sa, .b => {.s0}
    | .sb, .a => {.s0}
    | .sa2, .b => {.sa}
    | .tstar, .b => {.t0}
    | .tstar, .a => {.tb3}
    | .ta, .a => {.t0}
    | .t0, .a => {.tb2}
    | .t0, .b => {.tab}
    | .tb3, .b => {.tb2}
    | .tb2, .b => {.tb1}
    | .tb1, .b => {.t0}
    | .tab, .a => {.tb1}
    | _, _ => ∅

/-- `fig1Automaton` is a DFAwntl. -/
theorem fig1Automaton_isDFAwntl : fig1Automaton.IsDFAwntl := by
  rw [FAwntl.isDFAwntl_iff, FAwntl.isDeterministic_iff]
  refine ⟨⟨.q0, Set.mem_singleton _, fun _ h ↦ h⟩, ?_⟩
  intro s x p₁ hp₁ p₂ hp₂
  cases s <;> cases x <;> simp [fig1Automaton] at hp₁ hp₂
  all_goals exact hp₁.trans hp₂.symm

/-- On any state where `tau` and `delta` are disjoint, a single step in `fig1Automaton` is
deterministic and preserves acceptance. -/
private lemma fig1_step_iff {s s' : Fig1State} {w w' : List Letter2}
    (hd : ∀ x, x ∈ fig1Automaton.tau s → fig1Automaton.delta s x = ∅)
    (hs : fig1Automaton.Step (s, w) (s', w')) :
    fig1Automaton.AcceptsFrom s w ↔ fig1Automaton.AcceptsFrom s' w' := by
  have hdet := (FAwntl.isDeterministic_iff.mp (FAwntl.isDFAwntl_iff.mp fig1Automaton_isDFAwntl)).2
  constructor
  · intro hacc
    rcases FAwntl.step_iff.mp hs with ⟨u, v, x, hu, hδ, hw, hw'⟩
    dsimp only at hw hw'
    have hx : x ∉ fig1Automaton.tau s := fun hx' ↦ by
      rw [hd x hx'] at hδ; exact hδ
    obtain ⟨s₁, w₁, hs₁, hacc₁⟩ :=
      (FAwntl.acceptsFrom_iff_exists_step ⟨x, by simp [hw], hx⟩).mp hacc
    rcases FAwntl.step_iff.mp hs₁ with ⟨u₁, v₁, x₁, hu₁, hδ₁, hw₁, hw₁'⟩
    dsimp only at hw₁ hw₁'
    have hx₁ : x₁ ∉ fig1Automaton.tau s := fun hx' ↦ by
      rw [hd x₁ hx'] at hδ₁; exact hδ₁
    rcases FAwntl.split_first_not_mem_unique hu hx hu₁ hx₁ (hw.symm.trans hw₁) with
      ⟨rfl, rfl, rfl⟩
    have hs_eq : s' = s₁ := hdet s x hδ hδ₁
    subst hs_eq
    rw [hw', ← hw₁']
    exact hacc₁
  · exact FAwntl.AcceptsFrom.of_step hs

/-- On any disjoint state, if all remaining letters are translucent, acceptance reduces to
`s ∈ accept`. -/
private lemma fig1_all_tau_iff {s : Fig1State} {w : List Letter2}
    (hd : ∀ x, x ∈ fig1Automaton.tau s → fig1Automaton.delta s x = ∅)
    (hw : ∀ x ∈ w, x ∈ fig1Automaton.tau s) :
    fig1Automaton.AcceptsFrom s w ↔ s ∈ fig1Automaton.accept := by
  constructor
  · intro hacc
    rcases FAwntl.acceptsFrom_iff.mp hacc with ⟨c, hsteps, hc⟩
    rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨_, hstep, -⟩
    · exact (FAwntl.isAcceptingConfig_iff.mp hc).1
    · rcases FAwntl.step_iff.mp hstep with ⟨u, v, x, -, hδ, h1, -⟩
      dsimp only at h1
      have hx : x ∈ fig1Automaton.tau s := hw x (by simp [h1])
      rw [hd x hx] at hδ
      exact False.elim hδ
  · intro hs
    exact FAwntl.acceptsFrom_of_isAcceptingConfig hs hw

private lemma count2_cons_a_a (v : List Letter2) : (Letter2.a :: v).count .a = v.count .a + 1 :=
  List.count_cons_self

private lemma count2_cons_a_b (v : List Letter2) : (Letter2.a :: v).count .b = v.count .b := by
  simp

private lemma count2_cons_b_a (v : List Letter2) : (Letter2.b :: v).count .a = v.count .a := by
  simp

private lemma count2_cons_b_b (v : List Letter2) : (Letter2.b :: v).count .b = v.count .b + 1 :=
  List.count_cons_self

/-- Exact characterization of the 1:1 subautomaton (`s0, sa, sb, sa2`). -/
private lemma fig1_s_acceptsFrom_iff :
    ∀ (n : ℕ) (w : List Letter2), w.length = n →
      (fig1Automaton.AcceptsFrom .s0 w ↔ w.count .a = w.count .b) ∧
      (fig1Automaton.AcceptsFrom .sa w ↔ w.count .a + 1 = w.count .b) ∧
      (fig1Automaton.AcceptsFrom .sb w ↔ w.count .a = w.count .b + 1) ∧
      (fig1Automaton.AcceptsFrom .sa2 w ↔ w.count .a + 2 = w.count .b) := by
  have hd_s0 : ∀ x, x ∈ fig1Automaton.tau .s0 → fig1Automaton.delta .s0 x = ∅ := by
    intro x hx; cases hx
  have hd_sa : ∀ x, x ∈ fig1Automaton.tau .sa → fig1Automaton.delta .sa x = ∅ := by
    intro x hx; cases x <;> simp [fig1Automaton] at hx ⊢
  have hd_sb : ∀ x, x ∈ fig1Automaton.tau .sb → fig1Automaton.delta .sb x = ∅ := by
    intro x hx; cases x <;> simp [fig1Automaton] at hx ⊢
  have hd_sa2 : ∀ x, x ∈ fig1Automaton.tau .sa2 → fig1Automaton.delta .sa2 x = ∅ := by
    intro x hx; cases x <;> simp [fig1Automaton] at hx ⊢
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen
    have hs0 : fig1Automaton.AcceptsFrom .s0 w ↔ w.count .a = w.count .b := by
      cases w with
      | nil => simp [FAwntl.acceptsFrom_nil_iff, fig1Automaton]
      | cons x v =>
        cases x with
        | a =>
          have hs : fig1Automaton.Step (.s0, .a :: v) (.sa, v) :=
            FAwntl.step_iff.mpr ⟨[], v, .a, by simp, Set.mem_singleton _, rfl, rfl⟩
          rw [fig1_step_iff hd_s0 hs, (ih v.length (by simp [← hlen]) v rfl).2.1,
            count2_cons_a_a, count2_cons_a_b]
        | b =>
          have hs : fig1Automaton.Step (.s0, .b :: v) (.sb, v) :=
            FAwntl.step_iff.mpr ⟨[], v, .b, by simp, Set.mem_singleton _, rfl, rfl⟩
          rw [fig1_step_iff hd_s0 hs, (ih v.length (by simp [← hlen]) v rfl).2.2.1,
            count2_cons_b_a, count2_cons_b_b]
    have hsa : fig1Automaton.AcceptsFrom .sa w ↔ w.count .a + 1 = w.count .b := by
      by_cases hb : Letter2.b ∈ w
      · obtain ⟨u, v, rfl, hu⟩ := split_first_mem Letter2.b hb
        have hs : fig1Automaton.Step (.sa, u ++ .b :: v) (.s0, u ++ v) :=
          FAwntl.step_iff.mpr ⟨u, v, .b,
            fun y hy ↦ by cases y with | b => exact absurd rfl (hu .b hy) | a => rfl,
            Set.mem_singleton _, rfl, rfl⟩
        rw [fig1_step_iff hd_sa hs, (ih (u ++ v).length (by simp [← hlen]) (u ++ v) rfl).1]
        simp only [List.count_append, count2_cons_b_a, count2_cons_b_b]
        omega
      · have htau : ∀ y ∈ w, y ∈ fig1Automaton.tau .sa := fun y hy ↦ by
          cases y with | b => exact absurd hy hb | a => rfl
        rw [fig1_all_tau_iff hd_sa htau]
        have hb0 : w.count .b = 0 := List.count_eq_zero.mpr hb
        simp [fig1Automaton, hb0]
    have hsb : fig1Automaton.AcceptsFrom .sb w ↔ w.count .a = w.count .b + 1 := by
      by_cases ha : Letter2.a ∈ w
      · obtain ⟨u, v, rfl, hu⟩ := split_first_mem Letter2.a ha
        have hs : fig1Automaton.Step (.sb, u ++ .a :: v) (.s0, u ++ v) :=
          FAwntl.step_iff.mpr ⟨u, v, .a,
            fun y hy ↦ by cases y with | a => exact absurd rfl (hu .a hy) | b => rfl,
            Set.mem_singleton _, rfl, rfl⟩
        rw [fig1_step_iff hd_sb hs, (ih (u ++ v).length (by simp [← hlen]) (u ++ v) rfl).1]
        simp only [List.count_append, count2_cons_a_a, count2_cons_a_b]
        omega
      · have htau : ∀ y ∈ w, y ∈ fig1Automaton.tau .sb := fun y hy ↦ by
          cases y with | a => exact absurd hy ha | b => rfl
        rw [fig1_all_tau_iff hd_sb htau]
        have ha0 : w.count .a = 0 := List.count_eq_zero.mpr ha
        simp [fig1Automaton, ha0]
    have hsa2 : fig1Automaton.AcceptsFrom .sa2 w ↔ w.count .a + 2 = w.count .b := by
      by_cases hb : Letter2.b ∈ w
      · obtain ⟨u, v, rfl, hu⟩ := split_first_mem Letter2.b hb
        have hs : fig1Automaton.Step (.sa2, u ++ .b :: v) (.sa, u ++ v) :=
          FAwntl.step_iff.mpr ⟨u, v, .b,
            fun y hy ↦ by cases y with | b => exact absurd rfl (hu .b hy) | a => rfl,
            Set.mem_singleton _, rfl, rfl⟩
        rw [fig1_step_iff hd_sa2 hs,
          (ih (u ++ v).length (by simp [← hlen]) (u ++ v) rfl).2.1]
        simp only [List.count_append, count2_cons_b_a, count2_cons_b_b]
        omega
      · have htau : ∀ y ∈ w, y ∈ fig1Automaton.tau .sa2 := fun y hy ↦ by
          cases y with | b => exact absurd hy hb | a => rfl
        rw [fig1_all_tau_iff hd_sa2 htau]
        have hb0 : w.count .b = 0 := List.count_eq_zero.mpr hb
        simp [fig1Automaton, hb0]
    exact ⟨hs0, hsa, hsb, hsa2⟩

/-- Exact characterization of the 1:2 subautomaton (`t0, tb1, tb2, tb3, tab, ta, tstar`). -/
private lemma fig1_t_acceptsFrom_iff :
    ∀ (n : ℕ) (w : List Letter2), w.length = n →
      (fig1Automaton.AcceptsFrom .t0 w ↔ 2 * w.count .a = w.count .b) ∧
      (fig1Automaton.AcceptsFrom .tb1 w ↔ 2 * w.count .a + 1 = w.count .b) ∧
      (fig1Automaton.AcceptsFrom .tb2 w ↔ 2 * w.count .a + 2 = w.count .b) ∧
      (fig1Automaton.AcceptsFrom .tb3 w ↔ 2 * w.count .a + 3 = w.count .b) ∧
      (fig1Automaton.AcceptsFrom .tab w ↔ 2 * w.count .a = w.count .b + 1) ∧
      (fig1Automaton.AcceptsFrom .ta w ↔ 2 * w.count .a = w.count .b + 2) ∧
      (fig1Automaton.AcceptsFrom .tstar w ↔ w = [] ∨ 2 * w.count .a + 1 = w.count .b) := by
  have hd_t0 : ∀ x, x ∈ fig1Automaton.tau .t0 → fig1Automaton.delta .t0 x = ∅ := by
    intro x hx; cases hx
  have hd_tb1 : ∀ x, x ∈ fig1Automaton.tau .tb1 → fig1Automaton.delta .tb1 x = ∅ := by
    intro x hx; cases x <;> simp [fig1Automaton] at hx ⊢
  have hd_tb2 : ∀ x, x ∈ fig1Automaton.tau .tb2 → fig1Automaton.delta .tb2 x = ∅ := by
    intro x hx; cases x <;> simp [fig1Automaton] at hx ⊢
  have hd_tb3 : ∀ x, x ∈ fig1Automaton.tau .tb3 → fig1Automaton.delta .tb3 x = ∅ := by
    intro x hx; cases x <;> simp [fig1Automaton] at hx ⊢
  have hd_tab : ∀ x, x ∈ fig1Automaton.tau .tab → fig1Automaton.delta .tab x = ∅ := by
    intro x hx; cases x <;> simp [fig1Automaton] at hx ⊢
  have hd_ta : ∀ x, x ∈ fig1Automaton.tau .ta → fig1Automaton.delta .ta x = ∅ := by
    intro x hx; cases x <;> simp [fig1Automaton] at hx ⊢
  have hd_tstar : ∀ x, x ∈ fig1Automaton.tau .tstar → fig1Automaton.delta .tstar x = ∅ := by
    intro x hx; cases hx
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen
    have ht0 : fig1Automaton.AcceptsFrom .t0 w ↔ 2 * w.count .a = w.count .b := by
      cases w with
      | nil => simp [FAwntl.acceptsFrom_nil_iff, fig1Automaton]
      | cons x v =>
        cases x with
        | a =>
          have hs : fig1Automaton.Step (.t0, .a :: v) (.tb2, v) :=
            FAwntl.step_iff.mpr ⟨[], v, .a, by simp, Set.mem_singleton _, rfl, rfl⟩
          rw [fig1_step_iff hd_t0 hs, (ih v.length (by simp [← hlen]) v rfl).2.2.1,
            count2_cons_a_a, count2_cons_a_b]
          omega
        | b =>
          have hs : fig1Automaton.Step (.t0, .b :: v) (.tab, v) :=
            FAwntl.step_iff.mpr ⟨[], v, .b, by simp, Set.mem_singleton _, rfl, rfl⟩
          rw [fig1_step_iff hd_t0 hs, (ih v.length (by simp [← hlen]) v rfl).2.2.2.2.1,
            count2_cons_b_a, count2_cons_b_b]
    have htb1 : fig1Automaton.AcceptsFrom .tb1 w ↔ 2 * w.count .a + 1 = w.count .b := by
      by_cases hb : Letter2.b ∈ w
      · obtain ⟨u, v, rfl, hu⟩ := split_first_mem Letter2.b hb
        have hs : fig1Automaton.Step (.tb1, u ++ .b :: v) (.t0, u ++ v) :=
          FAwntl.step_iff.mpr ⟨u, v, .b,
            fun y hy ↦ by cases y with | b => exact absurd rfl (hu .b hy) | a => rfl,
            Set.mem_singleton _, rfl, rfl⟩
        rw [fig1_step_iff hd_tb1 hs, (ih (u ++ v).length (by simp [← hlen]) (u ++ v) rfl).1]
        simp only [List.count_append, count2_cons_b_a, count2_cons_b_b]
        omega
      · have htau : ∀ y ∈ w, y ∈ fig1Automaton.tau .tb1 := fun y hy ↦ by
          cases y with | b => exact absurd hy hb | a => rfl
        rw [fig1_all_tau_iff hd_tb1 htau]
        have hb0 : w.count .b = 0 := List.count_eq_zero.mpr hb
        simp [fig1Automaton, hb0]
    have htb2 : fig1Automaton.AcceptsFrom .tb2 w ↔ 2 * w.count .a + 2 = w.count .b := by
      by_cases hb : Letter2.b ∈ w
      · obtain ⟨u, v, rfl, hu⟩ := split_first_mem Letter2.b hb
        have hs : fig1Automaton.Step (.tb2, u ++ .b :: v) (.tb1, u ++ v) :=
          FAwntl.step_iff.mpr ⟨u, v, .b,
            fun y hy ↦ by cases y with | b => exact absurd rfl (hu .b hy) | a => rfl,
            Set.mem_singleton _, rfl, rfl⟩
        rw [fig1_step_iff hd_tb2 hs,
          (ih (u ++ v).length (by simp [← hlen]) (u ++ v) rfl).2.1]
        simp only [List.count_append, count2_cons_b_a, count2_cons_b_b]
        omega
      · have htau : ∀ y ∈ w, y ∈ fig1Automaton.tau .tb2 := fun y hy ↦ by
          cases y with | b => exact absurd hy hb | a => rfl
        rw [fig1_all_tau_iff hd_tb2 htau]
        have hb0 : w.count .b = 0 := List.count_eq_zero.mpr hb
        simp [fig1Automaton, hb0]
    have htb3 : fig1Automaton.AcceptsFrom .tb3 w ↔ 2 * w.count .a + 3 = w.count .b := by
      by_cases hb : Letter2.b ∈ w
      · obtain ⟨u, v, rfl, hu⟩ := split_first_mem Letter2.b hb
        have hs : fig1Automaton.Step (.tb3, u ++ .b :: v) (.tb2, u ++ v) :=
          FAwntl.step_iff.mpr ⟨u, v, .b,
            fun y hy ↦ by cases y with | b => exact absurd rfl (hu .b hy) | a => rfl,
            Set.mem_singleton _, rfl, rfl⟩
        rw [fig1_step_iff hd_tb3 hs,
          (ih (u ++ v).length (by simp [← hlen]) (u ++ v) rfl).2.2.1]
        simp only [List.count_append, count2_cons_b_a, count2_cons_b_b]
        omega
      · have htau : ∀ y ∈ w, y ∈ fig1Automaton.tau .tb3 := fun y hy ↦ by
          cases y with | b => exact absurd hy hb | a => rfl
        rw [fig1_all_tau_iff hd_tb3 htau]
        have hb0 : w.count .b = 0 := List.count_eq_zero.mpr hb
        simp [fig1Automaton, hb0]
    have htab : fig1Automaton.AcceptsFrom .tab w ↔ 2 * w.count .a = w.count .b + 1 := by
      by_cases ha : Letter2.a ∈ w
      · obtain ⟨u, v, rfl, hu⟩ := split_first_mem Letter2.a ha
        have hs : fig1Automaton.Step (.tab, u ++ .a :: v) (.tb1, u ++ v) :=
          FAwntl.step_iff.mpr ⟨u, v, .a,
            fun y hy ↦ by cases y with | a => exact absurd rfl (hu .a hy) | b => rfl,
            Set.mem_singleton _, rfl, rfl⟩
        rw [fig1_step_iff hd_tab hs,
          (ih (u ++ v).length (by simp [← hlen]) (u ++ v) rfl).2.1]
        simp only [List.count_append, count2_cons_a_a, count2_cons_a_b]
        omega
      · have htau : ∀ y ∈ w, y ∈ fig1Automaton.tau .tab := fun y hy ↦ by
          cases y with | a => exact absurd hy ha | b => rfl
        rw [fig1_all_tau_iff hd_tab htau]
        have ha0 : w.count .a = 0 := List.count_eq_zero.mpr ha
        simp [fig1Automaton, ha0]
    have hta : fig1Automaton.AcceptsFrom .ta w ↔ 2 * w.count .a = w.count .b + 2 := by
      by_cases ha : Letter2.a ∈ w
      · obtain ⟨u, v, rfl, hu⟩ := split_first_mem Letter2.a ha
        have hs : fig1Automaton.Step (.ta, u ++ .a :: v) (.t0, u ++ v) :=
          FAwntl.step_iff.mpr ⟨u, v, .a,
            fun y hy ↦ by cases y with | a => exact absurd rfl (hu .a hy) | b => rfl,
            Set.mem_singleton _, rfl, rfl⟩
        rw [fig1_step_iff hd_ta hs, (ih (u ++ v).length (by simp [← hlen]) (u ++ v) rfl).1]
        simp only [List.count_append, count2_cons_a_a, count2_cons_a_b]
        omega
      · have htau : ∀ y ∈ w, y ∈ fig1Automaton.tau .ta := fun y hy ↦ by
          cases y with | a => exact absurd hy ha | b => rfl
        rw [fig1_all_tau_iff hd_ta htau]
        have ha0 : w.count .a = 0 := List.count_eq_zero.mpr ha
        simp [fig1Automaton, ha0]
    have htstar : fig1Automaton.AcceptsFrom .tstar w ↔
        w = [] ∨ 2 * w.count .a + 1 = w.count .b := by
      cases w with
      | nil => simp [FAwntl.acceptsFrom_nil_iff, fig1Automaton]
      | cons x v =>
        cases x with
        | b =>
          have hs : fig1Automaton.Step (.tstar, .b :: v) (.t0, v) :=
            FAwntl.step_iff.mpr ⟨[], v, .b, by simp, Set.mem_singleton _, rfl, rfl⟩
          rw [fig1_step_iff hd_tstar hs, (ih v.length (by simp [← hlen]) v rfl).1,
            count2_cons_b_a, count2_cons_b_b]
          simp only [List.cons_ne_nil, false_or]
          omega
        | a =>
          have hs : fig1Automaton.Step (.tstar, .a :: v) (.tb3, v) :=
            FAwntl.step_iff.mpr ⟨[], v, .a, by simp, Set.mem_singleton _, rfl, rfl⟩
          rw [fig1_step_iff hd_tstar hs, (ih v.length (by simp [← hlen]) v rfl).2.2.2.1,
            count2_cons_a_a, count2_cons_a_b]
          simp only [List.cons_ne_nil, false_or]
          omega
    exact ⟨ht0, htb1, htb2, htb3, htab, hta, htstar⟩

/-- Figure 1 (`main.tex:565`): `fig1Automaton` accepts precisely
`{w ∈ {a, b}^* | |w|_a = |w|_b ∨ 2|w|_a = |w|_b}`. -/
theorem fig1Automaton_language : fig1Automaton.language = fig1Lang := by
  have hd_q0 : ∀ x, x ∈ fig1Automaton.tau .q0 → fig1Automaton.delta .q0 x = ∅ := by
    intro x hx; cases hx
  ext w
  rw [FAwntl.mem_language_of_unique_initial (q₀ := Fig1State.q0) (Set.mem_singleton _)
    (fun _ h ↦ h), mem_fig1Lang_iff]
  cases w with
  | nil => simp [FAwntl.acceptsFrom_nil_iff, fig1Automaton]
  | cons x v =>
    cases x with
    | a =>
      have hs : fig1Automaton.Step (.q0, .a :: v) (.qa, v) :=
        FAwntl.step_iff.mpr ⟨[], v, .a, by simp, Set.mem_singleton _, rfl, rfl⟩
      rw [fig1_step_iff hd_q0 hs, count2_cons_a_a, count2_cons_a_b]
      constructor
      · intro hacc
        rcases FAwntl.acceptsFrom_iff.mp hacc with ⟨c, hsteps, hc⟩
        rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨⟨q₁, w₁⟩, hs₁, hrest₁⟩
        · exact False.elim (by simpa [fig1Automaton] using (FAwntl.isAcceptingConfig_iff.mp hc).1)
        · rcases FAwntl.step_iff.mp hs₁ with ⟨u, v', y, -, hδ, hv_eq, hw₁_eq⟩
          dsimp only at hv_eq hw₁_eq
          subst hv_eq hw₁_eq
          cases y with
          | a =>
            have hq₁ : q₁ = .sa2 := hδ
            subst hq₁
            have h := (fig1_s_acceptsFrom_iff (u ++ v').length (u ++ v') rfl).2.2.2.mp
              (FAwntl.acceptsFrom_iff.mpr ⟨c, hrest₁, hc⟩)
            left
            simp only [List.count_append, count2_cons_a_a, count2_cons_a_b] at h ⊢
            omega
          | b =>
            have hq₁ : q₁ = .tstar := hδ
            subst hq₁
            have h := (fig1_t_acceptsFrom_iff (u ++ v').length (u ++ v') rfl).2.2.2.2.2.2.mp
              (FAwntl.acceptsFrom_iff.mpr ⟨c, hrest₁, hc⟩)
            rcases h with hnil | h2
            · rcases List.append_eq_nil_iff.mp hnil with ⟨rfl, rfl⟩
              left; simp
            · right
              simp only [List.count_append, count2_cons_b_a, count2_cons_b_b] at h2 ⊢
              omega
      · rintro (h11 | h12)
        · by_cases ha : Letter2.a ∈ v
          · obtain ⟨u, v', rfl⟩ := List.append_of_mem ha
            have hs₁ : fig1Automaton.Step (.qa, u ++ .a :: v') (.sa2, u ++ v') :=
              FAwntl.step_iff.mpr ⟨u, v', .a, fun y _ ↦ by cases y <;> simp [fig1Automaton],
                Set.mem_singleton _, rfl, rfl⟩
            refine ((fig1_s_acceptsFrom_iff (u ++ v').length (u ++ v') rfl).2.2.2.mpr ?_).of_step
              hs₁
            simp only [List.count_append, count2_cons_a_a, count2_cons_a_b] at h11 ⊢
            omega
          · have ha0 : v.count .a = 0 := List.count_eq_zero.mpr ha
            have hb1 : v.count .b = 1 := by omega
            have hv_eq : v = [.b] := by
              cases v with
              | nil => simp at hb1
              | cons y t =>
                cases y with
                | a => exact absurd List.mem_cons_self ha
                | b =>
                  cases t with
                  | nil => rfl
                  | cons z t' =>
                    cases z with
                    | a => exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) ha
                    | b =>
                      rw [count2_cons_b_b, count2_cons_b_b] at hb1
                      omega
            subst hv_eq
            have hs₁ : fig1Automaton.Step (.qa, [.b]) (.tstar, []) :=
              FAwntl.step_iff.mpr ⟨[], [], .b, by simp, Set.mem_singleton _, rfl, rfl⟩
            exact (FAwntl.acceptsFrom_nil_iff.mpr (by simp [fig1Automaton])).of_step hs₁
        · have hb_mem : Letter2.b ∈ v := List.count_pos_iff.mp (by omega)
          obtain ⟨u, v', rfl⟩ := List.append_of_mem hb_mem
          have hs₁ : fig1Automaton.Step (.qa, u ++ .b :: v') (.tstar, u ++ v') :=
            FAwntl.step_iff.mpr ⟨u, v', .b, fun y _ ↦ by cases y <;> simp [fig1Automaton],
              Set.mem_singleton _, rfl, rfl⟩
          refine ((fig1_t_acceptsFrom_iff (u ++ v').length (u ++ v') rfl).2.2.2.2.2.2.mpr
            (Or.inr ?_)).of_step hs₁
          simp only [List.count_append, count2_cons_b_a, count2_cons_b_b] at h12 ⊢
          omega
    | b =>
      have hs : fig1Automaton.Step (.q0, .b :: v) (.qb, v) :=
        FAwntl.step_iff.mpr ⟨[], v, .b, by simp, Set.mem_singleton _, rfl, rfl⟩
      rw [fig1_step_iff hd_q0 hs, count2_cons_b_a, count2_cons_b_b]
      constructor
      · intro hacc
        rcases FAwntl.acceptsFrom_iff.mp hacc with ⟨c, hsteps, hc⟩
        rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨⟨q₁, w₁⟩, hs₁, hrest₁⟩
        · exact False.elim (by simpa [fig1Automaton] using (FAwntl.isAcceptingConfig_iff.mp hc).1)
        · rcases FAwntl.step_iff.mp hs₁ with ⟨u, v', y, -, hδ, hv_eq, hw₁_eq⟩
          dsimp only at hv_eq hw₁_eq
          subst hv_eq hw₁_eq
          cases y with
          | a =>
            have hq₁ : q₁ = .s0 := hδ
            subst hq₁
            have h := (fig1_s_acceptsFrom_iff (u ++ v').length (u ++ v') rfl).1.mp
              (FAwntl.acceptsFrom_iff.mpr ⟨c, hrest₁, hc⟩)
            left
            simp only [List.count_append, count2_cons_a_a, count2_cons_a_b] at h ⊢
            omega
          | b =>
            have hq₁ : q₁ = .ta := hδ
            subst hq₁
            have h := (fig1_t_acceptsFrom_iff (u ++ v').length (u ++ v') rfl).2.2.2.2.2.1.mp
              (FAwntl.acceptsFrom_iff.mpr ⟨c, hrest₁, hc⟩)
            right
            simp only [List.count_append, count2_cons_b_a, count2_cons_b_b] at h ⊢
            omega
      · rintro (h11 | h12)
        · have ha_mem : Letter2.a ∈ v := List.count_pos_iff.mp (by omega)
          obtain ⟨u, v', rfl⟩ := List.append_of_mem ha_mem
          have hs₁ : fig1Automaton.Step (.qb, u ++ .a :: v') (.s0, u ++ v') :=
            FAwntl.step_iff.mpr ⟨u, v', .a, fun y _ ↦ by cases y <;> simp [fig1Automaton],
              Set.mem_singleton _, rfl, rfl⟩
          refine ((fig1_s_acceptsFrom_iff (u ++ v').length (u ++ v') rfl).1.mpr ?_).of_step hs₁
          simp only [List.count_append, count2_cons_a_a, count2_cons_a_b] at h11 ⊢
          omega
        · have hb_mem : Letter2.b ∈ v := List.count_pos_iff.mp (by omega)
          obtain ⟨u, v', rfl⟩ := List.append_of_mem hb_mem
          have hs₁ : fig1Automaton.Step (.qb, u ++ .b :: v') (.ta, u ++ v') :=
            FAwntl.step_iff.mpr ⟨u, v', .b, fun y _ ↦ by cases y <;> simp [fig1Automaton],
              Set.mem_singleton _, rfl, rfl⟩
          refine ((fig1_t_acceptsFrom_iff (u ++ v').length (u ++ v') rfl).2.2.2.2.2.1.mpr
            ?_).of_step hs₁
          simp only [List.count_append, count2_cons_b_a, count2_cons_b_b] at h12 ⊢
          omega

/-- Figure 1 (`main.tex:560-566`): `{w ∈ {a, b}^* | |w|_a = |w|_b ∨ 2|w|_a = |w|_b}` is
accepted by a DFAwntl. -/
theorem fig1Lang_isDFAwntlLanguage : IsDFAwntlLanguage fig1Lang :=
  isDFAwntlLanguage_iff.mpr
    ⟨Fig1State, inferInstance, fig1Automaton, fig1Automaton_isDFAwntl, fig1Automaton_language⟩

/-- Figure 1 (`main.tex:559-560`): `{w ∈ {a, b}^* | |w|_a = |w|_b ∨ 2|w|_a = |w|_b}` cannot be
accepted by any DFAwtl. -/
theorem fig1Lang_not_isDFAwtlLanguage : ¬ IsDFAwtlLanguage fig1Lang := by
  classical
  intro hDFA
  rcases isDFAwtlLanguage_iff.mp hDFA with ⟨Q, hfinQ, B, hB, hlang⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  obtain ⟨hdisj, hdet⟩ := FAwntl.isDFAwtl_iff.mp hB
  obtain ⟨hinit, -⟩ := FAwntl.isDeterministic_iff.mp hdet
  obtain ⟨q₀, hq₀, huniq⟩ := hinit
  have hmem : ∀ w, w ∈ fig1Lang ↔ B.AcceptsFrom q₀ w := by
    intro w
    rw [← hlang, FAwntl.mem_language_of_unique_initial hq₀ huniq]
  let n := Fintype.card Q
  let abWord (na nb : ℕ) : List Letter2 := List.replicate na .a ++ List.replicate nb .b
  have hcnt_ab : ∀ na nb, (abWord na nb).count .a = na ∧ (abWord na nb).count .b = nb := by
    intro na nb; simp [abWord, List.count_replicate]
  let nextStep (q : Q) : Option (Letter2 × Q) :=
    if Letter2.a ∉ B.tau q then
      if h : (B.delta q .a).Nonempty then some (.a, h.choose) else none
    else if Letter2.b ∉ B.tau q then
      if h : (B.delta q .b).Nonempty then some (.b, h.choose) else none
    else none
  have hstep_some : ∀ (q q' : Q) (x : Letter2), nextStep q = some (x, q') →
      ∀ (ka kb : ℕ), 1 ≤ ka → 1 ≤ kb →
        B.Step (q, abWord ka kb)
          (q', abWord (ka - if x = .a then 1 else 0) (kb - if x = .b then 1 else 0)) := by
    intro q q' x hnext ka kb hka hkb
    dsimp only [nextStep] at hnext
    by_cases ha : Letter2.a ∉ B.tau q
    · simp only [ha, not_false_eq_true, ↓reduceIte] at hnext
      split_ifs at hnext with hne
      injection hnext with hpair; injection hpair with hx hq'; subst hx hq'
      have hrep : List.replicate ka Letter2.a = .a :: List.replicate (ka - 1) .a := by
        cases ka with | zero => omega | succ _ => rfl
      refine FAwntl.step_iff.mpr
        ⟨[], List.replicate (ka - 1) .a ++ List.replicate kb .b, .a, by simp,
          hne.choose_spec, ?_, by simp [abWord]⟩
      simp only [abWord, List.nil_append, hrep, List.cons_append]
    · push Not at ha
      simp only [ha, not_true_eq_false, ↓reduceIte] at hnext
      by_cases hb : Letter2.b ∉ B.tau q
      · simp only [hb, not_false_eq_true, ↓reduceIte] at hnext
        split_ifs at hnext with hne
        injection hnext with hpair; injection hpair with hx hq'; subst hx hq'
        have hrep : List.replicate kb Letter2.b = .b :: List.replicate (kb - 1) .b := by
          cases kb with | zero => omega | succ _ => rfl
        refine FAwntl.step_iff.mpr
          ⟨List.replicate ka .a, List.replicate (kb - 1) .b, .b,
            fun y hy ↦ by rcases List.mem_replicate.mp hy with ⟨-, rfl⟩; exact ha,
            hne.choose_spec, ?_, by simp [abWord]⟩
        simp only [abWord, hrep]
      · push Not at hb
        simp only [hb, not_true_eq_false, ↓reduceIte] at hnext
        cases hnext
  have hstep_none : ∀ (q : Q), nextStep q = none →
      (∀ x : Letter2, x ∈ B.tau q) ∨
      (∀ (ka kb : ℕ), 1 ≤ ka → 1 ≤ kb → ¬ B.AcceptsFrom q (abWord ka kb)) := by
    intro q hnone
    dsimp only [nextStep] at hnone
    by_cases ha : Letter2.a ∉ B.tau q
    · simp only [ha, not_false_eq_true, ↓reduceIte] at hnone
      split_ifs at hnone with hne
      right
      intro ka kb hka _ hacc
      have hvis : ∃ y ∈ abWord ka kb, y ∉ B.tau q :=
        ⟨.a, List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), ha⟩
      obtain ⟨q', _, hs, -⟩ := (FAwntl.acceptsFrom_iff_exists_step hvis).mp hacc
      rcases (FAwntl.step_iff_first_visible hdisj).mp hs with ⟨u, v, x, hu, hx, hδ, hw, -⟩
      have hrep : List.replicate ka Letter2.a = .a :: List.replicate (ka - 1) .a := by
        cases ka with | zero => omega | succ _ => rfl
      have hw' : abWord ka kb =
          [] ++ .a :: (List.replicate (ka - 1) .a ++ List.replicate kb .b) := by
        simp only [abWord, List.nil_append, hrep, List.cons_append]
      rcases FAwntl.split_first_not_mem_unique hu hx (by simp) ha (hw.symm.trans hw') with
        ⟨-, rfl, -⟩
      exact hne ⟨q', hδ⟩
    · push Not at ha
      simp only [ha, not_true_eq_false, ↓reduceIte] at hnone
      by_cases hb : Letter2.b ∉ B.tau q
      · simp only [hb, not_false_eq_true, ↓reduceIte] at hnone
        split_ifs at hnone with hne
        right
        intro ka kb _ hkb hacc
        have hvis : ∃ y ∈ abWord ka kb, y ∉ B.tau q :=
          ⟨.b, List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), hb⟩
        obtain ⟨q', _, hs, -⟩ := (FAwntl.acceptsFrom_iff_exists_step hvis).mp hacc
        rcases (FAwntl.step_iff_first_visible hdisj).mp hs with ⟨u, v, x, hu, hx, hδ, hw, -⟩
        have hrep : List.replicate kb Letter2.b = .b :: List.replicate (kb - 1) .b := by
          cases kb with | zero => omega | succ _ => rfl
        have hw' : abWord ka kb = List.replicate ka .a ++ .b :: List.replicate (kb - 1) .b := by
          simp only [abWord, hrep]
        rcases FAwntl.split_first_not_mem_unique hu hx
            (fun y hy ↦ by rcases List.mem_replicate.mp hy with ⟨-, rfl⟩; exact ha)
            hb (hw.symm.trans hw') with ⟨-, rfl, -⟩
        exact hne ⟨q', hδ⟩
      · push Not at hb
        left
        intro x; cases x <;> assumption
  have htraj : ∀ s : ℕ,
      (∃ (qs : ℕ → Q) (xs : ℕ → Letter2) (da db : ℕ → ℕ),
        qs 0 = q₀ ∧ da 0 = 0 ∧ db 0 = 0 ∧ (∀ t ≤ s, da t + db t = t) ∧
        (∀ t < s, nextStep (qs t) = some (xs t, qs (t + 1)) ∧
          da (t + 1) = da t + (if xs t = .a then 1 else 0) ∧
          db (t + 1) = db t + (if xs t = .b then 1 else 0))) ∨
      (∃ (t₀ : ℕ) (_ : t₀ < s) (qs : ℕ → Q) (xs : ℕ → Letter2) (da db : ℕ → ℕ),
        qs 0 = q₀ ∧ da 0 = 0 ∧ db 0 = 0 ∧ (∀ t ≤ t₀, da t + db t = t) ∧
        (∀ t < t₀, nextStep (qs t) = some (xs t, qs (t + 1)) ∧
          da (t + 1) = da t + (if xs t = .a then 1 else 0) ∧
          db (t + 1) = db t + (if xs t = .b then 1 else 0)) ∧
        nextStep (qs t₀) = none) := by
    intro s
    induction s with
    | zero =>
      exact Or.inl ⟨fun _ ↦ q₀, fun _ ↦ .a, fun _ ↦ 0, fun _ ↦ 0,
        rfl, rfl, rfl, fun t ht ↦ by dsimp only; omega, fun t ht ↦ by omega⟩
    | succ s ih =>
      rcases ih with ⟨qs, xs, da, db, hq, hda, hdb, hsum, hst⟩ |
        ⟨t₀, ht₀, qs, xs, da, db, hq, hda, hdb, hsum, hst, hnone⟩
      · cases hnx : nextStep (qs s) with
        | none =>
          exact Or.inr ⟨s, Nat.lt_succ_self s, qs, xs, da, db, hq, hda, hdb, hsum, hst, hnx⟩
        | some p =>
          rcases p with ⟨x, q'⟩
          refine Or.inl ⟨fun t ↦ if t = s + 1 then q' else qs t,
            fun t ↦ if t = s then x else xs t,
            fun t ↦ if t = s + 1 then da s + (if x = .a then 1 else 0) else da t,
            fun t ↦ if t = s + 1 then db s + (if x = .b then 1 else 0) else db t,
            by simp [hq], by simp [hda], by simp [hdb], ?_, ?_⟩
          · intro t ht
            by_cases hts : t = s + 1
            · subst hts
              have hs_sum := hsum s (le_refl s)
              cases x <;> simp <;> omega
            · simp only [hts, ↓reduceIte]
              exact hsum t (by omega)
          · intro t ht
            by_cases hts : t = s
            · subst hts
              simp [hnx]
            · have hts1 : t + 1 ≠ s + 1 := by omega
              have htne : t ≠ s + 1 := by omega
              simp only [hts, hts1, htne, ↓reduceIte]
              exact hst t (by omega)
      · exact Or.inr ⟨t₀, Nat.lt_succ_of_lt ht₀, qs, xs, da, db, hq, hda, hdb, hsum, hst, hnone⟩
  have hexec : ∀ (s : ℕ) (qs : ℕ → Q) (xs : ℕ → Letter2) (da db : ℕ → ℕ),
      qs 0 = q₀ → da 0 = 0 → db 0 = 0 → (∀ t ≤ s, da t + db t = t) →
      (∀ t < s, nextStep (qs t) = some (xs t, qs (t + 1)) ∧
        da (t + 1) = da t + (if xs t = .a then 1 else 0) ∧
        db (t + 1) = db t + (if xs t = .b then 1 else 0)) →
      ∀ (r : ℕ), r ≤ s → ∀ (na nb : ℕ), r < na → r < nb →
        B.Steps (q₀, abWord na nb) (qs r, abWord (na - da r) (nb - db r)) := by
    intro s qs xs da db hq hda hdb hsum hst r hr na nb hna hnb
    induction r with
    | zero =>
      rw [hq, hda, hdb]
      simpa using Relation.ReflTransGen.refl
    | succ r ih =>
      have hprev := ih (by omega) (by omega) (by omega)
      refine hprev.tail ?_
      have hstep_r := hst r (by omega)
      have hr_sum := hsum r (by omega)
      have h1 := hstep_some (qs r) (qs (r + 1)) (xs r) hstep_r.1
        (na - da r) (nb - db r) (by omega) (by omega)
      have ha_sub : na - da r - (if xs r = .a then 1 else 0) = na - da (r + 1) := by
        rw [hstep_r.2.1]; omega
      have hb_sub : nb - db r - (if xs r = .b then 1 else 0) = nb - db (r + 1) := by
        rw [hstep_r.2.2]; omega
      rw [ha_sub, hb_sub] at h1
      exact h1
  rcases htraj n with
    ⟨qs, xs, da, db, hq, hda, hdb, hsum, hst⟩ |
    ⟨t₀, ht₀, qs, xs, da, db, hq, hda, hdb, hsum, hst, hnone⟩
  · have hcard : Fintype.card Q < Fintype.card (Fin (n + 1)) := by simp [n]
    obtain ⟨r₁, r₂, hne, heq_q⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (n + 1) ↦ qs t.1) hcard
    wlog hlt : r₁.1 < r₂.1 generalizing r₁ r₂
    · exact this r₂ r₁ hne.symm heq_q.symm (by omega)
    have hmono : ∀ i j, i ≤ j → j ≤ n → da i ≤ da j ∧ db i ≤ db j := by
      intro i j hij hj
      induction j with
      | zero =>
        have hi0 : i = 0 := by omega
        subst hi0
        exact ⟨le_refl _, le_refl _⟩
      | succ j ih =>
        by_cases h : i ≤ j
        · have h1 := ih h (by omega)
          have h2 := hst j (by omega)
          exact ⟨by rw [h2.2.1]; omega, by rw [h2.2.2]; omega⟩
        · have hij_eq : i = j + 1 := by omega
          subst hij_eq
          exact ⟨le_refl _, le_refl _⟩
    have hm := hmono r₁.1 r₂.1 (Nat.le_of_lt hlt) (by omega)
    let Δa := da r₂.1 - da r₁.1
    let Δb := db r₂.1 - db r₁.1
    have hsum1 := hsum r₁.1 (by omega)
    have hsum2 := hsum r₂.1 (by omega)
    have hcycle : ∀ na nb : ℕ, n + 1 ≤ na → n + 1 ≤ nb →
        (abWord na nb ∈ fig1Lang ↔ abWord (na - Δa) (nb - Δb) ∈ fig1Lang) := by
      intro na nb hna hnb
      rw [hmem, hmem]
      have hs2 := hexec n qs xs da db hq hda hdb hsum hst r₂.1 (by omega) na nb
        (by omega) (by omega)
      have hs1 := hexec n qs xs da db hq hda hdb hsum hst r₁.1 (by omega)
        (na - Δa) (nb - Δb) (by omega) (by omega)
      have heq_cfg : (qs r₁.1, abWord (na - Δa - da r₁.1) (nb - Δb - db r₁.1)) =
          (qs r₂.1, abWord (na - da r₂.1) (nb - db r₂.1)) := by
        apply Prod.ext heq_q
        have ha_eq : na - Δa - da r₁.1 = na - da r₂.1 := by dsimp only [Δa]; omega
        have hb_eq : nb - Δb - db r₁.1 = nb - db r₂.1 := by dsimp only [Δb]; omega
        rw [ha_eq, hb_eq]
      have hs1' : B.Steps (q₀, abWord (na - Δa) (nb - Δb))
          (qs r₂.1, abWord (na - da r₂.1) (nb - db r₂.1)) := by
        simpa [heq_cfg] using hs1
      exact (FAwntl.acceptsFrom_steps_iff hdisj hdet hs2).trans
        (FAwntl.acceptsFrom_steps_iff hdisj hdet hs1').symm
    have hw1 : abWord (2 * n + 2) (2 * n + 2) ∈ fig1Lang :=
      mem_fig1Lang_iff.mpr (Or.inl (by simp [hcnt_ab]))
    have hw1' := (hcycle (2 * n + 2) (2 * n + 2) (by omega) (by omega)).mp hw1
    have hΔ1 : Δa = Δb := by
      have hcnt := hcnt_ab (2 * n + 2 - Δa) (2 * n + 2 - Δb)
      rw [mem_fig1Lang_iff, hcnt.1, hcnt.2] at hw1'
      omega
    have hw2 : abWord (2 * n + 2) (4 * n + 4) ∈ fig1Lang :=
      mem_fig1Lang_iff.mpr (Or.inr (by simp [hcnt_ab]; omega))
    have hw2' := (hcycle (2 * n + 2) (4 * n + 4) (by omega) (by omega)).mp hw2
    have hΔ2 : 2 * Δa = Δb := by
      have hcnt := hcnt_ab (2 * n + 2 - Δa) (4 * n + 4 - Δb)
      rw [mem_fig1Lang_iff, hcnt.1, hcnt.2] at hw2'
      omega
    omega
  · have hs1 := hexec t₀ qs xs da db hq hda hdb hsum hst t₀ (le_refl t₀)
      (n + 1) (n + 1) (by omega) (by omega)
    have hs2 := hexec t₀ qs xs da db hq hda hdb hsum hst t₀ (le_refl t₀)
      (n + 1) (3 * n + 3) (by omega) (by omega)
    have hw1 : abWord (n + 1) (n + 1) ∈ fig1Lang :=
      mem_fig1Lang_iff.mpr (Or.inl (by simp [hcnt_ab]))
    rcases hstep_none (qs t₀) hnone with hall_tau | hrej
    · have hiff : abWord (n + 1) (n + 1) ∈ fig1Lang ↔ abWord (n + 1) (3 * n + 3) ∈ fig1Lang := by
        rw [hmem, hmem, FAwntl.acceptsFrom_steps_iff hdisj hdet hs1,
          FAwntl.acceptsFrom_steps_iff hdisj hdet hs2,
          FAwntl.acceptsFrom_of_forall_mem_tau_iff hdisj (fun y _ ↦ hall_tau y),
          FAwntl.acceptsFrom_of_forall_mem_tau_iff hdisj (fun y _ ↦ hall_tau y)]
      have hw2 := hiff.mp hw1
      have hcnt := hcnt_ab (n + 1) (3 * n + 3)
      rw [mem_fig1Lang_iff, hcnt.1, hcnt.2] at hw2
      omega
    · have hsum_last := hsum t₀ (le_refl t₀)
      have hacc : B.AcceptsFrom (qs t₀)
          (abWord (n + 1 - da t₀) (n + 1 - db t₀)) :=
        (FAwntl.acceptsFrom_steps_iff hdisj hdet hs1).mp ((hmem _).mp hw1)
      exact hrej _ _ (by omega) (by omega) hacc

end Figure1

end Papers.arxiv_2309_02759
