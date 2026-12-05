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
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Count
import Mathlib.Tactic.FinCases

/-!
# Examples 1 and 6: Paired-Count Languages and Nondeterministic Simulation by DFAwntl

This module formalizes Example 1 (`exa:nmkj`, `main.tex:228-248`) and Example 6 (`exa6`,
`main.tex:530-555`) from Benedek Nagy, *"State-deterministic Finite Automata with Translucent
Letters and Finite Automata with Nondeterministically Translucent Letters"*
(`arXiv:2309.02759`, `main.tex`).

## Main definitions

* `Papers.arxiv_2309_02759.langAB`, `langAC`, `langAD`: the four-letter paired-count languages
  `L^{ab}`, `L^{ac}`, `L^{ad}` (`main.tex:245-246`, `main.tex:532-534`).
* `Papers.arxiv_2309_02759.Pair6State`, `ex1Automaton`: the 6-state DFAwtl accepting `L^{ab}`
  (Example 1, `main.tex:230-241`).
* `Papers.arxiv_2309_02759.ex6Automaton`: the 19-state DFAwntl accepting
  `L^{ab} ∪ L^{ac} ∪ L^{ad}` (Example 6, `main.tex:541-548`).

## Main results

* `Papers.arxiv_2309_02759.langAB_isDFAwtlLanguage`, `langAC_isDFAwtlLanguage`,
  `langAD_isDFAwtlLanguage`, `langAB_add_langAC_isNFAwtlLanguage`,
  `langAB_add_langAC_not_isDFAwtlLanguage`: Example 1 (`main.tex:228-248`).
* `Papers.arxiv_2309_02759.ex6Automaton_language`,
  `langAB_add_langAC_add_langAD_isDFAwntlLanguage`,
  `langAB_add_langAC_add_langAD_not_isDFAwtlLanguage`: Example 6 (`main.tex:530-555`).
-/

public section

namespace Papers.arxiv_2309_02759

/-! ### Alphabet-permutation helper -/

section MapAlphabet

variable {Q α : Type*}

/-- Relabel the input alphabet of an `FAwntl` along a permutation `e : Equiv.Perm α`. -/
private def mapAlphabet (A : FAwntl Q α) (e : Equiv.Perm α) : FAwntl Q α where
  tau q := e.symm ⁻¹' A.tau q
  initial := A.initial
  accept := A.accept
  delta q x := A.delta q (e.symm x)

private lemma mapAlphabet_isDisjoint {A : FAwntl Q α} (h : A.IsDisjoint) (e : Equiv.Perm α) :
    (mapAlphabet A e).IsDisjoint :=
  FAwntl.isDisjoint_iff.mpr fun q x hx ↦ FAwntl.isDisjoint_iff.mp h q (e.symm x) hx

private lemma mapAlphabet_isDeterministic {A : FAwntl Q α} (h : A.IsDeterministic)
    (e : Equiv.Perm α) : (mapAlphabet A e).IsDeterministic :=
  let ⟨h1, h2⟩ := FAwntl.isDeterministic_iff.mp h
  FAwntl.isDeterministic_iff.mpr ⟨h1, fun q x ↦ h2 q (e.symm x)⟩

private lemma mapAlphabet_step_iff (A : FAwntl Q α) (e : Equiv.Perm α)
    {q₁ q₂ : Q} {w₁ w₂ : List α} :
    (mapAlphabet A e).Step (q₁, w₁) (q₂, w₂) ↔
      A.Step (q₁, w₁.map e.symm) (q₂, w₂.map e.symm) := by
  constructor
  · intro hs
    rcases FAwntl.step_iff.mp hs with ⟨u, v, x, hu, hδ, hw₁, hw₂⟩
    dsimp only at hw₁ hw₂
    refine FAwntl.step_iff.mpr ⟨u.map e.symm, v.map e.symm, e.symm x, ?_, hδ, ?_, ?_⟩
    · intro y hy
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      exact hu z hz
    · change w₁.map e.symm = _
      rw [hw₁, List.map_append, List.map_cons]
    · change w₂.map e.symm = _
      rw [hw₂, List.map_append]
  · intro hs
    rcases FAwntl.step_iff.mp hs with ⟨u, v, x, hu, hδ, hw₁, hw₂⟩
    dsimp only at hw₁ hw₂
    refine FAwntl.step_iff.mpr ⟨u.map e, v.map e, e x, ?_, ?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      simpa [mapAlphabet] using hu z hz
    · simpa [mapAlphabet] using hδ
    · have := congrArg (List.map e) hw₁
      simpa [List.map_map, Function.comp_def] using this
    · have := congrArg (List.map e) hw₂
      simpa [List.map_map, Function.comp_def] using this

private lemma mapAlphabet_acceptsFrom_iff (A : FAwntl Q α) (e : Equiv.Perm α)
    (q : Q) (w : List α) :
    (mapAlphabet A e).AcceptsFrom q w ↔ A.AcceptsFrom q (w.map e.symm) := by
  constructor
  · intro hacc
    rcases FAwntl.acceptsFrom_iff.mp hacc with ⟨⟨qf, wf⟩, hsteps, hc⟩
    rcases FAwntl.isAcceptingConfig_iff.mp hc with ⟨hacc_q, htau⟩
    refine FAwntl.acceptsFrom_iff.mpr ⟨(qf, wf.map e.symm), ?_,
      FAwntl.isAcceptingConfig_iff.mpr ⟨hacc_q, ?_⟩⟩
    · have hlift : ∀ c₁ c₂ : Q × List α, (mapAlphabet A e).Steps c₁ c₂ →
          A.Steps (c₁.1, c₁.2.map e.symm) (c₂.1, c₂.2.map e.symm) := by
        intro c₁ c₂ h
        induction h with
        | refl => exact .refl
        | tail _ hstep ih => exact ih.tail ((mapAlphabet_step_iff A e).mp hstep)
      exact hlift (q, w) (qf, wf) hsteps
    · intro y hy
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      exact htau z hz
  · intro hacc
    rcases FAwntl.acceptsFrom_iff.mp hacc with ⟨⟨qf, wf⟩, hsteps, hc⟩
    rcases FAwntl.isAcceptingConfig_iff.mp hc with ⟨hacc_q, htau⟩
    refine FAwntl.acceptsFrom_iff.mpr ⟨(qf, wf.map e), ?_,
      FAwntl.isAcceptingConfig_iff.mpr ⟨hacc_q, ?_⟩⟩
    · have hlift : ∀ c₁ c₂ : Q × List α, A.Steps c₁ c₂ →
          (mapAlphabet A e).Steps (c₁.1, c₁.2.map e) (c₂.1, c₂.2.map e) := by
        intro c₁ c₂ h
        induction h with
        | refl => exact .refl
        | tail _ hstep ih =>
          refine ih.tail ((mapAlphabet_step_iff A e).mpr ?_)
          simpa [List.map_map, Function.comp_def] using hstep
      have h' := hlift (q, w.map e.symm) (qf, wf) hsteps
      simpa [List.map_map, Function.comp_def] using h'
    · intro y hy
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      simpa [mapAlphabet] using htau z hz

private lemma mapAlphabet_mem_language_iff (A : FAwntl Q α) (e : Equiv.Perm α) (w : List α) :
    w ∈ (mapAlphabet A e).language ↔ w.map e.symm ∈ A.language := by
  rw [FAwntl.mem_language_iff, FAwntl.mem_language_iff]
  refine exists_congr fun q₀ ↦ ?_
  rw [mapAlphabet_acceptsFrom_iff]
  rfl

end MapAlphabet

/-! ### Example 1 (`exa:nmkj`, `main.tex:228-248`) and Example 6 (`exa6`, `main.tex:530-555`) -/

section Examples1And6

/-- The language `L^{ab} = {w ∈ {a, b, c, d}^* | |w|_a = |w|_b > 0 ∧ |w|_c = |w|_d}`
(`main.tex:245`, `main.tex:532`). -/
def langAB : Language Letter4 :=
  { w | w.count .a = w.count .b ∧ 0 < w.count .a ∧ w.count .c = w.count .d }

/-- Membership characterization of `langAB`. -/
theorem mem_langAB_iff {w : List Letter4} :
    w ∈ langAB ↔ w.count .a = w.count .b ∧ 0 < w.count .a ∧ w.count .c = w.count .d :=
  Iff.rfl

/-- The language `L^{ac} = {w ∈ {a, b, c, d}^* | |w|_a = |w|_c > 0 ∧ |w|_b = |w|_d}`
(`main.tex:246`, `main.tex:533`). -/
def langAC : Language Letter4 :=
  { w | w.count .a = w.count .c ∧ 0 < w.count .a ∧ w.count .b = w.count .d }

/-- Membership characterization of `langAC`. -/
theorem mem_langAC_iff {w : List Letter4} :
    w ∈ langAC ↔ w.count .a = w.count .c ∧ 0 < w.count .a ∧ w.count .b = w.count .d :=
  Iff.rfl

/-- The language `L^{ad} = {w ∈ {a, b, c, d}^* | |w|_a = |w|_d > 0 ∧ |w|_b = |w|_c}`
(`main.tex:534`). -/
def langAD : Language Letter4 :=
  { w | w.count .a = w.count .d ∧ 0 < w.count .a ∧ w.count .b = w.count .c }

/-- Membership characterization of `langAD`. -/
theorem mem_langAD_iff {w : List Letter4} :
    w ∈ langAD ↔ w.count .a = w.count .d ∧ 0 < w.count .a ∧ w.count .b = w.count .c :=
  Iff.rfl

/-- States of the 6-state DFAwtl from Example 1 (`main.tex:230`). -/
inductive Pair6State : Type
  /-- Initial state `q₀`. -/
  | q0
  /-- Accepting balanced state `q`. -/
  | q
  /-- State `q_a` expecting a matching `b`. -/
  | qa
  /-- State `q_b` expecting a matching `a`. -/
  | qb
  /-- State `q_c` expecting a matching `d`. -/
  | qc
  /-- State `q_d` expecting a matching `c`. -/
  | qd
  deriving DecidableEq, Repr

instance : Fintype Pair6State where
  elems := {.q0, .q, .qa, .qb, .qc, .qd}
  complete s := by cases s <;> simp

/-- The 6-state DFAwtl from Example 1 (`main.tex:230-242`) accepting `L^{ab}`. -/
def ex1Automaton : FAwntl Pair6State Letter4 where
  tau s := match s with
    | .q0 => {.b, .c, .d}
    | .q => ∅
    | .qa => {.a, .c, .d}
    | .qb => {.b, .c, .d}
    | .qc => {.a, .b, .c}
    | .qd => {.a, .b, .d}
  initial := {.q0}
  accept := {.q}
  delta s x := match s, x with
    | .q0, .a => {.qa}
    | .q, .a => {.qa}
    | .q, .b => {.qb}
    | .q, .c => {.qc}
    | .q, .d => {.qd}
    | .qa, .b => {.q}
    | .qb, .a => {.q}
    | .qc, .d => {.q}
    | .qd, .c => {.q}
    | _, _ => ∅

/-- `ex1Automaton` is a DFAwtl (`main.tex:229`). -/
theorem ex1Automaton_isDFAwtl : ex1Automaton.IsDFAwtl := by
  rw [FAwntl.isDFAwtl_iff, FAwntl.isDisjoint_iff, FAwntl.isDeterministic_iff]
  refine ⟨?_, ⟨.q0, Set.mem_singleton _, fun _ h ↦ h⟩, ?_⟩
  · intro s x hx
    cases s <;> cases x <;> simp [ex1Automaton] at hx ⊢
  · intro s x p₁ hp₁ p₂ hp₂
    cases s <;> cases x <;> simp [ex1Automaton] at hp₁ hp₂
    all_goals exact hp₁.trans hp₂.symm

private lemma count4_cons_a (v : List Letter4) :
    (Letter4.a :: v).count .a = v.count .a + 1 ∧ (Letter4.a :: v).count .b = v.count .b ∧
    (Letter4.a :: v).count .c = v.count .c ∧ (Letter4.a :: v).count .d = v.count .d := by
  simp

private lemma count4_cons_b (v : List Letter4) :
    (Letter4.b :: v).count .a = v.count .a ∧ (Letter4.b :: v).count .b = v.count .b + 1 ∧
    (Letter4.b :: v).count .c = v.count .c ∧ (Letter4.b :: v).count .d = v.count .d := by
  simp

private lemma count4_cons_c (v : List Letter4) :
    (Letter4.c :: v).count .a = v.count .a ∧ (Letter4.c :: v).count .b = v.count .b ∧
    (Letter4.c :: v).count .c = v.count .c + 1 ∧ (Letter4.c :: v).count .d = v.count .d := by
  simp

private lemma count4_cons_d (v : List Letter4) :
    (Letter4.d :: v).count .a = v.count .a ∧ (Letter4.d :: v).count .b = v.count .b ∧
    (Letter4.d :: v).count .c = v.count .c ∧ (Letter4.d :: v).count .d = v.count .d + 1 := by
  simp

/-- Complete acceptance characterization for all 6 states of `ex1Automaton`. -/
private lemma ex1Automaton_acceptsFrom_iff :
    ∀ (n : ℕ) (w : List Letter4), w.length = n →
      (ex1Automaton.AcceptsFrom .q w ↔ w.count .a = w.count .b ∧ w.count .c = w.count .d) ∧
      (ex1Automaton.AcceptsFrom .qa w ↔ w.count .a + 1 = w.count .b ∧ w.count .c = w.count .d) ∧
      (ex1Automaton.AcceptsFrom .qb w ↔ w.count .a = w.count .b + 1 ∧ w.count .c = w.count .d) ∧
      (ex1Automaton.AcceptsFrom .qc w ↔ w.count .a = w.count .b ∧ w.count .c + 1 = w.count .d) ∧
      (ex1Automaton.AcceptsFrom .qd w ↔ w.count .a = w.count .b ∧ w.count .c = w.count .d + 1) := by
  obtain ⟨hdisj, hdet⟩ := FAwntl.isDFAwtl_iff.mp ex1Automaton_isDFAwtl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen
    have hq : ex1Automaton.AcceptsFrom .q w ↔
        w.count .a = w.count .b ∧ w.count .c = w.count .d := by
      cases w with
      | nil => simp [FAwntl.acceptsFrom_nil_iff, ex1Automaton]
      | cons x v =>
        cases x with
        | a =>
          have hs : ex1Automaton.Step (.q, .a :: v) (.qa, v) :=
            FAwntl.step_iff.mpr ⟨[], v, .a, by simp, Set.mem_singleton _, rfl, rfl⟩
          rw [FAwntl.acceptsFrom_step_iff hdisj hdet hs,
            (ih v.length (by simp [← hlen]) v rfl).2.1]
          simp only [count4_cons_a]
        | b =>
          have hs : ex1Automaton.Step (.q, .b :: v) (.qb, v) :=
            FAwntl.step_iff.mpr ⟨[], v, .b, by simp, Set.mem_singleton _, rfl, rfl⟩
          rw [FAwntl.acceptsFrom_step_iff hdisj hdet hs,
            (ih v.length (by simp [← hlen]) v rfl).2.2.1]
          simp only [count4_cons_b]
        | c =>
          have hs : ex1Automaton.Step (.q, .c :: v) (.qc, v) :=
            FAwntl.step_iff.mpr ⟨[], v, .c, by simp, Set.mem_singleton _, rfl, rfl⟩
          rw [FAwntl.acceptsFrom_step_iff hdisj hdet hs,
            (ih v.length (by simp [← hlen]) v rfl).2.2.2.1]
          simp only [count4_cons_c]
        | d =>
          have hs : ex1Automaton.Step (.q, .d :: v) (.qd, v) :=
            FAwntl.step_iff.mpr ⟨[], v, .d, by simp, Set.mem_singleton _, rfl, rfl⟩
          rw [FAwntl.acceptsFrom_step_iff hdisj hdet hs,
            (ih v.length (by simp [← hlen]) v rfl).2.2.2.2]
          simp only [count4_cons_d]
    have hqa : ex1Automaton.AcceptsFrom .qa w ↔
        w.count .a + 1 = w.count .b ∧ w.count .c = w.count .d := by
      by_cases hb : Letter4.b ∈ w
      · obtain ⟨u, v, rfl, hu⟩ := split_first_mem Letter4.b hb
        have hs : ex1Automaton.Step (.qa, u ++ .b :: v) (.q, u ++ v) :=
          FAwntl.step_iff.mpr ⟨u, v, .b, fun y hy ↦ by cases y with
            | b => exact absurd rfl (hu .b hy)
            | a | c | d => simp [ex1Automaton], Set.mem_singleton _, rfl, rfl⟩
        rw [FAwntl.acceptsFrom_step_iff hdisj hdet hs,
          (ih (u ++ v).length (by simp [← hlen]) (u ++ v) rfl).1]
        simp only [List.count_append, count4_cons_b]
        omega
      · have htau : ∀ y ∈ w, y ∈ ex1Automaton.tau .qa := fun y hy ↦ by
          cases y with
          | b => exact absurd hy hb
          | a | c | d => simp [ex1Automaton]
        rw [FAwntl.acceptsFrom_of_forall_mem_tau_iff hdisj htau]
        have hb0 : w.count .b = 0 := List.count_eq_zero.mpr hb
        simp [ex1Automaton, hb0]
    have hqb : ex1Automaton.AcceptsFrom .qb w ↔
        w.count .a = w.count .b + 1 ∧ w.count .c = w.count .d := by
      by_cases ha : Letter4.a ∈ w
      · obtain ⟨u, v, rfl, hu⟩ := split_first_mem Letter4.a ha
        have hs : ex1Automaton.Step (.qb, u ++ .a :: v) (.q, u ++ v) :=
          FAwntl.step_iff.mpr ⟨u, v, .a, fun y hy ↦ by cases y with
            | a => exact absurd rfl (hu .a hy)
            | b | c | d => simp [ex1Automaton], Set.mem_singleton _, rfl, rfl⟩
        rw [FAwntl.acceptsFrom_step_iff hdisj hdet hs,
          (ih (u ++ v).length (by simp [← hlen]) (u ++ v) rfl).1]
        simp only [List.count_append, count4_cons_a]
        omega
      · have htau : ∀ y ∈ w, y ∈ ex1Automaton.tau .qb := fun y hy ↦ by
          cases y with
          | a => exact absurd hy ha
          | b | c | d => simp [ex1Automaton]
        rw [FAwntl.acceptsFrom_of_forall_mem_tau_iff hdisj htau]
        have ha0 : w.count .a = 0 := List.count_eq_zero.mpr ha
        simp [ex1Automaton, ha0]
    have hqc : ex1Automaton.AcceptsFrom .qc w ↔
        w.count .a = w.count .b ∧ w.count .c + 1 = w.count .d := by
      by_cases hd : Letter4.d ∈ w
      · obtain ⟨u, v, rfl, hu⟩ := split_first_mem Letter4.d hd
        have hs : ex1Automaton.Step (.qc, u ++ .d :: v) (.q, u ++ v) :=
          FAwntl.step_iff.mpr ⟨u, v, .d, fun y hy ↦ by cases y with
            | d => exact absurd rfl (hu .d hy)
            | a | b | c => simp [ex1Automaton], Set.mem_singleton _, rfl, rfl⟩
        rw [FAwntl.acceptsFrom_step_iff hdisj hdet hs,
          (ih (u ++ v).length (by simp [← hlen]) (u ++ v) rfl).1]
        simp only [List.count_append, count4_cons_d]
        omega
      · have htau : ∀ y ∈ w, y ∈ ex1Automaton.tau .qc := fun y hy ↦ by
          cases y with
          | d => exact absurd hy hd
          | a | b | c => simp [ex1Automaton]
        rw [FAwntl.acceptsFrom_of_forall_mem_tau_iff hdisj htau]
        have hd0 : w.count .d = 0 := List.count_eq_zero.mpr hd
        simp [ex1Automaton, hd0]
    have hqd : ex1Automaton.AcceptsFrom .qd w ↔
        w.count .a = w.count .b ∧ w.count .c = w.count .d + 1 := by
      by_cases hc : Letter4.c ∈ w
      · obtain ⟨u, v, rfl, hu⟩ := split_first_mem Letter4.c hc
        have hs : ex1Automaton.Step (.qd, u ++ .c :: v) (.q, u ++ v) :=
          FAwntl.step_iff.mpr ⟨u, v, .c, fun y hy ↦ by cases y with
            | c => exact absurd rfl (hu .c hy)
            | a | b | d => simp [ex1Automaton], Set.mem_singleton _, rfl, rfl⟩
        rw [FAwntl.acceptsFrom_step_iff hdisj hdet hs,
          (ih (u ++ v).length (by simp [← hlen]) (u ++ v) rfl).1]
        simp only [List.count_append, count4_cons_c]
        omega
      · have htau : ∀ y ∈ w, y ∈ ex1Automaton.tau .qd := fun y hy ↦ by
          cases y with
          | c => exact absurd hy hc
          | a | b | d => simp [ex1Automaton]
        rw [FAwntl.acceptsFrom_of_forall_mem_tau_iff hdisj htau]
        have hc0 : w.count .c = 0 := List.count_eq_zero.mpr hc
        simp [ex1Automaton, hc0]
    exact ⟨hq, hqa, hqb, hqc, hqd⟩

/-- Example 1 (`main.tex:245`): `ex1Automaton` accepts precisely `langAB`. -/
theorem ex1Automaton_language : ex1Automaton.language = langAB := by
  obtain ⟨hdisj, hdet⟩ := FAwntl.isDFAwtl_iff.mp ex1Automaton_isDFAwtl
  ext w
  rw [FAwntl.mem_language_of_unique_initial (q₀ := Pair6State.q0) (Set.mem_singleton _)
    (fun _ h ↦ h), mem_langAB_iff]
  by_cases ha : Letter4.a ∈ w
  · obtain ⟨u, v, rfl, hu⟩ := split_first_mem Letter4.a ha
    have hs : ex1Automaton.Step (.q0, u ++ .a :: v) (.qa, u ++ v) :=
      FAwntl.step_iff.mpr ⟨u, v, .a, fun y hy ↦ by cases y with
        | a => exact absurd rfl (hu .a hy)
        | b | c | d => simp [ex1Automaton], Set.mem_singleton _, rfl, rfl⟩
    rw [FAwntl.acceptsFrom_step_iff hdisj hdet hs,
      (ex1Automaton_acceptsFrom_iff (u ++ v).length (u ++ v) rfl).2.1]
    simp only [List.count_append, count4_cons_a]
    omega
  · have htau : ∀ y ∈ w, y ∈ ex1Automaton.tau .q0 := fun y hy ↦ by
      cases y with
      | a => exact absurd hy ha
      | b | c | d => simp [ex1Automaton]
    rw [FAwntl.acceptsFrom_of_forall_mem_tau_iff hdisj htau]
    have ha0 : w.count .a = 0 := List.count_eq_zero.mpr ha
    simp [ex1Automaton, ha0]

/-- `L^{ab}` is accepted by a DFAwtl (`main.tex:245`). -/
theorem langAB_isDFAwtlLanguage : IsDFAwtlLanguage langAB :=
  isDFAwtlLanguage_iff.mpr
    ⟨Pair6State, inferInstance, ex1Automaton, ex1Automaton_isDFAwtl, ex1Automaton_language⟩

private def permBC : Equiv.Perm Letter4 where
  toFun x := match x with | .a => .a | .b => .c | .c => .b | .d => .d
  invFun x := match x with | .a => .a | .b => .c | .c => .b | .d => .d
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private def permBD : Equiv.Perm Letter4 where
  toFun x := match x with | .a => .a | .b => .d | .c => .c | .d => .b
  invFun x := match x with | .a => .a | .b => .d | .c => .c | .d => .b
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private lemma count_map_permBC (w : List Letter4) (x : Letter4) :
    (w.map permBC.symm).count x = w.count (permBC x) := by
  have h := List.count_map_of_injective w permBC.symm permBC.symm.injective (permBC x)
  simpa using h

private lemma count_map_permBD (w : List Letter4) (x : Letter4) :
    (w.map permBD.symm).count x = w.count (permBD x) := by
  have h := List.count_map_of_injective w permBD.symm permBD.symm.injective (permBD x)
  simpa using h

private lemma permBC_eval :
    permBC .a = .a ∧ permBC .b = .c ∧ permBC .c = .b ∧ permBC .d = .d :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma permBD_eval :
    permBD .a = .a ∧ permBD .b = .d ∧ permBD .c = .c ∧ permBD .d = .b :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `L^{ac}` is accepted by a DFAwtl (`main.tex:246`). -/
theorem langAC_isDFAwtlLanguage : IsDFAwtlLanguage langAC := by
  obtain ⟨hdisj, hdet⟩ := FAwntl.isDFAwtl_iff.mp ex1Automaton_isDFAwtl
  refine isDFAwtlLanguage_iff.mpr ⟨Pair6State, inferInstance, mapAlphabet ex1Automaton permBC,
    FAwntl.isDFAwtl_iff.mpr
      ⟨mapAlphabet_isDisjoint hdisj permBC, mapAlphabet_isDeterministic hdet permBC⟩, ?_⟩
  ext w
  rw [mapAlphabet_mem_language_iff, ex1Automaton_language, mem_langAB_iff, mem_langAC_iff]
  simp only [count_map_permBC, permBC_eval]

/-- `L^{ad}` is accepted by a DFAwtl (`main.tex:534`). -/
theorem langAD_isDFAwtlLanguage : IsDFAwtlLanguage langAD := by
  obtain ⟨hdisj, hdet⟩ := FAwntl.isDFAwtl_iff.mp ex1Automaton_isDFAwtl
  refine isDFAwtlLanguage_iff.mpr ⟨Pair6State, inferInstance, mapAlphabet ex1Automaton permBD,
    FAwntl.isDFAwtl_iff.mpr
      ⟨mapAlphabet_isDisjoint hdisj permBD, mapAlphabet_isDeterministic hdet permBD⟩, ?_⟩
  ext w
  rw [mapAlphabet_mem_language_iff, ex1Automaton_language, mem_langAB_iff, mem_langAD_iff]
  simp only [count_map_permBD, permBD_eval]
  tauto

/-- Example 1 (`main.tex:246`): `L^{ab} ∪ L^{ac}` is accepted by an NFAwtl. -/
theorem langAB_add_langAC_isNFAwtlLanguage : IsNFAwtlLanguage (langAB + langAC) :=
  isNFAwtlLanguage_add
    (isNFAwtlLanguage_of_isDFAwtlLanguage langAB_isDFAwtlLanguage)
    (isNFAwtlLanguage_of_isDFAwtlLanguage langAC_isDFAwtlLanguage)

/-- The 19-state DFAwntl from Example 6 (`main.tex:541-548`) accepting
`L^{ab} ∪ L^{ac} ∪ L^{ad}`. State `none` is the new initial state `q₀`, and `some (i, s)` is
state `s` in the `ab` (`i = 0`), `ac` (`i = 1`), or `ad` (`i = 2`) copy of `ex1Automaton`. -/
def ex6Automaton : FAwntl (Option (Fin 3 × Pair6State)) Letter4 where
  tau s := match s with
    | none => Set.univ
    | some (0, p) => ex1Automaton.tau p
    | some (1, p) => (mapAlphabet ex1Automaton permBC).tau p
    | some (2, p) => (mapAlphabet ex1Automaton permBD).tau p
  initial := {none}
  accept := {some (0, .q), some (1, .q), some (2, .q)}
  delta s x := match s, x with
    | none, .a => ∅
    | none, .b => {some (0, .qb)}
    | none, .c => {some (1, .qb)}
    | none, .d => {some (2, .qb)}
    | some (0, p), y => (fun p' ↦ some (0, p')) '' ex1Automaton.delta p y
    | some (1, p), y => (fun p' ↦ some (1, p')) '' (mapAlphabet ex1Automaton permBC).delta p y
    | some (2, p), y => (fun p' ↦ some (2, p')) '' (mapAlphabet ex1Automaton permBD).delta p y

/-- `ex6Automaton` is a DFAwntl (`main.tex:539-548`). -/
theorem ex6Automaton_isDFAwntl : ex6Automaton.IsDFAwntl := by
  obtain ⟨-, hdet⟩ := FAwntl.isDFAwtl_iff.mp ex1Automaton_isDFAwtl
  have hdet0 := (FAwntl.isDeterministic_iff.mp hdet).2
  have hdet1 := (FAwntl.isDeterministic_iff.mp (mapAlphabet_isDeterministic hdet permBC)).2
  have hdet2 := (FAwntl.isDeterministic_iff.mp (mapAlphabet_isDeterministic hdet permBD)).2
  rw [FAwntl.isDFAwntl_iff, FAwntl.isDeterministic_iff]
  refine ⟨⟨none, Set.mem_singleton _, fun _ h ↦ h⟩, ?_⟩
  intro s x p₁ hp₁ p₂ hp₂
  cases s with
  | none =>
    cases x <;> simp [ex6Automaton] at hp₁ hp₂
    all_goals exact hp₁.trans hp₂.symm
  | some pair =>
    rcases pair with ⟨i, p⟩
    fin_cases i
    · rcases hp₁ with ⟨r₁, hr₁, rfl⟩
      rcases hp₂ with ⟨r₂, hr₂, rfl⟩
      rw [hdet0 p x hr₁ hr₂]
    · rcases hp₁ with ⟨r₁, hr₁, rfl⟩
      rcases hp₂ with ⟨r₂, hr₂, rfl⟩
      rw [hdet1 p x hr₁ hr₂]
    · rcases hp₁ with ⟨r₁, hr₁, rfl⟩
      rcases hp₂ with ⟨r₂, hr₂, rfl⟩
      rw [hdet2 p x hr₁ hr₂]

private def ex6Branch : Fin 3 → FAwntl Pair6State Letter4
  | 0 => ex1Automaton
  | 1 => mapAlphabet ex1Automaton permBC
  | 2 => mapAlphabet ex1Automaton permBD

private lemma ex6Automaton_branch_acceptsFrom_iff (i : Fin 3) (p : Pair6State) (w : List Letter4) :
    ex6Automaton.AcceptsFrom (some (i, p)) w ↔ (ex6Branch i).AcceptsFrom p w := by
  have htau_eq : ∀ s, ex6Automaton.tau (some (i, s)) = (ex6Branch i).tau s := by
    intro s; fin_cases i <;> rfl
  have hacc_eq : ∀ s, some (i, s) ∈ ex6Automaton.accept ↔ s ∈ (ex6Branch i).accept := by
    intro s; fin_cases i <;> simp [ex6Automaton, ex6Branch, mapAlphabet, ex1Automaton]
  have hstep_fwd : ∀ {q₁ : Pair6State} {s₂ : Option (Fin 3 × Pair6State)} {w₁ w₂ : List Letter4},
      ex6Automaton.Step (some (i, q₁), w₁) (s₂, w₂) →
      ∃ q₂, s₂ = some (i, q₂) ∧ (ex6Branch i).Step (q₁, w₁) (q₂, w₂) := by
    intro q₁ s₂ w₁ w₂ hs
    rcases FAwntl.step_iff.mp hs with ⟨u, v, x, hu, hδ, hw₁, hw₂⟩
    have hδ' : ∃ q₂ ∈ (ex6Branch i).delta q₁ x, some (i, q₂) = s₂ := by
      fin_cases i <;> exact hδ
    rcases hδ' with ⟨q₂, hq₂, rfl⟩
    exact ⟨q₂, rfl, FAwntl.step_iff.mpr
      ⟨u, v, x, fun y hy ↦ by rw [← htau_eq]; exact hu y hy, hq₂, hw₁, hw₂⟩⟩
  have hstep_bwd : ∀ {q₁ q₂ : Pair6State} {w₁ w₂ : List Letter4},
      (ex6Branch i).Step (q₁, w₁) (q₂, w₂) →
      ex6Automaton.Step (some (i, q₁), w₁) (some (i, q₂), w₂) := by
    intro q₁ q₂ w₁ w₂ hs
    rcases FAwntl.step_iff.mp hs with ⟨u, v, x, hu, hδ, hw₁, hw₂⟩
    refine FAwntl.step_iff.mpr ⟨u, v, x, fun y hy ↦ by rw [htau_eq]; exact hu y hy, ?_, hw₁, hw₂⟩
    fin_cases i <;> exact ⟨q₂, hδ, rfl⟩
  constructor
  · intro hacc
    rcases FAwntl.acceptsFrom_iff.mp hacc with ⟨c, hsteps, hc⟩
    rcases FAwntl.isAcceptingConfig_iff.mp hc with ⟨hacc_c, htau_c⟩
    have hlift : ∀ c₁ c₂, ex6Automaton.Steps c₁ c₂ →
        ∀ q₁, c₁.1 = some (i, q₁) →
          ∃ q₂, c₂.1 = some (i, q₂) ∧ (ex6Branch i).Steps (q₁, c₁.2) (q₂, c₂.2) := by
      intro c₁ c₂ h
      induction h with
      | refl => intro q₁ hq₁; exact ⟨q₁, hq₁, .refl⟩
      | @tail c₂ c₃ _ hstep ih =>
        intro q₁ hq₁
        obtain ⟨q₂, hq₂, hsteps₂⟩ := ih q₁ hq₁
        rcases c₂ with ⟨s₂, w₂⟩
        rcases c₃ with ⟨s₃, w₃⟩
        dsimp only at hq₂
        subst hq₂
        obtain ⟨q₃, rfl, hstep'⟩ := hstep_fwd hstep
        exact ⟨q₃, rfl, hsteps₂.tail hstep'⟩
    obtain ⟨q₂, hq₂, hstepsB⟩ := hlift (some (i, p), w) c hsteps p rfl
    rcases c with ⟨sf, wf⟩
    dsimp only at hq₂
    subst hq₂
    exact FAwntl.acceptsFrom_iff.mpr ⟨(q₂, wf), hstepsB,
      FAwntl.isAcceptingConfig_iff.mpr
        ⟨(hacc_eq q₂).mp hacc_c, fun y hy ↦ by rw [← htau_eq]; exact htau_c y hy⟩⟩
  · intro hacc
    rcases FAwntl.acceptsFrom_iff.mp hacc with ⟨⟨qf, wf⟩, hsteps, hc⟩
    rcases FAwntl.isAcceptingConfig_iff.mp hc with ⟨hacc_q, htau_q⟩
    have hlift : ∀ c₁ c₂, (ex6Branch i).Steps c₁ c₂ →
        ex6Automaton.Steps (some (i, c₁.1), c₁.2) (some (i, c₂.1), c₂.2) := by
      intro c₁ c₂ h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail (hstep_bwd hstep)
    exact FAwntl.acceptsFrom_iff.mpr ⟨(some (i, qf), wf), hlift (p, w) (qf, wf) hsteps,
      FAwntl.isAcceptingConfig_iff.mpr
        ⟨(hacc_eq qf).mpr hacc_q, fun y hy ↦ by rw [htau_eq]; exact htau_q y hy⟩⟩

/-- Example 6 (`main.tex:554`): `ex6Automaton` accepts precisely `L^{ab} ∪ L^{ac} ∪ L^{ad}`. -/
theorem ex6Automaton_language : ex6Automaton.language = langAB + langAC + langAD := by
  ext w
  rw [FAwntl.mem_language_of_unique_initial (q₀ := none) (Set.mem_singleton _) (fun _ h ↦ h),
    Language.mem_add, Language.mem_add, mem_langAB_iff, mem_langAC_iff, mem_langAD_iff]
  constructor
  · intro hacc
    rcases FAwntl.acceptsFrom_iff.mp hacc with ⟨c, hsteps, hc⟩
    rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨⟨q₁, w₁⟩, hs, hrest⟩
    · exact False.elim (by simpa [ex6Automaton] using (FAwntl.isAcceptingConfig_iff.mp hc).1)
    · rcases FAwntl.step_iff.mp hs with ⟨u, v, x, -, hδ, hw, hw₁⟩
      dsimp only at hw hw₁
      subst hw hw₁
      cases x with
      | a => simp [ex6Automaton] at hδ
      | b =>
        have hq₁ : q₁ = some (0, .qb) := hδ
        subst hq₁
        have hsub : ex1Automaton.AcceptsFrom .qb (u ++ v) :=
          (ex6Automaton_branch_acceptsFrom_iff 0 .qb (u ++ v)).mp
            (FAwntl.acceptsFrom_iff.mpr ⟨c, hrest, hc⟩)
        have hcnt := (ex1Automaton_acceptsFrom_iff (u ++ v).length (u ++ v) rfl).2.2.1.mp hsub
        left; left
        simp only [List.count_append, count4_cons_b] at hcnt ⊢
        omega
      | c =>
        have hq₁ : q₁ = some (1, .qb) := hδ
        subst hq₁
        have hsub : (mapAlphabet ex1Automaton permBC).AcceptsFrom .qb (u ++ v) :=
          (ex6Automaton_branch_acceptsFrom_iff 1 .qb (u ++ v)).mp
            (FAwntl.acceptsFrom_iff.mpr ⟨c, hrest, hc⟩)
        rw [mapAlphabet_acceptsFrom_iff] at hsub
        have hcnt := (ex1Automaton_acceptsFrom_iff ((u ++ v).map permBC.symm).length _ rfl).2.2.1.mp
          hsub
        simp only [count_map_permBC, permBC_eval] at hcnt
        left; right
        simp only [List.count_append, count4_cons_c] at hcnt ⊢
        omega
      | d =>
        have hq₁ : q₁ = some (2, .qb) := hδ
        subst hq₁
        have hsub : (mapAlphabet ex1Automaton permBD).AcceptsFrom .qb (u ++ v) :=
          (ex6Automaton_branch_acceptsFrom_iff 2 .qb (u ++ v)).mp
            (FAwntl.acceptsFrom_iff.mpr ⟨c, hrest, hc⟩)
        rw [mapAlphabet_acceptsFrom_iff] at hsub
        have hcnt := (ex1Automaton_acceptsFrom_iff ((u ++ v).map permBD.symm).length _ rfl).2.2.1.mp
          hsub
        simp only [count_map_permBD, permBD_eval] at hcnt
        right
        simp only [List.count_append, count4_cons_d] at hcnt ⊢
        omega
  · rintro ((⟨hab, hpos, hcd⟩ | ⟨hac, hpos, hbd⟩) | ⟨had, hpos, hbc⟩)
    · have hb_mem : Letter4.b ∈ w := List.count_pos_iff.mp (by omega)
      obtain ⟨u, v, rfl⟩ := List.append_of_mem hb_mem
      have hs : ex6Automaton.Step (none, u ++ .b :: v) (some (0, .qb), u ++ v) :=
        FAwntl.step_iff.mpr ⟨u, v, .b, fun _ _ ↦ Set.mem_univ _, Set.mem_singleton _, rfl, rfl⟩
      refine ((ex6Automaton_branch_acceptsFrom_iff 0 .qb (u ++ v)).mpr ?_).of_step hs
      refine (ex1Automaton_acceptsFrom_iff (u ++ v).length (u ++ v) rfl).2.2.1.mpr ?_
      simp only [List.count_append, count4_cons_b] at hab hcd ⊢
      omega
    · have hc_mem : Letter4.c ∈ w := List.count_pos_iff.mp (by omega)
      obtain ⟨u, v, rfl⟩ := List.append_of_mem hc_mem
      have hs : ex6Automaton.Step (none, u ++ .c :: v) (some (1, .qb), u ++ v) :=
        FAwntl.step_iff.mpr ⟨u, v, .c, fun _ _ ↦ Set.mem_univ _, Set.mem_singleton _, rfl, rfl⟩
      refine ((ex6Automaton_branch_acceptsFrom_iff 1 .qb (u ++ v)).mpr ?_).of_step hs
      rw [ex6Branch, mapAlphabet_acceptsFrom_iff]
      refine (ex1Automaton_acceptsFrom_iff ((u ++ v).map permBC.symm).length _ rfl).2.2.1.mpr ?_
      simp only [count_map_permBC, permBC_eval, List.count_append, count4_cons_c] at hac hbd ⊢
      omega
    · have hd_mem : Letter4.d ∈ w := List.count_pos_iff.mp (by omega)
      obtain ⟨u, v, rfl⟩ := List.append_of_mem hd_mem
      have hs : ex6Automaton.Step (none, u ++ .d :: v) (some (2, .qb), u ++ v) :=
        FAwntl.step_iff.mpr ⟨u, v, .d, fun _ _ ↦ Set.mem_univ _, Set.mem_singleton _, rfl, rfl⟩
      refine ((ex6Automaton_branch_acceptsFrom_iff 2 .qb (u ++ v)).mpr ?_).of_step hs
      rw [ex6Branch, mapAlphabet_acceptsFrom_iff]
      refine (ex1Automaton_acceptsFrom_iff ((u ++ v).map permBD.symm).length _ rfl).2.2.1.mpr ?_
      simp only [count_map_permBD, permBD_eval, List.count_append, count4_cons_d] at had hbc ⊢
      omega

/-- Example 6 (`main.tex:539-555`): `L^{ab} ∪ L^{ac} ∪ L^{ad}` is accepted by a DFAwntl. -/
theorem langAB_add_langAC_add_langAD_isDFAwntlLanguage :
    IsDFAwntlLanguage (langAB + langAC + langAD) :=
  isDFAwntlLanguage_iff.mpr
    ⟨Option (Fin 3 × Pair6State), inferInstance, ex6Automaton, ex6Automaton_isDFAwntl,
      ex6Automaton_language⟩

/-- Helper word `a^{na} b^{nb} c^{nc} d^{nd}`. -/
private def abcdWord (na nb nc nd : ℕ) : List Letter4 :=
  List.replicate na .a ++ List.replicate nb .b ++ List.replicate nc .c ++ List.replicate nd .d

private lemma count_abcdWord (na nb nc nd : ℕ) :
    (abcdWord na nb nc nd).count .a = na ∧
    (abcdWord na nb nc nd).count .b = nb ∧
    (abcdWord na nb nc nd).count .c = nc ∧
    (abcdWord na nb nc nd).count .d = nd := by
  simp [abcdWord, List.count_replicate]

/-- One deterministic step of a DFAwtl `B` on any word `a^{ka} b^{kb} c^{kc} d^{kd}` with
all four blocks nonempty. -/
private noncomputable def abcdNextStep {Q : Type*} (B : FAwntl Q Letter4)
    [∀ q (x : Letter4), Decidable (x ∈ B.tau q)]
    [∀ q (x : Letter4), Decidable (B.delta q x).Nonempty]
    (q : Q) : Option (Letter4 × Q) :=
  if Letter4.a ∉ B.tau q then
    if h : (B.delta q .a).Nonempty then some (.a, h.choose) else none
  else if Letter4.b ∉ B.tau q then
    if h : (B.delta q .b).Nonempty then some (.b, h.choose) else none
  else if Letter4.c ∉ B.tau q then
    if h : (B.delta q .c).Nonempty then some (.c, h.choose) else none
  else if Letter4.d ∉ B.tau q then
    if h : (B.delta q .d).Nonempty then some (.d, h.choose) else none
  else none

private lemma abcdNextStep_some {Q : Type*} (B : FAwntl Q Letter4)
    [∀ q (x : Letter4), Decidable (x ∈ B.tau q)]
    [∀ q (x : Letter4), Decidable (B.delta q x).Nonempty]
    {q q' : Q} {x : Letter4}
    (hnext : abcdNextStep B q = some (x, q')) {ka kb kc kd : ℕ}
    (hka : 1 ≤ ka) (hkb : 1 ≤ kb) (hkc : 1 ≤ kc) (hkd : 1 ≤ kd) :
    B.Step (q, abcdWord ka kb kc kd)
      (q', abcdWord (ka - if x = .a then 1 else 0) (kb - if x = .b then 1 else 0)
        (kc - if x = .c then 1 else 0) (kd - if x = .d then 1 else 0)) ∧
    (x = .a → Letter4.a ∉ B.tau q) ∧
    (x = .b → Letter4.a ∈ B.tau q ∧ Letter4.b ∉ B.tau q) ∧
    (x = .c → Letter4.a ∈ B.tau q ∧ Letter4.b ∈ B.tau q ∧ Letter4.c ∉ B.tau q) ∧
    (x = .d → Letter4.a ∈ B.tau q ∧ Letter4.b ∈ B.tau q ∧ Letter4.c ∈ B.tau q ∧
      Letter4.d ∉ B.tau q) := by
  dsimp only [abcdNextStep] at hnext
  by_cases ha : Letter4.a ∉ B.tau q
  · simp only [ha, not_false_eq_true, ↓reduceIte] at hnext
    split_ifs at hnext with hne
    injection hnext with hpair
    injection hpair with hx hq'
    subst hx hq'
    refine ⟨?_, fun _ ↦ ha, by simp, by simp, by simp⟩
    have hrep : List.replicate ka Letter4.a = .a :: List.replicate (ka - 1) .a := by
      cases ka with | zero => omega | succ _ => rfl
    refine FAwntl.step_iff.mpr
      ⟨[], List.replicate (ka - 1) .a ++ List.replicate kb .b ++ List.replicate kc .c ++
        List.replicate kd .d, .a, by simp, hne.choose_spec, ?_, ?_⟩
    · simp only [abcdWord, List.nil_append, hrep, List.cons_append, List.append_assoc]
    · simp [abcdWord]
  · push Not at ha
    simp only [ha, not_true_eq_false, ↓reduceIte] at hnext
    by_cases hb : Letter4.b ∉ B.tau q
    · simp only [hb, not_false_eq_true, ↓reduceIte] at hnext
      split_ifs at hnext with hne
      injection hnext with hpair
      injection hpair with hx hq'
      subst hx hq'
      refine ⟨?_, by simp, fun _ ↦ ⟨ha, hb⟩, by simp, by simp⟩
      have hrep : List.replicate kb Letter4.b = .b :: List.replicate (kb - 1) .b := by
        cases kb with | zero => omega | succ _ => rfl
      refine FAwntl.step_iff.mpr
        ⟨List.replicate ka .a, List.replicate (kb - 1) .b ++ List.replicate kc .c ++
          List.replicate kd .d, .b,
          fun y hy ↦ by rcases List.mem_replicate.mp hy with ⟨-, rfl⟩; exact ha,
          hne.choose_spec, ?_, ?_⟩
      · simp only [abcdWord, hrep, List.cons_append, List.append_assoc]
      · simp [abcdWord, List.append_assoc]
    · push Not at hb
      simp only [hb, not_true_eq_false, ↓reduceIte] at hnext
      by_cases hc : Letter4.c ∉ B.tau q
      · simp only [hc, not_false_eq_true, ↓reduceIte] at hnext
        split_ifs at hnext with hne
        injection hnext with hpair
        injection hpair with hx hq'
        subst hx hq'
        refine ⟨?_, by simp, by simp, fun _ ↦ ⟨ha, hb, hc⟩, by simp⟩
        have hrep : List.replicate kc Letter4.c = .c :: List.replicate (kc - 1) .c := by
          cases kc with | zero => omega | succ _ => rfl
        refine FAwntl.step_iff.mpr
          ⟨List.replicate ka .a ++ List.replicate kb .b,
            List.replicate (kc - 1) .c ++ List.replicate kd .d, .c,
            fun y hy ↦ by
              simp only [List.mem_append, List.mem_replicate] at hy
              rcases hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption,
            hne.choose_spec, ?_, ?_⟩
        · simp only [abcdWord, hrep, List.cons_append, List.append_assoc]
        · simp [abcdWord, List.append_assoc]
      · push Not at hc
        simp only [hc, not_true_eq_false, ↓reduceIte] at hnext
        by_cases hd : Letter4.d ∉ B.tau q
        · simp only [hd, not_false_eq_true, ↓reduceIte] at hnext
          split_ifs at hnext with hne
          injection hnext with hpair
          injection hpair with hx hq'
          subst hx hq'
          refine ⟨?_, by simp, by simp, by simp, fun _ ↦ ⟨ha, hb, hc, hd⟩⟩
          have hrep : List.replicate kd Letter4.d = .d :: List.replicate (kd - 1) .d := by
            cases kd with | zero => omega | succ _ => rfl
          refine FAwntl.step_iff.mpr
            ⟨List.replicate ka .a ++ List.replicate kb .b ++ List.replicate kc .c,
              List.replicate (kd - 1) .d, .d,
              fun y hy ↦ by
                simp only [List.mem_append, List.mem_replicate] at hy
                rcases hy with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> assumption,
              hne.choose_spec, ?_, ?_⟩
          · simp only [abcdWord, hrep]
          · simp [abcdWord, List.append_assoc]
        · push Not at hd
          simp only [hd, not_true_eq_false, ↓reduceIte] at hnext
          cases hnext

private lemma abcdNextStep_none {Q : Type*} {B : FAwntl Q Letter4}
    [∀ q (x : Letter4), Decidable (x ∈ B.tau q)]
    [∀ q (x : Letter4), Decidable (B.delta q x).Nonempty]
    (hdisj : B.IsDisjoint)
    {q : Q} (hnone : abcdNextStep B q = none) :
    (∀ x : Letter4, x ∈ B.tau q) ∨
    (∀ (ka kb kc kd : ℕ), 1 ≤ ka → 1 ≤ kb → 1 ≤ kc → 1 ≤ kd →
      ¬ B.AcceptsFrom q (abcdWord ka kb kc kd)) := by
  dsimp only [abcdNextStep] at hnone
  by_cases ha : Letter4.a ∉ B.tau q
  · simp only [ha, not_false_eq_true, ↓reduceIte] at hnone
    split_ifs at hnone with hne
    right
    intro ka kb kc kd hka _ _ _ hacc
    have hvis : ∃ y ∈ abcdWord ka kb kc kd, y ∉ B.tau q :=
      ⟨.a, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_replicate.mpr ⟨by omega, rfl⟩))), ha⟩
    obtain ⟨q', _, hs, -⟩ := (FAwntl.acceptsFrom_iff_exists_step hvis).mp hacc
    rcases (FAwntl.step_iff_first_visible hdisj).mp hs with ⟨u, v, x, hu, hx, hδ, hw, -⟩
    have hrep : List.replicate ka Letter4.a = .a :: List.replicate (ka - 1) .a := by
      cases ka with | zero => omega | succ _ => rfl
    have hw' : abcdWord ka kb kc kd = [] ++ .a :: (List.replicate (ka - 1) .a ++
        List.replicate kb .b ++ List.replicate kc .c ++ List.replicate kd .d) := by
      simp only [abcdWord, List.nil_append, hrep, List.cons_append, List.append_assoc]
    rcases FAwntl.split_first_not_mem_unique hu hx (by simp) ha (hw.symm.trans hw') with
      ⟨-, rfl, -⟩
    exact hne ⟨q', hδ⟩
  · push Not at ha
    simp only [ha, not_true_eq_false, ↓reduceIte] at hnone
    by_cases hb : Letter4.b ∉ B.tau q
    · simp only [hb, not_false_eq_true, ↓reduceIte] at hnone
      split_ifs at hnone with hne
      right
      intro ka kb kc kd _ hkb _ _ hacc
      have hvis : ∃ y ∈ abcdWord ka kb kc kd, y ∉ B.tau q :=
        ⟨.b, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_replicate.mpr ⟨by omega, rfl⟩))), hb⟩
      obtain ⟨q', _, hs, -⟩ := (FAwntl.acceptsFrom_iff_exists_step hvis).mp hacc
      rcases (FAwntl.step_iff_first_visible hdisj).mp hs with ⟨u, v, x, hu, hx, hδ, hw, -⟩
      have hrep : List.replicate kb Letter4.b = .b :: List.replicate (kb - 1) .b := by
        cases kb with | zero => omega | succ _ => rfl
      have hw' : abcdWord ka kb kc kd = List.replicate ka .a ++ .b ::
          (List.replicate (kb - 1) .b ++ List.replicate kc .c ++ List.replicate kd .d) := by
        simp only [abcdWord, hrep, List.cons_append, List.append_assoc]
      rcases FAwntl.split_first_not_mem_unique hu hx
          (fun y hy ↦ by rcases List.mem_replicate.mp hy with ⟨-, rfl⟩; exact ha)
          hb (hw.symm.trans hw') with ⟨-, rfl, -⟩
      exact hne ⟨q', hδ⟩
    · push Not at hb
      simp only [hb, not_true_eq_false, ↓reduceIte] at hnone
      by_cases hc : Letter4.c ∉ B.tau q
      · simp only [hc, not_false_eq_true, ↓reduceIte] at hnone
        split_ifs at hnone with hne
        right
        intro ka kb kc kd _ _ hkc _ hacc
        have hvis : ∃ y ∈ abcdWord ka kb kc kd, y ∉ B.tau q :=
          ⟨.c, List.mem_append_left _ (List.mem_append_right _
            (List.mem_replicate.mpr ⟨by omega, rfl⟩)), hc⟩
        obtain ⟨q', _, hs, -⟩ := (FAwntl.acceptsFrom_iff_exists_step hvis).mp hacc
        rcases (FAwntl.step_iff_first_visible hdisj).mp hs with ⟨u, v, x, hu, hx, hδ, hw, -⟩
        have hrep : List.replicate kc Letter4.c = .c :: List.replicate (kc - 1) .c := by
          cases kc with | zero => omega | succ _ => rfl
        have hw' : abcdWord ka kb kc kd = (List.replicate ka .a ++ List.replicate kb .b) ++ .c ::
            (List.replicate (kc - 1) .c ++ List.replicate kd .d) := by
          simp only [abcdWord, hrep, List.cons_append, List.append_assoc]
        rcases FAwntl.split_first_not_mem_unique hu hx
            (fun y hy ↦ by
              simp only [List.mem_append, List.mem_replicate] at hy
              rcases hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption)
            hc (hw.symm.trans hw') with ⟨-, rfl, -⟩
        exact hne ⟨q', hδ⟩
      · push Not at hc
        simp only [hc, not_true_eq_false, ↓reduceIte] at hnone
        by_cases hd : Letter4.d ∉ B.tau q
        · simp only [hd, not_false_eq_true, ↓reduceIte] at hnone
          split_ifs at hnone with hne
          right
          intro ka kb kc kd _ _ _ hkd hacc
          have hvis : ∃ y ∈ abcdWord ka kb kc kd, y ∉ B.tau q :=
            ⟨.d, List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), hd⟩
          obtain ⟨q', _, hs, -⟩ := (FAwntl.acceptsFrom_iff_exists_step hvis).mp hacc
          rcases (FAwntl.step_iff_first_visible hdisj).mp hs with ⟨u, v, x, hu, hx, hδ, hw, -⟩
          have hrep : List.replicate kd Letter4.d = .d :: List.replicate (kd - 1) .d := by
            cases kd with | zero => omega | succ _ => rfl
          have hw' : abcdWord ka kb kc kd =
              (List.replicate ka .a ++ List.replicate kb .b ++ List.replicate kc .c) ++ .d ::
              List.replicate (kd - 1) .d := by
            simp only [abcdWord, hrep]
          rcases FAwntl.split_first_not_mem_unique hu hx
              (fun y hy ↦ by
                simp only [List.mem_append, List.mem_replicate] at hy
                rcases hy with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> assumption)
              hd (hw.symm.trans hw') with ⟨-, rfl, -⟩
          exact hne ⟨q', hδ⟩
        · push Not at hd
          left
          intro x
          cases x <;> assumption

private lemma abcdNextStep_traj {Q : Type*} (B : FAwntl Q Letter4)
    [∀ q (x : Letter4), Decidable (x ∈ B.tau q)]
    [∀ q (x : Letter4), Decidable (B.delta q x).Nonempty]
    (q₀ : Q) (s : ℕ) :
    (∃ (qs : ℕ → Q) (xs : ℕ → Letter4) (da db dc dd : ℕ → ℕ),
      qs 0 = q₀ ∧ da 0 = 0 ∧ db 0 = 0 ∧ dc 0 = 0 ∧ dd 0 = 0 ∧
      (∀ t ≤ s, da t + db t + dc t + dd t = t) ∧
      (∀ t < s, abcdNextStep B (qs t) = some (xs t, qs (t + 1)) ∧
        da (t + 1) = da t + (if xs t = .a then 1 else 0) ∧
        db (t + 1) = db t + (if xs t = .b then 1 else 0) ∧
        dc (t + 1) = dc t + (if xs t = .c then 1 else 0) ∧
        dd (t + 1) = dd t + (if xs t = .d then 1 else 0))) ∨
    (∃ (t₀ : ℕ) (_ : t₀ < s) (qs : ℕ → Q) (xs : ℕ → Letter4) (da db dc dd : ℕ → ℕ),
      qs 0 = q₀ ∧ da 0 = 0 ∧ db 0 = 0 ∧ dc 0 = 0 ∧ dd 0 = 0 ∧
      (∀ t ≤ t₀, da t + db t + dc t + dd t = t) ∧
      (∀ t < t₀, abcdNextStep B (qs t) = some (xs t, qs (t + 1)) ∧
        da (t + 1) = da t + (if xs t = .a then 1 else 0) ∧
        db (t + 1) = db t + (if xs t = .b then 1 else 0) ∧
        dc (t + 1) = dc t + (if xs t = .c then 1 else 0) ∧
        dd (t + 1) = dd t + (if xs t = .d then 1 else 0)) ∧
      abcdNextStep B (qs t₀) = none) := by
  induction s with
  | zero =>
    exact Or.inl ⟨fun _ ↦ q₀, fun _ ↦ .a, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
      rfl, rfl, rfl, rfl, rfl, fun t ht ↦ by dsimp only; omega, fun t ht ↦ by omega⟩
  | succ s ih =>
    rcases ih with ⟨qs, xs, da, db, dc, dd, hq, hda, hdb, hdc, hdd, hsum, hst⟩ |
      ⟨t₀, ht₀, qs, xs, da, db, dc, dd, hq, hda, hdb, hdc, hdd, hsum, hst, hnone⟩
    · cases hnx : abcdNextStep B (qs s) with
      | none =>
        exact Or.inr ⟨s, Nat.lt_succ_self s, qs, xs, da, db, dc, dd, hq, hda, hdb, hdc, hdd,
          hsum, hst, hnx⟩
      | some p =>
        rcases p with ⟨x, q'⟩
        refine Or.inl ⟨fun t ↦ if t = s + 1 then q' else qs t,
          fun t ↦ if t = s then x else xs t,
          fun t ↦ if t = s + 1 then da s + (if x = .a then 1 else 0) else da t,
          fun t ↦ if t = s + 1 then db s + (if x = .b then 1 else 0) else db t,
          fun t ↦ if t = s + 1 then dc s + (if x = .c then 1 else 0) else dc t,
          fun t ↦ if t = s + 1 then dd s + (if x = .d then 1 else 0) else dd t,
          by simp [hq], by simp [hda], by simp [hdb], by simp [hdc], by simp [hdd], ?_, ?_⟩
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
    · exact Or.inr ⟨t₀, Nat.lt_succ_of_lt ht₀, qs, xs, da, db, dc, dd, hq, hda, hdb, hdc, hdd,
        hsum, hst, hnone⟩

private lemma abcdNextStep_exec {Q : Type*} (B : FAwntl Q Letter4)
    [∀ q (x : Letter4), Decidable (x ∈ B.tau q)]
    [∀ q (x : Letter4), Decidable (B.delta q x).Nonempty]
    (q₀ : Q)
    (s : ℕ) (qs : ℕ → Q) (xs : ℕ → Letter4) (da db dc dd : ℕ → ℕ)
    (hq : qs 0 = q₀) (hda : da 0 = 0) (hdb : db 0 = 0) (hdc : dc 0 = 0) (hdd : dd 0 = 0)
    (hsum : ∀ t ≤ s, da t + db t + dc t + dd t = t)
    (hst : ∀ t < s, abcdNextStep B (qs t) = some (xs t, qs (t + 1)) ∧
      da (t + 1) = da t + (if xs t = .a then 1 else 0) ∧
      db (t + 1) = db t + (if xs t = .b then 1 else 0) ∧
      dc (t + 1) = dc t + (if xs t = .c then 1 else 0) ∧
      dd (t + 1) = dd t + (if xs t = .d then 1 else 0))
    (r : ℕ) (hr : r ≤ s) (na nb nc nd : ℕ)
    (hna : r < na) (hnb : r < nb) (hnc : r < nc) (hnd : r < nd) :
    B.Steps (q₀, abcdWord na nb nc nd)
      (qs r, abcdWord (na - da r) (nb - db r) (nc - dc r) (nd - dd r)) := by
  induction r with
  | zero =>
    rw [hq, hda, hdb, hdc, hdd]
    simpa using Relation.ReflTransGen.refl
  | succ r ih =>
    have hprev := ih (by omega) (by omega) (by omega) (by omega) (by omega)
    refine hprev.tail ?_
    have hstep_r := hst r (by omega)
    have hr_sum := hsum r (by omega)
    have h1 := (abcdNextStep_some B hstep_r.1
      (ka := na - da r) (kb := nb - db r) (kc := nc - dc r) (kd := nd - dd r)
      (by omega) (by omega) (by omega) (by omega)).1
    have ha_sub : na - da r - (if xs r = .a then 1 else 0) = na - da (r + 1) := by
      rw [hstep_r.2.1]; omega
    have hb_sub : nb - db r - (if xs r = .b then 1 else 0) = nb - db (r + 1) := by
      rw [hstep_r.2.2.1]; omega
    have hc_sub : nc - dc r - (if xs r = .c then 1 else 0) = nc - dc (r + 1) := by
      rw [hstep_r.2.2.2.1]; omega
    have hd_sub : nd - dd r - (if xs r = .d then 1 else 0) = nd - dd (r + 1) := by
      rw [hstep_r.2.2.2.2]; omega
    rw [ha_sub, hb_sub, hc_sub, hd_sub] at h1
    exact h1

private lemma abcdNextStep_exec_ab {Q : Type*} {B : FAwntl Q Letter4}
    [∀ q (x : Letter4), Decidable (x ∈ B.tau q)]
    [∀ q (x : Letter4), Decidable (B.delta q x).Nonempty]
    (hdisj : B.IsDisjoint)
    (q₀ : Q) (t₀ : ℕ) (qs : ℕ → Q) (xs : ℕ → Letter4) (da db dc dd : ℕ → ℕ)
    (hq : qs 0 = q₀) (hda : da 0 = 0) (hdb : db 0 = 0)
    (hsum : ∀ t ≤ t₀, da t + db t + dc t + dd t = t)
    (hst : ∀ t < t₀, abcdNextStep B (qs t) = some (xs t, qs (t + 1)) ∧
      da (t + 1) = da t + (if xs t = .a then 1 else 0) ∧
      db (t + 1) = db t + (if xs t = .b then 1 else 0) ∧
      dc (t + 1) = dc t + (if xs t = .c then 1 else 0) ∧
      dd (t + 1) = dd t + (if xs t = .d then 1 else 0))
    (hmin : ∀ t < t₀, xs t = .a ∨ xs t = .b)
    (r : ℕ) (hr : r ≤ t₀) (na nb : ℕ) (hna : t₀ < na) (hnb : t₀ < nb) :
    B.Steps (q₀, abcdWord na nb 0 0) (qs r, abcdWord (na - da r) (nb - db r) 0 0) := by
  induction r with
  | zero =>
    rw [hq, hda, hdb]
    simpa using Relation.ReflTransGen.refl
  | succ r ih =>
    have hprev := ih (by omega)
    refine hprev.tail ?_
    have hstep_r := hst r (by omega)
    have hr_sum := hsum r (by omega)
    have hinfo := abcdNextStep_some B hstep_r.1
      (ka := 1) (kb := 1) (kc := 1) (kd := 1)
      (le_refl 1) (le_refl 1) (le_refl 1) (le_refl 1)
    rcases hmin r (by omega) with hxa | hxb
    · have hδa : qs (r + 1) ∈ B.delta (qs r) .a := by
        rcases (FAwntl.step_iff_first_visible hdisj).mp hinfo.1 with
          ⟨u, v, x, hu, hx, hδ, hw, -⟩
        have hna_tau := hinfo.2.1 hxa
        have hw' : abcdWord 1 1 1 1 = [] ++ .a :: [.b, .c, .d] := rfl
        rcases FAwntl.split_first_not_mem_unique hu hx (by simp) hna_tau
          (hw.symm.trans hw') with ⟨-, rfl, -⟩
        exact hδ
      have ha_sub : na - da r = (na - da (r + 1)) + 1 := by
        rw [hstep_r.2.1, hxa]; simp only [↓reduceIte]; omega
      have hb_eq : db (r + 1) = db r := by
        rw [hstep_r.2.2.1, hxa]; rfl
      refine FAwntl.step_iff.mpr ⟨[], List.replicate (na - da (r + 1)) .a ++
          List.replicate (nb - db (r + 1)) .b, .a, by simp, hδa, ?_, ?_⟩
      · simp only [abcdWord, List.replicate_zero, List.append_nil, List.nil_append]
        rw [ha_sub, hb_eq, List.replicate_succ, List.cons_append]
      · simp [abcdWord]
    · have hδb : qs (r + 1) ∈ B.delta (qs r) .b := by
        rcases (FAwntl.step_iff_first_visible hdisj).mp hinfo.1 with
          ⟨u, v, x, hu, hx, hδ, hw, -⟩
        have ⟨ha_tau, hnb_tau⟩ := hinfo.2.2.1 hxb
        have hw' : abcdWord 1 1 1 1 = [.a] ++ .b :: [.c, .d] := rfl
        rcases FAwntl.split_first_not_mem_unique hu hx (by simpa) hnb_tau
          (hw.symm.trans hw') with ⟨-, rfl, -⟩
        exact hδ
      have ⟨ha_tau, _⟩ := hinfo.2.2.1 hxb
      have hb_sub : nb - db r = (nb - db (r + 1)) + 1 := by
        rw [hstep_r.2.2.1, hxb]; simp only [↓reduceIte]; omega
      have ha_eq : da (r + 1) = da r := by
        rw [hstep_r.2.1, hxb]; rfl
      refine FAwntl.step_iff.mpr ⟨List.replicate (na - da r) .a,
          List.replicate (nb - db (r + 1)) .b, .b,
          fun y hy ↦ by rcases List.mem_replicate.mp hy with ⟨-, rfl⟩; exact ha_tau,
          hδb, ?_, ?_⟩
      · simp only [abcdWord, List.replicate_zero, List.append_nil]
        rw [hb_sub, List.replicate_succ]
      · simp [abcdWord, ha_eq]

/-- Unified non-DFAwtl proof covering both Example 1 (`L^{ab} ∪ L^{ac}`) and Example 6
(`L^{ab} ∪ L^{ac} ∪ L^{ad}`): no DFAwtl can accept a language `L` containing `L^{ab}` and
`L^{ac}` whose words all satisfy one of the three pairing relations. -/
private lemma not_isDFAwtlLanguage_of_langAB_langAC {L : Language Letter4}
    (hAB : langAB ≤ L) (hAC : langAC ≤ L)
    (hsub : ∀ w ∈ L,
      (w.count .a = w.count .b ∧ w.count .c = w.count .d) ∨
      (w.count .a = w.count .c ∧ w.count .b = w.count .d) ∨
      (w.count .a = w.count .d ∧ w.count .b = w.count .c)) :
    ¬ IsDFAwtlLanguage L := by
  classical
  intro hDFA
  rcases isDFAwtlLanguage_iff.mp hDFA with ⟨Q, hfinQ, B, hB, hlang⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  obtain ⟨hdisj, hdet⟩ := FAwntl.isDFAwtl_iff.mp hB
  obtain ⟨hinit, -⟩ := FAwntl.isDeterministic_iff.mp hdet
  obtain ⟨q₀, hq₀, huniq⟩ := hinit
  have hmem : ∀ w, w ∈ L ↔ B.AcceptsFrom q₀ w := by
    intro w
    rw [← hlang, FAwntl.mem_language_of_unique_initial hq₀ huniq]
  let n := Fintype.card Q
  rcases abcdNextStep_traj B q₀ n with
    ⟨qs, xs, da, db, dc, dd, hq, hda, hdb, hdc, hdd, hsum, hst⟩ |
    ⟨t₀, ht₀, qs, xs, da, db, dc, dd, hq, hda, hdb, hdc, hdd, hsum, hst, hnone⟩
  · have hcard : Fintype.card Q < Fintype.card (Fin (n + 1)) := by simp [n]
    obtain ⟨r₁, r₂, hne, heq_q⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (n + 1) ↦ qs t.1) hcard
    wlog hlt : r₁.1 < r₂.1 generalizing r₁ r₂
    · exact this r₂ r₁ hne.symm heq_q.symm (by omega)
    have hmono : ∀ i j, i ≤ j → j ≤ n →
        da i ≤ da j ∧ db i ≤ db j ∧ dc i ≤ dc j ∧ dd i ≤ dd j := by
      intro i j hij hj
      induction j with
      | zero =>
        have hi0 : i = 0 := by omega
        subst hi0
        exact ⟨le_refl _, le_refl _, le_refl _, le_refl _⟩
      | succ j ih =>
        by_cases h : i ≤ j
        · have h1 := ih h (by omega)
          have h2 := hst j (by omega)
          exact ⟨by rw [h2.2.1]; omega, by rw [h2.2.2.1]; omega,
            by rw [h2.2.2.2.1]; omega, by rw [h2.2.2.2.2]; omega⟩
        · have hij_eq : i = j + 1 := by omega
          subst hij_eq
          exact ⟨le_refl _, le_refl _, le_refl _, le_refl _⟩
    have hm := hmono r₁.1 r₂.1 (Nat.le_of_lt hlt) (by omega)
    let Δa := da r₂.1 - da r₁.1
    let Δb := db r₂.1 - db r₁.1
    let Δc := dc r₂.1 - dc r₁.1
    let Δd := dd r₂.1 - dd r₁.1
    have hsum1 := hsum r₁.1 (by omega)
    have hsum2 := hsum r₂.1 (by omega)
    have hΔ_sum : Δa + Δb + Δc + Δd = r₂.1 - r₁.1 := by
      dsimp only [Δa, Δb, Δc, Δd]
      omega
    have hcycle : ∀ na nb nc nd : ℕ, n + 1 ≤ na → n + 1 ≤ nb → n + 1 ≤ nc → n + 1 ≤ nd →
        (abcdWord na nb nc nd ∈ L ↔
          abcdWord (na - Δa) (nb - Δb) (nc - Δc) (nd - Δd) ∈ L) := by
      intro na nb nc nd hna hnb hnc hnd
      rw [hmem, hmem]
      have hs2 := abcdNextStep_exec B q₀ n qs xs da db dc dd hq hda hdb hdc hdd hsum hst r₂.1
        (by omega) na nb nc nd (by omega) (by omega) (by omega) (by omega)
      have hs1 := abcdNextStep_exec B q₀ n qs xs da db dc dd hq hda hdb hdc hdd hsum hst r₁.1
        (by omega) (na - Δa) (nb - Δb) (nc - Δc) (nd - Δd)
        (by omega) (by omega) (by omega) (by omega)
      have heq_cfg : (qs r₁.1, abcdWord (na - Δa - da r₁.1) (nb - Δb - db r₁.1)
            (nc - Δc - dc r₁.1) (nd - Δd - dd r₁.1)) =
          (qs r₂.1, abcdWord (na - da r₂.1) (nb - db r₂.1) (nc - dc r₂.1) (nd - dd r₂.1)) := by
        apply Prod.ext heq_q
        have ha_eq : na - Δa - da r₁.1 = na - da r₂.1 := by dsimp only [Δa]; omega
        have hb_eq : nb - Δb - db r₁.1 = nb - db r₂.1 := by dsimp only [Δb]; omega
        have hc_eq : nc - Δc - dc r₁.1 = nc - dc r₂.1 := by dsimp only [Δc]; omega
        have hd_eq : nd - Δd - dd r₁.1 = nd - dd r₂.1 := by dsimp only [Δd]; omega
        rw [ha_eq, hb_eq, hc_eq, hd_eq]
      have hs1' : B.Steps (q₀, abcdWord (na - Δa) (nb - Δb) (nc - Δc) (nd - Δd))
          (qs r₂.1, abcdWord (na - da r₂.1) (nb - db r₂.1) (nc - dc r₂.1) (nd - dd r₂.1)) := by
        simpa [heq_cfg] using hs1
      exact (FAwntl.acceptsFrom_steps_iff hdisj hdet hs2).trans
        (FAwntl.acceptsFrom_steps_iff hdisj hdet hs1').symm
    have hw1 : abcdWord (n + 1) (n + 1) (3 * n + 3) (3 * n + 3) ∈ L :=
      hAB (mem_langAB_iff.mpr
        ⟨by simp [count_abcdWord], by simp [count_abcdWord], by simp [count_abcdWord]⟩)
    have hw1' := (hcycle (n + 1) (n + 1) (3 * n + 3) (3 * n + 3)
      (by omega) (by omega) (by omega) (by omega)).mp hw1
    have hΔab_cd : Δa = Δb ∧ Δc = Δd := by
      have hcnt := count_abcdWord (n + 1 - Δa) (n + 1 - Δb) (3 * n + 3 - Δc) (3 * n + 3 - Δd)
      rcases hsub _ hw1' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (simp only [hcnt.1, hcnt.2.1, hcnt.2.2.1, hcnt.2.2.2] at h1 h2; omega)
    have hw2 : abcdWord (n + 1) (3 * n + 3) (n + 1) (3 * n + 3) ∈ L :=
      hAC (mem_langAC_iff.mpr
        ⟨by simp [count_abcdWord], by simp [count_abcdWord], by simp [count_abcdWord]⟩)
    have hw2' := (hcycle (n + 1) (3 * n + 3) (n + 1) (3 * n + 3)
      (by omega) (by omega) (by omega) (by omega)).mp hw2
    have hΔac_bd : Δa = Δc ∧ Δb = Δd := by
      have hcnt := count_abcdWord (n + 1 - Δa) (3 * n + 3 - Δb) (n + 1 - Δc) (3 * n + 3 - Δd)
      rcases hsub _ hw2' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (simp only [hcnt.1, hcnt.2.1, hcnt.2.2.1, hcnt.2.2.2] at h1 h2; omega)
    have hex_cd : ∃ t < n, xs t = .c ∨ xs t = .d := by
      by_contra hno
      push Not at hno
      have hdc_zero : ∀ k ≤ n, dc k = 0 := by
        intro k hk
        induction k with
        | zero => exact hdc
        | succ k ih =>
          have h1 := (hst k (by omega)).2.2.2.1
          have hnc : xs k ≠ .c := (hno k (by omega)).1
          rw [h1, ih (by omega)]
          simp [hnc]
      have h0 := hdc_zero r₂.1 (by omega)
      omega
    let P : ℕ → Prop := fun t ↦ t < n ∧ (xs t = .c ∨ xs t = .d)
    have hexP : ∃ t, P t := hex_cd
    let t₀ := Nat.find hexP
    have ht₀_spec : P t₀ := Nat.find_spec hexP
    rcases ht₀_spec with ⟨ht₀_lt, hxs_t₀⟩
    have hmin : ∀ t < t₀, xs t = .a ∨ xs t = .b := by
      intro t ht
      have hnotP : ¬ P t := Nat.find_min hexP ht
      cases hx : xs t with
      | a => exact Or.inl rfl
      | b => exact Or.inr rfl
      | c => exact False.elim (hnotP ⟨by omega, Or.inl hx⟩)
      | d => exact False.elim (hnotP ⟨by omega, Or.inr hx⟩)
    have hab_tau : Letter4.a ∈ B.tau (qs t₀) ∧ Letter4.b ∈ B.tau (qs t₀) := by
      have hinfo := abcdNextStep_some B (hst t₀ ht₀_lt).1
        (ka := 1) (kb := 1) (kc := 1) (kd := 1)
        (le_refl 1) (le_refl 1) (le_refl 1) (le_refl 1)
      rcases hxs_t₀ with hxc | hxd
      · have h := hinfo.2.2.2.1 hxc; exact ⟨h.1, h.2.1⟩
      · have h := hinfo.2.2.2.2 hxd; exact ⟨h.1, h.2.1⟩
    have htau_ab : ∀ ka kb : ℕ, ∀ y ∈ abcdWord ka kb 0 0, y ∈ B.tau (qs t₀) := by
      intro ka kb y hy
      simp only [abcdWord, List.replicate_zero, List.append_nil, List.mem_append,
        List.mem_replicate] at hy
      rcases hy with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hab_tau.1
      · exact hab_tau.2
    have hs_u1 := abcdNextStep_exec_ab hdisj q₀ t₀ qs xs da db dc dd hq hda hdb
      (fun t ht ↦ hsum t (by omega)) (fun t ht ↦ hst t (by omega)) hmin t₀ (le_refl t₀)
      (n + 1) (n + 1) (by omega) (by omega)
    have hs_u2 := abcdNextStep_exec_ab hdisj q₀ t₀ qs xs da db dc dd hq hda hdb
      (fun t ht ↦ hsum t (by omega)) (fun t ht ↦ hst t (by omega)) hmin t₀ (le_refl t₀)
      (n + 2) (n + 1) (by omega) (by omega)
    have hiff_u : abcdWord (n + 1) (n + 1) 0 0 ∈ L ↔ abcdWord (n + 2) (n + 1) 0 0 ∈ L := by
      rw [hmem, hmem, FAwntl.acceptsFrom_steps_iff hdisj hdet hs_u1,
        FAwntl.acceptsFrom_steps_iff hdisj hdet hs_u2,
        FAwntl.acceptsFrom_of_forall_mem_tau_iff hdisj (htau_ab _ _),
        FAwntl.acceptsFrom_of_forall_mem_tau_iff hdisj (htau_ab _ _)]
    have hu1 : abcdWord (n + 1) (n + 1) 0 0 ∈ L :=
      hAB (mem_langAB_iff.mpr
        ⟨by simp [count_abcdWord], by simp [count_abcdWord], by simp [count_abcdWord]⟩)
    have hu2 := hiff_u.mp hu1
    have hcnt := count_abcdWord (n + 2) (n + 1) 0 0
    rcases hsub _ hu2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (simp only [hcnt.1, hcnt.2.1, hcnt.2.2.1, hcnt.2.2.2] at h1 h2; omega)
  · have hs1 := abcdNextStep_exec B q₀ t₀ qs xs da db dc dd hq hda hdb hdc hdd hsum hst t₀
      (le_refl t₀) (n + 1) (n + 1) (n + 1) (n + 1) (by omega) (by omega) (by omega) (by omega)
    have hs2 := abcdNextStep_exec B q₀ t₀ qs xs da db dc dd hq hda hdb hdc hdd hsum hst t₀
      (le_refl t₀) (n + 2) (n + 1) (n + 1) (n + 1) (by omega) (by omega) (by omega) (by omega)
    have hw1 : abcdWord (n + 1) (n + 1) (n + 1) (n + 1) ∈ L :=
      hAB (mem_langAB_iff.mpr
        ⟨by simp [count_abcdWord], by simp [count_abcdWord], by simp [count_abcdWord]⟩)
    rcases abcdNextStep_none hdisj hnone with hall_tau | hrej
    · have hiff : abcdWord (n + 1) (n + 1) (n + 1) (n + 1) ∈ L ↔
          abcdWord (n + 2) (n + 1) (n + 1) (n + 1) ∈ L := by
        rw [hmem, hmem, FAwntl.acceptsFrom_steps_iff hdisj hdet hs1,
          FAwntl.acceptsFrom_steps_iff hdisj hdet hs2,
          FAwntl.acceptsFrom_of_forall_mem_tau_iff hdisj (fun y _ ↦ hall_tau y),
          FAwntl.acceptsFrom_of_forall_mem_tau_iff hdisj (fun y _ ↦ hall_tau y)]
      have hw2 := hiff.mp hw1
      have hcnt := count_abcdWord (n + 2) (n + 1) (n + 1) (n + 1)
      rcases hsub _ hw2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (simp only [hcnt.1, hcnt.2.1, hcnt.2.2.1, hcnt.2.2.2] at h1 h2; omega)
    · have hsum_last := hsum t₀ (le_refl t₀)
      have hacc : B.AcceptsFrom (qs t₀)
          (abcdWord (n + 1 - da t₀) (n + 1 - db t₀) (n + 1 - dc t₀) (n + 1 - dd t₀)) :=
        (FAwntl.acceptsFrom_steps_iff hdisj hdet hs1).mp ((hmem _).mp hw1)
      exact hrej _ _ _ _ (by omega) (by omega) (by omega) (by omega) hacc

/-- Example 1 (`main.tex:246`): `L^{ab} ∪ L^{ac}` is not accepted by any DFAwtl. -/
theorem langAB_add_langAC_not_isDFAwtlLanguage : ¬ IsDFAwtlLanguage (langAB + langAC) :=
  not_isDFAwtlLanguage_of_langAB_langAC
    (fun _ hw ↦ Or.inl hw) (fun _ hw ↦ Or.inr hw)
    (fun _ hw ↦ by
      rcases hw with hw1 | hw2
      · rcases mem_langAB_iff.mp hw1 with ⟨hab, -, hcd⟩
        exact Or.inl ⟨hab, hcd⟩
      · rcases mem_langAC_iff.mp hw2 with ⟨hac, -, hbd⟩
        exact Or.inr (Or.inl ⟨hac, hbd⟩))

/-- Example 6 (`main.tex:538`): `L^{ab} ∪ L^{ac} ∪ L^{ad}` is not accepted by any DFAwtl. -/
theorem langAB_add_langAC_add_langAD_not_isDFAwtlLanguage :
    ¬ IsDFAwtlLanguage (langAB + langAC + langAD) :=
  not_isDFAwtlLanguage_of_langAB_langAC
    (fun _ hw ↦ Or.inl (Or.inl hw)) (fun _ hw ↦ Or.inl (Or.inr hw))
    (fun _ hw ↦ by
      rcases hw with (hw1 | hw2) | hw3
      · rcases mem_langAB_iff.mp hw1 with ⟨hab, -, hcd⟩
        exact Or.inl ⟨hab, hcd⟩
      · rcases mem_langAC_iff.mp hw2 with ⟨hac, -, hbd⟩
        exact Or.inr (Or.inl ⟨hac, hbd⟩)
      · rcases mem_langAD_iff.mp hw3 with ⟨had, -, hbc⟩
        exact Or.inr (Or.inr ⟨had, hbc⟩))

end Examples1And6

end Papers.arxiv_2309_02759
