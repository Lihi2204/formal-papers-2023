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
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Count

/-!
# Strict Hierarchy Separations, Theorem 1, and Intersection Non-Closure

This module formalizes Example 5, Proposition 7, Theorem 1, and Proposition 9 from Section 4 of
Benedek Nagy, *"State-deterministic Finite Automata with Translucent Letters and Finite Automata
with Nondeterministically Translucent Letters"* (`arXiv:2309.02759`, `main.tex`).

## Main definitions

* `Papers.arxiv_2309_02759.Ex5State`, `ex5Automaton`: the 4-state DFAwntl from Example 5
  (`main.tex:430-460`) separating DFAwntl from NFAwtl.

## Main results

* `Papers.arxiv_2309_02759.ex5Automaton_language_counts`,
  `ex5Automaton_language_le_length`, `ex5Automaton_language_eq_length_iff`: structural properties
  of `ex5Automaton.language` (`main.tex:444-448`).
* `Papers.arxiv_2309_02759.ex5Automaton_language_not_isNFAwtlLanguage`: Example 5
  (`main.tex:449-460`), `ex5Automaton.language` is not accepted by any NFAwtl.
* `Papers.arxiv_2309_02759.proposition_strict_hierarchy`: Proposition 7 (`main.tex:475-478`),
  `NFAwtl ⊊ NFAwntl` and `DFAwtl ⊊ DFAwntl`.
* `Papers.arxiv_2309_02759.theorem_hierarchy_and_incomparability`: Theorem 1
  (`main.tex:517-520`), proper inclusion of regular languages in DFAwntl and NFAwntl, and
  incomparability of DFAwntl and NFAwntl with `detLIN`, `2detLIN`, `LinCFL`, `DCFL`, and `CFL`.
* `Papers.arxiv_2309_02759.proposition_not_closed_under_inter`: Proposition 9
  (`main.tex:599-601`), non-closure of NFAwntl, DFAwntl, and DFAwtl under intersection with
  regular sets and under general intersection.
-/

public section

namespace Papers.arxiv_2309_02759

/-! ### Example 5 (`ex-DFAwntl`, `main.tex:430-460`) -/

section Example5

/-- Control states of the 4-state DFAwntl in Example 5 (`main.tex:431`). -/
inductive Ex5State : Type
  /-- Initial state `q₀`. -/
  | q0
  /-- State `q_a` entered after reading `a` from `q₀`. -/
  | qa
  /-- State `q_b` entered after reading `b` from `q₀`. -/
  | qb
  /-- Accepting state `q_c` entered after reading `c` from `q₀`. -/
  | qc
  deriving DecidableEq, Repr

instance : Fintype Ex5State where
  elems := {.q0, .qa, .qb, .qc}
  complete q := by cases q <;> simp

/-- The 4-state DFAwntl from Example 5 (`main.tex:430-440`). -/
def ex5Automaton : FAwntl Ex5State Letter3 where
  tau q := match q with
    | .q0 => ∅
    | .qa => {.a, .b, .c}
    | .qb => {.a, .b, .c}
    | .qc => ∅
  initial := {.q0}
  accept := {.qc}
  delta q x := match q, x with
    | .q0, .a => {.qa}
    | .q0, .b => {.qb}
    | .q0, .c => {.qc}
    | .qa, .b => {.q0}
    | .qb, .a => {.q0}
    | _, _ => ∅

/-- `ex5Automaton` is a DFAwntl (`main.tex:441`). -/
theorem ex5Automaton_isDFAwntl : ex5Automaton.IsDFAwntl := by
  rw [FAwntl.isDFAwntl_iff, FAwntl.isDeterministic_iff]
  refine ⟨⟨.q0, Set.mem_singleton _, fun _ h ↦ h⟩, ?_⟩
  intro q x p₁ hp₁ p₂ hp₂
  cases q <;> cases x <;> simp [ex5Automaton] at hp₁ hp₂
  all_goals exact hp₁.trans hp₂.symm

/-- `ex5Automaton.language` is a DFAwntl language. -/
theorem ex5Automaton_language_isDFAwntlLanguage : IsDFAwntlLanguage ex5Automaton.language :=
  isDFAwntlLanguage_iff.mpr
    ⟨Ex5State, inferInstance, ex5Automaton, ex5Automaton_isDFAwntl, rfl⟩

/-- Every word accepted by `ex5Automaton` has equal counts of `a` and `b` and exactly one `c`
(`main.tex:444`). -/
theorem ex5Automaton_language_counts {w : List Letter3} (hw : w ∈ ex5Automaton.language) :
    w.count .a = w.count .b ∧ w.count .c = 1 := by
  rw [FAwntl.mem_language_of_unique_initial (q₀ := Ex5State.q0) (Set.mem_singleton _)
    (fun _ h ↦ h)] at hw
  rcases FAwntl.acceptsFrom_iff.mp hw with ⟨⟨qf, wf⟩, hsteps, hc⟩
  rcases FAwntl.isAcceptingConfig_iff.mp hc with ⟨hqf, hwf⟩
  have hqf_eq : qf = .qc := hqf
  subst hqf_eq
  have hwf_nil : wf = [] := by
    cases wf with
    | nil => rfl
    | cons x _ => exact False.elim (hwf x List.mem_cons_self)
  subst hwf_nil
  have hinv : ∀ c₁ c₂ : Ex5State × List Letter3, ex5Automaton.Steps c₁ c₂ →
      let da₁ := if c₁.1 = .qb then 1 else 0
      let db₁ := if c₁.1 = .qa then 1 else 0
      let dc₁ := if c₁.1 = .qc then 1 else 0
      let da₂ := if c₂.1 = .qb then 1 else 0
      let db₂ := if c₂.1 = .qa then 1 else 0
      let dc₂ := if c₂.1 = .qc then 1 else 0
      c₁.2.count .a + db₁ + c₂.2.count .b + da₂ =
        c₂.2.count .a + db₂ + c₁.2.count .b + da₁ ∧
      c₁.2.count .c + dc₁ = c₂.2.count .c + dc₂ := by
    intro c₁ c₂ h
    induction h with
    | refl => simp
    | @tail c₂ c₃ _ hstep ih =>
      rcases FAwntl.step_iff.mp hstep with ⟨u, v, x, -, hδ, hc₂, hc₃⟩
      have hcnt : ∀ y : Letter3, c₂.2.count y = c₃.2.count y + (if x = y then 1 else 0) := by
        intro y
        rw [hc₂, hc₃]
        simp only [List.count_append, List.count_cons]
        by_cases hxy : x = y
        · simp [hxy]; omega
        · simp [hxy]
      have hca := hcnt .a
      have hcb := hcnt .b
      have hcc := hcnt .c
      rcases c₂ with ⟨q₂, w₂⟩
      rcases c₃ with ⟨q₃, w₃⟩
      dsimp only at ih hδ hca hcb hcc ⊢
      have hcases : (q₂ = .q0 ∧ x = .a ∧ q₃ = .qa) ∨ (q₂ = .q0 ∧ x = .b ∧ q₃ = .qb) ∨
          (q₂ = .q0 ∧ x = .c ∧ q₃ = .qc) ∨ (q₂ = .qa ∧ x = .b ∧ q₃ = .q0) ∨
          (q₂ = .qb ∧ x = .a ∧ q₃ = .q0) := by
        cases q₂ <;> cases x
        all_goals
          first
          | (simp [ex5Automaton] at hδ; done)
          | exact Or.inl ⟨rfl, rfl, hδ⟩
          | exact Or.inr (Or.inl ⟨rfl, rfl, hδ⟩)
          | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hδ⟩))
          | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hδ⟩)))
          | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hδ⟩)))
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        (simp only [↓reduceIte, reduceCtorEq, Nat.add_zero] at hca hcb hcc ih ⊢
         omega)
  have h := hinv (.q0, w) (.qc, []) hsteps
  simp only [reduceCtorEq, ↓reduceIte, List.count_nil, Nat.add_zero] at h
  omega

/-- Erasing a letter `y ≠ .c` from `v ++ .c :: u` (where `.c ∉ v` and `.c ∉ u`) deletes `y`
either from `v` or from `u`. -/
private lemma split_erase_around_c {v u r₁ r₂ : List Letter3} {y : Letter3}
    (hy : y ≠ .c) (heq : v ++ .c :: u = r₁ ++ y :: r₂) :
    (∃ v', r₁ ++ r₂ = v' ++ .c :: u ∧ v'.length + 1 = v.length ∧
      ∀ z : Letter3, v.count z = v'.count z + (if y = z then 1 else 0)) ∨
    (∃ u', r₁ ++ r₂ = v ++ .c :: u' ∧ u'.length + 1 = u.length ∧
      ∀ z : Letter3, u.count z = u'.count z + (if y = z then 1 else 0)) := by
  induction v generalizing r₁ with
  | nil =>
    cases r₁ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      exact absurd heq.1.symm hy
    | cons x r₁' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, hu_eq⟩
      refine Or.inr ⟨r₁' ++ r₂, rfl, ?_, fun z ↦ ?_⟩
      · have hlen := congrArg List.length hu_eq
        simp only [List.length_append, List.length_cons] at hlen ⊢
        omega
      · rw [hu_eq]
        simp only [List.count_append, List.count_cons]
        by_cases hyz : y = z
        · simp [hyz]; omega
        · simp [hyz]
  | cons x v_tl ih =>
    cases r₁ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      refine Or.inl ⟨v_tl, htail.symm, rfl, fun z ↦ ?_⟩
      simp only [List.count_cons]
      by_cases hxz : x = z <;> simp [hxz]
    | cons x' r₁' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      rcases ih htail with ⟨v', hv', hlen', hcnt'⟩ | ⟨u', hu', hlen', hcnt'⟩
      · refine Or.inl ⟨x :: v', by simp [hv'], by simp [hlen'], fun z ↦ ?_⟩
        simp only [List.count_cons, hcnt' z]
        omega
      · exact Or.inr ⟨u', by simp [hu'], hlen', hcnt'⟩

/-- Every accepted word `v c u` (`v, u ∈ {a, b}^*`) of `ex5Automaton` satisfies `|u| ≤ |v|`
(`main.tex:445`). -/
theorem ex5Automaton_language_le_length {v u : List Letter3}
    (hv : Letter3.c ∉ v) (hu : Letter3.c ∉ u)
    (hmem : v ++ .c :: u ∈ ex5Automaton.language) : u.length ≤ v.length := by
  rw [FAwntl.mem_language_of_unique_initial (q₀ := Ex5State.q0) (Set.mem_singleton _)
    (fun _ h ↦ h)] at hmem
  induction hn : v.length + u.length using Nat.strong_induction_on generalizing v u with
  | ind n ih =>
    cases v with
    | nil =>
      have hvis : ∃ x ∈ Letter3.c :: u, x ∉ ex5Automaton.tau .q0 :=
        ⟨.c, List.mem_cons_self, by simp [ex5Automaton]⟩
      obtain ⟨q₁, w₁, hs₁, hacc₁⟩ := (FAwntl.acceptsFrom_iff_exists_step hvis).mp hmem
      rcases FAwntl.step_iff.mp hs₁ with ⟨r₁, r₂, b₁, hr₁, hδ₁, hw₁, hw₁'⟩
      have hr₁_nil : r₁ = [] := by
        cases r₁ with
        | nil => rfl
        | cons x _ => exact False.elim (hr₁ x List.mem_cons_self)
      subst hr₁_nil
      simp only [List.nil_append, List.cons.injEq] at hw₁
      rcases hw₁ with ⟨rfl, rfl⟩
      simp only [List.nil_append] at hw₁'
      subst hw₁'
      have hq₁ : q₁ = .qc := hδ₁
      subst hq₁
      rcases FAwntl.acceptsFrom_iff.mp hacc₁ with ⟨c, hsteps, hc⟩
      rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨_, hstep, -⟩
      · cases w₁ with
        | nil => simp
        | cons x _ => exact False.elim ((FAwntl.isAcceptingConfig_iff.mp hc).2 x List.mem_cons_self)
      · rcases FAwntl.step_iff.mp hstep with ⟨_, _, x, -, hδ, -, -⟩
        cases x <;> simp [ex5Automaton] at hδ
    | cons x v' =>
      have hx_ne : x ≠ .c := fun h ↦ hv (h ▸ List.mem_cons_self)
      have hv' : Letter3.c ∉ v' := fun h ↦ hv (List.mem_cons_of_mem _ h)
      have hvis : ∃ y ∈ (x :: v') ++ .c :: u, y ∉ ex5Automaton.tau .q0 :=
        ⟨x, List.mem_cons_self, by simp [ex5Automaton]⟩
      obtain ⟨q₁, w₁, hs₁, hacc₁⟩ := (FAwntl.acceptsFrom_iff_exists_step hvis).mp hmem
      rcases FAwntl.step_iff.mp hs₁ with ⟨r₁, r₂, b₁, hr₁, hδ₁, hw₁, hw₁'⟩
      have hr₁_nil : r₁ = [] := by
        cases r₁ with
        | nil => rfl
        | cons y _ => exact False.elim (hr₁ y List.mem_cons_self)
      subst hr₁_nil
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw₁
      rcases hw₁ with ⟨rfl, rfl⟩
      simp only [List.nil_append] at hw₁'
      subst hw₁'
      have hq₁_ne : q₁ ≠ .qc := by
        cases x with
        | a =>
          have hq : q₁ = .qa := hδ₁
          simp [hq]
        | b =>
          have hq : q₁ = .qb := hδ₁
          simp [hq]
        | c => exact absurd rfl hx_ne
      rcases FAwntl.acceptsFrom_iff.mp hacc₁ with ⟨c, hsteps, hc⟩
      rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨⟨q₂, w₂⟩, hs₂, hrest₂⟩
      · exact absurd (FAwntl.isAcceptingConfig_iff.mp hc).1 (by simpa [ex5Automaton] using hq₁_ne)
      · rcases FAwntl.step_iff.mp hs₂ with ⟨s₁, s₂, b₂, -, hδ₂, hw₂, hw₂'⟩
        have hstep2 : b₂ ≠ .c ∧ q₂ = .q0 := by
          cases x with
          | a =>
            have hq : q₁ = .qa := hδ₁
            subst hq
            cases b₂ with
            | b => exact ⟨by decide, hδ₂⟩
            | a | c => simp [ex5Automaton] at hδ₂
          | b =>
            have hq : q₁ = .qb := hδ₁
            subst hq
            cases b₂ with
            | a => exact ⟨by decide, hδ₂⟩
            | b | c => simp [ex5Automaton] at hδ₂
          | c => exact absurd rfl hx_ne
        rcases hstep2 with ⟨hb₂_ne, rfl⟩
        dsimp only at hw₂ hw₂'
        subst hw₂'
        rcases split_erase_around_c hb₂_ne hw₂ with
          ⟨v'', hv'', hlen'', hcnt''⟩ | ⟨u', hu', hlen', hcnt'⟩
        · have hv''_c : Letter3.c ∉ v'' := by
            intro hc_mem
            have hpos : 0 < v''.count .c := List.count_pos_iff.mpr hc_mem
            have hzero : v'.count .c = 0 := List.count_eq_zero.mpr hv'
            have := hcnt'' .c
            omega
          have hacc'' : ex5Automaton.AcceptsFrom .q0 (v'' ++ .c :: u) := by
            rw [← hv'']
            exact FAwntl.acceptsFrom_iff.mpr ⟨c, hrest₂, hc⟩
          have hle := ih (v''.length + u.length) (by simp [← hn]; omega) hv''_c hu hacc'' rfl
          simp only [List.length_cons]
          omega
        · have hu'_c : Letter3.c ∉ u' := by
            intro hc_mem
            have hpos : 0 < u'.count .c := List.count_pos_iff.mpr hc_mem
            have hzero : u.count .c = 0 := List.count_eq_zero.mpr hu
            have := hcnt' .c
            omega
          have hacc' : ex5Automaton.AcceptsFrom .q0 (v' ++ .c :: u') := by
            rw [← hu']
            exact FAwntl.acceptsFrom_iff.mpr ⟨c, hrest₂, hc⟩
          have hle := ih (v'.length + u'.length) (by simp [← hn]; omega) hv' hu'_c hacc' rfl
          simp only [List.length_cons]
          omega

/-- Characterization of equal-length words `v c u` (`|v| = |u|`) in `ex5Automaton.language`
(`main.tex:446-447`): `v c u` is accepted iff `|v|_a = |u|_b` and `|v|_b = |u|_a`. -/
theorem ex5Automaton_language_eq_length_iff {v u : List Letter3}
    (hv : Letter3.c ∉ v) (hu : Letter3.c ∉ u) (hlen : v.length = u.length) :
    v ++ .c :: u ∈ ex5Automaton.language ↔
      v.count .a = u.count .b ∧ v.count .b = u.count .a := by
  rw [FAwntl.mem_language_of_unique_initial (q₀ := Ex5State.q0) (Set.mem_singleton _)
    (fun _ h ↦ h)]
  induction v generalizing u with
  | nil =>
    cases u with
    | nil =>
      refine ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ?_⟩
      have hs : ex5Automaton.Step (.q0, [.c]) (.qc, []) :=
        FAwntl.step_iff.mpr ⟨[], [], .c, by simp, Set.mem_singleton _, rfl, rfl⟩
      exact (FAwntl.acceptsFrom_nil_iff.mpr (Set.mem_singleton _)).of_step hs
    | cons _ _ => simp at hlen
  | cons x v' ih =>
    have hx_ne : x ≠ .c := fun h ↦ hv (h ▸ List.mem_cons_self)
    have hv' : Letter3.c ∉ v' := fun h ↦ hv (List.mem_cons_of_mem _ h)
    constructor
    · intro hacc
      have hvis : ∃ y ∈ (x :: v') ++ .c :: u, y ∉ ex5Automaton.tau .q0 :=
        ⟨x, List.mem_cons_self, by simp [ex5Automaton]⟩
      obtain ⟨q₁, w₁, hs₁, hacc₁⟩ := (FAwntl.acceptsFrom_iff_exists_step hvis).mp hacc
      rcases FAwntl.step_iff.mp hs₁ with ⟨r₁, r₂, b₁, hr₁, hδ₁, hw₁, hw₁'⟩
      have hr₁_nil : r₁ = [] := by
        cases r₁ with
        | nil => rfl
        | cons y _ => exact False.elim (hr₁ y List.mem_cons_self)
      subst hr₁_nil
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw₁
      rcases hw₁ with ⟨rfl, rfl⟩
      simp only [List.nil_append] at hw₁'
      subst hw₁'
      rcases FAwntl.acceptsFrom_iff.mp hacc₁ with ⟨c, hsteps, hc⟩
      rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨⟨q₂, w₂⟩, hs₂, hrest₂⟩
      · cases x with
        | a =>
          have hq : q₁ = .qa := hδ₁
          subst hq
          exact absurd (FAwntl.isAcceptingConfig_iff.mp hc).1 (by simp [ex5Automaton])
        | b =>
          have hq : q₁ = .qb := hδ₁
          subst hq
          exact absurd (FAwntl.isAcceptingConfig_iff.mp hc).1 (by simp [ex5Automaton])
        | c => exact absurd rfl hx_ne
      · rcases FAwntl.step_iff.mp hs₂ with ⟨s₁, s₂, b₂, -, hδ₂, hw₂, hw₂'⟩
        dsimp only at hw₂ hw₂'
        subst hw₂'
        have hpair : ((x = .a ∧ b₂ = .b) ∨ (x = .b ∧ b₂ = .a)) ∧ q₂ = .q0 := by
          cases x with
          | a =>
            have hq : q₁ = .qa := hδ₁
            subst hq
            cases b₂ with
            | b => exact ⟨Or.inl ⟨rfl, rfl⟩, hδ₂⟩
            | a | c => simp [ex5Automaton] at hδ₂
          | b =>
            have hq : q₁ = .qb := hδ₁
            subst hq
            cases b₂ with
            | a => exact ⟨Or.inr ⟨rfl, rfl⟩, hδ₂⟩
            | b | c => simp [ex5Automaton] at hδ₂
          | c => exact absurd rfl hx_ne
        rcases hpair with ⟨hxb, rfl⟩
        have hb₂_ne : b₂ ≠ .c := by rcases hxb with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
        rcases split_erase_around_c hb₂_ne hw₂ with
          ⟨v'', hv'', hlen'', hcnt''⟩ | ⟨u', hu', hlen', hcnt'⟩
        · have hv''_c : Letter3.c ∉ v'' := by
            intro hc_mem
            have hpos : 0 < v''.count .c := List.count_pos_iff.mpr hc_mem
            have hzero : v'.count .c = 0 := List.count_eq_zero.mpr hv'
            have := hcnt'' .c
            omega
          have hmem'' : v'' ++ .c :: u ∈ ex5Automaton.language := by
            rw [FAwntl.mem_language_of_unique_initial (q₀ := Ex5State.q0) (Set.mem_singleton _)
              (fun _ h ↦ h), ← hv'']
            exact FAwntl.acceptsFrom_iff.mpr ⟨c, hrest₂, hc⟩
          have hle := ex5Automaton_language_le_length hv''_c hu hmem''
          simp only [List.length_cons] at hlen
          omega
        · have hu'_c : Letter3.c ∉ u' := by
            intro hc_mem
            have hpos : 0 < u'.count .c := List.count_pos_iff.mpr hc_mem
            have hzero : u.count .c = 0 := List.count_eq_zero.mpr hu
            have := hcnt' .c
            omega
          have hacc' : ex5Automaton.AcceptsFrom .q0 (v' ++ .c :: u') := by
            rw [← hu']
            exact FAwntl.acceptsFrom_iff.mpr ⟨c, hrest₂, hc⟩
          have hlen_sub : v'.length = u'.length := by simp only [List.length_cons] at hlen; omega
          have hsub := (ih hv' hu'_c hlen_sub).mp hacc'
          have hca := hcnt' .a
          have hcb := hcnt' .b
          rcases hxb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, reduceCtorEq, beq_iff_eq,
              Nat.add_zero] at hca hcb ⊢
            omega
          · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, reduceCtorEq, beq_iff_eq,
              Nat.add_zero] at hca hcb ⊢
            omega
    · rintro ⟨hca, hcb⟩
      cases x with
      | c => exact absurd rfl hx_ne
      | a =>
        have hb_mem : Letter3.b ∈ u := by
          have hpos : 0 < u.count .b := by
            simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hca
            omega
          exact List.count_pos_iff.mp hpos
        obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem hb_mem
        have hu'_c : Letter3.c ∉ u₁ ++ u₂ := by
          intro hmem
          apply hu
          rcases List.mem_append.mp hmem with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        have hlen' : v'.length = (u₁ ++ u₂).length := by simp at hlen ⊢; omega
        have hcnt' : v'.count .a = (u₁ ++ u₂).count .b ∧ v'.count .b = (u₁ ++ u₂).count .a := by
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, reduceCtorEq, beq_iff_eq,
            Nat.add_zero, List.count_append] at hca hcb ⊢
          omega
        have hacc' := (ih hv' hu'_c hlen').mpr hcnt'
        have hs1 : ex5Automaton.Step (.q0, (.a :: v') ++ .c :: (u₁ ++ .b :: u₂))
            (.qa, v' ++ .c :: (u₁ ++ .b :: u₂)) :=
          FAwntl.step_iff.mpr
            ⟨[], v' ++ .c :: (u₁ ++ .b :: u₂), .a, by simp, Set.mem_singleton _, rfl, rfl⟩
        have hs2 : ex5Automaton.Step (.qa, v' ++ .c :: (u₁ ++ .b :: u₂))
            (.q0, v' ++ .c :: (u₁ ++ u₂)) := by
          refine FAwntl.step_iff.mpr ⟨v' ++ .c :: u₁, u₂, .b,
            fun y _ ↦ by cases y <;> simp [ex5Automaton],
            Set.mem_singleton _, by simp [List.append_assoc], by simp [List.append_assoc]⟩
        exact (hacc'.of_step hs2).of_step hs1
      | b =>
        have ha_mem : Letter3.a ∈ u := by
          have hpos : 0 < u.count .a := by
            simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hcb
            omega
          exact List.count_pos_iff.mp hpos
        obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem ha_mem
        have hu'_c : Letter3.c ∉ u₁ ++ u₂ := by
          intro hmem
          apply hu
          rcases List.mem_append.mp hmem with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        have hlen' : v'.length = (u₁ ++ u₂).length := by simp at hlen ⊢; omega
        have hcnt' : v'.count .a = (u₁ ++ u₂).count .b ∧ v'.count .b = (u₁ ++ u₂).count .a := by
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, reduceCtorEq, beq_iff_eq,
            Nat.add_zero, List.count_append] at hca hcb ⊢
          omega
        have hacc' := (ih hv' hu'_c hlen').mpr hcnt'
        have hs1 : ex5Automaton.Step (.q0, (.b :: v') ++ .c :: (u₁ ++ .a :: u₂))
            (.qb, v' ++ .c :: (u₁ ++ .a :: u₂)) :=
          FAwntl.step_iff.mpr
            ⟨[], v' ++ .c :: (u₁ ++ .a :: u₂), .b, by simp, Set.mem_singleton _, rfl, rfl⟩
        have hs2 : ex5Automaton.Step (.qb, v' ++ .c :: (u₁ ++ .a :: u₂))
            (.q0, v' ++ .c :: (u₁ ++ u₂)) := by
          refine FAwntl.step_iff.mpr ⟨v' ++ .c :: u₁, u₂, .a,
            fun y _ ↦ by cases y <;> simp [ex5Automaton],
            Set.mem_singleton _, by simp [List.append_assoc], by simp [List.append_assoc]⟩
        exact (hacc'.of_step hs2).of_step hs1

/-- Extract a finite indexed run (indexed on `ℕ`) from `A.Steps c₁ c₂`. -/
private lemma steps_to_indexed_run {Q α : Type*} {A : FAwntl Q α} {c₁ c₂ : Q × List α}
    (h : A.Steps c₁ c₂) :
    ∃ (L : ℕ) (run : ℕ → Q × List α),
      run 0 = c₁ ∧ run L = c₂ ∧
      ∀ t < L, A.Step (run t) (run (t + 1)) := by
  induction h with
  | refl =>
    exact ⟨0, fun _ ↦ c₁, rfl, rfl, fun t ht ↦ by omega⟩
  | @tail c₂ c₃ _ hstep ih =>
    rcases ih with ⟨L, run, h0, hlast, hsteps⟩
    refine ⟨L + 1, fun t ↦ if t = L + 1 then c₃ else run t, ?_, ?_, ?_⟩
    · simp [h0]
    · simp
    · intro t ht
      by_cases htl : t = L
      · subst htl
        have hne : t ≠ t + 1 := by omega
        simp only [hne, ↓reduceIte, hlast]
        exact hstep
      · have h1 : t ≠ L + 1 := by omega
        have h2 : t + 1 ≠ L + 1 := by omega
        simp only [h1, h2, ↓reduceIte]
        exact hsteps t (by omega)

/-- Reconstruct `A.Steps` from a subsegment of an indexed run. -/
private lemma steps_of_indexed_run {Q α : Type*} {A : FAwntl Q α} {L : ℕ}
    (run : ℕ → Q × List α)
    (hsteps : ∀ t < L, A.Step (run t) (run (t + 1))) :
    ∀ (i j : ℕ), i ≤ j → j ≤ L → A.Steps (run i) (run j) := by
  intro i j hij hj
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    exact .refl
  | succ j ih =>
    by_cases hlt : i ≤ j
    · exact (ih hlt (by omega)).tail (hsteps j (by omega))
    · have hij_eq : i = j + 1 := by omega
      subst hij_eq
      exact .refl

/-- Example 5 (`main.tex:449-460`): `ex5Automaton.language` cannot be accepted by any NFAwtl. -/
theorem ex5Automaton_language_not_isNFAwtlLanguage :
    ¬ IsNFAwtlLanguage ex5Automaton.language := by
  classical
  intro hNFA
  rcases isNFAwtlLanguage_iff.mp hNFA with ⟨Q, hfinQ, B, hB, hlang⟩
  have hdisj : B.IsDisjoint := FAwntl.isNFAwtl_iff.mp hB
  let _ : Fintype Q := Fintype.ofFinite Q
  let n := Fintype.card Q
  let k := 2 * n + 1
  let w : List Letter3 :=
    List.replicate k .a ++ List.replicate k .b ++ .c :: (List.replicate k .a ++ List.replicate k .b)
  have hw_ex5 : w ∈ ex5Automaton.language := by
    refine (ex5Automaton_language_eq_length_iff (v := List.replicate k .a ++ List.replicate k .b)
      (u := List.replicate k .a ++ List.replicate k .b) ?_ ?_ rfl).mpr ?_
    · simp
    · simp
    · simp [List.count_replicate]
  have hw_B : w ∈ B.language := by rwa [hlang]
  rcases FAwntl.mem_language_iff.mp hw_B with ⟨q₀, hq₀, hacc_w⟩
  rcases FAwntl.acceptsFrom_iff.mp hacc_w with ⟨c_acc, hsteps, hacc_c⟩
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨q₀⟩
  obtain ⟨L, run, hrun0, hrunL, hrun_step⟩ := steps_to_indexed_run hsteps
  let m := min L n
  have hmL_le : m ≤ L := Nat.min_le_left L n
  have hmn_le : m ≤ n := Nat.min_le_right L n
  have hprefix_step : ∀ (t : ℕ), t < m → ∀ (ia ib : ℕ), ia + ib = t →
      (run t).2 =
        List.replicate (k - ia) .a ++ List.replicate (k - ib) .b ++
          .c :: (List.replicate k .a ++ List.replicate k .b) →
      (Letter3.a ∉ B.tau (run t).1 ∧
        (run (t + 1)).1 ∈ B.delta (run t).1 .a ∧
        (run (t + 1)).2 =
          List.replicate (k - (ia + 1)) .a ++ List.replicate (k - ib) .b ++
            .c :: (List.replicate k .a ++ List.replicate k .b)) ∨
      (Letter3.a ∈ B.tau (run t).1 ∧
        Letter3.b ∉ B.tau (run t).1 ∧
        (run (t + 1)).1 ∈ B.delta (run t).1 .b ∧
        (run (t + 1)).2 =
          List.replicate (k - ia) .a ++ List.replicate (k - (ib + 1)) .b ++
            .c :: (List.replicate k .a ++ List.replicate k .b)) ∨
      (Letter3.a ∈ B.tau (run t).1 ∧
        Letter3.b ∈ B.tau (run t).1 ∧
        Letter3.c ∉ B.tau (run t).1 ∧
        (run (t + 1)).1 ∈ B.delta (run t).1 .c ∧
        (run (t + 1)).2 =
          List.replicate (k - ia) .a ++ List.replicate (k - ib) .b ++
            (List.replicate k .a ++ List.replicate k .b)) := by
    intro t ht ia ib hsum htape
    have hst := hrun_step t (by omega)
    rcases (FAwntl.step_iff_first_visible hdisj).mp hst with ⟨u, v, x, hu, hx, hδ, h1, h2⟩
    have hka : 1 ≤ k - ia := by omega
    have hkb : 1 ≤ k - ib := by omega
    rw [htape] at h1
    by_cases ha : Letter3.a ∈ B.tau (run t).1
    · by_cases hb : Letter3.b ∈ B.tau (run t).1
      · have hsplit := FAwntl.split_first_not_mem_unique
          (S := B.tau (run t).1) hu hx
          (u₂ := List.replicate (k - ia) .a ++ List.replicate (k - ib) .b)
          (b₂ := .c) (v₂ := List.replicate k .a ++ List.replicate k .b)
          (fun y hy ↦ by
            simp only [List.mem_append, List.mem_replicate] at hy
            rcases hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption)
          (by
            intro hc
            have hall : ∀ y ∈ u ++ x :: v, y ∈ B.tau (run t).1 := by
              rw [← h1]
              intro y hy
              simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hy
              rcases hy with (⟨-, rfl⟩ | ⟨-, rfl⟩) | rfl | (⟨-, rfl⟩ | ⟨-, rfl⟩) <;> assumption
            exact hx (hall x (List.mem_append_right u List.mem_cons_self)))
          h1.symm
        rcases hsplit with ⟨rfl, rfl, rfl⟩
        exact Or.inr (Or.inr ⟨ha, hb, hx, hδ, h2⟩)
      · have hkb_eq : k - ib = (k - (ib + 1)) + 1 := by omega
        have hrep_b : List.replicate (k - ib) Letter3.b =
            .b :: List.replicate (k - (ib + 1)) .b := by
          rw [hkb_eq, List.replicate_succ]
        have h1' : List.replicate (k - ia) Letter3.a ++
            Letter3.b :: (List.replicate (k - (ib + 1)) .b ++
              .c :: (List.replicate k .a ++ List.replicate k .b)) = u ++ x :: v := by
          rw [← h1, hrep_b]
          simp [List.append_assoc]
        have hsplit := FAwntl.split_first_not_mem_unique
          (S := B.tau (run t).1) hu hx
          (u₂ := List.replicate (k - ia) .a) (b₂ := .b)
          (v₂ := List.replicate (k - (ib + 1)) .b ++
            .c :: (List.replicate k .a ++ List.replicate k .b))
          (fun y hy ↦ by rcases List.mem_replicate.mp hy with ⟨-, rfl⟩; exact ha)
          hb h1'.symm
        rcases hsplit with ⟨rfl, rfl, rfl⟩
        exact Or.inr (Or.inl ⟨ha, hb, hδ, by simpa [List.append_assoc] using h2⟩)
    · have hka_eq : k - ia = (k - (ia + 1)) + 1 := by omega
      have hrep_a : List.replicate (k - ia) Letter3.a =
          .a :: List.replicate (k - (ia + 1)) .a := by
        rw [hka_eq, List.replicate_succ]
      have h1' : ([] : List Letter3) ++ Letter3.a ::
          (List.replicate (k - (ia + 1)) .a ++ List.replicate (k - ib) .b ++
            .c :: (List.replicate k .a ++ List.replicate k .b)) = u ++ x :: v := by
        rw [← h1, hrep_a]
        simp [List.append_assoc]
      have hsplit := FAwntl.split_first_not_mem_unique
        (S := B.tau (run t).1) hu hx
        (u₂ := []) (b₂ := .a)
        (v₂ := List.replicate (k - (ia + 1)) .a ++ List.replicate (k - ib) .b ++
          .c :: (List.replicate k .a ++ List.replicate k .b))
        (by simp) ha h1'.symm
      rcases hsplit with ⟨rfl, rfl, rfl⟩
      exact Or.inl ⟨ha, hδ, by simpa using h2⟩
  have htrack : ∀ s ≤ m,
      (∃ (ia ib : ℕ → ℕ),
        ia 0 = 0 ∧ ib 0 = 0 ∧
        (∀ t ≤ s, ia t + ib t = t ∧
          (run t).2 =
            List.replicate (k - ia t) .a ++ List.replicate (k - ib t) .b ++
              .c :: (List.replicate k .a ++ List.replicate k .b)) ∧
        ∀ t < s,
          (ia (t + 1) = ia t + 1 ∧ ib (t + 1) = ib t ∧
            Letter3.a ∉ B.tau (run t).1 ∧ (run (t + 1)).1 ∈ B.delta (run t).1 .a) ∨
          (ia (t + 1) = ia t ∧ ib (t + 1) = ib t + 1 ∧
            Letter3.a ∈ B.tau (run t).1 ∧ Letter3.b ∉ B.tau (run t).1 ∧
            (run (t + 1)).1 ∈ B.delta (run t).1 .b)) ∨
      (∃ (t₀ : ℕ) (_ : t₀ < s) (ia ib : ℕ → ℕ),
        ia 0 = 0 ∧ ib 0 = 0 ∧
        (∀ t ≤ t₀, ia t + ib t = t) ∧
        (∀ t < t₀,
          (ia (t + 1) = ia t + 1 ∧ ib (t + 1) = ib t ∧
            Letter3.a ∉ B.tau (run t).1 ∧ (run (t + 1)).1 ∈ B.delta (run t).1 .a) ∨
          (ia (t + 1) = ia t ∧ ib (t + 1) = ib t + 1 ∧
            Letter3.a ∈ B.tau (run t).1 ∧ Letter3.b ∉ B.tau (run t).1 ∧
            (run (t + 1)).1 ∈ B.delta (run t).1 .b)) ∧
        (run (t₀ + 1)).1 ∈ B.delta (run t₀).1 .c ∧
        (run (t₀ + 1)).2 =
          List.replicate (k - ia t₀) .a ++ List.replicate (k - ib t₀) .b ++
            (List.replicate k .a ++ List.replicate k .b)) := by
    intro s hs
    induction s with
    | zero =>
      refine Or.inl ⟨fun _ ↦ 0, fun _ ↦ 0, rfl, rfl, ?_, fun t ht ↦ by omega⟩
      intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      exact ⟨rfl, by simpa [w] using congrArg Prod.snd hrun0⟩
    | succ s ih =>
      rcases ih (by omega) with
        ⟨ia, ib, hia0, hib0, hinv, hst⟩ | ⟨t₀, ht₀, ia, ib, hia0, hib0, hsum, hst, hδc, htc⟩
      · have hlast := hinv s (le_refl s)
        rcases hprefix_step s (by omega) (ia s) (ib s) hlast.1 hlast.2 with
          ⟨hna, hδa, ht_a⟩ | ⟨ha, hnb, hδb, ht_b⟩ | ⟨-, -, -, hδc, ht_c⟩
        · let ia' := fun t ↦ if t = s + 1 then ia s + 1 else ia t
          let ib' := fun t ↦ if t = s + 1 then ib s else ib t
          refine Or.inl ⟨ia', ib', by simp [ia', hia0], by simp [ib', hib0], ?_, ?_⟩
          · intro t ht
            by_cases hts : t = s + 1
            · subst hts; simp only [ia', ib', ↓reduceIte]; exact ⟨by omega, ht_a⟩
            · simp only [ia', ib', hts, ↓reduceIte]; exact hinv t (by omega)
          · intro t ht
            by_cases hts : t = s
            · subst hts
              have hne : t ≠ t + 1 := by omega
              left
              simp only [ia', ib', ↓reduceIte, hne]
              exact ⟨trivial, trivial, hna, hδa⟩
            · have h1 : t ≠ s + 1 := by omega
              have h2 : t + 1 ≠ s + 1 := by omega
              simp only [ia', ib', h1, h2, ↓reduceIte]
              exact hst t (by omega)
        · let ia' := fun t ↦ if t = s + 1 then ia s else ia t
          let ib' := fun t ↦ if t = s + 1 then ib s + 1 else ib t
          refine Or.inl ⟨ia', ib', by simp [ia', hia0], by simp [ib', hib0], ?_, ?_⟩
          · intro t ht
            by_cases hts : t = s + 1
            · subst hts; simp only [ia', ib', ↓reduceIte]; exact ⟨by omega, ht_b⟩
            · simp only [ia', ib', hts, ↓reduceIte]; exact hinv t (by omega)
          · intro t ht
            by_cases hts : t = s
            · subst hts
              have hne : t ≠ t + 1 := by omega
              right
              simp only [ia', ib', ↓reduceIte, hne]
              exact ⟨trivial, trivial, ha, hnb, hδb⟩
            · have h1 : t ≠ s + 1 := by omega
              have h2 : t + 1 ≠ s + 1 := by omega
              simp only [ia', ib', h1, h2, ↓reduceIte]
              exact hst t (by omega)
        · exact Or.inr ⟨s, Nat.lt_succ_self s, ia, ib, hia0, hib0, fun t ht ↦ (hinv t ht).1,
            hst, hδc, ht_c⟩
      · exact Or.inr ⟨t₀, Nat.lt_succ_of_lt ht₀, ia, ib, hia0, hib0, hsum, hst, hδc, htc⟩
  have hmono_fn : ∀ (s : ℕ) (ia ib : ℕ → ℕ),
      (∀ t < s, (ia (t + 1) = ia t + 1 ∧ ib (t + 1) = ib t) ∨
        (ia (t + 1) = ia t ∧ ib (t + 1) = ib t + 1)) →
      ∀ i j, i ≤ j → j ≤ s → ia i ≤ ia j ∧ ib i ≤ ib j := by
    intro s ia ib hstep i j hij hj
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨le_refl _, le_refl _⟩
    | succ j ih =>
      by_cases hlt : i ≤ j
      · have h1 := ih hlt (by omega)
        rcases hstep j (by omega) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
      · have hij_eq : i = j + 1 := by omega
        subst hij_eq
        exact ⟨le_refl _, le_refl _⟩
  have hreplay : ∀ (s : ℕ), s ≤ m → ∀ (ia ib : ℕ → ℕ), ia 0 = 0 → ib 0 = 0 →
      (∀ t < s,
        (ia (t + 1) = ia t + 1 ∧ ib (t + 1) = ib t ∧
          Letter3.a ∉ B.tau (run t).1 ∧ (run (t + 1)).1 ∈ B.delta (run t).1 .a) ∨
        (ia (t + 1) = ia t ∧ ib (t + 1) = ib t + 1 ∧
          Letter3.a ∈ B.tau (run t).1 ∧ Letter3.b ∉ B.tau (run t).1 ∧
          (run (t + 1)).1 ∈ B.delta (run t).1 .b)) →
      ∀ (pa pb : ℕ) (suf : List Letter3), ia s ≤ pa → ib s ≤ pb →
      ∀ r ≤ s,
        B.Steps (q₀, List.replicate pa .a ++ List.replicate pb .b ++ suf)
          ((run r).1, List.replicate (pa - ia r) .a ++ List.replicate (pb - ib r) .b ++ suf) := by
    intro s hs ia ib hia0 hib0 hst pa pb suf hpa hpb r hr
    have hmon := hmono_fn s ia ib (fun t ht ↦ by
      rcases hst t ht with ⟨ha, hb, -, -⟩ | ⟨ha, hb, -, -, -⟩
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hb⟩)
    induction r with
    | zero =>
      have hq0_eq : (run 0).1 = q₀ := congrArg Prod.fst hrun0
      rw [hq0_eq, hia0, hib0, Nat.sub_zero, Nat.sub_zero]
    | succ r ih =>
      have hprev := ih (by omega)
      have hle_last := hmon (r + 1) s hr (le_refl s)
      refine hprev.tail ?_
      rcases hst r (by omega) with ⟨ha_eq, hb_eq, -, hδa⟩ | ⟨ha_eq, hb_eq, ha_tau, -, hδb⟩
      · have hsub_a : pa - ia r = (pa - ia (r + 1)) + 1 := by omega
        refine FAwntl.step_iff.mpr ⟨[], List.replicate (pa - ia (r + 1)) .a ++
          List.replicate (pb - ib (r + 1)) .b ++ suf, .a, by simp, hδa, ?_, rfl⟩
        rw [hsub_a, hb_eq, List.replicate_succ]
        simp [List.append_assoc]
      · have hsub_b : pb - ib r = (pb - ib (r + 1)) + 1 := by omega
        refine FAwntl.step_iff.mpr ⟨List.replicate (pa - ia r) .a,
          List.replicate (pb - ib (r + 1)) .b ++ suf, .b,
          fun y hy ↦ by rcases List.mem_replicate.mp hy with ⟨-, rfl⟩; exact ha_tau,
          hδb, ?_, ?_⟩
        · rw [hsub_b, List.replicate_succ]
          simp [List.append_assoc]
        · simp [ha_eq, List.append_assoc]
  rcases htrack m (le_refl m) with
    ⟨ia, ib, hia0, hib0, hinv, hst⟩ | ⟨t₀, ht₀, ia, ib, hia0, hib0, hsum, hst, hδc, htc⟩
  · by_cases hLn : L ≤ n
    · have hmL : m = L := Nat.min_eq_left hLn
      have hlast_inv := hinv m (le_refl m)
      have hlast_tape : (run L).2 =
          List.replicate (k - ia m) .a ++ List.replicate (k - ib m) .b ++
            .c :: (List.replicate k .a ++ List.replicate k .b) := by
        simpa [hmL] using hlast_inv.2
      have hall_tau : ∀ x : Letter3, x ∈ B.tau (run L).1 := by
        have haccL : B.IsAcceptingConfig (run L) := by rwa [hrunL]
        intro x
        apply (FAwntl.isAcceptingConfig_iff.mp haccL).2 x
        rw [hlast_tape]
        cases x with
        | a =>
          exact List.mem_append_left _
            (List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
        | b =>
          exact List.mem_append_left _
            (List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
        | c =>
          exact List.mem_append_right _ List.mem_cons_self
      let w' : List Letter3 :=
        List.replicate (k - 1) .a ++ List.replicate k .b ++
          .c :: (List.replicate k .a ++ List.replicate k .b)
      have hsteps' : B.Steps (q₀, w')
          ((run m).1,
            List.replicate (k - 1 - ia m) .a ++ List.replicate (k - ib m) .b ++
              .c :: (List.replicate k .a ++ List.replicate k .b)) :=
        hreplay m (le_refl m) ia ib hia0 hib0 hst (k - 1) k
          (.c :: (List.replicate k .a ++ List.replicate k .b))
          (by omega) (by omega) m (le_refl m)
      have haccL : (run m).1 ∈ B.accept := by
        have h : (run L).1 ∈ B.accept := by
          rw [hrunL]
          exact (FAwntl.isAcceptingConfig_iff.mp hacc_c).1
        rwa [hmL]
      have htauL : ∀ x, x ∈ B.tau (run m).1 := by rwa [hmL]
      have hw'_in : w' ∈ ex5Automaton.language := by
        rw [← hlang]
        exact FAwntl.mem_language_iff.mpr ⟨q₀, hq₀, FAwntl.acceptsFrom_iff.mpr
          ⟨_, hsteps', FAwntl.isAcceptingConfig_iff.mpr ⟨haccL, fun x _ ↦ htauL x⟩⟩⟩
      have hle := ex5Automaton_language_le_length
        (v := List.replicate (k - 1) .a ++ List.replicate k .b)
        (u := List.replicate k .a ++ List.replicate k .b) (by simp) (by simp) hw'_in
      simp at hle
      omega
    · push Not at hLn
      have hmn : m = n := Nat.min_eq_right (Nat.le_of_lt hLn)
      have hcard : Fintype.card Q < Fintype.card (Fin (n + 1)) := by simp [n]
      obtain ⟨r₁, r₂, hne, heq_q⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun t : Fin (n + 1) ↦ (run t.1).1) hcard
      wlog hlt : r₁.1 < r₂.1 generalizing r₁ r₂
      · exact this r₂ r₁ hne.symm heq_q.symm (by omega)
      have hmon := hmono_fn m ia ib (fun t ht ↦ by
        rcases hst t ht with ⟨ha, hb, -, -⟩ | ⟨ha, hb, -, -, -⟩
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hb⟩) r₁.1 r₂.1 (Nat.le_of_lt hlt) (by omega)
      let di := ia r₂.1 - ia r₁.1
      let dj := ib r₂.1 - ib r₁.1
      have hsum1 := (hinv r₁.1 (by omega)).1
      have hsum2 := (hinv r₂.1 (by omega)).1
      have hlast_sum := (hinv m (le_refl m)).1
      have hdi_dj_pos : 0 < di + dj := by omega
      let w' : List Letter3 :=
        List.replicate (k - di) .a ++ List.replicate (k - dj) .b ++
          .c :: (List.replicate k .a ++ List.replicate k .b)
      have hsteps1 : B.Steps (q₀, w')
          ((run r₁.1).1,
            List.replicate (k - di - ia r₁.1) .a ++ List.replicate (k - dj - ib r₁.1) .b ++
              .c :: (List.replicate k .a ++ List.replicate k .b)) :=
        hreplay m (le_refl m) ia ib hia0 hib0 hst (k - di) (k - dj)
          (.c :: (List.replicate k .a ++ List.replicate k .b))
          (by omega) (by omega) r₁.1 (by omega)
      have hcfg_eq : ((run r₁.1).1,
            List.replicate (k - di - ia r₁.1) .a ++ List.replicate (k - dj - ib r₁.1) .b ++
              .c :: (List.replicate k .a ++ List.replicate k .b)) = run r₂.1 := by
        refine Prod.ext heq_q ?_
        rw [(hinv r₂.1 (by omega)).2]
        have hka_eq : k - di - ia r₁.1 = k - ia r₂.1 := by dsimp only [di]; omega
        have hkb_eq : k - dj - ib r₁.1 = k - ib r₂.1 := by dsimp only [dj]; omega
        rw [hka_eq, hkb_eq]
      rw [hcfg_eq] at hsteps1
      have hsteps2 : B.Steps (run r₂.1) c_acc := by
        rw [← hrunL]
        exact steps_of_indexed_run run hrun_step r₂.1 L (by omega) (le_refl L)
      have hw'_in : w' ∈ ex5Automaton.language := by
        rw [← hlang]
        exact FAwntl.mem_language_iff.mpr ⟨q₀, hq₀,
          FAwntl.acceptsFrom_iff.mpr ⟨c_acc, hsteps1.trans hsteps2, hacc_c⟩⟩
      have hle := ex5Automaton_language_le_length
        (v := List.replicate (k - di) .a ++ List.replicate (k - dj) .b)
        (u := List.replicate k .a ++ List.replicate k .b) (by simp) (by simp) hw'_in
      simp at hle
      omega
  · let ia0 := ia t₀
    let ib0 := ib t₀
    let u'' : List Letter3 :=
      List.replicate (k - ia0) .a ++ List.replicate (k - ib0) .b ++
        (List.replicate k .a ++ List.replicate k .b)
    let w'' : List Letter3 := List.replicate ia0 .a ++ List.replicate ib0 .b ++ .c :: u''
    have hsteps1 : B.Steps (q₀, w'')
        ((run t₀).1, List.replicate (ia0 - ia t₀) .a ++ List.replicate (ib0 - ib t₀) .b ++
          .c :: u'') :=
      hreplay t₀ (by omega) ia ib hia0 hib0 hst ia0 ib0 (.c :: u'')
        (le_refl ia0) (le_refl ib0) t₀ (le_refl t₀)
    have hsub_zero : List.replicate (ia0 - ia t₀) .a ++ List.replicate (ib0 - ib t₀) .b ++
        .c :: u'' = .c :: u'' := by
      simp [ia0, ib0]
    rw [hsub_zero] at hsteps1
    have hstep_c : B.Step ((run t₀).1, .c :: u'') (run (t₀ + 1)) :=
      FAwntl.step_iff.mpr ⟨[], u'', .c, by simp, hδc, rfl, htc⟩
    have hsteps2 : B.Steps (run (t₀ + 1)) c_acc := by
      rw [← hrunL]
      exact steps_of_indexed_run run hrun_step (t₀ + 1) L (by omega) (le_refl L)
    have hw''_in : w'' ∈ ex5Automaton.language := by
      rw [← hlang]
      exact FAwntl.mem_language_iff.mpr ⟨q₀, hq₀,
        FAwntl.acceptsFrom_iff.mpr ⟨c_acc, (hsteps1.tail hstep_c).trans hsteps2, hacc_c⟩⟩
    have hle := ex5Automaton_language_le_length
      (v := List.replicate ia0 .a ++ List.replicate ib0 .b) (u := u'')
      (by simp) (by simp [u'']) hw''_in
    have hsum0 : ia0 + ib0 = t₀ := hsum t₀ (le_refl t₀)
    simp only [u'', List.length_append, List.length_replicate] at hle
    omega

/-- Proposition 7 (`main.tex:475-478`): the class of NFAwtl languages is a proper subclass of
NFAwntl languages, and the class of DFAwtl languages is a proper subclass of DFAwntl languages. -/
theorem proposition_strict_hierarchy.{u} :
    (∀ {α : Type u} (L : Language α), IsNFAwtlLanguage L → IsNFAwntlLanguage L) ∧
    (∃ L : Language Letter3, IsNFAwntlLanguage L ∧ ¬ IsNFAwtlLanguage L) ∧
    (∀ {α : Type u} (L : Language α), IsDFAwtlLanguage L → IsDFAwntlLanguage L) ∧
    (∃ L : Language Letter3, IsDFAwntlLanguage L ∧ ¬ IsDFAwtlLanguage L) :=
  ⟨fun _ h ↦ isNFAwntlLanguage_of_isNFAwtlLanguage h,
   ⟨ex5Automaton.language,
     isNFAwntlLanguage_of_isDFAwntlLanguage ex5Automaton_language_isDFAwntlLanguage,
     ex5Automaton_language_not_isNFAwtlLanguage⟩,
   fun _ h ↦ isDFAwntlLanguage_of_isDFAwtlLanguage h,
   ⟨ex5Automaton.language, ex5Automaton_language_isDFAwntlLanguage,
     fun h ↦ ex5Automaton_language_not_isNFAwtlLanguage (isNFAwtlLanguage_of_isDFAwtlLanguage h)⟩⟩

end Example5

/-! ### Theorem 1 and Proposition 9 (`main.tex:517-520`, `main.tex:599-601`) -/

section Theorem1AndProp9

/-- Intersection of two regular languages is regular (product DFA). -/
private lemma isRegular_inf {α : Type*} {L₁ L₂ : Language α}
    (h₁ : L₁.IsRegular) (h₂ : L₂.IsRegular) : (L₁ ⊓ L₂).IsRegular := by
  rcases h₁ with ⟨σ₁, hσ₁, M₁, rfl⟩
  rcases h₂ with ⟨σ₂, hσ₂, M₂, rfl⟩
  let M : DFA α (σ₁ × σ₂) :=
    { step := fun s x ↦ (M₁.step s.1 x, M₂.step s.2 x)
      start := (M₁.start, M₂.start)
      accept := { s | s.1 ∈ M₁.accept ∧ s.2 ∈ M₂.accept } }
  have heval : ∀ (q₁ : σ₁) (q₂ : σ₂) (w : List α),
      M.evalFrom (q₁, q₂) w = (M₁.evalFrom q₁ w, M₂.evalFrom q₂ w) := by
    intro q₁ q₂ w
    induction w generalizing q₁ q₂ with
    | nil => rfl
    | cons x v ih =>
      simp only [DFA.evalFrom_cons]
      exact ih (M₁.step q₁ x) (M₂.step q₂ x)
  refine ⟨σ₁ × σ₂, inferInstance, M, ?_⟩
  ext w
  simp [DFA.mem_accepts, DFA.eval, heval, M, Language.mem_inf]

/-- `ex3Automaton.language` is not regular. -/
theorem ex3Automaton_language_not_isRegular : ¬ ex3Automaton.language.IsRegular := by
  intro hreg
  have hinter : (ex3Automaton.language ⊓ adcbStarLang).IsRegular :=
    isRegular_inf hreg adcbStarLang_isRegular
  rw [ex3Automaton_language_inf_adcbStar] at hinter
  exact andncnbnLang_not_isRegular hinter

/-- Theorem 1 (`main.tex:517-520`): the language classes accepted by NFAwntl and DFAwntl properly
include the class of regular languages, and both are incomparable to each of `detLIN`, `2detLIN`,
linear context-free, deterministic context-free, and context-free languages. -/
theorem theorem_hierarchy_and_incomparability.{u} :
    -- Proper inclusion of regular languages in DFAwntl and NFAwntl
    ((∀ {α : Type u} (R : Language α), R.IsRegular → IsDFAwntlLanguage R ∧ IsNFAwntlLanguage R) ∧
     (∃ L : Language Letter4, IsDFAwntlLanguage L ∧ IsNFAwntlLanguage L ∧ ¬ L.IsRegular)) ∧
    -- Incomparability with `detLIN`
    ((∃ L : Language Letter4, IsDFAwntlLanguage L ∧ IsNFAwntlLanguage L ∧ ¬ IsDetLinear L) ∧
     (∃ L : Language Letter2, IsDetLinear L ∧ ¬ IsDFAwntlLanguage L ∧ ¬ IsNFAwntlLanguage L)) ∧
    -- Incomparability with `2detLIN`
    ((∃ L : Language Letter4, IsDFAwntlLanguage L ∧ IsNFAwntlLanguage L ∧ ¬ IsTwoDetLin L) ∧
     (∃ L : Language Letter2, IsTwoDetLin L ∧ ¬ IsDFAwntlLanguage L ∧ ¬ IsNFAwntlLanguage L)) ∧
    -- Incomparability with linear context-free languages
    ((∃ L : Language Letter4,
        IsDFAwntlLanguage L ∧ IsNFAwntlLanguage L ∧ ¬ IsLinearContextFree L) ∧
     (∃ L : Language Letter2,
        IsLinearContextFree L ∧ ¬ IsDFAwntlLanguage L ∧ ¬ IsNFAwntlLanguage L)) ∧
    -- Incomparability with deterministic context-free languages
    ((∃ L : Language Letter4,
        IsDFAwntlLanguage L ∧ IsNFAwntlLanguage L ∧
        ¬ Cslib.Language.IsDeterministicContextFree L) ∧
     (∃ L : Language Letter2,
        Cslib.Language.IsDeterministicContextFree L ∧
        ¬ IsDFAwntlLanguage L ∧ ¬ IsNFAwntlLanguage L)) ∧
    -- Incomparability with context-free languages
    ((∃ L : Language Letter4, IsDFAwntlLanguage L ∧ IsNFAwntlLanguage L ∧ ¬ L.IsContextFree) ∧
     (∃ L : Language Letter2,
        L.IsContextFree ∧ ¬ IsDFAwntlLanguage L ∧ ¬ IsNFAwntlLanguage L)) := by
  have hex3_dfa : IsDFAwntlLanguage ex3Automaton.language :=
    isDFAwntlLanguage_of_isDFAwtlLanguage
      (isDFAwtlLanguage_of_isSFAwtlLanguage ex3Automaton_language_isSFAwtlLanguage)
  have hex3_nfa : IsNFAwntlLanguage ex3Automaton.language :=
    isNFAwntlLanguage_of_isDFAwntlLanguage hex3_dfa
  have hanbn_not_dfa : ¬ IsDFAwntlLanguage anbnLang :=
    fun h ↦ anbnLang_not_isNFAwntlLanguage (isNFAwntlLanguage_of_isDFAwntlLanguage h)
  refine ⟨⟨fun _ h ↦ ⟨isDFAwntlLanguage_of_isRegular h, isNFAwntlLanguage_of_isRegular h⟩,
      ⟨ex3Automaton.language, hex3_dfa, hex3_nfa, ex3Automaton_language_not_isRegular⟩⟩,
    ⟨⟨ex3Automaton.language, hex3_dfa, hex3_nfa,
        fun h ↦ ex3Automaton_language_not_isContextFree (isContextFree_of_isDetLinear h)⟩,
      ⟨anbnLang, anbnLang_isDetLinear, hanbn_not_dfa, anbnLang_not_isNFAwntlLanguage⟩⟩,
    ⟨⟨ex3Automaton.language, hex3_dfa, hex3_nfa,
        fun h ↦ ex3Automaton_language_not_isContextFree
          (isContextFree_of_isLinearContextFree (isLinearContextFree_of_isTwoDetLin h))⟩,
      ⟨anbnLang, anbnLang_isTwoDetLin, hanbn_not_dfa, anbnLang_not_isNFAwntlLanguage⟩⟩,
    ⟨⟨ex3Automaton.language, hex3_dfa, hex3_nfa,
        fun h ↦ ex3Automaton_language_not_isContextFree (isContextFree_of_isLinearContextFree h)⟩,
      ⟨anbnLang, anbnLang_isLinearContextFree, hanbn_not_dfa, anbnLang_not_isNFAwntlLanguage⟩⟩,
    ⟨⟨ex3Automaton.language, hex3_dfa, hex3_nfa,
        fun h ↦ ex3Automaton_language_not_isContextFree
          (isContextFree_of_isDeterministicContextFree h)⟩,
      ⟨anbnLang, anbnLang_isDeterministicContextFree, hanbn_not_dfa,
        anbnLang_not_isNFAwntlLanguage⟩⟩,
    ⟨⟨ex3Automaton.language, hex3_dfa, hex3_nfa, ex3Automaton_language_not_isContextFree⟩,
      ⟨anbnLang, anbnLang_isContextFree, hanbn_not_dfa, anbnLang_not_isNFAwntlLanguage⟩⟩⟩

/-- Proposition 9 (`main.tex:599-601`): the language classes accepted by NFAwntl, DFAwntl, and
DFAwtl are not closed under intersection with regular languages, and hence are not closed under
intersection. -/
theorem proposition_not_closed_under_inter :
    (∃ (L R : Language Letter4),
      IsNFAwntlLanguage L ∧ R.IsRegular ∧ ¬ IsNFAwntlLanguage (L ⊓ R)) ∧
    (∃ (L₁ L₂ : Language Letter4),
      IsNFAwntlLanguage L₁ ∧ IsNFAwntlLanguage L₂ ∧ ¬ IsNFAwntlLanguage (L₁ ⊓ L₂)) ∧
    (∃ (L R : Language Letter4),
      IsDFAwntlLanguage L ∧ R.IsRegular ∧ ¬ IsDFAwntlLanguage (L ⊓ R)) ∧
    (∃ (L₁ L₂ : Language Letter4),
      IsDFAwntlLanguage L₁ ∧ IsDFAwntlLanguage L₂ ∧ ¬ IsDFAwntlLanguage (L₁ ⊓ L₂)) ∧
    (∃ (L R : Language Letter4),
      IsDFAwtlLanguage L ∧ R.IsRegular ∧ ¬ IsDFAwtlLanguage (L ⊓ R)) ∧
    (∃ (L₁ L₂ : Language Letter4),
      IsDFAwtlLanguage L₁ ∧ IsDFAwtlLanguage L₂ ∧ ¬ IsDFAwtlLanguage (L₁ ⊓ L₂)) := by
  have hex3_dfawtl : IsDFAwtlLanguage ex3Automaton.language :=
    isDFAwtlLanguage_of_isSFAwtlLanguage ex3Automaton_language_isSFAwtlLanguage
  have hex3_dfawntl : IsDFAwntlLanguage ex3Automaton.language :=
    isDFAwntlLanguage_of_isDFAwtlLanguage hex3_dfawtl
  have hex3_nfawntl : IsNFAwntlLanguage ex3Automaton.language :=
    isNFAwntlLanguage_of_isDFAwntlLanguage hex3_dfawntl
  have hadcb_dfawtl : IsDFAwtlLanguage adcbStarLang :=
    isDFAwtlLanguage_of_isRegular adcbStarLang_isRegular
  have hadcb_dfawntl : IsDFAwntlLanguage adcbStarLang :=
    isDFAwntlLanguage_of_isRegular adcbStarLang_isRegular
  have hadcb_nfawntl : IsNFAwntlLanguage adcbStarLang :=
    isNFAwntlLanguage_of_isRegular adcbStarLang_isRegular
  have hnot_nfa : ¬ IsNFAwntlLanguage (ex3Automaton.language ⊓ adcbStarLang) := by
    rw [ex3Automaton_language_inf_adcbStar]
    exact andncnbnLang_not_isNFAwntlLanguage
  have hnot_dfawntl : ¬ IsDFAwntlLanguage (ex3Automaton.language ⊓ adcbStarLang) :=
    fun h ↦ hnot_nfa (isNFAwntlLanguage_of_isDFAwntlLanguage h)
  have hnot_dfawtl : ¬ IsDFAwtlLanguage (ex3Automaton.language ⊓ adcbStarLang) :=
    fun h ↦ hnot_dfawntl (isDFAwntlLanguage_of_isDFAwtlLanguage h)
  exact ⟨⟨ex3Automaton.language, adcbStarLang, hex3_nfawntl, adcbStarLang_isRegular, hnot_nfa⟩,
    ⟨ex3Automaton.language, adcbStarLang, hex3_nfawntl, hadcb_nfawntl, hnot_nfa⟩,
    ⟨ex3Automaton.language, adcbStarLang, hex3_dfawntl, adcbStarLang_isRegular, hnot_dfawntl⟩,
    ⟨ex3Automaton.language, adcbStarLang, hex3_dfawntl, hadcb_dfawntl, hnot_dfawntl⟩,
    ⟨ex3Automaton.language, adcbStarLang, hex3_dfawtl, adcbStarLang_isRegular, hnot_dfawtl⟩,
    ⟨ex3Automaton.language, adcbStarLang, hex3_dfawtl, hadcb_dfawtl, hnot_dfawtl⟩⟩

end Theorem1AndProp9

end Papers.arxiv_2309_02759
